# Kernel SpecAudit Ledger: `ExactContinualCountingConstants.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/ExactContinualCountingConstants.lean` |
| Module | `DPTheory.Papers.ExactContinualCountingConstants` |
| SHA-256 | `3c783148aa9c8fe5423c9f217c323750f9942700885df2276233f2f1a51ac14b` |
| Line Count | 4,832 |
| Total Local Kernel Declarations | 543 |
| User-Visible Declarations | 309 (309 public, 0 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 0 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 39 / 39 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 1 |
| Negative-Control / Anti-Gaming Theorems | 4 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (62)

### `DPTheory.ExactContinualCountingConstants.Stream` (`abbrev`, L110)

```lean
abbrev DPTheory.ExactContinualCountingConstants.Stream :
ℕ → Type
:=
fun T => Fin T → ℝ
```

### `DPTheory.ExactContinualCountingConstants.Bits` (`abbrev`, L111)

```lean
abbrev DPTheory.ExactContinualCountingConstants.Bits :
ℕ → Type
:=
fun T => Fin T → Bool
```

### `DPTheory.ExactContinualCountingConstants.embed` (`def`, L115)

```lean
def DPTheory.ExactContinualCountingConstants.embed :
{T : ℕ} →
  DPTheory.ExactContinualCountingConstants.Bits T →
    DPTheory.ExactContinualCountingConstants.Stream T
:=
fun {T} x i => if x i = true then 1 else 0
```

### `DPTheory.ExactContinualCountingConstants.count` (`def`, L117)

```lean
def DPTheory.ExactContinualCountingConstants.count :
{T : ℕ} → DPTheory.ExactContinualCountingConstants.Bits T → Fin T → ℝ
:=
fun {T} x t => ∑ j, if j ≤ t then DPTheory.ExactContinualCountingConstants.embed x j else 0
```

### `DPTheory.ExactContinualCountingConstants.bitAdj` (`def`, L120)

```lean
def DPTheory.ExactContinualCountingConstants.bitAdj :
{T : ℕ} →
  DPTheory.ExactContinualCountingConstants.Bits T →
    DPTheory.ExactContinualCountingConstants.Bits T → Prop
:=
fun {T} x y => ∃ j, ∀ (i : Fin T), i ≠ j → x i = y i
```

### `DPTheory.ExactContinualCountingConstants.truncateAt` (`def`, L123)

```lean
def DPTheory.ExactContinualCountingConstants.truncateAt :
{T : ℕ} →
  Fin T →
    DPTheory.ExactContinualCountingConstants.Stream T →
      DPTheory.ExactContinualCountingConstants.Stream T
:=
fun {T} t y j => if j ≤ t then y j else 0
```

### `DPTheory.ExactContinualCountingConstants.Causal` (`def`, L126)

```lean
def DPTheory.ExactContinualCountingConstants.Causal :
{T : ℕ} →
  {α : Type} →
    ((Fin T → α) → MeasureTheory.Measure (DPTheory.ExactContinualCountingConstants.Stream T)) → Prop
:=
fun {T} {α} M =>
  ∀ (t : Fin T) (x y : Fin T → α),
    (∀ j ≤ t, x j = y j) →
      MeasureTheory.Measure.map (DPTheory.ExactContinualCountingConstants.truncateAt t) (M x) =
        MeasureTheory.Measure.map (DPTheory.ExactContinualCountingConstants.truncateAt t) (M y)
```

### `DPTheory.ExactContinualCountingConstants.MaxAtMost` (`def`, L130)

```lean
def DPTheory.ExactContinualCountingConstants.MaxAtMost :
{T : ℕ} →
  {X : Type} →
    (X → MeasureTheory.Measure (DPTheory.ExactContinualCountingConstants.Stream T)) →
      (X → DPTheory.ExactContinualCountingConstants.Stream T) → ℝ → Prop
:=
fun {T} {X} M q r =>
  0 ≤ r ∧
    ∀ (x : X) (t : Fin T),
      MeasureTheory.Integrable (fun y => (y t - q x t) ^ 2) (M x) ∧
        ∫ (y : DPTheory.ExactContinualCountingConstants.Stream T), (y t - q x t) ^ 2 ∂M x ≤ r ^ 2
```

### `DPTheory.ExactContinualCountingConstants.AvgAtMost` (`def`, L135)

```lean
def DPTheory.ExactContinualCountingConstants.AvgAtMost :
{T : ℕ} →
  {X : Type} →
    (X → MeasureTheory.Measure (DPTheory.ExactContinualCountingConstants.Stream T)) →
      (X → DPTheory.ExactContinualCountingConstants.Stream T) → ℝ → Prop
:=
fun {T} {X} M q r =>
  0 ≤ r ∧
    ∀ (x : X),
      (∀ (t : Fin T), MeasureTheory.Integrable (fun y => (y t - q x t) ^ 2) (M x)) ∧
        ∑ t, ∫ (y : DPTheory.ExactContinualCountingConstants.Stream T), (y t - q x t) ^ 2 ∂M x ≤
          ↑T * r ^ 2
```

### `DPTheory.ExactContinualCountingConstants.silent` (`def`, L144)

```lean
def DPTheory.ExactContinualCountingConstants.silent :
(T : ℕ) →
  DPTheory.ExactContinualCountingConstants.Bits T →
    MeasureTheory.Measure (DPTheory.ExactContinualCountingConstants.Stream T)
:=
fun T x => MeasureTheory.Measure.dirac 0
```

### `DPTheory.ExactContinualCountingConstants.budget` (`def`, L161)

```lean
def DPTheory.ExactContinualCountingConstants.budget :
ℝ → ℝ
:=
fun u => 2 * u * Real.tanh u
```

### `DPTheory.ExactContinualCountingConstants.sharpC` (`def`, L163)

```lean
def DPTheory.ExactContinualCountingConstants.sharpC :
ℝ → ℝ
:=
fun u => 4 * Real.sinh u ^ 2
```

### `DPTheory.ExactContinualCountingConstants.proposed` (`def`, L165)

```lean
def DPTheory.ExactContinualCountingConstants.proposed :
ℝ → ℝ → ℝ → ℝ
:=
fun L C K => (Real.log L / Real.pi - Real.log (Real.log L) / (2 * Real.pi) - K) / √C
```

### `DPTheory.ExactContinualCountingConstants.mass` (`def`, L337)

```lean
def DPTheory.ExactContinualCountingConstants.mass :
ℕ → ℝ
:=
fun T => ∑ k ∈ Finset.range T, DPTheory.Paper09.centralBinomCoeff k ^ 2
```

### `DPTheory.ExactContinualCountingConstants.rootRelease` (`def`, L441)

```lean
def DPTheory.ExactContinualCountingConstants.rootRelease :
(T : ℕ) → NNReal → (Fin T → ℝ) → MeasureTheory.Measure (Fin T → ℝ)
:=
fun T v =>
  DPTheory.Paper09.dpMFReleaseMech (DPTheory.Paper09.prefixSumSqrt T)
    (DPTheory.Paper09.prefixSumSqrt T) v
```

### `DPTheory.ExactContinualCountingConstants.noise` (`def`, L444)

```lean
def DPTheory.ExactContinualCountingConstants.noise :
(T : ℕ) → NNReal → MeasureTheory.Measure (Fin T → ℝ)
:=
fun T v => MeasureTheory.Measure.pi fun x => ProbabilityTheory.gaussianReal 0 v
```

### `DPTheory.ExactContinualCountingConstants.aggregate` (`def`, L588)

```lean
def DPTheory.ExactContinualCountingConstants.aggregate :
{T m : ℕ} →
  (Fin T → Fin m) →
    DPTheory.ExactContinualCountingConstants.Bits T →
      DPTheory.ExactContinualCountingConstants.Stream m
:=
fun {T m} p x i => ∑ j, if p j = i then DPTheory.ExactContinualCountingConstants.embed x j else 0
```

### `DPTheory.ExactContinualCountingConstants.partialBlock` (`def`, L592)

```lean
def DPTheory.ExactContinualCountingConstants.partialBlock :
{T m : ℕ} → (Fin T → Fin m) → Fin T → Finset (Fin T)
:=
fun {T m} p t => {j | j ≤ t ∧ p j = p t}
```

### `DPTheory.ExactContinualCountingConstants.previous` (`def`, L595)

```lean
def DPTheory.ExactContinualCountingConstants.previous :
{m : ℕ} → Fin m → Fin m
:=
fun {m} i => ⟨↑i - 1, ⋯⟩
```

### `DPTheory.ExactContinualCountingConstants.expand` (`def`, L597)

```lean
def DPTheory.ExactContinualCountingConstants.expand :
{T m : ℕ} →
  (Fin T → Fin m) →
    DPTheory.ExactContinualCountingConstants.Stream m →
      DPTheory.ExactContinualCountingConstants.Stream T
:=
fun {T m} p y t =>
  (if ↑(p t) = 0 then 0 else y (DPTheory.ExactContinualCountingConstants.previous (p t))) +
    ↑(DPTheory.ExactContinualCountingConstants.partialBlock p t).card / 2
```

### `DPTheory.ExactContinualCountingConstants.Mblock` (`def`, L600)

```lean
def DPTheory.ExactContinualCountingConstants.Mblock :
{T m : ℕ} →
  (Fin T → Fin m) →
    NNReal →
      DPTheory.ExactContinualCountingConstants.Bits T →
        MeasureTheory.Measure (DPTheory.ExactContinualCountingConstants.Stream T)
:=
fun {T m} p v x =>
  MeasureTheory.Measure.map (DPTheory.ExactContinualCountingConstants.expand p)
    (DPTheory.ExactContinualCountingConstants.rootRelease m v
      (DPTheory.ExactContinualCountingConstants.aggregate p x))
```

### `DPTheory.ExactContinualCountingConstants.weight` (`def`, L835)

```lean
def DPTheory.ExactContinualCountingConstants.weight :
ℕ → ℕ → ℝ
:=
fun n k => ↑(min (k + 1) (4 * n + 1 - k)) ^ 2
```

### `DPTheory.ExactContinualCountingConstants.total` (`def`, L837)

```lean
def DPTheory.ExactContinualCountingConstants.total :
ℕ → ℝ
:=
fun n => ∑ k ∈ Finset.range (4 * n + 1), DPTheory.ExactContinualCountingConstants.weight n k
```

### `DPTheory.ExactContinualCountingConstants.Box` (`abbrev`, L923)

```lean
abbrev DPTheory.ExactContinualCountingConstants.Box :
ℕ → ℕ → Type
:=
fun T n => Fin T → Fin (4 * n + 1)
```

### `DPTheory.ExactContinualCountingConstants.atLevel` (`def`, L925)

```lean
def DPTheory.ExactContinualCountingConstants.atLevel :
{T n : ℕ} →
  DPTheory.ExactContinualCountingConstants.Box T n →
    Fin T → ℕ → DPTheory.ExactContinualCountingConstants.Box T n
:=
fun {T n} x j k => Function.update x j ⟨min k (4 * n), ⋯⟩
```

### `DPTheory.ExactContinualCountingConstants.Integers` (`abbrev`, L1026)

```lean
abbrev DPTheory.ExactContinualCountingConstants.Integers :
ℕ → Type
:=
fun T => Fin T → ℤ
```

### `DPTheory.ExactContinualCountingConstants.intAdj` (`def`, L1028)

```lean
def DPTheory.ExactContinualCountingConstants.intAdj :
{T : ℕ} →
  DPTheory.ExactContinualCountingConstants.Integers T →
    DPTheory.ExactContinualCountingConstants.Integers T → Prop
:=
fun {T} x y => ∃ j, |x j - y j| ≤ 1 ∧ ∀ (i : Fin T), i ≠ j → x i = y i
```

### `DPTheory.ExactContinualCountingConstants.intCount` (`def`, L1031)

```lean
def DPTheory.ExactContinualCountingConstants.intCount :
{T : ℕ} →
  DPTheory.ExactContinualCountingConstants.Integers T →
    DPTheory.ExactContinualCountingConstants.Stream T
:=
fun {T} x => (DPTheory.Paper09.prefixSum T).mulVec fun i => ↑(x i)
```

### `DPTheory.ExactContinualCountingConstants.Unbiased` (`def`, L1245)

```lean
def DPTheory.ExactContinualCountingConstants.Unbiased :
{T : ℕ} →
  (DPTheory.ExactContinualCountingConstants.Bits T →
      MeasureTheory.Measure (DPTheory.ExactContinualCountingConstants.Stream T)) →
    Prop
:=
fun {T} M =>
  ∀ (x : DPTheory.ExactContinualCountingConstants.Bits T) (i : Fin T),
    ∫ (y : DPTheory.ExactContinualCountingConstants.Stream T), y i ∂M x =
      DPTheory.ExactContinualCountingConstants.count x i
```

### `DPTheory.ExactContinualCountingConstants.partition` (`def`, L1307)

```lean
def DPTheory.ExactContinualCountingConstants.partition :
(m b : ℕ) → 0 < b → Fin (m * b) → Fin m
:=
fun m b hb t => ⟨↑t / b, ⋯⟩
```

### `DPTheory.ExactContinualCountingConstants.gaussianVariance` (`def`, L1333)

```lean
def DPTheory.ExactContinualCountingConstants.gaussianVariance :
ℕ → ℝ → NNReal
:=
fun m ρ => (DPTheory.ExactContinualCountingConstants.mass m / (2 * ρ)).toNNReal
```

### `DPTheory.ExactContinualCountingConstants.center` (`def`, L1347)

```lean
def DPTheory.ExactContinualCountingConstants.center :
ℝ → ℝ
:=
fun L => (Real.log L - Real.log (Real.log L) / 2) / Real.pi
```

### `DPTheory.ExactContinualCountingConstants.peek` (`def`, L1513)

```lean
def DPTheory.ExactContinualCountingConstants.peek :
DPTheory.ExactContinualCountingConstants.Bits 2 →
  MeasureTheory.Measure (DPTheory.ExactContinualCountingConstants.Stream 2)
:=
fun x => MeasureTheory.Measure.dirac fun x_1 => DPTheory.ExactContinualCountingConstants.embed x 1
```

### `DPTheory.ExactContinualCountingConstants.gap` (`def`, L1620)

```lean
def DPTheory.ExactContinualCountingConstants.gap :
{Ω : Type} → [inst : MeasurableSpace Ω] → MeasureTheory.Measure Ω → MeasureTheory.Measure Ω → ℝ → ℝ
:=
fun {Ω} [MeasurableSpace Ω] P Q t => ∫ (y : Ω), max ((P.rnDeriv Q y).toReal - t) 0 ∂Q
```

### `DPTheory.ExactContinualCountingConstants.bell` (`def`, L1902)

```lean
def DPTheory.ExactContinualCountingConstants.bell :
ℝ → ℝ → ℤ → ℝ
:=
fun a t j => Real.exp (-a * (↑j - t) ^ 2)
```

### `DPTheory.ExactContinualCountingConstants.theta` (`def`, L1903)

```lean
def DPTheory.ExactContinualCountingConstants.theta :
ℝ → ℝ → ℝ
:=
fun a t => ∑' (j : ℤ), DPTheory.ExactContinualCountingConstants.bell a t j
```

### `DPTheory.ExactContinualCountingConstants.lattice` (`def`, L1967)

```lean
def DPTheory.ExactContinualCountingConstants.lattice :
(a : ℝ) → 0 < a → ℤ → PMF ℤ
:=
fun a ha k =>
  ⟨fun j =>
    ENNReal.ofReal
      (DPTheory.ExactContinualCountingConstants.bell a (↑k) j /
        DPTheory.ExactContinualCountingConstants.theta a 0),
    ⋯⟩
```

### `DPTheory.ExactContinualCountingConstants.discreteEncoder` (`def`, L2021)

```lean
def DPTheory.ExactContinualCountingConstants.discreteEncoder :
(T : ℕ) →
  {ρ : ℝ} →
    0 < ρ → DPTheory.ExactContinualCountingConstants.Integers T → MeasureTheory.Measure (Fin T → ℤ)
:=
fun T {ρ} hρ x =>
  MeasureTheory.Measure.pi fun i =>
    (DPTheory.ExactContinualCountingConstants.lattice ρ hρ (x i)).toMeasure
```

### `DPTheory.ExactContinualCountingConstants.discreteCount` (`def`, L2055)

```lean
def DPTheory.ExactContinualCountingConstants.discreteCount :
(T : ℕ) →
  {ρ : ℝ} →
    0 < ρ →
      DPTheory.ExactContinualCountingConstants.Integers T →
        MeasureTheory.Measure (DPTheory.ExactContinualCountingConstants.Stream T)
:=
fun T {ρ} hρ x =>
  MeasureTheory.Measure.map DPTheory.ExactContinualCountingConstants.intCount
    (DPTheory.ExactContinualCountingConstants.discreteEncoder T hρ x)
```

### `DPTheory.ExactContinualCountingConstants.pad` (`def`, L2097)

```lean
def DPTheory.ExactContinualCountingConstants.pad :
{d : ℕ} →
  (T : ℕ) →
    DPTheory.ExactContinualCountingConstants.Bits d →
      DPTheory.ExactContinualCountingConstants.Bits T
:=
fun {d} T x i => if h : ↑i < d then x ⟨↑i, h⟩ else false
```

### `DPTheory.ExactContinualCountingConstants.crop` (`def`, L2100)

```lean
def DPTheory.ExactContinualCountingConstants.crop :
{T d : ℕ} →
  d ≤ T →
    DPTheory.ExactContinualCountingConstants.Stream T →
      DPTheory.ExactContinualCountingConstants.Stream d
:=
fun {T d} h y i => y (Fin.castLE h i)
```

### `DPTheory.ExactContinualCountingConstants.restrictRelease` (`def`, L2126)

```lean
def DPTheory.ExactContinualCountingConstants.restrictRelease :
{T d : ℕ} →
  d ≤ T →
    (DPTheory.ExactContinualCountingConstants.Bits T →
        MeasureTheory.Measure (DPTheory.ExactContinualCountingConstants.Stream T)) →
      DPTheory.ExactContinualCountingConstants.Bits d →
        MeasureTheory.Measure (DPTheory.ExactContinualCountingConstants.Stream d)
:=
fun {T d} h M x =>
  MeasureTheory.Measure.map (DPTheory.ExactContinualCountingConstants.crop h)
    (M (DPTheory.ExactContinualCountingConstants.pad T x))
```

### `DPTheory.ExactContinualCountingConstants.Attains` (`def`, L2280)

```lean
def DPTheory.ExactContinualCountingConstants.Attains :
{T : ℕ} →
  {X : Type} →
    ((Fin T → X) → MeasureTheory.Measure (DPTheory.ExactContinualCountingConstants.Stream T)) →
      ((Fin T → X) → DPTheory.ExactContinualCountingConstants.Stream T) →
        ((Fin T → X) → (Fin T → X) → Prop) → ℝ → ℝ → Prop
:=
fun {T} {X} M q A μ R =>
  DPTheory.ProbZCDP M A (μ ^ 2 / 2) ∧
    DPTheory.ProbFDP M A (DPTheory.Paper03.gaussianTradeoff μ) ∧
      DPTheory.ExactContinualCountingConstants.Causal M ∧
        DPTheory.ExactContinualCountingConstants.MaxAtMost M q R ∧
          DPTheory.ExactContinualCountingConstants.AvgAtMost M q R
```

### `DPTheory.ExactContinualCountingConstants.noiseScale` (`def`, L2361)

```lean
def DPTheory.ExactContinualCountingConstants.noiseScale :
ℝ → ℝ
:=
fun μ => √(Real.exp (μ ^ 2) - 1)
```

### `DPTheory.ExactContinualCountingConstants.Model` (`structure`, L2521)

```lean
structure DPTheory.ExactContinualCountingConstants.Model : Type where
  .gdp : DPTheory.ExactContinualCountingConstants.Model → Bool
  .maxError : DPTheory.ExactContinualCountingConstants.Model → Bool
  .online : DPTheory.ExactContinualCountingConstants.Model → Bool
  .unbiased : DPTheory.ExactContinualCountingConstants.Model → Bool
```

### `DPTheory.ExactContinualCountingConstants.risks` (`def`, L2531)

```lean
def DPTheory.ExactContinualCountingConstants.risks :
{T : ℕ} →
  {X : Type} →
    DPTheory.ExactContinualCountingConstants.Model →
      ℝ →
        ((Fin T → X) → DPTheory.ExactContinualCountingConstants.Stream T) →
          ((Fin T → X) → (Fin T → X) → Prop) → Set ℝ
:=
fun {T} {X} d μ q A =>
  {r |
    ∃ M,
      (if d.gdp = true then DPTheory.ProbFDP M A (DPTheory.Paper03.gaussianTradeoff μ)
        else DPTheory.ProbZCDP M A (μ ^ 2 / 2)) ∧
        (if d.maxError = true then DPTheory.ExactContinualCountingConstants.MaxAtMost M q r
          else DPTheory.ExactContinualCountingConstants.AvgAtMost M q r) ∧
          (d.online = true → DPTheory.ExactContinualCountingConstants.Causal M) ∧
            (d.unbiased = true →
              ∀ (x : Fin T → X) (i : Fin T),
                ∫ (y : DPTheory.ExactContinualCountingConstants.Stream T), y i ∂M x = q x i)}
```

### `DPTheory.ExactContinualCountingConstants.minimax` (`def`, L2539)

```lean
def DPTheory.ExactContinualCountingConstants.minimax :
{T : ℕ} →
  {X : Type} →
    DPTheory.ExactContinualCountingConstants.Model →
      ℝ →
        ((Fin T → X) → DPTheory.ExactContinualCountingConstants.Stream T) →
          ((Fin T → X) → (Fin T → X) → Prop) → ℝ
:=
fun {T} {X} d μ q A => sInf (DPTheory.ExactContinualCountingConstants.risks d μ q A)
```

### `DPTheory.ExactContinualCountingConstants.intRisk` (`def`, L2558)

```lean
def DPTheory.ExactContinualCountingConstants.intRisk :
DPTheory.ExactContinualCountingConstants.Model → ℝ → ℕ → ℝ
:=
fun d μ T =>
  DPTheory.ExactContinualCountingConstants.minimax d μ
    DPTheory.ExactContinualCountingConstants.intCount
    DPTheory.ExactContinualCountingConstants.intAdj
```

### `DPTheory.ExactContinualCountingConstants.bitRisk` (`def`, L2559)

```lean
def DPTheory.ExactContinualCountingConstants.bitRisk :
DPTheory.ExactContinualCountingConstants.Model → ℝ → ℕ → ℝ
:=
fun d μ T =>
  DPTheory.ExactContinualCountingConstants.minimax d μ
    DPTheory.ExactContinualCountingConstants.count DPTheory.ExactContinualCountingConstants.bitAdj
```

### `DPTheory.ExactContinualCountingConstants.triangular` (`def`, L2775)

```lean
def DPTheory.ExactContinualCountingConstants.triangular :
{Ω : Type} → [inst : MeasurableSpace Ω] → MeasureTheory.Measure Ω → MeasureTheory.Measure Ω → ℝ
:=
fun {Ω} [MeasurableSpace Ω] P Q =>
  ∫ (y : Ω), 2 * ((P.rnDeriv Q y).toReal - 1) ^ 2 / ((P.rnDeriv Q y).toReal + 1) ∂Q
```

### `DPTheory.ExactContinualCountingConstants.tiltGap` (`def`, L2791)

```lean
def DPTheory.ExactContinualCountingConstants.tiltGap :
{Ω : Type} → [inst : MeasurableSpace Ω] → MeasureTheory.Measure Ω → MeasureTheory.Measure Ω → ℝ → ℝ
:=
fun {Ω} [MeasurableSpace Ω] P Q t =>
  ∫ (y : Ω), max ((P.rnDeriv Q y).toReal - t * ((P.rnDeriv Q y).toReal + 1)) 0 ∂Q
```

### `DPTheory.ExactContinualCountingConstants.gaussTri` (`def`, L2865)

```lean
def DPTheory.ExactContinualCountingConstants.gaussTri :
ℝ → ℝ
:=
fun μ =>
  DPTheory.ExactContinualCountingConstants.triangular (ProbabilityTheory.gaussianReal μ 1)
    (ProbabilityTheory.gaussianReal 0 1)
```

### `DPTheory.ExactContinualCountingConstants.PairBound` (`def`, L3018)

```lean
def DPTheory.ExactContinualCountingConstants.PairBound :
{Ω : Type} →
  [inst : MeasurableSpace Ω] → ℝ → MeasureTheory.Measure Ω → MeasureTheory.Measure Ω → Prop
:=
fun {Ω} [MeasurableSpace Ω] C P Q =>
  P.AbsolutelyContinuous Q ∧
    DPTheory.ExactContinualCountingConstants.triangular P Q * (4 + C) ≤ 4 * C
```

### `DPTheory.ExactContinualCountingConstants.BeatsLeading` (`def`, L3476)

```lean
def DPTheory.ExactContinualCountingConstants.BeatsLeading :
ℝ → ℝ → ℝ → ℝ → Prop
:=
fun c T ε δ =>
  c * Real.log T ^ 3 / ε ^ 2 < 2 * Real.log (1 / δ) / Real.pi ^ 2 * Real.log T ^ 2 / ε ^ 2
```

### `DPTheory.ExactContinualCountingConstants.entropyKernel` (`def`, L3721)

```lean
def DPTheory.ExactContinualCountingConstants.entropyKernel :
ℝ → ℝ → ℝ
:=
fun b t => b ^ 2 / (1 - b ^ 2 * t ^ 2)
```

### `DPTheory.ExactContinualCountingConstants.exactGDP` (`def`, L3852)

```lean
def DPTheory.ExactContinualCountingConstants.exactGDP :
ℝ → ℝ
:=
fun μ =>
  4 * DPTheory.ExactContinualCountingConstants.gaussTri μ /
    (4 - DPTheory.ExactContinualCountingConstants.gaussTri μ)
```

### `DPTheory.ExactContinualCountingConstants.stepCount` (`def`, L4127)

```lean
def DPTheory.ExactContinualCountingConstants.stepCount :
ℝ → ℝ → ℝ
:=
fun μ t => ↑⌊1 + 2 * t / μ ^ 2⌋₊
```

### `DPTheory.ExactContinualCountingConstants.roundPlus` (`def`, L4269)

```lean
def DPTheory.ExactContinualCountingConstants.roundPlus :
ℝ → ℝ → ℝ
:=
fun μ y => if μ / 2 < y then ↑⌊y / μ + 1 / 2⌋₊ else 0
```

### `DPTheory.ExactContinualCountingConstants.roundedEncoder` (`def`, L4368)

```lean
def DPTheory.ExactContinualCountingConstants.roundedEncoder :
(T : ℕ) →
  ℝ → DPTheory.ExactContinualCountingConstants.Integers T → MeasureTheory.Measure (Fin T → ℤ)
:=
fun T μ x =>
  MeasureTheory.Measure.map (fun z i => round (z i / μ))
    (MeasureTheory.Measure.pi fun i => ProbabilityTheory.gaussianReal (μ * ↑(x i)) 1)
```

### `DPTheory.ExactContinualCountingConstants.intImage` (`def`, L4515)

```lean
def DPTheory.ExactContinualCountingConstants.intImage :
{T : ℕ} →
  Matrix (Fin T) (Fin T) ℝ →
    DPTheory.ExactContinualCountingConstants.Integers T →
      DPTheory.ExactContinualCountingConstants.Stream T
:=
fun {T} H x => H.mulVec fun i => ↑(x i)
```

### `DPTheory.ExactContinualCountingConstants.imageRelease` (`def`, L4518)

```lean
def DPTheory.ExactContinualCountingConstants.imageRelease :
{T : ℕ} →
  Matrix (Fin T) (Fin T) ℝ →
    (DPTheory.ExactContinualCountingConstants.Integers T →
        MeasureTheory.Measure (DPTheory.ExactContinualCountingConstants.Integers T)) →
      DPTheory.ExactContinualCountingConstants.Integers T →
        MeasureTheory.Measure (DPTheory.ExactContinualCountingConstants.Stream T)
:=
fun {T} H M x =>
  MeasureTheory.Measure.map (DPTheory.ExactContinualCountingConstants.intImage H) (M x)
```

### `DPTheory.ExactContinualCountingConstants.ImageMoments` (`def`, L4522)

```lean
def DPTheory.ExactContinualCountingConstants.ImageMoments :
{T : ℕ} →
  Matrix (Fin T) (Fin T) ℝ →
    (DPTheory.ExactContinualCountingConstants.Integers T →
        MeasureTheory.Measure (DPTheory.ExactContinualCountingConstants.Integers T)) →
      ℝ → Prop
:=
fun {T} H M v =>
  ∀ (x : DPTheory.ExactContinualCountingConstants.Integers T) (i : Fin T),
    ∫ (y : DPTheory.ExactContinualCountingConstants.Stream T),
          y i ∂DPTheory.ExactContinualCountingConstants.imageRelease H M x =
        DPTheory.ExactContinualCountingConstants.intImage H x i ∧
      MeasureTheory.Integrable
          (fun y => (y i - DPTheory.ExactContinualCountingConstants.intImage H x i) ^ 2)
          (DPTheory.ExactContinualCountingConstants.imageRelease H M x) ∧
        ∫ (y : DPTheory.ExactContinualCountingConstants.Stream T),
            (y i - DPTheory.ExactContinualCountingConstants.intImage H x i) ^
              2 ∂DPTheory.ExactContinualCountingConstants.imageRelease H M x =
          ↑T * v
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (20)

### `DPTheory.ExactContinualCountingConstants.slice_bound` (`theorem`, L874)

```lean
theorem DPTheory.ExactContinualCountingConstants.slice_bound :
∀ {Ω : Type} [inst : MeasurableSpace Ω] {n : ℕ},
  0 < n →
    ∀ (M : ℕ → MeasureTheory.Measure Ω),
      (∀ (k : ℕ), MeasureTheory.IsProbabilityMeasure (M k)) →
        ∀ {ρ : ℝ},
          0 ≤ ρ →
            (∀ k < 4 * n, DPTheory.renyiDiv 2 (M (k + 1)) (M k) ≤ ENNReal.ofReal (2 * ρ)) →
              ∀ (f : ℕ → Ω → ℝ),
                (∀ (k : ℕ), MeasureTheory.MemLp (f k) 2 (M k)) →
                  ∀ (a : ℝ),
                    (∀ k < 4 * n, ∀ (y : Ω), f k y = f (k + 1) y + a) →
                      2 * a * (DPTheory.ExactContinualCountingConstants.total n - 1) ≤
                        ∑ k ∈ Finset.range (4 * n + 1),
                              DPTheory.ExactContinualCountingConstants.weight n k *
                                ∫ (y : Ω), f k y ^ 2 ∂M k +
                            DPTheory.ExactContinualCountingConstants.total n *
                              (Real.exp (2 * ρ) - 1) +
                          16 * ↑(4 * n + 1)
```

### `DPTheory.ExactContinualCountingConstants.box_lower` (`theorem`, L969)

```lean
theorem DPTheory.ExactContinualCountingConstants.box_lower :
∀ {T : ℕ} {Ω : Type} [inst : MeasurableSpace Ω] {n : ℕ},
  0 < n →
    0 < T →
      ∀ (M : DPTheory.ExactContinualCountingConstants.Box T n → MeasureTheory.Measure Ω),
        (∀ (x : DPTheory.ExactContinualCountingConstants.Box T n),
            MeasureTheory.IsProbabilityMeasure (M x)) →
          ∀ {ρ : ℝ},
            0 ≤ ρ →
              (∀ (x : DPTheory.ExactContinualCountingConstants.Box T n) (j : Fin T),
                  ∀ k < 4 * n,
                    DPTheory.renyiDiv 2
                        (M (DPTheory.ExactContinualCountingConstants.atLevel x j (k + 1)))
                        (M (DPTheory.ExactContinualCountingConstants.atLevel x j k)) ≤
                      ENNReal.ofReal (2 * ρ)) →
                ∀
                  (E :
                    DPTheory.ExactContinualCountingConstants.Box T n →
                      Ω → DPTheory.ExactContinualCountingConstants.Stream T),
                  (∀ (x : DPTheory.ExactContinualCountingConstants.Box T n) (i : Fin T),
                      MeasureTheory.MemLp (fun y => E x y i) 2 (M x)) →
                    (∀ (x : DPTheory.ExactContinualCountingConstants.Box T n) (j : Fin T),
                        ∀ k < 4 * n,
                          ∀ (y : Ω) (i : Fin T),
                            i ≠ j →
                              E (DPTheory.ExactContinualCountingConstants.atLevel x j k) y i =
                                E (DPTheory.ExactContinualCountingConstants.atLevel x j (k + 1)) y
                                    i +
                                  DPTheory.Paper09.prefixSum T i j) →
                      ∀ {r : ℝ},
                        (∀ (x : DPTheory.ExactContinualCountingConstants.Box T n),
                            ∑ i, ∫ (y : Ω), E x y i ^ 2 ∂M x ≤ ↑T * r ^ 2) →
                          ∀ (s : ℝ),
                            0 ≤ s →
                              2 * s * (Real.log ↑T - 1) *
                                  (DPTheory.ExactContinualCountingConstants.total n - 1) ≤
                                DPTheory.ExactContinualCountingConstants.total n *
                                    (s ^ 2 * Real.pi ^ 2 * r ^ 2 + (Real.exp (2 * ρ) - 1)) +
                                  16 * ↑(4 * n + 1)
```

### `DPTheory.ExactContinualCountingConstants.binary_lower_orderTwo` (`theorem`, L1227)

```lean
theorem DPTheory.ExactContinualCountingConstants.binary_lower_orderTwo :
∀ {m n : ℕ},
  0 < n →
    0 < m →
      ∀ {ρ r : ℝ},
        0 < ρ →
          ∀
            {M :
              DPTheory.ExactContinualCountingConstants.Bits (m * (4 * n)) →
                MeasureTheory.Measure
                  (DPTheory.ExactContinualCountingConstants.Stream (m * (4 * n)))},
            DPTheory.ProbRDP M DPTheory.ExactContinualCountingConstants.bitAdj 2 (2 * ρ) →
              DPTheory.ExactContinualCountingConstants.AvgAtMost M
                  DPTheory.ExactContinualCountingConstants.count r →
                (Real.log ↑m - 1) * (1 - 1 / DPTheory.ExactContinualCountingConstants.total n) /
                      Real.pi /
                    √(Real.exp (2 * ρ) - 1 + 80 / ↑n ^ 2) ≤
                  r
```

### `DPTheory.ExactContinualCountingConstants.binary_lower` (`theorem`, L1239)

```lean
theorem DPTheory.ExactContinualCountingConstants.binary_lower :
∀ {m n : ℕ},
  0 < n →
    0 < m →
      ∀ {ρ r : ℝ},
        0 < ρ →
          ∀
            {M :
              DPTheory.ExactContinualCountingConstants.Bits (m * (4 * n)) →
                MeasureTheory.Measure
                  (DPTheory.ExactContinualCountingConstants.Stream (m * (4 * n)))},
            DPTheory.ProbZCDP M DPTheory.ExactContinualCountingConstants.bitAdj ρ →
              DPTheory.ExactContinualCountingConstants.AvgAtMost M
                  DPTheory.ExactContinualCountingConstants.count r →
                (Real.log ↑m - 1) * (1 - 1 / DPTheory.ExactContinualCountingConstants.total n) /
                      Real.pi /
                    √(Real.exp (2 * ρ) - 1 + 80 / ↑n ^ 2) ≤
                  r
```

### `DPTheory.ExactContinualCountingConstants.blocked_upper` (`theorem`, L1335)

```lean
theorem DPTheory.ExactContinualCountingConstants.blocked_upper :
∀ {m b : ℕ},
  0 < m →
    ∀ (hb : 0 < b) {ρ : ℝ},
      0 < ρ →
        have M :=
          DPTheory.ExactContinualCountingConstants.Mblock
            (DPTheory.ExactContinualCountingConstants.partition m b hb)
            (DPTheory.ExactContinualCountingConstants.gaussianVariance m ρ);
        have r := √(DPTheory.ExactContinualCountingConstants.mass m ^ 2 / (2 * ρ) + (↑b / 2) ^ 2);
        DPTheory.ProbZCDP M DPTheory.ExactContinualCountingConstants.bitAdj ρ ∧
          DPTheory.ExactContinualCountingConstants.Causal M ∧
            DPTheory.ExactContinualCountingConstants.MaxAtMost M
                DPTheory.ExactContinualCountingConstants.count r ∧
              DPTheory.ExactContinualCountingConstants.AvgAtMost M
                DPTheory.ExactContinualCountingConstants.count r
```

### `DPTheory.ExactContinualCountingConstants.second_order_upper` (`theorem`, L1374)

```lean
theorem DPTheory.ExactContinualCountingConstants.second_order_upper :
∀ {m b : ℕ} {μ : ℝ},
  0 < m →
    ∀ (hb : 0 < b),
      0 < μ →
        1 ≤ Real.log (μ * ↑(m * b)) →
          √(Real.log (μ * ↑(m * b))) / 2 ≤ μ * ↑b →
            μ * ↑b ≤ √(Real.log (μ * ↑(m * b))) →
              have M :=
                DPTheory.ExactContinualCountingConstants.Mblock
                  (DPTheory.ExactContinualCountingConstants.partition m b hb)
                  (DPTheory.ExactContinualCountingConstants.gaussianVariance m (μ ^ 2 / 2));
              have R := (DPTheory.ExactContinualCountingConstants.center (μ * ↑(m * b)) + 3) / μ;
              DPTheory.ProbZCDP M DPTheory.ExactContinualCountingConstants.bitAdj (μ ^ 2 / 2) ∧
                DPTheory.ExactContinualCountingConstants.Causal M ∧
                  DPTheory.ExactContinualCountingConstants.MaxAtMost M
                      DPTheory.ExactContinualCountingConstants.count R ∧
                    DPTheory.ExactContinualCountingConstants.AvgAtMost M
                      DPTheory.ExactContinualCountingConstants.count R
```

### `DPTheory.ExactContinualCountingConstants.second_order_lower_orderTwo` (`theorem`, L1443)

```lean
theorem DPTheory.ExactContinualCountingConstants.second_order_lower_orderTwo :
∀ {m n : ℕ} {μ r : ℝ},
  0 < m →
    0 < n →
      0 < μ →
        1 ≤ Real.log (μ * ↑(m * (4 * n))) →
          μ ^ 2 * Real.log (μ * ↑(m * (4 * n))) ≤ 1 / 64 →
            √(Real.log (μ * ↑(m * (4 * n)))) / 2 ≤ μ * ↑(4 * n) →
              μ * ↑(4 * n) ≤ √(Real.log (μ * ↑(m * (4 * n)))) →
                ∀
                  {M :
                    DPTheory.ExactContinualCountingConstants.Bits (m * (4 * n)) →
                      MeasureTheory.Measure
                        (DPTheory.ExactContinualCountingConstants.Stream (m * (4 * n)))},
                  DPTheory.ProbRDP M DPTheory.ExactContinualCountingConstants.bitAdj 2
                      (2 * (μ ^ 2 / 2)) →
                    DPTheory.ExactContinualCountingConstants.AvgAtMost M
                        DPTheory.ExactContinualCountingConstants.count r →
                      (DPTheory.ExactContinualCountingConstants.center (μ * ↑(m * (4 * n))) -
                            2563) /
                          μ ≤
                        r
```

### `DPTheory.ExactContinualCountingConstants.second_order_lower` (`theorem`, L1487)

```lean
theorem DPTheory.ExactContinualCountingConstants.second_order_lower :
∀ {m n : ℕ} {μ r : ℝ},
  0 < m →
    0 < n →
      0 < μ →
        1 ≤ Real.log (μ * ↑(m * (4 * n))) →
          μ ^ 2 * Real.log (μ * ↑(m * (4 * n))) ≤ 1 / 64 →
            √(Real.log (μ * ↑(m * (4 * n)))) / 2 ≤ μ * ↑(4 * n) →
              μ * ↑(4 * n) ≤ √(Real.log (μ * ↑(m * (4 * n)))) →
                ∀
                  {M :
                    DPTheory.ExactContinualCountingConstants.Bits (m * (4 * n)) →
                      MeasureTheory.Measure
                        (DPTheory.ExactContinualCountingConstants.Stream (m * (4 * n)))},
                  DPTheory.ProbZCDP M DPTheory.ExactContinualCountingConstants.bitAdj (μ ^ 2 / 2) →
                    DPTheory.ExactContinualCountingConstants.AvgAtMost M
                        DPTheory.ExactContinualCountingConstants.count r →
                      (DPTheory.ExactContinualCountingConstants.center (μ * ↑(m * (4 * n))) -
                            2563) /
                          μ ≤
                        r
```

### `DPTheory.ExactContinualCountingConstants.strict_separation` (`theorem`, L1590)

```lean
theorem DPTheory.ExactContinualCountingConstants.strict_separation :
(∃ M,
    DPTheory.ProbZCDP M DPTheory.ExactContinualCountingConstants.bitAdj (1 / 524288) ∧
      DPTheory.ExactContinualCountingConstants.Causal M ∧
        ∃ r < 1500,
          DPTheory.ExactContinualCountingConstants.MaxAtMost M
              DPTheory.ExactContinualCountingConstants.count r ∧
            DPTheory.ExactContinualCountingConstants.AvgAtMost M
              DPTheory.ExactContinualCountingConstants.count r) ∧
  (∀
      (M :
        DPTheory.ExactContinualCountingConstants.Bits 65536 →
          MeasureTheory.Measure (DPTheory.ExactContinualCountingConstants.Stream 65536)),
      DPTheory.ProbZCDP M DPTheory.ExactContinualCountingConstants.bitAdj (1 / 524288) →
        DPTheory.ExactContinualCountingConstants.Unbiased M →
          ∀ (r : ℝ),
            DPTheory.ExactContinualCountingConstants.AvgAtMost M
                DPTheory.ExactContinualCountingConstants.count r →
              1600 < r) ∧
    (∀
        (M :
          DPTheory.ExactContinualCountingConstants.Integers 65536 →
            MeasureTheory.Measure (DPTheory.ExactContinualCountingConstants.Stream 65536)),
        DPTheory.ProbZCDP M DPTheory.ExactContinualCountingConstants.intAdj (1 / 524288) →
          ∀ (r : ℝ),
            DPTheory.ExactContinualCountingConstants.AvgAtMost M
                DPTheory.ExactContinualCountingConstants.intCount r →
              1600 < r) ∧
      ∀ (P : MeasureTheory.Measure (DPTheory.ExactContinualCountingConstants.Stream 65536)),
        MeasureTheory.IsProbabilityMeasure P →
          ∀ (r : ℝ),
            DPTheory.ExactContinualCountingConstants.AvgAtMost (fun x => P)
                DPTheory.ExactContinualCountingConstants.count r →
              16384 ≤ r
```

### `DPTheory.ExactContinualCountingConstants.binary_lower_gdp` (`theorem`, L1794)

```lean
theorem DPTheory.ExactContinualCountingConstants.binary_lower_gdp :
∀ {m n : ℕ},
  0 < n →
    0 < m →
      ∀ {μ r : ℝ},
        0 < μ →
          ∀
            {M :
              DPTheory.ExactContinualCountingConstants.Bits (m * (4 * n)) →
                MeasureTheory.Measure
                  (DPTheory.ExactContinualCountingConstants.Stream (m * (4 * n)))},
            DPTheory.ProbFDP M DPTheory.ExactContinualCountingConstants.bitAdj
                (DPTheory.Paper03.gaussianTradeoff μ) →
              DPTheory.ExactContinualCountingConstants.AvgAtMost M
                  DPTheory.ExactContinualCountingConstants.count r →
                (Real.log ↑m - 1) * (1 - 1 / DPTheory.ExactContinualCountingConstants.total n) /
                      Real.pi /
                    √(Real.exp (2 * (μ ^ 2 / 2)) - 1 + 80 / ↑n ^ 2) ≤
                  r
```

### `DPTheory.ExactContinualCountingConstants.second_order_lower_gdp` (`theorem`, L1808)

```lean
theorem DPTheory.ExactContinualCountingConstants.second_order_lower_gdp :
∀ {m n : ℕ} {μ r : ℝ},
  0 < m →
    0 < n →
      0 < μ →
        1 ≤ Real.log (μ * ↑(m * (4 * n))) →
          μ ^ 2 * Real.log (μ * ↑(m * (4 * n))) ≤ 1 / 64 →
            √(Real.log (μ * ↑(m * (4 * n)))) / 2 ≤ μ * ↑(4 * n) →
              μ * ↑(4 * n) ≤ √(Real.log (μ * ↑(m * (4 * n)))) →
                ∀
                  {M :
                    DPTheory.ExactContinualCountingConstants.Bits (m * (4 * n)) →
                      MeasureTheory.Measure
                        (DPTheory.ExactContinualCountingConstants.Stream (m * (4 * n)))},
                  DPTheory.ProbFDP M DPTheory.ExactContinualCountingConstants.bitAdj
                      (DPTheory.Paper03.gaussianTradeoff μ) →
                    DPTheory.ExactContinualCountingConstants.AvgAtMost M
                        DPTheory.ExactContinualCountingConstants.count r →
                      (DPTheory.ExactContinualCountingConstants.center (μ * ↑(m * (4 * n))) -
                            2563) /
                          μ ≤
                        r
```

### `DPTheory.ExactContinualCountingConstants.gaussian_pair` (`theorem`, L1845)

```lean
theorem DPTheory.ExactContinualCountingConstants.gaussian_pair :
∀ {T : ℕ} {x y : DPTheory.ExactContinualCountingConstants.Stream T} {v : NNReal},
  v ≠ 0 →
    ∀ {μ : ℝ},
      0 ≤ μ →
        DPTheory.renyiDiv 2
              (MeasureTheory.Measure.pi fun i => ProbabilityTheory.gaussianReal (x i) v)
              (MeasureTheory.Measure.pi fun i => ProbabilityTheory.gaussianReal (y i) v) ≤
            ENNReal.ofReal (2 * (μ ^ 2 / 2)) →
          ∀ t ∈ Set.Icc 0 1,
            DPTheory.Paper03.gaussianTradeoff μ t ≤
              DPTheory.tradeoffFn
                (MeasureTheory.Measure.pi fun i => ProbabilityTheory.gaussianReal (y i) v)
                (MeasureTheory.Measure.pi fun i => ProbabilityTheory.gaussianReal (x i) v) t
```

### `DPTheory.ExactContinualCountingConstants.binary_lower_all` (`theorem`, L2446)

```lean
theorem DPTheory.ExactContinualCountingConstants.binary_lower_all :
∀ {T : ℕ} {μ r : ℝ},
  0 < μ →
    μ ≤ 1 →
      32 ≤ Real.log (μ * ↑T) →
        ∀
          {M :
            DPTheory.ExactContinualCountingConstants.Bits T →
              MeasureTheory.Measure (DPTheory.ExactContinualCountingConstants.Stream T)},
          DPTheory.ProbZCDP M DPTheory.ExactContinualCountingConstants.bitAdj (μ ^ 2 / 2) ∨
              DPTheory.ProbFDP M DPTheory.ExactContinualCountingConstants.bitAdj
                (DPTheory.Paper03.gaussianTradeoff μ) →
            DPTheory.ExactContinualCountingConstants.AvgAtMost M
                DPTheory.ExactContinualCountingConstants.count r →
              (DPTheory.ExactContinualCountingConstants.center (μ * ↑T) - 360) /
                  DPTheory.ExactContinualCountingConstants.noiseScale μ ≤
                r
```

### `DPTheory.ExactContinualCountingConstants.risks_bounds` (`theorem`, L2542)

```lean
theorem DPTheory.ExactContinualCountingConstants.risks_bounds :
∀ {T : ℕ} {X : Type} {d : DPTheory.ExactContinualCountingConstants.Model} {μ lo hi : ℝ}
  {q : (Fin T → X) → DPTheory.ExactContinualCountingConstants.Stream T}
  {A : (Fin T → X) → (Fin T → X) → Prop}
  {M : (Fin T → X) → MeasureTheory.Measure (DPTheory.ExactContinualCountingConstants.Stream T)},
  DPTheory.ExactContinualCountingConstants.Attains M q A μ hi →
    (d.unbiased = true →
        ∀ (x : Fin T → X) (i : Fin T),
          ∫ (y : DPTheory.ExactContinualCountingConstants.Stream T), y i ∂M x = q x i) →
      (∀
          (N :
            (Fin T → X) → MeasureTheory.Measure (DPTheory.ExactContinualCountingConstants.Stream T))
          (r : ℝ),
          DPTheory.ProbZCDP N A (μ ^ 2 / 2) ∨
              DPTheory.ProbFDP N A (DPTheory.Paper03.gaussianTradeoff μ) →
            DPTheory.ExactContinualCountingConstants.AvgAtMost N q r →
              (d.unbiased = true →
                  ∀ (x : Fin T → X) (i : Fin T),
                    ∫ (y : DPTheory.ExactContinualCountingConstants.Stream T), y i ∂N x = q x i) →
                lo ≤ r) →
        lo ≤ DPTheory.ExactContinualCountingConstants.minimax d μ q A ∧
          DPTheory.ExactContinualCountingConstants.minimax d μ q A ≤ hi
```

### `DPTheory.ExactContinualCountingConstants.separation_interval` (`theorem`, L2617)

```lean
theorem DPTheory.ExactContinualCountingConstants.separation_interval :
∀ {T : ℕ} (d : DPTheory.ExactContinualCountingConstants.Model) {μ : ℝ},
  0 < μ →
    μ < 1 →
      32 ≤ Real.log (μ * ↑T) →
        have gain :=
          μ *
            (DPTheory.ExactContinualCountingConstants.bitRisk
                { gdp := d.gdp, maxError := d.maxError, online := d.online, unbiased := true } μ T -
              DPTheory.ExactContinualCountingConstants.bitRisk
                { gdp := d.gdp, maxError := d.maxError, online := d.online, unbiased := false } μ
                T);
        have target := Real.log (Real.log (μ * ↑T)) / (2 * Real.pi) + Real.log (1 / μ) / Real.pi;
        |gain - target| ≤ 363 + μ ^ 2 * Real.log ↑T
```

### `DPTheory.ExactContinualCountingConstants.gdp_uniform` (`theorem`, L3375)

```lean
theorem DPTheory.ExactContinualCountingConstants.gdp_uniform :
∀ {T : ℕ} {μ α C r : ℝ},
  0 < α →
    α ^ 2 ≤ C →
      1 ≤ Real.log (α * ↑T) →
        α ≤ 8 * √(Real.log (α * ↑T)) →
          DPTheory.ExactContinualCountingConstants.gaussTri μ * (4 + C) ≤ 4 * C →
            ∀
              {M :
                DPTheory.ExactContinualCountingConstants.Bits T →
                  MeasureTheory.Measure (DPTheory.ExactContinualCountingConstants.Stream T)},
              DPTheory.ProbFDP M DPTheory.ExactContinualCountingConstants.bitAdj
                  (DPTheory.Paper03.gaussianTradeoff μ) →
                DPTheory.ExactContinualCountingConstants.AvgAtMost M
                    DPTheory.ExactContinualCountingConstants.count r →
                  (DPTheory.ExactContinualCountingConstants.center (α * ↑T) - 500) / √C ≤ r
```

### `DPTheory.ExactContinualCountingConstants.gdp_separation_interval` (`theorem`, L3417)

```lean
theorem DPTheory.ExactContinualCountingConstants.gdp_separation_interval :
∀ {T : ℕ} (d : DPTheory.ExactContinualCountingConstants.Model),
  d.gdp = true →
    ∀ {μ : ℝ},
      0 < μ →
        μ ≤ 1 / 10 →
          32 ≤ Real.log (μ * ↑T) →
            have gain :=
              μ *
                (DPTheory.ExactContinualCountingConstants.bitRisk
                    { gdp := d.gdp, maxError := d.maxError, online := d.online, unbiased := true } μ
                    T -
                  DPTheory.ExactContinualCountingConstants.bitRisk
                    { gdp := d.gdp, maxError := d.maxError, online := d.online, unbiased := false }
                    μ T);
            have target :=
              Real.log (Real.log (μ * ↑T)) / (2 * Real.pi) + Real.log (1 / μ) / Real.pi;
            |gain - target| ≤ 503 + 3000 * μ ^ 4 * Real.log ↑T
```

### `DPTheory.ExactContinualCountingConstants.finite_factor_comparison` (`theorem`, L3543)

```lean
theorem DPTheory.ExactContinualCountingConstants.finite_factor_comparison :
∀ {T m : ℕ},
  0 < T →
    ∀ (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ),
      L * R = DPTheory.Paper09.prefixSum T →
        ∀ {ρ : ℝ},
          0 < ρ →
            ∀ {v : NNReal},
              DPTheory.ProbZCDP (DPTheory.Paper09.dpMFReleaseMech L R v)
                  DPTheory.Paper09.SingleEntryAdj ρ →
                ∀ {c ε : ℝ},
                  0 < ε →
                    1 ≤ Real.log ↑T →
                      2 * ρ * Real.pi ^ 2 * c * Real.log ↑T ^ 3 < ε ^ 2 * (Real.log ↑T - 1) ^ 2 →
                        c * Real.log ↑T ^ 3 / ε ^ 2 < DPTheory.Paper09.calibratedFrobRMSE L v ^ 2 ∧
                          c * Real.log ↑T ^ 3 / ε ^ 2 < DPTheory.Paper09.calibratedInfRMSE L v ^ 2
```

### `DPTheory.ExactContinualCountingConstants.repaired_second_order_gdp` (`theorem`, L3922)

```lean
theorem DPTheory.ExactContinualCountingConstants.repaired_second_order_gdp :
∀ {T : ℕ} {μ r : ℝ},
  0 < μ →
    Real.exp 1 ≤ √(DPTheory.ExactContinualCountingConstants.exactGDP μ) * ↑T →
      2 ≤
          ⌈2 * Real.pi *
              √(Real.log (√(DPTheory.ExactContinualCountingConstants.exactGDP μ) * ↑T) /
                  DPTheory.ExactContinualCountingConstants.exactGDP μ)⌉₊ →
        ∀
          {M :
            DPTheory.ExactContinualCountingConstants.Bits T →
              MeasureTheory.Measure (DPTheory.ExactContinualCountingConstants.Stream T)},
          DPTheory.ProbFDP M DPTheory.ExactContinualCountingConstants.bitAdj
              (DPTheory.Paper03.gaussianTradeoff μ) →
            DPTheory.ExactContinualCountingConstants.AvgAtMost M
                DPTheory.ExactContinualCountingConstants.count r →
              DPTheory.ExactContinualCountingConstants.proposed
                  (√(DPTheory.ExactContinualCountingConstants.exactGDP μ) * ↑T)
                  (DPTheory.ExactContinualCountingConstants.exactGDP μ) 500 ≤
                r
```

### `DPTheory.ExactContinualCountingConstants.repaired_second_order_zcdp` (`theorem`, L3934)

```lean
theorem DPTheory.ExactContinualCountingConstants.repaired_second_order_zcdp :
∀ {T : ℕ} {u r : ℝ},
  0 < u →
    Real.exp 1 ≤ √(DPTheory.ExactContinualCountingConstants.sharpC u) * ↑T →
      2 ≤
          ⌈2 * Real.pi *
              √(Real.log (√(DPTheory.ExactContinualCountingConstants.sharpC u) * ↑T) /
                  DPTheory.ExactContinualCountingConstants.sharpC u)⌉₊ →
        ∀
          {M :
            DPTheory.ExactContinualCountingConstants.Bits T →
              MeasureTheory.Measure (DPTheory.ExactContinualCountingConstants.Stream T)},
          DPTheory.ProbZCDP M DPTheory.ExactContinualCountingConstants.bitAdj
              (DPTheory.ExactContinualCountingConstants.budget u) →
            DPTheory.ExactContinualCountingConstants.AvgAtMost M
                DPTheory.ExactContinualCountingConstants.count r →
              DPTheory.ExactContinualCountingConstants.proposed
                  (√(DPTheory.ExactContinualCountingConstants.sharpC u) * ↑T)
                  (DPTheory.ExactContinualCountingConstants.sharpC u) 500 ≤
                r
```

## 3. Compiled Non-Vacuity Witnesses (1)

### `DPTheory.ExactContinualCountingConstants.concrete_both_privacy` (`theorem`, L2743)

```lean
theorem DPTheory.ExactContinualCountingConstants.concrete_both_privacy :
(∃ M,
    DPTheory.ExactContinualCountingConstants.Attains M
      DPTheory.ExactContinualCountingConstants.count DPTheory.ExactContinualCountingConstants.bitAdj
      (1 / 512)
      √(DPTheory.ExactContinualCountingConstants.mass 64 ^ 2 / (2 * (1 / 524288)) +
          (1024 / 2) ^ 2)) ∧
  ∀
    (M :
      DPTheory.ExactContinualCountingConstants.Bits 65536 →
        MeasureTheory.Measure (DPTheory.ExactContinualCountingConstants.Stream 65536)),
    DPTheory.ProbZCDP M DPTheory.ExactContinualCountingConstants.bitAdj (1 / 524288) ∨
        DPTheory.ProbFDP M DPTheory.ExactContinualCountingConstants.bitAdj
          (DPTheory.Paper03.gaussianTradeoff (1 / 512)) →
      ∀ (r : ℝ),
        DPTheory.ExactContinualCountingConstants.AvgAtMost M
            DPTheory.ExactContinualCountingConstants.count r →
          25 < r
```

## 4. Negative-Control / Anti-Gaming Theorems (4)

### `DPTheory.ExactContinualCountingConstants.secondOrder_counterexample` (`theorem`, L167)

```lean
theorem DPTheory.ExactContinualCountingConstants.secondOrder_counterexample :
∀ (K : ℝ) (N : ℕ),
  ∃ T u,
    N < T ∧
      0 < u ∧
        0 < DPTheory.ExactContinualCountingConstants.budget u ∧
          have C := DPTheory.ExactContinualCountingConstants.sharpC u;
          have L := √C * ↑T;
          1 < L ∧
            8 * Real.pi ≤ L / √(Real.log L) ∧
              2 ≤ ⌈2 * Real.pi * √(Real.log L / C)⌉₊ ∧
                DPTheory.ProbZCDP (DPTheory.ExactContinualCountingConstants.silent T)
                    DPTheory.ExactContinualCountingConstants.bitAdj
                    (DPTheory.ExactContinualCountingConstants.budget u) ∧
                  DPTheory.ExactContinualCountingConstants.Causal
                      (DPTheory.ExactContinualCountingConstants.silent T) ∧
                    DPTheory.ExactContinualCountingConstants.MaxAtMost
                        (DPTheory.ExactContinualCountingConstants.silent T)
                        DPTheory.ExactContinualCountingConstants.count ↑T ∧
                      DPTheory.ExactContinualCountingConstants.AvgAtMost
                          (DPTheory.ExactContinualCountingConstants.silent T)
                          DPTheory.ExactContinualCountingConstants.count ↑T ∧
                        ↑T < DPTheory.ExactContinualCountingConstants.proposed L C K
```

### `DPTheory.ExactContinualCountingConstants.reject_zero` (`theorem`, L1499)

```lean
theorem DPTheory.ExactContinualCountingConstants.reject_zero :
∀ (T : ℕ) (ρ : ℝ), ¬DPTheory.ProbZCDP (fun x => 0) DPTheory.ExactContinualCountingConstants.bitAdj ρ
```

### `DPTheory.ExactContinualCountingConstants.reject_exact` (`theorem`, L1503)

```lean
theorem DPTheory.ExactContinualCountingConstants.reject_exact :
∀ {T : ℕ},
  0 < T →
    ∀ (ρ : ℝ),
      ¬DPTheory.ProbZCDP
          (fun x => MeasureTheory.Measure.dirac (DPTheory.ExactContinualCountingConstants.count x))
          DPTheory.ExactContinualCountingConstants.bitAdj ρ
```

### `DPTheory.ExactContinualCountingConstants.reject_peek` (`theorem`, L1515)

```lean
theorem DPTheory.ExactContinualCountingConstants.reject_peek :
¬DPTheory.ExactContinualCountingConstants.Causal DPTheory.ExactContinualCountingConstants.peek
```

## 5. Index of Remaining Public Declarations (222)

| Line | Kind | Declaration |
|---:|---|---|
| L139 | `theorem` | `DPTheory.ExactContinualCountingConstants.MaxAtMost.avg` |
| L146 | `theorem` | `DPTheory.ExactContinualCountingConstants.silent_spec` |
| L225 | `def` | `DPTheory.ExactContinualCountingConstants.skew` |
| L228 | `theorem` | `DPTheory.ExactContinualCountingConstants.skew_apply` |
| L234 | `def` | `DPTheory.ExactContinualCountingConstants.energy` |
| L236 | `theorem` | `DPTheory.ExactContinualCountingConstants.energy_nn` |
| L239 | `theorem` | `DPTheory.ExactContinualCountingConstants.pairing` |
| L243 | `theorem` | `DPTheory.ExactContinualCountingConstants.skew_energy` |
| L274 | `theorem` | `DPTheory.ExactContinualCountingConstants.skew_op` |
| L283 | `theorem` | `DPTheory.ExactContinualCountingConstants.skew_pairing_lower` |
| L299 | `theorem` | `DPTheory.ExactContinualCountingConstants.sharp_lower` |
| L316 | `theorem` | `DPTheory.ExactContinualCountingConstants.wallis_identity` |
| L327 | `theorem` | `DPTheory.ExactContinualCountingConstants.coefficient_bound` |
| L339 | `theorem` | `DPTheory.ExactContinualCountingConstants.mass_pos` |
| L343 | `theorem` | `DPTheory.ExactContinualCountingConstants.mass_upper` |
| L358 | `theorem` | `DPTheory.ExactContinualCountingConstants.root_norms` |
| L405 | `theorem` | `DPTheory.ExactContinualCountingConstants.sharp_sandwich` |
| L415 | `theorem` | `DPTheory.ExactContinualCountingConstants.private_factor_lower` |
| L446 | `theorem` | `DPTheory.ExactContinualCountingConstants.instIsProbabilityMeasureForallFinRealNoise` |
| L449 | `theorem` | `DPTheory.ExactContinualCountingConstants.instIsProbabilityMeasureForallFinRealRootRelease` |
| L452 | `theorem` | `DPTheory.ExactContinualCountingConstants.root_private` |
| L460 | `def` | `DPTheory.ExactContinualCountingConstants.translate` |
| L462 | `theorem` | `DPTheory.ExactContinualCountingConstants.measurable_translate` |
| L465 | `theorem` | `DPTheory.ExactContinualCountingConstants.root_shift` |
| L470 | `theorem` | `DPTheory.ExactContinualCountingConstants.measurable_truncateAt` |
| L477 | `theorem` | `DPTheory.ExactContinualCountingConstants.translate_agree` |
| L487 | `theorem` | `DPTheory.ExactContinualCountingConstants.root_causal` |
| L498 | `theorem` | `DPTheory.ExactContinualCountingConstants.row_mean` |
| L532 | `theorem` | `DPTheory.ExactContinualCountingConstants.row_moments` |
| L565 | `theorem` | `DPTheory.ExactContinualCountingConstants.row_bound` |
| L570 | `theorem` | `DPTheory.ExactContinualCountingConstants.root_error` |
| L603 | `theorem` | `DPTheory.ExactContinualCountingConstants.measurable_expand` |
| L610 | `theorem` | `DPTheory.ExactContinualCountingConstants.aggregate_adj` |
| L627 | `theorem` | `DPTheory.ExactContinualCountingConstants.block_private` |
| L633 | `theorem` | `DPTheory.ExactContinualCountingConstants.block_causal` |
| L662 | `def` | `DPTheory.ExactContinualCountingConstants.completed` |
| L665 | `theorem` | `DPTheory.ExactContinualCountingConstants.completed_eq` |
| L677 | `theorem` | `DPTheory.ExactContinualCountingConstants.block_bias` |
| L698 | `theorem` | `DPTheory.ExactContinualCountingConstants.block_error` |
| L736 | `theorem` | `DPTheory.ExactContinualCountingConstants.score_bound` |
| L794 | `theorem` | `DPTheory.ExactContinualCountingConstants.sum_slices` |
| L839 | `theorem` | `DPTheory.ExactContinualCountingConstants.total_ge` |
| L852 | `def` | `DPTheory.ExactContinualCountingConstants.prevWeight` |
| L854 | `theorem` | `DPTheory.ExactContinualCountingConstants.weight_step` |
| L928 | `def` | `DPTheory.ExactContinualCountingConstants.slope` |
| L930 | `def` | `DPTheory.ExactContinualCountingConstants.direction` |
| L932 | `theorem` | `DPTheory.ExactContinualCountingConstants.direction_energy` |
| L942 | `theorem` | `DPTheory.ExactContinualCountingConstants.direction_mem` |
| L947 | `theorem` | `DPTheory.ExactContinualCountingConstants.direction_risk` |
| L957 | `theorem` | `DPTheory.ExactContinualCountingConstants.direction_step` |
| L1033 | `def` | `DPTheory.ExactContinualCountingConstants.asInt` |
| L1035 | `theorem` | `DPTheory.ExactContinualCountingConstants.int_step` |
| L1050 | `theorem` | `DPTheory.ExactContinualCountingConstants.remove_prior` |
| L1066 | `theorem` | `DPTheory.ExactContinualCountingConstants.optimize` |
| L1078 | `theorem` | `DPTheory.ExactContinualCountingConstants.error_mem` |
| L1084 | `theorem` | `DPTheory.ExactContinualCountingConstants.zcdp_two` |
| L1088 | `theorem` | `DPTheory.ExactContinualCountingConstants.integer_lower_orderTwo` |
| L1103 | `theorem` | `DPTheory.ExactContinualCountingConstants.integer_lower` |
| L1109 | `theorem` | `DPTheory.ExactContinualCountingConstants.finite_prior` |
| L1129 | `def` | `DPTheory.ExactContinualCountingConstants.pack` |
| L1133 | `def` | `DPTheory.ExactContinualCountingConstants.blockMean` |
| L1136 | `theorem` | `DPTheory.ExactContinualCountingConstants.pack_step` |
| L1161 | `theorem` | `DPTheory.ExactContinualCountingConstants.block_order` |
| L1172 | `def` | `DPTheory.ExactContinualCountingConstants.residual` |
| L1175 | `theorem` | `DPTheory.ExactContinualCountingConstants.residual_step` |
| L1190 | `theorem` | `DPTheory.ExactContinualCountingConstants.mean_energy` |
| L1205 | `theorem` | `DPTheory.ExactContinualCountingConstants.residual_mem` |
| L1211 | `theorem` | `DPTheory.ExactContinualCountingConstants.residual_risk` |
| L1248 | `def` | `DPTheory.ExactContinualCountingConstants.pulse` |
| L1250 | `theorem` | `DPTheory.ExactContinualCountingConstants.pulse_step` |
| L1259 | `theorem` | `DPTheory.ExactContinualCountingConstants.unbiased_lower_orderTwo` |
| L1301 | `theorem` | `DPTheory.ExactContinualCountingConstants.unbiased_lower` |
| L1310 | `theorem` | `DPTheory.ExactContinualCountingConstants.partition_mono` |
| L1313 | `theorem` | `DPTheory.ExactContinualCountingConstants.partition_size` |
| L1350 | `theorem` | `DPTheory.ExactContinualCountingConstants.log_blocks` |
| L1409 | `theorem` | `DPTheory.ExactContinualCountingConstants.denominator_bound` |
| L1523 | `theorem` | `DPTheory.ExactContinualCountingConstants.full_count` |
| L1528 | `theorem` | `DPTheory.ExactContinualCountingConstants.independent_lower` |
| L1560 | `theorem` | `DPTheory.ExactContinualCountingConstants.concrete_lower` |
| L1575 | `theorem` | `DPTheory.ExactContinualCountingConstants.concrete_upper` |
| L1624 | `theorem` | `DPTheory.ExactContinualCountingConstants.gap_nonneg` |
| L1627 | `theorem` | `DPTheory.ExactContinualCountingConstants.gap_integrable` |
| L1631 | `theorem` | `DPTheory.ExactContinualCountingConstants.gap_attained` |
| L1647 | `theorem` | `DPTheory.ExactContinualCountingConstants.gap_dominates` |
| L1657 | `theorem` | `DPTheory.ExactContinualCountingConstants.gap_iff` |
| L1676 | `theorem` | `DPTheory.ExactContinualCountingConstants.triangle_area` |
| L1695 | `theorem` | `DPTheory.ExactContinualCountingConstants.integrated_gap` |
| L1717 | `theorem` | `DPTheory.ExactContinualCountingConstants.tradeoff_second_moment` |
| L1733 | `theorem` | `DPTheory.ExactContinualCountingConstants.ac_of_tradeoff_one` |
| L1754 | `theorem` | `DPTheory.ExactContinualCountingConstants.gdp_order_two` |
| L1780 | `theorem` | `DPTheory.ExactContinualCountingConstants.gdp_two` |
| L1787 | `theorem` | `DPTheory.ExactContinualCountingConstants.integer_lower_gdp` |
| L1801 | `theorem` | `DPTheory.ExactContinualCountingConstants.unbiased_lower_gdp` |
| L1820 | `theorem` | `DPTheory.ExactContinualCountingConstants.gaussian_antitone` |
| L1833 | `theorem` | `DPTheory.ExactContinualCountingConstants.affine_gaussian` |
| L1868 | `theorem` | `DPTheory.ExactContinualCountingConstants.root_gdp` |
| L1880 | `theorem` | `DPTheory.ExactContinualCountingConstants.block_gdp` |
| L1891 | `theorem` | `DPTheory.ExactContinualCountingConstants.gdp_approx` |
| L1905 | `theorem` | `DPTheory.ExactContinualCountingConstants.bell_summable` |
| L1918 | `theorem` | `DPTheory.ExactContinualCountingConstants.theta_pos` |
| L1921 | `theorem` | `DPTheory.ExactContinualCountingConstants.theta_le` |
| L1963 | `theorem` | `DPTheory.ExactContinualCountingConstants.theta_int` |
| L1976 | `theorem` | `DPTheory.ExactContinualCountingConstants.lattice_pos` |
| L1979 | `theorem` | `DPTheory.ExactContinualCountingConstants.lattice_term` |
| L1994 | `theorem` | `DPTheory.ExactContinualCountingConstants.lattice_renyi` |
| L2024 | `theorem` | `DPTheory.ExactContinualCountingConstants.instIsProbabilityMeasureForallFinIntDiscreteEncoder` |
| L2028 | `theorem` | `DPTheory.ExactContinualCountingConstants.discrete_private` |
| L2043 | `theorem` | `DPTheory.ExactContinualCountingConstants.lattice_translate` |
| L2058 | `theorem` | `DPTheory.ExactContinualCountingConstants.discrete_count_spec` |
| L2086 | `theorem` | `DPTheory.ExactContinualCountingConstants.leading_crossover` |
| L2102 | `theorem` | `DPTheory.ExactContinualCountingConstants.measurable_crop` |
| L2105 | `theorem` | `DPTheory.ExactContinualCountingConstants.pad_adj` |
| L2114 | `theorem` | `DPTheory.ExactContinualCountingConstants.pad_count` |
| L2129 | `theorem` | `DPTheory.ExactContinualCountingConstants.restrict_private` |
| L2137 | `theorem` | `DPTheory.ExactContinualCountingConstants.restrict_risk` |
| L2160 | `def` | `DPTheory.ExactContinualCountingConstants.ragged` |
| L2163 | `theorem` | `DPTheory.ExactContinualCountingConstants.ragged_mono` |
| L2166 | `theorem` | `DPTheory.ExactContinualCountingConstants.ragged_size` |
| L2187 | `def` | `DPTheory.ExactContinualCountingConstants.scale` |
| L2190 | `theorem` | `DPTheory.ExactContinualCountingConstants.scale_spec` |
| L2203 | `theorem` | `DPTheory.ExactContinualCountingConstants.block_geometry` |
| L2269 | `theorem` | `DPTheory.ExactContinualCountingConstants.center_range` |
| L2285 | `theorem` | `DPTheory.ExactContinualCountingConstants.integer_upper` |
| L2325 | `theorem` | `DPTheory.ExactContinualCountingConstants.binary_upper_all` |
| L2363 | `theorem` | `DPTheory.ExactContinualCountingConstants.scale_pos` |
| L2366 | `theorem` | `DPTheory.ExactContinualCountingConstants.scale_ge` |
| L2372 | `theorem` | `DPTheory.ExactContinualCountingConstants.prior_correction` |
| L2398 | `theorem` | `DPTheory.ExactContinualCountingConstants.binary_lower_all_orderTwo` |
| L2458 | `def` | `DPTheory.ExactContinualCountingConstants.analyticDelta` |
| L2461 | `theorem` | `DPTheory.ExactContinualCountingConstants.gaussian_gap` |
| L2503 | `theorem` | `DPTheory.ExactContinualCountingConstants.exact_calibration` |
| L2509 | `theorem` | `DPTheory.ExactContinualCountingConstants.Attains.approx` |
| L2561 | `theorem` | `DPTheory.ExactContinualCountingConstants.int_interval` |
| L2570 | `theorem` | `DPTheory.ExactContinualCountingConstants.biased_interval` |
| L2577 | `def` | `DPTheory.ExactContinualCountingConstants.toInt` |
| L2579 | `theorem` | `DPTheory.ExactContinualCountingConstants.toInt_adj` |
| L2583 | `theorem` | `DPTheory.ExactContinualCountingConstants.toInt_eq` |
| L2590 | `theorem` | `DPTheory.ExactContinualCountingConstants.unbiased_interval` |
| L2605 | `theorem` | `DPTheory.ExactContinualCountingConstants.scale_ratio` |
| L2655 | `theorem` | `DPTheory.ExactContinualCountingConstants.asymptotic_sandwich` |
| L2679 | `theorem` | `DPTheory.ExactContinualCountingConstants.integer_leading` |
| L2696 | `theorem` | `DPTheory.ExactContinualCountingConstants.binary_leading` |
| L2721 | `theorem` | `DPTheory.ExactContinualCountingConstants.concrete_binary_floor` |
| L2778 | `theorem` | `DPTheory.ExactContinualCountingConstants.tri_int` |
| L2794 | `theorem` | `DPTheory.ExactContinualCountingConstants.tilt_area` |
| L2834 | `theorem` | `DPTheory.ExactContinualCountingConstants.triangular_transfer` |
| L2867 | `theorem` | `DPTheory.ExactContinualCountingConstants.gaussian_moment` |
| L2894 | `theorem` | `DPTheory.ExactContinualCountingConstants.gaussian_triangular_bound` |
| L2938 | `theorem` | `DPTheory.ExactContinualCountingConstants.tri_score` |
| L2958 | `theorem` | `DPTheory.ExactContinualCountingConstants.centered_moment` |
| L2967 | `theorem` | `DPTheory.ExactContinualCountingConstants.symmetric_score` |
| L3021 | `def` | `DPTheory.ExactContinualCountingConstants.node` |
| L3023 | `def` | `DPTheory.ExactContinualCountingConstants.edges` |
| L3025 | `theorem` | `DPTheory.ExactContinualCountingConstants.node_sum` |
| L3043 | `theorem` | `DPTheory.ExactContinualCountingConstants.edges_ge` |
| L3056 | `theorem` | `DPTheory.ExactContinualCountingConstants.symmetric_slice` |
| L3095 | `theorem` | `DPTheory.ExactContinualCountingConstants.symmetric_box` |
| L3153 | `theorem` | `DPTheory.ExactContinualCountingConstants.sym_binary` |
| L3173 | `theorem` | `DPTheory.ExactContinualCountingConstants.wide_geometry` |
| L3231 | `theorem` | `DPTheory.ExactContinualCountingConstants.uniform_symmetric_lower` |
| L3293 | `theorem` | `DPTheory.ExactContinualCountingConstants.symmetric_unbiased` |
| L3349 | `def` | `DPTheory.ExactContinualCountingConstants.fourthC` |
| L3351 | `theorem` | `DPTheory.ExactContinualCountingConstants.fourth_bound` |
| L3365 | `theorem` | `DPTheory.ExactContinualCountingConstants.gdp_pair_bound` |
| L3390 | `theorem` | `DPTheory.ExactContinualCountingConstants.gdp_risk_lower` |
| L3472 | `def` | `DPTheory.ExactContinualCountingConstants.akCost` |
| L3473 | `def` | `DPTheory.ExactContinualCountingConstants.signed19Cost` |
| L3474 | `def` | `DPTheory.ExactContinualCountingConstants.binaryCost` |
| L3479 | `theorem` | `DPTheory.ExactContinualCountingConstants.explicit_crossovers` |
| L3485 | `theorem` | `DPTheory.ExactContinualCountingConstants.log19_bounds` |
| L3492 | `theorem` | `DPTheory.ExactContinualCountingConstants.crossover_decimals` |
| L3507 | `theorem` | `DPTheory.ExactContinualCountingConstants.concrete_binary_crossover` |
| L3520 | `theorem` | `DPTheory.ExactContinualCountingConstants.concrete_fourth_order` |
| L3566 | `theorem` | `DPTheory.ExactContinualCountingConstants.moment_bound` |
| L3598 | `theorem` | `DPTheory.ExactContinualCountingConstants.klDiv_le_of_forall_renyiDiv_le` |
| L3717 | `theorem` | `DPTheory.ExactContinualCountingConstants.denom_pos` |
| L3723 | `theorem` | `DPTheory.ExactContinualCountingConstants.kernel_cont` |
| L3727 | `theorem` | `DPTheory.ExactContinualCountingConstants.kernel_area` |
| L3748 | `theorem` | `DPTheory.ExactContinualCountingConstants.entropy_tangent` |
| L3777 | `theorem` | `DPTheory.ExactContinualCountingConstants.contrast_identity` |
| L3786 | `theorem` | `DPTheory.ExactContinualCountingConstants.tanh_contrast` |
| L3793 | `theorem` | `DPTheory.ExactContinualCountingConstants.zcdp_pair_bound` |
| L3855 | `theorem` | `DPTheory.ExactContinualCountingConstants.gaussTri_range` |
| L3898 | `theorem` | `DPTheory.ExactContinualCountingConstants.exactGDP_spec` |
| L3905 | `theorem` | `DPTheory.ExactContinualCountingConstants.sharp_pos` |
| L3910 | `theorem` | `DPTheory.ExactContinualCountingConstants.repaired_geometry` |
| L3957 | `theorem` | `DPTheory.ExactContinualCountingConstants.integer_symmetric_lower` |
| L3983 | `theorem` | `DPTheory.ExactContinualCountingConstants.integer_exact_gdp` |
| L3992 | `theorem` | `DPTheory.ExactContinualCountingConstants.integer_exact_zcdp` |
| L4009 | `def` | `DPTheory.ExactContinualCountingConstants.latticeMSE` |
| L4012 | `theorem` | `DPTheory.ExactContinualCountingConstants.theta_limit` |
| L4030 | `theorem` | `DPTheory.ExactContinualCountingConstants.lattice_limit` |
| L4083 | `theorem` | `DPTheory.ExactContinualCountingConstants.budget_limits` |
| L4110 | `theorem` | `DPTheory.ExactContinualCountingConstants.discrete_gaussian_factor` |
| L4124 | `def` | `DPTheory.ExactContinualCountingConstants.overlapKernel` |
| L4125 | `def` | `DPTheory.ExactContinualCountingConstants.atten` |
| L4126 | `def` | `DPTheory.ExactContinualCountingConstants.overlap` |
| L4128 | `def` | `DPTheory.ExactContinualCountingConstants.roundTail` |
| L4130 | `theorem` | `DPTheory.ExactContinualCountingConstants.atten_limit` |
| L4134 | `theorem` | `DPTheory.ExactContinualCountingConstants.atten_le` |
| L4137 | `theorem` | `DPTheory.ExactContinualCountingConstants.overlap_limit` |
| L4161 | `theorem` | `DPTheory.ExactContinualCountingConstants.roundTail_limit` |
| L4206 | `def` | `DPTheory.ExactContinualCountingConstants.edgeDensity` |
| L4208 | `theorem` | `DPTheory.ExactContinualCountingConstants.density_shift` |
| L4217 | `theorem` | `DPTheory.ExactContinualCountingConstants.affine_integral` |
| L4223 | `theorem` | `DPTheory.ExactContinualCountingConstants.overlap_identity` |
| L4274 | `def` | `DPTheory.ExactContinualCountingConstants.roundNoise` |
| L4276 | `def` | `DPTheory.ExactContinualCountingConstants.roundedMSE` |
| L4278 | `theorem` | `DPTheory.ExactContinualCountingConstants.roundPlus_identity` |
| L4297 | `theorem` | `DPTheory.ExactContinualCountingConstants.rounded_identity` |
| L4326 | `theorem` | `DPTheory.ExactContinualCountingConstants.edgeDensity_limit` |
| L4342 | `theorem` | `DPTheory.ExactContinualCountingConstants.rounded_gaussian_factor` |
| L4372 | `theorem` | `DPTheory.ExactContinualCountingConstants.measurable_round_div` |
| L4379 | `theorem` | `DPTheory.ExactContinualCountingConstants.rounded_private` |
| L4396 | `theorem` | `DPTheory.ExactContinualCountingConstants.round_ae` |
| L4430 | `theorem` | `DPTheory.ExactContinualCountingConstants.round_moments` |
| L4461 | `theorem` | `DPTheory.ExactContinualCountingConstants.lattice_moments` |
| L4529 | `theorem` | `DPTheory.ExactContinualCountingConstants.sign_image_moments` |
| L4587 | `theorem` | `DPTheory.ExactContinualCountingConstants.discrete_sign_release` |
| L4601 | `theorem` | `DPTheory.ExactContinualCountingConstants.rounded_sign_release` |
| L4630 | `theorem` | `DPTheory.ExactContinualCountingConstants.strict_fourth_order` |
| L4678 | `theorem` | `DPTheory.ExactContinualCountingConstants.concrete_binary_factor` |
