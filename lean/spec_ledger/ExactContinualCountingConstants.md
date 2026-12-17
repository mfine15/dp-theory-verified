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
| Headline Transitive Local Defs Included | 91 / 91 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 1 |
| Negative-Control / Anti-Gaming Theorems | 4 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (92)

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

### `DPTheory.ExactContinualCountingConstants.skew` (`def`, L225)

```lean
def DPTheory.ExactContinualCountingConstants.skew :
(T : ℕ) → Matrix (Fin T) (Fin T) ℝ
:=
fun T => DPTheory.Paper09.hilbertWitness T - 1
```

### `DPTheory.ExactContinualCountingConstants.energy` (`def`, L234)

```lean
def DPTheory.ExactContinualCountingConstants.energy :
{T : ℕ} → DPTheory.ExactContinualCountingConstants.Stream T → ℝ
:=
fun {T} x => ∑ i, x i ^ 2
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

### `DPTheory.ExactContinualCountingConstants.translate` (`def`, L460)

```lean
def DPTheory.ExactContinualCountingConstants.translate :
{T : ℕ} →
  DPTheory.ExactContinualCountingConstants.Stream T →
    DPTheory.ExactContinualCountingConstants.Stream T → Fin T → ℝ
:=
fun {T} x z => (DPTheory.Paper09.prefixSum T).mulVec x + (DPTheory.Paper09.prefixSumSqrt T).mulVec z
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

### `DPTheory.ExactContinualCountingConstants.completed` (`def`, L662)

```lean
def DPTheory.ExactContinualCountingConstants.completed :
{T m : ℕ} → (Fin T → Fin m) → DPTheory.ExactContinualCountingConstants.Bits T → Fin T → ℝ
:=
fun {T m} p x t => ∑ j, if p j < p t then DPTheory.ExactContinualCountingConstants.embed x j else 0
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

### `DPTheory.ExactContinualCountingConstants.prevWeight` (`def`, L852)

```lean
def DPTheory.ExactContinualCountingConstants.prevWeight :
ℕ → ℕ → ℝ
:=
fun n k => ↑(min k (4 * n + 2 - k)) ^ 2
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

### `DPTheory.ExactContinualCountingConstants.slope` (`def`, L928)

```lean
def DPTheory.ExactContinualCountingConstants.slope :
(T : ℕ) → Fin T → ℝ
:=
fun T j =>
  ∑ i, DPTheory.ExactContinualCountingConstants.skew T i j * DPTheory.Paper09.prefixSum T i j
```

### `DPTheory.ExactContinualCountingConstants.direction` (`def`, L930)

```lean
def DPTheory.ExactContinualCountingConstants.direction :
{T : ℕ} → ℝ → Fin T → DPTheory.ExactContinualCountingConstants.Stream T → ℝ
:=
fun {T} s j z => s * ∑ i, DPTheory.ExactContinualCountingConstants.skew T i j * z i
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

### `DPTheory.ExactContinualCountingConstants.asInt` (`def`, L1033)

```lean
def DPTheory.ExactContinualCountingConstants.asInt :
{T n : ℕ} →
  DPTheory.ExactContinualCountingConstants.Box T n →
    DPTheory.ExactContinualCountingConstants.Integers T
:=
fun {T n} x i => ↑↑(x i)
```

### `DPTheory.ExactContinualCountingConstants.pack` (`def`, L1129)

```lean
def DPTheory.ExactContinualCountingConstants.pack :
{m n : ℕ} →
  DPTheory.ExactContinualCountingConstants.Box m n →
    DPTheory.ExactContinualCountingConstants.Bits (m * (4 * n))
:=
fun {m n} x t =>
  have z := finProdFinEquiv.symm t;
  decide (↑z.2 < ↑(x z.1))
```

### `DPTheory.ExactContinualCountingConstants.blockMean` (`def`, L1133)

```lean
def DPTheory.ExactContinualCountingConstants.blockMean :
(m b : ℕ) →
  DPTheory.ExactContinualCountingConstants.Stream (m * b) →
    DPTheory.ExactContinualCountingConstants.Stream m
:=
fun m b z i => (↑b)⁻¹ * ∑ r, z (finProdFinEquiv (i, r))
```

### `DPTheory.ExactContinualCountingConstants.residual` (`def`, L1172)

```lean
def DPTheory.ExactContinualCountingConstants.residual :
{m n : ℕ} →
  DPTheory.ExactContinualCountingConstants.Box m n →
    DPTheory.ExactContinualCountingConstants.Stream (m * (4 * n)) →
      DPTheory.ExactContinualCountingConstants.Stream m
:=
fun {m n} x y =>
  DPTheory.ExactContinualCountingConstants.blockMean m (4 * n)
    (y -
      DPTheory.ExactContinualCountingConstants.count
        (DPTheory.ExactContinualCountingConstants.pack x))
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

### `DPTheory.ExactContinualCountingConstants.pulse` (`def`, L1248)

```lean
def DPTheory.ExactContinualCountingConstants.pulse :
{T : ℕ} → Fin T → DPTheory.ExactContinualCountingConstants.Bits T
:=
fun {T} j i => decide (i = j)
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

### `DPTheory.ExactContinualCountingConstants.ragged` (`def`, L2160)

```lean
def DPTheory.ExactContinualCountingConstants.ragged :
(T b : ℕ) → 0 < b → Fin T → Fin (T / b + 1)
:=
fun T b _hb t => ⟨↑t / b, ⋯⟩
```

### `DPTheory.ExactContinualCountingConstants.scale` (`def`, L2187)

```lean
def DPTheory.ExactContinualCountingConstants.scale :
ℝ → ℕ → ℕ
:=
fun μ T => ⌊√(Real.log (μ * ↑T)) / μ⌋₊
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

### `DPTheory.ExactContinualCountingConstants.analyticDelta` (`def`, L2458)

```lean
def DPTheory.ExactContinualCountingConstants.analyticDelta :
ℝ → ℝ → ℝ
:=
fun μ ε =>
  DPTheory.Paper03.stdNormalCDF (μ / 2 - ε / μ) -
    Real.exp ε * DPTheory.Paper03.stdNormalCDF (-μ / 2 - ε / μ)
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

### `DPTheory.ExactContinualCountingConstants.toInt` (`def`, L2577)

```lean
def DPTheory.ExactContinualCountingConstants.toInt :
{T : ℕ} →
  DPTheory.ExactContinualCountingConstants.Bits T →
    DPTheory.ExactContinualCountingConstants.Integers T
:=
fun {T} x i => if x i = true then 1 else 0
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

### `DPTheory.ExactContinualCountingConstants.node` (`def`, L3021)

```lean
def DPTheory.ExactContinualCountingConstants.node :
ℕ → ℕ → ℝ
:=
fun n k =>
  (DPTheory.ExactContinualCountingConstants.prevWeight n k +
      if k < 4 * n then DPTheory.ExactContinualCountingConstants.weight n k else 0) /
    2
```

### `DPTheory.ExactContinualCountingConstants.edges` (`def`, L3023)

```lean
def DPTheory.ExactContinualCountingConstants.edges :
ℕ → ℝ
:=
fun n => ∑ k ∈ Finset.range (4 * n), DPTheory.ExactContinualCountingConstants.weight n k
```

### `DPTheory.ExactContinualCountingConstants.fourthC` (`def`, L3349)

```lean
def DPTheory.ExactContinualCountingConstants.fourthC :
ℝ → ℝ
:=
fun μ => μ ^ 2 + 3000 * (μ ^ 2) ^ 3
```

### `DPTheory.ExactContinualCountingConstants.akCost` (`def`, L3472)

```lean
def DPTheory.ExactContinualCountingConstants.akCost :
ℝ
:=
710e-4 / Real.log 2 ^ 3
```

### `DPTheory.ExactContinualCountingConstants.signed19Cost` (`def`, L3473)

```lean
def DPTheory.ExactContinualCountingConstants.signed19Cost :
ℝ
:=
(19 ^ 2 - 1) / (38 * Real.log 19 ^ 3)
```

### `DPTheory.ExactContinualCountingConstants.binaryCost` (`def`, L3474)

```lean
def DPTheory.ExactContinualCountingConstants.binaryCost :
ℝ
:=
1 / Real.log 2 ^ 3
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

### `DPTheory.ExactContinualCountingConstants.latticeMSE` (`def`, L4009)

```lean
def DPTheory.ExactContinualCountingConstants.latticeMSE :
ℝ → ℝ
:=
fun ρ =>
  (∑' (j : ℤ), ↑j ^ 2 * DPTheory.ExactContinualCountingConstants.bell ρ 0 j) /
    DPTheory.ExactContinualCountingConstants.theta ρ 0
```

### `DPTheory.ExactContinualCountingConstants.overlapKernel` (`def`, L4124)

```lean
def DPTheory.ExactContinualCountingConstants.overlapKernel :
ℝ → ℝ
:=
fun t => Real.exp t * (1 + Real.exp t ^ 2)⁻¹
```

### `DPTheory.ExactContinualCountingConstants.atten` (`def`, L4125)

```lean
def DPTheory.ExactContinualCountingConstants.atten :
ℝ → ℝ → ℝ
:=
fun μ t => Real.exp (-(2 * t ^ 2) / μ ^ 2)
```

### `DPTheory.ExactContinualCountingConstants.overlap` (`def`, L4126)

```lean
def DPTheory.ExactContinualCountingConstants.overlap :
ℝ → ℝ
:=
fun μ =>
  ∫ (t : ℝ),
    DPTheory.ExactContinualCountingConstants.overlapKernel t *
      DPTheory.ExactContinualCountingConstants.atten μ t
```

### `DPTheory.ExactContinualCountingConstants.stepCount` (`def`, L4127)

```lean
def DPTheory.ExactContinualCountingConstants.stepCount :
ℝ → ℝ → ℝ
:=
fun μ t => ↑⌊1 + 2 * t / μ ^ 2⌋₊
```

### `DPTheory.ExactContinualCountingConstants.roundTail` (`def`, L4128)

```lean
def DPTheory.ExactContinualCountingConstants.roundTail :
ℝ → ℝ
:=
fun μ =>
  ∫ (t : ℝ) in Set.Ioi 0,
    DPTheory.ExactContinualCountingConstants.stepCount μ t ^ 2 * Real.exp (-t) *
      DPTheory.ExactContinualCountingConstants.atten μ t
```

### `DPTheory.ExactContinualCountingConstants.edgeDensity` (`def`, L4206)

```lean
def DPTheory.ExactContinualCountingConstants.edgeDensity :
ℝ → ℝ
:=
fun μ => ProbabilityTheory.gaussianPDFReal 0 1 (μ / 2) * (2 / μ)
```

### `DPTheory.ExactContinualCountingConstants.roundPlus` (`def`, L4269)

```lean
def DPTheory.ExactContinualCountingConstants.roundPlus :
ℝ → ℝ → ℝ
:=
fun μ y => if μ / 2 < y then ↑⌊y / μ + 1 / 2⌋₊ else 0
```

### `DPTheory.ExactContinualCountingConstants.roundNoise` (`def`, L4274)

```lean
def DPTheory.ExactContinualCountingConstants.roundNoise :
ℝ → ℝ → ℝ
:=
fun μ y =>
  DPTheory.ExactContinualCountingConstants.roundPlus μ y -
    DPTheory.ExactContinualCountingConstants.roundPlus μ (-y)
```

### `DPTheory.ExactContinualCountingConstants.roundedMSE` (`def`, L4276)

```lean
def DPTheory.ExactContinualCountingConstants.roundedMSE :
ℝ → ℝ
:=
fun μ =>
  ∫ (y : ℝ),
    DPTheory.ExactContinualCountingConstants.roundNoise μ y ^ 2 ∂ProbabilityTheory.gaussianReal 0 1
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

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (212)

### `DPTheory.ExactContinualCountingConstants.MaxAtMost.avg` (`theorem`, L139)

```lean
theorem DPTheory.ExactContinualCountingConstants.MaxAtMost.avg :
∀ {T : ℕ} {X : Type}
  {M : X → MeasureTheory.Measure (DPTheory.ExactContinualCountingConstants.Stream T)}
  {q : X → DPTheory.ExactContinualCountingConstants.Stream T} {r : ℝ},
  DPTheory.ExactContinualCountingConstants.MaxAtMost M q r →
    DPTheory.ExactContinualCountingConstants.AvgAtMost M q r
```

### `DPTheory.ExactContinualCountingConstants.silent_spec` (`theorem`, L146)

```lean
theorem DPTheory.ExactContinualCountingConstants.silent_spec :
∀ (T : ℕ) {ρ : ℝ},
  0 ≤ ρ →
    DPTheory.ProbZCDP (DPTheory.ExactContinualCountingConstants.silent T)
        DPTheory.ExactContinualCountingConstants.bitAdj ρ ∧
      DPTheory.ExactContinualCountingConstants.Causal
          (DPTheory.ExactContinualCountingConstants.silent T) ∧
        DPTheory.ExactContinualCountingConstants.MaxAtMost
          (DPTheory.ExactContinualCountingConstants.silent T)
          DPTheory.ExactContinualCountingConstants.count ↑T
```

### `DPTheory.ExactContinualCountingConstants.skew_apply` (`theorem`, L228)

```lean
theorem DPTheory.ExactContinualCountingConstants.skew_apply :
∀ {T : ℕ} (i j : Fin T),
  DPTheory.ExactContinualCountingConstants.skew T i j =
    -DPTheory.ExactContinualCountingConstants.skew T j i
```

### `DPTheory.ExactContinualCountingConstants.energy_nn` (`theorem`, L236)

```lean
theorem DPTheory.ExactContinualCountingConstants.energy_nn :
∀ {T : ℕ} (x : DPTheory.ExactContinualCountingConstants.Stream T),
  0 ≤ DPTheory.ExactContinualCountingConstants.energy x
```

### `DPTheory.ExactContinualCountingConstants.pairing` (`theorem`, L239)

```lean
theorem DPTheory.ExactContinualCountingConstants.pairing :
∀ {T : ℕ} (A : Matrix (Fin T) (Fin T) ℝ) (x y : DPTheory.ExactContinualCountingConstants.Stream T),
  ∑ i, ∑ j, y i * A i j * x j = ∑ i, y i * A.mulVec x i
```

### `DPTheory.ExactContinualCountingConstants.skew_energy` (`theorem`, L243)

```lean
theorem DPTheory.ExactContinualCountingConstants.skew_energy :
∀ {T : ℕ} (x : DPTheory.ExactContinualCountingConstants.Stream T),
  DPTheory.ExactContinualCountingConstants.energy
      ((DPTheory.ExactContinualCountingConstants.skew T).mulVec x) ≤
    Real.pi ^ 2 * DPTheory.ExactContinualCountingConstants.energy x
```

### `DPTheory.ExactContinualCountingConstants.skew_op` (`theorem`, L274)

```lean
theorem DPTheory.ExactContinualCountingConstants.skew_op :
∀ (T : ℕ), DPTheory.Paper09.OpNormLe (DPTheory.ExactContinualCountingConstants.skew T) Real.pi
```

### `DPTheory.ExactContinualCountingConstants.skew_pairing_lower` (`theorem`, L283)

```lean
theorem DPTheory.ExactContinualCountingConstants.skew_pairing_lower :
∀ {T : ℕ},
  0 < T →
    ↑T * (Real.log ↑T - 1) ≤
      DPTheory.Paper09.frobInner (DPTheory.Paper09.prefixSum T)
        (DPTheory.ExactContinualCountingConstants.skew T)
```

### `DPTheory.ExactContinualCountingConstants.sharp_lower` (`theorem`, L299)

```lean
theorem DPTheory.ExactContinualCountingConstants.sharp_lower :
∀ {T : ℕ},
  0 < T → (Real.log ↑T - 1) / Real.pi ≤ DPTheory.Paper09.gammaF (DPTheory.Paper09.prefixSum T)
```

### `DPTheory.ExactContinualCountingConstants.wallis_identity` (`theorem`, L316)

```lean
theorem DPTheory.ExactContinualCountingConstants.wallis_identity :
∀ (n : ℕ), Real.Wallis.W n * DPTheory.Paper09.centralBinomCoeff n ^ 2 * (2 * ↑n + 1) = 1
```

### `DPTheory.ExactContinualCountingConstants.coefficient_bound` (`theorem`, L327)

```lean
theorem DPTheory.ExactContinualCountingConstants.coefficient_bound :
∀ (n : ℕ), DPTheory.Paper09.centralBinomCoeff n ^ 2 * Real.pi * ↑n ≤ 1
```

### `DPTheory.ExactContinualCountingConstants.mass_pos` (`theorem`, L339)

```lean
theorem DPTheory.ExactContinualCountingConstants.mass_pos :
∀ {T : ℕ}, 0 < T → 0 < DPTheory.ExactContinualCountingConstants.mass T
```

### `DPTheory.ExactContinualCountingConstants.mass_upper` (`theorem`, L343)

```lean
theorem DPTheory.ExactContinualCountingConstants.mass_upper :
∀ (T : ℕ), DPTheory.ExactContinualCountingConstants.mass T ≤ 1 + (1 + Real.log ↑T) / Real.pi
```

### `DPTheory.ExactContinualCountingConstants.root_norms` (`theorem`, L358)

```lean
theorem DPTheory.ExactContinualCountingConstants.root_norms :
∀ (T : ℕ),
  DPTheory.Paper09.normTwoToInf (DPTheory.Paper09.prefixSumSqrt T) ≤
      √(DPTheory.ExactContinualCountingConstants.mass T) ∧
    DPTheory.Paper09.normOneToTwo (DPTheory.Paper09.prefixSumSqrt T) ≤
      √(DPTheory.ExactContinualCountingConstants.mass T)
```

### `DPTheory.ExactContinualCountingConstants.sharp_sandwich` (`theorem`, L405)

```lean
theorem DPTheory.ExactContinualCountingConstants.sharp_sandwich :
∀ {T : ℕ},
  0 < T →
    (Real.log ↑T - 1) / Real.pi ≤ DPTheory.Paper09.gammaF (DPTheory.Paper09.prefixSum T) ∧
      DPTheory.Paper09.gammaF (DPTheory.Paper09.prefixSum T) ≤
          DPTheory.Paper09.gamma2 (DPTheory.Paper09.prefixSum T) ∧
        DPTheory.Paper09.gamma2 (DPTheory.Paper09.prefixSum T) ≤
            DPTheory.ExactContinualCountingConstants.mass T ∧
          DPTheory.ExactContinualCountingConstants.mass T ≤ 1 + (1 + Real.log ↑T) / Real.pi
```

### `DPTheory.ExactContinualCountingConstants.private_factor_lower` (`theorem`, L415)

```lean
theorem DPTheory.ExactContinualCountingConstants.private_factor_lower :
∀ {T m : ℕ},
  0 < T →
    ∀ (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ),
      L * R = DPTheory.Paper09.prefixSum T →
        ∀ {ρ : ℝ},
          0 < ρ →
            ∀ {v : NNReal},
              DPTheory.ProbZCDP (DPTheory.Paper09.dpMFReleaseMech L R v)
                  DPTheory.Paper09.SingleEntryAdj ρ →
                (Real.log ↑T - 1) / Real.pi / √(2 * ρ) ≤ DPTheory.Paper09.calibratedFrobRMSE L v ∧
                  (Real.log ↑T - 1) / Real.pi / √(2 * ρ) ≤ DPTheory.Paper09.calibratedInfRMSE L v
```

### `DPTheory.ExactContinualCountingConstants.instIsProbabilityMeasureForallFinRealNoise` (`theorem`, L446)

```lean
theorem DPTheory.ExactContinualCountingConstants.instIsProbabilityMeasureForallFinRealNoise :
∀ (T : ℕ) (v : NNReal),
  MeasureTheory.IsProbabilityMeasure (DPTheory.ExactContinualCountingConstants.noise T v)
```

### `DPTheory.ExactContinualCountingConstants.instIsProbabilityMeasureForallFinRealRootRelease` (`theorem`, L449)

```lean
theorem DPTheory.ExactContinualCountingConstants.instIsProbabilityMeasureForallFinRealRootRelease :
∀ {T : ℕ} (v : NNReal) (x : DPTheory.ExactContinualCountingConstants.Stream T),
  MeasureTheory.IsProbabilityMeasure (DPTheory.ExactContinualCountingConstants.rootRelease T v x)
```

### `DPTheory.ExactContinualCountingConstants.root_private` (`theorem`, L452)

```lean
theorem DPTheory.ExactContinualCountingConstants.root_private :
∀ {T : ℕ} {ρ : ℝ},
  0 < ρ →
    ∀ {v : NNReal},
      v ≠ 0 →
        DPTheory.ExactContinualCountingConstants.mass T / (2 * ρ) ≤ ↑v →
          DPTheory.ProbZCDP (DPTheory.ExactContinualCountingConstants.rootRelease T v)
            DPTheory.Paper09.SingleEntryAdj ρ
```

### `DPTheory.ExactContinualCountingConstants.measurable_translate` (`theorem`, L462)

```lean
theorem DPTheory.ExactContinualCountingConstants.measurable_translate :
∀ {T : ℕ} (x : DPTheory.ExactContinualCountingConstants.Stream T),
  Measurable (DPTheory.ExactContinualCountingConstants.translate x)
```

### `DPTheory.ExactContinualCountingConstants.root_shift` (`theorem`, L465)

```lean
theorem DPTheory.ExactContinualCountingConstants.root_shift :
∀ {T : ℕ} (v : NNReal) (x : DPTheory.ExactContinualCountingConstants.Stream T),
  DPTheory.ExactContinualCountingConstants.rootRelease T v x =
    MeasureTheory.Measure.map (DPTheory.ExactContinualCountingConstants.translate x)
      (DPTheory.ExactContinualCountingConstants.noise T v)
```

### `DPTheory.ExactContinualCountingConstants.measurable_truncateAt` (`theorem`, L470)

```lean
theorem DPTheory.ExactContinualCountingConstants.measurable_truncateAt :
∀ {T : ℕ} (t : Fin T), Measurable (DPTheory.ExactContinualCountingConstants.truncateAt t)
```

### `DPTheory.ExactContinualCountingConstants.translate_agree` (`theorem`, L477)

```lean
theorem DPTheory.ExactContinualCountingConstants.translate_agree :
∀ {T : ℕ} (x y z : DPTheory.ExactContinualCountingConstants.Stream T) (t : Fin T),
  (∀ i ≤ t, x i = y i) →
    DPTheory.ExactContinualCountingConstants.translate x z t =
      DPTheory.ExactContinualCountingConstants.translate y z t
```

### `DPTheory.ExactContinualCountingConstants.root_causal` (`theorem`, L487)

```lean
theorem DPTheory.ExactContinualCountingConstants.root_causal :
∀ (T : ℕ) (v : NNReal),
  DPTheory.ExactContinualCountingConstants.Causal
    (DPTheory.ExactContinualCountingConstants.rootRelease T v)
```

### `DPTheory.ExactContinualCountingConstants.row_mean` (`theorem`, L498)

```lean
theorem DPTheory.ExactContinualCountingConstants.row_mean :
∀ {T : ℕ} (L : Matrix (Fin T) (Fin T) ℝ) (v : NNReal) (i : Fin T),
  ∫ (z : Fin T → ℝ), L.mulVec z i ∂DPTheory.ExactContinualCountingConstants.noise T v = 0
```

### `DPTheory.ExactContinualCountingConstants.row_moments` (`theorem`, L532)

```lean
theorem DPTheory.ExactContinualCountingConstants.row_moments :
∀ {T : ℕ} (L : Matrix (Fin T) (Fin T) ℝ) (v : NNReal) (i : Fin T) (d : ℝ),
  MeasureTheory.Integrable (fun z => (L.mulVec z i + d) ^ 2)
      (DPTheory.ExactContinualCountingConstants.noise T v) ∧
    ∫ (z : Fin T → ℝ), (L.mulVec z i + d) ^ 2 ∂DPTheory.ExactContinualCountingConstants.noise T v =
      ↑v * DPTheory.Paper09.rowNormSq L i + d ^ 2
```

### `DPTheory.ExactContinualCountingConstants.row_bound` (`theorem`, L565)

```lean
theorem DPTheory.ExactContinualCountingConstants.row_bound :
∀ {T : ℕ} (i : Fin T),
  DPTheory.Paper09.rowNormSq (DPTheory.Paper09.prefixSumSqrt T) i ≤
    DPTheory.ExactContinualCountingConstants.mass T
```

### `DPTheory.ExactContinualCountingConstants.root_error` (`theorem`, L570)

```lean
theorem DPTheory.ExactContinualCountingConstants.root_error :
∀ (T : ℕ) (v : NNReal),
  DPTheory.ExactContinualCountingConstants.MaxAtMost
    (DPTheory.ExactContinualCountingConstants.rootRelease T v)
    (fun x => (DPTheory.Paper09.prefixSum T).mulVec x)
    √(↑v * DPTheory.ExactContinualCountingConstants.mass T)
```

### `DPTheory.ExactContinualCountingConstants.measurable_expand` (`theorem`, L603)

```lean
theorem DPTheory.ExactContinualCountingConstants.measurable_expand :
∀ {T m : ℕ} (p : Fin T → Fin m), Measurable (DPTheory.ExactContinualCountingConstants.expand p)
```

### `DPTheory.ExactContinualCountingConstants.aggregate_adj` (`theorem`, L610)

```lean
theorem DPTheory.ExactContinualCountingConstants.aggregate_adj :
∀ {T m : ℕ} (p : Fin T → Fin m) {x y : DPTheory.ExactContinualCountingConstants.Bits T},
  DPTheory.ExactContinualCountingConstants.bitAdj x y →
    DPTheory.Paper09.SingleEntryAdj (DPTheory.ExactContinualCountingConstants.aggregate p x)
      (DPTheory.ExactContinualCountingConstants.aggregate p y)
```

### `DPTheory.ExactContinualCountingConstants.block_private` (`theorem`, L627)

```lean
theorem DPTheory.ExactContinualCountingConstants.block_private :
∀ {T m : ℕ} (p : Fin T → Fin m) {ρ : ℝ},
  0 < ρ →
    ∀ {v : NNReal},
      v ≠ 0 →
        DPTheory.ExactContinualCountingConstants.mass m / (2 * ρ) ≤ ↑v →
          DPTheory.ProbZCDP (DPTheory.ExactContinualCountingConstants.Mblock p v)
            DPTheory.ExactContinualCountingConstants.bitAdj ρ
```

### `DPTheory.ExactContinualCountingConstants.block_causal` (`theorem`, L633)

```lean
theorem DPTheory.ExactContinualCountingConstants.block_causal :
∀ {T m : ℕ} {p : Fin T → Fin m},
  Monotone p →
    ∀ (v : NNReal),
      DPTheory.ExactContinualCountingConstants.Causal
        (DPTheory.ExactContinualCountingConstants.Mblock p v)
```

### `DPTheory.ExactContinualCountingConstants.completed_eq` (`theorem`, L665)

```lean
theorem DPTheory.ExactContinualCountingConstants.completed_eq :
∀ {T m : ℕ} (p : Fin T → Fin m) (x : DPTheory.ExactContinualCountingConstants.Bits T) (t : Fin T),
  ↑(p t) ≠ 0 →
    (DPTheory.Paper09.prefixSum m).mulVec (DPTheory.ExactContinualCountingConstants.aggregate p x)
        (DPTheory.ExactContinualCountingConstants.previous (p t)) =
      DPTheory.ExactContinualCountingConstants.completed p x t
```

### `DPTheory.ExactContinualCountingConstants.block_bias` (`theorem`, L677)

```lean
theorem DPTheory.ExactContinualCountingConstants.block_bias :
∀ {T m : ℕ} {p : Fin T → Fin m},
  Monotone p →
    ∀ (x : DPTheory.ExactContinualCountingConstants.Bits T) (t : Fin T),
      |DPTheory.ExactContinualCountingConstants.completed p x t +
              ↑(DPTheory.ExactContinualCountingConstants.partialBlock p t).card / 2 -
            DPTheory.ExactContinualCountingConstants.count x t| ≤
        ↑(DPTheory.ExactContinualCountingConstants.partialBlock p t).card / 2
```

### `DPTheory.ExactContinualCountingConstants.block_error` (`theorem`, L698)

```lean
theorem DPTheory.ExactContinualCountingConstants.block_error :
∀ {T m : ℕ} {p : Fin T → Fin m},
  Monotone p →
    ∀ (v : NNReal) {b : ℕ},
      (∀ (t : Fin T), (DPTheory.ExactContinualCountingConstants.partialBlock p t).card ≤ b) →
        DPTheory.ExactContinualCountingConstants.MaxAtMost
          (DPTheory.ExactContinualCountingConstants.Mblock p v)
          DPTheory.ExactContinualCountingConstants.count
          √(↑v * DPTheory.ExactContinualCountingConstants.mass m + (↑b / 2) ^ 2)
```

### `DPTheory.ExactContinualCountingConstants.score_bound` (`theorem`, L736)

```lean
theorem DPTheory.ExactContinualCountingConstants.score_bound :
∀ {Ω : Type} [inst : MeasurableSpace Ω] {P Q : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q] {ρ : ℝ},
  0 ≤ ρ →
    DPTheory.renyiDiv 2 P Q ≤ ENNReal.ofReal (2 * ρ) →
      ∀ (f : Ω → ℝ),
        MeasureTheory.MemLp f 2 Q →
          ∀ (c : ℝ),
            2 * (∫ (y : Ω), f y ∂P - c * ∫ (y : Ω), f y ∂Q) ≤
              ∫ (y : Ω), f y ^ 2 ∂Q + (Real.exp (2 * ρ) - 1) + (1 - c) ^ 2
```

### `DPTheory.ExactContinualCountingConstants.sum_slices` (`theorem`, L794)

```lean
theorem DPTheory.ExactContinualCountingConstants.sum_slices :
∀ {T : ℕ} {A : Type} [inst : Fintype A] [Nonempty A] (w : A → ℝ),
  (∀ (i : A), 0 ≤ w i) →
    0 < ∑ i, w i →
      ∀ (F : Fin T → (Fin T → A) → ℝ),
        (∀ (j : Fin T) (x : Fin T → A), 0 ≤ ∑ i, w i * F j (Function.update x j i)) →
          ∃ x, 0 ≤ ∑ j, F j x
```

### `DPTheory.ExactContinualCountingConstants.total_ge` (`theorem`, L839)

```lean
theorem DPTheory.ExactContinualCountingConstants.total_ge :
∀ (n : ℕ), ↑n ^ 3 ≤ DPTheory.ExactContinualCountingConstants.total n
```

### `DPTheory.ExactContinualCountingConstants.weight_step` (`theorem`, L854)

```lean
theorem DPTheory.ExactContinualCountingConstants.weight_step :
∀ (n k : ℕ),
  k < 4 * n →
    0 < DPTheory.ExactContinualCountingConstants.weight n k ∧
      DPTheory.ExactContinualCountingConstants.prevWeight n (k + 1) =
          DPTheory.ExactContinualCountingConstants.weight n k ∧
        DPTheory.ExactContinualCountingConstants.weight n k *
            (1 -
                DPTheory.ExactContinualCountingConstants.prevWeight n k /
                  DPTheory.ExactContinualCountingConstants.weight n k) ^
              2 ≤
          9
```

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

### `DPTheory.ExactContinualCountingConstants.direction_energy` (`theorem`, L932)

```lean
theorem DPTheory.ExactContinualCountingConstants.direction_energy :
∀ {T : ℕ} (s : ℝ) (z : DPTheory.ExactContinualCountingConstants.Stream T),
  ∑ j, DPTheory.ExactContinualCountingConstants.direction s j z ^ 2 ≤
    s ^ 2 * Real.pi ^ 2 * DPTheory.ExactContinualCountingConstants.energy z
```

### `DPTheory.ExactContinualCountingConstants.direction_mem` (`theorem`, L942)

```lean
theorem DPTheory.ExactContinualCountingConstants.direction_mem :
∀ {T : ℕ} {Ω : Type} [inst : MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
  {E : Ω → DPTheory.ExactContinualCountingConstants.Stream T},
  (∀ (i : Fin T), MeasureTheory.MemLp (fun y => E y i) 2 P) →
    ∀ (s : ℝ) (j : Fin T),
      MeasureTheory.MemLp (fun y => DPTheory.ExactContinualCountingConstants.direction s j (E y)) 2
        P
```

### `DPTheory.ExactContinualCountingConstants.direction_risk` (`theorem`, L947)

```lean
theorem DPTheory.ExactContinualCountingConstants.direction_risk :
∀ {T : ℕ} {Ω : Type} [inst : MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
  {E : Ω → DPTheory.ExactContinualCountingConstants.Stream T},
  (∀ (i : Fin T), MeasureTheory.MemLp (fun y => E y i) 2 P) →
    ∀ (s : ℝ),
      ∑ j, ∫ (y : Ω), DPTheory.ExactContinualCountingConstants.direction s j (E y) ^ 2 ∂P ≤
        s ^ 2 * Real.pi ^ 2 * ∑ i, ∫ (y : Ω), E y i ^ 2 ∂P
```

### `DPTheory.ExactContinualCountingConstants.direction_step` (`theorem`, L957)

```lean
theorem DPTheory.ExactContinualCountingConstants.direction_step :
∀ {T : ℕ} (s : ℝ) (j : Fin T) (u v : DPTheory.ExactContinualCountingConstants.Stream T),
  (∀ (i : Fin T), i ≠ j → u i = v i + DPTheory.Paper09.prefixSum T i j) →
    DPTheory.ExactContinualCountingConstants.direction s j u =
      DPTheory.ExactContinualCountingConstants.direction s j v +
        s * DPTheory.ExactContinualCountingConstants.slope T j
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

### `DPTheory.ExactContinualCountingConstants.int_step` (`theorem`, L1035)

```lean
theorem DPTheory.ExactContinualCountingConstants.int_step :
∀ {T n : ℕ} (x : DPTheory.ExactContinualCountingConstants.Box T n) (j : Fin T),
  ∀ k < 4 * n,
    DPTheory.ExactContinualCountingConstants.intAdj
        (DPTheory.ExactContinualCountingConstants.asInt
          (DPTheory.ExactContinualCountingConstants.atLevel x j (k + 1)))
        (DPTheory.ExactContinualCountingConstants.asInt
          (DPTheory.ExactContinualCountingConstants.atLevel x j k)) ∧
      ∀ (i : Fin T),
        DPTheory.ExactContinualCountingConstants.intCount
              (DPTheory.ExactContinualCountingConstants.asInt
                (DPTheory.ExactContinualCountingConstants.atLevel x j (k + 1)))
              i -
            DPTheory.ExactContinualCountingConstants.intCount
              (DPTheory.ExactContinualCountingConstants.asInt
                (DPTheory.ExactContinualCountingConstants.atLevel x j k))
              i =
          DPTheory.Paper09.prefixSum T i j
```

### `DPTheory.ExactContinualCountingConstants.remove_prior` (`theorem`, L1050)

```lean
theorem DPTheory.ExactContinualCountingConstants.remove_prior :
∀ {a b : ℝ},
  (∀ (n : ℕ),
      0 < n →
        a * (DPTheory.ExactContinualCountingConstants.total n - 1) ≤
          DPTheory.ExactContinualCountingConstants.total n * b + 16 * ↑(4 * n + 1)) →
    a ≤ b
```

### `DPTheory.ExactContinualCountingConstants.optimize` (`theorem`, L1066)

```lean
theorem DPTheory.ExactContinualCountingConstants.optimize :
∀ {L r C : ℝ},
  0 ≤ r →
    0 < C → (∀ (s : ℝ), 0 ≤ s → 2 * s * L ≤ s ^ 2 * Real.pi ^ 2 * r ^ 2 + C) → L / Real.pi / √C ≤ r
```

### `DPTheory.ExactContinualCountingConstants.error_mem` (`theorem`, L1078)

```lean
theorem DPTheory.ExactContinualCountingConstants.error_mem :
∀ {T : ℕ} {X : Type}
  {M : X → MeasureTheory.Measure (DPTheory.ExactContinualCountingConstants.Stream T)}
  {q : X → DPTheory.ExactContinualCountingConstants.Stream T} {r : ℝ},
  DPTheory.ExactContinualCountingConstants.AvgAtMost M q r →
    ∀ (x : X) (i : Fin T), MeasureTheory.MemLp (fun y => y i - q x i) 2 (M x)
```

### `DPTheory.ExactContinualCountingConstants.zcdp_two` (`theorem`, L1084)

```lean
theorem DPTheory.ExactContinualCountingConstants.zcdp_two :
∀ {X Y : Type} [inst : MeasurableSpace Y] {M : X → MeasureTheory.Measure Y} {A : X → X → Prop}
  {ρ : ℝ}, DPTheory.ProbZCDP M A ρ → DPTheory.ProbRDP M A 2 (2 * ρ)
```

### `DPTheory.ExactContinualCountingConstants.integer_lower_orderTwo` (`theorem`, L1088)

```lean
theorem DPTheory.ExactContinualCountingConstants.integer_lower_orderTwo :
∀ {T : ℕ},
  0 < T →
    ∀ {ρ r : ℝ},
      0 < ρ →
        ∀
          {M :
            DPTheory.ExactContinualCountingConstants.Integers T →
              MeasureTheory.Measure (DPTheory.ExactContinualCountingConstants.Stream T)},
          DPTheory.ProbRDP M DPTheory.ExactContinualCountingConstants.intAdj 2 (2 * ρ) →
            DPTheory.ExactContinualCountingConstants.AvgAtMost M
                DPTheory.ExactContinualCountingConstants.intCount r →
              (Real.log ↑T - 1) / Real.pi / √(Real.exp (2 * ρ) - 1) ≤ r
```

### `DPTheory.ExactContinualCountingConstants.integer_lower` (`theorem`, L1103)

```lean
theorem DPTheory.ExactContinualCountingConstants.integer_lower :
∀ {T : ℕ},
  0 < T →
    ∀ {ρ r : ℝ},
      0 < ρ →
        ∀
          {M :
            DPTheory.ExactContinualCountingConstants.Integers T →
              MeasureTheory.Measure (DPTheory.ExactContinualCountingConstants.Stream T)},
          DPTheory.ProbZCDP M DPTheory.ExactContinualCountingConstants.intAdj ρ →
            DPTheory.ExactContinualCountingConstants.AvgAtMost M
                DPTheory.ExactContinualCountingConstants.intCount r →
              (Real.log ↑T - 1) / Real.pi / √(Real.exp (2 * ρ) - 1) ≤ r
```

### `DPTheory.ExactContinualCountingConstants.finite_prior` (`theorem`, L1109)

```lean
theorem DPTheory.ExactContinualCountingConstants.finite_prior :
∀ {n : ℕ},
  0 < n →
    ∀ {L r C : ℝ},
      0 ≤ r →
        0 < C →
          (∀ (s : ℝ),
              0 ≤ s →
                2 * s * L * (DPTheory.ExactContinualCountingConstants.total n - 1) ≤
                  DPTheory.ExactContinualCountingConstants.total n *
                      (s ^ 2 * Real.pi ^ 2 * r ^ 2 + C) +
                    16 * ↑(4 * n + 1)) →
            L * (1 - 1 / DPTheory.ExactContinualCountingConstants.total n) / Real.pi /
                √(C + 80 / ↑n ^ 2) ≤
              r
```

### `DPTheory.ExactContinualCountingConstants.pack_step` (`theorem`, L1136)

```lean
theorem DPTheory.ExactContinualCountingConstants.pack_step :
∀ {m n : ℕ} (x : DPTheory.ExactContinualCountingConstants.Box m n) (j : Fin m) (k : ℕ)
  (hk : k < 4 * n),
  have a := finProdFinEquiv (j, ⟨k, hk⟩);
  have u :=
    DPTheory.ExactContinualCountingConstants.pack
      (DPTheory.ExactContinualCountingConstants.atLevel x j k);
  have v :=
    DPTheory.ExactContinualCountingConstants.pack
      (DPTheory.ExactContinualCountingConstants.atLevel x j (k + 1));
  DPTheory.ExactContinualCountingConstants.bitAdj v u ∧
    ∀ (t : Fin (m * (4 * n))),
      DPTheory.ExactContinualCountingConstants.count v t -
          DPTheory.ExactContinualCountingConstants.count u t =
        if a ≤ t then 1 else 0
```

### `DPTheory.ExactContinualCountingConstants.block_order` (`theorem`, L1161)

```lean
theorem DPTheory.ExactContinualCountingConstants.block_order :
∀ {m b : ℕ} {i j : Fin m},
  i ≠ j → ∀ (r k : Fin b), finProdFinEquiv (j, k) ≤ finProdFinEquiv (i, r) ↔ ↑j ≤ ↑i
```

### `DPTheory.ExactContinualCountingConstants.residual_step` (`theorem`, L1175)

```lean
theorem DPTheory.ExactContinualCountingConstants.residual_step :
∀ {m n : ℕ} (x : DPTheory.ExactContinualCountingConstants.Box m n) (j : Fin m),
  ∀ k < 4 * n,
    ∀ (y : DPTheory.ExactContinualCountingConstants.Stream (m * (4 * n))) (i : Fin m),
      i ≠ j →
        DPTheory.ExactContinualCountingConstants.residual
            (DPTheory.ExactContinualCountingConstants.atLevel x j k) y i =
          DPTheory.ExactContinualCountingConstants.residual
              (DPTheory.ExactContinualCountingConstants.atLevel x j (k + 1)) y i +
            DPTheory.Paper09.prefixSum m i j
```

### `DPTheory.ExactContinualCountingConstants.mean_energy` (`theorem`, L1190)

```lean
theorem DPTheory.ExactContinualCountingConstants.mean_energy :
∀ {m b : ℕ},
  0 < b →
    ∀ (z : DPTheory.ExactContinualCountingConstants.Stream (m * b)),
      DPTheory.ExactContinualCountingConstants.energy
          (DPTheory.ExactContinualCountingConstants.blockMean m b z) ≤
        (↑b)⁻¹ * DPTheory.ExactContinualCountingConstants.energy z
```

### `DPTheory.ExactContinualCountingConstants.residual_mem` (`theorem`, L1205)

```lean
theorem DPTheory.ExactContinualCountingConstants.residual_mem :
∀ {m n : ℕ}
  {M :
    DPTheory.ExactContinualCountingConstants.Bits (m * (4 * n)) →
      MeasureTheory.Measure (DPTheory.ExactContinualCountingConstants.Stream (m * (4 * n)))}
  {r : ℝ},
  DPTheory.ExactContinualCountingConstants.AvgAtMost M
      DPTheory.ExactContinualCountingConstants.count r →
    ∀ (x : DPTheory.ExactContinualCountingConstants.Box m n) (i : Fin m),
      MeasureTheory.MemLp (fun y => DPTheory.ExactContinualCountingConstants.residual x y i) 2
        (M (DPTheory.ExactContinualCountingConstants.pack x))
```

### `DPTheory.ExactContinualCountingConstants.residual_risk` (`theorem`, L1211)

```lean
theorem DPTheory.ExactContinualCountingConstants.residual_risk :
∀ {m n : ℕ},
  0 < n →
    ∀
      {M :
        DPTheory.ExactContinualCountingConstants.Bits (m * (4 * n)) →
          MeasureTheory.Measure (DPTheory.ExactContinualCountingConstants.Stream (m * (4 * n)))}
      {r : ℝ},
      DPTheory.ExactContinualCountingConstants.AvgAtMost M
          DPTheory.ExactContinualCountingConstants.count r →
        ∀ (x : DPTheory.ExactContinualCountingConstants.Box m n),
          ∑ i,
              ∫ (y : DPTheory.ExactContinualCountingConstants.Stream (m * (4 * n))),
                DPTheory.ExactContinualCountingConstants.residual x y i ^
                  2 ∂M (DPTheory.ExactContinualCountingConstants.pack x) ≤
            ↑m * r ^ 2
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

### `DPTheory.ExactContinualCountingConstants.pulse_step` (`theorem`, L1250)

```lean
theorem DPTheory.ExactContinualCountingConstants.pulse_step :
∀ {T : ℕ} (j : Fin T),
  (DPTheory.ExactContinualCountingConstants.bitAdj
      (DPTheory.ExactContinualCountingConstants.pulse j) fun x => false) ∧
    ∀ (i : Fin T),
      DPTheory.ExactContinualCountingConstants.count
          (DPTheory.ExactContinualCountingConstants.pulse j) i =
        DPTheory.Paper09.prefixSum T i j
```

### `DPTheory.ExactContinualCountingConstants.unbiased_lower_orderTwo` (`theorem`, L1259)

```lean
theorem DPTheory.ExactContinualCountingConstants.unbiased_lower_orderTwo :
∀ {T : ℕ},
  0 < T →
    ∀ {ρ r : ℝ},
      0 < ρ →
        ∀
          {M :
            DPTheory.ExactContinualCountingConstants.Bits T →
              MeasureTheory.Measure (DPTheory.ExactContinualCountingConstants.Stream T)},
          DPTheory.ProbRDP M DPTheory.ExactContinualCountingConstants.bitAdj 2 (2 * ρ) →
            DPTheory.ExactContinualCountingConstants.Unbiased M →
              DPTheory.ExactContinualCountingConstants.AvgAtMost M
                  DPTheory.ExactContinualCountingConstants.count r →
                (Real.log ↑T - 1) / Real.pi / √(Real.exp (2 * ρ) - 1) ≤ r
```

### `DPTheory.ExactContinualCountingConstants.unbiased_lower` (`theorem`, L1301)

```lean
theorem DPTheory.ExactContinualCountingConstants.unbiased_lower :
∀ {T : ℕ},
  0 < T →
    ∀ {ρ r : ℝ},
      0 < ρ →
        ∀
          {M :
            DPTheory.ExactContinualCountingConstants.Bits T →
              MeasureTheory.Measure (DPTheory.ExactContinualCountingConstants.Stream T)},
          DPTheory.ProbZCDP M DPTheory.ExactContinualCountingConstants.bitAdj ρ →
            DPTheory.ExactContinualCountingConstants.Unbiased M →
              DPTheory.ExactContinualCountingConstants.AvgAtMost M
                  DPTheory.ExactContinualCountingConstants.count r →
                (Real.log ↑T - 1) / Real.pi / √(Real.exp (2 * ρ) - 1) ≤ r
```

### `DPTheory.ExactContinualCountingConstants.partition_mono` (`theorem`, L1310)

```lean
theorem DPTheory.ExactContinualCountingConstants.partition_mono :
∀ (m b : ℕ) (hb : 0 < b), Monotone (DPTheory.ExactContinualCountingConstants.partition m b hb)
```

### `DPTheory.ExactContinualCountingConstants.partition_size` (`theorem`, L1313)

```lean
theorem DPTheory.ExactContinualCountingConstants.partition_size :
∀ (m b : ℕ) (hb : 0 < b) (t : Fin (m * b)),
  (DPTheory.ExactContinualCountingConstants.partialBlock
        (DPTheory.ExactContinualCountingConstants.partition m b hb) t).card ≤
    b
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

### `DPTheory.ExactContinualCountingConstants.log_blocks` (`theorem`, L1350)

```lean
theorem DPTheory.ExactContinualCountingConstants.log_blocks :
∀ {m b : ℕ} {μ : ℝ},
  0 < m →
    0 < b →
      0 < μ →
        1 ≤ Real.log (μ * ↑(m * b)) →
          √(Real.log (μ * ↑(m * b))) / 2 ≤ μ * ↑b →
            μ * ↑b ≤ √(Real.log (μ * ↑(m * b))) →
              have L := μ * ↑(m * b);
              DPTheory.ExactContinualCountingConstants.center L ≤ Real.log ↑m / Real.pi ∧
                Real.log ↑m / Real.pi ≤
                    DPTheory.ExactContinualCountingConstants.center L + 1 / Real.pi ∧
                  Real.log L ≤ 2 * Real.pi * DPTheory.ExactContinualCountingConstants.center L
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

### `DPTheory.ExactContinualCountingConstants.denominator_bound` (`theorem`, L1409)

```lean
theorem DPTheory.ExactContinualCountingConstants.denominator_bound :
∀ {n : ℕ} {μ z : ℝ},
  0 < n →
    0 < μ →
      1 ≤ z →
        μ ^ 2 * z ≤ 1 / 64 →
          √z / 2 ≤ μ * ↑(4 * n) →
            z ≤ DPTheory.ExactContinualCountingConstants.total n ∧
              √(Real.exp (μ ^ 2) - 1 + 80 / ↑n ^ 2) ≤ μ * (1 + 2561 / z)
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

### `DPTheory.ExactContinualCountingConstants.full_count` (`theorem`, L1523)

```lean
theorem DPTheory.ExactContinualCountingConstants.full_count :
∀ {T : ℕ} (t : Fin T), DPTheory.ExactContinualCountingConstants.count (fun x => true) t = ↑↑t + 1
```

### `DPTheory.ExactContinualCountingConstants.independent_lower` (`theorem`, L1528)

```lean
theorem DPTheory.ExactContinualCountingConstants.independent_lower :
∀ {T : ℕ},
  0 < T →
    ∀ {P : MeasureTheory.Measure (DPTheory.ExactContinualCountingConstants.Stream T)}
      [MeasureTheory.IsProbabilityMeasure P] {r : ℝ},
      DPTheory.ExactContinualCountingConstants.AvgAtMost (fun x => P)
          DPTheory.ExactContinualCountingConstants.count r →
        ↑T / 4 ≤ r
```

### `DPTheory.ExactContinualCountingConstants.concrete_lower` (`theorem`, L1560)

```lean
theorem DPTheory.ExactContinualCountingConstants.concrete_lower :
1600 < (Real.log 65536 - 1) / Real.pi / √(Real.exp (2 * (1 / 524288)) - 1)
```

### `DPTheory.ExactContinualCountingConstants.concrete_upper` (`theorem`, L1575)

```lean
theorem DPTheory.ExactContinualCountingConstants.concrete_upper :
√(DPTheory.ExactContinualCountingConstants.mass 64 ^ 2 / (2 * (1 / 524288)) + (1024 / 2) ^ 2) < 1500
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

### `DPTheory.ExactContinualCountingConstants.gap_nonneg` (`theorem`, L1624)

```lean
theorem DPTheory.ExactContinualCountingConstants.gap_nonneg :
∀ {Ω : Type} [inst : MeasurableSpace Ω] (P Q : MeasureTheory.Measure Ω) (t : ℝ),
  0 ≤ DPTheory.ExactContinualCountingConstants.gap P Q t
```

### `DPTheory.ExactContinualCountingConstants.gap_integrable` (`theorem`, L1627)

```lean
theorem DPTheory.ExactContinualCountingConstants.gap_integrable :
∀ {Ω : Type} [inst : MeasurableSpace Ω] (P Q : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q] (t : ℝ),
  MeasureTheory.Integrable (fun y => max ((P.rnDeriv Q y).toReal - t) 0) Q
```

### `DPTheory.ExactContinualCountingConstants.gap_attained` (`theorem`, L1631)

```lean
theorem DPTheory.ExactContinualCountingConstants.gap_attained :
∀ {Ω : Type} [inst : MeasurableSpace Ω] {P Q : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q],
  P.AbsolutelyContinuous Q →
    ∀ (t : ℝ),
      ∃ S,
        MeasurableSet S ∧
          DPTheory.ExactContinualCountingConstants.gap P Q t = P.real S - t * Q.real S
```

### `DPTheory.ExactContinualCountingConstants.gap_dominates` (`theorem`, L1647)

```lean
theorem DPTheory.ExactContinualCountingConstants.gap_dominates :
∀ {Ω : Type} [inst : MeasurableSpace Ω] {P Q : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q],
  P.AbsolutelyContinuous Q →
    ∀ (t : ℝ) (S : Set Ω),
      P.real S - t * Q.real S ≤ DPTheory.ExactContinualCountingConstants.gap P Q t
```

### `DPTheory.ExactContinualCountingConstants.gap_iff` (`theorem`, L1657)

```lean
theorem DPTheory.ExactContinualCountingConstants.gap_iff :
∀ {Ω : Type} [inst : MeasurableSpace Ω] {P Q : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q],
  P.AbsolutelyContinuous Q →
    ∀ (ε δ : ℝ),
      0 ≤ δ →
        (DPTheory.ExactContinualCountingConstants.gap P Q (Real.exp ε) ≤ δ ↔
          ∀ t ∈ Set.Icc 0 1, DPTheory.epsDeltaTradeoff ε δ t ≤ DPTheory.tradeoffFn Q P t)
```

### `DPTheory.ExactContinualCountingConstants.triangle_area` (`theorem`, L1676)

```lean
theorem DPTheory.ExactContinualCountingConstants.triangle_area :
∀ {r : ℝ}, 0 ≤ r → ∫⁻ (t : ℝ) in Set.Ioi 0, ENNReal.ofReal (r - t) = ENNReal.ofReal (r ^ 2 / 2)
```

### `DPTheory.ExactContinualCountingConstants.integrated_gap` (`theorem`, L1695)

```lean
theorem DPTheory.ExactContinualCountingConstants.integrated_gap :
∀ {Ω : Type} [inst : MeasurableSpace Ω] (P Q : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q],
  ∫⁻ (t : ℝ) in Set.Ioi 0, ENNReal.ofReal (DPTheory.ExactContinualCountingConstants.gap P Q t) =
    (∫⁻ (y : Ω), P.rnDeriv Q y ^ 2 ∂Q) * ENNReal.ofReal (1 / 2)
```

### `DPTheory.ExactContinualCountingConstants.tradeoff_second_moment` (`theorem`, L1717)

```lean
theorem DPTheory.ExactContinualCountingConstants.tradeoff_second_moment :
∀ {Ω Ξ : Type} [inst : MeasurableSpace Ω] [inst_1 : MeasurableSpace Ξ]
  {P Q : MeasureTheory.Measure Ω} {U V : MeasureTheory.Measure Ξ}
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q]
  [MeasureTheory.IsProbabilityMeasure U] [MeasureTheory.IsProbabilityMeasure V],
  U.AbsolutelyContinuous V →
    P.AbsolutelyContinuous Q →
      (∀ t ∈ Set.Icc 0 1, DPTheory.tradeoffFn V U t ≤ DPTheory.tradeoffFn Q P t) →
        ∫⁻ (y : Ω), P.rnDeriv Q y ^ 2 ∂Q ≤ ∫⁻ (y : Ξ), U.rnDeriv V y ^ 2 ∂V
```

### `DPTheory.ExactContinualCountingConstants.ac_of_tradeoff_one` (`theorem`, L1733)

```lean
theorem DPTheory.ExactContinualCountingConstants.ac_of_tradeoff_one :
∀ {Ω : Type} [inst : MeasurableSpace Ω] {P Q : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure P], 1 ≤ DPTheory.tradeoffFn Q P 0 → P.AbsolutelyContinuous Q
```

### `DPTheory.ExactContinualCountingConstants.gdp_order_two` (`theorem`, L1754)

```lean
theorem DPTheory.ExactContinualCountingConstants.gdp_order_two :
∀ {Ω : Type} [inst : MeasurableSpace Ω] {P Q : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q] {μ : ℝ},
  (∀ t ∈ Set.Icc 0 1, DPTheory.Paper03.gaussianTradeoff μ t ≤ DPTheory.tradeoffFn Q P t) →
    DPTheory.renyiDiv 2 P Q ≤ ENNReal.ofReal (2 * (μ ^ 2 / 2))
```

### `DPTheory.ExactContinualCountingConstants.gdp_two` (`theorem`, L1780)

```lean
theorem DPTheory.ExactContinualCountingConstants.gdp_two :
∀ {X Y : Type} [inst : MeasurableSpace Y] {M : X → MeasureTheory.Measure Y} {A : X → X → Prop}
  {μ : ℝ},
  DPTheory.ProbFDP M A (DPTheory.Paper03.gaussianTradeoff μ) →
    DPTheory.ProbRDP M A 2 (2 * (μ ^ 2 / 2))
```

### `DPTheory.ExactContinualCountingConstants.integer_lower_gdp` (`theorem`, L1787)

```lean
theorem DPTheory.ExactContinualCountingConstants.integer_lower_gdp :
∀ {T : ℕ},
  0 < T →
    ∀ {μ r : ℝ},
      0 < μ →
        ∀
          {M :
            DPTheory.ExactContinualCountingConstants.Integers T →
              MeasureTheory.Measure (DPTheory.ExactContinualCountingConstants.Stream T)},
          DPTheory.ProbFDP M DPTheory.ExactContinualCountingConstants.intAdj
              (DPTheory.Paper03.gaussianTradeoff μ) →
            DPTheory.ExactContinualCountingConstants.AvgAtMost M
                DPTheory.ExactContinualCountingConstants.intCount r →
              (Real.log ↑T - 1) / Real.pi / √(Real.exp (2 * (μ ^ 2 / 2)) - 1) ≤ r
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

### `DPTheory.ExactContinualCountingConstants.unbiased_lower_gdp` (`theorem`, L1801)

```lean
theorem DPTheory.ExactContinualCountingConstants.unbiased_lower_gdp :
∀ {T : ℕ},
  0 < T →
    ∀ {μ r : ℝ},
      0 < μ →
        ∀
          {M :
            DPTheory.ExactContinualCountingConstants.Bits T →
              MeasureTheory.Measure (DPTheory.ExactContinualCountingConstants.Stream T)},
          DPTheory.ProbFDP M DPTheory.ExactContinualCountingConstants.bitAdj
              (DPTheory.Paper03.gaussianTradeoff μ) →
            DPTheory.ExactContinualCountingConstants.Unbiased M →
              DPTheory.ExactContinualCountingConstants.AvgAtMost M
                  DPTheory.ExactContinualCountingConstants.count r →
                (Real.log ↑T - 1) / Real.pi / √(Real.exp (2 * (μ ^ 2 / 2)) - 1) ≤ r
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

### `DPTheory.ExactContinualCountingConstants.gaussian_antitone` (`theorem`, L1820)

```lean
theorem DPTheory.ExactContinualCountingConstants.gaussian_antitone :
∀ {a b t : ℝ},
  0 ≤ a →
    a ≤ b →
      t ∈ Set.Icc 0 1 →
        DPTheory.Paper03.gaussianTradeoff b t ≤ DPTheory.Paper03.gaussianTradeoff a t
```

### `DPTheory.ExactContinualCountingConstants.affine_gaussian` (`theorem`, L1833)

```lean
theorem DPTheory.ExactContinualCountingConstants.affine_gaussian :
∀ {T : ℕ} (u d : DPTheory.ExactContinualCountingConstants.Stream T) (v : NNReal),
  MeasureTheory.Measure.map (fun z i => √↑v * z i + u i)
      (MeasureTheory.Measure.pi fun i => ProbabilityTheory.gaussianReal (d i) 1) =
    MeasureTheory.Measure.pi fun i => ProbabilityTheory.gaussianReal (√↑v * d i + u i) v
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

### `DPTheory.ExactContinualCountingConstants.root_gdp` (`theorem`, L1868)

```lean
theorem DPTheory.ExactContinualCountingConstants.root_gdp :
∀ {T : ℕ} {μ : ℝ},
  0 < μ →
    ∀ {v : NNReal},
      v ≠ 0 →
        DPTheory.ExactContinualCountingConstants.mass T / (2 * (μ ^ 2 / 2)) ≤ ↑v →
          DPTheory.ProbFDP (DPTheory.ExactContinualCountingConstants.rootRelease T v)
            DPTheory.Paper09.SingleEntryAdj (DPTheory.Paper03.gaussianTradeoff μ)
```

### `DPTheory.ExactContinualCountingConstants.block_gdp` (`theorem`, L1880)

```lean
theorem DPTheory.ExactContinualCountingConstants.block_gdp :
∀ {T m : ℕ} (p : Fin T → Fin m),
  0 < m →
    ∀ {μ : ℝ},
      0 < μ →
        DPTheory.ProbFDP
          (DPTheory.ExactContinualCountingConstants.Mblock p
            (DPTheory.ExactContinualCountingConstants.gaussianVariance m (μ ^ 2 / 2)))
          DPTheory.ExactContinualCountingConstants.bitAdj (DPTheory.Paper03.gaussianTradeoff μ)
```

### `DPTheory.ExactContinualCountingConstants.gdp_approx` (`theorem`, L1891)

```lean
theorem DPTheory.ExactContinualCountingConstants.gdp_approx :
∀ {X Y : Type} [inst : MeasurableSpace Y] {M : X → MeasureTheory.Measure Y} {A : X → X → Prop}
  {μ ε : ℝ},
  0 ≤ ε →
    DPTheory.ProbFDP M A (DPTheory.Paper03.gaussianTradeoff μ) →
      DPTheory.ProbApproxDP M A ε
        (DPTheory.ExactContinualCountingConstants.gap (ProbabilityTheory.gaussianReal μ 1)
          (ProbabilityTheory.gaussianReal 0 1) (Real.exp ε))
```

### `DPTheory.ExactContinualCountingConstants.bell_summable` (`theorem`, L1905)

```lean
theorem DPTheory.ExactContinualCountingConstants.bell_summable :
∀ {a : ℝ}, 0 < a → ∀ (t : ℝ), Summable (DPTheory.ExactContinualCountingConstants.bell a t)
```

### `DPTheory.ExactContinualCountingConstants.theta_pos` (`theorem`, L1918)

```lean
theorem DPTheory.ExactContinualCountingConstants.theta_pos :
∀ {a : ℝ}, 0 < a → ∀ (t : ℝ), 0 < DPTheory.ExactContinualCountingConstants.theta a t
```

### `DPTheory.ExactContinualCountingConstants.theta_le` (`theorem`, L1921)

```lean
theorem DPTheory.ExactContinualCountingConstants.theta_le :
∀ {a : ℝ},
  0 < a →
    ∀ (t : ℝ),
      DPTheory.ExactContinualCountingConstants.theta a t ≤
        DPTheory.ExactContinualCountingConstants.theta a 0
```

### `DPTheory.ExactContinualCountingConstants.theta_int` (`theorem`, L1963)

```lean
theorem DPTheory.ExactContinualCountingConstants.theta_int :
∀ {a : ℝ} (k : ℤ),
  DPTheory.ExactContinualCountingConstants.theta a ↑k =
    DPTheory.ExactContinualCountingConstants.theta a 0
```

### `DPTheory.ExactContinualCountingConstants.lattice_pos` (`theorem`, L1976)

```lean
theorem DPTheory.ExactContinualCountingConstants.lattice_pos :
∀ {a : ℝ} (ha : 0 < a) (k j : ℤ), 0 < (DPTheory.ExactContinualCountingConstants.lattice a ha k) j
```

### `DPTheory.ExactContinualCountingConstants.lattice_term` (`theorem`, L1979)

```lean
theorem DPTheory.ExactContinualCountingConstants.lattice_term :
∀ {a : ℝ} (ha : 0 < a) (x y j : ℤ) (r : ℝ),
  ((DPTheory.ExactContinualCountingConstants.lattice a ha x) j /
          (DPTheory.ExactContinualCountingConstants.lattice a ha y) j) ^
        r *
      (DPTheory.ExactContinualCountingConstants.lattice a ha y) j =
    ENNReal.ofReal
      (Real.exp ((r - 1) * (r * a * (↑x - ↑y) ^ 2)) /
          DPTheory.ExactContinualCountingConstants.theta a 0 *
        DPTheory.ExactContinualCountingConstants.bell a (r * ↑x + (1 - r) * ↑y) j)
```

### `DPTheory.ExactContinualCountingConstants.lattice_renyi` (`theorem`, L1994)

```lean
theorem DPTheory.ExactContinualCountingConstants.lattice_renyi :
∀ {a r : ℝ} (ha : 0 < a),
  1 < r →
    ∀ (x y : ℤ),
      DPTheory.renyiDiv r (DPTheory.ExactContinualCountingConstants.lattice a ha x).toMeasure
          (DPTheory.ExactContinualCountingConstants.lattice a ha y).toMeasure ≤
        ENNReal.ofReal (r * a * (↑x - ↑y) ^ 2)
```

### `DPTheory.ExactContinualCountingConstants.instIsProbabilityMeasureForallFinIntDiscreteEncoder` (`theorem`, L2024)

```lean
theorem DPTheory.ExactContinualCountingConstants.instIsProbabilityMeasureForallFinIntDiscreteEncoder :
∀ {T : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (x : DPTheory.ExactContinualCountingConstants.Integers T),
  MeasureTheory.IsProbabilityMeasure
    (DPTheory.ExactContinualCountingConstants.discreteEncoder T hρ x)
```

### `DPTheory.ExactContinualCountingConstants.discrete_private` (`theorem`, L2028)

```lean
theorem DPTheory.ExactContinualCountingConstants.discrete_private :
∀ (T : ℕ) {ρ : ℝ} (hρ : 0 < ρ),
  DPTheory.ProbZCDP (DPTheory.ExactContinualCountingConstants.discreteEncoder T hρ)
    DPTheory.ExactContinualCountingConstants.intAdj ρ
```

### `DPTheory.ExactContinualCountingConstants.lattice_translate` (`theorem`, L2043)

```lean
theorem DPTheory.ExactContinualCountingConstants.lattice_translate :
∀ {ρ : ℝ} (hρ : 0 < ρ) (k : ℤ),
  MeasureTheory.Measure.map (fun z => k + z)
      (DPTheory.ExactContinualCountingConstants.lattice ρ hρ 0).toMeasure =
    (DPTheory.ExactContinualCountingConstants.lattice ρ hρ k).toMeasure
```

### `DPTheory.ExactContinualCountingConstants.discrete_count_spec` (`theorem`, L2058)

```lean
theorem DPTheory.ExactContinualCountingConstants.discrete_count_spec :
∀ (T : ℕ) {ρ : ℝ} (hρ : 0 < ρ),
  DPTheory.ProbZCDP (DPTheory.ExactContinualCountingConstants.discreteCount T hρ)
      DPTheory.ExactContinualCountingConstants.intAdj ρ ∧
    DPTheory.ExactContinualCountingConstants.Causal
      (DPTheory.ExactContinualCountingConstants.discreteCount T hρ)
```

### `DPTheory.ExactContinualCountingConstants.leading_crossover` (`theorem`, L2086)

```lean
theorem DPTheory.ExactContinualCountingConstants.leading_crossover :
∀ {T ε δ c : ℝ},
  1 < T →
    0 < ε →
      (c * Real.log T ^ 3 / ε ^ 2 < 2 * Real.log (1 / δ) / Real.pi ^ 2 * Real.log T ^ 2 / ε ^ 2 ↔
        Real.pi ^ 2 / 2 * c * Real.log T < Real.log (1 / δ))
```

### `DPTheory.ExactContinualCountingConstants.measurable_crop` (`theorem`, L2102)

```lean
theorem DPTheory.ExactContinualCountingConstants.measurable_crop :
∀ {T d : ℕ} (h : d ≤ T), Measurable (DPTheory.ExactContinualCountingConstants.crop h)
```

### `DPTheory.ExactContinualCountingConstants.pad_adj` (`theorem`, L2105)

```lean
theorem DPTheory.ExactContinualCountingConstants.pad_adj :
∀ {T d : ℕ},
  d ≤ T →
    ∀ {x y : DPTheory.ExactContinualCountingConstants.Bits d},
      DPTheory.ExactContinualCountingConstants.bitAdj x y →
        DPTheory.ExactContinualCountingConstants.bitAdj
          (DPTheory.ExactContinualCountingConstants.pad T x)
          (DPTheory.ExactContinualCountingConstants.pad T y)
```

### `DPTheory.ExactContinualCountingConstants.pad_count` (`theorem`, L2114)

```lean
theorem DPTheory.ExactContinualCountingConstants.pad_count :
∀ {T d : ℕ} (h : d ≤ T) (x : DPTheory.ExactContinualCountingConstants.Bits d) (i : Fin d),
  DPTheory.ExactContinualCountingConstants.count (DPTheory.ExactContinualCountingConstants.pad T x)
      (Fin.castLE h i) =
    DPTheory.ExactContinualCountingConstants.count x i
```

### `DPTheory.ExactContinualCountingConstants.restrict_private` (`theorem`, L2129)

```lean
theorem DPTheory.ExactContinualCountingConstants.restrict_private :
∀ {T d : ℕ} (h : d ≤ T)
  {M :
    DPTheory.ExactContinualCountingConstants.Bits T →
      MeasureTheory.Measure (DPTheory.ExactContinualCountingConstants.Stream T)}
  {ρ : ℝ},
  DPTheory.ProbRDP M DPTheory.ExactContinualCountingConstants.bitAdj 2 (2 * ρ) →
    DPTheory.ProbRDP (DPTheory.ExactContinualCountingConstants.restrictRelease h M)
      DPTheory.ExactContinualCountingConstants.bitAdj 2 (2 * ρ)
```

### `DPTheory.ExactContinualCountingConstants.restrict_risk` (`theorem`, L2137)

```lean
theorem DPTheory.ExactContinualCountingConstants.restrict_risk :
∀ {T d : ℕ},
  0 < d →
    ∀ (h : d ≤ T)
      {M :
        DPTheory.ExactContinualCountingConstants.Bits T →
          MeasureTheory.Measure (DPTheory.ExactContinualCountingConstants.Stream T)}
      {r : ℝ},
      DPTheory.ExactContinualCountingConstants.AvgAtMost M
          DPTheory.ExactContinualCountingConstants.count r →
        DPTheory.ExactContinualCountingConstants.AvgAtMost
          (DPTheory.ExactContinualCountingConstants.restrictRelease h M)
          DPTheory.ExactContinualCountingConstants.count (√(↑T / ↑d) * r)
```

### `DPTheory.ExactContinualCountingConstants.ragged_mono` (`theorem`, L2163)

```lean
theorem DPTheory.ExactContinualCountingConstants.ragged_mono :
∀ (T b : ℕ) (hb : 0 < b), Monotone (DPTheory.ExactContinualCountingConstants.ragged T b hb)
```

### `DPTheory.ExactContinualCountingConstants.ragged_size` (`theorem`, L2166)

```lean
theorem DPTheory.ExactContinualCountingConstants.ragged_size :
∀ (T b : ℕ) (hb : 0 < b) (t : Fin T),
  (DPTheory.ExactContinualCountingConstants.partialBlock
        (DPTheory.ExactContinualCountingConstants.ragged T b hb) t).card ≤
    b
```

### `DPTheory.ExactContinualCountingConstants.scale_spec` (`theorem`, L2190)

```lean
theorem DPTheory.ExactContinualCountingConstants.scale_spec :
∀ {T : ℕ} {μ : ℝ},
  0 < μ →
    μ ≤ 1 →
      32 ≤ Real.log (μ * ↑T) →
        0 < DPTheory.ExactContinualCountingConstants.scale μ T ∧
          √(Real.log (μ * ↑T)) / 2 ≤ μ * ↑(DPTheory.ExactContinualCountingConstants.scale μ T) ∧
            μ * ↑(DPTheory.ExactContinualCountingConstants.scale μ T) ≤ √(Real.log (μ * ↑T))
```

### `DPTheory.ExactContinualCountingConstants.block_geometry` (`theorem`, L2203)

```lean
theorem DPTheory.ExactContinualCountingConstants.block_geometry :
∀ {T n : ℕ} {μ : ℝ},
  0 < μ →
    32 ≤ Real.log (μ * ↑T) →
      0 < n →
        √(Real.log (μ * ↑T)) / 2 ≤ μ * ↑n →
          μ * ↑n ≤ √(Real.log (μ * ↑T)) →
            have m := T / (4 * n);
            have z := Real.log (μ * ↑T);
            0 < m ∧
              z ≤ 4 * ↑n ^ 2 * μ ^ 2 ∧
                DPTheory.ExactContinualCountingConstants.center (μ * ↑T) - 3 ≤
                    Real.log ↑m / Real.pi ∧
                  Real.log ↑(m + 1) / Real.pi ≤
                      DPTheory.ExactContinualCountingConstants.center (μ * ↑T) ∧
                    √(↑T / ↑(m * (4 * n))) ≤ 1 + 32 / z
```

### `DPTheory.ExactContinualCountingConstants.center_range` (`theorem`, L2269)

```lean
theorem DPTheory.ExactContinualCountingConstants.center_range :
∀ {L : ℝ},
  1 ≤ Real.log L →
    Real.log L ≤ 2 * Real.pi * DPTheory.ExactContinualCountingConstants.center L ∧
      DPTheory.ExactContinualCountingConstants.center L ≤ Real.log L ∧
        0 < DPTheory.ExactContinualCountingConstants.center L
```

### `DPTheory.ExactContinualCountingConstants.integer_upper` (`theorem`, L2285)

```lean
theorem DPTheory.ExactContinualCountingConstants.integer_upper :
∀ {T : ℕ},
  0 < T →
    ∀ {μ : ℝ},
      0 < μ →
        ∃ M,
          DPTheory.ExactContinualCountingConstants.Attains M
              DPTheory.ExactContinualCountingConstants.intCount
              DPTheory.ExactContinualCountingConstants.intAdj μ
              ((1 + (1 + Real.log ↑T) / Real.pi) / μ) ∧
            ∀ (x : Fin T → ℤ) (i : Fin T),
              ∫ (y : DPTheory.ExactContinualCountingConstants.Stream T), y i ∂M x =
                DPTheory.ExactContinualCountingConstants.intCount x i
```

### `DPTheory.ExactContinualCountingConstants.binary_upper_all` (`theorem`, L2325)

```lean
theorem DPTheory.ExactContinualCountingConstants.binary_upper_all :
∀ {T : ℕ} {μ : ℝ},
  0 < μ →
    μ ≤ 1 →
      32 ≤ Real.log (μ * ↑T) →
        ∃ M,
          DPTheory.ExactContinualCountingConstants.Attains M
            DPTheory.ExactContinualCountingConstants.count
            DPTheory.ExactContinualCountingConstants.bitAdj μ
            ((DPTheory.ExactContinualCountingConstants.center (μ * ↑T) + 20) / μ)
```

### `DPTheory.ExactContinualCountingConstants.scale_pos` (`theorem`, L2363)

```lean
theorem DPTheory.ExactContinualCountingConstants.scale_pos :
∀ {μ : ℝ}, 0 < μ → 0 < DPTheory.ExactContinualCountingConstants.noiseScale μ
```

### `DPTheory.ExactContinualCountingConstants.scale_ge` (`theorem`, L2366)

```lean
theorem DPTheory.ExactContinualCountingConstants.scale_ge :
∀ {μ : ℝ}, 0 < μ → μ ≤ DPTheory.ExactContinualCountingConstants.noiseScale μ
```

### `DPTheory.ExactContinualCountingConstants.prior_correction` (`theorem`, L2372)

```lean
theorem DPTheory.ExactContinualCountingConstants.prior_correction :
∀ {n : ℕ} {μ z : ℝ},
  0 < μ →
    32 ≤ z →
      0 < n →
        z ≤ 4 * ↑n ^ 2 * μ ^ 2 →
          √(Real.exp (μ ^ 2) - 1 + 80 / ↑n ^ 2) * (1 + 32 / z) ≤
            DPTheory.ExactContinualCountingConstants.noiseScale μ * (1 + 352 / z)
```

### `DPTheory.ExactContinualCountingConstants.binary_lower_all_orderTwo` (`theorem`, L2398)

```lean
theorem DPTheory.ExactContinualCountingConstants.binary_lower_all_orderTwo :
∀ {T : ℕ} {μ r : ℝ},
  0 < μ →
    μ ≤ 1 →
      32 ≤ Real.log (μ * ↑T) →
        ∀
          {M :
            DPTheory.ExactContinualCountingConstants.Bits T →
              MeasureTheory.Measure (DPTheory.ExactContinualCountingConstants.Stream T)},
          DPTheory.ProbRDP M DPTheory.ExactContinualCountingConstants.bitAdj 2 (2 * (μ ^ 2 / 2)) →
            DPTheory.ExactContinualCountingConstants.AvgAtMost M
                DPTheory.ExactContinualCountingConstants.count r →
              (DPTheory.ExactContinualCountingConstants.center (μ * ↑T) - 360) /
                  DPTheory.ExactContinualCountingConstants.noiseScale μ ≤
                r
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

### `DPTheory.ExactContinualCountingConstants.gaussian_gap` (`theorem`, L2461)

```lean
theorem DPTheory.ExactContinualCountingConstants.gaussian_gap :
∀ {μ : ℝ},
  0 < μ →
    ∀ (ε : ℝ),
      DPTheory.ExactContinualCountingConstants.gap (ProbabilityTheory.gaussianReal μ 1)
          (ProbabilityTheory.gaussianReal 0 1) (Real.exp ε) =
        DPTheory.ExactContinualCountingConstants.analyticDelta μ ε
```

### `DPTheory.ExactContinualCountingConstants.exact_calibration` (`theorem`, L2503)

```lean
theorem DPTheory.ExactContinualCountingConstants.exact_calibration :
∀ {μ ε δ : ℝ},
  0 < μ →
    0 ≤ δ →
      (DPTheory.ExactContinualCountingConstants.analyticDelta μ ε ≤ δ ↔
        ∀ (S : Set ℝ),
          MeasurableSet S →
            (ProbabilityTheory.gaussianReal μ 1) S ≤
              ENNReal.ofReal (Real.exp ε) * (ProbabilityTheory.gaussianReal 0 1) S +
                ENNReal.ofReal δ)
```

### `DPTheory.ExactContinualCountingConstants.Attains.approx` (`theorem`, L2509)

```lean
theorem DPTheory.ExactContinualCountingConstants.Attains.approx :
∀ {T : ℕ} {X : Type}
  {M : (Fin T → X) → MeasureTheory.Measure (DPTheory.ExactContinualCountingConstants.Stream T)}
  {q : (Fin T → X) → DPTheory.ExactContinualCountingConstants.Stream T}
  {A : (Fin T → X) → (Fin T → X) → Prop} {μ R ε : ℝ},
  DPTheory.ExactContinualCountingConstants.Attains M q A μ R →
    0 < μ →
      0 ≤ ε →
        DPTheory.ProbApproxDP M A ε (DPTheory.ExactContinualCountingConstants.analyticDelta μ ε)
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

### `DPTheory.ExactContinualCountingConstants.int_interval` (`theorem`, L2561)

```lean
theorem DPTheory.ExactContinualCountingConstants.int_interval :
∀ {T : ℕ} (d : DPTheory.ExactContinualCountingConstants.Model) {μ : ℝ},
  0 < μ →
    0 < T →
      (Real.log ↑T - 1) / Real.pi / DPTheory.ExactContinualCountingConstants.noiseScale μ ≤
          DPTheory.ExactContinualCountingConstants.intRisk d μ T ∧
        DPTheory.ExactContinualCountingConstants.intRisk d μ T ≤
          (1 + (1 + Real.log ↑T) / Real.pi) / μ
```

### `DPTheory.ExactContinualCountingConstants.biased_interval` (`theorem`, L2570)

```lean
theorem DPTheory.ExactContinualCountingConstants.biased_interval :
∀ {T : ℕ} (d : DPTheory.ExactContinualCountingConstants.Model),
  d.unbiased = false →
    ∀ {μ : ℝ},
      0 < μ →
        μ ≤ 1 →
          32 ≤ Real.log (μ * ↑T) →
            (DPTheory.ExactContinualCountingConstants.center (μ * ↑T) - 360) /
                  DPTheory.ExactContinualCountingConstants.noiseScale μ ≤
                DPTheory.ExactContinualCountingConstants.bitRisk d μ T ∧
              DPTheory.ExactContinualCountingConstants.bitRisk d μ T ≤
                (DPTheory.ExactContinualCountingConstants.center (μ * ↑T) + 20) / μ
```

### `DPTheory.ExactContinualCountingConstants.toInt_adj` (`theorem`, L2579)

```lean
theorem DPTheory.ExactContinualCountingConstants.toInt_adj :
∀ {T : ℕ} {x y : DPTheory.ExactContinualCountingConstants.Bits T},
  DPTheory.ExactContinualCountingConstants.bitAdj x y →
    DPTheory.ExactContinualCountingConstants.intAdj
      (DPTheory.ExactContinualCountingConstants.toInt x)
      (DPTheory.ExactContinualCountingConstants.toInt y)
```

### `DPTheory.ExactContinualCountingConstants.toInt_eq` (`theorem`, L2583)

```lean
theorem DPTheory.ExactContinualCountingConstants.toInt_eq :
∀ {T : ℕ} (x : DPTheory.ExactContinualCountingConstants.Bits T),
  DPTheory.ExactContinualCountingConstants.intCount
      (DPTheory.ExactContinualCountingConstants.toInt x) =
    DPTheory.ExactContinualCountingConstants.count x
```

### `DPTheory.ExactContinualCountingConstants.unbiased_interval` (`theorem`, L2590)

```lean
theorem DPTheory.ExactContinualCountingConstants.unbiased_interval :
∀ {T : ℕ} (d : DPTheory.ExactContinualCountingConstants.Model),
  d.unbiased = true →
    ∀ {μ : ℝ},
      0 < μ →
        0 < T →
          (Real.log ↑T - 1) / Real.pi / DPTheory.ExactContinualCountingConstants.noiseScale μ ≤
              DPTheory.ExactContinualCountingConstants.bitRisk d μ T ∧
            DPTheory.ExactContinualCountingConstants.bitRisk d μ T ≤
              (1 + (1 + Real.log ↑T) / Real.pi) / μ
```

### `DPTheory.ExactContinualCountingConstants.scale_ratio` (`theorem`, L2605)

```lean
theorem DPTheory.ExactContinualCountingConstants.scale_ratio :
∀ {μ : ℝ},
  0 < μ →
    μ < 1 →
      1 - μ ^ 2 ≤ μ / DPTheory.ExactContinualCountingConstants.noiseScale μ ∧
        μ / DPTheory.ExactContinualCountingConstants.noiseScale μ ≤ 1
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

### `DPTheory.ExactContinualCountingConstants.asymptotic_sandwich` (`theorem`, L2655)

```lean
theorem DPTheory.ExactContinualCountingConstants.asymptotic_sandwich :
∀ {μ z a r : ℕ → ℝ} {c d : ℝ},
  (∀ (k : ℕ), 0 < μ k) →
    Filter.Tendsto μ Filter.atTop (nhds 0) →
      Filter.Tendsto z Filter.atTop Filter.atTop →
        Filter.Tendsto (fun k => a k / z k) Filter.atTop (nhds (1 / Real.pi)) →
          (∀ᶠ (k : ℕ) in Filter.atTop,
              (a k - c) / DPTheory.ExactContinualCountingConstants.noiseScale (μ k) ≤ r k ∧
                r k ≤ (a k + d) / μ k) →
            Filter.Tendsto (fun k => μ k * r k / z k) Filter.atTop (nhds (1 / Real.pi))
```

### `DPTheory.ExactContinualCountingConstants.integer_leading` (`theorem`, L2679)

```lean
theorem DPTheory.ExactContinualCountingConstants.integer_leading :
∀ (d : DPTheory.ExactContinualCountingConstants.Model) {μ : ℕ → ℝ},
  (∀ (k : ℕ), 0 < μ k) →
    Filter.Tendsto μ Filter.atTop (nhds 0) →
      Filter.Tendsto
        (fun k => μ k * DPTheory.ExactContinualCountingConstants.intRisk d (μ k) k / Real.log ↑k)
        Filter.atTop (nhds (1 / Real.pi))
```

### `DPTheory.ExactContinualCountingConstants.binary_leading` (`theorem`, L2696)

```lean
theorem DPTheory.ExactContinualCountingConstants.binary_leading :
∀ (d : DPTheory.ExactContinualCountingConstants.Model),
  d.unbiased = false →
    ∀ {μ : ℕ → ℝ},
      (∀ (k : ℕ), 0 < μ k) →
        Filter.Tendsto μ Filter.atTop (nhds 0) →
          Filter.Tendsto (fun k => μ k * ↑k) Filter.atTop Filter.atTop →
            Filter.Tendsto
              (fun k =>
                μ k * DPTheory.ExactContinualCountingConstants.bitRisk d (μ k) k /
                  Real.log (μ k * ↑k))
              Filter.atTop (nhds (1 / Real.pi))
```

### `DPTheory.ExactContinualCountingConstants.concrete_binary_floor` (`theorem`, L2721)

```lean
theorem DPTheory.ExactContinualCountingConstants.concrete_binary_floor :
25 <
  (Real.log 64 - 1) * (1 - 1 / DPTheory.ExactContinualCountingConstants.total 256) / Real.pi /
    √(Real.exp (2 * (1 / 524288)) - 1 + 80 / 256 ^ 2)
```

### `DPTheory.ExactContinualCountingConstants.tri_int` (`theorem`, L2778)

```lean
theorem DPTheory.ExactContinualCountingConstants.tri_int :
∀ {Ω : Type} [inst : MeasurableSpace Ω] (P Q : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q],
  MeasureTheory.Integrable
    (fun y => 2 * ((P.rnDeriv Q y).toReal - 1) ^ 2 / ((P.rnDeriv Q y).toReal + 1)) Q
```

### `DPTheory.ExactContinualCountingConstants.tilt_area` (`theorem`, L2794)

```lean
theorem DPTheory.ExactContinualCountingConstants.tilt_area :
∀ {Ω : Type} [inst : MeasurableSpace Ω] {P Q : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q],
  P.AbsolutelyContinuous Q →
    ∫⁻ (t : ℝ) in Set.Ioi 0,
        ENNReal.ofReal (DPTheory.ExactContinualCountingConstants.tiltGap P Q t) =
      ENNReal.ofReal ((DPTheory.ExactContinualCountingConstants.triangular P Q + 4) / 16)
```

### `DPTheory.ExactContinualCountingConstants.triangular_transfer` (`theorem`, L2834)

```lean
theorem DPTheory.ExactContinualCountingConstants.triangular_transfer :
∀ {Ω Ξ : Type} [inst : MeasurableSpace Ω] [inst_1 : MeasurableSpace Ξ]
  {P Q : MeasureTheory.Measure Ω} {U V : MeasureTheory.Measure Ξ}
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q]
  [MeasureTheory.IsProbabilityMeasure U] [MeasureTheory.IsProbabilityMeasure V],
  U.AbsolutelyContinuous V →
    P.AbsolutelyContinuous Q →
      (∀ t ∈ Set.Icc 0 1, DPTheory.tradeoffFn V U t ≤ DPTheory.tradeoffFn Q P t) →
        DPTheory.ExactContinualCountingConstants.triangular P Q ≤
          DPTheory.ExactContinualCountingConstants.triangular U V
```

### `DPTheory.ExactContinualCountingConstants.gaussian_moment` (`theorem`, L2867)

```lean
theorem DPTheory.ExactContinualCountingConstants.gaussian_moment :
∀ (μ : ℝ) (n : ℕ),
  have r := fun y =>
    ((ProbabilityTheory.gaussianReal μ 1).rnDeriv (ProbabilityTheory.gaussianReal 0 1) y).toReal;
  MeasureTheory.Integrable (fun y => r y ^ n) (ProbabilityTheory.gaussianReal 0 1) ∧
    ∫ (y : ℝ), r y ^ n ∂ProbabilityTheory.gaussianReal 0 1 = Real.exp (↑n * (↑n - 1) / 2 * μ ^ 2)
```

### `DPTheory.ExactContinualCountingConstants.gaussian_triangular_bound` (`theorem`, L2894)

```lean
theorem DPTheory.ExactContinualCountingConstants.gaussian_triangular_bound :
∀ {μ : ℝ},
  μ ^ 2 ≤ 1 / 15 →
    DPTheory.ExactContinualCountingConstants.gaussTri μ ≤
      μ ^ 2 - (μ ^ 2) ^ 2 / 4 + 2000 * (μ ^ 2) ^ 3
```

### `DPTheory.ExactContinualCountingConstants.tri_score` (`theorem`, L2938)

```lean
theorem DPTheory.ExactContinualCountingConstants.tri_score :
∀ {Ω : Type} [inst : MeasurableSpace Ω] {P Q : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q],
  P.AbsolutelyContinuous Q →
    ∀ (f : Ω → ℝ),
      MeasureTheory.MemLp f 2 P →
        MeasureTheory.MemLp f 2 Q →
          2 * (∫ (y : Ω), f y ∂P - ∫ (y : Ω), f y ∂Q) ≤
            (∫ (y : Ω), f y ^ 2 ∂P + ∫ (y : Ω), f y ^ 2 ∂Q) / 2 +
              DPTheory.ExactContinualCountingConstants.triangular P Q
```

### `DPTheory.ExactContinualCountingConstants.centered_moment` (`theorem`, L2958)

```lean
theorem DPTheory.ExactContinualCountingConstants.centered_moment :
∀ {Ω : Type} [inst : MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure P] (f : Ω → ℝ),
  MeasureTheory.MemLp f 2 P →
    ∀ (s c : ℝ),
      ∫ (y : Ω), (s * (f y - c)) ^ 2 ∂P =
        s ^ 2 * (∫ (y : Ω), f y ^ 2 ∂P - 2 * c * ∫ (y : Ω), f y ∂P + c ^ 2)
```

### `DPTheory.ExactContinualCountingConstants.symmetric_score` (`theorem`, L2967)

```lean
theorem DPTheory.ExactContinualCountingConstants.symmetric_score :
∀ {Ω : Type} [inst : MeasurableSpace Ω] {P Q : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q] {C : ℝ},
  0 < C →
    P.AbsolutelyContinuous Q →
      DPTheory.ExactContinualCountingConstants.triangular P Q * (4 + C) ≤ 4 * C →
        ∀ (f g : Ω → ℝ),
          MeasureTheory.MemLp f 2 P →
            MeasureTheory.MemLp g 2 Q →
              ∀ (a : ℝ),
                (∀ (y : Ω), g y = f y + a) →
                  2 * (∫ (y : Ω), f y ∂P + a - ∫ (y : Ω), g y ∂Q) ≤
                    (∫ (y : Ω), f y ^ 2 ∂P - (∫ (y : Ω), f y ∂P) ^ 2 +
                          (∫ (y : Ω), g y ^ 2 ∂Q - (∫ (y : Ω), g y ∂Q) ^ 2)) /
                        2 +
                      C
```

### `DPTheory.ExactContinualCountingConstants.node_sum` (`theorem`, L3025)

```lean
theorem DPTheory.ExactContinualCountingConstants.node_sum :
∀ (n : ℕ) (f : ℕ → ℝ),
  ∑ k ∈ Finset.range (4 * n + 1), DPTheory.ExactContinualCountingConstants.node n k * f k =
    ∑ k ∈ Finset.range (4 * n),
      DPTheory.ExactContinualCountingConstants.weight n k * ((f (k + 1) + f k) / 2)
```

### `DPTheory.ExactContinualCountingConstants.edges_ge` (`theorem`, L3043)

```lean
theorem DPTheory.ExactContinualCountingConstants.edges_ge :
∀ (n : ℕ), ↑n ^ 3 ≤ DPTheory.ExactContinualCountingConstants.edges n
```

### `DPTheory.ExactContinualCountingConstants.symmetric_slice` (`theorem`, L3056)

```lean
theorem DPTheory.ExactContinualCountingConstants.symmetric_slice :
∀ {Ω : Type} [inst : MeasurableSpace Ω] {n : ℕ},
  0 < n →
    ∀ (M : ℕ → MeasureTheory.Measure Ω),
      (∀ (k : ℕ), MeasureTheory.IsProbabilityMeasure (M k)) →
        ∀ {C : ℝ},
          0 < C →
            (∀ k < 4 * n, DPTheory.ExactContinualCountingConstants.PairBound C (M (k + 1)) (M k)) →
              ∀ (f : ℕ → Ω → ℝ),
                (∀ (k : ℕ), MeasureTheory.MemLp (f k) 2 (M k)) →
                  ∀ (a : ℝ),
                    (∀ k < 4 * n, ∀ (y : Ω), f k y = f (k + 1) y + a) →
                      2 * a * DPTheory.ExactContinualCountingConstants.edges n ≤
                        ∑ k ∈ Finset.range (4 * n + 1),
                              DPTheory.ExactContinualCountingConstants.node n k *
                                ∫ (y : Ω), f k y ^ 2 ∂M k +
                            DPTheory.ExactContinualCountingConstants.edges n * C +
                          20 * ↑(4 * n + 1)
```

### `DPTheory.ExactContinualCountingConstants.symmetric_box` (`theorem`, L3095)

```lean
theorem DPTheory.ExactContinualCountingConstants.symmetric_box :
∀ {T : ℕ} {Ω : Type} [inst : MeasurableSpace Ω] {n : ℕ},
  0 < n →
    0 < T →
      ∀ (M : DPTheory.ExactContinualCountingConstants.Box T n → MeasureTheory.Measure Ω),
        (∀ (x : DPTheory.ExactContinualCountingConstants.Box T n),
            MeasureTheory.IsProbabilityMeasure (M x)) →
          ∀ {C : ℝ},
            0 < C →
              (∀ (x : DPTheory.ExactContinualCountingConstants.Box T n) (j : Fin T),
                  ∀ k < 4 * n,
                    DPTheory.ExactContinualCountingConstants.PairBound C
                      (M (DPTheory.ExactContinualCountingConstants.atLevel x j (k + 1)))
                      (M (DPTheory.ExactContinualCountingConstants.atLevel x j k))) →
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
                                  DPTheory.ExactContinualCountingConstants.edges n ≤
                                DPTheory.ExactContinualCountingConstants.edges n *
                                    (s ^ 2 * Real.pi ^ 2 * r ^ 2 + C) +
                                  20 * ↑(4 * n + 1)
```

### `DPTheory.ExactContinualCountingConstants.sym_binary` (`theorem`, L3153)

```lean
theorem DPTheory.ExactContinualCountingConstants.sym_binary :
∀ {m n : ℕ} {C r : ℝ},
  0 < n →
    0 < m →
      0 < C →
        ∀
          {M :
            DPTheory.ExactContinualCountingConstants.Bits (m * (4 * n)) →
              MeasureTheory.Measure
                (DPTheory.ExactContinualCountingConstants.Stream (m * (4 * n)))},
          (∀ (x : DPTheory.ExactContinualCountingConstants.Bits (m * (4 * n))),
              MeasureTheory.IsProbabilityMeasure (M x)) →
            (∀ (x y : DPTheory.ExactContinualCountingConstants.Bits (m * (4 * n))),
                DPTheory.ExactContinualCountingConstants.bitAdj x y →
                  DPTheory.ExactContinualCountingConstants.PairBound C (M x) (M y)) →
              DPTheory.ExactContinualCountingConstants.AvgAtMost M
                  DPTheory.ExactContinualCountingConstants.count r →
                (Real.log ↑m - 1) / Real.pi / √(C + 100 / ↑n ^ 2) ≤ r
```

### `DPTheory.ExactContinualCountingConstants.wide_geometry` (`theorem`, L3173)

```lean
theorem DPTheory.ExactContinualCountingConstants.wide_geometry :
∀ {T n : ℕ} {μ : ℝ},
  0 < μ →
    320 ≤ Real.log (μ * ↑T) →
      0 < n →
        √(Real.log (μ * ↑T)) / 2 ≤ μ * ↑n →
          μ * ↑n ≤ 9 * √(Real.log (μ * ↑T)) →
            have m := T / (4 * n);
            have z := Real.log (μ * ↑T);
            0 < m ∧
              z ≤ 4 * ↑n ^ 2 * μ ^ 2 ∧
                DPTheory.ExactContinualCountingConstants.center (μ * ↑T) - 25 ≤
                    Real.log ↑m / Real.pi ∧
                  √(↑T / ↑(m * (4 * n))) ≤ 1 + 320 / z
```

### `DPTheory.ExactContinualCountingConstants.uniform_symmetric_lower` (`theorem`, L3231)

```lean
theorem DPTheory.ExactContinualCountingConstants.uniform_symmetric_lower :
∀ {T : ℕ} {α C r : ℝ},
  0 < α →
    α ^ 2 ≤ C →
      1 ≤ Real.log (α * ↑T) →
        α ≤ 8 * √(Real.log (α * ↑T)) →
          ∀
            {M :
              DPTheory.ExactContinualCountingConstants.Bits T →
                MeasureTheory.Measure (DPTheory.ExactContinualCountingConstants.Stream T)},
            (∀ (x : DPTheory.ExactContinualCountingConstants.Bits T),
                MeasureTheory.IsProbabilityMeasure (M x)) →
              (∀ {d : ℕ} (h : d ≤ T) (x y : DPTheory.ExactContinualCountingConstants.Bits d),
                  DPTheory.ExactContinualCountingConstants.bitAdj x y →
                    DPTheory.ExactContinualCountingConstants.PairBound C
                      (DPTheory.ExactContinualCountingConstants.restrictRelease h M x)
                      (DPTheory.ExactContinualCountingConstants.restrictRelease h M y)) →
                DPTheory.ExactContinualCountingConstants.AvgAtMost M
                    DPTheory.ExactContinualCountingConstants.count r →
                  (DPTheory.ExactContinualCountingConstants.center (α * ↑T) - 500) / √C ≤ r
```

### `DPTheory.ExactContinualCountingConstants.symmetric_unbiased` (`theorem`, L3293)

```lean
theorem DPTheory.ExactContinualCountingConstants.symmetric_unbiased :
∀ {T : ℕ} {C r : ℝ},
  0 < T →
    0 < C →
      ∀
        {M :
          DPTheory.ExactContinualCountingConstants.Bits T →
            MeasureTheory.Measure (DPTheory.ExactContinualCountingConstants.Stream T)},
        (∀ (x : DPTheory.ExactContinualCountingConstants.Bits T),
            MeasureTheory.IsProbabilityMeasure (M x)) →
          (∀ (x y : DPTheory.ExactContinualCountingConstants.Bits T),
              DPTheory.ExactContinualCountingConstants.bitAdj x y →
                DPTheory.ExactContinualCountingConstants.PairBound C (M x) (M y)) →
            DPTheory.ExactContinualCountingConstants.Unbiased M →
              DPTheory.ExactContinualCountingConstants.AvgAtMost M
                  DPTheory.ExactContinualCountingConstants.count r →
                (Real.log ↑T - 1) / Real.pi / √C ≤ r
```

### `DPTheory.ExactContinualCountingConstants.fourth_bound` (`theorem`, L3351)

```lean
theorem DPTheory.ExactContinualCountingConstants.fourth_bound :
∀ {μ : ℝ},
  0 < μ →
    μ ≤ 1 / 10 →
      DPTheory.ExactContinualCountingConstants.gaussTri μ *
          (4 + DPTheory.ExactContinualCountingConstants.fourthC μ) ≤
        4 * DPTheory.ExactContinualCountingConstants.fourthC μ
```

### `DPTheory.ExactContinualCountingConstants.gdp_pair_bound` (`theorem`, L3365)

```lean
theorem DPTheory.ExactContinualCountingConstants.gdp_pair_bound :
∀ {Ω : Type} [inst : MeasurableSpace Ω] {P Q : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q] {C μ : ℝ},
  0 < C →
    DPTheory.ExactContinualCountingConstants.gaussTri μ * (4 + C) ≤ 4 * C →
      (∀ t ∈ Set.Icc 0 1, DPTheory.Paper03.gaussianTradeoff μ t ≤ DPTheory.tradeoffFn Q P t) →
        DPTheory.ExactContinualCountingConstants.PairBound C P Q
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

### `DPTheory.ExactContinualCountingConstants.gdp_risk_lower` (`theorem`, L3390)

```lean
theorem DPTheory.ExactContinualCountingConstants.gdp_risk_lower :
∀ {T : ℕ} (d : DPTheory.ExactContinualCountingConstants.Model),
  d.gdp = true →
    ∀ {μ : ℝ},
      0 < μ →
        μ ≤ 1 / 10 →
          32 ≤ Real.log (μ * ↑T) →
            0 < T →
              (if d.unbiased = true then (Real.log ↑T - 1) / Real.pi
                  else DPTheory.ExactContinualCountingConstants.center (μ * ↑T) - 500) /
                  √(DPTheory.ExactContinualCountingConstants.fourthC μ) ≤
                DPTheory.ExactContinualCountingConstants.bitRisk d μ T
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

### `DPTheory.ExactContinualCountingConstants.explicit_crossovers` (`theorem`, L3479)

```lean
theorem DPTheory.ExactContinualCountingConstants.explicit_crossovers :
∀ {T ε δ : ℝ},
  1 < T →
    0 < ε →
      (DPTheory.ExactContinualCountingConstants.BeatsLeading
            DPTheory.ExactContinualCountingConstants.akCost T ε δ ↔
          Real.pi ^ 2 / 2 * DPTheory.ExactContinualCountingConstants.akCost * Real.log T <
            Real.log (1 / δ)) ∧
        (DPTheory.ExactContinualCountingConstants.BeatsLeading
              DPTheory.ExactContinualCountingConstants.signed19Cost T ε δ ↔
            Real.pi ^ 2 / 2 * DPTheory.ExactContinualCountingConstants.signed19Cost * Real.log T <
              Real.log (1 / δ)) ∧
          (DPTheory.ExactContinualCountingConstants.BeatsLeading
              DPTheory.ExactContinualCountingConstants.binaryCost T ε δ ↔
            Real.pi ^ 2 / 2 * DPTheory.ExactContinualCountingConstants.binaryCost * Real.log T <
              Real.log (1 / δ))
```

### `DPTheory.ExactContinualCountingConstants.log19_bounds` (`theorem`, L3485)

```lean
theorem DPTheory.ExactContinualCountingConstants.log19_bounds :
2.944438 < Real.log 19 ∧ Real.log 19 < 2.944440
```

### `DPTheory.ExactContinualCountingConstants.crossover_decimals` (`theorem`, L3492)

```lean
theorem DPTheory.ExactContinualCountingConstants.crossover_decimals :
(1.052 < Real.pi ^ 2 / 2 * DPTheory.ExactContinualCountingConstants.akCost ∧
    Real.pi ^ 2 / 2 * DPTheory.ExactContinualCountingConstants.akCost < 1.0521) ∧
  (1.831 < Real.pi ^ 2 / 2 * DPTheory.ExactContinualCountingConstants.signed19Cost ∧
      Real.pi ^ 2 / 2 * DPTheory.ExactContinualCountingConstants.signed19Cost < 1.8314) ∧
    14.818 < Real.pi ^ 2 / 2 * DPTheory.ExactContinualCountingConstants.binaryCost ∧
      Real.pi ^ 2 / 2 * DPTheory.ExactContinualCountingConstants.binaryCost < 14.8182
```

### `DPTheory.ExactContinualCountingConstants.concrete_binary_crossover` (`theorem`, L3507)

```lean
theorem DPTheory.ExactContinualCountingConstants.concrete_binary_crossover :
DPTheory.ExactContinualCountingConstants.BeatsLeading
    DPTheory.ExactContinualCountingConstants.binaryCost 65536 (1 / 2) (65536 ^ 15)⁻¹ ∧
  ¬DPTheory.ExactContinualCountingConstants.BeatsLeading
      DPTheory.ExactContinualCountingConstants.binaryCost 65536 (1 / 2) (65536 ^ 14)⁻¹
```

### `DPTheory.ExactContinualCountingConstants.concrete_fourth_order` (`theorem`, L3520)

```lean
theorem DPTheory.ExactContinualCountingConstants.concrete_fourth_order :
∀ (d : DPTheory.ExactContinualCountingConstants.Model),
  d.gdp = true →
    have T := 2 ^ 1048576;
    have μ := 1 / 64;
    170 < μ ^ 2 * Real.log ↑T ∧
      μ ^ 4 * Real.log ↑T < 1 / 20 ∧
        |μ *
                (DPTheory.ExactContinualCountingConstants.bitRisk
                    { gdp := d.gdp, maxError := d.maxError, online := d.online, unbiased := true } μ
                    T -
                  DPTheory.ExactContinualCountingConstants.bitRisk
                    { gdp := d.gdp, maxError := d.maxError, online := d.online, unbiased := false }
                    μ T) -
              (Real.log (Real.log (μ * ↑T)) / (2 * Real.pi) + Real.log (1 / μ) / Real.pi)| ≤
          653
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

### `DPTheory.ExactContinualCountingConstants.moment_bound` (`theorem`, L3566)

```lean
theorem DPTheory.ExactContinualCountingConstants.moment_bound :
∀ {β : Type} [inst : MeasurableSpace β] {μ ν : MeasureTheory.Measure β}
  [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν] {r c : ℝ},
  1 < r →
    0 ≤ c →
      DPTheory.renyiDiv r μ ν ≤ ENNReal.ofReal c →
        μ.AbsolutelyContinuous ν ∧
          ∫⁻ (x : β), μ.rnDeriv ν x ^ r ∂ν ≤ ENNReal.ofReal (Real.exp ((r - 1) * c))
```

### `DPTheory.ExactContinualCountingConstants.klDiv_le_of_forall_renyiDiv_le` (`theorem`, L3598)

```lean
theorem DPTheory.ExactContinualCountingConstants.klDiv_le_of_forall_renyiDiv_le :
∀ {β : Type} [inst : MeasurableSpace β] {μ ν : MeasureTheory.Measure β}
  [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν] {ρ : ℝ},
  0 ≤ ρ →
    (∀ (r : ℝ), 1 < r → DPTheory.renyiDiv r μ ν ≤ ENNReal.ofReal (r * ρ)) →
      InformationTheory.klDiv μ ν ≤ ENNReal.ofReal ρ
```

### `DPTheory.ExactContinualCountingConstants.denom_pos` (`theorem`, L3717)

```lean
theorem DPTheory.ExactContinualCountingConstants.denom_pos :
∀ {b t : ℝ}, b ^ 2 < 1 → t ∈ Set.Icc 0 1 → 0 < 1 - b ^ 2 * t ^ 2
```

### `DPTheory.ExactContinualCountingConstants.kernel_cont` (`theorem`, L3723)

```lean
theorem DPTheory.ExactContinualCountingConstants.kernel_cont :
∀ {b : ℝ},
  b ^ 2 < 1 → ContinuousOn (DPTheory.ExactContinualCountingConstants.entropyKernel b) (Set.Icc 0 1)
```

### `DPTheory.ExactContinualCountingConstants.kernel_area` (`theorem`, L3727)

```lean
theorem DPTheory.ExactContinualCountingConstants.kernel_area :
∀ {b : ℝ},
  b ^ 2 < 1 →
    ∫ (t : ℝ) in 0..1, DPTheory.ExactContinualCountingConstants.entropyKernel b t =
      b / 2 * Real.log ((1 + b) / (1 - b))
```

### `DPTheory.ExactContinualCountingConstants.entropy_tangent` (`theorem`, L3748)

```lean
theorem DPTheory.ExactContinualCountingConstants.entropy_tangent :
∀ {b : ℝ},
  b ^ 2 < 1 →
    ∃ k,
      0 < k ∧
        ∀ (z : ℝ),
          z ^ 2 < 1 →
            b / 2 * Real.log ((1 + b) / (1 - b)) + k * (z ^ 2 - b ^ 2) ≤
              z / 2 * Real.log ((1 + z) / (1 - z))
```

### `DPTheory.ExactContinualCountingConstants.contrast_identity` (`theorem`, L3777)

```lean
theorem DPTheory.ExactContinualCountingConstants.contrast_identity :
∀ (x : ℝ),
  0 < x →
    have z := (x - 1) / (x + 1);
    z ^ 2 < 1 ∧ (1 + z) / (1 - z) = x
```

### `DPTheory.ExactContinualCountingConstants.tanh_contrast` (`theorem`, L3786)

```lean
theorem DPTheory.ExactContinualCountingConstants.tanh_contrast :
∀ (u : ℝ), Real.tanh u = (Real.exp (2 * u) - 1) / (Real.exp (2 * u) + 1)
```

### `DPTheory.ExactContinualCountingConstants.zcdp_pair_bound` (`theorem`, L3793)

```lean
theorem DPTheory.ExactContinualCountingConstants.zcdp_pair_bound :
∀ {Ω : Type} [inst : MeasurableSpace Ω] {P Q : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q] {u : ℝ},
  0 < u →
    InformationTheory.klDiv P Q ≤
        ENNReal.ofReal (DPTheory.ExactContinualCountingConstants.budget u) →
      InformationTheory.klDiv Q P ≤
          ENNReal.ofReal (DPTheory.ExactContinualCountingConstants.budget u) →
        DPTheory.ExactContinualCountingConstants.PairBound
          (DPTheory.ExactContinualCountingConstants.sharpC u) P Q
```

### `DPTheory.ExactContinualCountingConstants.gaussTri_range` (`theorem`, L3855)

```lean
theorem DPTheory.ExactContinualCountingConstants.gaussTri_range :
∀ {μ : ℝ},
  0 < μ →
    0 < DPTheory.ExactContinualCountingConstants.gaussTri μ ∧
      DPTheory.ExactContinualCountingConstants.gaussTri μ < 4
```

### `DPTheory.ExactContinualCountingConstants.exactGDP_spec` (`theorem`, L3898)

```lean
theorem DPTheory.ExactContinualCountingConstants.exactGDP_spec :
∀ {μ : ℝ},
  0 < μ →
    0 < DPTheory.ExactContinualCountingConstants.exactGDP μ ∧
      DPTheory.ExactContinualCountingConstants.gaussTri μ *
          (4 + DPTheory.ExactContinualCountingConstants.exactGDP μ) =
        4 * DPTheory.ExactContinualCountingConstants.exactGDP μ
```

### `DPTheory.ExactContinualCountingConstants.sharp_pos` (`theorem`, L3905)

```lean
theorem DPTheory.ExactContinualCountingConstants.sharp_pos :
∀ {u : ℝ}, 0 < u → 0 < DPTheory.ExactContinualCountingConstants.sharpC u
```

### `DPTheory.ExactContinualCountingConstants.repaired_geometry` (`theorem`, L3910)

```lean
theorem DPTheory.ExactContinualCountingConstants.repaired_geometry :
∀ {T : ℕ} {C : ℝ},
  0 < C →
    Real.exp 1 ≤ √C * ↑T →
      2 ≤ ⌈2 * Real.pi * √(Real.log (√C * ↑T) / C)⌉₊ →
        1 ≤ Real.log (√C * ↑T) ∧ √C ≤ 8 * √(Real.log (√C * ↑T))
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

### `DPTheory.ExactContinualCountingConstants.integer_symmetric_lower` (`theorem`, L3957)

```lean
theorem DPTheory.ExactContinualCountingConstants.integer_symmetric_lower :
∀ {T : ℕ} {C r : ℝ},
  0 < T →
    0 < C →
      ∀
        {M :
          DPTheory.ExactContinualCountingConstants.Integers T →
            MeasureTheory.Measure (DPTheory.ExactContinualCountingConstants.Stream T)},
        (∀ (x : DPTheory.ExactContinualCountingConstants.Integers T),
            MeasureTheory.IsProbabilityMeasure (M x)) →
          (∀ (x y : DPTheory.ExactContinualCountingConstants.Integers T),
              DPTheory.ExactContinualCountingConstants.intAdj x y →
                DPTheory.ExactContinualCountingConstants.PairBound C (M x) (M y)) →
            DPTheory.ExactContinualCountingConstants.AvgAtMost M
                DPTheory.ExactContinualCountingConstants.intCount r →
              (Real.log ↑T - 1) / Real.pi / √C ≤ r
```

### `DPTheory.ExactContinualCountingConstants.integer_exact_gdp` (`theorem`, L3983)

```lean
theorem DPTheory.ExactContinualCountingConstants.integer_exact_gdp :
∀ {T : ℕ} {μ r : ℝ},
  0 < T →
    0 < μ →
      ∀
        {M :
          DPTheory.ExactContinualCountingConstants.Integers T →
            MeasureTheory.Measure (DPTheory.ExactContinualCountingConstants.Stream T)},
        DPTheory.ProbFDP M DPTheory.ExactContinualCountingConstants.intAdj
            (DPTheory.Paper03.gaussianTradeoff μ) →
          DPTheory.ExactContinualCountingConstants.AvgAtMost M
              DPTheory.ExactContinualCountingConstants.intCount r →
            (Real.log ↑T - 1) / Real.pi / √(DPTheory.ExactContinualCountingConstants.exactGDP μ) ≤ r
```

### `DPTheory.ExactContinualCountingConstants.integer_exact_zcdp` (`theorem`, L3992)

```lean
theorem DPTheory.ExactContinualCountingConstants.integer_exact_zcdp :
∀ {T : ℕ} {u r : ℝ},
  0 < T →
    0 < u →
      ∀
        {M :
          DPTheory.ExactContinualCountingConstants.Integers T →
            MeasureTheory.Measure (DPTheory.ExactContinualCountingConstants.Stream T)},
        DPTheory.ProbZCDP M DPTheory.ExactContinualCountingConstants.intAdj
            (DPTheory.ExactContinualCountingConstants.budget u) →
          DPTheory.ExactContinualCountingConstants.AvgAtMost M
              DPTheory.ExactContinualCountingConstants.intCount r →
            (Real.log ↑T - 1) / Real.pi / √(DPTheory.ExactContinualCountingConstants.sharpC u) ≤ r
```

### `DPTheory.ExactContinualCountingConstants.theta_limit` (`theorem`, L4012)

```lean
theorem DPTheory.ExactContinualCountingConstants.theta_limit :
Filter.Tendsto (fun ρ => DPTheory.ExactContinualCountingConstants.theta ρ 0) Filter.atTop (nhds 1)
```

### `DPTheory.ExactContinualCountingConstants.lattice_limit` (`theorem`, L4030)

```lean
theorem DPTheory.ExactContinualCountingConstants.lattice_limit :
Filter.Tendsto (fun ρ => Real.exp ρ * DPTheory.ExactContinualCountingConstants.latticeMSE ρ)
  Filter.atTop (nhds 2)
```

### `DPTheory.ExactContinualCountingConstants.budget_limits` (`theorem`, L4083)

```lean
theorem DPTheory.ExactContinualCountingConstants.budget_limits :
Filter.Tendsto DPTheory.ExactContinualCountingConstants.budget Filter.atTop Filter.atTop ∧
  Filter.Tendsto
    (fun u =>
      DPTheory.ExactContinualCountingConstants.sharpC u /
        Real.exp (DPTheory.ExactContinualCountingConstants.budget u))
    Filter.atTop (nhds 1)
```

### `DPTheory.ExactContinualCountingConstants.discrete_gaussian_factor` (`theorem`, L4110)

```lean
theorem DPTheory.ExactContinualCountingConstants.discrete_gaussian_factor :
Filter.Tendsto
  (fun u =>
    DPTheory.ExactContinualCountingConstants.latticeMSE
        (DPTheory.ExactContinualCountingConstants.budget u) *
      DPTheory.ExactContinualCountingConstants.sharpC u)
  Filter.atTop (nhds 2)
```

### `DPTheory.ExactContinualCountingConstants.atten_limit` (`theorem`, L4130)

```lean
theorem DPTheory.ExactContinualCountingConstants.atten_limit :
∀ (t : ℝ),
  Filter.Tendsto (fun μ => DPTheory.ExactContinualCountingConstants.atten μ t) Filter.atTop (nhds 1)
```

### `DPTheory.ExactContinualCountingConstants.atten_le` (`theorem`, L4134)

```lean
theorem DPTheory.ExactContinualCountingConstants.atten_le :
∀ (μ t : ℝ), DPTheory.ExactContinualCountingConstants.atten μ t ≤ 1
```

### `DPTheory.ExactContinualCountingConstants.overlap_limit` (`theorem`, L4137)

```lean
theorem DPTheory.ExactContinualCountingConstants.overlap_limit :
Filter.Tendsto DPTheory.ExactContinualCountingConstants.overlap Filter.atTop (nhds (Real.pi / 2))
```

### `DPTheory.ExactContinualCountingConstants.roundTail_limit` (`theorem`, L4161)

```lean
theorem DPTheory.ExactContinualCountingConstants.roundTail_limit :
Filter.Tendsto DPTheory.ExactContinualCountingConstants.roundTail Filter.atTop (nhds 1)
```

### `DPTheory.ExactContinualCountingConstants.density_shift` (`theorem`, L4208)

```lean
theorem DPTheory.ExactContinualCountingConstants.density_shift :
∀ {μ : ℝ},
  0 < μ →
    ∀ (t : ℝ),
      ProbabilityTheory.gaussianPDFReal 0 1 (μ / 2 + 2 / μ * t) =
        ProbabilityTheory.gaussianPDFReal 0 1 (μ / 2) * Real.exp (-t) *
          DPTheory.ExactContinualCountingConstants.atten μ t
```

### `DPTheory.ExactContinualCountingConstants.affine_integral` (`theorem`, L4217)

```lean
theorem DPTheory.ExactContinualCountingConstants.affine_integral :
∀ {μ : ℝ}, 0 < μ → ∀ (f : ℝ → ℝ), ∫ (y : ℝ), f y = 2 / μ * ∫ (t : ℝ), f (μ / 2 + 2 / μ * t)
```

### `DPTheory.ExactContinualCountingConstants.overlap_identity` (`theorem`, L4223)

```lean
theorem DPTheory.ExactContinualCountingConstants.overlap_identity :
∀ {μ : ℝ},
  0 < μ →
    4 - DPTheory.ExactContinualCountingConstants.gaussTri μ =
      8 * DPTheory.ExactContinualCountingConstants.edgeDensity μ *
        DPTheory.ExactContinualCountingConstants.overlap μ
```

### `DPTheory.ExactContinualCountingConstants.roundPlus_identity` (`theorem`, L4278)

```lean
theorem DPTheory.ExactContinualCountingConstants.roundPlus_identity :
∀ {μ : ℝ},
  0 < μ →
    ∫ (y : ℝ),
        DPTheory.ExactContinualCountingConstants.roundPlus μ y ^
          2 ∂ProbabilityTheory.gaussianReal 0 1 =
      DPTheory.ExactContinualCountingConstants.edgeDensity μ *
        DPTheory.ExactContinualCountingConstants.roundTail μ
```

### `DPTheory.ExactContinualCountingConstants.rounded_identity` (`theorem`, L4297)

```lean
theorem DPTheory.ExactContinualCountingConstants.rounded_identity :
∀ {μ : ℝ},
  0 < μ →
    0 < DPTheory.ExactContinualCountingConstants.roundTail μ →
      DPTheory.ExactContinualCountingConstants.roundedMSE μ =
        2 * DPTheory.ExactContinualCountingConstants.edgeDensity μ *
          DPTheory.ExactContinualCountingConstants.roundTail μ
```

### `DPTheory.ExactContinualCountingConstants.edgeDensity_limit` (`theorem`, L4326)

```lean
theorem DPTheory.ExactContinualCountingConstants.edgeDensity_limit :
Filter.Tendsto DPTheory.ExactContinualCountingConstants.edgeDensity Filter.atTop (nhds 0)
```

### `DPTheory.ExactContinualCountingConstants.rounded_gaussian_factor` (`theorem`, L4342)

```lean
theorem DPTheory.ExactContinualCountingConstants.rounded_gaussian_factor :
Filter.Tendsto
  (fun μ =>
    DPTheory.ExactContinualCountingConstants.roundedMSE μ *
      DPTheory.ExactContinualCountingConstants.exactGDP μ)
  Filter.atTop (nhds (8 / Real.pi))
```

### `DPTheory.ExactContinualCountingConstants.measurable_round_div` (`theorem`, L4372)

```lean
theorem DPTheory.ExactContinualCountingConstants.measurable_round_div :
∀ {μ : ℝ}, 0 < μ → Measurable fun y => round (y / μ)
```

### `DPTheory.ExactContinualCountingConstants.rounded_private` (`theorem`, L4379)

```lean
theorem DPTheory.ExactContinualCountingConstants.rounded_private :
∀ (T : ℕ) {μ : ℝ},
  0 < μ →
    DPTheory.ProbFDP (DPTheory.ExactContinualCountingConstants.roundedEncoder T μ)
      DPTheory.ExactContinualCountingConstants.intAdj (DPTheory.Paper03.gaussianTradeoff μ)
```

### `DPTheory.ExactContinualCountingConstants.round_ae` (`theorem`, L4396)

```lean
theorem DPTheory.ExactContinualCountingConstants.round_ae :
∀ {μ : ℝ},
  0 < μ →
    (fun y => ↑(round (y / μ))) =ᵐ[ProbabilityTheory.gaussianReal 0 1]
      DPTheory.ExactContinualCountingConstants.roundNoise μ
```

### `DPTheory.ExactContinualCountingConstants.round_moments` (`theorem`, L4430)

```lean
theorem DPTheory.ExactContinualCountingConstants.round_moments :
∀ {μ : ℝ},
  0 < μ →
    have f := fun y => ↑(round (y / μ));
    MeasureTheory.MemLp f 2 (ProbabilityTheory.gaussianReal 0 1) ∧
      ∫ (y : ℝ), f y ∂ProbabilityTheory.gaussianReal 0 1 = 0 ∧
        ∫ (y : ℝ), f y ^ 2 ∂ProbabilityTheory.gaussianReal 0 1 =
          DPTheory.ExactContinualCountingConstants.roundedMSE μ
```

### `DPTheory.ExactContinualCountingConstants.lattice_moments` (`theorem`, L4461)

```lean
theorem DPTheory.ExactContinualCountingConstants.lattice_moments :
∀ {ρ : ℝ} (hρ : 0 < ρ),
  have N := (DPTheory.ExactContinualCountingConstants.lattice ρ hρ 0).toMeasure;
  MeasureTheory.MemLp (fun j => ↑j) 2 N ∧
    ∫ (j : ℤ), ↑j ∂N = 0 ∧
      ∫ (j : ℤ), ↑j ^ 2 ∂N = DPTheory.ExactContinualCountingConstants.latticeMSE ρ
```

### `DPTheory.ExactContinualCountingConstants.sign_image_moments` (`theorem`, L4529)

```lean
theorem DPTheory.ExactContinualCountingConstants.sign_image_moments :
∀ {T : ℕ} {Ω : Type} [inst : MeasurableSpace Ω] (N : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure N] (f : Ω → ℤ),
  Measurable f →
    MeasureTheory.MemLp (fun z => ↑(f z)) 2 N →
      ∫ (z : Ω), ↑(f z) ∂N = 0 →
        ∀ {v : ℝ},
          ∫ (z : Ω), ↑(f z) ^ 2 ∂N = v →
            ∀ {H : Matrix (Fin T) (Fin T) ℝ},
              (∀ (i j : Fin T), H i j ^ 2 = 1) →
                ∀
                  {M :
                    DPTheory.ExactContinualCountingConstants.Integers T →
                      MeasureTheory.Measure (DPTheory.ExactContinualCountingConstants.Integers T)},
                  (∀ (x : DPTheory.ExactContinualCountingConstants.Integers T),
                      M x =
                        MeasureTheory.Measure.map (fun z i => x i + f (z i))
                          (MeasureTheory.Measure.pi fun x => N)) →
                    DPTheory.ExactContinualCountingConstants.ImageMoments H M v
```

### `DPTheory.ExactContinualCountingConstants.discrete_sign_release` (`theorem`, L4587)

```lean
theorem DPTheory.ExactContinualCountingConstants.discrete_sign_release :
∀ {T : ℕ} {H : Matrix (Fin T) (Fin T) ℝ},
  (∀ (i j : Fin T), H i j ^ 2 = 1) →
    ∀ {ρ : ℝ} (hρ : 0 < ρ),
      DPTheory.ProbZCDP
          (DPTheory.ExactContinualCountingConstants.imageRelease H
            (DPTheory.ExactContinualCountingConstants.discreteEncoder T hρ))
          DPTheory.ExactContinualCountingConstants.intAdj ρ ∧
        DPTheory.ExactContinualCountingConstants.ImageMoments H
          (DPTheory.ExactContinualCountingConstants.discreteEncoder T hρ)
          (DPTheory.ExactContinualCountingConstants.latticeMSE ρ)
```

### `DPTheory.ExactContinualCountingConstants.rounded_sign_release` (`theorem`, L4601)

```lean
theorem DPTheory.ExactContinualCountingConstants.rounded_sign_release :
∀ {T : ℕ} {H : Matrix (Fin T) (Fin T) ℝ},
  (∀ (i j : Fin T), H i j ^ 2 = 1) →
    ∀ {μ : ℝ},
      0 < μ →
        DPTheory.ProbFDP
            (DPTheory.ExactContinualCountingConstants.imageRelease H
              (DPTheory.ExactContinualCountingConstants.roundedEncoder T μ))
            DPTheory.ExactContinualCountingConstants.intAdj (DPTheory.Paper03.gaussianTradeoff μ) ∧
          DPTheory.ExactContinualCountingConstants.ImageMoments H
            (DPTheory.ExactContinualCountingConstants.roundedEncoder T μ)
            (DPTheory.ExactContinualCountingConstants.roundedMSE μ)
```

### `DPTheory.ExactContinualCountingConstants.strict_fourth_order` (`theorem`, L4630)

```lean
theorem DPTheory.ExactContinualCountingConstants.strict_fourth_order :
∀ (d : DPTheory.ExactContinualCountingConstants.Model),
  d.gdp = true →
    have T := ⌈Real.exp (Real.exp 12288)⌉₊;
    have μ := Real.exp (-4096);
    4096 < μ ^ 2 * Real.log ↑T ∧
      μ ^ 4 * Real.log ↑T < 1 / 100 ∧
        DPTheory.ExactContinualCountingConstants.bitRisk
            { gdp := d.gdp, maxError := d.maxError, online := d.online, unbiased := false } μ T <
          DPTheory.ExactContinualCountingConstants.bitRisk
            { gdp := d.gdp, maxError := d.maxError, online := d.online, unbiased := true } μ T
```

### `DPTheory.ExactContinualCountingConstants.concrete_binary_factor` (`theorem`, L4678)

```lean
theorem DPTheory.ExactContinualCountingConstants.concrete_binary_factor :
∀ {m : ℕ} (L : Matrix (Fin 65536) (Fin m) ℝ) (R : Matrix (Fin m) (Fin 65536) ℝ),
  L * R = DPTheory.Paper09.prefixSum 65536 →
    ∀ {v : NNReal},
      DPTheory.ProbZCDP (DPTheory.Paper09.dpMFReleaseMech L R v) DPTheory.Paper09.SingleEntryAdj
          ((1 / 2) ^ 2 / (4 * 20 * Real.log 65536)) →
        DPTheory.ExactContinualCountingConstants.binaryCost * Real.log 65536 ^ 3 / (1 / 2) ^ 2 <
            DPTheory.Paper09.calibratedFrobRMSE L v ^ 2 ∧
          DPTheory.ExactContinualCountingConstants.binaryCost * Real.log 65536 ^ 3 / (1 / 2) ^ 2 <
            DPTheory.Paper09.calibratedInfRMSE L v ^ 2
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

## 5. Index of Remaining Public Declarations (0)

_None._
