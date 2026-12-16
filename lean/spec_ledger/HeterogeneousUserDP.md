# Kernel SpecAudit Ledger: `HeterogeneousUserDP.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/HeterogeneousUserDP.lean` |
| Module | `DPTheory.Papers.HeterogeneousUserDP` |
| SHA-256 | `df666eb49ab220965735e53ffd10e03b8ebf5c07d982fdb2b3182a9c8b733f3e` |
| Line Count | 4,120 |
| Total Local Kernel Declarations | 554 |
| User-Visible Declarations | 286 (285 public, 1 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 3 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 62 / 62 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 2 |
| Negative-Control / Anti-Gaming Theorems | 3 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (92)

### `DPTheory.HeterogeneousUserDP.Data` (`abbrev`, L89)

```lean
abbrev DPTheory.HeterogeneousUserDP.Data :
{ι : Type} → (ι → ℕ) → Type → Type
:=
fun {ι} m X => (i : ι) → Fin (m i) → X
```

### `DPTheory.HeterogeneousUserDP.Replace` (`def`, L91)

```lean
def DPTheory.HeterogeneousUserDP.Replace :
{ι : Type} →
  {m : ι → ℕ} →
    {X : Type} →
      DPTheory.HeterogeneousUserDP.Data m X → DPTheory.HeterogeneousUserDP.Data m X → Prop
:=
fun {ι} {m} {X} x y => ∃ i, ∀ (j : ι), j ≠ i → x j = y j
```

### `DPTheory.HeterogeneousUserDP.PrivateData` (`abbrev`, L94)

```lean
abbrev DPTheory.HeterogeneousUserDP.PrivateData :
ℕ → ℕ → Type → Type
:=
fun n M X => Fin n → (k : ↑(Set.Icc 1 M)) × (Fin ↑k → X)
```

### `DPTheory.HeterogeneousUserDP.PrivateReplace` (`def`, L97)

```lean
def DPTheory.HeterogeneousUserDP.PrivateReplace :
{n M : ℕ} →
  {X : Type} →
    DPTheory.HeterogeneousUserDP.PrivateData n M X →
      DPTheory.HeterogeneousUserDP.PrivateData n M X → Prop
:=
fun {n M} {X} x y => ∃ i, ∀ (j : Fin n), j ≠ i → x j = y j
```

### `DPTheory.HeterogeneousUserDP.Feasible` (`def`, L102)

```lean
def DPTheory.HeterogeneousUserDP.Feasible :
{ι : Type} → [Fintype ι] → (ι → ℝ) → (ι → ℝ) → ℝ → Prop
:=
fun {ι} [Fintype ι] a x b => ∑ i, a i * x i = 1 ∧ ∀ (i : ι), 0 ≤ x i ∧ x i ≤ b
```

### `DPTheory.HeterogeneousUserDP.cost` (`def`, L106)

```lean
def DPTheory.HeterogeneousUserDP.cost :
{ι : Type} → [Fintype ι] → ℝ → (ι → ℝ) → ℝ → ℝ
:=
fun {ι} [Fintype ι] L x b => ∑ i, x i ^ 2 + L * b ^ 2
```

### `DPTheory.HeterogeneousUserDP.excess` (`def`, L109)

```lean
def DPTheory.HeterogeneousUserDP.excess :
{ι : Type} → [Fintype ι] → (ι → ℝ) → ℝ → ℝ
:=
fun {ι} [Fintype ι] a s => ∑ i, max (a i - s) 0
```

### `DPTheory.HeterogeneousUserDP.mass` (`def`, L111)

```lean
def DPTheory.HeterogeneousUserDP.mass :
{ι : Type} → [Fintype ι] → (ι → ℝ) → ℝ → ℝ
:=
fun {ι} [Fintype ι] a s => ∑ i, a i * min (a i) s
```

### `DPTheory.HeterogeneousUserDP.Root` (`def`, L113)

```lean
def DPTheory.HeterogeneousUserDP.Root :
{ι : Type} → [Fintype ι] → (ι → ℝ) → ℝ → ℝ → Prop
:=
fun {ι} [Fintype ι] a L s => L * s = DPTheory.HeterogeneousUserDP.excess a s
```

### `DPTheory.HeterogeneousUserDP.scaled` (`def`, L151)

```lean
def DPTheory.HeterogeneousUserDP.scaled :
{ι : Type} → [Fintype ι] → (ι → ℝ) → ℝ → ι → ℝ
:=
fun {ι} [Fintype ι] a s i => min (a i) s / DPTheory.HeterogeneousUserDP.mass a s
```

### `DPTheory.HeterogeneousUserDP.fill` (`def`, L351)

```lean
def DPTheory.HeterogeneousUserDP.fill :
{ι : Type} →
  {m : ι → ℕ} →
    {X : Type} →
      [DecidableEq ι] →
        Finset ι →
          DPTheory.HeterogeneousUserDP.Data m X →
            DPTheory.HeterogeneousUserDP.Data m X → DPTheory.HeterogeneousUserDP.Data m X
:=
fun {ι} {m} {X} [DecidableEq ι] H dummy x i => if i ∈ H then dummy i else x i
```

### `DPTheory.HeterogeneousUserDP.atom` (`def`, L376)

```lean
def DPTheory.HeterogeneousUserDP.atom :
ℝ → Bool → ℝ
:=
fun t b => √((1 + if b = true then t else -t) / 2)
```

### `DPTheory.HeterogeneousUserDP.row` (`def`, L379)

```lean
def DPTheory.HeterogeneousUserDP.row :
ℝ → {k : ℕ} → (Fin k → Bool) → ℝ
:=
fun t {k} x => ∏ j, DPTheory.HeterogeneousUserDP.atom t (x j)
```

### `DPTheory.HeterogeneousUserDP.amplitude` (`def`, L441)

```lean
def DPTheory.HeterogeneousUserDP.amplitude :
{ι : Type} → [Fintype ι] → {m : ι → ℕ} → (ι → ℝ) → DPTheory.HeterogeneousUserDP.Data m Bool → ℝ
:=
fun {ι} [Fintype ι] {m} t x => ∏ i, DPTheory.HeterogeneousUserDP.row (t i) (x i)
```

### `DPTheory.HeterogeneousUserDP.avg` (`def`, L442)

```lean
def DPTheory.HeterogeneousUserDP.avg :
{ι : Type} →
  [Fintype ι] →
    [DecidableEq ι] → {m : ι → ℕ} → (ι → ℝ) → (DPTheory.HeterogeneousUserDP.Data m Bool → ℝ) → ℝ
:=
fun {ι} [Fintype ι] [DecidableEq ι] {m} t f =>
  ∑ x, DPTheory.HeterogeneousUserDP.amplitude t x ^ 2 * f x
```

### `DPTheory.HeterogeneousUserDP.roots` (`def`, L584)

```lean
def DPTheory.HeterogeneousUserDP.roots :
{ι : Type} → (ι → ℕ) → ι → ℝ
:=
fun {ι} m i => √↑(m i)
```

### `DPTheory.HeterogeneousUserDP.risk` (`def`, L639)

```lean
def DPTheory.HeterogeneousUserDP.risk :
{ι : Type} →
  [Fintype ι] →
    [DecidableEq ι] →
      {m : ι → ℕ} → (DPTheory.HeterogeneousUserDP.Data m Bool → MeasureTheory.Measure ℝ) → ℝ → ℝ
:=
fun {ι} [Fintype ι] [DecidableEq ι] {m} M t =>
  DPTheory.HeterogeneousUserDP.avg (fun x => t) fun x => ∫ (y : ℝ), min 1 |y - t| ∂M x
```

### `DPTheory.HeterogeneousUserDP.testProb` (`def`, L659)

```lean
def DPTheory.HeterogeneousUserDP.testProb :
{ι : Type} →
  [Fintype ι] →
    [DecidableEq ι] →
      {m : ι → ℕ} → (DPTheory.HeterogeneousUserDP.Data m Bool → MeasureTheory.Measure ℝ) → ℝ → ℝ
:=
fun {ι} [Fintype ι] [DecidableEq ι] {m} M t =>
  DPTheory.HeterogeneousUserDP.avg (fun x => t) fun x => (M x).real (Set.Ici 0)
```

### `DPTheory.HeterogeneousUserDP.tailM` (`abbrev`, L742)

```lean
abbrev DPTheory.HeterogeneousUserDP.tailM :
{ι : Type} → (ι → ℕ) → (H : Finset ι) → { j // j ∉ H } → ℕ
:=
fun {ι} m H i => m ↑i
```

### `DPTheory.HeterogeneousUserDP.reduced` (`def`, L744)

```lean
def DPTheory.HeterogeneousUserDP.reduced :
{ι : Type} →
  [DecidableEq ι] →
    {m : ι → ℕ} →
      (DPTheory.HeterogeneousUserDP.Data m Bool → MeasureTheory.Measure ℝ) →
        (H : Finset ι) →
          DPTheory.HeterogeneousUserDP.Data (DPTheory.HeterogeneousUserDP.tailM m H) Bool →
            MeasureTheory.Measure ℝ
:=
fun {ι} [DecidableEq ι] {m} M H x => M fun i => if h : i ∈ H then fun x => false else x ⟨i, h⟩
```

### `DPTheory.HeterogeneousUserDP.groupDelta` (`def`, L778)

```lean
def DPTheory.HeterogeneousUserDP.groupDelta :
ℕ → ℝ → ℝ → ℝ
:=
fun k ε δ => (∑ j ∈ Finset.range k, Real.exp (↑j * ε)) * δ
```

### `DPTheory.HeterogeneousUserDP.localMean` (`def`, L838)

```lean
def DPTheory.HeterogeneousUserDP.localMean :
{ι : Type} → {m : ι → ℕ} → DPTheory.HeterogeneousUserDP.Data m ℝ → ι → ℝ
:=
fun {ι} {m} x i => (∑ j, x i j) / ↑(m i)
```

### `DPTheory.HeterogeneousUserDP.clip` (`def`, L840)

```lean
def DPTheory.HeterogeneousUserDP.clip :
ℝ → ℝ → ℝ → ℝ
:=
fun c r y => max (c - r) (min (c + r) y)
```

### `DPTheory.HeterogeneousUserDP.clipped` (`def`, L842)

```lean
def DPTheory.HeterogeneousUserDP.clipped :
{ι : Type} →
  [Fintype ι] →
    {m : ι → ℕ} → (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → DPTheory.HeterogeneousUserDP.Data m ℝ → ℝ
:=
fun {ι} [Fintype ι] {m} w c r x =>
  ∑ i,
    w i * DPTheory.HeterogeneousUserDP.clip (c i) (r i) (DPTheory.HeterogeneousUserDP.localMean x i)
```

### `DPTheory.HeterogeneousUserDP.weights` (`def`, L868)

```lean
def DPTheory.HeterogeneousUserDP.weights :
{ι : Type} → [Fintype ι] → (ι → ℝ) → ℝ → ι → ℝ
:=
fun {ι} [Fintype ι] a s i => a i * DPTheory.HeterogeneousUserDP.scaled a s i
```

### `DPTheory.HeterogeneousUserDP.estimate` (`def`, L870)

```lean
def DPTheory.HeterogeneousUserDP.estimate :
{ι : Type} →
  [Fintype ι] →
    (m : ι → ℕ) →
      ℝ → ℝ → (ι → ℝ) → NNReal → DPTheory.HeterogeneousUserDP.Data m ℝ → MeasureTheory.Measure ℝ
:=
fun {ι} [Fintype ι] m s C c v =>
  DPTheory.gaussianMech
    (DPTheory.HeterogeneousUserDP.clipped
      (DPTheory.HeterogeneousUserDP.weights (DPTheory.HeterogeneousUserDP.roots m) s) c fun i =>
      C / DPTheory.HeterogeneousUserDP.roots m i)
    v
```

### `DPTheory.HeterogeneousUserDP.loss` (`def`, L911)

```lean
def DPTheory.HeterogeneousUserDP.loss :
ℝ → ℝ → ℝ → ℝ
:=
fun v d z => d * z / v + d ^ 2 / (2 * v)
```

### `DPTheory.HeterogeneousUserDP.charge` (`def`, L914)

```lean
def DPTheory.HeterogeneousUserDP.charge :
ℝ → ℝ → ℝ → ℝ
:=
fun v D l => l * (l + 1) * D ^ 2 / (2 * v)
```

### `DPTheory.HeterogeneousUserDP.Tape` (`abbrev`, L1016)

```lean
abbrev DPTheory.HeterogeneousUserDP.Tape :
Type → Type
:=
fun ι => ℝ × (ι → ℝ)
```

### `DPTheory.HeterogeneousUserDP.tagSet` (`def`, L1018)

```lean
def DPTheory.HeterogeneousUserDP.tagSet :
{ι : Type} → (ι → ℝ) → Finset ι → Finset ι → Set (DPTheory.HeterogeneousUserDP.Tape ι)
:=
fun {ι} q miss hit =>
  {z | (∀ i ∈ miss, q i + z.2 i < 1 / 128 + z.1) ∧ ∀ i ∈ hit, 1 / 128 + z.1 ≤ q i + z.2 i}
```

### `DPTheory.HeterogeneousUserDP.tapeDensity` (`def`, L1032)

```lean
def DPTheory.HeterogeneousUserDP.tapeDensity :
{ι : Type} → [Fintype ι] → ℝ → ℝ → DPTheory.HeterogeneousUserDP.Tape ι → ENNReal
:=
fun {ι} [Fintype ι] ε Δ z =>
  ENNReal.ofReal (Real.exp (-(ε / (16 * Δ)) * (2 * |z.1| + ∑ i, |z.2 i|)))
```

### `DPTheory.HeterogeneousUserDP.tagMass` (`def`, L1036)

```lean
def DPTheory.HeterogeneousUserDP.tagMass :
{ι : Type} → [Fintype ι] → ℝ → ℝ → (ι → ℝ) → Finset ι → Finset ι → ENNReal
:=
fun {ι} [Fintype ι] ε Δ q miss hit =>
  ∫⁻ (z : DPTheory.HeterogeneousUserDP.Tape ι),
    (DPTheory.HeterogeneousUserDP.tagSet q miss hit).indicator
      (DPTheory.HeterogeneousUserDP.tapeDensity ε Δ) z
```

### `DPTheory.HeterogeneousUserDP.tagProb` (`def`, L1090)

```lean
def DPTheory.HeterogeneousUserDP.tagProb :
{Ω U : Type} → [inst : MeasurableSpace U] → MeasureTheory.Measure U → Set (Ω × U) → Ω → ENNReal
:=
fun {Ω U} [MeasurableSpace U] ν tag x => ν (Prod.mk x ⁻¹' tag)
```

### `DPTheory.HeterogeneousUserDP.splitGrad` (`def`, L1188)

```lean
def DPTheory.HeterogeneousUserDP.splitGrad :
{k : ℕ} → Bool × Fin k → ℝ
:=
fun {k} j => if j.1 = true then 1 else -1
```

### `DPTheory.HeterogeneousUserDP.signValue` (`def`, L1212)

```lean
def DPTheory.HeterogeneousUserDP.signValue :
Bool → ℝ
:=
fun x => if x = true then 1 else -1
```

### `DPTheory.HeterogeneousUserDP.prob` (`def`, L1225)

```lean
def DPTheory.HeterogeneousUserDP.prob :
{ι : Type} → [Fintype ι] → ℝ → (ι → Bool) → ℝ
:=
fun {ι} [Fintype ι] t x => ∏ i, DPTheory.HeterogeneousUserDP.atom t (x i) ^ 2
```

### `DPTheory.HeterogeneousUserDP.Sample` (`abbrev`, L1270)

```lean
abbrev DPTheory.HeterogeneousUserDP.Sample :
{ι : Type} → (ι → ℕ) → Type
:=
fun {ι} m => (i : ι) × Fin (m i) → Bool
```

### `DPTheory.HeterogeneousUserDP.dataOf` (`def`, L1272)

```lean
def DPTheory.HeterogeneousUserDP.dataOf :
{ι : Type} →
  {m : ι → ℕ} → DPTheory.HeterogeneousUserDP.Sample m → DPTheory.HeterogeneousUserDP.Data m ℝ
:=
fun {ι} {m} x i j => DPTheory.HeterogeneousUserDP.signValue (x ⟨i, j⟩)
```

### `DPTheory.HeterogeneousUserDP.mse` (`def`, L1275)

```lean
def DPTheory.HeterogeneousUserDP.mse :
{ι : Type} →
  [Fintype ι] →
    [DecidableEq ι] →
      {m : ι → ℕ} → (DPTheory.HeterogeneousUserDP.Data m ℝ → MeasureTheory.Measure ℝ) → ℝ → ℝ
:=
fun {ι} [Fintype ι] [DecidableEq ι] {m} K t =>
  ∑ x,
    DPTheory.HeterogeneousUserDP.prob t x *
      ∫ (y : ℝ), (y - t) ^ 2 ∂K (DPTheory.HeterogeneousUserDP.dataOf x)
```

### `DPTheory.HeterogeneousUserDP.demo` (`def`, L1372)

```lean
def DPTheory.HeterogeneousUserDP.demo :
Fin 3 → ℕ
:=
![1, 4, 16]
```

### `DPTheory.HeterogeneousUserDP.sizes` (`def`, L1373)

```lean
def DPTheory.HeterogeneousUserDP.sizes :
Fin 3 → ℝ
:=
![1, 2, 4]
```

### `DPTheory.HeterogeneousUserDP.demoMechanism` (`def`, L1416)

```lean
def DPTheory.HeterogeneousUserDP.demoMechanism :
DPTheory.HeterogeneousUserDP.Data DPTheory.HeterogeneousUserDP.demo ℝ → MeasureTheory.Measure ℝ
:=
DPTheory.HeterogeneousUserDP.estimate DPTheory.HeterogeneousUserDP.demo (3 / 2) 4 (fun x => 0)
  (9 / 200)
```

### `DPTheory.HeterogeneousUserDP.Vec` (`abbrev`, L1505)

```lean
abbrev DPTheory.HeterogeneousUserDP.Vec :
ℕ → Type
:=
fun d => Fin d → ℝ
```

### `DPTheory.HeterogeneousUserDP.sqDist` (`def`, L1507)

```lean
def DPTheory.HeterogeneousUserDP.sqDist :
{d : ℕ} → DPTheory.HeterogeneousUserDP.Vec d → DPTheory.HeterogeneousUserDP.Vec d → ℝ
:=
fun {d} x y => ∑ j, (x j - y j) ^ 2
```

### `DPTheory.HeterogeneousUserDP.ballClip` (`def`, L1509)

```lean
def DPTheory.HeterogeneousUserDP.ballClip :
{d : ℕ} →
  DPTheory.HeterogeneousUserDP.Vec d →
    ℝ → DPTheory.HeterogeneousUserDP.Vec d → DPTheory.HeterogeneousUserDP.Vec d
:=
fun {d} c r x =>
  if DPTheory.HeterogeneousUserDP.sqDist x c ≤ r ^ 2 then x
  else fun j => c j + r / √(DPTheory.HeterogeneousUserDP.sqDist x c) * (x j - c j)
```

### `DPTheory.HeterogeneousUserDP.vecMean` (`def`, L1524)

```lean
def DPTheory.HeterogeneousUserDP.vecMean :
{ι : Type} →
  {d : ℕ} →
    {m : ι → ℕ} →
      DPTheory.HeterogeneousUserDP.Data m (DPTheory.HeterogeneousUserDP.Vec d) →
        ι → DPTheory.HeterogeneousUserDP.Vec d
:=
fun {ι} {d} {m} x i j => DPTheory.HeterogeneousUserDP.localMean (fun a b => x a b j) i
```

### `DPTheory.HeterogeneousUserDP.vecQuery` (`def`, L1527)

```lean
def DPTheory.HeterogeneousUserDP.vecQuery :
{ι : Type} →
  [Fintype ι] →
    {d : ℕ} →
      {m : ι → ℕ} →
        (ι → ℝ) →
          (ι → ℝ) →
            (ι → DPTheory.HeterogeneousUserDP.Vec d) →
              DPTheory.HeterogeneousUserDP.Data m (DPTheory.HeterogeneousUserDP.Vec d) →
                DPTheory.HeterogeneousUserDP.Vec d
:=
fun {ι} [Fintype ι] {d} {m} w r c x j =>
  ∑ i,
    w i *
      DPTheory.HeterogeneousUserDP.ballClip (c i) (r i) (DPTheory.HeterogeneousUserDP.vecMean x i) j
```

### `DPTheory.HeterogeneousUserDP.vecEstimate` (`def`, L1558)

```lean
def DPTheory.HeterogeneousUserDP.vecEstimate :
{ι : Type} →
  [Fintype ι] →
    {d : ℕ} →
      (m : ι → ℕ) →
        ℝ →
          ℝ →
            (ι → DPTheory.HeterogeneousUserDP.Vec d) →
              NNReal →
                DPTheory.HeterogeneousUserDP.Data m (DPTheory.HeterogeneousUserDP.Vec d) →
                  MeasureTheory.Measure (Fin d → ℝ)
:=
fun {ι} [Fintype ι] {d} m s C c v =>
  DPTheory.EuclideanClustering.Gaussian.gaussianVecMech
    (DPTheory.HeterogeneousUserDP.vecQuery
      (DPTheory.HeterogeneousUserDP.weights (DPTheory.HeterogeneousUserDP.roots m) s)
      (fun i => C / DPTheory.HeterogeneousUserDP.roots m i) c)
    v
```

### `DPTheory.HeterogeneousUserDP.vecData` (`def`, L1592)

```lean
def DPTheory.HeterogeneousUserDP.vecData :
{ι : Type} →
  {d : ℕ} →
    {m : ι → ℕ} →
      (Fin d → DPTheory.HeterogeneousUserDP.Sample m) →
        DPTheory.HeterogeneousUserDP.Data m (DPTheory.HeterogeneousUserDP.Vec d)
:=
fun {ι} {d} {m} x i a j => DPTheory.HeterogeneousUserDP.dataOf (x j) i a
```

### `DPTheory.HeterogeneousUserDP.vecMSE` (`def`, L1594)

```lean
def DPTheory.HeterogeneousUserDP.vecMSE :
{ι : Type} →
  [Fintype ι] →
    {d : ℕ} →
      {m : ι → ℕ} →
        [DecidableEq ι] →
          (DPTheory.HeterogeneousUserDP.Data m (DPTheory.HeterogeneousUserDP.Vec d) →
              MeasureTheory.Measure (DPTheory.HeterogeneousUserDP.Vec d)) →
            DPTheory.HeterogeneousUserDP.Vec d → ℝ
:=
fun {ι} [Fintype ι] {d} {m} [DecidableEq ι] K t =>
  ∑ x,
    (∏ k, DPTheory.HeterogeneousUserDP.prob (t k) (x k)) *
      ∑ j,
        ∫ (y : DPTheory.HeterogeneousUserDP.Vec d),
          (y j - t j) ^ 2 ∂K (DPTheory.HeterogeneousUserDP.vecData x)
```

### `DPTheory.HeterogeneousUserDP.columnKernel` (`def`, L1657)

```lean
def DPTheory.HeterogeneousUserDP.columnKernel :
{ι : Type} →
  {d : ℕ} →
    {m : ι → ℕ} →
      (DPTheory.HeterogeneousUserDP.Data m (DPTheory.HeterogeneousUserDP.Vec d) →
          MeasureTheory.Measure (DPTheory.HeterogeneousUserDP.Vec d)) →
        Fin d →
          DPTheory.HeterogeneousUserDP.Data m (DPTheory.HeterogeneousUserDP.Vec d) →
            DPTheory.HeterogeneousUserDP.Data m Bool → MeasureTheory.Measure ℝ
:=
fun {ι} {d} {m} M j z x =>
  MeasureTheory.Measure.map (Function.eval j)
    (M fun i a => Function.update (z i a) j (DPTheory.HeterogeneousUserDP.signValue (x i a)))
```

### `DPTheory.HeterogeneousUserDP.Path` (`abbrev`, L1749)

```lean
abbrev DPTheory.HeterogeneousUserDP.Path :
ℕ → ℕ → Type
:=
fun d n => Fin n → DPTheory.HeterogeneousUserDP.Vec d
```

### `DPTheory.HeterogeneousUserDP.expo` (`def`, L1751)

```lean
def DPTheory.HeterogeneousUserDP.expo :
ℝ → ENNReal
:=
fun x => ENNReal.ofReal (Real.exp x)
```

### `DPTheory.HeterogeneousUserDP.gPDF` (`def`, L1759)

```lean
def DPTheory.HeterogeneousUserDP.gPDF :
{d : ℕ} → NNReal → DPTheory.HeterogeneousUserDP.Vec d → DPTheory.HeterogeneousUserDP.Vec d → ENNReal
:=
fun {d} v a z => ∏ j, ProbabilityTheory.gaussianPDF (a j) v (z j)
```

### `DPTheory.HeterogeneousUserDP.pathPDF` (`def`, L1769)

```lean
def DPTheory.HeterogeneousUserDP.pathPDF :
{d : ℕ} →
  {H : Type} →
    NNReal →
      (H → DPTheory.HeterogeneousUserDP.Vec d) →
        (H → DPTheory.HeterogeneousUserDP.Vec d → H) →
          (n : ℕ) → H → DPTheory.HeterogeneousUserDP.Path d n → ENNReal
:=
fun {d} {H} v q step x x_1 x_2 =>
  Nat.brecOn (motive := fun x => H → DPTheory.HeterogeneousUserDP.Path d x → ENNReal) x
    (DPTheory.HeterogeneousUserDP.pathPDF._f v q step) x_1 x_2
```

### `DPTheory.HeterogeneousUserDP.increment` (`def`, L1847)

```lean
def DPTheory.HeterogeneousUserDP.increment :
{d : ℕ} →
  NNReal →
    DPTheory.HeterogeneousUserDP.Vec d →
      DPTheory.HeterogeneousUserDP.Vec d → DPTheory.HeterogeneousUserDP.Vec d → ℝ
:=
fun {d} v a b z =>
  (DPTheory.HeterogeneousUserDP.sqDist z b - DPTheory.HeterogeneousUserDP.sqDist z a) / (2 * ↑v)
```

### `DPTheory.HeterogeneousUserDP.tilt` (`def`, L1850)

```lean
def DPTheory.HeterogeneousUserDP.tilt :
{d : ℕ} →
  DPTheory.HeterogeneousUserDP.Vec d →
    DPTheory.HeterogeneousUserDP.Vec d → ℝ → DPTheory.HeterogeneousUserDP.Vec d
:=
fun {d} a b l j => a j + l * (a j - b j)
```

### `DPTheory.HeterogeneousUserDP.tiltedQuery` (`def`, L1873)

```lean
def DPTheory.HeterogeneousUserDP.tiltedQuery :
{d : ℕ} →
  {H : Type} →
    (H → DPTheory.HeterogeneousUserDP.Vec d) →
      (H → DPTheory.HeterogeneousUserDP.Vec d) → ℝ → ℝ → H × ℝ → DPTheory.HeterogeneousUserDP.Vec d
:=
fun {d} {H} q p A l u =>
  if A ≤ u.2 then q u.1 else DPTheory.HeterogeneousUserDP.tilt (q u.1) (p u.1) l
```

### `DPTheory.HeterogeneousUserDP.crosses` (`def`, L1879)

```lean
def DPTheory.HeterogeneousUserDP.crosses :
{d : ℕ} →
  {H : Type} →
    (H → DPTheory.HeterogeneousUserDP.Vec d) →
      (H → DPTheory.HeterogeneousUserDP.Vec d) →
        (H → DPTheory.HeterogeneousUserDP.Vec d → H) →
          NNReal → ℝ → (n : ℕ) → H → ℝ → DPTheory.HeterogeneousUserDP.Path d n → Prop
:=
fun {d} {H} q p step v A x x_1 x_2 x_3 =>
  Nat.brecOn (motive := fun x => H → ℝ → DPTheory.HeterogeneousUserDP.Path d x → Prop) x
    (DPTheory.HeterogeneousUserDP.crosses._f q p step v A) x_1 x_2 x_3
```

### `DPTheory.HeterogeneousUserDP.misses` (`def`, L1959)

```lean
def DPTheory.HeterogeneousUserDP.misses :
(N : ℕ) → ℕ → Finset (Fin N)
:=
fun N k => {i | ↑i < k}
```

### `DPTheory.HeterogeneousUserDP.hits` (`def`, L1960)

```lean
def DPTheory.HeterogeneousUserDP.hits :
(N : ℕ) → ℕ → Finset (Fin N)
:=
fun N k => {i | ↑i = k}
```

### `DPTheory.HeterogeneousUserDP.tapeNorm` (`def`, L2024)

```lean
def DPTheory.HeterogeneousUserDP.tapeNorm :
ℕ → ℝ → ENNReal
:=
fun N a => ENNReal.ofReal (2 / (2 * a)) * ENNReal.ofReal (2 / a) ^ N
```

### `DPTheory.HeterogeneousUserDP.svtProb` (`def`, L2057)

```lean
def DPTheory.HeterogeneousUserDP.svtProb :
{N : ℕ} → ℝ → ℝ → (Fin N → ℝ) → Fin (N + 1) → ENNReal
:=
fun {N} ε Δ q k =>
  DPTheory.HeterogeneousUserDP.tagMass ε Δ q (DPTheory.HeterogeneousUserDP.misses N ↑k)
      (DPTheory.HeterogeneousUserDP.hits N ↑k) /
    DPTheory.HeterogeneousUserDP.tapeNorm N (ε / (16 * Δ))
```

### `DPTheory.HeterogeneousUserDP.Full` (`abbrev`, L2129)

```lean
abbrev DPTheory.HeterogeneousUserDP.Full :
ℕ → ℕ → ℕ → Type
:=
fun d n N => DPTheory.HeterogeneousUserDP.Path d n × Fin (N + 1)
```

### `DPTheory.HeterogeneousUserDP.reference` (`def`, L2131)

```lean
def DPTheory.HeterogeneousUserDP.reference :
(d n N : ℕ) → MeasureTheory.Measure (DPTheory.HeterogeneousUserDP.Full d n N)
:=
fun d n N => MeasureTheory.volume.prod MeasureTheory.Measure.count
```

### `DPTheory.HeterogeneousUserDP.joint` (`def`, L2133)

```lean
def DPTheory.HeterogeneousUserDP.joint :
{d n N : ℕ} →
  {H : Type} →
    ℝ →
      ℝ →
        NNReal →
          (H → DPTheory.HeterogeneousUserDP.Vec d) →
            (H → DPTheory.HeterogeneousUserDP.Vec d → H) →
              H →
                (DPTheory.HeterogeneousUserDP.Path d n → DPTheory.HeterogeneousUserDP.Vec N) →
                  DPTheory.HeterogeneousUserDP.Full d n N → ENNReal
:=
fun {d n N} {H} ε Δ v q step h r u =>
  DPTheory.HeterogeneousUserDP.pathPDF v q step n h u.1 *
    DPTheory.HeterogeneousUserDP.svtProb ε Δ (r u.1) u.2
```

### `DPTheory.HeterogeneousUserDP.experiment` (`def`, L2189)

```lean
def DPTheory.HeterogeneousUserDP.experiment :
{d n N : ℕ} →
  {H X : Type} →
    ℝ →
      ℝ →
        NNReal →
          (X → H → DPTheory.HeterogeneousUserDP.Vec d) →
            (H → DPTheory.HeterogeneousUserDP.Vec d → H) →
              H →
                (X → DPTheory.HeterogeneousUserDP.Path d n → DPTheory.HeterogeneousUserDP.Vec N) →
                  X → MeasureTheory.Measure (DPTheory.HeterogeneousUserDP.Full d n N)
:=
fun {d n N} {H X} ε Δ v Q step h R x =>
  (DPTheory.HeterogeneousUserDP.reference d n N).withDensity
    (DPTheory.HeterogeneousUserDP.joint ε Δ v (Q x) step h (R x))
```

### `DPTheory.HeterogeneousUserDP.neighbors` (`def`, L2230)

```lean
def DPTheory.HeterogeneousUserDP.neighbors :
{ι : Type} → {d : ℕ} → Finset ι → ℝ → (ι → DPTheory.HeterogeneousUserDP.Vec d) → ι → ℝ
:=
fun {ι} {d} U r g i =>
  ∑ j ∈ U, if DPTheory.HeterogeneousUserDP.sqDist (g i) (g j) ≤ (2 * r) ^ 2 then 1 else 0
```

### `DPTheory.HeterogeneousUserDP.deficit` (`def`, L2233)

```lean
def DPTheory.HeterogeneousUserDP.deficit :
{ι : Type} → {d : ℕ} → Finset ι → ℝ → (ι → DPTheory.HeterogeneousUserDP.Vec d) → ℝ
:=
fun {ι} {d} U r g => 1 - (∑ i ∈ U, DPTheory.HeterogeneousUserDP.neighbors U r g i) / ↑U.card ^ 2
```

### `DPTheory.HeterogeneousUserDP.smoothWeight` (`def`, L2236)

```lean
def DPTheory.HeterogeneousUserDP.smoothWeight :
{ι : Type} → {d : ℕ} → Finset ι → ℝ → (ι → DPTheory.HeterogeneousUserDP.Vec d) → ι → ℝ
:=
fun {ι} {d} U r g i =>
  min 1 (max 0 ((DPTheory.HeterogeneousUserDP.neighbors U r g i - ↑U.card / 2) / (↑U.card / 4)))
```

### `DPTheory.HeterogeneousUserDP.smoothCenter` (`def`, L2239)

```lean
def DPTheory.HeterogeneousUserDP.smoothCenter :
{ι : Type} →
  {d : ℕ} →
    Finset ι → ℝ → (ι → DPTheory.HeterogeneousUserDP.Vec d) → DPTheory.HeterogeneousUserDP.Vec d
:=
fun {ι} {d} U r g =>
  have w := DPTheory.HeterogeneousUserDP.smoothWeight U r g;
  have W := ∑ i ∈ U, w i;
  if W = 0 then 0 else fun j => (∑ i ∈ U, w i * g i j) / W
```

### `DPTheory.HeterogeneousUserDP.anchored` (`def`, L2244)

```lean
def DPTheory.HeterogeneousUserDP.anchored :
{ι : Type} →
  [Fintype ι] →
    {d J : ℕ} →
      (Fin J → Finset ι) →
        (ι → Fin J) →
          (Fin J → ℝ) →
            (ι → ℝ) →
              (ι → ℝ) →
                (ι → DPTheory.HeterogeneousUserDP.Vec d) → DPTheory.HeterogeneousUserDP.Vec d
:=
fun {ι} [Fintype ι] {d J} U owner ρ w r g j =>
  ∑ i,
    w i *
      DPTheory.HeterogeneousUserDP.ballClip
        (DPTheory.HeterogeneousUserDP.smoothCenter (U (owner i)) (ρ (owner i)) g) (3 * r i) (g i) j
```

### `DPTheory.HeterogeneousUserDP.stateAt` (`def`, L2344)

```lean
def DPTheory.HeterogeneousUserDP.stateAt :
{d n : ℕ} →
  {H : Type} →
    (H → DPTheory.HeterogeneousUserDP.Vec d → H) → H → DPTheory.HeterogeneousUserDP.Path d n → ℕ → H
:=
fun {d n} {H} step h z x => Nat.brecOn x (DPTheory.HeterogeneousUserDP.stateAt._f step h z)
```

### `DPTheory.HeterogeneousUserDP.monitor` (`def`, L2348)

```lean
def DPTheory.HeterogeneousUserDP.monitor :
{ι : Type} →
  {d n J : ℕ} →
    {H X : Type} →
      (Fin J → Finset ι) →
        (Fin J → ℝ) →
          (H → DPTheory.HeterogeneousUserDP.Vec d → H) →
            H →
              (X → H → ι → DPTheory.HeterogeneousUserDP.Vec d) →
                X → DPTheory.HeterogeneousUserDP.Path d n → Fin (n * J) → ℝ
:=
fun {ι} {d n J} {H X} U ρ step h g x z i =>
  have t := finProdFinEquiv.symm i;
  DPTheory.HeterogeneousUserDP.deficit (U t.2) (ρ t.2)
    (g x (DPTheory.HeterogeneousUserDP.stateAt step h z ↑t.1))
```

### `DPTheory.HeterogeneousUserDP.prefixOnly` (`def`, L2354)

```lean
def DPTheory.HeterogeneousUserDP.prefixOnly :
{d n : ℕ} →
  (J : ℕ) →
    DPTheory.HeterogeneousUserDP.Full d n (n * J) → DPTheory.HeterogeneousUserDP.Full d n (n * J)
:=
fun {d n} J u => (fun t => if (↑t + 1) * J ≤ ↑u.2 then u.1 t else 0, u.2)
```

### `DPTheory.HeterogeneousUserDP.algorithmThree` (`def`, L2365)

```lean
def DPTheory.HeterogeneousUserDP.algorithmThree :
{ι : Type} →
  [Fintype ι] →
    {d J : ℕ} →
      {H X : Type} →
        (n : ℕ) →
          ℝ →
            ℝ →
              NNReal →
                (Fin J → Finset ι) →
                  (ι → Fin J) →
                    (Fin J → ℝ) →
                      (ι → ℝ) →
                        (ι → ℝ) →
                          (H → DPTheory.HeterogeneousUserDP.Vec d → H) →
                            H →
                              (X → H → ι → DPTheory.HeterogeneousUserDP.Vec d) →
                                X →
                                  MeasureTheory.Measure
                                    (DPTheory.HeterogeneousUserDP.Full d n (n * J))
:=
fun {ι} [Fintype ι] {d J} {H X} n ε Δ v U owner ρ w r step h g x =>
  MeasureTheory.Measure.map (DPTheory.HeterogeneousUserDP.prefixOnly J)
    (DPTheory.HeterogeneousUserDP.experiment ε Δ v
      (fun a b => DPTheory.HeterogeneousUserDP.anchored U owner ρ w r (g a b)) step h
      (DPTheory.HeterogeneousUserDP.monitor U ρ step h g) x)
```

### `DPTheory.HeterogeneousUserDP.demoVec` (`def`, L2438)

```lean
def DPTheory.HeterogeneousUserDP.demoVec :
DPTheory.HeterogeneousUserDP.Data DPTheory.HeterogeneousUserDP.demo
    (DPTheory.HeterogeneousUserDP.Vec 2) →
  MeasureTheory.Measure (Fin 2 → ℝ)
:=
DPTheory.HeterogeneousUserDP.vecEstimate DPTheory.HeterogeneousUserDP.demo (3 / 2) 6 (fun x => 0)
  (9 / 200)
```

### `DPTheory.HeterogeneousUserDP.PairInput` (`abbrev`, L2468)

```lean
abbrev DPTheory.HeterogeneousUserDP.PairInput :
Type
:=
DPTheory.HeterogeneousUserDP.Data (fun x => 1) Bool
```

### `DPTheory.HeterogeneousUserDP.pairG` (`def`, L2470)

```lean
def DPTheory.HeterogeneousUserDP.pairG :
DPTheory.HeterogeneousUserDP.PairInput → DPTheory.HeterogeneousUserDP.Vec 2 → Bool → Fin 2 → ℝ
:=
fun x u i j =>
  DPTheory.HeterogeneousUserDP.clip 0 1 (DPTheory.HeterogeneousUserDP.signValue (x i 0) + u j)
```

### `DPTheory.HeterogeneousUserDP.pairStep` (`def`, L2473)

```lean
def DPTheory.HeterogeneousUserDP.pairStep :
DPTheory.HeterogeneousUserDP.Vec 2 →
  DPTheory.HeterogeneousUserDP.Vec 2 → DPTheory.HeterogeneousUserDP.Vec 2
:=
fun u z j => DPTheory.HeterogeneousUserDP.clip 0 1 (u j - z j)
```

### `DPTheory.HeterogeneousUserDP.pairTranscript` (`def`, L2475)

```lean
def DPTheory.HeterogeneousUserDP.pairTranscript :
DPTheory.HeterogeneousUserDP.PairInput →
  MeasureTheory.Measure (DPTheory.HeterogeneousUserDP.Full 2 2 (2 * 1))
:=
DPTheory.HeterogeneousUserDP.algorithmThree 2 1 1 200 (fun x => Finset.univ) (fun x => 0)
  (fun x => 1 / 4) (fun x => 1 / 2) (fun x => 1 / 6) DPTheory.HeterogeneousUserDP.pairStep 0
  DPTheory.HeterogeneousUserDP.pairG
```

### `DPTheory.HeterogeneousUserDP.Column` (`abbrev`, L2546)

```lean
abbrev DPTheory.HeterogeneousUserDP.Column :
{ι : Type} → (ι → ℕ) → Type
:=
fun {ι} m => Bool × DPTheory.HeterogeneousUserDP.Data m Bool
```

### `DPTheory.HeterogeneousUserDP.prior` (`def`, L2548)

```lean
def DPTheory.HeterogeneousUserDP.prior :
{ι : Type} → [Fintype ι] → {m : ι → ℕ} → ℝ → DPTheory.HeterogeneousUserDP.Column m → ℝ
:=
fun {ι} [Fintype ι] {m} t a =>
  DPTheory.HeterogeneousUserDP.amplitude (fun x => if a.1 = true then t else -t) a.2 ^ 2 / 2
```

### `DPTheory.HeterogeneousUserDP.cubeData` (`def`, L2551)

```lean
def DPTheory.HeterogeneousUserDP.cubeData :
{ι : Type} →
  {d : ℕ} →
    {m : ι → ℕ} →
      (Fin d → DPTheory.HeterogeneousUserDP.Column m) →
        DPTheory.HeterogeneousUserDP.Data m (DPTheory.HeterogeneousUserDP.Vec d)
:=
fun {ι} {d} {m} x i a j => DPTheory.HeterogeneousUserDP.signValue ((x j).2 i a)
```

### `DPTheory.HeterogeneousUserDP.columnLoss` (`def`, L2554)

```lean
def DPTheory.HeterogeneousUserDP.columnLoss :
{ι : Type} →
  {d : ℕ} →
    {m : ι → ℕ} →
      (DPTheory.HeterogeneousUserDP.Data m (DPTheory.HeterogeneousUserDP.Vec d) →
          MeasureTheory.Measure (DPTheory.HeterogeneousUserDP.Vec d)) →
        ℝ → Fin d → (Fin d → DPTheory.HeterogeneousUserDP.Column m) → ℝ
:=
fun {ι} {d} {m} M t j x =>
  ∫ (y : ℝ),
    min 1
      |y -
          if (x j).1 = true then t
          else
            -t| ∂MeasureTheory.Measure.map (Function.eval j)
      (M (DPTheory.HeterogeneousUserDP.cubeData x))
```

### `DPTheory.HeterogeneousUserDP.cubeRisk` (`def`, L2558)

```lean
def DPTheory.HeterogeneousUserDP.cubeRisk :
{ι : Type} →
  [Fintype ι] →
    {d : ℕ} →
      [DecidableEq ι] →
        {m : ι → ℕ} →
          (DPTheory.HeterogeneousUserDP.Data m (DPTheory.HeterogeneousUserDP.Vec d) →
              MeasureTheory.Measure (DPTheory.HeterogeneousUserDP.Vec d)) →
            ℝ → ℝ
:=
fun {ι} [Fintype ι] {d} [DecidableEq ι] {m} M t =>
  ∑ x,
    (∏ j, DPTheory.HeterogeneousUserDP.prior t (x j)) *
      ∑ j, DPTheory.HeterogeneousUserDP.columnLoss M t j x
```

### `DPTheory.HeterogeneousUserDP.separation` (`def`, L2583)

```lean
def DPTheory.HeterogeneousUserDP.separation :
{ι : Type} → [Fintype ι] → (ι → ℝ) → ℝ → ℝ
:=
fun {ι} [Fintype ι] a s => 1 / (48 * max 1 √(2 * DPTheory.HeterogeneousUserDP.mass a s))
```

### `DPTheory.HeterogeneousUserDP.tailCost` (`def`, L2624)

```lean
def DPTheory.HeterogeneousUserDP.tailCost :
ℕ → ℝ → ℝ → ℝ
:=
fun N ε Δ => (↑N + 1) * Real.exp (-(ε / (16 * Δ)) / 256)
```

### `DPTheory.HeterogeneousUserDP.locallySafe` (`def`, L2891)

```lean
def DPTheory.HeterogeneousUserDP.locallySafe :
{ι : Type} →
  {d J : ℕ} →
    {H X : Type} →
      (Fin J → Finset ι) →
        (Fin J → ℝ) → (X → H → ι → DPTheory.HeterogeneousUserDP.Vec d) → X → X → H → Prop
:=
fun {ι} {d J} {H X} U ρ g x y u =>
  ∀ (j : Fin J),
    min (DPTheory.HeterogeneousUserDP.deficit (U j) (ρ j) (g x u))
        (DPTheory.HeterogeneousUserDP.deficit (U j) (ρ j) (g y u)) <
      1 / 64
```

### `DPTheory.HeterogeneousUserDP.adaptiveG` (`def`, L3093)

```lean
def DPTheory.HeterogeneousUserDP.adaptiveG :
DPTheory.HeterogeneousUserDP.PairInput → DPTheory.HeterogeneousUserDP.Vec 2 → Bool → Fin 2 → ℝ
:=
fun x u i j =>
  if 0 < u 0 then DPTheory.HeterogeneousUserDP.signValue i
  else if i = (↑j == 0) then DPTheory.HeterogeneousUserDP.signValue (x i 0) / 8 else 0
```

### `DPTheory.HeterogeneousUserDP.adaptiveRun` (`def`, L3112)

```lean
def DPTheory.HeterogeneousUserDP.adaptiveRun :
DPTheory.HeterogeneousUserDP.PairInput →
  MeasureTheory.Measure (DPTheory.HeterogeneousUserDP.Full 2 2 (2 * 1))
:=
DPTheory.HeterogeneousUserDP.algorithmThree 2 1 (1 / 32768) 10 (fun x => Finset.univ) (fun x => 0)
  (fun x => 1 / 4) (fun x => 1 / 2) (fun x => 1 / 6) DPTheory.HeterogeneousUserDP.pairStep 0
  DPTheory.HeterogeneousUserDP.adaptiveG
```

### `DPTheory.HeterogeneousUserDP.euclideanRisk` (`def`, L3683)

```lean
def DPTheory.HeterogeneousUserDP.euclideanRisk :
{ι : Type} →
  [Fintype ι] →
    [DecidableEq ι] →
      {d : ℕ} →
        {m : ι → ℕ} →
          (DPTheory.HeterogeneousUserDP.Data m (DPTheory.HeterogeneousUserDP.Vec d) →
              MeasureTheory.Measure (DPTheory.HeterogeneousUserDP.Vec d)) →
            DPTheory.HeterogeneousUserDP.Vec d → ℝ
:=
fun {ι} [Fintype ι] [DecidableEq ι] {d} {m} M θ =>
  ∑ x,
    (∏ j, DPTheory.HeterogeneousUserDP.amplitude (fun x => θ j) (x j) ^ 2) *
      ∫ (y : DPTheory.HeterogeneousUserDP.Vec d),
        min √↑d
          √(DPTheory.HeterogeneousUserDP.sqDist y
              θ) ∂M fun i a j => DPTheory.HeterogeneousUserDP.signValue (x j i a)
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (20)

### `DPTheory.HeterogeneousUserDP.waterFilling` (`theorem`, L191)

```lean
theorem DPTheory.HeterogeneousUserDP.waterFilling :
∀ {ι : Type} [inst : Fintype ι] {a : ι → ℝ} {L s : ℝ} [Nonempty ι],
  (∀ (i : ι), 0 < a i) →
    0 < L →
      0 < s →
        DPTheory.HeterogeneousUserDP.Root a L s →
          ∀ {x : ι → ℝ} {b : ℝ},
            DPTheory.HeterogeneousUserDP.Feasible a x b →
              1 / DPTheory.HeterogeneousUserDP.mass a s ≤ DPTheory.HeterogeneousUserDP.cost L x b ∧
                (DPTheory.HeterogeneousUserDP.cost L x b =
                    1 / DPTheory.HeterogeneousUserDP.mass a s →
                  x = DPTheory.HeterogeneousUserDP.scaled a s ∧
                    b = s / DPTheory.HeterogeneousUserDP.mass a s)
```

### `DPTheory.HeterogeneousUserDP.profilePacking` (`theorem`, L338)

```lean
theorem DPTheory.HeterogeneousUserDP.profilePacking :
∀ {ι : Type} {m : ι → ℕ} {X Y : Type} [inst : MeasurableSpace Y]
  {M : DPTheory.HeterogeneousUserDP.Data m X → MeasureTheory.Measure Y} {ε δ : ℝ} {κ : Type}
  [inst_1 : Fintype κ],
  DPTheory.ProbApproxDP M DPTheory.HeterogeneousUserDP.Replace ε δ →
    ∀ (H : Finset ι) (base : DPTheory.HeterogeneousUserDP.Data m X)
      (x : κ → DPTheory.HeterogeneousUserDP.Data m X),
      (∀ (j : κ), ∀ i ∉ H, x j i = base i) →
        ∀ (E : κ → Set Y),
          (∀ (j : κ), MeasurableSet (E j)) →
            (Pairwise fun i j => Disjoint (E i) (E j)) →
              ∀ {β : ℝ},
                (∀ (j : κ), ENNReal.ofReal (1 - β) ≤ (M (x j)) (E j)) →
                  ↑(Fintype.card κ) * (1 - β - (∑ j ∈ Finset.range H.card, Real.exp (↑j * ε)) * δ) ≤
                    Real.exp (↑H.card * ε)
```

### `DPTheory.HeterogeneousUserDP.headDrop` (`theorem`, L355)

```lean
theorem DPTheory.HeterogeneousUserDP.headDrop :
∀ {ι : Type} {m : ι → ℕ} {X Y : Type} [inst : MeasurableSpace Y]
  {M : DPTheory.HeterogeneousUserDP.Data m X → MeasureTheory.Measure Y} {ε δ : ℝ}
  [inst_1 : DecidableEq ι],
  DPTheory.ProbApproxDP M DPTheory.HeterogeneousUserDP.Replace ε δ →
    ∀ (H : Finset ι) (d : DPTheory.HeterogeneousUserDP.Data m X),
      DPTheory.ProbApproxDP (fun x => M (DPTheory.HeterogeneousUserDP.fill H d x))
          DPTheory.HeterogeneousUserDP.Replace ε δ ∧
        ∀ (x : DPTheory.HeterogeneousUserDP.Data m X) (f : Y → ℝ),
          Measurable f →
            (∀ (y : Y), 0 ≤ f y) →
              (∀ (y : Y), f y ≤ 1) →
                ∫ (y : Y), f y ∂M (DPTheory.HeterogeneousUserDP.fill H d x) ≤
                  Real.exp (↑H.card * ε) * ∫ (y : Y), f y ∂M x +
                    (∑ j ∈ Finset.range H.card, Real.exp (↑j * ε)) * δ
```

### `DPTheory.HeterogeneousUserDP.profileTest` (`theorem`, L700)

```lean
theorem DPTheory.HeterogeneousUserDP.profileTest :
∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {m : ι → ℕ} {ε δ : ℝ}
  {M : DPTheory.HeterogeneousUserDP.Data m Bool → MeasureTheory.Measure ℝ},
  DPTheory.ProbApproxDP M DPTheory.HeterogeneousUserDP.Replace ε δ →
    ∀ {L s : ℝ},
      0 < s →
        DPTheory.HeterogeneousUserDP.Root (DPTheory.HeterogeneousUserDP.roots m) L s →
          (Real.exp ε - 1 + δ) ^ 2 * L ≤ 1 →
            ∃ t,
              0 ≤ t ∧
                t ≤ 1 ∧
                  1 /
                        (48 *
                          max 1
                            √(2 *
                                DPTheory.HeterogeneousUserDP.mass
                                  (DPTheory.HeterogeneousUserDP.roots m) s)) =
                      t / 4 ∧
                    |DPTheory.HeterogeneousUserDP.testProb M t -
                          DPTheory.HeterogeneousUserDP.testProb M (-t)| ≤
                      1 / 2
```

### `DPTheory.HeterogeneousUserDP.profileLower` (`theorem`, L733)

```lean
theorem DPTheory.HeterogeneousUserDP.profileLower :
∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {m : ι → ℕ} {ε δ : ℝ}
  {M : DPTheory.HeterogeneousUserDP.Data m Bool → MeasureTheory.Measure ℝ},
  DPTheory.ProbApproxDP M DPTheory.HeterogeneousUserDP.Replace ε δ →
    ∀ {L s : ℝ},
      0 < s →
        DPTheory.HeterogeneousUserDP.Root (DPTheory.HeterogeneousUserDP.roots m) L s →
          (Real.exp ε - 1 + δ) ^ 2 * L ≤ 1 →
            ∃ t,
              0 ≤ t ∧
                t ≤ 1 ∧
                  1 /
                      (48 *
                        max 1
                          √(2 *
                              DPTheory.HeterogeneousUserDP.mass
                                (DPTheory.HeterogeneousUserDP.roots m) s)) ≤
                    max (DPTheory.HeterogeneousUserDP.risk M t)
                      (DPTheory.HeterogeneousUserDP.risk M (-t))
```

### `DPTheory.HeterogeneousUserDP.tailLower` (`theorem`, L810)

```lean
theorem DPTheory.HeterogeneousUserDP.tailLower :
∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {m : ι → ℕ} {ε δ : ℝ}
  {M : DPTheory.HeterogeneousUserDP.Data m Bool → MeasureTheory.Measure ℝ},
  DPTheory.ProbApproxDP M DPTheory.HeterogeneousUserDP.Replace ε δ →
    ∀ (H : Finset ι) {L s : ℝ},
      0 < s →
        DPTheory.HeterogeneousUserDP.Root
            (DPTheory.HeterogeneousUserDP.roots (DPTheory.HeterogeneousUserDP.tailM m H)) L s →
          (Real.exp ε - 1 + δ) ^ 2 * L ≤ 1 →
            DPTheory.HeterogeneousUserDP.groupDelta H.card ε δ ≤ 1 / 8 →
              ∃ t,
                0 ≤ t ∧
                  t ≤ 1 ∧
                    1 /
                        (48 *
                          max 1
                            √(2 *
                                DPTheory.HeterogeneousUserDP.mass
                                  (DPTheory.HeterogeneousUserDP.roots
                                    (DPTheory.HeterogeneousUserDP.tailM m H))
                                  s)) ≤
                      2 * Real.exp (↑H.card * ε) *
                        max (DPTheory.HeterogeneousUserDP.risk M t)
                          (DPTheory.HeterogeneousUserDP.risk M (-t))
```

### `DPTheory.HeterogeneousUserDP.vecTailLower` (`theorem`, L1676)

```lean
theorem DPTheory.HeterogeneousUserDP.vecTailLower :
∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {d : ℕ} {m : ι → ℕ}
  {M :
    DPTheory.HeterogeneousUserDP.Data m (DPTheory.HeterogeneousUserDP.Vec d) →
      MeasureTheory.Measure (DPTheory.HeterogeneousUserDP.Vec d)}
  {ε δ : ℝ},
  DPTheory.ProbApproxDP M DPTheory.HeterogeneousUserDP.Replace ε δ →
    ∀ (H : Finset ι) {L s : ℝ},
      0 < s →
        DPTheory.HeterogeneousUserDP.Root
            (DPTheory.HeterogeneousUserDP.roots (DPTheory.HeterogeneousUserDP.tailM m H)) L s →
          (Real.exp ε - 1 + δ) ^ 2 * L ≤ 1 →
            DPTheory.HeterogeneousUserDP.groupDelta H.card ε δ ≤ 1 / 8 →
              ∀ (j : Fin d)
                (z : DPTheory.HeterogeneousUserDP.Data m (DPTheory.HeterogeneousUserDP.Vec d)),
                ∃ t,
                  0 ≤ t ∧
                    t ≤ 1 ∧
                      1 /
                          (48 *
                            max 1
                              √(2 *
                                  DPTheory.HeterogeneousUserDP.mass
                                    (DPTheory.HeterogeneousUserDP.roots
                                      (DPTheory.HeterogeneousUserDP.tailM m H))
                                    s)) ≤
                        2 * Real.exp (↑H.card * ε) *
                          max
                            (DPTheory.HeterogeneousUserDP.risk
                              (DPTheory.HeterogeneousUserDP.columnKernel M j z) t)
                            (DPTheory.HeterogeneousUserDP.risk
                              (DPTheory.HeterogeneousUserDP.columnKernel M j z) (-t))
```

### `DPTheory.HeterogeneousUserDP.cubePacking` (`theorem`, L1687)

```lean
theorem DPTheory.HeterogeneousUserDP.cubePacking :
∀ {ι : Type} {d : ℕ} {m : ι → ℕ}
  {M :
    DPTheory.HeterogeneousUserDP.Data m (DPTheory.HeterogeneousUserDP.Vec d) →
      MeasureTheory.Measure (DPTheory.HeterogeneousUserDP.Vec d)}
  {ε δ : ℝ},
  DPTheory.ProbApproxDP M DPTheory.HeterogeneousUserDP.Replace ε δ →
    ∀ (H : Finset ι)
      (base : DPTheory.HeterogeneousUserDP.Data m (DPTheory.HeterogeneousUserDP.Vec d))
      (x :
        (Fin d → Bool) → DPTheory.HeterogeneousUserDP.Data m (DPTheory.HeterogeneousUserDP.Vec d)),
      (∀ (b : Fin d → Bool), ∀ i ∉ H, x b i = base i) →
        ∀ {β : ℝ},
          (∀ (b : Fin d → Bool),
              ENNReal.ofReal (1 - β) ≤
                (M (x b))
                  {y | ∀ (j : Fin d), |y j - DPTheory.HeterogeneousUserDP.signValue (b j)| < 1}) →
            2 ^ d * (1 - β - DPTheory.HeterogeneousUserDP.groupDelta H.card ε δ) ≤
              Real.exp (↑H.card * ε)
```

### `DPTheory.HeterogeneousUserDP.belowBarrier` (`theorem`, L1891)

```lean
theorem DPTheory.HeterogeneousUserDP.belowBarrier :
∀ {d : ℕ} {H : Type} {v : NNReal} {q p : H → DPTheory.HeterogeneousUserDP.Vec d}
  {step : H → DPTheory.HeterogeneousUserDP.Vec d → H} {A : ℝ} (n : ℕ) (h : H) (y : ℝ)
  (z : DPTheory.HeterogeneousUserDP.Path d n),
  ¬DPTheory.HeterogeneousUserDP.crosses q p step v A n h y z →
    DPTheory.HeterogeneousUserDP.expo y * DPTheory.HeterogeneousUserDP.pathPDF v q step n h z ≤
      DPTheory.HeterogeneousUserDP.expo A * DPTheory.HeterogeneousUserDP.pathPDF v p step n h z
```

### `DPTheory.HeterogeneousUserDP.jointPrivacy` (`theorem`, L2193)

```lean
theorem DPTheory.HeterogeneousUserDP.jointPrivacy :
∀ {d n N : ℕ} {H X : Type} [inst : MeasurableSpace H] {ε Δ A D l : ℝ} {v : NNReal}
  {step : H → DPTheory.HeterogeneousUserDP.Vec d → H} {Adj : X → X → Prop},
  0 < ε →
    0 < Δ →
      v ≠ 0 →
        0 < l →
          0 ≤ A →
            ∀ {Q : X → H → DPTheory.HeterogeneousUserDP.Vec d},
              (∀ (x : X), Measurable (Q x)) →
                Measurable (Function.uncurry step) →
                  ∀ (h : H)
                    {R :
                      X →
                        DPTheory.HeterogeneousUserDP.Path d n → DPTheory.HeterogeneousUserDP.Vec N},
                    (∀ (x : X), Measurable (R x)) →
                      (∀ (x y : X),
                          Adj x y →
                            ∀ (u : H),
                              DPTheory.HeterogeneousUserDP.sqDist (Q x u) (Q y u) ≤ D ^ 2) →
                        (∀ (x y : X),
                            Adj x y →
                              ∀ (z : DPTheory.HeterogeneousUserDP.Path d n) (i : Fin N),
                                |R x z i - R y z i| ≤ Δ) →
                          DPTheory.ProbApproxDP
                            (DPTheory.HeterogeneousUserDP.experiment ε Δ v Q step h R) Adj
                            (A + ε / 4)
                            (Real.exp
                              (l * (0 - A) + ↑n * DPTheory.HeterogeneousUserDP.charge (↑v) D l))
```

### `DPTheory.HeterogeneousUserDP.algorithmThreePrivacy` (`theorem`, L2390)

```lean
theorem DPTheory.HeterogeneousUserDP.algorithmThreePrivacy :
∀ {ι : Type} [inst : Fintype ι] {d J : ℕ} {H X : Type} [inst_1 : MeasurableSpace H]
  {Adj : X → X → Prop} {ε Δ A D l : ℝ} {v : NNReal},
  0 < ε →
    0 < Δ →
      v ≠ 0 →
        0 < l →
          0 ≤ A →
            ∀ {U : Fin J → Finset ι} {owner : ι → Fin J} {ρ : Fin J → ℝ} {w r : ι → ℝ}
              {step : H → DPTheory.HeterogeneousUserDP.Vec d → H},
              Measurable (Function.uncurry step) →
                ∀ (h : H) {g : X → H → ι → DPTheory.HeterogeneousUserDP.Vec d},
                  (∀ (x : X), Measurable (g x)) →
                    (∀ (x y : X),
                        Adj x y →
                          ∀ (u : H),
                            DPTheory.HeterogeneousUserDP.sqDist
                                (DPTheory.HeterogeneousUserDP.anchored U owner ρ w r (g x u))
                                (DPTheory.HeterogeneousUserDP.anchored U owner ρ w r (g y u)) ≤
                              D ^ 2) →
                      (∀ (x y : X),
                          Adj x y →
                            ∀ (u : H) (j : Fin J),
                              |DPTheory.HeterogeneousUserDP.deficit (U j) (ρ j) (g x u) -
                                    DPTheory.HeterogeneousUserDP.deficit (U j) (ρ j) (g y u)| ≤
                                Δ) →
                        ∀ (n : ℕ),
                          DPTheory.ProbApproxDP
                            (DPTheory.HeterogeneousUserDP.algorithmThree n ε Δ v U owner ρ w r step
                              h g)
                            Adj (A + ε / 4)
                            (Real.exp
                              (l * (0 - A) + ↑n * DPTheory.HeterogeneousUserDP.charge (↑v) D l))
```

### `DPTheory.HeterogeneousUserDP.boundedAlgorithmThree` (`theorem`, L2410)

```lean
theorem DPTheory.HeterogeneousUserDP.boundedAlgorithmThree :
∀ {ι : Type} [inst : Fintype ι] {d J : ℕ} {H X : Type} [inst_1 : MeasurableSpace H]
  {Adj : X → X → Prop} {ε A D B l : ℝ} {v : NNReal},
  0 < ε →
    v ≠ 0 →
      0 < l →
        0 ≤ A →
          ∀ (U : Fin J → Finset ι) (owner : ι → Fin J) (ρ : Fin J → ℝ) {w r : ι → ℝ},
            (∀ (i : ι), 0 ≤ w i) →
              ∑ i, w i = 1 →
                (∀ (i : ι), 0 ≤ r i) →
                  ∀ {step : H → DPTheory.HeterogeneousUserDP.Vec d → H},
                    Measurable (Function.uncurry step) →
                      ∀ (h : H) {g : X → H → ι → DPTheory.HeterogeneousUserDP.Vec d},
                        (∀ (x : X), Measurable (g x)) →
                          0 ≤ B →
                            (∀ (x : X) (u : H) (i : ι) (j : Fin d), |g x u i j| ≤ B) →
                              ↑d * (2 * B) ^ 2 ≤ D ^ 2 →
                                ∀ (n : ℕ),
                                  DPTheory.ProbApproxDP
                                    (DPTheory.HeterogeneousUserDP.algorithmThree n ε 1 v U owner ρ w
                                      r step h g)
                                    Adj (A + ε / 4)
                                    (Real.exp
                                      (l * (0 - A) +
                                        ↑n * DPTheory.HeterogeneousUserDP.charge (↑v) D l))
```

### `DPTheory.HeterogeneousUserDP.vecProfileLower` (`theorem`, L2603)

```lean
theorem DPTheory.HeterogeneousUserDP.vecProfileLower :
∀ {ι : Type} [inst : Fintype ι] {d : ℕ} [inst_1 : DecidableEq ι] {m : ι → ℕ} {ε δ : ℝ}
  {M :
    DPTheory.HeterogeneousUserDP.Data m (DPTheory.HeterogeneousUserDP.Vec d) →
      MeasureTheory.Measure (DPTheory.HeterogeneousUserDP.Vec d)},
  DPTheory.ProbApproxDP M DPTheory.HeterogeneousUserDP.Replace ε δ →
    ∀ {L s : ℝ},
      0 < s →
        DPTheory.HeterogeneousUserDP.Root (DPTheory.HeterogeneousUserDP.roots m) L s →
          (Real.exp ε - 1 + δ) ^ 2 * L ≤ 1 →
            ↑d * DPTheory.HeterogeneousUserDP.separation (DPTheory.HeterogeneousUserDP.roots m) s ≤
              DPTheory.HeterogeneousUserDP.cubeRisk M
                (4 *
                  DPTheory.HeterogeneousUserDP.separation (DPTheory.HeterogeneousUserDP.roots m) s)
```

### `DPTheory.HeterogeneousUserDP.guardedAlgorithmThree` (`theorem`, L2974)

```lean
theorem DPTheory.HeterogeneousUserDP.guardedAlgorithmThree :
∀ {ι : Type} [inst : Fintype ι] {d J : ℕ} {H X : Type} [inst_1 : MeasurableSpace H]
  {Adj : X → X → Prop} {ε Δ A D l : ℝ} {v : NNReal},
  0 < ε →
    0 < Δ →
      v ≠ 0 →
        0 < l →
          0 ≤ A →
            ∀ {U : Fin J → Finset ι} {owner : ι → Fin J} {ρ : Fin J → ℝ} {w r : ι → ℝ}
              {step : H → DPTheory.HeterogeneousUserDP.Vec d → H},
              Measurable (Function.uncurry step) →
                ∀ (h : H) {g : X → H → ι → DPTheory.HeterogeneousUserDP.Vec d},
                  (∀ (x : X), Measurable (g x)) →
                    (∀ (x y : X),
                        Adj x y →
                          ∀ (u : H),
                            DPTheory.HeterogeneousUserDP.locallySafe U ρ g x y u →
                              DPTheory.HeterogeneousUserDP.sqDist
                                  (DPTheory.HeterogeneousUserDP.anchored U owner ρ w r (g x u))
                                  (DPTheory.HeterogeneousUserDP.anchored U owner ρ w r (g y u)) ≤
                                D ^ 2) →
                      (∀ (x y : X),
                          Adj x y →
                            ∀ (u : H) (j : Fin J),
                              |DPTheory.HeterogeneousUserDP.deficit (U j) (ρ j) (g x u) -
                                    DPTheory.HeterogeneousUserDP.deficit (U j) (ρ j) (g y u)| ≤
                                Δ) →
                        ∀ (n : ℕ),
                          DPTheory.ProbApproxDP
                            (DPTheory.HeterogeneousUserDP.algorithmThree n ε Δ v U owner ρ w r step
                              h g)
                            Adj (A + ε / 4)
                            (DPTheory.HeterogeneousUserDP.tailCost (n * J) ε Δ +
                              Real.exp
                                (l * (0 - A) + ↑n * DPTheory.HeterogeneousUserDP.charge (↑v) D l))
```

### `DPTheory.HeterogeneousUserDP.cubeTailLower` (`theorem`, L3051)

```lean
theorem DPTheory.HeterogeneousUserDP.cubeTailLower :
∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {d : ℕ} {m : ι → ℕ} {ε δ : ℝ}
  {M :
    DPTheory.HeterogeneousUserDP.Data m (DPTheory.HeterogeneousUserDP.Vec d) →
      MeasureTheory.Measure (DPTheory.HeterogeneousUserDP.Vec d)},
  DPTheory.ProbApproxDP M DPTheory.HeterogeneousUserDP.Replace ε δ →
    ∀ (H : Finset ι) {L s : ℝ},
      0 < s →
        DPTheory.HeterogeneousUserDP.Root
            (DPTheory.HeterogeneousUserDP.roots (DPTheory.HeterogeneousUserDP.tailM m H)) L s →
          (Real.exp ε - 1 + δ) ^ 2 * L ≤ 1 →
            DPTheory.HeterogeneousUserDP.groupDelta H.card ε δ ≤ 1 / 8 →
              have b :=
                DPTheory.HeterogeneousUserDP.separation
                  (DPTheory.HeterogeneousUserDP.roots (DPTheory.HeterogeneousUserDP.tailM m H)) s;
              ↑d * (b / (2 * Real.exp (↑H.card * ε))) ≤
                DPTheory.HeterogeneousUserDP.cubeRisk M (4 * b)
```

### `DPTheory.HeterogeneousUserDP.algorithmThreeDP` (`theorem`, L3642)

```lean
theorem DPTheory.HeterogeneousUserDP.algorithmThreeDP :
∀ {ι : Type} [inst : Fintype ι] {d J : ℕ} {H X : Type} [inst_1 : MeasurableSpace H] [DecidableEq ι]
  {m : ι → ℕ} {ε δ K B D : ℝ} {v : NNReal} (T : ℕ),
  0 < ε →
    ε ≤ 1 →
      0 < δ →
        δ ≤ 1 / 4 →
          v ≠ 0 →
            32 ≤ K →
              8192 / ε * Real.log (2 * (↑(T * J) + 1) / δ) ≤ K →
                ↑T * D ^ 2 / (2 * ↑v) = ε ^ 2 / (32 * Real.log (2 / δ)) →
                  ∀ {U : Fin J → Finset ι} (owner : ι → Fin J) {ρ : Fin J → ℝ} {w r : ι → ℝ},
                    (∀ (j : Fin J), K ≤ ↑(U j).card) →
                      (∀ (j : Fin J), 0 ≤ ρ j) →
                        (∀ (i : ι), 0 ≤ w i) →
                          (∀ (i : ι), 0 ≤ r i) →
                            (∀ (i : ι), w i * r i ≤ B) →
                              6 * B + ∑ i, w i * (17 * ρ (owner i) / ↑(U (owner i)).card) ≤ D →
                                ∀ {step : H → DPTheory.HeterogeneousUserDP.Vec d → H},
                                  Measurable (Function.uncurry step) →
                                    ∀ (h : H)
                                      (grad :
                                        (i : ι) →
                                          (Fin (m i) → X) → H → DPTheory.HeterogeneousUserDP.Vec d),
                                      (∀ (i : ι) (a : Fin (m i) → X), Measurable (grad i a)) →
                                        DPTheory.ProbApproxDP
                                          (DPTheory.HeterogeneousUserDP.algorithmThree T ε (2 / K) v
                                            U owner ρ w r step h fun x u i => grad i (x i) u)
                                          DPTheory.HeterogeneousUserDP.Replace ε δ
```

### `DPTheory.HeterogeneousUserDP.minimaxFromCube` (`theorem`, L3721)

```lean
theorem DPTheory.HeterogeneousUserDP.minimaxFromCube :
∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {d : ℕ} {m : ι → ℕ}
  {M :
    DPTheory.HeterogeneousUserDP.Data m (DPTheory.HeterogeneousUserDP.Vec d) →
      MeasureTheory.Measure (DPTheory.HeterogeneousUserDP.Vec d)}
  {ε δ : ℝ},
  DPTheory.ProbApproxDP M DPTheory.HeterogeneousUserDP.Replace ε δ →
    ∀ {t b : ℝ},
      0 < d →
        |t| ≤ 1 →
          ↑d * b ≤ DPTheory.HeterogeneousUserDP.cubeRisk M t →
            ∃ θ,
              (∀ (j : Fin d), |θ j| ≤ 1) ∧ √↑d * b ≤ DPTheory.HeterogeneousUserDP.euclideanRisk M θ
```

### `DPTheory.HeterogeneousUserDP.vectorTailMinimax` (`theorem`, L3760)

```lean
theorem DPTheory.HeterogeneousUserDP.vectorTailMinimax :
∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {d : ℕ} {m : ι → ℕ}
  {M :
    DPTheory.HeterogeneousUserDP.Data m (DPTheory.HeterogeneousUserDP.Vec d) →
      MeasureTheory.Measure (DPTheory.HeterogeneousUserDP.Vec d)}
  {ε δ : ℝ},
  DPTheory.ProbApproxDP M DPTheory.HeterogeneousUserDP.Replace ε δ →
    0 < d →
      ∀ (H : Finset ι) {L s : ℝ},
        0 < s →
          DPTheory.HeterogeneousUserDP.Root
              (DPTheory.HeterogeneousUserDP.roots (DPTheory.HeterogeneousUserDP.tailM m H)) L s →
            (Real.exp ε - 1 + δ) ^ 2 * L ≤ 1 →
              DPTheory.HeterogeneousUserDP.groupDelta H.card ε δ ≤ 1 / 8 →
                ∃ θ,
                  (∀ (j : Fin d), |θ j| ≤ 1) ∧
                    √↑d *
                        (DPTheory.HeterogeneousUserDP.separation
                            (DPTheory.HeterogeneousUserDP.roots
                              (DPTheory.HeterogeneousUserDP.tailM m H))
                            s /
                          (2 * Real.exp (↑H.card * ε))) ≤
                      DPTheory.HeterogeneousUserDP.euclideanRisk M θ
```

### `DPTheory.HeterogeneousUserDP.vectorMinimax` (`theorem`, L3772)

```lean
theorem DPTheory.HeterogeneousUserDP.vectorMinimax :
∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {d : ℕ} {m : ι → ℕ}
  {M :
    DPTheory.HeterogeneousUserDP.Data m (DPTheory.HeterogeneousUserDP.Vec d) →
      MeasureTheory.Measure (DPTheory.HeterogeneousUserDP.Vec d)}
  {ε δ : ℝ},
  DPTheory.ProbApproxDP M DPTheory.HeterogeneousUserDP.Replace ε δ →
    0 < d →
      ∀ {L s : ℝ},
        0 < s →
          DPTheory.HeterogeneousUserDP.Root (DPTheory.HeterogeneousUserDP.roots m) L s →
            (Real.exp ε - 1 + δ) ^ 2 * L ≤ 1 →
              ∃ θ,
                (∀ (j : Fin d), |θ j| ≤ 1) ∧
                  √↑d *
                      DPTheory.HeterogeneousUserDP.separation (DPTheory.HeterogeneousUserDP.roots m)
                        s ≤
                    DPTheory.HeterogeneousUserDP.euclideanRisk M θ
```

### `DPTheory.HeterogeneousUserDP.demoVecMinimax` (`theorem`, L3836)

```lean
theorem DPTheory.HeterogeneousUserDP.demoVecMinimax :
∀
  {M :
    DPTheory.HeterogeneousUserDP.Data DPTheory.HeterogeneousUserDP.demo
        (DPTheory.HeterogeneousUserDP.Vec 2) →
      MeasureTheory.Measure (DPTheory.HeterogeneousUserDP.Vec 2)},
  DPTheory.ProbApproxDP M DPTheory.HeterogeneousUserDP.Replace (Real.log (3 / 2)) 0 →
    ∃ θ,
      (∀ (j : Fin 2), |θ j| ≤ 1) ∧
        √2 * DPTheory.HeterogeneousUserDP.separation DPTheory.HeterogeneousUserDP.sizes (3 / 2) ≤
          DPTheory.HeterogeneousUserDP.euclideanRisk M θ
```

## 3. Compiled Non-Vacuity Witnesses (2)

### `DPTheory.HeterogeneousUserDP.demoUpper` (`theorem`, L1418)

```lean
theorem DPTheory.HeterogeneousUserDP.demoUpper :
DPTheory.ProbZCDP DPTheory.HeterogeneousUserDP.demoMechanism DPTheory.HeterogeneousUserDP.Replace
    16 ∧
  ∀ (t : ℝ),
    |t| ≤ 1 → DPTheory.HeterogeneousUserDP.mse DPTheory.HeterogeneousUserDP.demoMechanism t ≤ 1 / 10
```

### `DPTheory.HeterogeneousUserDP.demoVecUpper` (`theorem`, L2440)

```lean
theorem DPTheory.HeterogeneousUserDP.demoVecUpper :
DPTheory.ProbZCDP DPTheory.HeterogeneousUserDP.demoVec DPTheory.HeterogeneousUserDP.Replace 36 ∧
  ∀ (t : DPTheory.HeterogeneousUserDP.Vec 2),
    (∀ (j : Fin 2), |t j| ≤ 1) →
      DPTheory.HeterogeneousUserDP.vecMSE DPTheory.HeterogeneousUserDP.demoVec t ≤ 1 / 5
```

## 4. Negative-Control / Anti-Gaming Theorems (3)

### `DPTheory.HeterogeneousUserDP.zeroRejected` (`theorem`, L1454)

```lean
theorem DPTheory.HeterogeneousUserDP.zeroRejected :
∀ (ε δ : ℝ), ¬DPTheory.ProbApproxDP (fun x => 0) DPTheory.HeterogeneousUserDP.Replace ε δ
```

### `DPTheory.HeterogeneousUserDP.identityRejected` (`theorem`, L1460)

```lean
theorem DPTheory.HeterogeneousUserDP.identityRejected :
∀ (ε : ℝ) {δ : ℝ},
  δ < 1 →
    ¬DPTheory.ProbApproxDP (fun x => MeasureTheory.Measure.dirac x)
        DPTheory.HeterogeneousUserDP.Replace ε δ
```

### `DPTheory.HeterogeneousUserDP.independentRejected` (`theorem`, L1470)

```lean
theorem DPTheory.HeterogeneousUserDP.independentRejected :
∀ (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure μ],
  1 / 2 ≤ μ.real (Set.Ici 0) ∨ 1 / 2 ≤ μ.real (Set.Ici 0)ᶜ
```

## 5. Index of Remaining Public Declarations (168)

| Line | Kind | Declaration |
|---:|---|---|
| L117 | `theorem` | `DPTheory.HeterogeneousUserDP.excess_anti` |
| L120 | `theorem` | `DPTheory.HeterogeneousUserDP.waterLevel` |
| L138 | `theorem` | `DPTheory.HeterogeneousUserDP.mass_pos` |
| L141 | `theorem` | `DPTheory.HeterogeneousUserDP.energy` |
| L153 | `theorem` | `DPTheory.HeterogeneousUserDP.attained` |
| L166 | `theorem` | `DPTheory.HeterogeneousUserDP.supporting` |
| L175 | `theorem` | `DPTheory.HeterogeneousUserDP.primalGap` |
| L219 | `def` | `DPTheory.HeterogeneousUserDP.dual` |
| L222 | `theorem` | `DPTheory.HeterogeneousUserDP.dualBound` |
| L240 | `theorem` | `DPTheory.HeterogeneousUserDP.dualAttained` |
| L254 | `theorem` | `DPTheory.HeterogeneousUserDP.compareMass` |
| L267 | `theorem` | `DPTheory.HeterogeneousUserDP.tailRegularity` |
| L284 | `theorem` | `DPTheory.HeterogeneousUserDP.everyPartition` |
| L322 | `theorem` | `DPTheory.HeterogeneousUserDP.chainOfAgree` |
| L381 | `theorem` | `DPTheory.HeterogeneousUserDP.rowNorm` |
| L392 | `theorem` | `DPTheory.HeterogeneousUserDP.rowAffinity` |
| L412 | `theorem` | `DPTheory.HeterogeneousUserDP.hellinger` |
| L444 | `theorem` | `DPTheory.HeterogeneousUserDP.ampNorm` |
| L450 | `theorem` | `DPTheory.HeterogeneousUserDP.avgIgnore` |
| L479 | `theorem` | `DPTheory.HeterogeneousUserDP.affinity` |
| L511 | `theorem` | `DPTheory.HeterogeneousUserDP.switchUser` |
| L547 | `def` | `DPTheory.HeterogeneousUserDP.signs` |
| L549 | `theorem` | `DPTheory.HeterogeneousUserDP.hybrid` |
| L562 | `theorem` | `DPTheory.HeterogeneousUserDP.testing` |
| L586 | `theorem` | `DPTheory.HeterogeneousUserDP.partitionBound` |
| L624 | `theorem` | `DPTheory.HeterogeneousUserDP.eventOscillation` |
| L644 | `theorem` | `DPTheory.HeterogeneousUserDP.riskEvent` |
| L662 | `theorem` | `DPTheory.HeterogeneousUserDP.testingRisk` |
| L691 | `theorem` | `DPTheory.HeterogeneousUserDP.binaryLeCam` |
| L748 | `theorem` | `DPTheory.HeterogeneousUserDP.reducedPrivacy` |
| L760 | `theorem` | `DPTheory.HeterogeneousUserDP.marginal` |
| L780 | `theorem` | `DPTheory.HeterogeneousUserDP.transferTest` |
| L802 | `theorem` | `DPTheory.HeterogeneousUserDP.testCompl` |
| L845 | `theorem` | `DPTheory.HeterogeneousUserDP.sensitivity` |
| L861 | `theorem` | `DPTheory.HeterogeneousUserDP.refinementPrivacy` |
| L873 | `theorem` | `DPTheory.HeterogeneousUserDP.waterPrivacy` |
| L893 | `theorem` | `DPTheory.HeterogeneousUserDP.gaussianMSE` |
| L916 | `theorem` | `DPTheory.HeterogeneousUserDP.oneStepMGF` |
| L938 | `def` | `DPTheory.HeterogeneousUserDP.crossing` |
| L949 | `theorem` | `DPTheory.HeterogeneousUserDP.stoppedVille` |
| L981 | `theorem` | `DPTheory.HeterogeneousUserDP.unsafeNoise` |
| L986 | `theorem` | `DPTheory.HeterogeneousUserDP.calibratedVille` |
| L1022 | `theorem` | `DPTheory.HeterogeneousUserDP.measurableTag` |
| L1039 | `theorem` | `DPTheory.HeterogeneousUserDP.svtRatio` |
| L1095 | `theorem` | `DPTheory.HeterogeneousUserDP.transcriptFactor` |
| L1118 | `theorem` | `DPTheory.HeterogeneousUserDP.threeWay` |
| L1144 | `def` | `DPTheory.HeterogeneousUserDP.degree` |
| L1147 | `def` | `DPTheory.HeterogeneousUserDP.avgDegree` |
| L1149 | `theorem` | `DPTheory.HeterogeneousUserDP.degreeSensitivity` |
| L1185 | `def` | `DPTheory.HeterogeneousUserDP.anchorWeight` |
| L1190 | `theorem` | `DPTheory.HeterogeneousUserDP.zeroAnchor` |
| L1203 | `theorem` | `DPTheory.HeterogeneousUserDP.falsePass` |
| L1214 | `theorem` | `DPTheory.HeterogeneousUserDP.atomNorm` |
| L1227 | `theorem` | `DPTheory.HeterogeneousUserDP.factorMoment` |
| L1233 | `theorem` | `DPTheory.HeterogeneousUserDP.signCovariance` |
| L1251 | `theorem` | `DPTheory.HeterogeneousUserDP.weightedVariance` |
| L1278 | `theorem` | `DPTheory.HeterogeneousUserDP.sampleNorm` |
| L1287 | `theorem` | `DPTheory.HeterogeneousUserDP.sampleMeanBound` |
| L1296 | `theorem` | `DPTheory.HeterogeneousUserDP.rawQuery` |
| L1314 | `theorem` | `DPTheory.HeterogeneousUserDP.profileUpper` |
| L1340 | `theorem` | `DPTheory.HeterogeneousUserDP.binaryFisher` |
| L1351 | `def` | `DPTheory.HeterogeneousUserDP.population` |
| L1355 | `theorem` | `DPTheory.HeterogeneousUserDP.quadraticExcess` |
| L1358 | `theorem` | `DPTheory.HeterogeneousUserDP.quadraticSCO` |
| L1375 | `theorem` | `DPTheory.HeterogeneousUserDP.demoRoots` |
| L1379 | `theorem` | `DPTheory.HeterogeneousUserDP.demoLevel` |
| L1382 | `theorem` | `DPTheory.HeterogeneousUserDP.demoOptimal` |
| L1390 | `theorem` | `DPTheory.HeterogeneousUserDP.strictUniformGap` |
| L1408 | `theorem` | `DPTheory.HeterogeneousUserDP.demoLower` |
| L1436 | `theorem` | `DPTheory.HeterogeneousUserDP.demoResponds` |
| L1477 | `theorem` | `DPTheory.HeterogeneousUserDP.constantRisk` |
| L1513 | `theorem` | `DPTheory.HeterogeneousUserDP.ballClip_bound` |
| L1530 | `theorem` | `DPTheory.HeterogeneousUserDP.vecSensitivity` |
| L1561 | `theorem` | `DPTheory.HeterogeneousUserDP.vecWaterPrivacy` |
| L1579 | `theorem` | `DPTheory.HeterogeneousUserDP.columnMoment` |
| L1598 | `theorem` | `DPTheory.HeterogeneousUserDP.vecFisher` |
| L1616 | `theorem` | `DPTheory.HeterogeneousUserDP.vecProfileUpper` |
| L1663 | `theorem` | `DPTheory.HeterogeneousUserDP.columnPrivacy` |
| L1753 | `theorem` | `DPTheory.HeterogeneousUserDP.expo_add` |
| L1756 | `theorem` | `DPTheory.HeterogeneousUserDP.expo_mono` |
| L1761 | `theorem` | `DPTheory.HeterogeneousUserDP.gPDF_norm` |
| L1777 | `theorem` | `DPTheory.HeterogeneousUserDP.measurablePath` |
| L1790 | `theorem` | `DPTheory.HeterogeneousUserDP.splitPath` |
| L1800 | `theorem` | `DPTheory.HeterogeneousUserDP.pathNorm` |
| L1832 | `theorem` | `DPTheory.HeterogeneousUserDP.gPDF_form` |
| L1852 | `theorem` | `DPTheory.HeterogeneousUserDP.shiftPDF` |
| L1859 | `theorem` | `DPTheory.HeterogeneousUserDP.tiltPDF` |
| L1876 | `def` | `DPTheory.HeterogeneousUserDP.stoppedStep` |
| L1905 | `theorem` | `DPTheory.HeterogeneousUserDP.crossingDensity` |
| L1962 | `theorem` | `DPTheory.HeterogeneousUserDP.haltPartition` |
| L2004 | `theorem` | `DPTheory.HeterogeneousUserDP.laplaceIntegral` |
| L2026 | `theorem` | `DPTheory.HeterogeneousUserDP.tapeIntegral` |
| L2060 | `theorem` | `DPTheory.HeterogeneousUserDP.svtTotal` |
| L2080 | `theorem` | `DPTheory.HeterogeneousUserDP.svtDominated` |
| L2093 | `theorem` | `DPTheory.HeterogeneousUserDP.measurableTagMass` |
| L2117 | `theorem` | `DPTheory.HeterogeneousUserDP.measurableSVT` |
| L2140 | `theorem` | `DPTheory.HeterogeneousUserDP.measurableJoint` |
| L2146 | `theorem` | `DPTheory.HeterogeneousUserDP.jointNorm` |
| L2156 | `theorem` | `DPTheory.HeterogeneousUserDP.stoppedPathVille` |
| L2250 | `theorem` | `DPTheory.HeterogeneousUserDP.deficitRange` |
| L2263 | `theorem` | `DPTheory.HeterogeneousUserDP.centerRange` |
| L2279 | `theorem` | `DPTheory.HeterogeneousUserDP.clipRange` |
| L2295 | `theorem` | `DPTheory.HeterogeneousUserDP.anchoredRange` |
| L2309 | `theorem` | `DPTheory.HeterogeneousUserDP.measurableNeighbors` |
| L2317 | `theorem` | `DPTheory.HeterogeneousUserDP.measurableCenter` |
| L2330 | `theorem` | `DPTheory.HeterogeneousUserDP.measurableAnchored` |
| L2359 | `theorem` | `DPTheory.HeterogeneousUserDP.measurablePrefix` |
| L2372 | `theorem` | `DPTheory.HeterogeneousUserDP.measurableMonitor` |
| L2461 | `theorem` | `DPTheory.HeterogeneousUserDP.demoVecGap` |
| L2479 | `theorem` | `DPTheory.HeterogeneousUserDP.pairPrivacy` |
| L2500 | `theorem` | `DPTheory.HeterogeneousUserDP.pairFallback` |
| L2523 | `theorem` | `DPTheory.HeterogeneousUserDP.resample` |
| L2561 | `theorem` | `DPTheory.HeterogeneousUserDP.priorNorm` |
| L2571 | `theorem` | `DPTheory.HeterogeneousUserDP.riskSlice` |
| L2585 | `theorem` | `DPTheory.HeterogeneousUserDP.cubeFromSlices` |
| L2626 | `def` | `DPTheory.HeterogeneousUserDP.moveNoise` |
| L2631 | `theorem` | `DPTheory.HeterogeneousUserDP.shiftTail` |
| L2665 | `theorem` | `DPTheory.HeterogeneousUserDP.unsafeTags` |
| L2715 | `def` | `DPTheory.HeterogeneousUserDP.consPath` |
| L2718 | `theorem` | `DPTheory.HeterogeneousUserDP.consHead` |
| L2722 | `theorem` | `DPTheory.HeterogeneousUserDP.consTail` |
| L2728 | `theorem` | `DPTheory.HeterogeneousUserDP.stateCons` |
| L2737 | `theorem` | `DPTheory.HeterogeneousUserDP.pathSlice` |
| L2758 | `theorem` | `DPTheory.HeterogeneousUserDP.prefixCoupling` |
| L2794 | `def` | `DPTheory.HeterogeneousUserDP.safePrefix` |
| L2798 | `theorem` | `DPTheory.HeterogeneousUserDP.measurableSafe` |
| L2808 | `theorem` | `DPTheory.HeterogeneousUserDP.unsafeFull` |
| L2840 | `theorem` | `DPTheory.HeterogeneousUserDP.stateAgree` |
| L2852 | `theorem` | `DPTheory.HeterogeneousUserDP.monitorAt` |
| L2859 | `theorem` | `DPTheory.HeterogeneousUserDP.monitorAgree` |
| L2872 | `theorem` | `DPTheory.HeterogeneousUserDP.tagAgree` |
| L2896 | `theorem` | `DPTheory.HeterogeneousUserDP.measurableLocal` |
| L2905 | `theorem` | `DPTheory.HeterogeneousUserDP.safeIff` |
| L2912 | `theorem` | `DPTheory.HeterogeneousUserDP.guardedCoupling` |
| L3082 | `theorem` | `DPTheory.HeterogeneousUserDP.demoVecLower` |
| L3099 | `theorem` | `DPTheory.HeterogeneousUserDP.adaptiveDeficit` |
| L3116 | `theorem` | `DPTheory.HeterogeneousUserDP.adaptiveSmall` |
| L3125 | `theorem` | `DPTheory.HeterogeneousUserDP.adaptiveSignal` |
| L3140 | `theorem` | `DPTheory.HeterogeneousUserDP.adaptivePrivacy` |
| L3170 | `theorem` | `DPTheory.HeterogeneousUserDP.adaptiveFallback` |
| L3186 | `theorem` | `DPTheory.HeterogeneousUserDP.adaptiveFalsePass` |
| L3198 | `theorem` | `DPTheory.HeterogeneousUserDP.adaptiveBudget` |
| L3217 | `def` | `DPTheory.HeterogeneousUserDP.eu` |
| L3219 | `theorem` | `DPTheory.HeterogeneousUserDP.normSq` |
| L3222 | `theorem` | `DPTheory.HeterogeneousUserDP.closeOfSq` |
| L3226 | `theorem` | `DPTheory.HeterogeneousUserDP.clipDistance` |
| L3230 | `theorem` | `DPTheory.HeterogeneousUserDP.clipOptimal` |
| L3253 | `theorem` | `DPTheory.HeterogeneousUserDP.clipCenterLipschitz` |
| L3275 | `theorem` | `DPTheory.HeterogeneousUserDP.neighborBound` |
| L3282 | `theorem` | `DPTheory.HeterogeneousUserDP.neighborChange` |
| L3294 | `theorem` | `DPTheory.HeterogeneousUserDP.weightBounds` |
| L3299 | `theorem` | `DPTheory.HeterogeneousUserDP.supportDiameter` |
| L3329 | `theorem` | `DPTheory.HeterogeneousUserDP.deficitChange` |
| L3350 | `theorem` | `DPTheory.HeterogeneousUserDP.massDefect` |
| L3359 | `theorem` | `DPTheory.HeterogeneousUserDP.weightMass` |
| L3380 | `theorem` | `DPTheory.HeterogeneousUserDP.weightVariation` |
| L3423 | `theorem` | `DPTheory.HeterogeneousUserDP.centerIdentity` |
| L3435 | `theorem` | `DPTheory.HeterogeneousUserDP.centerNear` |
| L3448 | `theorem` | `DPTheory.HeterogeneousUserDP.centerSensitivityOne` |
| L3537 | `theorem` | `DPTheory.HeterogeneousUserDP.centerSensitivity` |
| L3552 | `theorem` | `DPTheory.HeterogeneousUserDP.euSum` |
| L3558 | `theorem` | `DPTheory.HeterogeneousUserDP.anchoredSensitivity` |
| L3600 | `theorem` | `DPTheory.HeterogeneousUserDP.calibratedTail` |
| L3614 | `theorem` | `DPTheory.HeterogeneousUserDP.calibratedGaussian` |
| L3687 | `theorem` | `DPTheory.HeterogeneousUserDP.coordinateToEuclidean` |
| L3788 | `theorem` | `DPTheory.HeterogeneousUserDP.dyadicCharge` |
| L3843 | `def` | `DPTheory.HeterogeneousUserDP.gdOutput` |
| L3849 | `theorem` | `DPTheory.HeterogeneousUserDP.gdOutputPrivacy` |
