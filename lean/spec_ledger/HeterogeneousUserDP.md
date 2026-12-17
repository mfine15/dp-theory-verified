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
| Headline Transitive Local Defs Included | 103 / 103 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 2 |
| Negative-Control / Anti-Gaming Theorems | 3 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (105)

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

### `DPTheory.HeterogeneousUserDP.dual` (`def`, L219)

```lean
def DPTheory.HeterogeneousUserDP.dual :
{ι : Type} → [Fintype ι] → (ι → ℝ) → (ι → ℝ) → ℝ
:=
fun {ι} [Fintype ι] a u => ∑ i, a i ^ 2 / (1 + u i)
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

### `DPTheory.HeterogeneousUserDP.signs` (`def`, L547)

```lean
def DPTheory.HeterogeneousUserDP.signs :
{ι : Type} → [DecidableEq ι] → Finset ι → ℝ → ι → ℝ
:=
fun {ι} [DecidableEq ι] H t i => if i ∈ H then -t else t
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

### `DPTheory.HeterogeneousUserDP.crossing` (`def`, L938)

```lean
def DPTheory.HeterogeneousUserDP.crossing :
NNReal → ℝ → ℝ → (List ℝ → ℝ) → ℕ → List ℝ → ℝ → ENNReal
:=
fun v D A shift t =>
  Nat.rec (motive := fun x => List ℝ → ℝ → ENNReal) (fun x y => if A ≤ y then 1 else 0)
    (fun x prev h y =>
      if A ≤ y then 1
      else
        if |shift h| ≤ D then
          ∫⁻ (z : ℝ),
            prev (z :: h)
              (y +
                DPTheory.HeterogeneousUserDP.loss (↑v) (shift h)
                  z) ∂ProbabilityTheory.gaussianReal 0 v
        else 0)
    t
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

### `DPTheory.HeterogeneousUserDP.degree` (`def`, L1144)

```lean
def DPTheory.HeterogeneousUserDP.degree :
{ι : Type} → [Fintype ι] → (ι → ℝ) → ℝ → ι → ℝ
:=
fun {ι} [Fintype ι] y r j => ∑ k, if |y j - y k| ≤ 2 * r then 1 else 0
```

### `DPTheory.HeterogeneousUserDP.avgDegree` (`def`, L1147)

```lean
def DPTheory.HeterogeneousUserDP.avgDegree :
{ι : Type} → [Fintype ι] → (ι → ℝ) → ℝ → ℝ
:=
fun {ι} [Fintype ι] y r => (∑ i, DPTheory.HeterogeneousUserDP.degree y r i) / ↑(Fintype.card ι)
```

### `DPTheory.HeterogeneousUserDP.anchorWeight` (`def`, L1185)

```lean
def DPTheory.HeterogeneousUserDP.anchorWeight :
{ι : Type} → [Fintype ι] → (ι → ℝ) → ℝ → ι → ℝ
:=
fun {ι} [Fintype ι] y r j =>
  min 1
    (max 0
      ((DPTheory.HeterogeneousUserDP.degree y r j - ↑(Fintype.card ι) / 2) /
        (↑(Fintype.card ι) / 4)))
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

### `DPTheory.HeterogeneousUserDP.population` (`def`, L1351)

```lean
def DPTheory.HeterogeneousUserDP.population :
ℝ → ℝ → ℝ
:=
fun t w => ((1 + t) / 2 * (w - 1) ^ 2 + (1 - t) / 2 * (w + 1) ^ 2) / 2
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

### `DPTheory.HeterogeneousUserDP.stoppedStep` (`def`, L1876)

```lean
def DPTheory.HeterogeneousUserDP.stoppedStep :
{d : ℕ} →
  {H : Type} →
    (H → DPTheory.HeterogeneousUserDP.Vec d) →
      (H → DPTheory.HeterogeneousUserDP.Vec d) →
        (H → DPTheory.HeterogeneousUserDP.Vec d → H) →
          NNReal → ℝ → H × ℝ → DPTheory.HeterogeneousUserDP.Vec d → H × ℝ
:=
fun {d} {H} q p step v A u z =>
  (step u.1 z,
    if A ≤ u.2 then u.2 else u.2 + DPTheory.HeterogeneousUserDP.increment v (q u.1) (p u.1) z)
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

### `DPTheory.HeterogeneousUserDP.moveNoise` (`def`, L2626)

```lean
def DPTheory.HeterogeneousUserDP.moveNoise :
{N : ℕ} → Option (Fin N) → DPTheory.HeterogeneousUserDP.Tape (Fin N)
:=
fun {N} i =>
  match i with
  | none => (-(1 / 256), 0)
  | some j => (0, fun k => if k = j then 1 / 256 else 0)
```

### `DPTheory.HeterogeneousUserDP.consPath` (`def`, L2715)

```lean
def DPTheory.HeterogeneousUserDP.consPath :
{d n : ℕ} →
  DPTheory.HeterogeneousUserDP.Vec d × DPTheory.HeterogeneousUserDP.Path d n →
    DPTheory.HeterogeneousUserDP.Path d (n + 1)
:=
fun {d n} u =>
  (MeasurableEquiv.piFinSuccAbove (fun x => DPTheory.HeterogeneousUserDP.Vec d) 0).symm u
```

### `DPTheory.HeterogeneousUserDP.safePrefix` (`def`, L2794)

```lean
def DPTheory.HeterogeneousUserDP.safePrefix :
{d n : ℕ} →
  (J : ℕ) →
    (DPTheory.HeterogeneousUserDP.Path d n → DPTheory.HeterogeneousUserDP.Vec (n * J)) →
      (DPTheory.HeterogeneousUserDP.Path d n → DPTheory.HeterogeneousUserDP.Vec (n * J)) →
        Set (DPTheory.HeterogeneousUserDP.Full d n (n * J))
:=
fun {d n} J R S =>
  {u |
    ∀ (t : Fin n) (j : Fin J),
      (↑t + 1) * J ≤ ↑u.2 →
        min (R u.1 (finProdFinEquiv (t, j))) (S u.1 (finProdFinEquiv (t, j))) < 1 / 64}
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

### `DPTheory.HeterogeneousUserDP.eu` (`def`, L3217)

```lean
def DPTheory.HeterogeneousUserDP.eu :
{d : ℕ} → DPTheory.HeterogeneousUserDP.Vec d → EuclideanSpace ℝ (Fin d)
:=
fun {d} x => WithLp.toLp 2 x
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

### `DPTheory.HeterogeneousUserDP.gdOutput` (`def`, L3843)

```lean
def DPTheory.HeterogeneousUserDP.gdOutput :
{d : ℕ} →
  (n J : ℕ) →
    (DPTheory.HeterogeneousUserDP.Vec d →
        DPTheory.HeterogeneousUserDP.Vec d → DPTheory.HeterogeneousUserDP.Vec d) →
      DPTheory.HeterogeneousUserDP.Vec d →
        DPTheory.HeterogeneousUserDP.Full d n (n * J) → DPTheory.HeterogeneousUserDP.Vec d
:=
fun {d} n J step h u =>
  if ↑u.2 = n * J then fun j => (∑ t, DPTheory.HeterogeneousUserDP.stateAt step h u.1 (↑t) j) / ↑n
  else h
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (175)

### `DPTheory.HeterogeneousUserDP.excess_anti` (`theorem`, L117)

```lean
theorem DPTheory.HeterogeneousUserDP.excess_anti :
∀ {ι : Type} [inst : Fintype ι] (a : ι → ℝ), Antitone (DPTheory.HeterogeneousUserDP.excess a)
```

### `DPTheory.HeterogeneousUserDP.waterLevel` (`theorem`, L120)

```lean
theorem DPTheory.HeterogeneousUserDP.waterLevel :
∀ {ι : Type} [inst : Fintype ι] {a : ι → ℝ} {L : ℝ} [Nonempty ι],
  (∀ (i : ι), 0 < a i) → 0 < L → ∃! s, 0 < s ∧ DPTheory.HeterogeneousUserDP.Root a L s
```

### `DPTheory.HeterogeneousUserDP.mass_pos` (`theorem`, L138)

```lean
theorem DPTheory.HeterogeneousUserDP.mass_pos :
∀ {ι : Type} [inst : Fintype ι] {a : ι → ℝ} {s : ℝ} [Nonempty ι],
  (∀ (i : ι), 0 < a i) → 0 < s → 0 < DPTheory.HeterogeneousUserDP.mass a s
```

### `DPTheory.HeterogeneousUserDP.energy` (`theorem`, L141)

```lean
theorem DPTheory.HeterogeneousUserDP.energy :
∀ {ι : Type} [inst : Fintype ι] {a : ι → ℝ} {L s : ℝ},
  DPTheory.HeterogeneousUserDP.Root a L s →
    DPTheory.HeterogeneousUserDP.mass a s =
      DPTheory.HeterogeneousUserDP.cost L (fun i => min (a i) s) s
```

### `DPTheory.HeterogeneousUserDP.attained` (`theorem`, L153)

```lean
theorem DPTheory.HeterogeneousUserDP.attained :
∀ {ι : Type} [inst : Fintype ι] {a : ι → ℝ} {L s : ℝ} [Nonempty ι],
  (∀ (i : ι), 0 < a i) →
    0 < s →
      DPTheory.HeterogeneousUserDP.Root a L s →
        DPTheory.HeterogeneousUserDP.Feasible a (DPTheory.HeterogeneousUserDP.scaled a s)
            (s / DPTheory.HeterogeneousUserDP.mass a s) ∧
          DPTheory.HeterogeneousUserDP.cost L (DPTheory.HeterogeneousUserDP.scaled a s)
              (s / DPTheory.HeterogeneousUserDP.mass a s) =
            1 / DPTheory.HeterogeneousUserDP.mass a s
```

### `DPTheory.HeterogeneousUserDP.supporting` (`theorem`, L166)

```lean
theorem DPTheory.HeterogeneousUserDP.supporting :
∀ {ι : Type} [inst : Fintype ι] {a : ι → ℝ} {L s : ℝ},
  DPTheory.HeterogeneousUserDP.Root a L s →
    ∀ {x : ι → ℝ} {b : ℝ},
      DPTheory.HeterogeneousUserDP.Feasible a x b → 1 ≤ ∑ i, min (a i) s * x i + L * s * b
```

### `DPTheory.HeterogeneousUserDP.primalGap` (`theorem`, L175)

```lean
theorem DPTheory.HeterogeneousUserDP.primalGap :
∀ {ι : Type} [inst : Fintype ι] {a : ι → ℝ} {L s : ℝ},
  0 ≤ DPTheory.HeterogeneousUserDP.mass a s →
    DPTheory.HeterogeneousUserDP.Root a L s →
      ∀ {x : ι → ℝ} {b : ℝ},
        DPTheory.HeterogeneousUserDP.Feasible a x b →
          DPTheory.HeterogeneousUserDP.cost L
              (fun i => DPTheory.HeterogeneousUserDP.mass a s * x i - min (a i) s)
              (DPTheory.HeterogeneousUserDP.mass a s * b - s) ≤
            DPTheory.HeterogeneousUserDP.mass a s ^ 2 * DPTheory.HeterogeneousUserDP.cost L x b -
              DPTheory.HeterogeneousUserDP.mass a s
```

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

### `DPTheory.HeterogeneousUserDP.dualBound` (`theorem`, L222)

```lean
theorem DPTheory.HeterogeneousUserDP.dualBound :
∀ {ι : Type} [inst : Fintype ι] {a : ι → ℝ} {L s : ℝ},
  0 < s →
    DPTheory.HeterogeneousUserDP.Root a L s →
      (∀ (i : ι), 0 ≤ a i) →
        ∀ (u : ι → ℝ),
          (∀ (i : ι), 0 ≤ u i) →
            ∑ i, u i = L →
              DPTheory.HeterogeneousUserDP.mass a s ≤ DPTheory.HeterogeneousUserDP.dual a u
```

### `DPTheory.HeterogeneousUserDP.dualAttained` (`theorem`, L240)

```lean
theorem DPTheory.HeterogeneousUserDP.dualAttained :
∀ {ι : Type} [inst : Fintype ι] {a : ι → ℝ} {L s : ℝ},
  0 < s →
    DPTheory.HeterogeneousUserDP.Root a L s →
      ∃ u,
        (∀ (i : ι), 0 ≤ u i) ∧
          ∑ i, u i = L ∧
            DPTheory.HeterogeneousUserDP.dual a u = DPTheory.HeterogeneousUserDP.mass a s
```

### `DPTheory.HeterogeneousUserDP.compareMass` (`theorem`, L254)

```lean
theorem DPTheory.HeterogeneousUserDP.compareMass :
∀ {ι : Type} [inst : Fintype ι] {a : ι → ℝ} {L s : ℝ} {b : ι → ℝ} {u K : ℝ},
  (∀ (i : ι), 0 ≤ a i) →
    0 < s →
      DPTheory.HeterogeneousUserDP.Root a L s →
        0 < u →
          DPTheory.HeterogeneousUserDP.Root b L u →
            (∀ (i : ι), a i ^ 2 ≤ K * b i ^ 2) →
              DPTheory.HeterogeneousUserDP.mass a s ≤ K * DPTheory.HeterogeneousUserDP.mass b u
```

### `DPTheory.HeterogeneousUserDP.tailRegularity` (`theorem`, L267)

```lean
theorem DPTheory.HeterogeneousUserDP.tailRegularity :
∀ {ι : Type} [inst : Fintype ι] {a : ι → ℝ} {L s : ℝ} [inst_1 : DecidableEq ι] (H : Finset ι),
  (∀ (i : ι), 0 ≤ a i) →
    ∀ {B K u : ℝ},
      1 ≤ K →
        (∀ i ∉ H, a i ^ 2 ≤ K * B ^ 2) →
          0 < s →
            DPTheory.HeterogeneousUserDP.Root (fun i => if i ∈ H then 0 else a i) L s →
              0 < u →
                DPTheory.HeterogeneousUserDP.Root (fun i => min (a i) B) L u →
                  DPTheory.HeterogeneousUserDP.mass (fun i => if i ∈ H then 0 else a i) s ≤
                    K * DPTheory.HeterogeneousUserDP.mass (fun i => min (a i) B) u
```

### `DPTheory.HeterogeneousUserDP.everyPartition` (`theorem`, L284)

```lean
theorem DPTheory.HeterogeneousUserDP.everyPartition :
∀ {ι : Type} [inst : Fintype ι] {a : ι → ℝ} {L s : ℝ} [Nonempty ι] [inst_2 : DecidableEq ι],
  (∀ (i : ι), 0 < a i) →
    0 < s →
      0 < L →
        DPTheory.HeterogeneousUserDP.Root a L s →
          ∀ (H : Finset ι),
            √(DPTheory.HeterogeneousUserDP.mass a s) ≤ √(∑ i ∈ Hᶜ, a i ^ 2) + (∑ i ∈ H, a i) / √L
```

### `DPTheory.HeterogeneousUserDP.chainOfAgree` (`theorem`, L322)

```lean
theorem DPTheory.HeterogeneousUserDP.chainOfAgree :
∀ {ι : Type} {m : ι → ℕ} {X : Type} (H : Finset ι) (x y : DPTheory.HeterogeneousUserDP.Data m X),
  (∀ i ∉ H, x i = y i) → DPTheory.AdjChain DPTheory.HeterogeneousUserDP.Replace H.card x y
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

### `DPTheory.HeterogeneousUserDP.rowNorm` (`theorem`, L381)

```lean
theorem DPTheory.HeterogeneousUserDP.rowNorm :
∀ {t : ℝ}, |t| ≤ 1 → ∀ (k : ℕ), ∑ x, DPTheory.HeterogeneousUserDP.row t x ^ 2 = 1
```

### `DPTheory.HeterogeneousUserDP.rowAffinity` (`theorem`, L392)

```lean
theorem DPTheory.HeterogeneousUserDP.rowAffinity :
∀ {t : ℝ},
  |t| ≤ 1 →
    ∀ (k : ℕ),
      1 - ↑k * t ^ 2 ≤
        ∑ x, DPTheory.HeterogeneousUserDP.row t x * DPTheory.HeterogeneousUserDP.row (-t) x
```

### `DPTheory.HeterogeneousUserDP.hellinger` (`theorem`, L412)

```lean
theorem DPTheory.HeterogeneousUserDP.hellinger :
∀ {α : Type} [inst : Fintype α] (p q f : α → ℝ),
  ∑ x, p x ^ 2 = 1 →
    ∑ x, q x ^ 2 = 1 →
      ∀ {r b : ℝ},
        0 ≤ r →
          0 ≤ b →
            (∀ (x : α), |f x| ≤ b) →
              1 - r ^ 2 ≤ ∑ x, p x * q x → |∑ x, p x ^ 2 * f x - ∑ x, q x ^ 2 * f x| ≤ 3 * r * b
```

### `DPTheory.HeterogeneousUserDP.ampNorm` (`theorem`, L444)

```lean
theorem DPTheory.HeterogeneousUserDP.ampNorm :
∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {t : ι → ℝ},
  (∀ (i : ι), |t i| ≤ 1) → ∀ (m : ι → ℕ), ∑ x, DPTheory.HeterogeneousUserDP.amplitude t x ^ 2 = 1
```

### `DPTheory.HeterogeneousUserDP.avgIgnore` (`theorem`, L450)

```lean
theorem DPTheory.HeterogeneousUserDP.avgIgnore :
∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {m : ι → ℕ} {u v : ι → ℝ} (i : ι),
  (∀ (j : ι), j ≠ i → u j = v j) →
    |u i| ≤ 1 →
      |v i| ≤ 1 →
        ∀ (f : DPTheory.HeterogeneousUserDP.Data m Bool → ℝ),
          (∀ (x y : DPTheory.HeterogeneousUserDP.Data m Bool),
              (∀ (j : ι), j ≠ i → x j = y j) → f x = f y) →
            DPTheory.HeterogeneousUserDP.avg u f = DPTheory.HeterogeneousUserDP.avg v f
```

### `DPTheory.HeterogeneousUserDP.affinity` (`theorem`, L479)

```lean
theorem DPTheory.HeterogeneousUserDP.affinity :
∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {m : ι → ℕ} {u v : ι → ℝ},
  (∀ (i : ι), |u i| ≤ 1) →
    (∀ (i : ι), v i = u i ∨ v i = -u i) →
      ∀ (d : ι → ℝ),
        (∀ (i : ι), 0 ≤ d i) →
          (∀ (i : ι), v i ≠ u i → ↑(m i) * u i ^ 2 ≤ d i) →
            1 - ∑ i, d i ≤
              ∑ x,
                DPTheory.HeterogeneousUserDP.amplitude u x *
                  DPTheory.HeterogeneousUserDP.amplitude v x
```

### `DPTheory.HeterogeneousUserDP.switchUser` (`theorem`, L511)

```lean
theorem DPTheory.HeterogeneousUserDP.switchUser :
∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {m : ι → ℕ} {u v : ι → ℝ} (i : ι),
  (∀ (j : ι), j ≠ i → u j = v j) →
    (∀ (j : ι), |u j| ≤ 1) →
      v i = -u i →
        ∀ (f : DPTheory.HeterogeneousUserDP.Data m Bool → ℝ) {b : ℝ},
          0 ≤ b →
            (∀ (x y : DPTheory.HeterogeneousUserDP.Data m Bool),
                DPTheory.HeterogeneousUserDP.Replace x y → |f x - f y| ≤ b) →
              |DPTheory.HeterogeneousUserDP.avg u f - DPTheory.HeterogeneousUserDP.avg v f| ≤
                3 * (√↑(m i) * |u i|) * b
```

### `DPTheory.HeterogeneousUserDP.hybrid` (`theorem`, L549)

```lean
theorem DPTheory.HeterogeneousUserDP.hybrid :
∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {m : ι → ℕ} (H : Finset ι) {t b : ℝ},
  |t| ≤ 1 →
    0 ≤ b →
      ∀ (f : DPTheory.HeterogeneousUserDP.Data m Bool → ℝ),
        (∀ (x y : DPTheory.HeterogeneousUserDP.Data m Bool),
            DPTheory.HeterogeneousUserDP.Replace x y → |f x - f y| ≤ b) →
          |DPTheory.HeterogeneousUserDP.avg (fun x => t) f -
                DPTheory.HeterogeneousUserDP.avg (DPTheory.HeterogeneousUserDP.signs H t) f| ≤
            3 * |t| * b * ∑ i ∈ H, √↑(m i)
```

### `DPTheory.HeterogeneousUserDP.testing` (`theorem`, L562)

```lean
theorem DPTheory.HeterogeneousUserDP.testing :
∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {m : ι → ℕ} (H : Finset ι) {t b : ℝ},
  |t| ≤ 1 →
    0 ≤ b →
      ∀ (f : DPTheory.HeterogeneousUserDP.Data m Bool → ℝ),
        (∀ (x y : DPTheory.HeterogeneousUserDP.Data m Bool),
            DPTheory.HeterogeneousUserDP.Replace x y → |f x - f y| ≤ b) →
          (∀ (x : DPTheory.HeterogeneousUserDP.Data m Bool), |f x| ≤ 1) →
            |DPTheory.HeterogeneousUserDP.avg (fun x => t) f -
                  DPTheory.HeterogeneousUserDP.avg (fun x => -t) f| ≤
              3 * |t| * (b * ∑ i ∈ H, √↑(m i) + √(∑ i ∈ Hᶜ, ↑(m i)))
```

### `DPTheory.HeterogeneousUserDP.partitionBound` (`theorem`, L586)

```lean
theorem DPTheory.HeterogeneousUserDP.partitionBound :
∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] (m : ι → ℕ) {L s : ℝ},
  0 < s →
    DPTheory.HeterogeneousUserDP.Root (DPTheory.HeterogeneousUserDP.roots m) L s →
      ∃ H,
        ∑ i ∈ Hᶜ, ↑(m i) ≤
            2 * DPTheory.HeterogeneousUserDP.mass (DPTheory.HeterogeneousUserDP.roots m) s ∧
          (∑ i ∈ H, √↑(m i)) ^ 2 ≤
            2 * L * DPTheory.HeterogeneousUserDP.mass (DPTheory.HeterogeneousUserDP.roots m) s
```

### `DPTheory.HeterogeneousUserDP.eventOscillation` (`theorem`, L624)

```lean
theorem DPTheory.HeterogeneousUserDP.eventOscillation :
∀ {ι : Type} {m : ι → ℕ} {ε δ : ℝ}
  {M : DPTheory.HeterogeneousUserDP.Data m Bool → MeasureTheory.Measure ℝ},
  DPTheory.ProbApproxDP M DPTheory.HeterogeneousUserDP.Replace ε δ →
    ∀ {E : Set ℝ},
      MeasurableSet E →
        ∀ (x y : DPTheory.HeterogeneousUserDP.Data m Bool),
          DPTheory.HeterogeneousUserDP.Replace x y →
            |(M x).real E - (M y).real E| ≤ Real.exp ε - 1 + δ
```

### `DPTheory.HeterogeneousUserDP.riskEvent` (`theorem`, L644)

```lean
theorem DPTheory.HeterogeneousUserDP.riskEvent :
∀ (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure μ] {E : Set ℝ},
  MeasurableSet E →
    ∀ {t : ℝ}, |t| ≤ 1 → (∀ y ∈ E, |t| ≤ |y - t|) → |t| * μ.real E ≤ ∫ (y : ℝ), min 1 |y - t| ∂μ
```

### `DPTheory.HeterogeneousUserDP.testingRisk` (`theorem`, L662)

```lean
theorem DPTheory.HeterogeneousUserDP.testingRisk :
∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {m : ι → ℕ} {ε δ : ℝ}
  {M : DPTheory.HeterogeneousUserDP.Data m Bool → MeasureTheory.Measure ℝ},
  DPTheory.ProbApproxDP M DPTheory.HeterogeneousUserDP.Replace ε δ →
    ∀ {t : ℝ},
      0 ≤ t →
        t ≤ 1 →
          t * (1 - DPTheory.HeterogeneousUserDP.testProb M t) ≤
              DPTheory.HeterogeneousUserDP.risk M t ∧
            t * DPTheory.HeterogeneousUserDP.testProb M (-t) ≤
              DPTheory.HeterogeneousUserDP.risk M (-t)
```

### `DPTheory.HeterogeneousUserDP.binaryLeCam` (`theorem`, L691)

```lean
theorem DPTheory.HeterogeneousUserDP.binaryLeCam :
∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {m : ι → ℕ} {ε δ : ℝ}
  {M : DPTheory.HeterogeneousUserDP.Data m Bool → MeasureTheory.Measure ℝ},
  DPTheory.ProbApproxDP M DPTheory.HeterogeneousUserDP.Replace ε δ →
    ∀ {t : ℝ},
      0 ≤ t →
        t ≤ 1 →
          |(DPTheory.HeterogeneousUserDP.avg (fun x => t) fun x => (M x).real (Set.Ici 0)) -
                  DPTheory.HeterogeneousUserDP.avg (fun x => -t) fun x => (M x).real (Set.Ici 0)| ≤
              1 / 2 →
            t / 4 ≤
              max (DPTheory.HeterogeneousUserDP.risk M t) (DPTheory.HeterogeneousUserDP.risk M (-t))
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

### `DPTheory.HeterogeneousUserDP.reducedPrivacy` (`theorem`, L748)

```lean
theorem DPTheory.HeterogeneousUserDP.reducedPrivacy :
∀ {ι : Type} [inst : DecidableEq ι] {m : ι → ℕ} {ε δ : ℝ}
  {M : DPTheory.HeterogeneousUserDP.Data m Bool → MeasureTheory.Measure ℝ},
  DPTheory.ProbApproxDP M DPTheory.HeterogeneousUserDP.Replace ε δ →
    ∀ (H : Finset ι),
      DPTheory.ProbApproxDP (DPTheory.HeterogeneousUserDP.reduced M H)
        DPTheory.HeterogeneousUserDP.Replace ε δ
```

### `DPTheory.HeterogeneousUserDP.marginal` (`theorem`, L760)

```lean
theorem DPTheory.HeterogeneousUserDP.marginal :
∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {m : ι → ℕ} (H : Finset ι) {t : ℝ},
  |t| ≤ 1 →
    ∀ (f : DPTheory.HeterogeneousUserDP.Data (DPTheory.HeterogeneousUserDP.tailM m H) Bool → ℝ),
      DPTheory.HeterogeneousUserDP.avg (fun x => t) f =
        DPTheory.HeterogeneousUserDP.avg (fun x => t) fun x => f fun i => x ↑i
```

### `DPTheory.HeterogeneousUserDP.transferTest` (`theorem`, L780)

```lean
theorem DPTheory.HeterogeneousUserDP.transferTest :
∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {m : ι → ℕ} {ε δ : ℝ}
  {M : DPTheory.HeterogeneousUserDP.Data m Bool → MeasureTheory.Measure ℝ},
  DPTheory.ProbApproxDP M DPTheory.HeterogeneousUserDP.Replace ε δ →
    ∀ (H : Finset ι) {t : ℝ},
      |t| ≤ 1 →
        ∀ (E : Set ℝ),
          MeasurableSet E →
            (DPTheory.HeterogeneousUserDP.avg (fun x => t) fun x =>
                (DPTheory.HeterogeneousUserDP.reduced M H x).real E) ≤
              (Real.exp (↑H.card * ε) *
                  DPTheory.HeterogeneousUserDP.avg (fun x => t) fun x => (M x).real E) +
                DPTheory.HeterogeneousUserDP.groupDelta H.card ε δ
```

### `DPTheory.HeterogeneousUserDP.testCompl` (`theorem`, L802)

```lean
theorem DPTheory.HeterogeneousUserDP.testCompl :
∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {m : ι → ℕ} {ε δ : ℝ}
  {M : DPTheory.HeterogeneousUserDP.Data m Bool → MeasureTheory.Measure ℝ},
  DPTheory.ProbApproxDP M DPTheory.HeterogeneousUserDP.Replace ε δ →
    ∀ {t : ℝ},
      |t| ≤ 1 →
        (DPTheory.HeterogeneousUserDP.avg (fun x => t) fun x => (M x).real (Set.Ici 0)ᶜ) =
          1 - DPTheory.HeterogeneousUserDP.testProb M t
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

### `DPTheory.HeterogeneousUserDP.sensitivity` (`theorem`, L845)

```lean
theorem DPTheory.HeterogeneousUserDP.sensitivity :
∀ {ι : Type} [inst : Fintype ι] {m : ι → ℕ} {w c r : ι → ℝ},
  (∀ (i : ι), 0 ≤ w i) →
    (∀ (i : ι), 0 ≤ r i) →
      ∀ {B : ℝ},
        (∀ (i : ι), w i * r i ≤ B) →
          ∀ (x y : DPTheory.HeterogeneousUserDP.Data m ℝ),
            DPTheory.HeterogeneousUserDP.Replace x y →
              |DPTheory.HeterogeneousUserDP.clipped w c r x -
                    DPTheory.HeterogeneousUserDP.clipped w c r y| ≤
                2 * B
```

### `DPTheory.HeterogeneousUserDP.refinementPrivacy` (`theorem`, L861)

```lean
theorem DPTheory.HeterogeneousUserDP.refinementPrivacy :
∀ {ι : Type} [inst : Fintype ι] {m : ι → ℕ} {w c r : ι → ℝ},
  (∀ (i : ι), 0 ≤ w i) →
    (∀ (i : ι), 0 ≤ r i) →
      ∀ {B ρ : ℝ},
        0 ≤ B →
          (∀ (i : ι), w i * r i ≤ B) →
            0 < ρ →
              ∀ {v : NNReal},
                v ≠ 0 →
                  (2 * B) ^ 2 / (2 * ρ) ≤ ↑v →
                    DPTheory.ProbZCDP
                      (DPTheory.gaussianMech (DPTheory.HeterogeneousUserDP.clipped w c r) v)
                      DPTheory.HeterogeneousUserDP.Replace ρ
```

### `DPTheory.HeterogeneousUserDP.waterPrivacy` (`theorem`, L873)

```lean
theorem DPTheory.HeterogeneousUserDP.waterPrivacy :
∀ {ι : Type} [inst : Fintype ι] {m : ι → ℕ} [Nonempty ι],
  (∀ (i : ι), 0 < m i) →
    ∀ {s C : ℝ},
      0 < s →
        0 < C →
          ∀ (c : ι → ℝ) {v : NNReal},
            v ≠ 0 →
              DPTheory.ProbZCDP (DPTheory.HeterogeneousUserDP.estimate m s C c v)
                DPTheory.HeterogeneousUserDP.Replace
                ((2 *
                      (s /
                          DPTheory.HeterogeneousUserDP.mass (DPTheory.HeterogeneousUserDP.roots m)
                            s *
                        C)) ^
                    2 /
                  (2 * ↑v))
```

### `DPTheory.HeterogeneousUserDP.gaussianMSE` (`theorem`, L893)

```lean
theorem DPTheory.HeterogeneousUserDP.gaussianMSE :
∀ (q μ : ℝ) (v : NNReal),
  ∫ (y : ℝ), (y - μ) ^ 2 ∂ProbabilityTheory.gaussianReal q v = (q - μ) ^ 2 + ↑v
```

### `DPTheory.HeterogeneousUserDP.oneStepMGF` (`theorem`, L916)

```lean
theorem DPTheory.HeterogeneousUserDP.oneStepMGF :
∀ {v : NNReal},
  0 < ↑v →
    ∀ {d D l : ℝ},
      |d| ≤ D →
        0 < l →
          ∀ (a : ℝ),
            ∫⁻ (z : ℝ),
                ENNReal.ofReal
                  (Real.exp
                    (a +
                      l *
                        DPTheory.HeterogeneousUserDP.loss (↑v) d
                          z)) ∂ProbabilityTheory.gaussianReal 0 v ≤
              ENNReal.ofReal (Real.exp (a + DPTheory.HeterogeneousUserDP.charge (↑v) D l))
```

### `DPTheory.HeterogeneousUserDP.stoppedVille` (`theorem`, L949)

```lean
theorem DPTheory.HeterogeneousUserDP.stoppedVille :
∀ {v : NNReal},
  0 < ↑v →
    ∀ (D A : ℝ) (shift : List ℝ → ℝ) {l : ℝ},
      0 < l →
        ∀ (T : ℕ) (h : List ℝ) (y : ℝ),
          DPTheory.HeterogeneousUserDP.crossing v D A shift T h y ≤
            ENNReal.ofReal
              (Real.exp (l * (y - A) + ↑T * DPTheory.HeterogeneousUserDP.charge (↑v) D l))
```

### `DPTheory.HeterogeneousUserDP.unsafeNoise` (`theorem`, L981)

```lean
theorem DPTheory.HeterogeneousUserDP.unsafeNoise :
∀ {q ξ ν : ℝ}, 1 / 64 ≤ q → q + ξ < 1 / 128 + ν → 1 / 256 < ν ∨ 1 / 256 < -ξ
```

### `DPTheory.HeterogeneousUserDP.calibratedVille` (`theorem`, L986)

```lean
theorem DPTheory.HeterogeneousUserDP.calibratedVille :
∀ {v : NNReal},
  0 < ↑v →
    ∀ (D : ℝ) (T : ℕ) (shift : List ℝ → ℝ) {ε δ : ℝ},
      0 < ε →
        ε ≤ 1 →
          0 < δ →
            δ ≤ 1 / 4 →
              ↑T * D ^ 2 / (2 * ↑v) = ε ^ 2 / (32 * Real.log (2 / δ)) →
                DPTheory.HeterogeneousUserDP.crossing v D (3 / 4 * ε) shift T [] 0 ≤
                  ENNReal.ofReal (δ / 2)
```

### `DPTheory.HeterogeneousUserDP.measurableTag` (`theorem`, L1022)

```lean
theorem DPTheory.HeterogeneousUserDP.measurableTag :
∀ {ι : Type} [Fintype ι] (q : ι → ℝ) (miss hit : Finset ι),
  MeasurableSet (DPTheory.HeterogeneousUserDP.tagSet q miss hit)
```

### `DPTheory.HeterogeneousUserDP.svtRatio` (`theorem`, L1039)

```lean
theorem DPTheory.HeterogeneousUserDP.svtRatio :
∀ {ι : Type} [inst : Fintype ι] [DecidableEq ι] {q q' : ι → ℝ} (miss hit : Finset ι),
  Disjoint miss hit →
    hit.card ≤ 1 →
      ∀ {ε Δ : ℝ},
        0 ≤ ε →
          0 < Δ →
            (∀ (i : ι), |q i - q' i| ≤ Δ) →
              DPTheory.HeterogeneousUserDP.tagMass ε Δ q miss hit ≤
                ENNReal.ofReal (Real.exp (ε / 4)) *
                  DPTheory.HeterogeneousUserDP.tagMass ε Δ q' miss hit
```

### `DPTheory.HeterogeneousUserDP.transcriptFactor` (`theorem`, L1095)

```lean
theorem DPTheory.HeterogeneousUserDP.transcriptFactor :
∀ {Ω U : Type} [inst : MeasurableSpace Ω] [inst_1 : MeasurableSpace U] (μ : MeasureTheory.Measure Ω)
  (ν : MeasureTheory.Measure U) [MeasureTheory.IsProbabilityMeasure ν] {p : Ω → ENNReal},
  Measurable p →
    ∀ {tag : Set (Ω × U)},
      MeasurableSet tag →
        MeasureTheory.Measure.map Prod.fst (((μ.withDensity p).prod ν).restrict tag) =
          μ.withDensity (p * DPTheory.HeterogeneousUserDP.tagProb ν tag)
```

### `DPTheory.HeterogeneousUserDP.threeWay` (`theorem`, L1118)

```lean
theorem DPTheory.HeterogeneousUserDP.threeWay :
∀ {Ω : Type} [inst : MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) {p q : Ω → ENNReal},
  Measurable q →
    ∀ {safe good : Set Ω},
      MeasurableSet safe →
        MeasurableSet good →
          ∀ {ε δ₁ δ₂ : ℝ},
            0 ≤ δ₁ →
              0 ≤ δ₂ →
                (μ.withDensity p) safeᶜ ≤ ENNReal.ofReal δ₁ →
                  (μ.withDensity p) (safe \ good) ≤ ENNReal.ofReal δ₂ →
                    (∀ x ∈ safe ∩ good, p x ≤ ENNReal.ofReal (Real.exp ε) * q x) →
                      DPTheory.EpsDeltaClose (μ.withDensity p) (μ.withDensity q) ε (δ₁ + δ₂)
```

### `DPTheory.HeterogeneousUserDP.degreeSensitivity` (`theorem`, L1149)

```lean
theorem DPTheory.HeterogeneousUserDP.degreeSensitivity :
∀ {ι : Type} [inst : Fintype ι] (x y : ι → ℝ) (r : ℝ) (k : ι),
  (∀ (i : ι), i ≠ k → x i = y i) →
    |DPTheory.HeterogeneousUserDP.avgDegree x r - DPTheory.HeterogeneousUserDP.avgDegree y r| ≤
      2 - 2 / ↑(Fintype.card ι)
```

### `DPTheory.HeterogeneousUserDP.zeroAnchor` (`theorem`, L1190)

```lean
theorem DPTheory.HeterogeneousUserDP.zeroAnchor :
∀ (k : ℕ) {r : ℝ},
  0 ≤ r →
    r < 1 →
      (∀ (i : Bool × Fin k),
          DPTheory.HeterogeneousUserDP.degree DPTheory.HeterogeneousUserDP.splitGrad r i = ↑k) ∧
        ∑ i, DPTheory.HeterogeneousUserDP.anchorWeight DPTheory.HeterogeneousUserDP.splitGrad r i =
          0
```

### `DPTheory.HeterogeneousUserDP.falsePass` (`theorem`, L1203)

```lean
theorem DPTheory.HeterogeneousUserDP.falsePass :
∀ q ≤ 1, ∀ (ν ξ : ℝ), 0 < ν → ξ < -1 → q + ξ < 1 / 128 + ν
```

### `DPTheory.HeterogeneousUserDP.atomNorm` (`theorem`, L1214)

```lean
theorem DPTheory.HeterogeneousUserDP.atomNorm :
∀ {t : ℝ},
  |t| ≤ 1 →
    ∑ b, DPTheory.HeterogeneousUserDP.atom t b ^ 2 = 1 ∧
      ∑ b,
            DPTheory.HeterogeneousUserDP.atom t b ^ 2 *
              (DPTheory.HeterogeneousUserDP.signValue b - t) =
          0 ∧
        ∑ b,
            DPTheory.HeterogeneousUserDP.atom t b ^ 2 *
              (DPTheory.HeterogeneousUserDP.signValue b - t) ^ 2 =
          1 - t ^ 2
```

### `DPTheory.HeterogeneousUserDP.factorMoment` (`theorem`, L1227)

```lean
theorem DPTheory.HeterogeneousUserDP.factorMoment :
∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] (t : ℝ) (f : ι → Bool → ℝ),
  ∑ x, DPTheory.HeterogeneousUserDP.prob t x * ∏ i, f i (x i) =
    ∏ i, ∑ b, DPTheory.HeterogeneousUserDP.atom t b ^ 2 * f i b
```

### `DPTheory.HeterogeneousUserDP.signCovariance` (`theorem`, L1233)

```lean
theorem DPTheory.HeterogeneousUserDP.signCovariance :
∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {t : ℝ},
  |t| ≤ 1 →
    ∀ (i j : ι),
      ∑ x,
          DPTheory.HeterogeneousUserDP.prob t x *
            ((DPTheory.HeterogeneousUserDP.signValue (x i) - t) *
              (DPTheory.HeterogeneousUserDP.signValue (x j) - t)) =
        if i = j then 1 - t ^ 2 else 0
```

### `DPTheory.HeterogeneousUserDP.weightedVariance` (`theorem`, L1251)

```lean
theorem DPTheory.HeterogeneousUserDP.weightedVariance :
∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {t : ℝ},
  |t| ≤ 1 →
    ∀ (w : ι → ℝ),
      ∑ x,
          DPTheory.HeterogeneousUserDP.prob t x *
            (∑ i, w i * (DPTheory.HeterogeneousUserDP.signValue (x i) - t)) ^ 2 =
        (∑ i, w i ^ 2) * (1 - t ^ 2)
```

### `DPTheory.HeterogeneousUserDP.sampleNorm` (`theorem`, L1278)

```lean
theorem DPTheory.HeterogeneousUserDP.sampleNorm :
∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {t : ℝ},
  |t| ≤ 1 → ∀ (m : ι → ℕ), ∑ x, DPTheory.HeterogeneousUserDP.prob t x = 1
```

### `DPTheory.HeterogeneousUserDP.sampleMeanBound` (`theorem`, L1287)

```lean
theorem DPTheory.HeterogeneousUserDP.sampleMeanBound :
∀ {ι : Type} {m : ι → ℕ},
  (∀ (i : ι), 0 < m i) →
    ∀ (x : DPTheory.HeterogeneousUserDP.Sample m) (i : ι),
      |DPTheory.HeterogeneousUserDP.localMean (DPTheory.HeterogeneousUserDP.dataOf x) i| ≤ 1
```

### `DPTheory.HeterogeneousUserDP.rawQuery` (`theorem`, L1296)

```lean
theorem DPTheory.HeterogeneousUserDP.rawQuery :
∀ {ι : Type} [inst : Fintype ι] {m : ι → ℕ},
  (∀ (i : ι), 0 < m i) →
    ∀ {C : ℝ},
      (∀ (i : ι), DPTheory.HeterogeneousUserDP.roots m i ≤ C) →
        ∀ (w : ι → ℝ),
          ∑ i, w i = 1 →
            ∀ (t : ℝ) (x : DPTheory.HeterogeneousUserDP.Sample m),
              DPTheory.HeterogeneousUserDP.clipped w (fun x => 0)
                    (fun i => C / DPTheory.HeterogeneousUserDP.roots m i)
                    (DPTheory.HeterogeneousUserDP.dataOf x) -
                  t =
                ∑ j, w j.fst / ↑(m j.fst) * (DPTheory.HeterogeneousUserDP.signValue (x j) - t)
```

### `DPTheory.HeterogeneousUserDP.profileUpper` (`theorem`, L1314)

```lean
theorem DPTheory.HeterogeneousUserDP.profileUpper :
∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {m : ι → ℕ} [Nonempty ι],
  (∀ (i : ι), 0 < m i) →
    ∀ {s C L t : ℝ},
      (∀ (i : ι), DPTheory.HeterogeneousUserDP.roots m i ≤ C) →
        0 < s →
          DPTheory.HeterogeneousUserDP.Root (DPTheory.HeterogeneousUserDP.roots m) L s →
            |t| ≤ 1 →
              ∀ {v : NNReal},
                ↑v =
                    L *
                      (s /
                          DPTheory.HeterogeneousUserDP.mass (DPTheory.HeterogeneousUserDP.roots m)
                            s) ^
                        2 →
                  DPTheory.HeterogeneousUserDP.mse
                      (DPTheory.HeterogeneousUserDP.estimate m s C (fun x => 0) v) t ≤
                    1 / DPTheory.HeterogeneousUserDP.mass (DPTheory.HeterogeneousUserDP.roots m) s
```

### `DPTheory.HeterogeneousUserDP.binaryFisher` (`theorem`, L1340)

```lean
theorem DPTheory.HeterogeneousUserDP.binaryFisher :
∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] (m : ι → ℕ) {t : ℝ},
  |t| < 1 →
    ∑ x,
        DPTheory.HeterogeneousUserDP.prob t x *
          (∑ i, 1 / (1 - t ^ 2) * (DPTheory.HeterogeneousUserDP.signValue (x i) - t)) ^ 2 =
      (∑ i, ↑(m i)) / (1 - t ^ 2)
```

### `DPTheory.HeterogeneousUserDP.quadraticExcess` (`theorem`, L1355)

```lean
theorem DPTheory.HeterogeneousUserDP.quadraticExcess :
∀ (t w : ℝ),
  DPTheory.HeterogeneousUserDP.population t w - DPTheory.HeterogeneousUserDP.population t t =
    (w - t) ^ 2 / 2
```

### `DPTheory.HeterogeneousUserDP.quadraticSCO` (`theorem`, L1358)

```lean
theorem DPTheory.HeterogeneousUserDP.quadraticSCO :
∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {m : ι → ℕ} [Nonempty ι],
  (∀ (i : ι), 0 < m i) →
    ∀ {s C L t : ℝ},
      (∀ (i : ι), DPTheory.HeterogeneousUserDP.roots m i ≤ C) →
        0 < s →
          DPTheory.HeterogeneousUserDP.Root (DPTheory.HeterogeneousUserDP.roots m) L s →
            |t| ≤ 1 →
              ∀ {v : NNReal},
                ↑v =
                    L *
                      (s /
                          DPTheory.HeterogeneousUserDP.mass (DPTheory.HeterogeneousUserDP.roots m)
                            s) ^
                        2 →
                  ∑ x,
                      DPTheory.HeterogeneousUserDP.prob t x *
                        ∫ (w : ℝ),
                          DPTheory.HeterogeneousUserDP.population t w -
                            DPTheory.HeterogeneousUserDP.population t
                              t ∂DPTheory.HeterogeneousUserDP.estimate m s C (fun x => 0) v
                            (DPTheory.HeterogeneousUserDP.dataOf x) ≤
                    1 / DPTheory.HeterogeneousUserDP.mass (DPTheory.HeterogeneousUserDP.roots m) s /
                      2
```

### `DPTheory.HeterogeneousUserDP.demoRoots` (`theorem`, L1375)

```lean
theorem DPTheory.HeterogeneousUserDP.demoRoots :
DPTheory.HeterogeneousUserDP.roots DPTheory.HeterogeneousUserDP.demo =
  DPTheory.HeterogeneousUserDP.sizes
```

### `DPTheory.HeterogeneousUserDP.demoLevel` (`theorem`, L1379)

```lean
theorem DPTheory.HeterogeneousUserDP.demoLevel :
DPTheory.HeterogeneousUserDP.Root DPTheory.HeterogeneousUserDP.sizes 2 (3 / 2) ∧
  DPTheory.HeterogeneousUserDP.mass DPTheory.HeterogeneousUserDP.sizes (3 / 2) = 10
```

### `DPTheory.HeterogeneousUserDP.demoOptimal` (`theorem`, L1382)

```lean
theorem DPTheory.HeterogeneousUserDP.demoOptimal :
DPTheory.HeterogeneousUserDP.Feasible DPTheory.HeterogeneousUserDP.sizes
    (DPTheory.HeterogeneousUserDP.scaled DPTheory.HeterogeneousUserDP.sizes (3 / 2)) (3 / 20) ∧
  DPTheory.HeterogeneousUserDP.cost 2
      (DPTheory.HeterogeneousUserDP.scaled DPTheory.HeterogeneousUserDP.sizes (3 / 2)) (3 / 20) =
    1 / 10
```

### `DPTheory.HeterogeneousUserDP.strictUniformGap` (`theorem`, L1390)

```lean
theorem DPTheory.HeterogeneousUserDP.strictUniformGap :
∀ (u z b : ℝ),
  1 ≤ u →
    ∀ (x : Fin 3 → ℝ),
      DPTheory.HeterogeneousUserDP.Feasible DPTheory.HeterogeneousUserDP.sizes x b →
        (∀ (i : Fin 3),
            DPTheory.HeterogeneousUserDP.sizes i * x i * z =
              min (DPTheory.HeterogeneousUserDP.sizes i ^ 2) u) →
          1 / 10 < DPTheory.HeterogeneousUserDP.cost 2 x b
```

### `DPTheory.HeterogeneousUserDP.demoLower` (`theorem`, L1408)

```lean
theorem DPTheory.HeterogeneousUserDP.demoLower :
∀
  {M :
    DPTheory.HeterogeneousUserDP.Data DPTheory.HeterogeneousUserDP.demo Bool →
      MeasureTheory.Measure ℝ},
  DPTheory.ProbApproxDP M DPTheory.HeterogeneousUserDP.Replace (Real.log (3 / 2)) 0 →
    ∃ t,
      0 ≤ t ∧
        t ≤ 1 ∧
          1 / (48 * max 1 √20) ≤
            max (DPTheory.HeterogeneousUserDP.risk M t) (DPTheory.HeterogeneousUserDP.risk M (-t))
```

### `DPTheory.HeterogeneousUserDP.demoResponds` (`theorem`, L1436)

```lean
theorem DPTheory.HeterogeneousUserDP.demoResponds :
(DPTheory.HeterogeneousUserDP.demoMechanism fun x x_1 => 1) ≠
  DPTheory.HeterogeneousUserDP.demoMechanism fun x x_1 => -1
```

### `DPTheory.HeterogeneousUserDP.constantRisk` (`theorem`, L1477)

```lean
theorem DPTheory.HeterogeneousUserDP.constantRisk :
∀ (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure μ],
  1 / 2 ≤
    max (DPTheory.HeterogeneousUserDP.risk (fun x => μ) 1)
      (DPTheory.HeterogeneousUserDP.risk (fun x => μ) (-1))
```

### `DPTheory.HeterogeneousUserDP.ballClip_bound` (`theorem`, L1513)

```lean
theorem DPTheory.HeterogeneousUserDP.ballClip_bound :
∀ {d : ℕ} (c : DPTheory.HeterogeneousUserDP.Vec d) (r : ℝ) (x : DPTheory.HeterogeneousUserDP.Vec d),
  DPTheory.HeterogeneousUserDP.sqDist (DPTheory.HeterogeneousUserDP.ballClip c r x) c ≤ r ^ 2
```

### `DPTheory.HeterogeneousUserDP.vecSensitivity` (`theorem`, L1530)

```lean
theorem DPTheory.HeterogeneousUserDP.vecSensitivity :
∀ {ι : Type} [inst : Fintype ι] {d : ℕ} {m : ι → ℕ} {w r : ι → ℝ}
  (c : ι → DPTheory.HeterogeneousUserDP.Vec d) {B : ℝ},
  (∀ (i : ι), (w i * r i) ^ 2 ≤ B ^ 2) →
    ∀ (x y : DPTheory.HeterogeneousUserDP.Data m (DPTheory.HeterogeneousUserDP.Vec d)),
      DPTheory.HeterogeneousUserDP.Replace x y →
        DPTheory.HeterogeneousUserDP.sqDist (DPTheory.HeterogeneousUserDP.vecQuery w r c x)
            (DPTheory.HeterogeneousUserDP.vecQuery w r c y) ≤
          (2 * B) ^ 2
```

### `DPTheory.HeterogeneousUserDP.vecWaterPrivacy` (`theorem`, L1561)

```lean
theorem DPTheory.HeterogeneousUserDP.vecWaterPrivacy :
∀ {ι : Type} [inst : Fintype ι] {d : ℕ} {m : ι → ℕ} [Nonempty ι],
  (∀ (i : ι), 0 < m i) →
    ∀ {s C : ℝ},
      0 < s →
        0 < C →
          ∀ (c : ι → DPTheory.HeterogeneousUserDP.Vec d) {v : NNReal},
            v ≠ 0 →
              DPTheory.ProbZCDP (DPTheory.HeterogeneousUserDP.vecEstimate m s C c v)
                DPTheory.HeterogeneousUserDP.Replace
                ((2 *
                      (s /
                          DPTheory.HeterogeneousUserDP.mass (DPTheory.HeterogeneousUserDP.roots m)
                            s *
                        C)) ^
                    2 /
                  (2 * ↑v))
```

### `DPTheory.HeterogeneousUserDP.columnMoment` (`theorem`, L1579)

```lean
theorem DPTheory.HeterogeneousUserDP.columnMoment :
∀ {d : ℕ} {A : Type} [inst : Fintype A] (p : Fin d → A → ℝ),
  (∀ (j : Fin d), ∑ a, p j a = 1) →
    ∀ (j : Fin d) (f : A → ℝ), ∑ x, (∏ k, p k (x k)) * f (x j) = ∑ a, p j a * f a
```

### `DPTheory.HeterogeneousUserDP.vecFisher` (`theorem`, L1598)

```lean
theorem DPTheory.HeterogeneousUserDP.vecFisher :
∀ {ι : Type} [inst : Fintype ι] {d : ℕ} [inst_1 : DecidableEq ι] (m : ι → ℕ)
  {t : DPTheory.HeterogeneousUserDP.Vec d},
  (∀ (j : Fin d), |t j| < 1) →
    ∑ x,
        (∏ k, DPTheory.HeterogeneousUserDP.prob (t k) (x k)) *
          ∑ j,
            (∑ i, 1 / (1 - t j ^ 2) * (DPTheory.HeterogeneousUserDP.signValue (x j i) - t j)) ^ 2 =
      ∑ j, (∑ i, ↑(m i)) / (1 - t j ^ 2)
```

### `DPTheory.HeterogeneousUserDP.vecProfileUpper` (`theorem`, L1616)

```lean
theorem DPTheory.HeterogeneousUserDP.vecProfileUpper :
∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {d : ℕ} {m : ι → ℕ} [Nonempty ι],
  (∀ (i : ι), 0 < m i) →
    ∀ {s C L : ℝ} {t : DPTheory.HeterogeneousUserDP.Vec d},
      (∀ (i : ι), DPTheory.HeterogeneousUserDP.roots m i ≤ C) →
        (∀ (i : ι), ↑d ≤ (C / DPTheory.HeterogeneousUserDP.roots m i) ^ 2) →
          0 < s →
            DPTheory.HeterogeneousUserDP.Root (DPTheory.HeterogeneousUserDP.roots m) L s →
              (∀ (j : Fin d), |t j| ≤ 1) →
                ∀ {v : NNReal},
                  ↑v =
                      L *
                        (s /
                            DPTheory.HeterogeneousUserDP.mass (DPTheory.HeterogeneousUserDP.roots m)
                              s) ^
                          2 →
                    DPTheory.HeterogeneousUserDP.vecMSE
                        (DPTheory.HeterogeneousUserDP.vecEstimate m s C (fun x => 0) v) t ≤
                      ↑d /
                        DPTheory.HeterogeneousUserDP.mass (DPTheory.HeterogeneousUserDP.roots m) s
```

### `DPTheory.HeterogeneousUserDP.columnPrivacy` (`theorem`, L1663)

```lean
theorem DPTheory.HeterogeneousUserDP.columnPrivacy :
∀ {ι : Type} {d : ℕ} {m : ι → ℕ}
  {M :
    DPTheory.HeterogeneousUserDP.Data m (DPTheory.HeterogeneousUserDP.Vec d) →
      MeasureTheory.Measure (DPTheory.HeterogeneousUserDP.Vec d)}
  {ε δ : ℝ},
  DPTheory.ProbApproxDP M DPTheory.HeterogeneousUserDP.Replace ε δ →
    ∀ (j : Fin d) (z : DPTheory.HeterogeneousUserDP.Data m (DPTheory.HeterogeneousUserDP.Vec d)),
      DPTheory.ProbApproxDP (DPTheory.HeterogeneousUserDP.columnKernel M j z)
        DPTheory.HeterogeneousUserDP.Replace ε δ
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

### `DPTheory.HeterogeneousUserDP.expo_add` (`theorem`, L1753)

```lean
theorem DPTheory.HeterogeneousUserDP.expo_add :
∀ (x y : ℝ),
  DPTheory.HeterogeneousUserDP.expo (x + y) =
    DPTheory.HeterogeneousUserDP.expo x * DPTheory.HeterogeneousUserDP.expo y
```

### `DPTheory.HeterogeneousUserDP.expo_mono` (`theorem`, L1756)

```lean
theorem DPTheory.HeterogeneousUserDP.expo_mono :
∀ {x y : ℝ}, x ≤ y → DPTheory.HeterogeneousUserDP.expo x ≤ DPTheory.HeterogeneousUserDP.expo y
```

### `DPTheory.HeterogeneousUserDP.gPDF_norm` (`theorem`, L1761)

```lean
theorem DPTheory.HeterogeneousUserDP.gPDF_norm :
∀ {d : ℕ} {v : NNReal},
  v ≠ 0 →
    ∀ (a : DPTheory.HeterogeneousUserDP.Vec d),
      ∫⁻ (z : DPTheory.HeterogeneousUserDP.Vec d), DPTheory.HeterogeneousUserDP.gPDF v a z = 1
```

### `DPTheory.HeterogeneousUserDP.measurablePath` (`theorem`, L1777)

```lean
theorem DPTheory.HeterogeneousUserDP.measurablePath :
∀ {d : ℕ} {H : Type} [inst : MeasurableSpace H] {v : NNReal}
  {q : H → DPTheory.HeterogeneousUserDP.Vec d} {step : H → DPTheory.HeterogeneousUserDP.Vec d → H},
  Measurable q →
    Measurable (Function.uncurry step) →
      ∀ (n : ℕ), Measurable (Function.uncurry (DPTheory.HeterogeneousUserDP.pathPDF v q step n))
```

### `DPTheory.HeterogeneousUserDP.splitPath` (`theorem`, L1790)

```lean
theorem DPTheory.HeterogeneousUserDP.splitPath :
∀ {d n : ℕ} {f : DPTheory.HeterogeneousUserDP.Path d (n + 1) → ENNReal},
  Measurable f →
    ∫⁻ (z : DPTheory.HeterogeneousUserDP.Path d (n + 1)), f z =
      ∫⁻ (a : DPTheory.HeterogeneousUserDP.Vec d) (z : DPTheory.HeterogeneousUserDP.Path d n),
        f
          ((MeasurableEquiv.piFinSuccAbove (fun x => DPTheory.HeterogeneousUserDP.Vec d) 0).symm
            (a, z))
```

### `DPTheory.HeterogeneousUserDP.pathNorm` (`theorem`, L1800)

```lean
theorem DPTheory.HeterogeneousUserDP.pathNorm :
∀ {d : ℕ} {H : Type} [inst : MeasurableSpace H] {v : NNReal}
  {q : H → DPTheory.HeterogeneousUserDP.Vec d} {step : H → DPTheory.HeterogeneousUserDP.Vec d → H},
  v ≠ 0 →
    Measurable q →
      Measurable (Function.uncurry step) →
        ∀ (n : ℕ) (h : H),
          ∫⁻ (z : DPTheory.HeterogeneousUserDP.Path d n),
              DPTheory.HeterogeneousUserDP.pathPDF v q step n h z =
            1
```

### `DPTheory.HeterogeneousUserDP.gPDF_form` (`theorem`, L1832)

```lean
theorem DPTheory.HeterogeneousUserDP.gPDF_form :
∀ {d : ℕ} (v : NNReal) (a z : DPTheory.HeterogeneousUserDP.Vec d),
  DPTheory.HeterogeneousUserDP.gPDF v a z =
    ENNReal.ofReal (√(2 * Real.pi * ↑v))⁻¹ ^ d *
      DPTheory.HeterogeneousUserDP.expo (-DPTheory.HeterogeneousUserDP.sqDist z a / (2 * ↑v))
```

### `DPTheory.HeterogeneousUserDP.shiftPDF` (`theorem`, L1852)

```lean
theorem DPTheory.HeterogeneousUserDP.shiftPDF :
∀ {d : ℕ} (v : NNReal) (a b z : DPTheory.HeterogeneousUserDP.Vec d),
  DPTheory.HeterogeneousUserDP.gPDF v a z =
    DPTheory.HeterogeneousUserDP.expo (DPTheory.HeterogeneousUserDP.increment v a b z) *
      DPTheory.HeterogeneousUserDP.gPDF v b z
```

### `DPTheory.HeterogeneousUserDP.tiltPDF` (`theorem`, L1859)

```lean
theorem DPTheory.HeterogeneousUserDP.tiltPDF :
∀ {d : ℕ} (v : NNReal) (a b z : DPTheory.HeterogeneousUserDP.Vec d) (l : ℝ),
  DPTheory.HeterogeneousUserDP.gPDF v a z *
      DPTheory.HeterogeneousUserDP.expo (l * DPTheory.HeterogeneousUserDP.increment v a b z) =
    DPTheory.HeterogeneousUserDP.expo
        (l * (l + 1) * DPTheory.HeterogeneousUserDP.sqDist a b / (2 * ↑v)) *
      DPTheory.HeterogeneousUserDP.gPDF v (DPTheory.HeterogeneousUserDP.tilt a b l) z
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

### `DPTheory.HeterogeneousUserDP.crossingDensity` (`theorem`, L1905)

```lean
theorem DPTheory.HeterogeneousUserDP.crossingDensity :
∀ {d : ℕ} {H : Type} {v : NNReal} {q p : H → DPTheory.HeterogeneousUserDP.Vec d}
  {step : H → DPTheory.HeterogeneousUserDP.Vec d → H} {A D l : ℝ},
  0 < l →
    (∀ (h : H), DPTheory.HeterogeneousUserDP.sqDist (q h) (p h) ≤ D ^ 2) →
      ∀ (n : ℕ) (h : H) (y : ℝ) (z : DPTheory.HeterogeneousUserDP.Path d n),
        DPTheory.HeterogeneousUserDP.crosses q p step v A n h y z →
          DPTheory.HeterogeneousUserDP.pathPDF v q step n h z ≤
            DPTheory.HeterogeneousUserDP.expo
                (l * (y - A) + ↑n * DPTheory.HeterogeneousUserDP.charge (↑v) D l) *
              DPTheory.HeterogeneousUserDP.pathPDF v
                (DPTheory.HeterogeneousUserDP.tiltedQuery q p A l)
                (DPTheory.HeterogeneousUserDP.stoppedStep q p step v A) n (h, y) z
```

### `DPTheory.HeterogeneousUserDP.haltPartition` (`theorem`, L1962)

```lean
theorem DPTheory.HeterogeneousUserDP.haltPartition :
∀ {N : ℕ} (q : Fin N → ℝ) (z : DPTheory.HeterogeneousUserDP.Tape (Fin N)),
  ∑ k,
      (DPTheory.HeterogeneousUserDP.tagSet q (DPTheory.HeterogeneousUserDP.misses N ↑k)
            (DPTheory.HeterogeneousUserDP.hits N ↑k)).indicator
        (fun x => 1) z =
    1
```

### `DPTheory.HeterogeneousUserDP.laplaceIntegral` (`theorem`, L2004)

```lean
theorem DPTheory.HeterogeneousUserDP.laplaceIntegral :
∀ {a : ℝ}, 0 < a → ∫⁻ (x : ℝ), DPTheory.HeterogeneousUserDP.expo (-a * |x|) = ENNReal.ofReal (2 / a)
```

### `DPTheory.HeterogeneousUserDP.tapeIntegral` (`theorem`, L2026)

```lean
theorem DPTheory.HeterogeneousUserDP.tapeIntegral :
∀ {ε Δ : ℝ},
  0 < ε →
    0 < Δ →
      ∀ (N : ℕ),
        ∫⁻ (z : DPTheory.HeterogeneousUserDP.Tape (Fin N)),
            DPTheory.HeterogeneousUserDP.tapeDensity ε Δ z =
          DPTheory.HeterogeneousUserDP.tapeNorm N (ε / (16 * Δ))
```

### `DPTheory.HeterogeneousUserDP.svtTotal` (`theorem`, L2060)

```lean
theorem DPTheory.HeterogeneousUserDP.svtTotal :
∀ {N : ℕ} {ε Δ : ℝ},
  0 < ε → 0 < Δ → ∀ (q : Fin N → ℝ), ∑ k, DPTheory.HeterogeneousUserDP.svtProb ε Δ q k = 1
```

### `DPTheory.HeterogeneousUserDP.svtDominated` (`theorem`, L2080)

```lean
theorem DPTheory.HeterogeneousUserDP.svtDominated :
∀ {N : ℕ} {ε Δ : ℝ},
  0 < ε →
    0 < Δ →
      ∀ {q p : Fin N → ℝ},
        (∀ (i : Fin N), |q i - p i| ≤ Δ) →
          ∀ (k : Fin (N + 1)),
            DPTheory.HeterogeneousUserDP.svtProb ε Δ q k ≤
              DPTheory.HeterogeneousUserDP.expo (ε / 4) *
                DPTheory.HeterogeneousUserDP.svtProb ε Δ p k
```

### `DPTheory.HeterogeneousUserDP.measurableTagMass` (`theorem`, L2093)

```lean
theorem DPTheory.HeterogeneousUserDP.measurableTagMass :
∀ {N : ℕ} {ε Δ : ℝ} {X : Type} [inst : MeasurableSpace X] {q : X → Fin N → ℝ},
  Measurable q →
    ∀ (m k : Finset (Fin N)), Measurable fun x => DPTheory.HeterogeneousUserDP.tagMass ε Δ (q x) m k
```

### `DPTheory.HeterogeneousUserDP.measurableSVT` (`theorem`, L2117)

```lean
theorem DPTheory.HeterogeneousUserDP.measurableSVT :
∀ {N : ℕ} {ε Δ : ℝ} {X : Type} [inst : MeasurableSpace X] {q : X → Fin N → ℝ},
  Measurable q →
    ∀ (i : Fin (N + 1)), Measurable fun x => DPTheory.HeterogeneousUserDP.svtProb ε Δ (q x) i
```

### `DPTheory.HeterogeneousUserDP.measurableJoint` (`theorem`, L2140)

```lean
theorem DPTheory.HeterogeneousUserDP.measurableJoint :
∀ {d n N : ℕ} {H : Type} [inst : MeasurableSpace H] {ε Δ : ℝ} {v : NNReal}
  {q : H → DPTheory.HeterogeneousUserDP.Vec d} {step : H → DPTheory.HeterogeneousUserDP.Vec d → H}
  {r : DPTheory.HeterogeneousUserDP.Path d n → DPTheory.HeterogeneousUserDP.Vec N},
  Measurable q →
    Measurable (Function.uncurry step) →
      ∀ (h : H), Measurable r → Measurable (DPTheory.HeterogeneousUserDP.joint ε Δ v q step h r)
```

### `DPTheory.HeterogeneousUserDP.jointNorm` (`theorem`, L2146)

```lean
theorem DPTheory.HeterogeneousUserDP.jointNorm :
∀ {d n N : ℕ} {H : Type} [inst : MeasurableSpace H] {ε Δ : ℝ} {v : NNReal}
  {q : H → DPTheory.HeterogeneousUserDP.Vec d} {step : H → DPTheory.HeterogeneousUserDP.Vec d → H}
  {r : DPTheory.HeterogeneousUserDP.Path d n → DPTheory.HeterogeneousUserDP.Vec N},
  0 < ε →
    0 < Δ →
      v ≠ 0 →
        Measurable q →
          Measurable (Function.uncurry step) →
            ∀ (h : H),
              Measurable r →
                ∫⁻ (u : DPTheory.HeterogeneousUserDP.Full d n N),
                    DPTheory.HeterogeneousUserDP.joint ε Δ v q step h r
                      u ∂DPTheory.HeterogeneousUserDP.reference d n N =
                  1
```

### `DPTheory.HeterogeneousUserDP.stoppedPathVille` (`theorem`, L2156)

```lean
theorem DPTheory.HeterogeneousUserDP.stoppedPathVille :
∀ {d n N : ℕ} {H : Type} [inst : MeasurableSpace H] {ε Δ A D l : ℝ} {v : NNReal}
  {q p : H → DPTheory.HeterogeneousUserDP.Vec d} {step : H → DPTheory.HeterogeneousUserDP.Vec d → H}
  {r : DPTheory.HeterogeneousUserDP.Path d n → DPTheory.HeterogeneousUserDP.Vec N},
  0 < ε →
    0 < Δ →
      v ≠ 0 →
        0 < l →
          Measurable q →
            Measurable p →
              Measurable (Function.uncurry step) →
                ∀ (h : H),
                  Measurable r →
                    (∀ (u : H), DPTheory.HeterogeneousUserDP.sqDist (q u) (p u) ≤ D ^ 2) →
                      ∀ {E : Set (DPTheory.HeterogeneousUserDP.Full d n N)},
                        MeasurableSet E →
                          (∀ u ∈ E, DPTheory.HeterogeneousUserDP.crosses q p step v A n h 0 u.1) →
                            ((DPTheory.HeterogeneousUserDP.reference d n N).withDensity
                                  (DPTheory.HeterogeneousUserDP.joint ε Δ v q step h r))
                                E ≤
                              DPTheory.HeterogeneousUserDP.expo
                                (l * (0 - A) + ↑n * DPTheory.HeterogeneousUserDP.charge (↑v) D l)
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

### `DPTheory.HeterogeneousUserDP.deficitRange` (`theorem`, L2250)

```lean
theorem DPTheory.HeterogeneousUserDP.deficitRange :
∀ {ι : Type} {d : ℕ} (U : Finset ι) (r : ℝ) (g : ι → DPTheory.HeterogeneousUserDP.Vec d),
  0 ≤ DPTheory.HeterogeneousUserDP.deficit U r g ∧ DPTheory.HeterogeneousUserDP.deficit U r g ≤ 1
```

### `DPTheory.HeterogeneousUserDP.centerRange` (`theorem`, L2263)

```lean
theorem DPTheory.HeterogeneousUserDP.centerRange :
∀ {ι : Type} {d : ℕ} (U : Finset ι) (r : ℝ) {g : ι → DPTheory.HeterogeneousUserDP.Vec d} {B : ℝ},
  0 ≤ B →
    (∀ (i : ι) (j : Fin d), |g i j| ≤ B) →
      ∀ (j : Fin d), |DPTheory.HeterogeneousUserDP.smoothCenter U r g j| ≤ B
```

### `DPTheory.HeterogeneousUserDP.clipRange` (`theorem`, L2279)

```lean
theorem DPTheory.HeterogeneousUserDP.clipRange :
∀ {d : ℕ} {x c : DPTheory.HeterogeneousUserDP.Vec d} {r B : ℝ},
  0 ≤ r → ∀ (j : Fin d), |x j| ≤ B → |c j| ≤ B → |DPTheory.HeterogeneousUserDP.ballClip c r x j| ≤ B
```

### `DPTheory.HeterogeneousUserDP.anchoredRange` (`theorem`, L2295)

```lean
theorem DPTheory.HeterogeneousUserDP.anchoredRange :
∀ {ι : Type} [inst : Fintype ι] {d J : ℕ} (U : Fin J → Finset ι) (owner : ι → Fin J) (ρ : Fin J → ℝ)
  {w r : ι → ℝ},
  (∀ (i : ι), 0 ≤ w i) →
    ∑ i, w i = 1 →
      (∀ (i : ι), 0 ≤ r i) →
        ∀ {g : ι → DPTheory.HeterogeneousUserDP.Vec d} {B : ℝ},
          0 ≤ B →
            (∀ (i : ι) (j : Fin d), |g i j| ≤ B) →
              ∀ (j : Fin d), |DPTheory.HeterogeneousUserDP.anchored U owner ρ w r g j| ≤ B
```

### `DPTheory.HeterogeneousUserDP.measurableNeighbors` (`theorem`, L2309)

```lean
theorem DPTheory.HeterogeneousUserDP.measurableNeighbors :
∀ {ι : Type} {d : ℕ} {H : Type} [inst : MeasurableSpace H]
  {g : H → ι → DPTheory.HeterogeneousUserDP.Vec d},
  Measurable g →
    ∀ (U : Finset ι) (r : ℝ) (i : ι),
      Measurable fun h => DPTheory.HeterogeneousUserDP.neighbors U r (g h) i
```

### `DPTheory.HeterogeneousUserDP.measurableCenter` (`theorem`, L2317)

```lean
theorem DPTheory.HeterogeneousUserDP.measurableCenter :
∀ {ι : Type} {d : ℕ} {H : Type} [inst : MeasurableSpace H]
  {g : H → ι → DPTheory.HeterogeneousUserDP.Vec d},
  Measurable g →
    ∀ (U : Finset ι) (r : ℝ),
      Measurable fun h => DPTheory.HeterogeneousUserDP.smoothCenter U r (g h)
```

### `DPTheory.HeterogeneousUserDP.measurableAnchored` (`theorem`, L2330)

```lean
theorem DPTheory.HeterogeneousUserDP.measurableAnchored :
∀ {ι : Type} [inst : Fintype ι] {d J : ℕ} {H : Type} [inst_1 : MeasurableSpace H]
  {g : H → ι → DPTheory.HeterogeneousUserDP.Vec d},
  Measurable g →
    ∀ (U : Fin J → Finset ι) (owner : ι → Fin J) (ρ : Fin J → ℝ) (w r : ι → ℝ),
      Measurable fun h => DPTheory.HeterogeneousUserDP.anchored U owner ρ w r (g h)
```

### `DPTheory.HeterogeneousUserDP.measurablePrefix` (`theorem`, L2359)

```lean
theorem DPTheory.HeterogeneousUserDP.measurablePrefix :
∀ {d n : ℕ} (J : ℕ), Measurable (DPTheory.HeterogeneousUserDP.prefixOnly J)
```

### `DPTheory.HeterogeneousUserDP.measurableMonitor` (`theorem`, L2372)

```lean
theorem DPTheory.HeterogeneousUserDP.measurableMonitor :
∀ {ι : Type} {d n J : ℕ} {H X : Type} [inst : MeasurableSpace H]
  {step : H → DPTheory.HeterogeneousUserDP.Vec d → H},
  Measurable (Function.uncurry step) →
    ∀ (h : H) (U : Fin J → Finset ι) (ρ : Fin J → ℝ)
      {g : X → H → ι → DPTheory.HeterogeneousUserDP.Vec d},
      (∀ (x : X), Measurable (g x)) →
        ∀ (x : X), Measurable (DPTheory.HeterogeneousUserDP.monitor U ρ step h g x)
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

### `DPTheory.HeterogeneousUserDP.demoVecGap` (`theorem`, L2461)

```lean
theorem DPTheory.HeterogeneousUserDP.demoVecGap :
∀ (u z b : ℝ),
  1 ≤ u →
    ∀ (x : Fin 3 → ℝ),
      DPTheory.HeterogeneousUserDP.Feasible DPTheory.HeterogeneousUserDP.sizes x b →
        (∀ (i : Fin 3),
            DPTheory.HeterogeneousUserDP.sizes i * x i * z =
              min (DPTheory.HeterogeneousUserDP.sizes i ^ 2) u) →
          ∀ (t : DPTheory.HeterogeneousUserDP.Vec 2),
            (∀ (j : Fin 2), |t j| ≤ 1) →
              DPTheory.HeterogeneousUserDP.vecMSE DPTheory.HeterogeneousUserDP.demoVec t <
                2 * DPTheory.HeterogeneousUserDP.cost 2 x b
```

### `DPTheory.HeterogeneousUserDP.pairPrivacy` (`theorem`, L2479)

```lean
theorem DPTheory.HeterogeneousUserDP.pairPrivacy :
DPTheory.ProbApproxDP DPTheory.HeterogeneousUserDP.pairTranscript
  DPTheory.HeterogeneousUserDP.Replace 1 (Real.exp (-51 / 20))
```

### `DPTheory.HeterogeneousUserDP.pairFallback` (`theorem`, L2500)

```lean
theorem DPTheory.HeterogeneousUserDP.pairFallback :
have g := DPTheory.HeterogeneousUserDP.pairG (fun i x => i) 0;
∑ i, DPTheory.HeterogeneousUserDP.smoothWeight Finset.univ (1 / 4) g i = 0 ∧
  DPTheory.HeterogeneousUserDP.smoothCenter Finset.univ (1 / 4) g = 0 ∧
    DPTheory.HeterogeneousUserDP.deficit Finset.univ (1 / 4) g = 1 / 2 ∧
      ∃ z, z ∈ DPTheory.HeterogeneousUserDP.tagSet (fun x => 1 / 2) Finset.univ ∅
```

### `DPTheory.HeterogeneousUserDP.resample` (`theorem`, L2523)

```lean
theorem DPTheory.HeterogeneousUserDP.resample :
∀ {d : ℕ} {A : Type} [inst : Fintype A] (p : A → ℝ),
  ∑ a, p a = 1 →
    ∀ (j : Fin d) (f : (Fin d → A) → ℝ),
      ∑ x, (∏ k, p (x k)) * ∑ a, p a * f (Function.update x j a) = ∑ x, (∏ k, p (x k)) * f x
```

### `DPTheory.HeterogeneousUserDP.priorNorm` (`theorem`, L2561)

```lean
theorem DPTheory.HeterogeneousUserDP.priorNorm :
∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] (m : ι → ℕ) {t : ℝ},
  |t| ≤ 1 → ∑ a, DPTheory.HeterogeneousUserDP.prior t a = 1
```

### `DPTheory.HeterogeneousUserDP.riskSlice` (`theorem`, L2571)

```lean
theorem DPTheory.HeterogeneousUserDP.riskSlice :
∀ {ι : Type} [inst : Fintype ι] {d : ℕ} [inst_1 : DecidableEq ι] {m : ι → ℕ}
  (M :
    DPTheory.HeterogeneousUserDP.Data m (DPTheory.HeterogeneousUserDP.Vec d) →
      MeasureTheory.Measure (DPTheory.HeterogeneousUserDP.Vec d))
  (t : ℝ) (j : Fin d) (x : Fin d → DPTheory.HeterogeneousUserDP.Column m),
  ∑ a,
      DPTheory.HeterogeneousUserDP.prior t a *
        DPTheory.HeterogeneousUserDP.columnLoss M t j (Function.update x j a) =
    (DPTheory.HeterogeneousUserDP.risk
          (DPTheory.HeterogeneousUserDP.columnKernel M j (DPTheory.HeterogeneousUserDP.cubeData x))
          t +
        DPTheory.HeterogeneousUserDP.risk
          (DPTheory.HeterogeneousUserDP.columnKernel M j (DPTheory.HeterogeneousUserDP.cubeData x))
          (-t)) /
      2
```

### `DPTheory.HeterogeneousUserDP.cubeFromSlices` (`theorem`, L2585)

```lean
theorem DPTheory.HeterogeneousUserDP.cubeFromSlices :
∀ {ι : Type} [inst : Fintype ι] {d : ℕ} [inst_1 : DecidableEq ι] {m : ι → ℕ}
  {M :
    DPTheory.HeterogeneousUserDP.Data m (DPTheory.HeterogeneousUserDP.Vec d) →
      MeasureTheory.Measure (DPTheory.HeterogeneousUserDP.Vec d)}
  {t b : ℝ},
  |t| ≤ 1 →
    (∀ (j : Fin d) (z : DPTheory.HeterogeneousUserDP.Data m (DPTheory.HeterogeneousUserDP.Vec d)),
        b ≤
          (DPTheory.HeterogeneousUserDP.risk (DPTheory.HeterogeneousUserDP.columnKernel M j z) t +
              DPTheory.HeterogeneousUserDP.risk (DPTheory.HeterogeneousUserDP.columnKernel M j z)
                (-t)) /
            2) →
      ↑d * b ≤ DPTheory.HeterogeneousUserDP.cubeRisk M t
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

### `DPTheory.HeterogeneousUserDP.shiftTail` (`theorem`, L2631)

```lean
theorem DPTheory.HeterogeneousUserDP.shiftTail :
∀ {N : ℕ} {ε Δ : ℝ},
  0 < ε →
    0 < Δ →
      ∀ (z : DPTheory.HeterogeneousUserDP.Tape (Fin N)) (j : Fin N),
        1 / 256 < z.1 ∨ 1 / 256 < -z.2 j →
          DPTheory.HeterogeneousUserDP.tapeDensity ε Δ z ≤
            DPTheory.HeterogeneousUserDP.expo (-(ε / (16 * Δ)) / 256) *
              ∑ i,
                DPTheory.HeterogeneousUserDP.tapeDensity ε Δ
                  (z + DPTheory.HeterogeneousUserDP.moveNoise i)
```

### `DPTheory.HeterogeneousUserDP.unsafeTags` (`theorem`, L2665)

```lean
theorem DPTheory.HeterogeneousUserDP.unsafeTags :
∀ {N : ℕ} {ε Δ : ℝ},
  0 < ε →
    0 < Δ →
      ∀ (q : Fin N → ℝ) (S : Finset (Fin (N + 1))),
        (∀ k ∈ S, ∃ i ∈ DPTheory.HeterogeneousUserDP.misses N ↑k, 1 / 64 ≤ q i) →
          ∑ k ∈ S, DPTheory.HeterogeneousUserDP.svtProb ε Δ q k ≤
            ENNReal.ofReal (DPTheory.HeterogeneousUserDP.tailCost N ε Δ)
```

### `DPTheory.HeterogeneousUserDP.consHead` (`theorem`, L2718)

```lean
theorem DPTheory.HeterogeneousUserDP.consHead :
∀ {d n : ℕ} (a : DPTheory.HeterogeneousUserDP.Vec d) (z : DPTheory.HeterogeneousUserDP.Path d n),
  DPTheory.HeterogeneousUserDP.consPath (a, z) 0 = a
```

### `DPTheory.HeterogeneousUserDP.consTail` (`theorem`, L2722)

```lean
theorem DPTheory.HeterogeneousUserDP.consTail :
∀ {d n : ℕ} (a : DPTheory.HeterogeneousUserDP.Vec d) (z : DPTheory.HeterogeneousUserDP.Path d n)
  (i : Fin n), DPTheory.HeterogeneousUserDP.consPath (a, z) i.succ = z i
```

### `DPTheory.HeterogeneousUserDP.stateCons` (`theorem`, L2728)

```lean
theorem DPTheory.HeterogeneousUserDP.stateCons :
∀ {d n : ℕ} {H : Type} {step : H → DPTheory.HeterogeneousUserDP.Vec d → H} (h : H)
  (a : DPTheory.HeterogeneousUserDP.Vec d) (z : DPTheory.HeterogeneousUserDP.Path d n),
  ∀ k ≤ n,
    DPTheory.HeterogeneousUserDP.stateAt step h (DPTheory.HeterogeneousUserDP.consPath (a, z))
        (k + 1) =
      DPTheory.HeterogeneousUserDP.stateAt step (step h a) z k
```

### `DPTheory.HeterogeneousUserDP.pathSlice` (`theorem`, L2737)

```lean
theorem DPTheory.HeterogeneousUserDP.pathSlice :
∀ {d n : ℕ} {H : Type} [inst : MeasurableSpace H]
  {step : H → DPTheory.HeterogeneousUserDP.Vec d → H} {v : NNReal}
  {q : H → DPTheory.HeterogeneousUserDP.Vec d},
  Measurable q →
    Measurable (Function.uncurry step) →
      ∀ (h : H) {f : DPTheory.HeterogeneousUserDP.Path d (n + 1) → ENNReal},
        Measurable f →
          ∫⁻ (z : DPTheory.HeterogeneousUserDP.Path d (n + 1)),
              DPTheory.HeterogeneousUserDP.pathPDF v q step (n + 1) h z * f z =
            ∫⁻ (a : DPTheory.HeterogeneousUserDP.Vec d),
              DPTheory.HeterogeneousUserDP.gPDF v (q h) a *
                ∫⁻ (z : DPTheory.HeterogeneousUserDP.Path d n),
                  DPTheory.HeterogeneousUserDP.pathPDF v q step n (step h a) z *
                    f (DPTheory.HeterogeneousUserDP.consPath (a, z))
```

### `DPTheory.HeterogeneousUserDP.prefixCoupling` (`theorem`, L2758)

```lean
theorem DPTheory.HeterogeneousUserDP.prefixCoupling :
∀ {d n : ℕ} {H : Type} [inst : MeasurableSpace H]
  {step : H → DPTheory.HeterogeneousUserDP.Vec d → H} {v : NNReal},
  v ≠ 0 →
    ∀ {q p : H → DPTheory.HeterogeneousUserDP.Vec d},
      Measurable q →
        Measurable p →
          Measurable (Function.uncurry step) →
            ∀ (h : H) {f : DPTheory.HeterogeneousUserDP.Path d n → ENNReal},
              Measurable f →
                (∀ (z z' : DPTheory.HeterogeneousUserDP.Path d n) (i : Fin n),
                    (∀ j < i, z j = z' j) →
                      q (DPTheory.HeterogeneousUserDP.stateAt step h z ↑i) ≠
                          p (DPTheory.HeterogeneousUserDP.stateAt step h z ↑i) →
                        f z = f z') →
                  ∫⁻ (z : DPTheory.HeterogeneousUserDP.Path d n),
                      DPTheory.HeterogeneousUserDP.pathPDF v q step n h z * f z =
                    ∫⁻ (z : DPTheory.HeterogeneousUserDP.Path d n),
                      DPTheory.HeterogeneousUserDP.pathPDF v p step n h z * f z
```

### `DPTheory.HeterogeneousUserDP.measurableSafe` (`theorem`, L2798)

```lean
theorem DPTheory.HeterogeneousUserDP.measurableSafe :
∀ {d n J : ℕ}
  {R S : DPTheory.HeterogeneousUserDP.Path d n → DPTheory.HeterogeneousUserDP.Vec (n * J)},
  Measurable R → Measurable S → MeasurableSet (DPTheory.HeterogeneousUserDP.safePrefix J R S)
```

### `DPTheory.HeterogeneousUserDP.unsafeFull` (`theorem`, L2808)

```lean
theorem DPTheory.HeterogeneousUserDP.unsafeFull :
∀ {d n J : ℕ} {H : Type} [inst : MeasurableSpace H] {ε Δ : ℝ} {v : NNReal},
  0 < ε →
    0 < Δ →
      v ≠ 0 →
        ∀ {q : H → DPTheory.HeterogeneousUserDP.Vec d},
          Measurable q →
            ∀ {step : H → DPTheory.HeterogeneousUserDP.Vec d → H},
              Measurable (Function.uncurry step) →
                ∀ (h : H)
                  {R S :
                    DPTheory.HeterogeneousUserDP.Path d n →
                      DPTheory.HeterogeneousUserDP.Vec (n * J)},
                  Measurable R →
                    Measurable S →
                      ((DPTheory.HeterogeneousUserDP.reference d n (n * J)).withDensity
                            (DPTheory.HeterogeneousUserDP.joint ε Δ v q step h R))
                          (DPTheory.HeterogeneousUserDP.safePrefix J R S)ᶜ ≤
                        ENNReal.ofReal (DPTheory.HeterogeneousUserDP.tailCost (n * J) ε Δ)
```

### `DPTheory.HeterogeneousUserDP.stateAgree` (`theorem`, L2840)

```lean
theorem DPTheory.HeterogeneousUserDP.stateAgree :
∀ {d n : ℕ} {H : Type} (step : H → DPTheory.HeterogeneousUserDP.Vec d → H) (h : H)
  {z z' : DPTheory.HeterogeneousUserDP.Path d n} {t : Fin n},
  (∀ j < t, z j = z' j) →
    ∀ k ≤ ↑t,
      DPTheory.HeterogeneousUserDP.stateAt step h z k =
        DPTheory.HeterogeneousUserDP.stateAt step h z' k
```

### `DPTheory.HeterogeneousUserDP.monitorAt` (`theorem`, L2852)

```lean
theorem DPTheory.HeterogeneousUserDP.monitorAt :
∀ {ι : Type} {d n J : ℕ} {H X : Type} (step : H → DPTheory.HeterogeneousUserDP.Vec d → H) (h : H)
  (U : Fin J → Finset ι) (ρ : Fin J → ℝ) (g : X → H → ι → DPTheory.HeterogeneousUserDP.Vec d)
  (x : X) (z : DPTheory.HeterogeneousUserDP.Path d n) (t : Fin n) (j : Fin J),
  DPTheory.HeterogeneousUserDP.monitor U ρ step h g x z (finProdFinEquiv (t, j)) =
    DPTheory.HeterogeneousUserDP.deficit (U j) (ρ j)
      (g x (DPTheory.HeterogeneousUserDP.stateAt step h z ↑t))
```

### `DPTheory.HeterogeneousUserDP.monitorAgree` (`theorem`, L2859)

```lean
theorem DPTheory.HeterogeneousUserDP.monitorAgree :
∀ {ι : Type} {d n J : ℕ} {H X : Type} (step : H → DPTheory.HeterogeneousUserDP.Vec d → H) (h : H)
  (U : Fin J → Finset ι) (ρ : Fin J → ℝ) (g : X → H → ι → DPTheory.HeterogeneousUserDP.Vec d)
  (x : X) {z z' : DPTheory.HeterogeneousUserDP.Path d n} {t : Fin n},
  (∀ j < t, z j = z' j) →
    ∀ (i : Fin (n * J)),
      ↑i < (↑t + 1) * J →
        DPTheory.HeterogeneousUserDP.monitor U ρ step h g x z i =
          DPTheory.HeterogeneousUserDP.monitor U ρ step h g x z' i
```

### `DPTheory.HeterogeneousUserDP.tagAgree` (`theorem`, L2872)

```lean
theorem DPTheory.HeterogeneousUserDP.tagAgree :
∀ {N : ℕ} {q p : DPTheory.HeterogeneousUserDP.Vec N} (k : Fin (N + 1)) (ε Δ : ℝ),
  (∀ (i : Fin N), ↑i ≤ ↑k → q i = p i) →
    DPTheory.HeterogeneousUserDP.svtProb ε Δ q k = DPTheory.HeterogeneousUserDP.svtProb ε Δ p k
```

### `DPTheory.HeterogeneousUserDP.measurableLocal` (`theorem`, L2896)

```lean
theorem DPTheory.HeterogeneousUserDP.measurableLocal :
∀ {ι : Type} {d J : ℕ} {H X : Type} [inst : MeasurableSpace H] {U : Fin J → Finset ι}
  {ρ : Fin J → ℝ} {g : X → H → ι → DPTheory.HeterogeneousUserDP.Vec d},
  (∀ (x : X), Measurable (g x)) →
    ∀ (x y : X), MeasurableSet {u | DPTheory.HeterogeneousUserDP.locallySafe U ρ g x y u}
```

### `DPTheory.HeterogeneousUserDP.safeIff` (`theorem`, L2905)

```lean
theorem DPTheory.HeterogeneousUserDP.safeIff :
∀ {ι : Type} {d n J : ℕ} {H X : Type} {step : H → DPTheory.HeterogeneousUserDP.Vec d → H}
  {U : Fin J → Finset ι} {ρ : Fin J → ℝ} {g : X → H → ι → DPTheory.HeterogeneousUserDP.Vec d}
  (h : H) (x y : X) (z : DPTheory.HeterogeneousUserDP.Path d n) (k : Fin (n * J + 1)),
  (z, k) ∈
      DPTheory.HeterogeneousUserDP.safePrefix J
        (DPTheory.HeterogeneousUserDP.monitor U ρ step h g x)
        (DPTheory.HeterogeneousUserDP.monitor U ρ step h g y) ↔
    ∀ (t : Fin n),
      (↑t + 1) * J ≤ ↑k →
        DPTheory.HeterogeneousUserDP.locallySafe U ρ g x y
          (DPTheory.HeterogeneousUserDP.stateAt step h z ↑t)
```

### `DPTheory.HeterogeneousUserDP.guardedCoupling` (`theorem`, L2912)

```lean
theorem DPTheory.HeterogeneousUserDP.guardedCoupling :
∀ {ι : Type} {d n J : ℕ} {H X : Type} [inst : MeasurableSpace H] {v : NNReal} {ε Δ : ℝ}
  {step : H → DPTheory.HeterogeneousUserDP.Vec d → H} {U : Fin J → Finset ι} {ρ : Fin J → ℝ}
  {g : X → H → ι → DPTheory.HeterogeneousUserDP.Vec d},
  v ≠ 0 →
    Measurable (Function.uncurry step) →
      ∀ (h : H),
        (∀ (x : X), Measurable (g x)) →
          ∀ (x y : X) {p q : H → DPTheory.HeterogeneousUserDP.Vec d},
            Measurable p →
              Measurable q →
                (∀ (u : H), DPTheory.HeterogeneousUserDP.locallySafe U ρ g x y u → p u = q u) →
                  ∀ {E : Set (DPTheory.HeterogeneousUserDP.Full d n (n * J))},
                    MeasurableSet E →
                      have R := DPTheory.HeterogeneousUserDP.monitor U ρ step h g;
                      have B :=
                        DPTheory.HeterogeneousUserDP.prefixOnly J ⁻¹' E ∩
                          DPTheory.HeterogeneousUserDP.safePrefix J (R x) (R y);
                      ((DPTheory.HeterogeneousUserDP.reference d n (n * J)).withDensity
                            (DPTheory.HeterogeneousUserDP.joint ε Δ v p step h (R y)))
                          B =
                        ((DPTheory.HeterogeneousUserDP.reference d n (n * J)).withDensity
                            (DPTheory.HeterogeneousUserDP.joint ε Δ v q step h (R y)))
                          B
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

### `DPTheory.HeterogeneousUserDP.demoVecLower` (`theorem`, L3082)

```lean
theorem DPTheory.HeterogeneousUserDP.demoVecLower :
∀
  {M :
    DPTheory.HeterogeneousUserDP.Data DPTheory.HeterogeneousUserDP.demo
        (DPTheory.HeterogeneousUserDP.Vec 2) →
      MeasureTheory.Measure (DPTheory.HeterogeneousUserDP.Vec 2)},
  DPTheory.ProbApproxDP M DPTheory.HeterogeneousUserDP.Replace (Real.log (3 / 2)) 0 →
    2 * DPTheory.HeterogeneousUserDP.separation DPTheory.HeterogeneousUserDP.sizes (3 / 2) ≤
      DPTheory.HeterogeneousUserDP.cubeRisk M
        (4 * DPTheory.HeterogeneousUserDP.separation DPTheory.HeterogeneousUserDP.sizes (3 / 2))
```

### `DPTheory.HeterogeneousUserDP.adaptiveDeficit` (`theorem`, L3099)

```lean
theorem DPTheory.HeterogeneousUserDP.adaptiveDeficit :
∀ (x : DPTheory.HeterogeneousUserDP.PairInput) (u : DPTheory.HeterogeneousUserDP.Vec 2),
  DPTheory.HeterogeneousUserDP.deficit Finset.univ (1 / 4)
      (DPTheory.HeterogeneousUserDP.adaptiveG x u) =
    if 0 < u 0 then 1 / 2 else 0
```

### `DPTheory.HeterogeneousUserDP.adaptiveSmall` (`theorem`, L3116)

```lean
theorem DPTheory.HeterogeneousUserDP.adaptiveSmall :
∀ (x : DPTheory.HeterogeneousUserDP.PairInput) (u : DPTheory.HeterogeneousUserDP.Vec 2),
  ¬0 < u 0 → ∀ (i : Bool) (j : Fin 2), |DPTheory.HeterogeneousUserDP.adaptiveG x u i j| ≤ 1 / 8
```

### `DPTheory.HeterogeneousUserDP.adaptiveSignal` (`theorem`, L3125)

```lean
theorem DPTheory.HeterogeneousUserDP.adaptiveSignal :
∀ (x : DPTheory.HeterogeneousUserDP.PairInput) (j : Fin 2),
  DPTheory.HeterogeneousUserDP.anchored (fun x => Finset.univ) (fun x => 0) (fun x => 1 / 4)
      (fun x => 1 / 2) (fun x => 1 / 6) (DPTheory.HeterogeneousUserDP.adaptiveG x 0) j =
    DPTheory.HeterogeneousUserDP.signValue (x (↑j == 0) 0) / 16
```

### `DPTheory.HeterogeneousUserDP.adaptivePrivacy` (`theorem`, L3140)

```lean
theorem DPTheory.HeterogeneousUserDP.adaptivePrivacy :
DPTheory.ProbApproxDP DPTheory.HeterogeneousUserDP.adaptiveRun DPTheory.HeterogeneousUserDP.Replace
  1 (3 * Real.exp (-8) + Real.exp (-(19 / 4)))
```

### `DPTheory.HeterogeneousUserDP.adaptiveFallback` (`theorem`, L3170)

```lean
theorem DPTheory.HeterogeneousUserDP.adaptiveFallback :
∀ (x : DPTheory.HeterogeneousUserDP.PairInput) (z : DPTheory.HeterogeneousUserDP.Path 2 2),
  z 0 0 < 0 →
    have u := DPTheory.HeterogeneousUserDP.stateAt DPTheory.HeterogeneousUserDP.pairStep 0 z 1;
    DPTheory.HeterogeneousUserDP.deficit Finset.univ (1 / 4)
          (DPTheory.HeterogeneousUserDP.adaptiveG x 0) =
        0 ∧
      DPTheory.HeterogeneousUserDP.deficit Finset.univ (1 / 4)
            (DPTheory.HeterogeneousUserDP.adaptiveG x u) =
          1 / 2 ∧
        ∑ i,
              DPTheory.HeterogeneousUserDP.smoothWeight Finset.univ (1 / 4)
                (DPTheory.HeterogeneousUserDP.adaptiveG x u) i =
            0 ∧
          DPTheory.HeterogeneousUserDP.smoothCenter Finset.univ (1 / 4)
              (DPTheory.HeterogeneousUserDP.adaptiveG x u) =
            0
```

### `DPTheory.HeterogeneousUserDP.adaptiveFalsePass` (`theorem`, L3186)

```lean
theorem DPTheory.HeterogeneousUserDP.adaptiveFalsePass :
∀ (x : DPTheory.HeterogeneousUserDP.PairInput) (z : DPTheory.HeterogeneousUserDP.Path 2 2),
  z 0 0 < 0 →
    have U := fun x => Finset.univ;
    have q :=
      DPTheory.HeterogeneousUserDP.monitor U (fun x => 1 / 4) DPTheory.HeterogeneousUserDP.pairStep
        0 DPTheory.HeterogeneousUserDP.adaptiveG x z;
    (1, fun x => -2) ∈
        DPTheory.HeterogeneousUserDP.tagSet q (DPTheory.HeterogeneousUserDP.misses 2 2)
          (DPTheory.HeterogeneousUserDP.hits 2 2) ∧
      DPTheory.HeterogeneousUserDP.smoothCenter Finset.univ (1 / 4)
          (DPTheory.HeterogeneousUserDP.adaptiveG x
            (DPTheory.HeterogeneousUserDP.stateAt DPTheory.HeterogeneousUserDP.pairStep 0 z 1)) =
        0
```

### `DPTheory.HeterogeneousUserDP.adaptiveBudget` (`theorem`, L3198)

```lean
theorem DPTheory.HeterogeneousUserDP.adaptiveBudget :
DPTheory.ProbApproxDP DPTheory.HeterogeneousUserDP.adaptiveRun DPTheory.HeterogeneousUserDP.Replace
  1 (1 / 4)
```

### `DPTheory.HeterogeneousUserDP.normSq` (`theorem`, L3219)

```lean
theorem DPTheory.HeterogeneousUserDP.normSq :
∀ {d : ℕ} (x y : DPTheory.HeterogeneousUserDP.Vec d),
  ‖DPTheory.HeterogeneousUserDP.eu x - DPTheory.HeterogeneousUserDP.eu y‖ ^ 2 =
    DPTheory.HeterogeneousUserDP.sqDist x y
```

### `DPTheory.HeterogeneousUserDP.closeOfSq` (`theorem`, L3222)

```lean
theorem DPTheory.HeterogeneousUserDP.closeOfSq :
∀ {d : ℕ} {x y : DPTheory.HeterogeneousUserDP.Vec d} {r : ℝ},
  0 ≤ r →
    DPTheory.HeterogeneousUserDP.sqDist x y ≤ r ^ 2 →
      ‖DPTheory.HeterogeneousUserDP.eu x - DPTheory.HeterogeneousUserDP.eu y‖ ≤ r
```

### `DPTheory.HeterogeneousUserDP.clipDistance` (`theorem`, L3226)

```lean
theorem DPTheory.HeterogeneousUserDP.clipDistance :
∀ {d : ℕ} {r : ℝ},
  0 ≤ r →
    ∀ (x c : DPTheory.HeterogeneousUserDP.Vec d),
      ‖DPTheory.HeterogeneousUserDP.eu (DPTheory.HeterogeneousUserDP.ballClip c r x) -
            DPTheory.HeterogeneousUserDP.eu c‖ ≤
        r
```

### `DPTheory.HeterogeneousUserDP.clipOptimal` (`theorem`, L3230)

```lean
theorem DPTheory.HeterogeneousUserDP.clipOptimal :
∀ {d : ℕ} {r : ℝ},
  0 ≤ r →
    ∀ (x c : DPTheory.HeterogeneousUserDP.Vec d) (z : EuclideanSpace ℝ (Fin d)),
      ‖z‖ ≤ r →
        0 ≤
          inner ℝ
            (DPTheory.HeterogeneousUserDP.eu x -
              DPTheory.HeterogeneousUserDP.eu (DPTheory.HeterogeneousUserDP.ballClip c r x))
            (DPTheory.HeterogeneousUserDP.eu (DPTheory.HeterogeneousUserDP.ballClip c r x) -
                DPTheory.HeterogeneousUserDP.eu c -
              z)
```

### `DPTheory.HeterogeneousUserDP.clipCenterLipschitz` (`theorem`, L3253)

```lean
theorem DPTheory.HeterogeneousUserDP.clipCenterLipschitz :
∀ {d : ℕ} {r : ℝ},
  0 ≤ r →
    ∀ (x c b : DPTheory.HeterogeneousUserDP.Vec d),
      ‖DPTheory.HeterogeneousUserDP.eu (DPTheory.HeterogeneousUserDP.ballClip c r x) -
            DPTheory.HeterogeneousUserDP.eu (DPTheory.HeterogeneousUserDP.ballClip b r x)‖ ≤
        ‖DPTheory.HeterogeneousUserDP.eu c - DPTheory.HeterogeneousUserDP.eu b‖
```

### `DPTheory.HeterogeneousUserDP.neighborBound` (`theorem`, L3275)

```lean
theorem DPTheory.HeterogeneousUserDP.neighborBound :
∀ {ι : Type} {d : ℕ} (U : Finset ι) (r : ℝ) (x : ι → DPTheory.HeterogeneousUserDP.Vec d) (i : ι),
  DPTheory.HeterogeneousUserDP.neighbors U r x i ≤ ↑U.card
```

### `DPTheory.HeterogeneousUserDP.neighborChange` (`theorem`, L3282)

```lean
theorem DPTheory.HeterogeneousUserDP.neighborChange :
∀ {ι : Type} {d : ℕ} [DecidableEq ι] {x y : ι → DPTheory.HeterogeneousUserDP.Vec d} {k : ι}
  (U : Finset ι) (r : ℝ),
  (∀ (i : ι), i ≠ k → x i = y i) →
    ∀ {i : ι},
      i ≠ k →
        |DPTheory.HeterogeneousUserDP.neighbors U r x i -
              DPTheory.HeterogeneousUserDP.neighbors U r y i| ≤
          1
```

### `DPTheory.HeterogeneousUserDP.weightBounds` (`theorem`, L3294)

```lean
theorem DPTheory.HeterogeneousUserDP.weightBounds :
∀ {ι : Type} {d : ℕ} (U : Finset ι) (r : ℝ) (x : ι → DPTheory.HeterogeneousUserDP.Vec d) (j : ι),
  0 ≤ DPTheory.HeterogeneousUserDP.smoothWeight U r x j ∧
    DPTheory.HeterogeneousUserDP.smoothWeight U r x j ≤ 1
```

### `DPTheory.HeterogeneousUserDP.supportDiameter` (`theorem`, L3299)

```lean
theorem DPTheory.HeterogeneousUserDP.supportDiameter :
∀ {ι : Type} {d : ℕ} {U : Finset ι} {r : ℝ} {x : ι → DPTheory.HeterogeneousUserDP.Vec d} {i j : ι},
  0 ≤ r →
    0 < DPTheory.HeterogeneousUserDP.smoothWeight U r x i →
      0 < DPTheory.HeterogeneousUserDP.smoothWeight U r x j →
        ‖DPTheory.HeterogeneousUserDP.eu (x i) - DPTheory.HeterogeneousUserDP.eu (x j)‖ ≤ 4 * r
```

### `DPTheory.HeterogeneousUserDP.deficitChange` (`theorem`, L3329)

```lean
theorem DPTheory.HeterogeneousUserDP.deficitChange :
∀ {ι : Type} {d : ℕ} [DecidableEq ι] {x y : ι → DPTheory.HeterogeneousUserDP.Vec d} {k : ι}
  (U : Finset ι) (r : ℝ),
  (∀ (i : ι), i ≠ k → x i = y i) →
    0 < ↑U.card →
      |DPTheory.HeterogeneousUserDP.deficit U r x - DPTheory.HeterogeneousUserDP.deficit U r y| ≤
        2 / ↑U.card
```

### `DPTheory.HeterogeneousUserDP.massDefect` (`theorem`, L3350)

```lean
theorem DPTheory.HeterogeneousUserDP.massDefect :
∀ {ι : Type} {d : ℕ} {U : Finset ι} {r : ℝ} {x : ι → DPTheory.HeterogeneousUserDP.Vec d},
  0 < ↑U.card →
    DPTheory.HeterogeneousUserDP.deficit U r x < 1 / 64 →
      ∑ i ∈ U, (↑U.card - DPTheory.HeterogeneousUserDP.neighbors U r x i) ≤ ↑U.card ^ 2 / 64
```

### `DPTheory.HeterogeneousUserDP.weightMass` (`theorem`, L3359)

```lean
theorem DPTheory.HeterogeneousUserDP.weightMass :
∀ {ι : Type} {d : ℕ} {U : Finset ι} {r : ℝ} {x : ι → DPTheory.HeterogeneousUserDP.Vec d},
  0 < ↑U.card →
    DPTheory.HeterogeneousUserDP.deficit U r x < 1 / 64 →
      15 / 16 * ↑U.card ≤ ∑ i ∈ U, DPTheory.HeterogeneousUserDP.smoothWeight U r x i
```

### `DPTheory.HeterogeneousUserDP.weightVariation` (`theorem`, L3380)

```lean
theorem DPTheory.HeterogeneousUserDP.weightVariation :
∀ {ι : Type} {d : ℕ} [inst : DecidableEq ι] {U : Finset ι} {r : ℝ}
  {x y : ι → DPTheory.HeterogeneousUserDP.Vec d} {k : ι},
  32 ≤ ↑U.card →
    (∀ (i : ι), i ≠ k → x i = y i) →
      DPTheory.HeterogeneousUserDP.deficit U r x < 1 / 64 →
        (∑ i ∈ U,
            if i = k then 0
            else
              |DPTheory.HeterogeneousUserDP.smoothWeight U r x i -
                  DPTheory.HeterogeneousUserDP.smoothWeight U r y i|) ≤
          2 / 7
```

### `DPTheory.HeterogeneousUserDP.centerIdentity` (`theorem`, L3423)

```lean
theorem DPTheory.HeterogeneousUserDP.centerIdentity :
∀ {ι : Type} {d : ℕ} (x : ι → DPTheory.HeterogeneousUserDP.Vec d) (U : Finset ι) (r : ℝ)
  (z : EuclideanSpace ℝ (Fin d)),
  0 < ∑ i ∈ U, DPTheory.HeterogeneousUserDP.smoothWeight U r x i →
    (∑ i ∈ U, DPTheory.HeterogeneousUserDP.smoothWeight U r x i) •
        (DPTheory.HeterogeneousUserDP.eu (DPTheory.HeterogeneousUserDP.smoothCenter U r x) - z) =
      ∑ i ∈ U,
        DPTheory.HeterogeneousUserDP.smoothWeight U r x i •
          (DPTheory.HeterogeneousUserDP.eu (x i) - z)
```

### `DPTheory.HeterogeneousUserDP.centerNear` (`theorem`, L3435)

```lean
theorem DPTheory.HeterogeneousUserDP.centerNear :
∀ {ι : Type} {d : ℕ} {U : Finset ι} {r : ℝ} {x : ι → DPTheory.HeterogeneousUserDP.Vec d},
  0 ≤ r →
    ∀ {i : ι},
      0 < DPTheory.HeterogeneousUserDP.smoothWeight U r x i →
        0 < ∑ a ∈ U, DPTheory.HeterogeneousUserDP.smoothWeight U r x a →
          ‖DPTheory.HeterogeneousUserDP.eu (DPTheory.HeterogeneousUserDP.smoothCenter U r x) -
                DPTheory.HeterogeneousUserDP.eu (x i)‖ ≤
            4 * r
```

### `DPTheory.HeterogeneousUserDP.centerSensitivityOne` (`theorem`, L3448)

```lean
theorem DPTheory.HeterogeneousUserDP.centerSensitivityOne :
∀ {ι : Type} {d : ℕ} [DecidableEq ι] {U : Finset ι} {r : ℝ}
  {x y : ι → DPTheory.HeterogeneousUserDP.Vec d} {k : ι},
  32 ≤ ↑U.card →
    0 ≤ r →
      (∀ (i : ι), i ≠ k → x i = y i) →
        DPTheory.HeterogeneousUserDP.deficit U r x < 1 / 64 →
          ‖DPTheory.HeterogeneousUserDP.eu (DPTheory.HeterogeneousUserDP.smoothCenter U r x) -
                DPTheory.HeterogeneousUserDP.eu (DPTheory.HeterogeneousUserDP.smoothCenter U r y)‖ ≤
            17 * r / ↑U.card
```

### `DPTheory.HeterogeneousUserDP.centerSensitivity` (`theorem`, L3537)

```lean
theorem DPTheory.HeterogeneousUserDP.centerSensitivity :
∀ {ι : Type} {d : ℕ} [DecidableEq ι] {U : Finset ι} {r : ℝ}
  {x y : ι → DPTheory.HeterogeneousUserDP.Vec d} {k : ι},
  32 ≤ ↑U.card →
    0 ≤ r →
      (∀ (i : ι), i ≠ k → x i = y i) →
        min (DPTheory.HeterogeneousUserDP.deficit U r x)
              (DPTheory.HeterogeneousUserDP.deficit U r y) <
            1 / 64 →
          ‖DPTheory.HeterogeneousUserDP.eu (DPTheory.HeterogeneousUserDP.smoothCenter U r x) -
                DPTheory.HeterogeneousUserDP.eu (DPTheory.HeterogeneousUserDP.smoothCenter U r y)‖ ≤
            17 * r / ↑U.card
```

### `DPTheory.HeterogeneousUserDP.euSum` (`theorem`, L3552)

```lean
theorem DPTheory.HeterogeneousUserDP.euSum :
∀ {ι : Type} [inst : Fintype ι] {d : ℕ} (a : ι → ℝ) (z : ι → DPTheory.HeterogeneousUserDP.Vec d),
  (DPTheory.HeterogeneousUserDP.eu fun j => ∑ i, a i * z i j) =
    ∑ i, a i • DPTheory.HeterogeneousUserDP.eu (z i)
```

### `DPTheory.HeterogeneousUserDP.anchoredSensitivity` (`theorem`, L3558)

```lean
theorem DPTheory.HeterogeneousUserDP.anchoredSensitivity :
∀ {ι : Type} [inst : Fintype ι] {d J : ℕ} [DecidableEq ι] {U : Fin J → Finset ι} {ρ : Fin J → ℝ}
  {w r : ι → ℝ} {x y : ι → DPTheory.HeterogeneousUserDP.Vec d} {k : ι} (owner : ι → Fin J)
  {B D : ℝ},
  (∀ (j : Fin J), 32 ≤ ↑(U j).card) →
    (∀ (j : Fin J), 0 ≤ ρ j) →
      (∀ (i : ι), 0 ≤ w i) →
        (∀ (i : ι), 0 ≤ r i) →
          (∀ (i : ι), w i * r i ≤ B) →
            6 * B + ∑ i, w i * (17 * ρ (owner i) / ↑(U (owner i)).card) ≤ D →
              (∀ (i : ι), i ≠ k → x i = y i) →
                (∀ (j : Fin J),
                    min (DPTheory.HeterogeneousUserDP.deficit (U j) (ρ j) x)
                        (DPTheory.HeterogeneousUserDP.deficit (U j) (ρ j) y) <
                      1 / 64) →
                  DPTheory.HeterogeneousUserDP.sqDist
                      (DPTheory.HeterogeneousUserDP.anchored U owner ρ w r x)
                      (DPTheory.HeterogeneousUserDP.anchored U owner ρ w r y) ≤
                    D ^ 2
```

### `DPTheory.HeterogeneousUserDP.calibratedTail` (`theorem`, L3600)

```lean
theorem DPTheory.HeterogeneousUserDP.calibratedTail :
∀ {ε δ K : ℝ},
  0 < ε →
    0 < δ →
      0 < K →
        ∀ (N : ℕ),
          8192 / ε * Real.log (2 * (↑N + 1) / δ) ≤ K →
            DPTheory.HeterogeneousUserDP.tailCost N ε (2 / K) ≤ δ / 2
```

### `DPTheory.HeterogeneousUserDP.calibratedGaussian` (`theorem`, L3614)

```lean
theorem DPTheory.HeterogeneousUserDP.calibratedGaussian :
∀ {ε δ D : ℝ} {v : NNReal},
  0 < ε →
    ε ≤ 1 →
      0 < δ →
        δ ≤ 1 / 4 →
          ∀ (T : ℕ),
            ↑T * D ^ 2 / (2 * ↑v) = ε ^ 2 / (32 * Real.log (2 / δ)) →
              0 < 4 * Real.log (2 / δ) / ε ∧
                Real.exp
                    (4 * Real.log (2 / δ) / ε * (0 - 3 / 4 * ε) +
                      ↑T * DPTheory.HeterogeneousUserDP.charge (↑v) D (4 * Real.log (2 / δ) / ε)) ≤
                  δ / 2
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

### `DPTheory.HeterogeneousUserDP.coordinateToEuclidean` (`theorem`, L3687)

```lean
theorem DPTheory.HeterogeneousUserDP.coordinateToEuclidean :
∀ {d : ℕ} (μ : MeasureTheory.Measure (DPTheory.HeterogeneousUserDP.Vec d))
  [MeasureTheory.IsProbabilityMeasure μ] (θ : DPTheory.HeterogeneousUserDP.Vec d),
  ∑ j, ∫ (y : ℝ), min 1 |y - θ j| ∂MeasureTheory.Measure.map (Function.eval j) μ ≤
    √↑d *
      ∫ (y : DPTheory.HeterogeneousUserDP.Vec d),
        min √↑d √(DPTheory.HeterogeneousUserDP.sqDist y θ) ∂μ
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

### `DPTheory.HeterogeneousUserDP.dyadicCharge` (`theorem`, L3788)

```lean
theorem DPTheory.HeterogeneousUserDP.dyadicCharge :
∀ {ι : Type} [inst : Fintype ι] {J : ℕ} [DecidableEq ι] [Nonempty ι] {U : Fin J → Finset ι}
  (owner : ι → Fin J) {ρ : Fin J → ℝ} {w r : ι → ℝ} {K B : ℝ},
  0 < K →
    0 ≤ B →
      (∀ (j : Fin J), K ≤ ↑(U j).card) →
        (∀ (i : ι), 0 ≤ w i) →
          (∀ (i : ι), w i * r i ≤ B) →
            (∀ i ∈ U (owner i), ρ (owner i) ≤ √2 * r i) →
              (∀ i ∉ U (owner i), ρ (owner i) ≤ √2 * r i / ↑(Fintype.card ι)) →
                6 * B + ∑ i, w i * (17 * ρ (owner i) / ↑(U (owner i)).card) ≤
                  (6 + 17 * √2 * (↑J + 1 / K)) * B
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

### `DPTheory.HeterogeneousUserDP.gdOutputPrivacy` (`theorem`, L3849)

```lean
theorem DPTheory.HeterogeneousUserDP.gdOutputPrivacy :
∀ {J d : ℕ} {X : Type} {n : ℕ} {ε δ : ℝ} {Adj : X → X → Prop}
  {M : X → MeasureTheory.Measure (DPTheory.HeterogeneousUserDP.Full d n (n * J))},
  DPTheory.ProbApproxDP M Adj ε δ →
    ∀
      {step :
        DPTheory.HeterogeneousUserDP.Vec d →
          DPTheory.HeterogeneousUserDP.Vec d → DPTheory.HeterogeneousUserDP.Vec d},
      Measurable (Function.uncurry step) →
        ∀ (h : DPTheory.HeterogeneousUserDP.Vec d),
          DPTheory.ProbApproxDP
            (fun x =>
              MeasureTheory.Measure.map (DPTheory.HeterogeneousUserDP.gdOutput n J step h) (M x))
            Adj ε δ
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

## 5. Index of Remaining Public Declarations (0)

_None._
