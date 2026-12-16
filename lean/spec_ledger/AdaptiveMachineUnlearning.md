# Kernel SpecAudit Ledger: `AdaptiveMachineUnlearning.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/AdaptiveMachineUnlearning.lean` |
| Module | `DPTheory.Papers.AdaptiveMachineUnlearning` |
| SHA-256 | `be26190593e6fb53c1ce23529528fed51af75f0b64e0dd683f4f48f2d113ee9a` |
| Line Count | 1,770 |
| Total Local Kernel Declarations | 252 |
| User-Visible Declarations | 150 (150 public, 0 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 0 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 53 / 53 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 2 |
| Negative-Control / Anti-Gaming Theorems | 3 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (61)

### `DPTheory.AdaptiveMachineUnlearning.Certified` (`def`, L69)

```lean
def DPTheory.AdaptiveMachineUnlearning.Certified :
{Y : Type} →
  [inst : MeasurableSpace Y] → MeasureTheory.Measure Y → MeasureTheory.Measure Y → ℝ → ℝ → Prop
:=
fun {Y} [MeasurableSpace Y] actual fresh ε δ =>
  DPTheory.ProbApproxDP (fun b => if b = true then actual else fresh) (fun x x_1 => True) ε δ
```

### `DPTheory.AdaptiveMachineUnlearning.Conditional` (`def`, L83)

```lean
def DPTheory.AdaptiveMachineUnlearning.Conditional :
{Y : Type} →
  [inst : MeasurableSpace Y] →
    {H : Type} → (H → MeasureTheory.Measure Y) → (H → MeasureTheory.Measure Y) → ℝ → ℝ → Prop
:=
fun {Y} [MeasurableSpace Y] {H} actual fresh ε δ =>
  ∀ (h : H), DPTheory.AdaptiveMachineUnlearning.Certified (actual h) (fresh h) ε δ
```

### `DPTheory.AdaptiveMachineUnlearning.Joint` (`def`, L87)

```lean
def DPTheory.AdaptiveMachineUnlearning.Joint :
{Y : Type} →
  [inst : MeasurableSpace Y] →
    {D A : Type} → (A → D → MeasureTheory.Measure Y) → (D → D → Prop) → ℝ → ℝ → Prop
:=
fun {Y} [MeasurableSpace Y] {D A} law adj ε δ => ∀ (a : A), DPTheory.ProbApproxDP (law a) adj ε δ
```

### `DPTheory.AdaptiveMachineUnlearning.Data` (`abbrev`, L93)

```lean
abbrev DPTheory.AdaptiveMachineUnlearning.Data :
Type → Type
:=
fun X => Finset (ℕ × X)
```

### `DPTheory.AdaptiveMachineUnlearning.Request` (`abbrev`, L94)

```lean
abbrev DPTheory.AdaptiveMachineUnlearning.Request :
Type → Type
:=
fun X => Bool × ℕ × X
```

### `DPTheory.AdaptiveMachineUnlearning.bucket` (`def`, L96)

```lean
def DPTheory.AdaptiveMachineUnlearning.bucket :
(K : ℕ) → [NeZero K] → ℕ → Fin K
:=
fun K [NeZero K] i => ⟨i % K, ⋯⟩
```

### `DPTheory.AdaptiveMachineUnlearning.shard` (`def`, L98)

```lean
def DPTheory.AdaptiveMachineUnlearning.shard :
{X : Type} →
  {K : ℕ} → [NeZero K] → DPTheory.AdaptiveMachineUnlearning.Data X → Fin K → Finset (ℕ × X)
:=
fun {X} {K} [NeZero K] s k => {r ∈ s | DPTheory.AdaptiveMachineUnlearning.bucket K r.1 = k}
```

### `DPTheory.AdaptiveMachineUnlearning.edit` (`def`, L100)

```lean
def DPTheory.AdaptiveMachineUnlearning.edit :
{X : Type} →
  [DecidableEq X] →
    DPTheory.AdaptiveMachineUnlearning.Data X →
      DPTheory.AdaptiveMachineUnlearning.Request X → DPTheory.AdaptiveMachineUnlearning.Data X
:=
fun {X} [DecidableEq X] s u => if u.1 = true then insert u.2 s else Finset.erase s u.2
```

### `DPTheory.AdaptiveMachineUnlearning.State` (`abbrev`, L111)

```lean
abbrev DPTheory.AdaptiveMachineUnlearning.State :
ℕ → Type → Type → Type
:=
fun K X W => DPTheory.AdaptiveMachineUnlearning.Data X × (Fin K → W)
```

### `DPTheory.AdaptiveMachineUnlearning.train` (`def`, L115)

```lean
def DPTheory.AdaptiveMachineUnlearning.train :
{X W : Type} →
  (DPTheory.AdaptiveMachineUnlearning.Data X → W) →
    (K : ℕ) →
      [NeZero K] →
        DPTheory.AdaptiveMachineUnlearning.Data X → DPTheory.AdaptiveMachineUnlearning.State K X W
:=
fun {X W} solve K [NeZero K] s => (s, fun k => solve (DPTheory.AdaptiveMachineUnlearning.shard s k))
```

### `DPTheory.AdaptiveMachineUnlearning.update` (`def`, L118)

```lean
def DPTheory.AdaptiveMachineUnlearning.update :
{X W : Type} →
  [DecidableEq X] →
    {K : ℕ} →
      [NeZero K] →
        (DPTheory.AdaptiveMachineUnlearning.Data X → W) →
          DPTheory.AdaptiveMachineUnlearning.State K X W →
            DPTheory.AdaptiveMachineUnlearning.Request X →
              DPTheory.AdaptiveMachineUnlearning.State K X W
:=
fun {X W} [DecidableEq X] {K} [NeZero K] solve st u =>
  have s := DPTheory.AdaptiveMachineUnlearning.edit st.1 u;
  have k := DPTheory.AdaptiveMachineUnlearning.bucket K u.2.1;
  (s, Function.update st.2 k (solve (DPTheory.AdaptiveMachineUnlearning.shard s k)))
```

### `DPTheory.AdaptiveMachineUnlearning.arrivals` (`def`, L151)

```lean
def DPTheory.AdaptiveMachineUnlearning.arrivals :
{X : Type} → {K : ℕ} → [NeZero K] → Fin K → List (DPTheory.AdaptiveMachineUnlearning.Request X) → ℕ
:=
fun {X} {K} [NeZero K] k us =>
  (List.filter (fun u => u.1 && decide (DPTheory.AdaptiveMachineUnlearning.bucket K u.2.1 = k))
      us).length
```

### `DPTheory.AdaptiveMachineUnlearning.pass` (`def`, L174)

```lean
def DPTheory.AdaptiveMachineUnlearning.pass :
{X A : Type} → (A → ℕ × X → A) → A → DPTheory.AdaptiveMachineUnlearning.Data X → A × ℕ
:=
fun {X A} step a s => List.foldl (fun p r => (step p.1 r, p.2 + 1)) (a, 0) (Finset.toList s)
```

### `DPTheory.AdaptiveMachineUnlearning.initialData` (`def`, L206)

```lean
def DPTheory.AdaptiveMachineUnlearning.initialData :
{X : Type} → [DecidableEq X] → (ℕ → X) → ℕ → DPTheory.AdaptiveMachineUnlearning.Data X
:=
fun {X} [DecidableEq X] x n => Finset.image (fun i => (i, x i)) (Finset.range n)
```

### `DPTheory.AdaptiveMachineUnlearning.prefixEvent` (`def`, L233)

```lean
def DPTheory.AdaptiveMachineUnlearning.prefixEvent :
{Y : Type} → {m : ℕ} → (Fin m → Set Y) → ℕ → Set (Fin m → Y)
:=
fun {Y} {m} s t => {z | ∀ (i : Fin m), ↑i < t → z i ∈ s i}
```

### `DPTheory.AdaptiveMachineUnlearning.ConditionalRounds` (`def`, L237)

```lean
def DPTheory.AdaptiveMachineUnlearning.ConditionalRounds :
{Y : Type} →
  [inst : MeasurableSpace Y] →
    {m : ℕ} → MeasureTheory.Measure (Fin m → Y) → (Fin m → MeasureTheory.Measure Y) → ℝ → ℝ → Prop
:=
fun {Y} [MeasurableSpace Y] {m} μ p ε δ =>
  ∀ (s : Fin m → Set Y),
    (∀ (i : Fin m), MeasurableSet (s i)) →
      ∀ (i : Fin m),
        ∃ q,
          DPTheory.AdaptiveMachineUnlearning.Certified q (p i) ε δ ∧
            μ (DPTheory.AdaptiveMachineUnlearning.prefixEvent s (↑i + 1)) =
              μ (DPTheory.AdaptiveMachineUnlearning.prefixEvent s ↑i) * q (s i)
```

### `DPTheory.AdaptiveMachineUnlearning.CommonSurvivors` (`def`, L327)

```lean
def DPTheory.AdaptiveMachineUnlearning.CommonSurvivors :
{D : Type} → (D → D → Prop) → D → D → Prop
:=
fun {D} drop x y => ∃ z, drop x z ∧ drop y z
```

### `DPTheory.AdaptiveMachineUnlearning.Signs` (`abbrev`, L346)

```lean
abbrev DPTheory.AdaptiveMachineUnlearning.Signs :
ℕ → Type
:=
fun k => Fin k → Bool
```

### `DPTheory.AdaptiveMachineUnlearning.Blocks` (`abbrev`, L347)

```lean
abbrev DPTheory.AdaptiveMachineUnlearning.Blocks :
ℕ → ℕ → Type
:=
fun k T => Fin T → DPTheory.AdaptiveMachineUnlearning.Signs k
```

### `DPTheory.AdaptiveMachineUnlearning.Bits` (`abbrev`, L348)

```lean
abbrev DPTheory.AdaptiveMachineUnlearning.Bits :
ℕ → Type
:=
fun B => Fin B → Bool
```

### `DPTheory.AdaptiveMachineUnlearning.signed` (`def`, L350)

```lean
def DPTheory.AdaptiveMachineUnlearning.signed :
ℝ → Bool → ℝ
:=
fun a b => if b = true then a else -a
```

### `DPTheory.AdaptiveMachineUnlearning.cap` (`def`, L352)

```lean
def DPTheory.AdaptiveMachineUnlearning.cap :
{Y : Type} → {k : ℕ} → (Y → Fin k → ℝ) → DPTheory.AdaptiveMachineUnlearning.Signs k → Set Y
:=
fun {Y} {k} v w => {y | √↑k / 2 < ∑ j, DPTheory.AdaptiveMachineUnlearning.signed (v y j) (w j)}
```

### `DPTheory.AdaptiveMachineUnlearning.score` (`def`, L419)

```lean
def DPTheory.AdaptiveMachineUnlearning.score :
{Y : Type} →
  [inst : MeasurableSpace Y] →
    {k T B : ℕ} →
      (Y → Fin k → ℝ) →
        (DPTheory.AdaptiveMachineUnlearning.Bits B → Fin T → MeasureTheory.Measure Y) →
          DPTheory.AdaptiveMachineUnlearning.Blocks k T →
            DPTheory.AdaptiveMachineUnlearning.Bits B → ℝ
:=
fun {Y} [MeasurableSpace Y] {k T B} v dec w b =>
  ∑ i, (dec b i).real (DPTheory.AdaptiveMachineUnlearning.cap v (w i))
```

### `DPTheory.AdaptiveMachineUnlearning.avg` (`def`, L444)

```lean
def DPTheory.AdaptiveMachineUnlearning.avg :
{S : Type} → [Fintype S] → PMF S → (S → ℝ) → ℝ
:=
fun {S} [Fintype S] p f => ∑ s, (p s).toReal * f s
```

### `DPTheory.AdaptiveMachineUnlearning.Triple` (`abbrev`, L561)

```lean
abbrev DPTheory.AdaptiveMachineUnlearning.Triple :
Type
:=
Bool × Bool × Bool
```

### `DPTheory.AdaptiveMachineUnlearning.pair` (`def`, L566)

```lean
def DPTheory.AdaptiveMachineUnlearning.pair :
{A C : Type} → PMF A → PMF C → PMF (A × C)
:=
fun {A C} p q => p.bind fun a => PMF.map (fun c => (a, c)) q
```

### `DPTheory.AdaptiveMachineUnlearning.node` (`def`, L577)

```lean
def DPTheory.AdaptiveMachineUnlearning.node :
Bool → PMF Bool
:=
fun b => DPTheory.rrBoolPMF (Real.log (4 / 3)) b
```

### `DPTheory.AdaptiveMachineUnlearning.treeNodes` (`def`, L579)

```lean
def DPTheory.AdaptiveMachineUnlearning.treeNodes :
DPTheory.AdaptiveMachineUnlearning.Triple → PMF (Bool × Bool × Bool × Bool)
:=
fun x =>
  DPTheory.AdaptiveMachineUnlearning.pair (DPTheory.AdaptiveMachineUnlearning.node x.2.2)
    (DPTheory.AdaptiveMachineUnlearning.pair
      (DPTheory.AdaptiveMachineUnlearning.node (x.1 ^^ x.2.1))
      (DPTheory.AdaptiveMachineUnlearning.pair (DPTheory.AdaptiveMachineUnlearning.node x.2.1)
        (DPTheory.AdaptiveMachineUnlearning.node false)))
```

### `DPTheory.AdaptiveMachineUnlearning.publish` (`def`, L582)

```lean
def DPTheory.AdaptiveMachineUnlearning.publish :
Bool × DPTheory.AdaptiveMachineUnlearning.Triple → DPTheory.AdaptiveMachineUnlearning.Triple
:=
fun z => (z.1 ^^ z.2.1, z.1 ^^ z.2.2.1, z.1 ^^ z.2.2.2)
```

### `DPTheory.AdaptiveMachineUnlearning.tree` (`def`, L585)

```lean
def DPTheory.AdaptiveMachineUnlearning.tree :
DPTheory.AdaptiveMachineUnlearning.Triple → PMF DPTheory.AdaptiveMachineUnlearning.Triple
:=
fun x =>
  PMF.map DPTheory.AdaptiveMachineUnlearning.publish
    (DPTheory.AdaptiveMachineUnlearning.treeNodes x)
```

### `DPTheory.AdaptiveMachineUnlearning.treeBudget` (`def`, L587)

```lean
def DPTheory.AdaptiveMachineUnlearning.treeBudget :
ℝ
:=
Real.log (4 / 3) + (Real.log (4 / 3) + (Real.log (4 / 3) + 0))
```

### `DPTheory.AdaptiveMachineUnlearning.freshParity` (`def`, L608)

```lean
def DPTheory.AdaptiveMachineUnlearning.freshParity :
Bool → PMF Bool
:=
fun x =>
  (DPTheory.AdaptiveMachineUnlearning.node x).bind fun b =>
    PMF.map (fun c => b ^^ c) (DPTheory.AdaptiveMachineUnlearning.node false)
```

### `DPTheory.AdaptiveMachineUnlearning.firstTwo` (`def`, L647)

```lean
def DPTheory.AdaptiveMachineUnlearning.firstTwo :
DPTheory.AdaptiveMachineUnlearning.Triple → PMF (Bool × Bool)
:=
fun x => PMF.map (fun y => (y.1, y.2.1)) (DPTheory.AdaptiveMachineUnlearning.tree x)
```

### `DPTheory.AdaptiveMachineUnlearning.zeros` (`def`, L649)

```lean
def DPTheory.AdaptiveMachineUnlearning.zeros :
DPTheory.AdaptiveMachineUnlearning.Triple
:=
(false, false, false)
```

### `DPTheory.AdaptiveMachineUnlearning.gate` (`def`, L694)

```lean
def DPTheory.AdaptiveMachineUnlearning.gate :
ℝ → ℝ
:=
fun t => if t ≤ 0 then 0 else if t < 1 / 4 then 16 * t ^ 3 - 32 * t ^ 4 else t - 1 / 8
```

### `DPTheory.AdaptiveMachineUnlearning.correlation` (`def`, L715)

```lean
def DPTheory.AdaptiveMachineUnlearning.correlation :
{Y : Type} → {k : ℕ} → (Y → Fin k → ℝ) → DPTheory.AdaptiveMachineUnlearning.Signs k → Y → ℝ
:=
fun {Y} {k} v w y => (∑ j, DPTheory.AdaptiveMachineUnlearning.signed (v y j) (w j)) / √↑k
```

### `DPTheory.AdaptiveMachineUnlearning.selectorRisk` (`def`, L731)

```lean
def DPTheory.AdaptiveMachineUnlearning.selectorRisk :
{Y : Type} →
  {k T : ℕ} →
    (Y → Fin T → ℝ) →
      (Y → Fin k → ℝ) → DPTheory.AdaptiveMachineUnlearning.Blocks k T → Fin T → Y → ℝ
:=
fun {Y} {k T} u v w i y =>
  (-u y i +
        (∑ j,
            DPTheory.AdaptiveMachineUnlearning.gate
              (u y j - 1 / 2 - DPTheory.AdaptiveMachineUnlearning.correlation v (w j) y / 4)) /
          8 +
      63 / 64) /
    (3 * ↑T - 1)
```

### `DPTheory.AdaptiveMachineUnlearning.sparse` (`def`, L849)

```lean
def DPTheory.AdaptiveMachineUnlearning.sparse :
{n : ℕ} → Bool → (Fin n → Bool) → Fin n → Option Bool
:=
fun {n} b x i => if x i = true then some b else none
```

### `DPTheory.AdaptiveMachineUnlearning.mistakes` (`def`, L869)

```lean
def DPTheory.AdaptiveMachineUnlearning.mistakes :
{Y : Type} →
  [inst : MeasurableSpace Y] →
    {n m : ℕ} →
      ((Fin n → Option Bool) → Fin m → MeasureTheory.Measure Y) → Set Y → (Fin n → Bool) → ℝ
:=
fun {Y} [MeasurableSpace Y] {n m} p e x =>
  ∑ i,
    (1 - (p (DPTheory.AdaptiveMachineUnlearning.sparse true x) i).real e +
      (p (DPTheory.AdaptiveMachineUnlearning.sparse false x) i).real e)
```

### `DPTheory.AdaptiveMachineUnlearning.reads` (`def`, L931)

```lean
def DPTheory.AdaptiveMachineUnlearning.reads :
{B : ℕ} →
  (DPTheory.AdaptiveMachineUnlearning.Blocks 64 128 →
      PMF (DPTheory.AdaptiveMachineUnlearning.Bits B)) →
    (DPTheory.AdaptiveMachineUnlearning.Bits B →
        Fin 128 → PMF (DPTheory.AdaptiveMachineUnlearning.Signs 64)) →
      Prop
:=
fun {B} enc dec =>
  ∀ (w : DPTheory.AdaptiveMachineUnlearning.Blocks 64 128) (i : Fin 128),
    ((enc w).bind fun b => dec b i) = PMF.pure (w i)
```

### `DPTheory.AdaptiveMachineUnlearning.total` (`def`, L979)

```lean
def DPTheory.AdaptiveMachineUnlearning.total :
{X : Type} → (X → ℝ) → DPTheory.AdaptiveMachineUnlearning.Data X → ℝ
:=
fun {X} z s => ∑ r ∈ s, z r.2
```

### `DPTheory.AdaptiveMachineUnlearning.mean` (`def`, L981)

```lean
def DPTheory.AdaptiveMachineUnlearning.mean :
{X : Type} → (X → ℝ) → DPTheory.AdaptiveMachineUnlearning.Data X → ℝ
:=
fun {X} z s => DPTheory.AdaptiveMachineUnlearning.total z s / ↑(Finset.card s)
```

### `DPTheory.AdaptiveMachineUnlearning.disaMean` (`def`, L983)

```lean
def DPTheory.AdaptiveMachineUnlearning.disaMean :
{X : Type} → (K : ℕ) → [NeZero K] → (X → ℝ) → DPTheory.AdaptiveMachineUnlearning.Data X → ℝ
:=
fun {X} K [NeZero K] z s =>
  (∑ k, DPTheory.AdaptiveMachineUnlearning.mean z (DPTheory.AdaptiveMachineUnlearning.shard s k)) /
    ↑K
```

### `DPTheory.AdaptiveMachineUnlearning.indexed` (`def`, L1152)

```lean
def DPTheory.AdaptiveMachineUnlearning.indexed :
{X : Type} → {n : ℕ} → (Fin n → X) → X → ℕ → X
:=
fun {X} {n} x fallback i => if h : i < n then x ⟨i, h⟩ else fallback
```

### `DPTheory.AdaptiveMachineUnlearning.deletes` (`def`, L1189)

```lean
def DPTheory.AdaptiveMachineUnlearning.deletes :
{n : ℕ} → {X : Type} → ℕ → (Fin n → Option X) → (Fin n → Option X) → Prop
:=
fun {n} {X} m s t => ∃ I, I.card ≤ m ∧ t = fun i => if i ∈ I then none else s i
```

### `DPTheory.AdaptiveMachineUnlearning.errorPair` (`def`, L1276)

```lean
def DPTheory.AdaptiveMachineUnlearning.errorPair :
{Y : Type} →
  [inst : MeasurableSpace Y] →
    {n : ℕ} → ((Fin n → Option Bool) → MeasureTheory.Measure Y) → Set Y → (Fin n → Bool) → ℝ
:=
fun {Y} [MeasurableSpace Y] {n} base e x =>
  1 - (base (DPTheory.AdaptiveMachineUnlearning.sparse true x)).real e +
    (base (DPTheory.AdaptiveMachineUnlearning.sparse false x)).real e
```

### `DPTheory.AdaptiveMachineUnlearning.clip` (`def`, L1332)

```lean
def DPTheory.AdaptiveMachineUnlearning.clip :
ℝ → ℝ
:=
fun x => max (-1) (min 1 x)
```

### `DPTheory.AdaptiveMachineUnlearning.scalarLoss` (`def`, L1334)

```lean
def DPTheory.AdaptiveMachineUnlearning.scalarLoss :
Bool → ℝ → ℝ → ℝ
:=
fun stationary η x =>
  if stationary = true then |DPTheory.AdaptiveMachineUnlearning.clip x - η|
  else η * (1 - DPTheory.AdaptiveMachineUnlearning.clip x)
```

### `DPTheory.AdaptiveMachineUnlearning.pairedRisk` (`def`, L1364)

```lean
def DPTheory.AdaptiveMachineUnlearning.pairedRisk :
{n : ℕ} → Bool → ℝ → ((Fin n → Option Bool) → MeasureTheory.Measure ℝ) → (Fin n → Bool) → ℝ
:=
fun {n} stationary η p x =>
  ∫ (y : ℝ),
      DPTheory.AdaptiveMachineUnlearning.scalarLoss stationary η
        y ∂p (DPTheory.AdaptiveMachineUnlearning.sparse true x) +
    ∫ (y : ℝ),
      DPTheory.AdaptiveMachineUnlearning.scalarLoss stationary η
        (-y) ∂p (DPTheory.AdaptiveMachineUnlearning.sparse false x)
```

### `DPTheory.AdaptiveMachineUnlearning.slot` (`def`, L1427)

```lean
def DPTheory.AdaptiveMachineUnlearning.slot :
{N : ℕ} → ℕ → Fin (N + 1) → Fin (N + 1)
:=
fun {N} l t => if ↑t / 2 ^ l % 2 = 1 then ⟨↑t / 2 ^ l, ⋯⟩ else 0
```

### `DPTheory.AdaptiveMachineUnlearning.nodeAt` (`def`, L1433)

```lean
def DPTheory.AdaptiveMachineUnlearning.nodeAt :
{N : ℕ} → ℕ → Fin N → Fin (N + 1)
:=
fun {N} l i => ⟨↑i / 2 ^ l + 1, ⋯⟩
```

### `DPTheory.AdaptiveMachineUnlearning.nodeSum` (`def`, L1462)

```lean
def DPTheory.AdaptiveMachineUnlearning.nodeSum :
{n N : ℕ} → (Fin n → Fin N) → ℕ → Fin (N + 1) → (Fin n → ℤ) → ℤ
:=
fun {n N} leaf l j x =>
  ∑ i, if DPTheory.AdaptiveMachineUnlearning.nodeAt l (leaf i) = j then x i else 0
```

### `DPTheory.AdaptiveMachineUnlearning.replaceOne` (`def`, L1478)

```lean
def DPTheory.AdaptiveMachineUnlearning.replaceOne :
{n : ℕ} → (Fin n → ℤ) → (Fin n → ℤ) → Prop
:=
fun {n} x y => ∃ i, |x i - y i| ≤ 2 ∧ ∀ (j : Fin n), j ≠ i → x j = y j
```

### `DPTheory.AdaptiveMachineUnlearning.noisyNode` (`def`, L1483)

```lean
def DPTheory.AdaptiveMachineUnlearning.noisyNode :
{ε : ℝ} → 0 < ε → ℤ → MeasureTheory.Measure ℤ
:=
fun {ε} hε z =>
  (DPTheory.discLapMech id 2 DPTheory.AdaptiveMachineUnlearning.noisyNode._proof_1 ε hε z).toMeasure
```

### `DPTheory.AdaptiveMachineUnlearning.noisyLevel` (`def`, L1488)

```lean
def DPTheory.AdaptiveMachineUnlearning.noisyLevel :
{n N : ℕ} →
  {ε : ℝ} → 0 < ε → (Fin n → Fin N) → ℕ → (Fin n → ℤ) → MeasureTheory.Measure (Fin (N + 1) → ℤ)
:=
fun {n N} {ε} hε leaf l x =>
  MeasureTheory.Measure.pi fun j =>
    DPTheory.AdaptiveMachineUnlearning.noisyNode hε
      (DPTheory.AdaptiveMachineUnlearning.nodeSum leaf l j x)
```

### `DPTheory.AdaptiveMachineUnlearning.noisyTree` (`def`, L1516)

```lean
def DPTheory.AdaptiveMachineUnlearning.noisyTree :
{n N : ℕ} →
  {ε : ℝ} →
    0 < ε →
      (h : ℕ) → (Fin n → Fin N) → (Fin n → ℤ) → MeasureTheory.Measure (Fin h → Fin (N + 1) → ℤ)
:=
fun {n N} {ε} hε h leaf x =>
  MeasureTheory.Measure.pi fun l => DPTheory.AdaptiveMachineUnlearning.noisyLevel hε leaf (↑l) x
```

### `DPTheory.AdaptiveMachineUnlearning.releases` (`def`, L1523)

```lean
def DPTheory.AdaptiveMachineUnlearning.releases :
{N h : ℕ} → (Fin h → Fin (N + 1) → ℤ) → Fin (N + 1) → ℤ
:=
fun {N h} z t => ∑ l, z l (DPTheory.AdaptiveMachineUnlearning.slot (↑l) t)
```

### `DPTheory.AdaptiveMachineUnlearning.noiseLaw` (`def`, L1535)

```lean
def DPTheory.AdaptiveMachineUnlearning.noiseLaw :
{ε : ℝ} → 0 < ε → MeasureTheory.Measure ℤ
:=
fun {ε} hε => (DPTheory.discLapPMF (ε / ↑2) ⋯).toMeasure
```

### `DPTheory.AdaptiveMachineUnlearning.paddedFresh` (`def`, L1540)

```lean
def DPTheory.AdaptiveMachineUnlearning.paddedFresh :
{ε : ℝ} → 0 < ε → ℕ → ℤ → MeasureTheory.Measure ℤ
:=
fun {ε} hε h s =>
  MeasureTheory.Measure.map (fun v => s + ∑ l, v l)
    (MeasureTheory.Measure.pi fun x => DPTheory.AdaptiveMachineUnlearning.noiseLaw hε)
```

### `DPTheory.AdaptiveMachineUnlearning.largest` (`def`, L1582)

```lean
def DPTheory.AdaptiveMachineUnlearning.largest :
{X : Type} → (K : ℕ) → [NeZero K] → DPTheory.AdaptiveMachineUnlearning.Data X → Fin K
:=
fun {X} K [NeZero K] s => Classical.choose ⋯
```

### `DPTheory.AdaptiveMachineUnlearning.maxRelease` (`def`, L1585)

```lean
def DPTheory.AdaptiveMachineUnlearning.maxRelease :
{K : ℕ} → [NeZero K] → {X W : Type} → DPTheory.AdaptiveMachineUnlearning.State K X W → W
:=
fun {K} [NeZero K] {X W} st => st.2 (DPTheory.AdaptiveMachineUnlearning.largest K st.1)
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (20)

### `DPTheory.AdaptiveMachineUnlearning.disa_conditional` (`theorem`, L137)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.disa_conditional :
∀ {X W O : Type} [inst : DecidableEq X] {K : ℕ} [inst_1 : NeZero K]
  (solve : DPTheory.AdaptiveMachineUnlearning.Data X → W) {H : Type}
  [inst_2 : MeasurableSpace (DPTheory.AdaptiveMachineUnlearning.State K X W × O)]
  (release : DPTheory.AdaptiveMachineUnlearning.State K X W → O)
  (initial : H → DPTheory.AdaptiveMachineUnlearning.Data X)
  (requests : H → List (DPTheory.AdaptiveMachineUnlearning.Request X)),
  DPTheory.AdaptiveMachineUnlearning.Conditional
    (fun h =>
      have st :=
        List.foldl (DPTheory.AdaptiveMachineUnlearning.update solve)
          (DPTheory.AdaptiveMachineUnlearning.train solve K (initial h)) (requests h);
      MeasureTheory.Measure.dirac (st, release st))
    (fun h =>
      have st :=
        DPTheory.AdaptiveMachineUnlearning.train solve K
          (List.foldl DPTheory.AdaptiveMachineUnlearning.edit (initial h) (requests h));
      MeasureTheory.Measure.dirac (st, release st))
    0 0
```

### `DPTheory.AdaptiveMachineUnlearning.joint_sqrt_penalty` (`theorem`, L272)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.joint_sqrt_penalty :
∀ {Y : Type} [inst : MeasurableSpace Y] {m : ℕ} {D : Type}
  {law : D → MeasureTheory.Measure (Fin m → Y)} {adj : D → D → Prop} {ε : ℝ},
  DPTheory.ProbPureDP law adj ε →
    ∀ (p : D → Fin m → MeasureTheory.Measure Y)
      [∀ (x : D) (i : Fin m), MeasureTheory.IsProbabilityMeasure (p x i)],
      (∀ (x : D), DPTheory.AdaptiveMachineUnlearning.ConditionalRounds (law x) (p x) 0 0) →
        ∀ {x y : D}, adj x y → adj y x → 4 * (∑ i, DPTheory.tvProb (p x i) (p y i)) ^ 2 ≤ ↑m * ε ^ 2
```

### `DPTheory.AdaptiveMachineUnlearning.chain_close` (`theorem`, L299)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.chain_close :
∀ {Y : Type} [inst : MeasurableSpace Y] {μ ν ρ : MeasureTheory.Measure Y} {a b c d : ℝ},
  DPTheory.EpsDeltaClose μ ν a b →
    DPTheory.EpsDeltaClose ν ρ c d →
      0 ≤ b → 0 ≤ d → DPTheory.EpsDeltaClose μ ρ (a + c) (b + Real.exp a * d)
```

### `DPTheory.AdaptiveMachineUnlearning.transfer_joint` (`theorem`, L309)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.transfer_joint :
∀ {Y : Type} [inst : MeasurableSpace Y] {D : Type} [Nonempty D]
  {law fresh : D → MeasureTheory.Measure Y} {adj : D → D → Prop} {ε δ c d : ℝ},
  DPTheory.ProbApproxDP law adj ε δ →
    DPTheory.AdaptiveMachineUnlearning.Conditional law fresh c d →
      DPTheory.ProbApproxDP fresh adj (ε + 2 * c) (Real.exp c * δ + (1 + Real.exp (c + ε)) * d)
```

### `DPTheory.AdaptiveMachineUnlearning.zero_update_dp` (`theorem`, L330)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.zero_update_dp :
∀ {Y : Type} [inst : MeasurableSpace Y] {D : Type} {base : D → MeasureTheory.Measure Y}
  [∀ (x : D), MeasureTheory.IsProbabilityMeasure (base x)] {drop : D → D → Prop} {ε δ : ℝ},
  0 ≤ ε →
    0 ≤ δ →
      (∀ (x z : D), drop x z → DPTheory.AdaptiveMachineUnlearning.Certified (base x) (base z) ε δ) →
        DPTheory.ProbApproxDP base (DPTheory.AdaptiveMachineUnlearning.CommonSurvivors drop) (2 * ε)
          ((1 + Real.exp ε) * δ)
```

### `DPTheory.AdaptiveMachineUnlearning.storage_bits` (`theorem`, L500)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.storage_bits :
∀ {Y : Type} [inst : MeasurableSpace Y] {k T B : ℕ} {S : Type} [inst_1 : Fintype S]
  (v : Y → Fin k → ℝ),
  (∀ (y : Y), ∑ j, v y j ^ 2 ≤ 1) →
    (∀ (w : DPTheory.AdaptiveMachineUnlearning.Signs k),
        MeasurableSet (DPTheory.AdaptiveMachineUnlearning.cap v w)) →
      ∀ (p : PMF S)
        (enc :
          DPTheory.AdaptiveMachineUnlearning.Blocks k T →
            S → PMF (DPTheory.AdaptiveMachineUnlearning.Bits B))
        (dec : S → DPTheory.AdaptiveMachineUnlearning.Bits B → Fin T → PMF Y)
        (fresh :
          DPTheory.AdaptiveMachineUnlearning.Blocks k T → Fin T → S → MeasureTheory.Measure Y)
        [∀ (w : DPTheory.AdaptiveMachineUnlearning.Blocks k T) (i : Fin T) (s : S),
            MeasureTheory.IsProbabilityMeasure (fresh w i s)]
        {ε δ : ℝ},
        δ ≤ 1 / 4 →
          40 * Real.exp ε ≤ 2 * ↑k →
            (∀ (w : DPTheory.AdaptiveMachineUnlearning.Blocks k T) (i : Fin T),
                DPTheory.AdaptiveMachineUnlearning.Conditional
                  (fun s => ((enc w s).bind fun b => dec s b i).toMeasure) (fresh w i) ε δ) →
              (∀ (w : DPTheory.AdaptiveMachineUnlearning.Blocks k T) (i : Fin T),
                  0.89 ≤
                    DPTheory.AdaptiveMachineUnlearning.avg p fun s =>
                      (fresh w i s).real (DPTheory.AdaptiveMachineUnlearning.cap v (w i))) →
                Real.exp (-ε) * (2 * ↑k) / 40 * ↑T ≤ ↑B
```

### `DPTheory.AdaptiveMachineUnlearning.pair_dp` (`theorem`, L569)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.pair_dp :
∀ {D A C : Type} [inst : MeasurableSpace A] [DiscreteMeasurableSpace A] [inst_2 : MeasurableSpace C]
  [DiscreteMeasurableSpace C] {adj : D → D → Prop} {p : D → PMF A} {q : D → PMF C} {a b : ℝ},
  DPTheory.PureDP (fun x => (p x).toMeasure) adj a →
    DPTheory.PureDP (fun x => (q x).toMeasure) adj b →
      DPTheory.PureDP (fun x => (DPTheory.AdaptiveMachineUnlearning.pair (p x) (q x)).toMeasure) adj
        (a + b)
```

### `DPTheory.AdaptiveMachineUnlearning.tree_joint` (`theorem`, L596)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.tree_joint :
DPTheory.ProbPureDP (fun x => (DPTheory.AdaptiveMachineUnlearning.tree x).toMeasure)
  (fun x x_1 => True) DPTheory.AdaptiveMachineUnlearning.treeBudget
```

### `DPTheory.AdaptiveMachineUnlearning.storage_risk` (`theorem`, L764)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.storage_risk :
∀ {Y : Type} [inst : MeasurableSpace Y] {k T B : ℕ} {S : Type} [inst_1 : Fintype S],
  0 < k →
    ∀ (u : Y → Fin T → ℝ) (v : Y → Fin k → ℝ),
      (∀ (y : Y) (i : Fin T), u y i ≤ 1) →
        (∀ (y : Y), ∑ j, v y j ^ 2 ≤ 1) →
          (∀ (w : DPTheory.AdaptiveMachineUnlearning.Signs k),
              MeasurableSet (DPTheory.AdaptiveMachineUnlearning.cap v w)) →
            ∀ (p : PMF S)
              (enc :
                DPTheory.AdaptiveMachineUnlearning.Blocks k T →
                  S → PMF (DPTheory.AdaptiveMachineUnlearning.Bits B))
              (dec : S → DPTheory.AdaptiveMachineUnlearning.Bits B → Fin T → PMF Y)
              (fresh :
                DPTheory.AdaptiveMachineUnlearning.Blocks k T → Fin T → S → MeasureTheory.Measure Y)
              [∀ (w : DPTheory.AdaptiveMachineUnlearning.Blocks k T) (i : Fin T) (s : S),
                  MeasureTheory.IsProbabilityMeasure (fresh w i s)]
              {ε δ α : ℝ},
              δ ≤ 1 / 4 →
                40 * Real.exp ε ≤ 2 * ↑k →
                  (∀ (w : DPTheory.AdaptiveMachineUnlearning.Blocks k T) (i : Fin T),
                      DPTheory.AdaptiveMachineUnlearning.Conditional
                        (fun s => ((enc w s).bind fun b => dec s b i).toMeasure) (fresh w i) ε δ) →
                    (∀ (w : DPTheory.AdaptiveMachineUnlearning.Blocks k T) (i : Fin T) (s : S),
                        MeasureTheory.Integrable
                          (DPTheory.AdaptiveMachineUnlearning.selectorRisk u v w i) (fresh w i s)) →
                      (∀ (w : DPTheory.AdaptiveMachineUnlearning.Blocks k T) (i : Fin T),
                          (DPTheory.AdaptiveMachineUnlearning.avg p fun s =>
                              ∫ (y : Y),
                                DPTheory.AdaptiveMachineUnlearning.selectorRisk u v w i
                                  y ∂fresh w i s) ≤
                            α) →
                        3840 * ↑T * α ≤ 1 → Real.exp (-ε) * (2 * ↑k) / 40 * ↑T ≤ ↑B
```

### `DPTheory.AdaptiveMachineUnlearning.square_regime` (`theorem`, L823)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.square_regime :
∀ (K : ℕ) [inst : NeZero K],
  2 < K →
    ∀ (x : ℕ → Bool) (us : List (DPTheory.AdaptiveMachineUnlearning.Request Bool)) (k : Fin K),
      DPTheory.AdaptiveMachineUnlearning.arrivals k us ≤ K →
        have s := DPTheory.AdaptiveMachineUnlearning.initialData x (K * K);
        have step := fun a r => if r.2 = true then a + 1 else a;
        have solver := fun t => (DPTheory.AdaptiveMachineUnlearning.pass step 0 t).1;
        List.foldl (DPTheory.AdaptiveMachineUnlearning.update solver)
              (DPTheory.AdaptiveMachineUnlearning.train solver K s) us =
            DPTheory.AdaptiveMachineUnlearning.train solver K
              (List.foldl DPTheory.AdaptiveMachineUnlearning.edit s us) ∧
          (DPTheory.AdaptiveMachineUnlearning.pass step 0
                  (DPTheory.AdaptiveMachineUnlearning.shard
                    (List.foldl DPTheory.AdaptiveMachineUnlearning.edit s us) k)).2 ≤
              2 * K ∧
            2 * K < K * K
```

### `DPTheory.AdaptiveMachineUnlearning.joint_sparse_lower` (`theorem`, L873)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.joint_sparse_lower :
∀ {Y : Type} [inst : MeasurableSpace Y] {n m : ℕ} (μ : MeasureTheory.Measure Bool)
  [MeasureTheory.IsProbabilityMeasure μ]
  {law : (Fin n → Option Bool) → MeasureTheory.Measure (Fin m → Y)} {ε : ℝ},
  DPTheory.ProbPureDP law DPTheory.HammingAdj ε →
    ∀ (p : (Fin n → Option Bool) → Fin m → MeasureTheory.Measure Y)
      [∀ (x : Fin n → Option Bool) (i : Fin m), MeasureTheory.IsProbabilityMeasure (p x i)],
      (∀ (x : Fin n → Option Bool),
          DPTheory.AdaptiveMachineUnlearning.ConditionalRounds (law x) (p x) 0 0) →
        ∀ {e : Set Y},
          MeasurableSet e →
            ↑n * μ.real {true} * ε ≤ √↑m →
              ↑m / 2 ≤
                ∫ (x : Fin n → Bool),
                  DPTheory.AdaptiveMachineUnlearning.mistakes p e
                    x ∂MeasureTheory.Measure.pi fun x => μ
```

### `DPTheory.AdaptiveMachineUnlearning.adaptive_quadratic_risk` (`theorem`, L1155)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.adaptive_quadratic_risk :
∀ {X : Type} [inst : DecidableEq X] {K : ℕ} [inst_1 : NeZero K] [Fintype X]
  [inst_3 : MeasurableSpace X] [MeasurableSingletonClass X] {q m : ℕ},
  0 < q →
    ∀ (μ : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure μ] (z : X → ℝ),
      (∀ (x : X), |z x| ≤ 1) →
        ∀ (fallback : X)
          (adv : (Fin (K * q) → X) → List (DPTheory.AdaptiveMachineUnlearning.Request X)),
          (∀ (x : Fin (K * q) → X), (adv x).length ≤ m) →
            (∫ (x : Fin (K * q) → X),
                (DPTheory.AdaptiveMachineUnlearning.disaMean K z
                        (List.foldl DPTheory.AdaptiveMachineUnlearning.edit
                          (DPTheory.AdaptiveMachineUnlearning.initialData
                            (DPTheory.AdaptiveMachineUnlearning.indexed x fallback) (K * q))
                          (adv x)) -
                      ∫ (y : X), z y ∂μ) ^
                    2 /
                  2 ∂MeasureTheory.Measure.pi fun x => μ) ≤
              1 / (↑K * ↑q) + (2 * ↑m / (↑K * ↑q)) ^ 2
```

### `DPTheory.AdaptiveMachineUnlearning.chain_length` (`theorem`, L1213)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.chain_length :
∀ {n : ℕ} {X : Type} [inst : DecidableEq X] {x y : Fin n → Option X} {r : ℕ},
  DPTheory.AdjChain DPTheory.HammingAdj r x y → DPTheory.HammingDist x y ≤ r
```

### `DPTheory.AdaptiveMachineUnlearning.bootstrap_privacy` (`theorem`, L1241)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.bootstrap_privacy :
∀ {Y : Type} [inst : MeasurableSpace Y] {n N m : ℕ} {X : Type} [DecidableEq X]
  {base : (Fin n → Option X) → MeasureTheory.Measure Y}
  [∀ (x : Fin n → Option X), MeasureTheory.IsProbabilityMeasure (base x)] {ε δ : ℝ},
  0 ≤ ε →
    0 ≤ δ →
      (∀ (x z : Fin n → Option X),
          DPTheory.AdaptiveMachineUnlearning.deletes m x z →
            DPTheory.AdaptiveMachineUnlearning.Certified (base x) (base z) ε δ) →
        ∀ (t : Fin N → Option X) (i : Fin N) (v : Option X) (j : Fin n → Fin N) (r : ℕ),
          {a | j a = i}.card ≤ r * m →
            DPTheory.EpsDeltaClose (base (t ∘ j)) (base (Function.update t i v ∘ j)) (↑r * (2 * ε))
              ((∑ k ∈ Finset.range r, Real.exp (↑k * (2 * ε))) * ((1 + Real.exp ε) * δ))
```

### `DPTheory.AdaptiveMachineUnlearning.zero_sparse_lower` (`theorem`, L1279)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.zero_sparse_lower :
∀ {Y : Type} [inst : MeasurableSpace Y] {n m : ℕ} (μ : MeasureTheory.Measure Bool)
  [MeasureTheory.IsProbabilityMeasure μ] {base : (Fin n → Option Bool) → MeasureTheory.Measure Y}
  [∀ (x : Fin n → Option Bool), MeasureTheory.IsProbabilityMeasure (base x)] {ε δ : ℝ},
  0 ≤ ε →
    0 ≤ δ →
      (∀ (x z : Fin n → Option Bool),
          DPTheory.AdaptiveMachineUnlearning.deletes m x z →
            DPTheory.AdaptiveMachineUnlearning.Certified (base x) (base z) ε δ) →
        ∀ {e : Set Y},
          MeasurableSet e →
            ∀ (r : ℕ),
              0 < r * m →
                ↑n * μ.real {true} ≤ ↑r * ↑m / 2 →
                  (∑ k ∈ Finset.range r, Real.exp (↑k * (2 * ε))) * ((1 + Real.exp ε) * δ) ≤ 1 / 4 →
                    Real.exp (-(↑r * (2 * ε))) / 4 ≤
                      ∫ (x : Fin n → Bool),
                        DPTheory.AdaptiveMachineUnlearning.errorPair base e
                          x ∂MeasureTheory.Measure.pi fun x => μ
```

### `DPTheory.AdaptiveMachineUnlearning.joint_scalar_risk` (`theorem`, L1391)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.joint_scalar_risk :
∀ {n m : ℕ} (stationary : Bool) (μ : MeasureTheory.Measure Bool)
  [MeasureTheory.IsProbabilityMeasure μ]
  {law : (Fin n → Option Bool) → MeasureTheory.Measure (Fin m → ℝ)} {ε : ℝ},
  DPTheory.ProbPureDP law DPTheory.HammingAdj ε →
    ∀ (p : (Fin n → Option Bool) → Fin m → MeasureTheory.Measure ℝ)
      [∀ (x : Fin n → Option Bool) (i : Fin m), MeasureTheory.IsProbabilityMeasure (p x i)],
      (∀ (x : Fin n → Option Bool),
          DPTheory.AdaptiveMachineUnlearning.ConditionalRounds (law x) (p x) 0 0) →
        ↑n * μ.real {true} * ε ≤ √↑m →
          μ.real {true} * (↑m / 2) ≤
            ∫ (x : Fin n → Bool),
              ∑ i,
                DPTheory.AdaptiveMachineUnlearning.pairedRisk stationary (μ.real {true})
                  (fun s => p s i) x ∂MeasureTheory.Measure.pi fun x => μ
```

### `DPTheory.AdaptiveMachineUnlearning.zero_scalar_risk` (`theorem`, L1408)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.zero_scalar_risk :
∀ {n m : ℕ} (stationary : Bool) (μ : MeasureTheory.Measure Bool)
  [MeasureTheory.IsProbabilityMeasure μ] {base : (Fin n → Option Bool) → MeasureTheory.Measure ℝ}
  [∀ (x : Fin n → Option Bool), MeasureTheory.IsProbabilityMeasure (base x)] {ε δ : ℝ},
  0 ≤ ε →
    0 ≤ δ →
      (∀ (x z : Fin n → Option Bool),
          DPTheory.AdaptiveMachineUnlearning.deletes m x z →
            DPTheory.AdaptiveMachineUnlearning.Certified (base x) (base z) ε δ) →
        ∀ (r : ℕ),
          0 < r * m →
            ↑n * μ.real {true} ≤ ↑r * ↑m / 2 →
              (∑ k ∈ Finset.range r, Real.exp (↑k * (2 * ε))) * ((1 + Real.exp ε) * δ) ≤ 1 / 4 →
                μ.real {true} * (Real.exp (-(↑r * (2 * ε))) / 4) ≤
                  ∫ (x : Fin n → Bool),
                    DPTheory.AdaptiveMachineUnlearning.pairedRisk stationary (μ.real {true}) base
                      x ∂MeasureTheory.Measure.pi fun x => μ
```

### `DPTheory.AdaptiveMachineUnlearning.private_level` (`theorem`, L1495)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.private_level :
∀ {n N : ℕ} {ε : ℝ} (hε : 0 < ε) (leaf : Fin n → Fin N) (l : ℕ),
  DPTheory.PureDP (DPTheory.AdaptiveMachineUnlearning.noisyLevel hε leaf l)
    DPTheory.AdaptiveMachineUnlearning.replaceOne ε
```

### `DPTheory.AdaptiveMachineUnlearning.padded_tree_private` (`theorem`, L1526)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.padded_tree_private :
∀ {n N : ℕ} {ε : ℝ} (hε : 0 < ε) (h : ℕ) (leaf : Fin n → Fin N),
  DPTheory.ProbPureDP
    (fun x =>
      MeasureTheory.Measure.map DPTheory.AdaptiveMachineUnlearning.releases
        (DPTheory.AdaptiveMachineUnlearning.noisyTree hε h leaf x))
    DPTheory.AdaptiveMachineUnlearning.replaceOne (↑h * ε)
```

### `DPTheory.AdaptiveMachineUnlearning.max_shard_exact` (`theorem`, L1600)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.max_shard_exact :
∀ {K : ℕ} [inst : NeZero K] {X W : Type} [inst_1 : DecidableEq X] {H : Type}
  [inst_2 : MeasurableSpace (DPTheory.AdaptiveMachineUnlearning.State K X W × W)]
  (solve : DPTheory.AdaptiveMachineUnlearning.Data X → W)
  (initial : H → DPTheory.AdaptiveMachineUnlearning.Data X)
  (requests : H → List (DPTheory.AdaptiveMachineUnlearning.Request X)),
  DPTheory.AdaptiveMachineUnlearning.Conditional
    (fun h =>
      have st :=
        List.foldl (DPTheory.AdaptiveMachineUnlearning.update solve)
          (DPTheory.AdaptiveMachineUnlearning.train solve K (initial h)) (requests h);
      MeasureTheory.Measure.dirac (st, DPTheory.AdaptiveMachineUnlearning.maxRelease st))
    (fun h =>
      have st :=
        DPTheory.AdaptiveMachineUnlearning.train solve K
          (List.foldl DPTheory.AdaptiveMachineUnlearning.edit (initial h) (requests h));
      MeasureTheory.Measure.dirac (st, DPTheory.AdaptiveMachineUnlearning.maxRelease st))
    0 0
```

## 3. Compiled Non-Vacuity Witnesses (2)

### `DPTheory.AdaptiveMachineUnlearning.strict_tree_separation` (`theorem`, L835)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.strict_tree_separation :
DPTheory.ProbPureDP (fun x => (DPTheory.AdaptiveMachineUnlearning.tree x).toMeasure)
    (fun x x_1 => True) DPTheory.AdaptiveMachineUnlearning.treeBudget ∧
  DPTheory.AdaptiveMachineUnlearning.Certified
      (PMF.map (fun y => y.2.1)
          (DPTheory.AdaptiveMachineUnlearning.tree
            DPTheory.AdaptiveMachineUnlearning.zeros)).toMeasure
      (DPTheory.AdaptiveMachineUnlearning.freshParity false).toMeasure 0 0 ∧
    ¬∃ q,
        DPTheory.AdaptiveMachineUnlearning.Certified q
            (DPTheory.AdaptiveMachineUnlearning.freshParity false).toMeasure 0 0 ∧
          (DPTheory.AdaptiveMachineUnlearning.firstTwo
                  DPTheory.AdaptiveMachineUnlearning.zeros).toMeasure
              {(false, false)} =
            (PMF.map Prod.fst
                    (DPTheory.AdaptiveMachineUnlearning.tree
                      DPTheory.AdaptiveMachineUnlearning.zeros)).toMeasure
                {false} *
              q {false}
```

### `DPTheory.AdaptiveMachineUnlearning.storage_realized` (`theorem`, L964)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.storage_realized :
∃ enc dec, DPTheory.AdaptiveMachineUnlearning.reads enc dec
```

## 4. Negative-Control / Anti-Gaming Theorems (3)

### `DPTheory.AdaptiveMachineUnlearning.tree_not_conditional` (`theorem`, L675)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.tree_not_conditional :
¬∃ q,
    DPTheory.AdaptiveMachineUnlearning.Certified q
        (DPTheory.AdaptiveMachineUnlearning.freshParity false).toMeasure 0 0 ∧
      (DPTheory.AdaptiveMachineUnlearning.firstTwo
              DPTheory.AdaptiveMachineUnlearning.zeros).toMeasure
          {(false, false)} =
        (PMF.map Prod.fst
                (DPTheory.AdaptiveMachineUnlearning.tree
                  DPTheory.AdaptiveMachineUnlearning.zeros)).toMeasure
            {false} *
          q {false}
```

### `DPTheory.AdaptiveMachineUnlearning.zero_rejected` (`theorem`, L802)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.zero_rejected :
∀ (ε δ : ℝ), ¬DPTheory.AdaptiveMachineUnlearning.Certified 0 0 ε δ
```

### `DPTheory.AdaptiveMachineUnlearning.stale_state_rejected` (`theorem`, L808)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.stale_state_rejected :
∀ (ε δ : ℝ),
  δ < 1 →
    ¬DPTheory.AdaptiveMachineUnlearning.Certified (MeasureTheory.Measure.dirac (true, false))
        (MeasureTheory.Measure.dirac (false, false)) ε δ
```

## 5. Index of Remaining Public Declarations (64)

| Line | Kind | Declaration |
|---:|---|---|
| L73 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.certified_self` |
| L78 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.certified_exact` |
| L103 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.unchanged` |
| L123 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.update_train` |
| L131 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.history_exact` |
| L154 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.load_bound` |
| L179 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.pass_calls` |
| L188 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.balanced_calls` |
| L195 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.deletion_calls` |
| L208 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.initial_load` |
| L244 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.conditional_product` |
| L356 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.cap_count` |
| L392 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.decoder_mgf` |
| L422 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.storage_moment` |
| L446 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.mass_one` |
| L451 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.avg_exp` |
| L460 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.avg_mono` |
| L463 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.avg_const` |
| L466 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.avg_sum` |
| L471 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.bind_real` |
| L478 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.success_transfer` |
| L589 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.tree_budget` |
| L610 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.node_xor` |
| L616 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.fresh_xor` |
| L628 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.drop_map` |
| L631 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.bind_to_map` |
| L634 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.tree_marginal` |
| L651 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.fresh_mass` |
| L656 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.shared_mass` |
| L697 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.gate_support` |
| L719 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.correlation_le` |
| L739 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.selector_gap` |
| L815 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.overload` |
| L852 | `def` | `DPTheory.AdaptiveMachineUnlearning.hits` |
| L854 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.hits_mean` |
| L929 | `def` | `DPTheory.AdaptiveMachineUnlearning.signOutput` |
| L935 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.storage_strict` |
| L987 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.mean_spec` |
| L998 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.edit_change` |
| L1014 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.total_change` |
| L1024 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.load_drift` |
| L1050 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.total_split` |
| L1056 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.quadratic_disa` |
| L1092 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.equal_initial` |
| L1112 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.iid_mse` |
| L1193 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.common_of_hamming` |
| L1200 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.chain_split` |
| L1221 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.deletion_groups` |
| L1235 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.bootstrap_iid` |
| L1268 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.sparse_dist` |
| L1339 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.scalar_sign` |
| L1348 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.scalar_integrable` |
| L1369 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.error_to_risk` |
| L1436 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.dyadic_step` |
| L1449 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.dyadic_cover` |
| L1465 | `def` | `DPTheory.AdaptiveMachineUnlearning.survivorSum` |
| L1468 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.dyadic_sum` |
| L1485 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.node_probability` |
| L1491 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.level_probability` |
| L1519 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.tree_probability` |
| L1537 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.noise_probability` |
| L1543 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.padded_tree_marginal` |
| L1587 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.largest_size` |
| L1610 | `theorem` | `DPTheory.AdaptiveMachineUnlearning.max_shard_load` |
