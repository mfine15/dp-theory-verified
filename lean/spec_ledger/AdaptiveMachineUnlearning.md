# Kernel SpecAudit Ledger: `AdaptiveMachineUnlearning.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/AdaptiveMachineUnlearning.lean` |
| Module | `DPTheory.Papers.AdaptiveMachineUnlearning` |
| SHA-256 | `e1806736ea7ade4207f07b031b647b04f230331714ed7230d2e9f7c80adf7590` |
| Line Count | 2,690 |
| Total Local Kernel Declarations | 425 |
| User-Visible Declarations | 232 (228 public, 4 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 0 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 103 / 103 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 3 |
| Negative-Control / Anti-Gaming Theorems | 3 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (104)

### `DPTheory.AdaptiveMachineUnlearning.Certified` (`def`, L80)

```lean
def DPTheory.AdaptiveMachineUnlearning.Certified :
{Y : Type} →
  [inst : MeasurableSpace Y] → MeasureTheory.Measure Y → MeasureTheory.Measure Y → ℝ → ℝ → Prop
:=
fun {Y} [MeasurableSpace Y] actual fresh ε δ =>
  DPTheory.ProbApproxDP (fun b => if b = true then actual else fresh) (fun x x_1 => True) ε δ
```

### `DPTheory.AdaptiveMachineUnlearning.Conditional` (`def`, L94)

```lean
def DPTheory.AdaptiveMachineUnlearning.Conditional :
{Y : Type} →
  [inst : MeasurableSpace Y] →
    {H : Type} → (H → MeasureTheory.Measure Y) → (H → MeasureTheory.Measure Y) → ℝ → ℝ → Prop
:=
fun {Y} [MeasurableSpace Y] {H} actual fresh ε δ =>
  ∀ (h : H), DPTheory.AdaptiveMachineUnlearning.Certified (actual h) (fresh h) ε δ
```

### `DPTheory.AdaptiveMachineUnlearning.Joint` (`def`, L98)

```lean
def DPTheory.AdaptiveMachineUnlearning.Joint :
{Y : Type} →
  [inst : MeasurableSpace Y] →
    {D A : Type} → (A → D → MeasureTheory.Measure Y) → (D → D → Prop) → ℝ → ℝ → Prop
:=
fun {Y} [MeasurableSpace Y] {D A} law adj ε δ => ∀ (a : A), DPTheory.ProbApproxDP (law a) adj ε δ
```

### `DPTheory.AdaptiveMachineUnlearning.Data` (`abbrev`, L104)

```lean
abbrev DPTheory.AdaptiveMachineUnlearning.Data :
Type → Type
:=
fun X => Finset (ℕ × X)
```

### `DPTheory.AdaptiveMachineUnlearning.Request` (`abbrev`, L105)

```lean
abbrev DPTheory.AdaptiveMachineUnlearning.Request :
Type → Type
:=
fun X => Bool × ℕ × X
```

### `DPTheory.AdaptiveMachineUnlearning.bucket` (`def`, L107)

```lean
def DPTheory.AdaptiveMachineUnlearning.bucket :
(K : ℕ) → [NeZero K] → ℕ → Fin K
:=
fun K [NeZero K] i => ⟨i % K, ⋯⟩
```

### `DPTheory.AdaptiveMachineUnlearning.shard` (`def`, L109)

```lean
def DPTheory.AdaptiveMachineUnlearning.shard :
{X : Type} →
  {K : ℕ} → [NeZero K] → DPTheory.AdaptiveMachineUnlearning.Data X → Fin K → Finset (ℕ × X)
:=
fun {X} {K} [NeZero K] s k => {r ∈ s | DPTheory.AdaptiveMachineUnlearning.bucket K r.1 = k}
```

### `DPTheory.AdaptiveMachineUnlearning.edit` (`def`, L111)

```lean
def DPTheory.AdaptiveMachineUnlearning.edit :
{X : Type} →
  [DecidableEq X] →
    DPTheory.AdaptiveMachineUnlearning.Data X →
      DPTheory.AdaptiveMachineUnlearning.Request X → DPTheory.AdaptiveMachineUnlearning.Data X
:=
fun {X} [DecidableEq X] s u => if u.1 = true then insert u.2 s else Finset.erase s u.2
```

### `DPTheory.AdaptiveMachineUnlearning.State` (`abbrev`, L122)

```lean
abbrev DPTheory.AdaptiveMachineUnlearning.State :
ℕ → Type → Type → Type
:=
fun K X W => DPTheory.AdaptiveMachineUnlearning.Data X × (Fin K → W)
```

### `DPTheory.AdaptiveMachineUnlearning.train` (`def`, L126)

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

### `DPTheory.AdaptiveMachineUnlearning.update` (`def`, L129)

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

### `DPTheory.AdaptiveMachineUnlearning.arrivals` (`def`, L162)

```lean
def DPTheory.AdaptiveMachineUnlearning.arrivals :
{X : Type} → {K : ℕ} → [NeZero K] → Fin K → List (DPTheory.AdaptiveMachineUnlearning.Request X) → ℕ
:=
fun {X} {K} [NeZero K] k us =>
  (List.filter (fun u => u.1 && decide (DPTheory.AdaptiveMachineUnlearning.bucket K u.2.1 = k))
      us).length
```

### `DPTheory.AdaptiveMachineUnlearning.pass` (`def`, L185)

```lean
def DPTheory.AdaptiveMachineUnlearning.pass :
{X A : Type} → (A → ℕ × X → A) → A → DPTheory.AdaptiveMachineUnlearning.Data X → A × ℕ
:=
fun {X A} step a s => List.foldl (fun p r => (step p.1 r, p.2 + 1)) (a, 0) (Finset.toList s)
```

### `DPTheory.AdaptiveMachineUnlearning.initialData` (`def`, L217)

```lean
def DPTheory.AdaptiveMachineUnlearning.initialData :
{X : Type} → [DecidableEq X] → (ℕ → X) → ℕ → DPTheory.AdaptiveMachineUnlearning.Data X
:=
fun {X} [DecidableEq X] x n => Finset.image (fun i => (i, x i)) (Finset.range n)
```

### `DPTheory.AdaptiveMachineUnlearning.prefixEvent` (`def`, L244)

```lean
def DPTheory.AdaptiveMachineUnlearning.prefixEvent :
{Y : Type} → {m : ℕ} → (Fin m → Set Y) → ℕ → Set (Fin m → Y)
:=
fun {Y} {m} s t => {z | ∀ (i : Fin m), ↑i < t → z i ∈ s i}
```

### `DPTheory.AdaptiveMachineUnlearning.ConditionalRounds` (`def`, L248)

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

### `DPTheory.AdaptiveMachineUnlearning.CommonSurvivors` (`def`, L338)

```lean
def DPTheory.AdaptiveMachineUnlearning.CommonSurvivors :
{D : Type} → (D → D → Prop) → D → D → Prop
:=
fun {D} drop x y => ∃ z, drop x z ∧ drop y z
```

### `DPTheory.AdaptiveMachineUnlearning.Signs` (`abbrev`, L357)

```lean
abbrev DPTheory.AdaptiveMachineUnlearning.Signs :
ℕ → Type
:=
fun k => Fin k → Bool
```

### `DPTheory.AdaptiveMachineUnlearning.Blocks` (`abbrev`, L358)

```lean
abbrev DPTheory.AdaptiveMachineUnlearning.Blocks :
ℕ → ℕ → Type
:=
fun k T => Fin T → DPTheory.AdaptiveMachineUnlearning.Signs k
```

### `DPTheory.AdaptiveMachineUnlearning.Bits` (`abbrev`, L359)

```lean
abbrev DPTheory.AdaptiveMachineUnlearning.Bits :
ℕ → Type
:=
fun B => Fin B → Bool
```

### `DPTheory.AdaptiveMachineUnlearning.signed` (`def`, L361)

```lean
def DPTheory.AdaptiveMachineUnlearning.signed :
ℝ → Bool → ℝ
:=
fun a b => if b = true then a else -a
```

### `DPTheory.AdaptiveMachineUnlearning.cap` (`def`, L363)

```lean
def DPTheory.AdaptiveMachineUnlearning.cap :
{Y : Type} → {k : ℕ} → (Y → Fin k → ℝ) → DPTheory.AdaptiveMachineUnlearning.Signs k → Set Y
:=
fun {Y} {k} v w => {y | √↑k / 2 < ∑ j, DPTheory.AdaptiveMachineUnlearning.signed (v y j) (w j)}
```

### `DPTheory.AdaptiveMachineUnlearning.score` (`def`, L430)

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

### `DPTheory.AdaptiveMachineUnlearning.avg` (`def`, L455)

```lean
def DPTheory.AdaptiveMachineUnlearning.avg :
{S : Type} → [Fintype S] → PMF S → (S → ℝ) → ℝ
:=
fun {S} [Fintype S] p f => ∑ s, (p s).toReal * f s
```

### `DPTheory.AdaptiveMachineUnlearning.Triple` (`abbrev`, L572)

```lean
abbrev DPTheory.AdaptiveMachineUnlearning.Triple :
Type
:=
Bool × Bool × Bool
```

### `DPTheory.AdaptiveMachineUnlearning.pair` (`def`, L577)

```lean
def DPTheory.AdaptiveMachineUnlearning.pair :
{A C : Type} → PMF A → PMF C → PMF (A × C)
:=
fun {A C} p q => p.bind fun a => PMF.map (fun c => (a, c)) q
```

### `DPTheory.AdaptiveMachineUnlearning.node` (`def`, L588)

```lean
def DPTheory.AdaptiveMachineUnlearning.node :
Bool → PMF Bool
:=
fun b => DPTheory.rrBoolPMF (Real.log (4 / 3)) b
```

### `DPTheory.AdaptiveMachineUnlearning.treeNodes` (`def`, L590)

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

### `DPTheory.AdaptiveMachineUnlearning.publish` (`def`, L593)

```lean
def DPTheory.AdaptiveMachineUnlearning.publish :
Bool × DPTheory.AdaptiveMachineUnlearning.Triple → DPTheory.AdaptiveMachineUnlearning.Triple
:=
fun z => (z.1 ^^ z.2.1, z.1 ^^ z.2.2.1, z.1 ^^ z.2.2.2)
```

### `DPTheory.AdaptiveMachineUnlearning.tree` (`def`, L596)

```lean
def DPTheory.AdaptiveMachineUnlearning.tree :
DPTheory.AdaptiveMachineUnlearning.Triple → PMF DPTheory.AdaptiveMachineUnlearning.Triple
:=
fun x =>
  PMF.map DPTheory.AdaptiveMachineUnlearning.publish
    (DPTheory.AdaptiveMachineUnlearning.treeNodes x)
```

### `DPTheory.AdaptiveMachineUnlearning.treeBudget` (`def`, L598)

```lean
def DPTheory.AdaptiveMachineUnlearning.treeBudget :
ℝ
:=
Real.log (4 / 3) + (Real.log (4 / 3) + (Real.log (4 / 3) + 0))
```

### `DPTheory.AdaptiveMachineUnlearning.freshParity` (`def`, L619)

```lean
def DPTheory.AdaptiveMachineUnlearning.freshParity :
Bool → PMF Bool
:=
fun x =>
  (DPTheory.AdaptiveMachineUnlearning.node x).bind fun b =>
    PMF.map (fun c => b ^^ c) (DPTheory.AdaptiveMachineUnlearning.node false)
```

### `DPTheory.AdaptiveMachineUnlearning.firstTwo` (`def`, L658)

```lean
def DPTheory.AdaptiveMachineUnlearning.firstTwo :
DPTheory.AdaptiveMachineUnlearning.Triple → PMF (Bool × Bool)
:=
fun x => PMF.map (fun y => (y.1, y.2.1)) (DPTheory.AdaptiveMachineUnlearning.tree x)
```

### `DPTheory.AdaptiveMachineUnlearning.zeros` (`def`, L660)

```lean
def DPTheory.AdaptiveMachineUnlearning.zeros :
DPTheory.AdaptiveMachineUnlearning.Triple
:=
(false, false, false)
```

### `DPTheory.AdaptiveMachineUnlearning.gate` (`def`, L705)

```lean
def DPTheory.AdaptiveMachineUnlearning.gate :
ℝ → ℝ
:=
fun t => if t ≤ 0 then 0 else if t < 1 / 4 then 16 * t ^ 3 - 32 * t ^ 4 else t - 1 / 8
```

### `DPTheory.AdaptiveMachineUnlearning.correlation` (`def`, L726)

```lean
def DPTheory.AdaptiveMachineUnlearning.correlation :
{Y : Type} → {k : ℕ} → (Y → Fin k → ℝ) → DPTheory.AdaptiveMachineUnlearning.Signs k → Y → ℝ
:=
fun {Y} {k} v w y => (∑ j, DPTheory.AdaptiveMachineUnlearning.signed (v y j) (w j)) / √↑k
```

### `DPTheory.AdaptiveMachineUnlearning.selectorRisk` (`def`, L742)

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

### `DPTheory.AdaptiveMachineUnlearning.sparse` (`def`, L860)

```lean
def DPTheory.AdaptiveMachineUnlearning.sparse :
{n : ℕ} → Bool → (Fin n → Bool) → Fin n → Option Bool
:=
fun {n} b x i => if x i = true then some b else none
```

### `DPTheory.AdaptiveMachineUnlearning.hits` (`def`, L863)

```lean
def DPTheory.AdaptiveMachineUnlearning.hits :
{n : ℕ} → (Fin n → Bool) → ℝ
:=
fun {n} x => ∑ i, if x i = true then 1 else 0
```

### `DPTheory.AdaptiveMachineUnlearning.mistakes` (`def`, L880)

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

### `DPTheory.AdaptiveMachineUnlearning.reads` (`def`, L942)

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

### `DPTheory.AdaptiveMachineUnlearning.total` (`def`, L990)

```lean
def DPTheory.AdaptiveMachineUnlearning.total :
{X : Type} → (X → ℝ) → DPTheory.AdaptiveMachineUnlearning.Data X → ℝ
:=
fun {X} z s => ∑ r ∈ s, z r.2
```

### `DPTheory.AdaptiveMachineUnlearning.mean` (`def`, L992)

```lean
def DPTheory.AdaptiveMachineUnlearning.mean :
{X : Type} → (X → ℝ) → DPTheory.AdaptiveMachineUnlearning.Data X → ℝ
:=
fun {X} z s => DPTheory.AdaptiveMachineUnlearning.total z s / ↑(Finset.card s)
```

### `DPTheory.AdaptiveMachineUnlearning.disaMean` (`def`, L994)

```lean
def DPTheory.AdaptiveMachineUnlearning.disaMean :
{X : Type} → (K : ℕ) → [NeZero K] → (X → ℝ) → DPTheory.AdaptiveMachineUnlearning.Data X → ℝ
:=
fun {X} K [NeZero K] z s =>
  (∑ k, DPTheory.AdaptiveMachineUnlearning.mean z (DPTheory.AdaptiveMachineUnlearning.shard s k)) /
    ↑K
```

### `DPTheory.AdaptiveMachineUnlearning.indexed` (`def`, L1163)

```lean
def DPTheory.AdaptiveMachineUnlearning.indexed :
{X : Type} → {n : ℕ} → (Fin n → X) → X → ℕ → X
:=
fun {X} {n} x fallback i => if h : i < n then x ⟨i, h⟩ else fallback
```

### `DPTheory.AdaptiveMachineUnlearning.deletes` (`def`, L1200)

```lean
def DPTheory.AdaptiveMachineUnlearning.deletes :
{n : ℕ} → {X : Type} → ℕ → (Fin n → Option X) → (Fin n → Option X) → Prop
:=
fun {n} {X} m s t => ∃ I, I.card ≤ m ∧ t = fun i => if i ∈ I then none else s i
```

### `DPTheory.AdaptiveMachineUnlearning.errorPair` (`def`, L1287)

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

### `DPTheory.AdaptiveMachineUnlearning.clip` (`def`, L1343)

```lean
def DPTheory.AdaptiveMachineUnlearning.clip :
ℝ → ℝ
:=
fun x => max (-1) (min 1 x)
```

### `DPTheory.AdaptiveMachineUnlearning.scalarLoss` (`def`, L1345)

```lean
def DPTheory.AdaptiveMachineUnlearning.scalarLoss :
Bool → ℝ → ℝ → ℝ
:=
fun stationary η x =>
  if stationary = true then |DPTheory.AdaptiveMachineUnlearning.clip x - η|
  else η * (1 - DPTheory.AdaptiveMachineUnlearning.clip x)
```

### `DPTheory.AdaptiveMachineUnlearning.pairedRisk` (`def`, L1375)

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

### `DPTheory.AdaptiveMachineUnlearning.slot` (`def`, L1438)

```lean
def DPTheory.AdaptiveMachineUnlearning.slot :
{N : ℕ} → ℕ → Fin (N + 1) → Fin (N + 1)
:=
fun {N} l t => if ↑t / 2 ^ l % 2 = 1 then ⟨↑t / 2 ^ l, ⋯⟩ else 0
```

### `DPTheory.AdaptiveMachineUnlearning.nodeAt` (`def`, L1444)

```lean
def DPTheory.AdaptiveMachineUnlearning.nodeAt :
{N : ℕ} → ℕ → Fin N → Fin (N + 1)
:=
fun {N} l i => ⟨↑i / 2 ^ l + 1, ⋯⟩
```

### `DPTheory.AdaptiveMachineUnlearning.nodeSum` (`def`, L1473)

```lean
def DPTheory.AdaptiveMachineUnlearning.nodeSum :
{n N : ℕ} → (Fin n → Fin N) → ℕ → Fin (N + 1) → (Fin n → ℤ) → ℤ
:=
fun {n N} leaf l j x =>
  ∑ i, if DPTheory.AdaptiveMachineUnlearning.nodeAt l (leaf i) = j then x i else 0
```

### `DPTheory.AdaptiveMachineUnlearning.survivorSum` (`def`, L1476)

```lean
def DPTheory.AdaptiveMachineUnlearning.survivorSum :
{n N : ℕ} → (Fin n → Fin N) → (Fin n → ℤ) → Fin (N + 1) → ℤ
:=
fun {n N} leaf x t => ∑ i, if ↑(leaf i) < ↑t then x i else 0
```

### `DPTheory.AdaptiveMachineUnlearning.replaceOne` (`def`, L1489)

```lean
def DPTheory.AdaptiveMachineUnlearning.replaceOne :
{n : ℕ} → (Fin n → ℤ) → (Fin n → ℤ) → Prop
:=
fun {n} x y => ∃ i, |x i - y i| ≤ 2 ∧ ∀ (j : Fin n), j ≠ i → x j = y j
```

### `DPTheory.AdaptiveMachineUnlearning.noisyNode` (`def`, L1494)

```lean
def DPTheory.AdaptiveMachineUnlearning.noisyNode :
{ε : ℝ} → 0 < ε → ℤ → MeasureTheory.Measure ℤ
:=
fun {ε} hε z =>
  (DPTheory.discLapMech id 2 DPTheory.AdaptiveMachineUnlearning.noisyNode._proof_1 ε hε z).toMeasure
```

### `DPTheory.AdaptiveMachineUnlearning.noisyLevel` (`def`, L1499)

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

### `DPTheory.AdaptiveMachineUnlearning.noisyTree` (`def`, L1527)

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

### `DPTheory.AdaptiveMachineUnlearning.releases` (`def`, L1534)

```lean
def DPTheory.AdaptiveMachineUnlearning.releases :
{N h : ℕ} → (Fin h → Fin (N + 1) → ℤ) → Fin (N + 1) → ℤ
:=
fun {N h} z t => ∑ l, z l (DPTheory.AdaptiveMachineUnlearning.slot (↑l) t)
```

### `DPTheory.AdaptiveMachineUnlearning.noiseLaw` (`def`, L1546)

```lean
def DPTheory.AdaptiveMachineUnlearning.noiseLaw :
{ε : ℝ} → 0 < ε → MeasureTheory.Measure ℤ
:=
fun {ε} hε => (DPTheory.discLapPMF (ε / ↑2) ⋯).toMeasure
```

### `DPTheory.AdaptiveMachineUnlearning.paddedFresh` (`def`, L1551)

```lean
def DPTheory.AdaptiveMachineUnlearning.paddedFresh :
{ε : ℝ} → 0 < ε → ℕ → ℤ → MeasureTheory.Measure ℤ
:=
fun {ε} hε h s =>
  MeasureTheory.Measure.map (fun v => s + ∑ l, v l)
    (MeasureTheory.Measure.pi fun x => DPTheory.AdaptiveMachineUnlearning.noiseLaw hε)
```

### `DPTheory.AdaptiveMachineUnlearning.largest` (`def`, L1593)

```lean
def DPTheory.AdaptiveMachineUnlearning.largest :
{X : Type} → (K : ℕ) → [NeZero K] → DPTheory.AdaptiveMachineUnlearning.Data X → Fin K
:=
fun {X} K [NeZero K] s => Classical.choose ⋯
```

### `DPTheory.AdaptiveMachineUnlearning.maxRelease` (`def`, L1596)

```lean
def DPTheory.AdaptiveMachineUnlearning.maxRelease :
{K : ℕ} → [NeZero K] → {X W : Type} → DPTheory.AdaptiveMachineUnlearning.State K X W → W
:=
fun {K} [NeZero K] {X W} st => st.2 (DPTheory.AdaptiveMachineUnlearning.largest K st.1)
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.slope` (`def`, L1635)

```lean
def DPTheory.AdaptiveMachineUnlearning.StorageProblem.slope :
ℝ → ℝ
:=
fun x => if x ≤ 0 then 0 else if x < 1 / 4 then 48 * x ^ 2 - 128 * x ^ 3 else 1
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.curve` (`def`, L1638)

```lean
def DPTheory.AdaptiveMachineUnlearning.StorageProblem.curve :
ℝ → ℝ
:=
fun x => if x ≤ 0 then 0 else if x < 1 / 4 then 96 * x * (1 - 4 * x) else 0
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.Vec` (`abbrev`, L1751)

```lean
abbrev DPTheory.AdaptiveMachineUnlearning.StorageProblem.Vec :
ℕ → Type
:=
fun k => Fin k → ℝ
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.Plane` (`abbrev`, L1752)

```lean
abbrev DPTheory.AdaptiveMachineUnlearning.StorageProblem.Plane :
ℕ → Type
:=
fun k =>
  DPTheory.AdaptiveMachineUnlearning.StorageProblem.Vec k ×
    DPTheory.AdaptiveMachineUnlearning.StorageProblem.Vec k
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.energy` (`def`, L1753)

```lean
def DPTheory.AdaptiveMachineUnlearning.StorageProblem.energy :
{k : ℕ} → DPTheory.AdaptiveMachineUnlearning.StorageProblem.Vec k → ℝ
:=
fun {k} x => ∑ j, x j ^ 2
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.Point` (`abbrev`, L1754)

```lean
abbrev DPTheory.AdaptiveMachineUnlearning.StorageProblem.Point :
ℕ → Type
:=
fun k =>
  { p //
    DPTheory.AdaptiveMachineUnlearning.StorageProblem.energy p.1 ≤ 1 ∧
      DPTheory.AdaptiveMachineUnlearning.StorageProblem.energy p.2 ≤ 1 }
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.Tag` (`abbrev`, L1755)

```lean
abbrev DPTheory.AdaptiveMachineUnlearning.StorageProblem.Tag :
ℕ → Type
:=
fun T => Fin T × Option (Option (Fin 8))
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.Record` (`abbrev`, L1756)

```lean
abbrev DPTheory.AdaptiveMachineUnlearning.StorageProblem.Record :
ℕ → ℕ → Type
:=
fun k T => Fin T × Option (Option (DPTheory.AdaptiveMachineUnlearning.Signs k))
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.positive` (`def`, L1758)

```lean
def DPTheory.AdaptiveMachineUnlearning.StorageProblem.positive :
{T : ℕ} → Fin T → DPTheory.AdaptiveMachineUnlearning.StorageProblem.Tag T
:=
fun {T} i => (i, none)
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.Other` (`abbrev`, L1759)

```lean
abbrev DPTheory.AdaptiveMachineUnlearning.StorageProblem.Other :
{T : ℕ} → Fin T → Type
:=
fun {T} i => { a // a ≠ DPTheory.AdaptiveMachineUnlearning.StorageProblem.positive i }
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.recordOf` (`def`, L1763)

```lean
def DPTheory.AdaptiveMachineUnlearning.StorageProblem.recordOf :
{k T : ℕ} →
  DPTheory.AdaptiveMachineUnlearning.Blocks k T →
    DPTheory.AdaptiveMachineUnlearning.StorageProblem.Tag T →
      DPTheory.AdaptiveMachineUnlearning.StorageProblem.Record k T
:=
fun {k T} w a => (a.1, Option.map (Option.map fun x => w a.1) a.2)
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.dotSign` (`def`, L1766)

```lean
def DPTheory.AdaptiveMachineUnlearning.StorageProblem.dotSign :
{k : ℕ} →
  DPTheory.AdaptiveMachineUnlearning.Signs k →
    DPTheory.AdaptiveMachineUnlearning.StorageProblem.Vec k → ℝ
:=
fun {k} w v => DPTheory.AdaptiveMachineUnlearning.correlation id w v
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.loss` (`def`, L1768)

```lean
def DPTheory.AdaptiveMachineUnlearning.StorageProblem.loss :
{k T : ℕ} →
  T ≤ k →
    DPTheory.AdaptiveMachineUnlearning.StorageProblem.Record k T →
      DPTheory.AdaptiveMachineUnlearning.StorageProblem.Plane k → ℝ
:=
fun {k T} h z p =>
  have x := p.1 (Fin.castLE h z.1);
  match z.2 with
  | none => x
  | some none => -x
  | some (some w) =>
    DPTheory.AdaptiveMachineUnlearning.gate
        (x - 1 / 2 - DPTheory.AdaptiveMachineUnlearning.StorageProblem.dotSign w p.2 / 4) /
      8
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.unitSign` (`def`, L1792)

```lean
def DPTheory.AdaptiveMachineUnlearning.StorageProblem.unitSign :
{k : ℕ} → DPTheory.AdaptiveMachineUnlearning.Signs k → Fin k → ℝ
:=
fun {k} w j => DPTheory.AdaptiveMachineUnlearning.signed (1 / √↑k) (w j)
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.best` (`def`, L1805)

```lean
def DPTheory.AdaptiveMachineUnlearning.StorageProblem.best :
{k T : ℕ} →
  T ≤ k →
    Fin T →
      DPTheory.AdaptiveMachineUnlearning.Signs k →
        DPTheory.AdaptiveMachineUnlearning.StorageProblem.Point k
:=
fun {k T} h i w =>
  ⟨(fun j => if j = Fin.castLE h i then 1 else 0,
      DPTheory.AdaptiveMachineUnlearning.StorageProblem.unitSign w),
    ⋯⟩
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.uniform` (`def`, L1811)

```lean
def DPTheory.AdaptiveMachineUnlearning.StorageProblem.uniform :
(A : Type) → [Fintype A] → [Nonempty A] → PMF A
:=
fun A [Fintype A] [Nonempty A] => PMF.ofFintype (fun x => (↑(Fintype.card A))⁻¹) ⋯
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.population` (`def`, L1820)

```lean
def DPTheory.AdaptiveMachineUnlearning.StorageProblem.population :
{k T : ℕ} →
  T ≤ k →
    DPTheory.AdaptiveMachineUnlearning.Blocks k T →
      Fin T → DPTheory.AdaptiveMachineUnlearning.StorageProblem.Point k → ℝ
:=
fun {k T} h w i p =>
  DPTheory.AdaptiveMachineUnlearning.avg
    (DPTheory.AdaptiveMachineUnlearning.StorageProblem.uniform
      (DPTheory.AdaptiveMachineUnlearning.StorageProblem.Other i))
    fun a =>
    DPTheory.AdaptiveMachineUnlearning.StorageProblem.loss h
      (DPTheory.AdaptiveMachineUnlearning.StorageProblem.recordOf w ↑a) ↑p
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.short` (`def`, L1850)

```lean
def DPTheory.AdaptiveMachineUnlearning.StorageProblem.short :
{k : ℕ} → DPTheory.AdaptiveMachineUnlearning.StorageProblem.Plane k → Prop
:=
fun {k} p =>
  DPTheory.AdaptiveMachineUnlearning.StorageProblem.energy p.1 +
      DPTheory.AdaptiveMachineUnlearning.StorageProblem.energy p.2 ≤
    1
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.Regular` (`def`, L1853)

```lean
def DPTheory.AdaptiveMachineUnlearning.StorageProblem.Regular :
{k : ℕ} → (DPTheory.AdaptiveMachineUnlearning.StorageProblem.Plane k → ℝ) → Prop
:=
fun {k} f =>
  ConvexOn ℝ Set.univ f ∧
    ∃ G H,
      (∀ (p u : DPTheory.AdaptiveMachineUnlearning.StorageProblem.Plane k),
          HasDerivAt (fun t => f (p + t • u)) (G p u) 0) ∧
        (∀ (p u v : DPTheory.AdaptiveMachineUnlearning.StorageProblem.Plane k),
            HasDerivAt (fun t => G (p + t • v) u) (H p u v) 0) ∧
          (∀ (p u : DPTheory.AdaptiveMachineUnlearning.StorageProblem.Plane k),
              DPTheory.AdaptiveMachineUnlearning.StorageProblem.short u → |G p u| ≤ 1) ∧
            (∀ (p u v : DPTheory.AdaptiveMachineUnlearning.StorageProblem.Plane k),
                DPTheory.AdaptiveMachineUnlearning.StorageProblem.short u →
                  DPTheory.AdaptiveMachineUnlearning.StorageProblem.short v → |H p u v| ≤ 1) ∧
              ∀ (p u v z : DPTheory.AdaptiveMachineUnlearning.StorageProblem.Plane k) (t : ℝ),
                DPTheory.AdaptiveMachineUnlearning.StorageProblem.short u →
                  DPTheory.AdaptiveMachineUnlearning.StorageProblem.short v →
                    DPTheory.AdaptiveMachineUnlearning.StorageProblem.short z →
                      |H (p + t • z) u v - H p u v| ≤ 14 * |t|
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.linearPart` (`def`, L1899)

```lean
def DPTheory.AdaptiveMachineUnlearning.StorageProblem.linearPart :
{k : ℕ} →
  Fin k →
    DPTheory.AdaptiveMachineUnlearning.Signs k →
      DPTheory.AdaptiveMachineUnlearning.StorageProblem.Plane k → ℝ
:=
fun {k} j w p => p.1 j - DPTheory.AdaptiveMachineUnlearning.StorageProblem.dotSign w p.2 / 4
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.excess` (`def`, L1999)

```lean
def DPTheory.AdaptiveMachineUnlearning.StorageProblem.excess :
{k T : ℕ} →
  T ≤ k →
    DPTheory.AdaptiveMachineUnlearning.Blocks k T →
      Fin T → DPTheory.AdaptiveMachineUnlearning.StorageProblem.Point k → ℝ
:=
fun {k T} h w i p =>
  DPTheory.AdaptiveMachineUnlearning.StorageProblem.population h w i p -
    DPTheory.AdaptiveMachineUnlearning.StorageProblem.population h w i
      (DPTheory.AdaptiveMachineUnlearning.StorageProblem.best h i (w i))
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.axis` (`def`, L2018)

```lean
def DPTheory.AdaptiveMachineUnlearning.StorageProblem.axis :
{T : ℕ} → {A : Type} → Fin T × A → Fin T → ℝ
:=
fun {T} {A} q j => if j = q.1 then 1 else 0
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.readY` (`def`, L2019)

```lean
def DPTheory.AdaptiveMachineUnlearning.StorageProblem.readY :
{k T : ℕ} →
  {A : Type} →
    (A → DPTheory.AdaptiveMachineUnlearning.StorageProblem.Point k) →
      Fin T × A → DPTheory.AdaptiveMachineUnlearning.StorageProblem.Vec k
:=
fun {k T} {A} out q => (↑(out q.2)).2
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.deleted` (`def`, L2047)

```lean
def DPTheory.AdaptiveMachineUnlearning.StorageProblem.deleted :
{n : ℕ} → {A : Type} → [DecidableEq A] → A → (Fin n → A) → Finset (Fin n)
:=
fun {n} {A} [DecidableEq A] a s => {j | s j = a}
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.bad` (`def`, L2049)

```lean
def DPTheory.AdaptiveMachineUnlearning.StorageProblem.bad :
{n : ℕ} → ℕ → Finset (Fin n) → ℝ
:=
fun {n} m D => if 1 ≤ D.card ∧ D.card ≤ m then 0 else 1
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.retain` (`def`, L2113)

```lean
def DPTheory.AdaptiveMachineUnlearning.StorageProblem.retain :
{n : ℕ} → {X : Type} → Finset (Fin n) → (Fin n → X) → Fin n → Option X
:=
fun {n} {X} D s j => if j ∈ D then none else some (s j)
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.Sample` (`abbrev`, L2153)

```lean
abbrev DPTheory.AdaptiveMachineUnlearning.StorageProblem.Sample :
ℕ → ℕ → ℕ → Type
:=
fun n k T => Fin n → DPTheory.AdaptiveMachineUnlearning.StorageProblem.Record k T
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.Batch` (`abbrev`, L2154)

```lean
abbrev DPTheory.AdaptiveMachineUnlearning.StorageProblem.Batch :
ℕ → ℕ → ℕ → Type
:=
fun n k T => Fin n → Option (DPTheory.AdaptiveMachineUnlearning.StorageProblem.Record k T)
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.Requests` (`abbrev`, L2155)

```lean
abbrev DPTheory.AdaptiveMachineUnlearning.StorageProblem.Requests :
ℕ → ℕ → ℕ → Type
:=
fun n k T => List (Fin n × DPTheory.AdaptiveMachineUnlearning.StorageProblem.Record k T)
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.requests` (`def`, L2157)

```lean
def DPTheory.AdaptiveMachineUnlearning.StorageProblem.requests :
{n k T : ℕ} →
  DPTheory.AdaptiveMachineUnlearning.StorageProblem.Sample n k T →
    Finset (Fin n) → DPTheory.AdaptiveMachineUnlearning.StorageProblem.Requests n k T
:=
fun {n k T} s D => List.map (fun j => (j, s j)) (D.sort fun x1 x2 => x1 ≤ x2)
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.query` (`def`, L2165)

```lean
def DPTheory.AdaptiveMachineUnlearning.StorageProblem.query :
{n k T : ℕ} →
  Fin T →
    (Fin n → DPTheory.AdaptiveMachineUnlearning.StorageProblem.Tag T) →
      DPTheory.AdaptiveMachineUnlearning.StorageProblem.Requests n k T
:=
fun {n k T} i s =>
  DPTheory.AdaptiveMachineUnlearning.StorageProblem.requests (fun x => (i, none))
    (DPTheory.AdaptiveMachineUnlearning.StorageProblem.deleted
      (DPTheory.AdaptiveMachineUnlearning.StorageProblem.positive i) s)
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.Learner` (`structure`, L2175)

```lean
structure DPTheory.AdaptiveMachineUnlearning.StorageProblem.Learner : ℕ → ℕ → ℕ → ℕ → Type → Type where
  .out : {n k T B : ℕ} →
  {A : Type} →
    DPTheory.AdaptiveMachineUnlearning.StorageProblem.Learner n k T B A →
      A → DPTheory.AdaptiveMachineUnlearning.StorageProblem.Point k
  .encode : {n k T B : ℕ} →
  {A : Type} →
    DPTheory.AdaptiveMachineUnlearning.StorageProblem.Learner n k T B A →
      DPTheory.AdaptiveMachineUnlearning.StorageProblem.Sample n k T →
        PMF (DPTheory.AdaptiveMachineUnlearning.Bits B)
  .update : {n k T B : ℕ} →
  {A : Type} →
    DPTheory.AdaptiveMachineUnlearning.StorageProblem.Learner n k T B A →
      DPTheory.AdaptiveMachineUnlearning.Bits B →
        DPTheory.AdaptiveMachineUnlearning.StorageProblem.Requests n k T → PMF A
  .fresh : {n k T B : ℕ} →
  {A : Type} →
    DPTheory.AdaptiveMachineUnlearning.StorageProblem.Learner n k T B A →
      DPTheory.AdaptiveMachineUnlearning.StorageProblem.Batch n k T → PMF A
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.Marginal` (`def`, L2183)

```lean
def DPTheory.AdaptiveMachineUnlearning.StorageProblem.Marginal :
{n k T B : ℕ} →
  {A : Type} →
    [MeasurableSpace A] →
      DPTheory.AdaptiveMachineUnlearning.StorageProblem.Learner n k T B A → ℕ → ℝ → ℝ → Prop
:=
fun {n k T B} {A} [MeasurableSpace A] L m ε δ =>
  ∀ (s : DPTheory.AdaptiveMachineUnlearning.StorageProblem.Sample n k T) (D : Finset (Fin n)),
    1 ≤ D.card →
      D.card ≤ m →
        DPTheory.AdaptiveMachineUnlearning.Certified
          ((L.encode s).bind fun b =>
              L.update b (DPTheory.AdaptiveMachineUnlearning.StorageProblem.requests s D)).toMeasure
          (L.fresh (DPTheory.AdaptiveMachineUnlearning.StorageProblem.retain D s)).toMeasure ε δ
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.Accurate` (`def`, L2188)

```lean
def DPTheory.AdaptiveMachineUnlearning.StorageProblem.Accurate :
{n k T B : ℕ} →
  {A : Type} →
    [Fintype A] →
      T ≤ k → DPTheory.AdaptiveMachineUnlearning.StorageProblem.Learner n k T B A → ℕ → ℝ → Prop
:=
fun {n k T B} {A} [Fintype A] h L m α =>
  ∀ (w : DPTheory.AdaptiveMachineUnlearning.Blocks k T) (i : Fin T) (D : Finset (Fin n)),
    D.card ≤ m →
      (DPTheory.AdaptiveMachineUnlearning.avg
          (DPTheory.AdaptiveMachineUnlearning.StorageProblem.uniform
            (Fin n → DPTheory.AdaptiveMachineUnlearning.StorageProblem.Other i))
          fun t =>
          DPTheory.AdaptiveMachineUnlearning.avg
            (L.fresh
              (DPTheory.AdaptiveMachineUnlearning.StorageProblem.retain D fun j =>
                DPTheory.AdaptiveMachineUnlearning.StorageProblem.recordOf w ↑(t j)))
            fun y => DPTheory.AdaptiveMachineUnlearning.StorageProblem.excess h w i (L.out y)) ≤
        α
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.trial` (`def`, L2198)

```lean
def DPTheory.AdaptiveMachineUnlearning.StorageProblem.trial :
{n k T B : ℕ} →
  {A : Type} →
    DPTheory.AdaptiveMachineUnlearning.StorageProblem.Learner n k T B A →
      ℕ → Finset (Fin n) → DPTheory.AdaptiveMachineUnlearning.StorageProblem.Batch n k T → PMF A
:=
fun {n k T B} {A} L m D s => if 1 ≤ D.card ∧ D.card ≤ m then L.fresh s else L.fresh fun x => none
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.decoder` (`def`, L2201)

```lean
def DPTheory.AdaptiveMachineUnlearning.StorageProblem.decoder :
{n k T B : ℕ} →
  {A : Type} →
    DPTheory.AdaptiveMachineUnlearning.StorageProblem.Learner n k T B A →
      ℕ →
        (Fin n → DPTheory.AdaptiveMachineUnlearning.StorageProblem.Tag T) →
          DPTheory.AdaptiveMachineUnlearning.Bits B → Fin T → PMF (Fin T × A)
:=
fun {n k T B} {A} L m s b i =>
  have D :=
    DPTheory.AdaptiveMachineUnlearning.StorageProblem.deleted
      (DPTheory.AdaptiveMachineUnlearning.StorageProblem.positive i) s;
  PMF.map (Prod.mk i)
    (if 1 ≤ D.card ∧ D.card ≤ m then
      L.update b (DPTheory.AdaptiveMachineUnlearning.StorageProblem.query i s)
    else L.fresh fun x => none)
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.benchmark` (`def`, L2206)

```lean
def DPTheory.AdaptiveMachineUnlearning.StorageProblem.benchmark :
{n k T B : ℕ} →
  {A : Type} →
    [inst : MeasurableSpace A] →
      DPTheory.AdaptiveMachineUnlearning.StorageProblem.Learner n k T B A →
        ℕ →
          DPTheory.AdaptiveMachineUnlearning.Blocks k T →
            Fin T →
              (Fin n → DPTheory.AdaptiveMachineUnlearning.StorageProblem.Tag T) →
                MeasureTheory.Measure (Fin T × A)
:=
fun {n k T B} {A} [MeasurableSpace A] L m w i s =>
  have D :=
    DPTheory.AdaptiveMachineUnlearning.StorageProblem.deleted
      (DPTheory.AdaptiveMachineUnlearning.StorageProblem.positive i) s;
  (PMF.map (Prod.mk i)
      (DPTheory.AdaptiveMachineUnlearning.StorageProblem.trial L m D
        (DPTheory.AdaptiveMachineUnlearning.StorageProblem.retain D
          (DPTheory.AdaptiveMachineUnlearning.StorageProblem.recordOf w ∘ s)))).toMeasure
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.revealed` (`def`, L2383)

```lean
def DPTheory.AdaptiveMachineUnlearning.StorageProblem.revealed :
{n k : ℕ} →
  DPTheory.AdaptiveMachineUnlearning.StorageProblem.Batch n k 1 →
    DPTheory.AdaptiveMachineUnlearning.Signs k → Prop
:=
fun {n k} s v => ∃ j, s j = some (0, some (some v))
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.recover` (`def`, L2387)

```lean
def DPTheory.AdaptiveMachineUnlearning.StorageProblem.recover :
{n k : ℕ} →
  DPTheory.AdaptiveMachineUnlearning.StorageProblem.Batch n k 1 →
    DPTheory.AdaptiveMachineUnlearning.Signs k
:=
fun {n k} s =>
  if h : ∃ v, DPTheory.AdaptiveMachineUnlearning.StorageProblem.revealed s v then Classical.choose h
  else fun x => false
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.archive` (`def`, L2390)

```lean
def DPTheory.AdaptiveMachineUnlearning.StorageProblem.archive :
{n k B : ℕ} →
  1 ≤ k →
    (DPTheory.AdaptiveMachineUnlearning.StorageProblem.Sample n k 1 ↪
        DPTheory.AdaptiveMachineUnlearning.Bits B) →
      DPTheory.AdaptiveMachineUnlearning.StorageProblem.Learner n k 1 B
        (DPTheory.AdaptiveMachineUnlearning.Signs k)
:=
fun {n k B} hk e =>
  { out := DPTheory.AdaptiveMachineUnlearning.StorageProblem.best hk 0,
    encode := fun s => PMF.pure (e s),
    update := fun b l =>
      PMF.pure
        (DPTheory.AdaptiveMachineUnlearning.StorageProblem.recover
          (DPTheory.AdaptiveMachineUnlearning.StorageProblem.retain (List.map Prod.fst l).toFinset
            (Function.invFun (⇑e) b))),
    fresh := fun s => PMF.pure (DPTheory.AdaptiveMachineUnlearning.StorageProblem.recover s) }
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.minus` (`def`, L2404)

```lean
def DPTheory.AdaptiveMachineUnlearning.StorageProblem.minus :
(i : Fin 1) → DPTheory.AdaptiveMachineUnlearning.StorageProblem.Other i
:=
fun i => ⟨(i, some none), ⋯⟩
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (117)

### `DPTheory.AdaptiveMachineUnlearning.certified_self` (`theorem`, L84)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.certified_self :
∀ {Y : Type} [inst : MeasurableSpace Y] (μ : MeasureTheory.Measure Y)
  [MeasureTheory.IsProbabilityMeasure μ], DPTheory.AdaptiveMachineUnlearning.Certified μ μ 0 0
```

### `DPTheory.AdaptiveMachineUnlearning.certified_exact` (`theorem`, L89)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.certified_exact :
∀ {Y : Type} [inst : MeasurableSpace Y] {μ ν : MeasureTheory.Measure Y},
  DPTheory.AdaptiveMachineUnlearning.Certified μ ν 0 0 → μ = ν
```

### `DPTheory.AdaptiveMachineUnlearning.unchanged` (`theorem`, L114)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.unchanged :
∀ {X : Type} [inst : DecidableEq X] {K : ℕ} [inst_1 : NeZero K]
  (s : DPTheory.AdaptiveMachineUnlearning.Data X) (u : DPTheory.AdaptiveMachineUnlearning.Request X)
  (k : Fin K),
  k ≠ DPTheory.AdaptiveMachineUnlearning.bucket K u.2.1 →
    DPTheory.AdaptiveMachineUnlearning.shard (DPTheory.AdaptiveMachineUnlearning.edit s u) k =
      DPTheory.AdaptiveMachineUnlearning.shard s k
```

### `DPTheory.AdaptiveMachineUnlearning.update_train` (`theorem`, L134)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.update_train :
∀ {X W : Type} [inst : DecidableEq X] {K : ℕ} [inst_1 : NeZero K]
  (solve : DPTheory.AdaptiveMachineUnlearning.Data X → W)
  (s : DPTheory.AdaptiveMachineUnlearning.Data X)
  (u : DPTheory.AdaptiveMachineUnlearning.Request X),
  DPTheory.AdaptiveMachineUnlearning.update solve
      (DPTheory.AdaptiveMachineUnlearning.train solve K s) u =
    DPTheory.AdaptiveMachineUnlearning.train solve K (DPTheory.AdaptiveMachineUnlearning.edit s u)
```

### `DPTheory.AdaptiveMachineUnlearning.history_exact` (`theorem`, L142)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.history_exact :
∀ {X W : Type} [inst : DecidableEq X] {K : ℕ} [inst_1 : NeZero K]
  (solve : DPTheory.AdaptiveMachineUnlearning.Data X → W)
  (s : DPTheory.AdaptiveMachineUnlearning.Data X)
  (us : List (DPTheory.AdaptiveMachineUnlearning.Request X)),
  List.foldl (DPTheory.AdaptiveMachineUnlearning.update solve)
      (DPTheory.AdaptiveMachineUnlearning.train solve K s) us =
    DPTheory.AdaptiveMachineUnlearning.train solve K
      (List.foldl DPTheory.AdaptiveMachineUnlearning.edit s us)
```

### `DPTheory.AdaptiveMachineUnlearning.disa_conditional` (`theorem`, L148)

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

### `DPTheory.AdaptiveMachineUnlearning.load_bound` (`theorem`, L165)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.load_bound :
∀ {X : Type} [inst : DecidableEq X] {K : ℕ} [inst_1 : NeZero K]
  (s : DPTheory.AdaptiveMachineUnlearning.Data X)
  (us : List (DPTheory.AdaptiveMachineUnlearning.Request X)) (k : Fin K),
  (DPTheory.AdaptiveMachineUnlearning.shard
        (List.foldl DPTheory.AdaptiveMachineUnlearning.edit s us) k).card ≤
    (DPTheory.AdaptiveMachineUnlearning.shard s k).card +
      DPTheory.AdaptiveMachineUnlearning.arrivals k us
```

### `DPTheory.AdaptiveMachineUnlearning.pass_calls` (`theorem`, L190)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.pass_calls :
∀ {X A : Type} (step : A → ℕ × X → A) (a : A) (s : DPTheory.AdaptiveMachineUnlearning.Data X),
  (DPTheory.AdaptiveMachineUnlearning.pass step a s).2 = Finset.card s
```

### `DPTheory.AdaptiveMachineUnlearning.balanced_calls` (`theorem`, L199)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.balanced_calls :
∀ {X : Type} [inst : DecidableEq X] {K : ℕ} [inst_1 : NeZero K] {A : Type} (step : A → ℕ × X → A)
  (a : A) (s : DPTheory.AdaptiveMachineUnlearning.Data X)
  (us : List (DPTheory.AdaptiveMachineUnlearning.Request X)) (k : Fin K) {q b : ℕ},
  (DPTheory.AdaptiveMachineUnlearning.shard s k).card ≤ q →
    DPTheory.AdaptiveMachineUnlearning.arrivals k us ≤ b →
      (DPTheory.AdaptiveMachineUnlearning.pass step a
            (DPTheory.AdaptiveMachineUnlearning.shard
              (List.foldl DPTheory.AdaptiveMachineUnlearning.edit s us) k)).2 ≤
        q + b
```

### `DPTheory.AdaptiveMachineUnlearning.deletion_calls` (`theorem`, L206)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.deletion_calls :
∀ {X : Type} [inst : DecidableEq X] {K : ℕ} [inst_1 : NeZero K] {A : Type} (step : A → ℕ × X → A)
  (a : A) (s : DPTheory.AdaptiveMachineUnlearning.Data X)
  (us : List (DPTheory.AdaptiveMachineUnlearning.Request X)) (k : Fin K),
  (∀ u ∈ us, u.1 = false) →
    (DPTheory.AdaptiveMachineUnlearning.pass step a
          (DPTheory.AdaptiveMachineUnlearning.shard
            (List.foldl DPTheory.AdaptiveMachineUnlearning.edit s us) k)).2 ≤
      (DPTheory.AdaptiveMachineUnlearning.shard s k).card
```

### `DPTheory.AdaptiveMachineUnlearning.initial_load` (`theorem`, L219)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.initial_load :
∀ {X : Type} [inst : DecidableEq X] {K : ℕ} [inst_1 : NeZero K] (x : ℕ → X) {n q : ℕ} (k : Fin K),
  n ≤ K * q →
    (DPTheory.AdaptiveMachineUnlearning.shard (DPTheory.AdaptiveMachineUnlearning.initialData x n)
          k).card ≤
      q
```

### `DPTheory.AdaptiveMachineUnlearning.conditional_product` (`theorem`, L255)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.conditional_product :
∀ {Y : Type} [inst : MeasurableSpace Y] {m : ℕ} {μ : MeasureTheory.Measure (Fin m → Y)}
  [MeasureTheory.IsProbabilityMeasure μ] {p : Fin m → MeasureTheory.Measure Y}
  [∀ (i : Fin m), MeasureTheory.IsProbabilityMeasure (p i)],
  DPTheory.AdaptiveMachineUnlearning.ConditionalRounds μ p 0 0 → μ = MeasureTheory.Measure.pi p
```

### `DPTheory.AdaptiveMachineUnlearning.joint_sqrt_penalty` (`theorem`, L283)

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

### `DPTheory.AdaptiveMachineUnlearning.chain_close` (`theorem`, L310)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.chain_close :
∀ {Y : Type} [inst : MeasurableSpace Y] {μ ν ρ : MeasureTheory.Measure Y} {a b c d : ℝ},
  DPTheory.EpsDeltaClose μ ν a b →
    DPTheory.EpsDeltaClose ν ρ c d →
      0 ≤ b → 0 ≤ d → DPTheory.EpsDeltaClose μ ρ (a + c) (b + Real.exp a * d)
```

### `DPTheory.AdaptiveMachineUnlearning.transfer_joint` (`theorem`, L320)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.transfer_joint :
∀ {Y : Type} [inst : MeasurableSpace Y] {D : Type} [Nonempty D]
  {law fresh : D → MeasureTheory.Measure Y} {adj : D → D → Prop} {ε δ c d : ℝ},
  DPTheory.ProbApproxDP law adj ε δ →
    DPTheory.AdaptiveMachineUnlearning.Conditional law fresh c d →
      DPTheory.ProbApproxDP fresh adj (ε + 2 * c) (Real.exp c * δ + (1 + Real.exp (c + ε)) * d)
```

### `DPTheory.AdaptiveMachineUnlearning.zero_update_dp` (`theorem`, L341)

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

### `DPTheory.AdaptiveMachineUnlearning.cap_count` (`theorem`, L367)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.cap_count :
∀ {Y : Type} {k : ℕ} (v : Y → Fin k → ℝ) (y : Y),
  ∑ j, v y j ^ 2 ≤ 1 →
    Real.exp (↑k / 8) * ∑ w, (DPTheory.AdaptiveMachineUnlearning.cap v w).indicator 1 y ≤
      ↑(Fintype.card (DPTheory.AdaptiveMachineUnlearning.Signs k))
```

### `DPTheory.AdaptiveMachineUnlearning.decoder_mgf` (`theorem`, L403)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.decoder_mgf :
∀ {Y : Type} [inst : MeasurableSpace Y] {k : ℕ} (v : Y → Fin k → ℝ),
  (∀ (y : Y), ∑ j, v y j ^ 2 ≤ 1) →
    (∀ (w : DPTheory.AdaptiveMachineUnlearning.Signs k),
        MeasurableSet (DPTheory.AdaptiveMachineUnlearning.cap v w)) →
      ∀ (μ : MeasureTheory.Measure Y) [MeasureTheory.IsProbabilityMeasure μ],
        ∑ w, Real.exp (↑k / 8 * μ.real (DPTheory.AdaptiveMachineUnlearning.cap v w)) ≤
          2 * ↑(Fintype.card (DPTheory.AdaptiveMachineUnlearning.Signs k))
```

### `DPTheory.AdaptiveMachineUnlearning.storage_moment` (`theorem`, L433)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.storage_moment :
∀ {Y : Type} [inst : MeasurableSpace Y] {k T B : ℕ} (v : Y → Fin k → ℝ),
  (∀ (y : Y), ∑ j, v y j ^ 2 ≤ 1) →
    (∀ (w : DPTheory.AdaptiveMachineUnlearning.Signs k),
        MeasurableSet (DPTheory.AdaptiveMachineUnlearning.cap v w)) →
      ∀ (dec : DPTheory.AdaptiveMachineUnlearning.Bits B → Fin T → MeasureTheory.Measure Y)
        [∀ (b : DPTheory.AdaptiveMachineUnlearning.Bits B) (i : Fin T),
            MeasureTheory.IsProbabilityMeasure (dec b i)],
        ∑ w, ∑ b, Real.exp (↑k / 8 * DPTheory.AdaptiveMachineUnlearning.score v dec w b) ≤
          ↑(Fintype.card (DPTheory.AdaptiveMachineUnlearning.Blocks k T)) * 2 ^ (B + T)
```

### `DPTheory.AdaptiveMachineUnlearning.mass_one` (`theorem`, L457)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.mass_one :
∀ {S : Type} [inst : Fintype S] (p : PMF S), ∑ s, (p s).toReal = 1
```

### `DPTheory.AdaptiveMachineUnlearning.avg_exp` (`theorem`, L462)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.avg_exp :
∀ {S : Type} [inst : Fintype S] (p : PMF S) (a : ℝ) (f : S → ℝ),
  Real.exp (a * DPTheory.AdaptiveMachineUnlearning.avg p f) ≤
    DPTheory.AdaptiveMachineUnlearning.avg p fun s => Real.exp (a * f s)
```

### `DPTheory.AdaptiveMachineUnlearning.avg_mono` (`theorem`, L471)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.avg_mono :
∀ {S : Type} [inst : Fintype S] (p : PMF S) {f g : S → ℝ},
  (∀ (s : S), f s ≤ g s) →
    DPTheory.AdaptiveMachineUnlearning.avg p f ≤ DPTheory.AdaptiveMachineUnlearning.avg p g
```

### `DPTheory.AdaptiveMachineUnlearning.avg_const` (`theorem`, L474)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.avg_const :
∀ {S : Type} [inst : Fintype S] (p : PMF S) (a : ℝ),
  (DPTheory.AdaptiveMachineUnlearning.avg p fun x => a) = a
```

### `DPTheory.AdaptiveMachineUnlearning.avg_sum` (`theorem`, L477)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.avg_sum :
∀ {S : Type} [inst : Fintype S] {I : Type} [inst_1 : Fintype I] (p : PMF S) (f : S → I → ℝ),
  (DPTheory.AdaptiveMachineUnlearning.avg p fun s => ∑ i, f s i) =
    ∑ i, DPTheory.AdaptiveMachineUnlearning.avg p fun s => f s i
```

### `DPTheory.AdaptiveMachineUnlearning.bind_real` (`theorem`, L482)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.bind_real :
∀ {Y : Type} [inst : MeasurableSpace Y] {S : Type} [inst_1 : Fintype S] (p : PMF S) (f : S → PMF Y)
  {e : Set Y},
  MeasurableSet e →
    (p.bind f).toMeasure.real e =
      DPTheory.AdaptiveMachineUnlearning.avg p fun s => (f s).toMeasure.real e
```

### `DPTheory.AdaptiveMachineUnlearning.success_transfer` (`theorem`, L489)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.success_transfer :
∀ {Y : Type} [inst : MeasurableSpace Y] {S : Type} [inst_1 : Fintype S] (p : PMF S)
  (fresh actual : S → MeasureTheory.Measure Y)
  [∀ (s : S), MeasureTheory.IsProbabilityMeasure (fresh s)]
  [∀ (s : S), MeasureTheory.IsProbabilityMeasure (actual s)] {ε δ : ℝ},
  δ ≤ 1 / 4 →
    DPTheory.AdaptiveMachineUnlearning.Conditional actual fresh ε δ →
      ∀ {e : Set Y},
        MeasurableSet e →
          (0.89 ≤ DPTheory.AdaptiveMachineUnlearning.avg p fun s => (fresh s).real e) →
            0.64 * Real.exp (-ε) ≤
              DPTheory.AdaptiveMachineUnlearning.avg p fun s => (actual s).real e
```

### `DPTheory.AdaptiveMachineUnlearning.storage_bits` (`theorem`, L511)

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

### `DPTheory.AdaptiveMachineUnlearning.pair_dp` (`theorem`, L580)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.pair_dp :
∀ {D A C : Type} [inst : MeasurableSpace A] [DiscreteMeasurableSpace A] [inst_2 : MeasurableSpace C]
  [DiscreteMeasurableSpace C] {adj : D → D → Prop} {p : D → PMF A} {q : D → PMF C} {a b : ℝ},
  DPTheory.PureDP (fun x => (p x).toMeasure) adj a →
    DPTheory.PureDP (fun x => (q x).toMeasure) adj b →
      DPTheory.PureDP (fun x => (DPTheory.AdaptiveMachineUnlearning.pair (p x) (q x)).toMeasure) adj
        (a + b)
```

### `DPTheory.AdaptiveMachineUnlearning.tree_budget` (`theorem`, L600)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.tree_budget :
0 < DPTheory.AdaptiveMachineUnlearning.treeBudget ∧
  DPTheory.AdaptiveMachineUnlearning.treeBudget ≤ 1
```

### `DPTheory.AdaptiveMachineUnlearning.tree_joint` (`theorem`, L607)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.tree_joint :
DPTheory.ProbPureDP (fun x => (DPTheory.AdaptiveMachineUnlearning.tree x).toMeasure)
  (fun x x_1 => True) DPTheory.AdaptiveMachineUnlearning.treeBudget
```

### `DPTheory.AdaptiveMachineUnlearning.node_xor` (`theorem`, L621)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.node_xor :
∀ (b a : Bool),
  PMF.map (fun c => b ^^ c) (DPTheory.AdaptiveMachineUnlearning.node a) =
    PMF.map (fun c => b ^^ a ^^ c) (DPTheory.AdaptiveMachineUnlearning.node false)
```

### `DPTheory.AdaptiveMachineUnlearning.fresh_xor` (`theorem`, L627)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.fresh_xor :
∀ (a b : Bool),
  ((DPTheory.AdaptiveMachineUnlearning.node a).bind fun z =>
      PMF.map (fun c => z ^^ c) (DPTheory.AdaptiveMachineUnlearning.node b)) =
    DPTheory.AdaptiveMachineUnlearning.freshParity (a ^^ b)
```

### `DPTheory.AdaptiveMachineUnlearning.drop_map` (`theorem`, L639)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.drop_map :
∀ {A C : Type} (p : PMF A) (c : C), PMF.map (fun x => c) p = PMF.pure c
```

### `DPTheory.AdaptiveMachineUnlearning.bind_to_map` (`theorem`, L642)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.bind_to_map :
∀ {A C : Type} (p : PMF A) (f : A → C), (p.bind fun x => PMF.pure (f x)) = PMF.map f p
```

### `DPTheory.AdaptiveMachineUnlearning.tree_marginal` (`theorem`, L645)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.tree_marginal :
∀ (x : DPTheory.AdaptiveMachineUnlearning.Triple),
  DPTheory.AdaptiveMachineUnlearning.Certified
      (PMF.map Prod.fst (DPTheory.AdaptiveMachineUnlearning.tree x)).toMeasure
      (DPTheory.AdaptiveMachineUnlearning.freshParity (x.2.2 ^^ (x.1 ^^ x.2.1))).toMeasure 0 0 ∧
    DPTheory.AdaptiveMachineUnlearning.Certified
        (PMF.map (fun y => y.2.1) (DPTheory.AdaptiveMachineUnlearning.tree x)).toMeasure
        (DPTheory.AdaptiveMachineUnlearning.freshParity (x.2.2 ^^ x.2.1)).toMeasure 0 0 ∧
      DPTheory.AdaptiveMachineUnlearning.Certified
        (PMF.map (fun y => y.2.2) (DPTheory.AdaptiveMachineUnlearning.tree x)).toMeasure
        (DPTheory.AdaptiveMachineUnlearning.freshParity x.2.2).toMeasure 0 0
```

### `DPTheory.AdaptiveMachineUnlearning.fresh_mass` (`theorem`, L662)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.fresh_mass :
((DPTheory.AdaptiveMachineUnlearning.freshParity false) false).toReal = 25 / 49
```

### `DPTheory.AdaptiveMachineUnlearning.shared_mass` (`theorem`, L667)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.shared_mass :
((DPTheory.AdaptiveMachineUnlearning.firstTwo DPTheory.AdaptiveMachineUnlearning.zeros)
      (false, false)).toReal =
  13 / 49
```

### `DPTheory.AdaptiveMachineUnlearning.gate_support` (`theorem`, L708)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.gate_support :
∀ (t : ℝ),
  0 ≤ DPTheory.AdaptiveMachineUnlearning.gate t ∧
    t - 1 / 8 ≤ DPTheory.AdaptiveMachineUnlearning.gate t
```

### `DPTheory.AdaptiveMachineUnlearning.correlation_le` (`theorem`, L730)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.correlation_le :
∀ {Y : Type} {k : ℕ},
  0 < k →
    ∀ (v : Y → Fin k → ℝ),
      (∀ (y : Y), ∑ j, v y j ^ 2 ≤ 1) →
        ∀ (w : DPTheory.AdaptiveMachineUnlearning.Signs k) (y : Y),
          DPTheory.AdaptiveMachineUnlearning.correlation v w y ≤ 1
```

### `DPTheory.AdaptiveMachineUnlearning.selector_gap` (`theorem`, L750)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.selector_gap :
∀ {Y : Type} {k T : ℕ},
  0 < k →
    ∀ (u : Y → Fin T → ℝ) (v : Y → Fin k → ℝ),
      (∀ (y : Y) (i : Fin T), u y i ≤ 1) →
        (∀ (y : Y), ∑ j, v y j ^ 2 ≤ 1) →
          ∀ (w : DPTheory.AdaptiveMachineUnlearning.Blocks k T) (i : Fin T) (y : Y),
            1 ≤
              (DPTheory.AdaptiveMachineUnlearning.cap v (w i)).indicator 1 y +
                384 * ↑T * DPTheory.AdaptiveMachineUnlearning.selectorRisk u v w i y
```

### `DPTheory.AdaptiveMachineUnlearning.storage_risk` (`theorem`, L775)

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

### `DPTheory.AdaptiveMachineUnlearning.overload` (`theorem`, L826)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.overload :
have s := DPTheory.AdaptiveMachineUnlearning.initialData (fun x => false) 16;
have us := List.map (fun i => (true, 16 + 4 * i, true)) (List.range 8);
(DPTheory.AdaptiveMachineUnlearning.shard (List.foldl DPTheory.AdaptiveMachineUnlearning.edit s us)
        0).card =
    12 ∧
  2 * (16 / 4) < 12
```

### `DPTheory.AdaptiveMachineUnlearning.square_regime` (`theorem`, L834)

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

### `DPTheory.AdaptiveMachineUnlearning.hits_mean` (`theorem`, L865)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.hits_mean :
∀ {n : ℕ} (μ : MeasureTheory.Measure Bool) [MeasureTheory.IsProbabilityMeasure μ],
  (∫ (x : Fin n → Bool),
      DPTheory.AdaptiveMachineUnlearning.hits x ∂MeasureTheory.Measure.pi fun x => μ) =
    ↑n * μ.real {true}
```

### `DPTheory.AdaptiveMachineUnlearning.joint_sparse_lower` (`theorem`, L884)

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

### `DPTheory.AdaptiveMachineUnlearning.storage_strict` (`theorem`, L946)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.storage_strict :
∀ {B : ℕ}
  (enc :
    DPTheory.AdaptiveMachineUnlearning.Blocks 64 128 →
      PMF (DPTheory.AdaptiveMachineUnlearning.Bits B))
  (dec :
    DPTheory.AdaptiveMachineUnlearning.Bits B →
      Fin 128 → PMF (DPTheory.AdaptiveMachineUnlearning.Signs 64)),
  DPTheory.AdaptiveMachineUnlearning.reads enc dec → 3 * 128 < B
```

### `DPTheory.AdaptiveMachineUnlearning.mean_spec` (`theorem`, L998)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.mean_spec :
∀ {X : Type} (z : X → ℝ),
  (∀ (x : X), |z x| ≤ 1) →
    ∀ (s : DPTheory.AdaptiveMachineUnlearning.Data X),
      |DPTheory.AdaptiveMachineUnlearning.mean z s| ≤ 1 ∧
        ↑(Finset.card s) * DPTheory.AdaptiveMachineUnlearning.mean z s =
          DPTheory.AdaptiveMachineUnlearning.total z s
```

### `DPTheory.AdaptiveMachineUnlearning.edit_change` (`theorem`, L1009)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.edit_change :
∀ {X : Type} [inst : DecidableEq X] (z : X → ℝ),
  (∀ (x : X), |z x| ≤ 1) →
    ∀ (s : DPTheory.AdaptiveMachineUnlearning.Data X)
      (u : DPTheory.AdaptiveMachineUnlearning.Request X),
      |DPTheory.AdaptiveMachineUnlearning.total z (DPTheory.AdaptiveMachineUnlearning.edit s u) -
              DPTheory.AdaptiveMachineUnlearning.total z s| ≤
          1 ∧
        |↑(Finset.card (DPTheory.AdaptiveMachineUnlearning.edit s u)) - ↑(Finset.card s)| ≤ 1
```

### `DPTheory.AdaptiveMachineUnlearning.total_change` (`theorem`, L1025)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.total_change :
∀ {X : Type} [inst : DecidableEq X] (z : X → ℝ),
  (∀ (x : X), |z x| ≤ 1) →
    ∀ (s : DPTheory.AdaptiveMachineUnlearning.Data X)
      (us : List (DPTheory.AdaptiveMachineUnlearning.Request X)),
      |DPTheory.AdaptiveMachineUnlearning.total z
              (List.foldl DPTheory.AdaptiveMachineUnlearning.edit s us) -
            DPTheory.AdaptiveMachineUnlearning.total z s| ≤
        ↑us.length
```

### `DPTheory.AdaptiveMachineUnlearning.load_drift` (`theorem`, L1035)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.load_drift :
∀ {X : Type} [inst : DecidableEq X] {K : ℕ} [inst_1 : NeZero K]
  (s : DPTheory.AdaptiveMachineUnlearning.Data X)
  (us : List (DPTheory.AdaptiveMachineUnlearning.Request X)) (q : ℕ),
  ∑ k,
      |↑q -
          ↑(DPTheory.AdaptiveMachineUnlearning.shard
                (List.foldl DPTheory.AdaptiveMachineUnlearning.edit s us) k).card| ≤
    ∑ k, |↑q - ↑(DPTheory.AdaptiveMachineUnlearning.shard s k).card| + ↑us.length
```

### `DPTheory.AdaptiveMachineUnlearning.total_split` (`theorem`, L1061)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.total_split :
∀ {X : Type} {K : ℕ} [inst : NeZero K] (z : X → ℝ) (s : DPTheory.AdaptiveMachineUnlearning.Data X),
  ∑ k, DPTheory.AdaptiveMachineUnlearning.total z (DPTheory.AdaptiveMachineUnlearning.shard s k) =
    DPTheory.AdaptiveMachineUnlearning.total z s
```

### `DPTheory.AdaptiveMachineUnlearning.quadratic_disa` (`theorem`, L1067)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.quadratic_disa :
∀ {X : Type} [inst : DecidableEq X] {K : ℕ} [inst_1 : NeZero K] (z : X → ℝ),
  (∀ (x : X), |z x| ≤ 1) →
    ∀ (s : DPTheory.AdaptiveMachineUnlearning.Data X)
      (us : List (DPTheory.AdaptiveMachineUnlearning.Request X)) {q : ℕ},
      0 < q →
        (∀ (k : Fin K), (DPTheory.AdaptiveMachineUnlearning.shard s k).card = q) →
          ∀ (μ : ℝ),
            (DPTheory.AdaptiveMachineUnlearning.disaMean K z
                      (List.foldl DPTheory.AdaptiveMachineUnlearning.edit s us) -
                    μ) ^
                  2 /
                2 ≤
              (DPTheory.AdaptiveMachineUnlearning.total z s / (↑K * ↑q) - μ) ^ 2 +
                (2 * ↑us.length / (↑K * ↑q)) ^ 2
```

### `DPTheory.AdaptiveMachineUnlearning.equal_initial` (`theorem`, L1103)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.equal_initial :
∀ {X : Type} [inst : DecidableEq X] {K : ℕ} [inst_1 : NeZero K] (x : ℕ → X) (q : ℕ) (k : Fin K),
  (DPTheory.AdaptiveMachineUnlearning.shard
        (DPTheory.AdaptiveMachineUnlearning.initialData x (K * q)) k).card =
    q
```

### `DPTheory.AdaptiveMachineUnlearning.iid_mse` (`theorem`, L1123)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.iid_mse :
∀ {X : Type} [Fintype X] [inst : MeasurableSpace X] [MeasurableSingletonClass X] {n : ℕ},
  0 < n →
    ∀ (μ : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure μ] (z : X → ℝ),
      (∀ (x : X), |z x| ≤ 1) →
        (∫ (x : Fin n → X),
            ((∑ i, z (x i)) / ↑n - ∫ (y : X), z y ∂μ) ^ 2 ∂MeasureTheory.Measure.pi fun x => μ) ≤
          1 / ↑n
```

### `DPTheory.AdaptiveMachineUnlearning.adaptive_quadratic_risk` (`theorem`, L1166)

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

### `DPTheory.AdaptiveMachineUnlearning.common_of_hamming` (`theorem`, L1204)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.common_of_hamming :
∀ {n m : ℕ} {X : Type} [inst : DecidableEq X] {x y : Fin n → Option X},
  DPTheory.HammingDist x y ≤ m →
    DPTheory.AdaptiveMachineUnlearning.CommonSurvivors
      (DPTheory.AdaptiveMachineUnlearning.deletes m) x y
```

### `DPTheory.AdaptiveMachineUnlearning.chain_split` (`theorem`, L1211)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.chain_split :
∀ {D : Type} {rel : D → D → Prop} {a b : ℕ} {x y : D},
  DPTheory.AdjChain rel (a + b) x y → ∃ z, DPTheory.AdjChain rel a x z ∧ DPTheory.AdjChain rel b z y
```

### `DPTheory.AdaptiveMachineUnlearning.chain_length` (`theorem`, L1224)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.chain_length :
∀ {n : ℕ} {X : Type} [inst : DecidableEq X] {x y : Fin n → Option X} {r : ℕ},
  DPTheory.AdjChain DPTheory.HammingAdj r x y → DPTheory.HammingDist x y ≤ r
```

### `DPTheory.AdaptiveMachineUnlearning.deletion_groups` (`theorem`, L1232)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.deletion_groups :
∀ {n m : ℕ} {X : Type} [inst : DecidableEq X] {x y : Fin n → Option X} {r : ℕ},
  DPTheory.HammingDist x y ≤ r * m →
    DPTheory.AdjChain
      (DPTheory.AdaptiveMachineUnlearning.CommonSurvivors
        (DPTheory.AdaptiveMachineUnlearning.deletes m))
      r x y
```

### `DPTheory.AdaptiveMachineUnlearning.bootstrap_iid` (`theorem`, L1246)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.bootstrap_iid :
∀ {n N : ℕ} {X : Type} [inst : MeasurableSpace X] (t : Fin N → X)
  (p : MeasureTheory.Measure (Fin N)) [MeasureTheory.IsProbabilityMeasure p],
  MeasureTheory.Measure.map (fun j i => t (j i)) (MeasureTheory.Measure.pi fun x => p) =
    MeasureTheory.Measure.pi fun x => MeasureTheory.Measure.map t p
```

### `DPTheory.AdaptiveMachineUnlearning.bootstrap_privacy` (`theorem`, L1252)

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

### `DPTheory.AdaptiveMachineUnlearning.sparse_dist` (`theorem`, L1279)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.sparse_dist :
∀ {n : ℕ} (x : Fin n → Bool),
  ↑(DPTheory.HammingDist (DPTheory.AdaptiveMachineUnlearning.sparse true x)
        (DPTheory.AdaptiveMachineUnlearning.sparse false x)) =
    DPTheory.AdaptiveMachineUnlearning.hits x
```

### `DPTheory.AdaptiveMachineUnlearning.zero_sparse_lower` (`theorem`, L1290)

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

### `DPTheory.AdaptiveMachineUnlearning.scalar_sign` (`theorem`, L1350)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.scalar_sign :
∀ (stationary : Bool) {η : ℝ},
  0 ≤ η →
    ∀ (x : ℝ),
      0 ≤ DPTheory.AdaptiveMachineUnlearning.scalarLoss stationary η x ∧
        (x ≤ 0 → η ≤ DPTheory.AdaptiveMachineUnlearning.scalarLoss stationary η x)
```

### `DPTheory.AdaptiveMachineUnlearning.scalar_integrable` (`theorem`, L1359)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.scalar_integrable :
∀ (stationary : Bool) {η : ℝ},
  0 ≤ η →
    ∀ (P : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure P] (b : Bool),
      MeasureTheory.Integrable
        (fun x =>
          DPTheory.AdaptiveMachineUnlearning.scalarLoss stationary η
            (DPTheory.AdaptiveMachineUnlearning.signed x b))
        P
```

### `DPTheory.AdaptiveMachineUnlearning.error_to_risk` (`theorem`, L1380)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.error_to_risk :
∀ {n : ℕ} (stationary : Bool) {η : ℝ},
  0 ≤ η →
    ∀ (p : (Fin n → Option Bool) → MeasureTheory.Measure ℝ)
      [∀ (x : Fin n → Option Bool), MeasureTheory.IsProbabilityMeasure (p x)] (x : Fin n → Bool),
      η * DPTheory.AdaptiveMachineUnlearning.errorPair p (Set.Ioi 0) x ≤
        DPTheory.AdaptiveMachineUnlearning.pairedRisk stationary η p x
```

### `DPTheory.AdaptiveMachineUnlearning.joint_scalar_risk` (`theorem`, L1402)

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

### `DPTheory.AdaptiveMachineUnlearning.zero_scalar_risk` (`theorem`, L1419)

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

### `DPTheory.AdaptiveMachineUnlearning.dyadic_step` (`theorem`, L1447)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.dyadic_step :
∀ {N : ℕ} (l : ℕ) (i : Fin N) (t : Fin (N + 1)),
  ((if
          DPTheory.AdaptiveMachineUnlearning.nodeAt l i =
            DPTheory.AdaptiveMachineUnlearning.slot l t then
        1
      else 0) +
      if ↑i / 2 ^ (l + 1) < ↑t / 2 ^ (l + 1) then 1 else 0) =
    if ↑i / 2 ^ l < ↑t / 2 ^ l then 1 else 0
```

### `DPTheory.AdaptiveMachineUnlearning.dyadic_cover` (`theorem`, L1460)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.dyadic_cover :
∀ {N h : ℕ} (i : Fin N) (t : Fin (N + 1)),
  N < 2 ^ h →
    (∑ l,
        if
            DPTheory.AdaptiveMachineUnlearning.nodeAt (↑l) i =
              DPTheory.AdaptiveMachineUnlearning.slot (↑l) t then
          1
        else 0) =
      if ↑i < ↑t then 1 else 0
```

### `DPTheory.AdaptiveMachineUnlearning.dyadic_sum` (`theorem`, L1479)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.dyadic_sum :
∀ {n N h : ℕ} (leaf : Fin n → Fin N) (x : Fin n → ℤ) (t : Fin (N + 1)),
  N < 2 ^ h →
    ∑ l,
        DPTheory.AdaptiveMachineUnlearning.nodeSum leaf (↑l)
          (DPTheory.AdaptiveMachineUnlearning.slot (↑l) t) x =
      DPTheory.AdaptiveMachineUnlearning.survivorSum leaf x t
```

### `DPTheory.AdaptiveMachineUnlearning.node_probability` (`theorem`, L1496)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.node_probability :
∀ {ε : ℝ} (hε : 0 < ε) (z : ℤ),
  MeasureTheory.IsProbabilityMeasure (DPTheory.AdaptiveMachineUnlearning.noisyNode hε z)
```

### `DPTheory.AdaptiveMachineUnlearning.level_probability` (`theorem`, L1502)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.level_probability :
∀ {n N : ℕ} {ε : ℝ} (hε : 0 < ε) (leaf : Fin n → Fin N) (l : ℕ) (x : Fin n → ℤ),
  MeasureTheory.IsProbabilityMeasure (DPTheory.AdaptiveMachineUnlearning.noisyLevel hε leaf l x)
```

### `DPTheory.AdaptiveMachineUnlearning.private_level` (`theorem`, L1506)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.private_level :
∀ {n N : ℕ} {ε : ℝ} (hε : 0 < ε) (leaf : Fin n → Fin N) (l : ℕ),
  DPTheory.PureDP (DPTheory.AdaptiveMachineUnlearning.noisyLevel hε leaf l)
    DPTheory.AdaptiveMachineUnlearning.replaceOne ε
```

### `DPTheory.AdaptiveMachineUnlearning.tree_probability` (`theorem`, L1530)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.tree_probability :
∀ {n N h : ℕ} {ε : ℝ} (hε : 0 < ε) (leaf : Fin n → Fin N) (x : Fin n → ℤ),
  MeasureTheory.IsProbabilityMeasure (DPTheory.AdaptiveMachineUnlearning.noisyTree hε h leaf x)
```

### `DPTheory.AdaptiveMachineUnlearning.padded_tree_private` (`theorem`, L1537)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.padded_tree_private :
∀ {n N : ℕ} {ε : ℝ} (hε : 0 < ε) (h : ℕ) (leaf : Fin n → Fin N),
  DPTheory.ProbPureDP
    (fun x =>
      MeasureTheory.Measure.map DPTheory.AdaptiveMachineUnlearning.releases
        (DPTheory.AdaptiveMachineUnlearning.noisyTree hε h leaf x))
    DPTheory.AdaptiveMachineUnlearning.replaceOne (↑h * ε)
```

### `DPTheory.AdaptiveMachineUnlearning.noise_probability` (`theorem`, L1548)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.noise_probability :
∀ {ε : ℝ} (hε : 0 < ε),
  MeasureTheory.IsProbabilityMeasure (DPTheory.AdaptiveMachineUnlearning.noiseLaw hε)
```

### `DPTheory.AdaptiveMachineUnlearning.padded_tree_marginal` (`theorem`, L1554)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.padded_tree_marginal :
∀ {n N h : ℕ} {ε : ℝ} (hε : 0 < ε) (leaf : Fin n → Fin N) (x : Fin n → ℤ) (t : Fin (N + 1)),
  N < 2 ^ h →
    DPTheory.AdaptiveMachineUnlearning.Certified
      (MeasureTheory.Measure.map (Function.eval t)
        (MeasureTheory.Measure.map DPTheory.AdaptiveMachineUnlearning.releases
          (DPTheory.AdaptiveMachineUnlearning.noisyTree hε h leaf x)))
      (DPTheory.AdaptiveMachineUnlearning.paddedFresh hε h
        (DPTheory.AdaptiveMachineUnlearning.survivorSum leaf x t))
      0 0
```

### `DPTheory.AdaptiveMachineUnlearning.largest_size` (`theorem`, L1598)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.largest_size :
∀ {K : ℕ} [inst : NeZero K] {X : Type} (s : DPTheory.AdaptiveMachineUnlearning.Data X),
  Finset.card s ≤
    K *
      (DPTheory.AdaptiveMachineUnlearning.shard s
          (DPTheory.AdaptiveMachineUnlearning.largest K s)).card
```

### `DPTheory.AdaptiveMachineUnlearning.max_shard_exact` (`theorem`, L1611)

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

### `DPTheory.AdaptiveMachineUnlearning.max_shard_load` (`theorem`, L1621)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.max_shard_load :
∀ {K : ℕ} [inst : NeZero K] {X : Type} [inst_1 : DecidableEq X] (x : ℕ → X) {n q b : ℕ},
  n ≤ K * q →
    ∀ (us : List (DPTheory.AdaptiveMachineUnlearning.Request X)),
      (∀ (k : Fin K), DPTheory.AdaptiveMachineUnlearning.arrivals k us ≤ b) →
        have s :=
          List.foldl DPTheory.AdaptiveMachineUnlearning.edit
            (DPTheory.AdaptiveMachineUnlearning.initialData x n) us;
        (DPTheory.AdaptiveMachineUnlearning.shard s
              (DPTheory.AdaptiveMachineUnlearning.largest K s)).card ≤
          q + b
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.gate_deriv` (`theorem`, L1694)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.StorageProblem.gate_deriv :
∀ (x : ℝ),
  HasDerivAt DPTheory.AdaptiveMachineUnlearning.gate
    (DPTheory.AdaptiveMachineUnlearning.StorageProblem.slope x) x
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.slope_deriv` (`theorem`, L1704)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.StorageProblem.slope_deriv :
∀ (x : ℝ),
  HasDerivAt DPTheory.AdaptiveMachineUnlearning.StorageProblem.slope
    (DPTheory.AdaptiveMachineUnlearning.StorageProblem.curve x) x
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.curve_bounds` (`theorem`, L1714)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.StorageProblem.curve_bounds :
∀ (x : ℝ),
  0 ≤ DPTheory.AdaptiveMachineUnlearning.StorageProblem.curve x ∧
    DPTheory.AdaptiveMachineUnlearning.StorageProblem.curve x ≤ 6
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.gate_convex` (`theorem`, L1722)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.StorageProblem.gate_convex :
ConvexOn ℝ Set.univ DPTheory.AdaptiveMachineUnlearning.gate
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.curve_lip` (`theorem`, L1730)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.StorageProblem.curve_lip :
∀ (x y : ℝ),
  |DPTheory.AdaptiveMachineUnlearning.StorageProblem.curve x -
        DPTheory.AdaptiveMachineUnlearning.StorageProblem.curve y| ≤
    96 * |x - y|
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.instNonemptyOther` (`theorem`, L1761)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.StorageProblem.instNonemptyOther :
∀ {T : ℕ} (i : Fin T), Nonempty (DPTheory.AdaptiveMachineUnlearning.StorageProblem.Other i)
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.dot_bound` (`theorem`, L1775)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.StorageProblem.dot_bound :
∀ {k : ℕ},
  0 < k →
    ∀ (w : DPTheory.AdaptiveMachineUnlearning.Signs k)
      (v : DPTheory.AdaptiveMachineUnlearning.StorageProblem.Vec k),
      DPTheory.AdaptiveMachineUnlearning.StorageProblem.dotSign w v ^ 2 ≤
        DPTheory.AdaptiveMachineUnlearning.StorageProblem.energy v
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.dot_range` (`theorem`, L1787)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.StorageProblem.dot_range :
∀ {k : ℕ},
  0 < k →
    ∀ (w : DPTheory.AdaptiveMachineUnlearning.Signs k)
      (p : DPTheory.AdaptiveMachineUnlearning.StorageProblem.Point k),
      -1 ≤ DPTheory.AdaptiveMachineUnlearning.StorageProblem.dotSign w (↑p).2 ∧
        DPTheory.AdaptiveMachineUnlearning.StorageProblem.dotSign w (↑p).2 ≤ 1
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.unitSign_spec` (`theorem`, L1794)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.StorageProblem.unitSign_spec :
∀ {k : ℕ},
  0 < k →
    ∀ (w : DPTheory.AdaptiveMachineUnlearning.Signs k),
      DPTheory.AdaptiveMachineUnlearning.StorageProblem.energy
            (DPTheory.AdaptiveMachineUnlearning.StorageProblem.unitSign w) =
          1 ∧
        DPTheory.AdaptiveMachineUnlearning.StorageProblem.dotSign w
            (DPTheory.AdaptiveMachineUnlearning.StorageProblem.unitSign w) =
          1
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.uniform_avg` (`theorem`, L1816)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.StorageProblem.uniform_avg :
∀ {A : Type} [inst : Fintype A] [inst_1 : Nonempty A] (f : A → ℝ),
  DPTheory.AdaptiveMachineUnlearning.avg
      (DPTheory.AdaptiveMachineUnlearning.StorageProblem.uniform A) f =
    (∑ x, f x) / ↑(Fintype.card A)
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.population_eq` (`theorem`, L1823)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.StorageProblem.population_eq :
∀ {k T : ℕ} (h : T ≤ k) (w : DPTheory.AdaptiveMachineUnlearning.Blocks k T) (i : Fin T)
  (p : DPTheory.AdaptiveMachineUnlearning.StorageProblem.Point k),
  DPTheory.AdaptiveMachineUnlearning.StorageProblem.population h w i p =
    (-(↑p).1 (Fin.castLE h i) +
        ∑ j,
          DPTheory.AdaptiveMachineUnlearning.gate
            ((↑p).1 (Fin.castLE h j) - 1 / 2 -
              DPTheory.AdaptiveMachineUnlearning.StorageProblem.dotSign (w j) (↑p).2 / 4)) /
      (10 * ↑T - 1)
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.slope_bound` (`theorem`, L1865)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.StorageProblem.slope_bound :
∀ (x : ℝ), |DPTheory.AdaptiveMachineUnlearning.StorageProblem.slope x| ≤ 1
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.coord_bound` (`theorem`, L1876)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.StorageProblem.coord_bound :
∀ {k : ℕ} (v : DPTheory.AdaptiveMachineUnlearning.StorageProblem.Plane k),
  DPTheory.AdaptiveMachineUnlearning.StorageProblem.short v → ∀ (j : Fin k), |v.1 j| ≤ 1
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.linearPart_add` (`theorem`, L1901)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.StorageProblem.linearPart_add :
∀ {k : ℕ} (j : Fin k) (w : DPTheory.AdaptiveMachineUnlearning.Signs k)
  (x y : DPTheory.AdaptiveMachineUnlearning.StorageProblem.Plane k) (a b : ℝ),
  DPTheory.AdaptiveMachineUnlearning.StorageProblem.linearPart j w (a • x + b • y) =
    a * DPTheory.AdaptiveMachineUnlearning.StorageProblem.linearPart j w x +
      b * DPTheory.AdaptiveMachineUnlearning.StorageProblem.linearPart j w y
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.linearPart_bound` (`theorem`, L1911)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.StorageProblem.linearPart_bound :
∀ {k : ℕ} (j : Fin k) (w : DPTheory.AdaptiveMachineUnlearning.Signs k)
  (p : DPTheory.AdaptiveMachineUnlearning.StorageProblem.Plane k),
  DPTheory.AdaptiveMachineUnlearning.StorageProblem.short p →
    |DPTheory.AdaptiveMachineUnlearning.StorageProblem.linearPart j w p| ≤ 1.04
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.payload_regular` (`theorem`, L1922)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.StorageProblem.payload_regular :
∀ {k : ℕ} (j : Fin k) (w : DPTheory.AdaptiveMachineUnlearning.Signs k),
  DPTheory.AdaptiveMachineUnlearning.StorageProblem.Regular fun p =>
    DPTheory.AdaptiveMachineUnlearning.gate
        (DPTheory.AdaptiveMachineUnlearning.StorageProblem.linearPart j w p - 1 / 2) /
      8
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.smooth_convex_loss` (`theorem`, L1969)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.StorageProblem.smooth_convex_loss :
∀ {k T : ℕ} (h : T ≤ k) (z : DPTheory.AdaptiveMachineUnlearning.StorageProblem.Record k T),
  DPTheory.AdaptiveMachineUnlearning.StorageProblem.Regular
    (DPTheory.AdaptiveMachineUnlearning.StorageProblem.loss h z)
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.projected_sum` (`theorem`, L1975)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.StorageProblem.projected_sum :
∀ {k T : ℕ},
  0 < k →
    ∀ (w : DPTheory.AdaptiveMachineUnlearning.Blocks k T) (i : Fin T)
      (v : DPTheory.AdaptiveMachineUnlearning.StorageProblem.Vec k),
      DPTheory.AdaptiveMachineUnlearning.StorageProblem.energy v ≤ 1 →
        ∑ j,
            DPTheory.AdaptiveMachineUnlearning.gate
              ((if j = i then 1 else 0) - 1 / 2 -
                DPTheory.AdaptiveMachineUnlearning.StorageProblem.dotSign (w j) v / 4) =
          1 / 8 + (1 - DPTheory.AdaptiveMachineUnlearning.StorageProblem.dotSign (w i) v) / 4
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.population_min` (`theorem`, L1988)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.StorageProblem.population_min :
∀ {k T : ℕ} (h : T ≤ k) (w : DPTheory.AdaptiveMachineUnlearning.Blocks k T) (i : Fin T),
  DPTheory.AdaptiveMachineUnlearning.StorageProblem.population h w i
      (DPTheory.AdaptiveMachineUnlearning.StorageProblem.best h i (w i)) =
    -7 / 8 / (10 * ↑T - 1)
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.population_gap` (`theorem`, L2002)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.StorageProblem.population_gap :
∀ {k T : ℕ} (h : T ≤ k) (w : DPTheory.AdaptiveMachineUnlearning.Blocks k T) (i : Fin T)
  (p : DPTheory.AdaptiveMachineUnlearning.StorageProblem.Point k),
  0 ≤ DPTheory.AdaptiveMachineUnlearning.StorageProblem.excess h w i p ∧
    (1 - DPTheory.AdaptiveMachineUnlearning.StorageProblem.dotSign (w i) (↑p).2) / 4 ≤
      DPTheory.AdaptiveMachineUnlearning.StorageProblem.excess h w i p * (10 * ↑T - 1)
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.projection_bridge` (`theorem`, L2021)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.StorageProblem.projection_bridge :
∀ {k T : ℕ} {A : Type} (h : T ≤ k) (w : DPTheory.AdaptiveMachineUnlearning.Blocks k T) (i : Fin T)
  (out : A → DPTheory.AdaptiveMachineUnlearning.StorageProblem.Point k) (y : A),
  DPTheory.AdaptiveMachineUnlearning.selectorRisk
        DPTheory.AdaptiveMachineUnlearning.StorageProblem.axis
        (DPTheory.AdaptiveMachineUnlearning.StorageProblem.readY out) w i (i, y) ≤
      9 / 16 * DPTheory.AdaptiveMachineUnlearning.StorageProblem.excess h w i (out y) ∧
    ↑T *
        DPTheory.AdaptiveMachineUnlearning.selectorRisk
          DPTheory.AdaptiveMachineUnlearning.StorageProblem.axis
          (DPTheory.AdaptiveMachineUnlearning.StorageProblem.readY out) w i (i, y) ≤
      1 / 32
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.iid_product` (`theorem`, L2041)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.StorageProblem.iid_product :
∀ {n : ℕ} {A : Type} [inst : Fintype A] [inst_1 : Nonempty A] (f : Fin n → A → ℝ),
  (DPTheory.AdaptiveMachineUnlearning.avg
      (DPTheory.AdaptiveMachineUnlearning.StorageProblem.uniform (Fin n → A)) fun s =>
      ∏ j, f j (s j)) =
    ∏ j,
      DPTheory.AdaptiveMachineUnlearning.avg
        (DPTheory.AdaptiveMachineUnlearning.StorageProblem.uniform A) (f j)
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.count_mgf` (`theorem`, L2051)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.StorageProblem.count_mgf :
∀ {A : Type} [inst : Fintype A] [inst_1 : Nonempty A] [inst_2 : DecidableEq A] (n : ℕ) (a : A)
  (t : ℝ),
  (DPTheory.AdaptiveMachineUnlearning.avg
      (DPTheory.AdaptiveMachineUnlearning.StorageProblem.uniform (Fin n → A)) fun s =>
      Real.exp (t * ↑(DPTheory.AdaptiveMachineUnlearning.StorageProblem.deleted a s).card)) ≤
    Real.exp (↑n / ↑(Fintype.card A) * (Real.exp t - 1))
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.deletion_tail` (`theorem`, L2073)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.StorageProblem.deletion_tail :
∀ {n m : ℕ} {A : Type} [inst : Fintype A] [inst_1 : Nonempty A] [inst_2 : DecidableEq A] (a : A),
  400 ≤ m →
    16 ≤ ↑n / ↑(Fintype.card A) →
      ↑n / ↑(Fintype.card A) ≤ 4 * ↑m / 5 →
        (DPTheory.AdaptiveMachineUnlearning.avg
            (DPTheory.AdaptiveMachineUnlearning.StorageProblem.uniform (Fin n → A)) fun s =>
            DPTheory.AdaptiveMachineUnlearning.StorageProblem.bad m
              (DPTheory.AdaptiveMachineUnlearning.StorageProblem.deleted a s)) ≤
          1 / 500
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.survivors_iid` (`theorem`, L2116)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.StorageProblem.survivors_iid :
∀ {n : ℕ} {A : Type} [inst : Fintype A] [inst_1 : Nonempty A] [inst_2 : DecidableEq A] (a : A)
  [inst_3 : Nonempty { x // x ≠ a }] (F : Finset (Fin n) → (Fin n → Option A) → ℝ),
  (DPTheory.AdaptiveMachineUnlearning.avg
      (DPTheory.AdaptiveMachineUnlearning.StorageProblem.uniform (Fin n → A)) fun s =>
      F (DPTheory.AdaptiveMachineUnlearning.StorageProblem.deleted a s)
        (DPTheory.AdaptiveMachineUnlearning.StorageProblem.retain
          (DPTheory.AdaptiveMachineUnlearning.StorageProblem.deleted a s) s)) =
    DPTheory.AdaptiveMachineUnlearning.avg
      (DPTheory.AdaptiveMachineUnlearning.StorageProblem.uniform (Fin n → A)) fun s =>
      DPTheory.AdaptiveMachineUnlearning.avg
        (DPTheory.AdaptiveMachineUnlearning.StorageProblem.uniform (Fin n → { x // x ≠ a }))
        fun t =>
        F (DPTheory.AdaptiveMachineUnlearning.StorageProblem.deleted a s)
          (DPTheory.AdaptiveMachineUnlearning.StorageProblem.retain
            (DPTheory.AdaptiveMachineUnlearning.StorageProblem.deleted a s) fun j => ↑(t j))
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.deletion_list` (`theorem`, L2160)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.StorageProblem.deletion_list :
∀ {n k T : ℕ} (s : DPTheory.AdaptiveMachineUnlearning.StorageProblem.Sample n k T)
  (D : Finset (Fin n)),
  List.length (DPTheory.AdaptiveMachineUnlearning.StorageProblem.requests s D) = D.card ∧
    (List.map Prod.fst (DPTheory.AdaptiveMachineUnlearning.StorageProblem.requests s D)).Nodup ∧
      ∀ (j : Fin n),
        j ∈ List.map Prod.fst (DPTheory.AdaptiveMachineUnlearning.StorageProblem.requests s D) ↔
          j ∈ D
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.query_eq` (`theorem`, L2168)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.StorageProblem.query_eq :
∀ {n k T : ℕ} (i : Fin T) (s : Fin n → DPTheory.AdaptiveMachineUnlearning.StorageProblem.Tag T)
  (w : DPTheory.AdaptiveMachineUnlearning.Blocks k T),
  DPTheory.AdaptiveMachineUnlearning.StorageProblem.query i s =
    DPTheory.AdaptiveMachineUnlearning.StorageProblem.requests
      (DPTheory.AdaptiveMachineUnlearning.StorageProblem.recordOf w ∘ s)
      (DPTheory.AdaptiveMachineUnlearning.StorageProblem.deleted
        (DPTheory.AdaptiveMachineUnlearning.StorageProblem.positive i) s)
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.experiment_cert` (`theorem`, L2221)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.StorageProblem.experiment_cert :
∀ {n m k T B : ℕ} {A : Type} [Fintype A] [inst : MeasurableSpace A] [MeasurableSingletonClass A]
  {L : DPTheory.AdaptiveMachineUnlearning.StorageProblem.Learner n k T B A} {ε δ : ℝ},
  0 ≤ ε →
    0 ≤ δ →
      DPTheory.AdaptiveMachineUnlearning.StorageProblem.Marginal L m ε δ →
        ∀ (w : DPTheory.AdaptiveMachineUnlearning.Blocks k T) (i : Fin T),
          DPTheory.AdaptiveMachineUnlearning.Conditional
            (fun s =>
              ((L.encode (DPTheory.AdaptiveMachineUnlearning.StorageProblem.recordOf w ∘ s)).bind
                  fun b =>
                  DPTheory.AdaptiveMachineUnlearning.StorageProblem.decoder L m s b i).toMeasure)
            (DPTheory.AdaptiveMachineUnlearning.StorageProblem.benchmark L m w i) ε δ
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.fixed_ids` (`theorem`, L2241)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.StorageProblem.fixed_ids :
∀ {n m k T B : ℕ} {A : Type} [inst : Fintype A]
  {L : DPTheory.AdaptiveMachineUnlearning.StorageProblem.Learner n k T B A} {h : T ≤ k} {α : ℝ},
  0 ≤ α →
    DPTheory.AdaptiveMachineUnlearning.StorageProblem.Accurate h L m α →
      ∀ (w : DPTheory.AdaptiveMachineUnlearning.Blocks k T) (i : Fin T) (D : Finset (Fin n)),
        (DPTheory.AdaptiveMachineUnlearning.avg
            (DPTheory.AdaptiveMachineUnlearning.StorageProblem.uniform
              (Fin n → DPTheory.AdaptiveMachineUnlearning.StorageProblem.Other i))
            fun t =>
            DPTheory.AdaptiveMachineUnlearning.avg
              (DPTheory.AdaptiveMachineUnlearning.StorageProblem.trial L m D
                (DPTheory.AdaptiveMachineUnlearning.StorageProblem.retain D fun j =>
                  DPTheory.AdaptiveMachineUnlearning.StorageProblem.recordOf w ↑(t j)))
              fun y =>
              ↑T *
                DPTheory.AdaptiveMachineUnlearning.selectorRisk
                  DPTheory.AdaptiveMachineUnlearning.StorageProblem.axis
                  (DPTheory.AdaptiveMachineUnlearning.StorageProblem.readY L.out) w i (i, y)) ≤
          ↑T * (9 / 16) * α + DPTheory.AdaptiveMachineUnlearning.StorageProblem.bad m D / 32
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.iid_selector_risk` (`theorem`, L2263)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.StorageProblem.iid_selector_risk :
∀ {n m k T B : ℕ} {A : Type} [inst : Fintype A] [inst_1 : MeasurableSpace A]
  [MeasurableSingletonClass A] [inst_3 : NeZero T]
  {L : DPTheory.AdaptiveMachineUnlearning.StorageProblem.Learner n k T B A} {h : T ≤ k} {α : ℝ},
  0 ≤ α →
    DPTheory.AdaptiveMachineUnlearning.StorageProblem.Accurate h L m α →
      400 ≤ m →
        16 ≤ ↑n / (10 * ↑T) →
          ↑n / (10 * ↑T) ≤ 4 * ↑m / 5 →
            ∀ (w : DPTheory.AdaptiveMachineUnlearning.Blocks k T) (i : Fin T),
              (DPTheory.AdaptiveMachineUnlearning.avg
                  (DPTheory.AdaptiveMachineUnlearning.StorageProblem.uniform
                    (Fin n → DPTheory.AdaptiveMachineUnlearning.StorageProblem.Tag T))
                  fun s =>
                  ∫ (y : Fin T × A),
                    DPTheory.AdaptiveMachineUnlearning.selectorRisk
                      DPTheory.AdaptiveMachineUnlearning.StorageProblem.axis
                      (DPTheory.AdaptiveMachineUnlearning.StorageProblem.readY L.out) w i
                      y ∂DPTheory.AdaptiveMachineUnlearning.StorageProblem.benchmark L m w i s) ≤
                (↑T * (9 / 16) * α + 1 / 500 / 32) / ↑T
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.unlearning_storage_lower` (`theorem`, L2302)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.StorageProblem.unlearning_storage_lower :
∀ {n m k T B : ℕ} {A : Type} [inst : Fintype A] [inst_1 : MeasurableSpace A]
  [MeasurableSingletonClass A] [NeZero T]
  {L : DPTheory.AdaptiveMachineUnlearning.StorageProblem.Learner n k T B A} {d : ℕ} {α ε δ : ℝ}
  (h : T ≤ k),
  d = 2 * k →
    1600 ≤ n →
      10 * √↑n ≤ ↑m →
        160 * T ≤ n →
          n ≤ 8 * T * m →
            0 ≤ ε →
              0 ≤ δ →
                δ ≤ 1 / 4 →
                  40 * Real.exp ε ≤ ↑d →
                    1 ≤ 6400 * ↑T * α →
                      3200 * ↑T * α ≤ 1 →
                        DPTheory.AdaptiveMachineUnlearning.StorageProblem.Marginal L m ε δ →
                          DPTheory.AdaptiveMachineUnlearning.StorageProblem.Accurate h L m α →
                            Real.exp (-ε) * ↑d / 40 * ↑T ≤ ↑B ∧
                              Real.exp (-ε) * ↑d / (256000 * α) ≤ ↑B
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.storage_floor` (`theorem`, L2343)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.StorageProblem.storage_floor :
∀ {n m k B : ℕ} {A : Type} [inst : Fintype A] [inst_1 : MeasurableSpace A]
  [MeasurableSingletonClass A] {d : ℕ} {α ε δ : ℝ},
  1600 ≤ n →
    10 * √↑n ≤ ↑m →
      4 * m ≤ n →
        1 ≤ 20 * ↑n * α →
          800 * ↑n * α ≤ ↑m →
            0 ≤ ε →
              0 ≤ δ →
                δ ≤ 1 / 4 →
                  40 * Real.exp ε ≤ ↑d →
                    d = 2 * k →
                      ∀ (h : ⌊1 / (3200 * α)⌋₊ ≤ k)
                        (L :
                          DPTheory.AdaptiveMachineUnlearning.StorageProblem.Learner n k
                            ⌊1 / (3200 * α)⌋₊ B A),
                        DPTheory.AdaptiveMachineUnlearning.StorageProblem.Marginal L m ε δ →
                          DPTheory.AdaptiveMachineUnlearning.StorageProblem.Accurate h L m α →
                            Real.exp (-ε) * ↑d / 40 * ↑⌊1 / (3200 * α)⌋₊ ≤ ↑B ∧
                              Real.exp (-ε) * ↑d / (256000 * α) ≤ ↑B
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.archive_exact` (`theorem`, L2396)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.StorageProblem.archive_exact :
∀ {n k B : ℕ} (hk : 1 ≤ k)
  (e :
    DPTheory.AdaptiveMachineUnlearning.StorageProblem.Sample n k 1 ↪
      DPTheory.AdaptiveMachineUnlearning.Bits B)
  (m : ℕ),
  DPTheory.AdaptiveMachineUnlearning.StorageProblem.Marginal
    (DPTheory.AdaptiveMachineUnlearning.StorageProblem.archive hk e) m 0 0
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.recover_payload` (`theorem`, L2406)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.StorageProblem.recover_payload :
∀ {n k : ℕ} (w : DPTheory.AdaptiveMachineUnlearning.Blocks k 1) (D : Finset (Fin n))
  (t : Fin n → DPTheory.AdaptiveMachineUnlearning.StorageProblem.Other 0),
  ∀ j ∉ D,
    t j ≠ DPTheory.AdaptiveMachineUnlearning.StorageProblem.minus 0 →
      DPTheory.AdaptiveMachineUnlearning.StorageProblem.recover
          (DPTheory.AdaptiveMachineUnlearning.StorageProblem.retain D fun r =>
            DPTheory.AdaptiveMachineUnlearning.StorageProblem.recordOf w ↑(t r)) =
        w 0
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.archive_risk` (`theorem`, L2429)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.StorageProblem.archive_risk :
∀ {n m k B : ℕ} (hk : 1 ≤ k)
  (e :
    DPTheory.AdaptiveMachineUnlearning.StorageProblem.Sample n k 1 ↪
      DPTheory.AdaptiveMachineUnlearning.Bits B),
  m + 4 ≤ n →
    DPTheory.AdaptiveMachineUnlearning.StorageProblem.Accurate hk
      (DPTheory.AdaptiveMachineUnlearning.StorageProblem.archive hk e) m (1 / 3200)
```

### `DPTheory.AdaptiveMachineUnlearning.StorageProblem.archive_exists` (`theorem`, L2475)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.StorageProblem.archive_exists :
∀ (n k : ℕ),
  ∃ B,
    Nonempty
      (DPTheory.AdaptiveMachineUnlearning.StorageProblem.Sample n k 1 ↪
        DPTheory.AdaptiveMachineUnlearning.Bits B)
```

## 3. Compiled Non-Vacuity Witnesses (3)

### `DPTheory.AdaptiveMachineUnlearning.strict_tree_separation` (`theorem`, L846)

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

### `DPTheory.AdaptiveMachineUnlearning.storage_realized` (`theorem`, L975)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.storage_realized :
∃ enc dec, DPTheory.AdaptiveMachineUnlearning.reads enc dec
```

### `DPTheory.AdaptiveMachineUnlearning.witness_unlearning_storage_lower` (`theorem`, L2486)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.witness_unlearning_storage_lower :
∃ B L,
  DPTheory.AdaptiveMachineUnlearning.StorageProblem.Marginal L 400 0 0 ∧
    DPTheory.AdaptiveMachineUnlearning.StorageProblem.Accurate
        DPTheory.AdaptiveMachineUnlearning.witness_unlearning_storage_lower._proof_1 L 400
        (1 / 3200) ∧
      2 ≤ B
```

## 4. Negative-Control / Anti-Gaming Theorems (3)

### `DPTheory.AdaptiveMachineUnlearning.tree_not_conditional` (`theorem`, L686)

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

### `DPTheory.AdaptiveMachineUnlearning.zero_rejected` (`theorem`, L813)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.zero_rejected :
∀ (ε δ : ℝ), ¬DPTheory.AdaptiveMachineUnlearning.Certified 0 0 ε δ
```

### `DPTheory.AdaptiveMachineUnlearning.stale_state_rejected` (`theorem`, L819)

```lean
theorem DPTheory.AdaptiveMachineUnlearning.stale_state_rejected :
∀ (ε δ : ℝ),
  δ < 1 →
    ¬DPTheory.AdaptiveMachineUnlearning.Certified (MeasureTheory.Measure.dirac (true, false))
        (MeasureTheory.Measure.dirac (false, false)) ε δ
```

## 5. Index of Remaining Public Declarations (1)

| Line | Kind | Declaration |
|---:|---|---|
| L940 | `def` | `DPTheory.AdaptiveMachineUnlearning.signOutput` |
