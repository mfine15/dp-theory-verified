# Kernel SpecAudit Ledger: `HallRatioPureDP.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/HallRatioPureDP.lean` |
| Module | `DPTheory.Papers.HallRatioPureDP` |
| SHA-256 | `5f66a38c90c597e3b31b6ff212e364c141ab55c64905a2659ab640a480045e91` |
| Line Count | 7,718 |
| Total Local Kernel Declarations | 714 |
| User-Visible Declarations | 368 (368 public, 0 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 0 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 35 / 35 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 5 |
| Negative-Control / Anti-Gaming Theorems | 3 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (45)

### `DPTheory.HallRatio.Learns` (`def`, L111)

```lean
def DPTheory.HallRatio.Learns :
{X : Type} →
  [DecidableEq X] →
    [MeasurableSpace X] →
      Set (X → Bool) →
        (H : Set (X → Bool)) → (n : ℕ) → ℝ → ((Fin n → X × Bool) → MeasureTheory.Measure ↑H) → Prop
:=
fun {X} [DecidableEq X] [MeasurableSpace X] C H n ε A =>
  DPTheory.ProbPureDP A DPTheory.HammingAdj ε ∧
    ∀ c ∈ C,
      ∀ (D : DPTheory.Paper05.FinDist X),
        ENNReal.ofReal (3 / 4) ≤
          ∫⁻ (S : Fin n → X × Bool),
            (A S) (DPTheory.Paper05.errorBall H D c (1 / 4)) ∂DPTheory.Paper05.sampleMeasure D c n
```

### `DPTheory.HallRatio.PACAt` (`def`, L118)

```lean
def DPTheory.HallRatio.PACAt :
{X : Type} →
  [DecidableEq X] →
    [MeasurableSpace X] →
      Set (X → Bool) →
        (H : Set (X → Bool)) →
          (n : ℕ) → ℝ → ℝ → ℝ → ((Fin n → X × Bool) → MeasureTheory.Measure ↑H) → Prop
:=
fun {X} [DecidableEq X] [MeasurableSpace X] C H n ε α β A =>
  DPTheory.ProbPureDP A DPTheory.HammingAdj ε ∧
    ∀ c ∈ C,
      ∀ (D : DPTheory.Paper05.FinDist X),
        ENNReal.ofReal (1 - β) ≤
          ∫⁻ (S : Fin n → X × Bool),
            (A S) (DPTheory.Paper05.errorBall H D c α) ∂DPTheory.Paper05.sampleMeasure D c n
```

### `DPTheory.HallRatio.ListAt` (`def`, L125)

```lean
def DPTheory.HallRatio.ListAt :
{X : Type} →
  Set (X → Bool) →
    (H : Set (X → Bool)) → (K : ℕ) → ℝ → ℝ → MeasureTheory.Measure (Fin K → ↑H) → Prop
:=
fun {X} C H K α β ν =>
  0 < K ∧
    MeasureTheory.IsProbabilityMeasure ν ∧
      ∀ c ∈ C,
        ∀ (D : DPTheory.Paper05.FinDist X),
          ENNReal.ofReal (1 - β) ≤ ν (⋃ i, (fun L => L i) ⁻¹' DPTheory.Paper05.errorBall H D c α)
```

### `DPTheory.HallRatio.Fits` (`def`, L149)

```lean
def DPTheory.HallRatio.Fits :
{X : Type} → (X → Bool) → (X → Bool) → Finset X → Prop
:=
fun {X} c h s => ∀ x ∈ s, h x = c x
```

### `DPTheory.HallRatio.hits` (`def`, L155)

```lean
def DPTheory.HallRatio.hits :
{X : Type} → Finset (Finset X) → (Finset X → X → Bool) → (X → Bool) → ℝ
:=
fun {X} F c h => ∑ s ∈ F, if DPTheory.HallRatio.Fits (c s) h s then 1 else 0
```

### `DPTheory.HallRatio.HallWitness` (`def`, L158)

```lean
def DPTheory.HallRatio.HallWitness :
{X : Type} → Set (X → Bool) → ℕ → Finset (Finset X) → (Finset X → X → Bool) → Prop
:=
fun {X} C r F c =>
  0 < r ∧
    F.Nonempty ∧
      (∀ s ∈ F, s.card = r ∧ c s ∈ C) ∧
        ∀ (h : X → Bool), DPTheory.HallRatio.hits F c h ≤ Real.exp (-↑r * Real.log 2 / 8) * ↑F.card
```

### `DPTheory.HallRatio.ListCover` (`def`, L413)

```lean
def DPTheory.HallRatio.ListCover :
{X : Type} →
  Set (X → Bool) → (H : Set (X → Bool)) → (K : ℕ) → MeasureTheory.Measure (Fin K → ↑H) → Prop
:=
fun {X} C H K ν =>
  0 < K ∧
    MeasureTheory.IsProbabilityMeasure ν ∧
      ∀ c ∈ C,
        ∀ (D : DPTheory.Paper05.FinDist X),
          ENNReal.ofReal (3 / 4) ≤
            ν (⋃ i, (fun L => L i) ⁻¹' DPTheory.Paper05.errorBall H D c (1 / 4))
```

### `DPTheory.HallRatio.Guarantee` (`def`, L492)

```lean
def DPTheory.HallRatio.Guarantee :
{X : Type} → Set (X → Bool) → ℕ → ℝ → Prop
:=
fun {X} C m q =>
  ∀ (I : Type) (J : Finset I) (s : I → Finset X) (c : I → X → Bool) (w : I → ℝ),
    (∀ i ∈ J, (s i).Nonempty ∧ (s i).card ≤ m ∧ c i ∈ C ∧ 0 ≤ w i) →
      ∃ h, q * ∑ i ∈ J, w i ≤ ∑ i ∈ J, w i * if DPTheory.HallRatio.Fits (c i) h (s i) then 1 else 0
```

### `DPTheory.HallRatio.Saturates` (`def`, L499)

```lean
def DPTheory.HallRatio.Saturates :
{X : Type} → Set (X → Bool) → ℕ → Prop
:=
fun {X} C m =>
  0 < m ∧
    DPTheory.HallRatio.Guarantee C m ((1 / 2) ^ m) ∧
      ∀ (q : ℝ), DPTheory.HallRatio.Guarantee C m q → q ≤ (1 / 2) ^ m
```

### `DPTheory.HallRatio.CDexact` (`def`, L502)

```lean
def DPTheory.HallRatio.CDexact :
{X : Type} → Set (X → Bool) → ℕ → Prop
:=
fun {X} C d =>
  DPTheory.HallRatio.Saturates C d ∧ ∀ (m : ℕ), d < m → ¬DPTheory.HallRatio.Saturates C m
```

### `DPTheory.HallRatio.Tagged` (`abbrev`, L612)

```lean
abbrev DPTheory.HallRatio.Tagged :
ℕ → Type
:=
fun d => Fin d ⊕ (Fin d → Bool)
```

### `DPTheory.HallRatio.word` (`def`, L615)

```lean
def DPTheory.HallRatio.word :
{d : ℕ} → (Fin d → Bool) → DPTheory.HallRatio.Tagged d → Bool
:=
fun {d} a => Sum.elim a fun x => false
```

### `DPTheory.HallRatio.ListExists` (`def`, L680)

```lean
def DPTheory.HallRatio.ListExists :
{X : Type} → Set (X → Bool) → Set (X → Bool) → Prop
:=
fun {X} C H => ∃ K ν, DPTheory.HallRatio.ListCover C H K ν
```

### `DPTheory.HallRatio.listSize` (`def`, L683)

```lean
def DPTheory.HallRatio.listSize :
{X : Type} → {C H : Set (X → Bool)} → DPTheory.HallRatio.ListExists C H → ℕ
:=
fun {X} {C H} l => Nat.find l
```

### `DPTheory.HallRatio.PRDim` (`def`, L692)

```lean
def DPTheory.HallRatio.PRDim :
{X : Type} → {C H : Set (X → Bool)} → DPTheory.HallRatio.ListExists C H → ℝ
:=
fun {X} {C H} l => Real.log ↑(DPTheory.HallRatio.listSize l) / Real.log 2
```

### `DPTheory.HallRatio.Learnable` (`def`, L694)

```lean
def DPTheory.HallRatio.Learnable :
{X : Type} → [DecidableEq X] → [MeasurableSpace X] → Set (X → Bool) → Set (X → Bool) → ℝ → Prop
:=
fun {X} [DecidableEq X] [MeasurableSpace X] C H ε => ∃ n A, DPTheory.HallRatio.Learns C H n ε A
```

### `DPTheory.HallRatio.samples` (`def`, L697)

```lean
def DPTheory.HallRatio.samples :
{X : Type} →
  [inst : DecidableEq X] →
    {C H : Set (X → Bool)} →
      [inst_1 : MeasurableSpace X] → {ε : ℝ} → DPTheory.HallRatio.Learnable C H ε → ℕ
:=
fun {X} [DecidableEq X] {C H} [MeasurableSpace X] {ε} l => Nat.find l
```

### `DPTheory.HallRatio.HallLE` (`def`, L729)

```lean
def DPTheory.HallRatio.HallLE :
{X : Type} → Set (X → Bool) → ℝ → Prop
:=
fun {X} C B =>
  0 ≤ B ∧
    (C.Nontrivial → 1 ≤ B) ∧
      ∀ (r : ℕ) (F : Finset (Finset X)) (c : Finset X → X → Bool),
        DPTheory.HallRatio.HallWitness C r F c → ↑r ≤ B
```

### `DPTheory.HallRatio.Triple` (`abbrev`, L773)

```lean
abbrev DPTheory.HallRatio.Triple :
Type → Type
:=
fun K => K × K × K
```

### `DPTheory.HallRatio.point` (`def`, L775)

```lean
def DPTheory.HallRatio.point :
{K : Type} → [Field K] → DPTheory.HallRatio.Triple K → K → DPTheory.HallRatio.Triple K
:=
fun {K} [Field K] l x => (x, l.1 * x + l.2.1, l.1 ^ 2 * x + l.2.2)
```

### `DPTheory.HallRatio.line` (`def`, L778)

```lean
def DPTheory.HallRatio.line :
{K : Type} →
  [Field K] → [DecidableEq K] → DPTheory.HallRatio.Triple K → DPTheory.HallRatio.Triple K → Bool
:=
fun {K} [Field K] [DecidableEq K] l p => decide (DPTheory.HallRatio.point l p.1 = p)
```

### `DPTheory.HallRatio.Lines` (`def`, L780)

```lean
def DPTheory.HallRatio.Lines :
(K : Type) → [Field K] → [DecidableEq K] → Set (DPTheory.HallRatio.Triple K → Bool)
:=
fun K [Field K] [DecidableEq K] => Set.range DPTheory.HallRatio.line
```

### `DPTheory.HallRatio.packingConstant` (`def`, L1610)

```lean
def DPTheory.HallRatio.packingConstant :
ℝ
:=
80 * (1 + 1 / (Real.log 2 - DPTheory.Paper05.binEntNat (1 / 4)))
```

### `DPTheory.HallRatio.island` (`def`, L1785)

```lean
def DPTheory.HallRatio.island :
{X : Type} → [DecidableEq X] → Finset X → Set (X → Bool)
:=
fun {X} [DecidableEq X] A =>
  {c | (∀ x ∉ A, c x = false) ∨ ∃ x ∉ A, c = DPTheory.Paper05.pointConcept x}
```

### `DPTheory.HallRatio.OneWay` (`def`, L2518)

```lean
def DPTheory.HallRatio.OneWay :
{X : Type} → Set (X → Bool) → ℕ → Prop
:=
fun {X} C b =>
  ∃ N,
    ∃ (_ : 0 < N), ∃ E D, ∀ (c : ↑C) (x : X), (∑ j, if D j (E j c) x ≠ ↑c x then 1 else 0) ≤ ↑N / 3
```

### `DPTheory.HallRatio.PublicCoin` (`def`, L2694)

```lean
def DPTheory.HallRatio.PublicCoin :
{X : Type} → Set (X → Bool) → ℕ → Prop
:=
fun {X} C b =>
  ∃ Y x μ,
    ∃ (_ : MeasureTheory.IsProbabilityMeasure μ),
      ∃ E D,
        ∀ (c : ↑C) (x_2 : X),
          MeasurableSet {y | D y (E y c) x_2 ≠ ↑c x_2} ∧
            μ {y | D y (E y c) x_2 ≠ ↑c x_2} ≤ ENNReal.ofReal (1 / 3)
```

### `DPTheory.HallRatio.uniformSeed` (`def`, L2701)

```lean
def DPTheory.HallRatio.uniformSeed :
(n : ℕ) → MeasureTheory.Measure (Fin n)
:=
fun n => MeasureTheory.Measure.sum fun j => ENNReal.ofReal (1 / ↑n) • MeasureTheory.Measure.dirac j
```

### `DPTheory.HallRatio.Batch` (`def`, L2903)

```lean
def DPTheory.HallRatio.Batch :
{X : Type} → Set (X → Bool) → ℝ → ((X → Bool) → ℝ) → Prop
:=
fun {X} C n f =>
  ∃ I J s c w,
    (∀ i ∈ J, (s i).Nonempty ∧ (s i).card ≤ 3 ∧ c i ∈ C ∧ 0 ≤ w i) ∧
      ∑ i ∈ J, w i = n ∧
        ∀ (h : X → Bool),
          (∑ i ∈ J, w i * if DPTheory.HallRatio.Fits (c i) h (s i) then 1 else 0) = f h
```

### `DPTheory.HallRatio.SignedLaw` (`def`, L3061)

```lean
def DPTheory.HallRatio.SignedLaw :
{X : Type} → [DecidableEq X] → [Fintype X] → (Finset X → (X → Bool) → ℝ) → Prop
:=
fun {X} [DecidableEq X] [Fintype X] f =>
  ∃ w,
    ∀ (s : Finset X) (c : X → Bool),
      (∑ h, w h * if DPTheory.HallRatio.Fits c h s then 1 else 0) = (1 / 2) ^ s.card * f s c
```

### `DPTheory.HallRatio.CappedHallLE` (`def`, L3913)

```lean
def DPTheory.HallRatio.CappedHallLE :
{X : Type} → [DecidableEq X] → Set (X → Bool) → ℝ → Prop
:=
fun {X} [DecidableEq X] C B =>
  0 ≤ B ∧
    (C.Nontrivial → 1 ≤ B) ∧
      ∀ (r : ℕ) (F : Finset (Finset X)) (c : Finset X → X → Bool),
        DPTheory.HallRatio.HallWitness C r F c →
          F.card ≤ ⌈4 * ↑(F.biUnion id).card * Real.exp (↑r * Real.log 2 / 4)⌉₊ → ↑r ≤ B
```

### `DPTheory.HallRatio.edgeScore` (`def`, L4389)

```lean
def DPTheory.HallRatio.edgeScore :
{X : Type} → (X → Bool) → (X → Bool) → X → X → ℝ
:=
fun {X} b h x y => if h x = b x ∧ h y ≠ b y then 1 else 0
```

### `DPTheory.HallRatio.sameScore` (`def`, L4392)

```lean
def DPTheory.HallRatio.sameScore :
{X : Type} → (X → Bool) → (X → Bool) → X → X → X → ℝ
:=
fun {X} b h x y z =>
  (if h x = b x ∧ h y = b y ∧ h z = b z then 1 else 0) +
    if h x ≠ b x ∧ h y ≠ b y ∧ h z ≠ b z then 1 else 0
```

### `DPTheory.HallRatio.LinearOn` (`def`, L4484)

```lean
def DPTheory.HallRatio.LinearOn :
{X : Type} → Finset (X → Bool) → Finset X → (X → Bool) → Prop
:=
fun {X} R T b =>
  ∀ c ∈ R, ∀ d ∈ R, ∀ x ∈ T, ∀ y ∈ T, c x = b x → c y = b y → d x = b x → d y = b y → x ≠ y → c = d
```

### `DPTheory.HallRatio.vote` (`def`, L5088)

```lean
def DPTheory.HallRatio.vote :
Bool → ℝ
:=
fun b => if b = true then 1 else -1
```

### `DPTheory.HallRatio.MarginCode` (`def`, L5092)

```lean
def DPTheory.HallRatio.MarginCode :
{I : Type} → [Fintype I] → (I → ℝ) → Finset (I → Bool) → ℝ → Prop
:=
fun {I} [Fintype I] w A d =>
  ∃ V,
    ∀ x ∈ A,
      ∀ (i : I),
        ∑ j,
            w j *
              Real.exp (-DPTheory.HallRatio.vote (x i) * V i j * DPTheory.HallRatio.vote (x j)) ≤
          Real.exp (-d)
```

### `DPTheory.HallRatio.discrepancy` (`def`, L5198)

```lean
def DPTheory.HallRatio.discrepancy :
{I : Type} → [Fintype I] → (I → ℝ) → (I → Bool) → (I → Bool) → ℝ
:=
fun {I} [Fintype I] w x z => ∑ j, w j * if x j ≠ z j then 1 else 0
```

### `DPTheory.HallRatio.EmpiricalNet` (`def`, L5688)

```lean
def DPTheory.HallRatio.EmpiricalNet :
{X : Type} → Set (X → Bool) → Finset (X → Bool) → Prop
:=
fun {X} C H =>
  H.Nonempty ∧
    ↑H ⊆ C ∧
      ∀ c ∈ C,
        ∀ (n : ℕ) (x : Fin n → X),
          ∃ g ∈ H, ↑(DPTheory.Paper05.empErrCount (fun i => (x i, c (x i))) g) ≤ ↑n / 16
```

### `DPTheory.HallRatio.Blocks` (`abbrev`, L5799)

```lean
abbrev DPTheory.HallRatio.Blocks :
ℕ → ℕ → ℕ → Type
:=
fun b P N => Fin b ⊕ Fin P ⊕ Fin N
```

### `DPTheory.HallRatio.helperRow` (`def`, L5806)

```lean
def DPTheory.HallRatio.helperRow :
{b P N M T : ℕ} → (Fin T → Fin N → Fin M) → Fin T × Fin M → DPTheory.HallRatio.Blocks b P N → Bool
:=
fun {b P N M T} f a =>
  Sum.elim (fun x => false) (Sum.elim (fun x => false) fun x => decide (f a.1 x = a.2))
```

### `DPTheory.HallRatio.Prepared` (`def`, L5968)

```lean
def DPTheory.HallRatio.Prepared :
{X : Type} → Set (X → Bool) → ℝ → ℝ → ℝ → Prop
:=
fun {X} C i p v =>
  (∃ k, DPTheory.HallRatio.OneWay C k ∧ ↑k ≤ 2048 * (i + v)) ∧
    (∃ H, DPTheory.HallRatio.EmpiricalNet C H ∧ Real.log ↑H.card ≤ 2048 * (p + v)) ∧
      (∀ (δ : ℝ) (μ : MeasureTheory.Measure ↑Set.univ),
          DPTheory.Paper05.IsFracCover C Set.univ (1 / 4) δ μ →
            0 < δ →
              δ ≤ 1 →
                i ≤
                  2048 *
                    (1 + Real.log (1 / δ) / (Real.log 2 - DPTheory.Paper05.binEntNat (1 / 4)))) ∧
        ∀ (δ : ℝ) (μ : MeasureTheory.Measure ↑C),
          DPTheory.Paper05.IsFracCover C C (1 / 4) δ μ →
            0 < δ → δ ≤ 1 → p ≤ 2048 * (1 + Real.log (1 / δ))
```

### `DPTheory.HallRatio.tradeoffFactor` (`def`, L6131)

```lean
def DPTheory.HallRatio.tradeoffFactor :
ℝ
:=
10 ^ 14 * (1 + DPTheory.HallRatio.packingConstant)
```

### `DPTheory.HallRatio.Tracks` (`def`, L6135)

```lean
def DPTheory.HallRatio.Tracks :
ℝ → ℝ → Prop
:=
fun target cost =>
  target ≤ DPTheory.HallRatio.tradeoffFactor * cost ∧
    cost ≤ DPTheory.HallRatio.tradeoffFactor * target
```

### `DPTheory.HallRatio.partialError` (`def`, L6279)

```lean
def DPTheory.HallRatio.partialError :
{X : Type} → (X → ℝ) → (X → Bool) → (X → Bool) → Finset X → ℝ
:=
fun {X} w c h F => ∑ x ∈ F, w x * if h x ≠ c x then 1 else 0
```

### `DPTheory.HallRatio.discreteError` (`def`, L6282)

```lean
def DPTheory.HallRatio.discreteError :
{X : Type} → (X → ℝ) → (X → Bool) → (X → Bool) → ℝ
:=
fun {X} w c h => ∑' (x : X), w x * if h x ≠ c x then 1 else 0
```

### `DPTheory.HallRatio.CoinAt` (`def`, L7185)

```lean
def DPTheory.HallRatio.CoinAt :
{X : Type} → Set (X → Bool) → ℕ → ℝ → Prop
:=
fun {X} C b q =>
  ∃ Y x μ,
    ∃ (_ : MeasureTheory.IsProbabilityMeasure μ),
      ∃ E D,
        ∀ (c : ↑C) (x_2 : X),
          MeasurableSet {y | D y (E y c) x_2 ≠ ↑c x_2} ∧
            μ {y | D y (E y c) x_2 ≠ ↑c x_2} ≤ ENNReal.ofReal q
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (20)

### `DPTheory.HallRatio.point_separation` (`theorem`, L579)

```lean
theorem DPTheory.HallRatio.point_separation :
∀ {ε : ℝ},
  0 < ε →
    ∃ n₀,
      ∀ (N : ℕ),
        1 ≤ N →
          (∃ A, DPTheory.HallRatio.Learns (DPTheory.Paper05.POINT (Fin N)) Set.univ n₀ ε A) ∧
            ∀ (n : ℕ)
              (A :
                (Fin n → Fin N × Bool) → MeasureTheory.Measure ↑(DPTheory.Paper05.POINT (Fin N))),
              DPTheory.HallRatio.Learns (DPTheory.Paper05.POINT (Fin N))
                  (DPTheory.Paper05.POINT (Fin N)) n ε A →
                Real.log ↑N - Real.log (4 / 3) ≤ ↑n * ε
```

### `DPTheory.HallRatio.reweighted_prior` (`theorem`, L1270)

```lean
theorem DPTheory.HallRatio.reweighted_prior :
∀ {X : Type} [inst : DecidableEq X] [inst_1 : Fintype X] {C : Set (X → Bool)} (m J : ℕ) (q : ℝ),
  4 ≤ m →
    16 * m ≤ Fintype.card X →
      Fintype.card X ≤ J →
        J ≤ 4 * Fintype.card X * 2 ^ (m - 2) →
          ↑(Fintype.card X) * Real.log 2 + ↑J * q ≤
              Real.exp (-↑m * Real.log 2 / 4) * ↑J * Real.log 2 →
            (¬∃ F c,
                  DPTheory.HallRatio.HallWitness C (2 * m) F c ∧
                    F.biUnion id = Finset.univ ∧ F.card = J) →
              ∃ w,
                (∀ (h : X → Bool), 0 < w h) ∧
                  ∑ h, w h = 1 ∧
                    ∀ c ∈ C,
                      ∀ (s : Finset X),
                        s.card ≤ m → q ≤ ∑ h, w h * if DPTheory.HallRatio.Fits c h s then 1 else 0
```

### `DPTheory.HallRatio.cd_three_separation` (`theorem`, L2034)

```lean
theorem DPTheory.HallRatio.cd_three_separation :
∀ (B : ℝ),
  ∃ n A,
    ∃ (i : DPTheory.HallRatio.ListExists (DPTheory.HallRatio.island A) Set.univ) (p :
      DPTheory.HallRatio.ListExists (DPTheory.HallRatio.island A) (DPTheory.HallRatio.island A)),
      DPTheory.HallRatio.CDexact (DPTheory.HallRatio.island A) 3 ∧
        DPTheory.HallRatio.HallLE (DPTheory.HallRatio.island A) 769 ∧
          DPTheory.HallRatio.PRDim i ≤ 295296 ∧
            B < DPTheory.HallRatio.PRDim p ∧ DPTheory.HallRatio.PRDim i < DPTheory.HallRatio.PRDim p
```

### `DPTheory.HallRatio.weighted_accuracy` (`theorem`, L2145)

```lean
theorem DPTheory.HallRatio.weighted_accuracy :
∀ {X : Type} [inst : DecidableEq X] {α β : ℝ},
  0 < β →
    ∀ [inst_1 : MeasurableSpace X] [DiscreteMeasurableSpace X] {Ω : Type} [inst_3 : Fintype Ω]
      [Nonempty Ω] [inst_5 : MeasurableSpace Ω] [MeasurableSingletonClass Ω] {C H : Set (X → Bool)}
      (fout : Ω → X → Bool),
      (∀ (i : Ω), fout i ∈ H) →
        ∀ {n : ℕ} {r δ ε : ℝ},
          0 < r →
            0 < δ →
              2 * r ≤ ε →
                ∀ (w : Ω → ℝ),
                  (∀ (h : Ω), 0 < w h) →
                    (∀ c ∈ C,
                        ∀ (x : Fin n → X),
                          δ ≤
                            ∑ j,
                              w j *
                                Real.exp
                                  (-r *
                                    ↑(DPTheory.Paper05.empErrCount (fun i => (x i, c (x i)))
                                        (fout j)))) →
                      (∑ ω, w ω) / δ * Real.exp (-(↑n * (α * (1 - Real.exp (-r))))) ≤ β →
                        ∃ A, DPTheory.HallRatio.PACAt C H n ε α β A
```

### `DPTheory.HallRatio.weighted_mechanism` (`theorem`, L2331)

```lean
theorem DPTheory.HallRatio.weighted_mechanism :
∀ {X : Type} [inst : DecidableEq X] [inst_1 : MeasurableSpace X] [DiscreteMeasurableSpace X]
  {Ω : Type} [inst_3 : Fintype Ω] [Nonempty Ω] [inst_5 : MeasurableSpace Ω]
  [MeasurableSingletonClass Ω] {C H : Set (X → Bool)} (fout : Ω → X → Bool),
  (∀ (i : Ω), fout i ∈ H) →
    ∀ {n : ℕ} {r δ ε : ℝ},
      0 < r →
        0 < δ →
          2 * r ≤ ε →
            ∀ (w : Ω → ℝ),
              (∀ (h : Ω), 0 < w h) →
                (∀ c ∈ C,
                    ∀ (x : Fin n → X),
                      δ ≤
                        ∑ j,
                          w j *
                            Real.exp
                              (-r *
                                ↑(DPTheory.Paper05.empErrCount (fun i => (x i, c (x i)))
                                    (fout j)))) →
                  (∑ ω, w ω) / δ * Real.exp (-(↑n * (1 / 4 * (1 - Real.exp (-r))))) ≤ 1 / 4 →
                    ∃ A, DPTheory.HallRatio.Learns C H n ε A
```

### `DPTheory.HallRatio.gibbs_learner` (`theorem`, L2343)

```lean
theorem DPTheory.HallRatio.gibbs_learner :
∀ {X : Type} [inst : DecidableEq X] [inst_1 : Fintype X] [inst_2 : MeasurableSpace X]
  [DiscreteMeasurableSpace X] {C : Set (X → Bool)} {n m : ℕ},
  0 < ↑n →
    ∀ {r δ ε : ℝ},
      ↑n * r = ↑m →
        0 < r →
          0 < δ →
            2 * r ≤ ε →
              ∀ (w : (X → Bool) → ℝ),
                (∀ (h : X → Bool), 0 < w h) →
                  ∑ h, w h = 1 →
                    (∀ c ∈ C,
                        ∀ (s : Finset X),
                          s.card ≤ m →
                            δ ≤ ∑ h, w h * if DPTheory.HallRatio.Fits c h s then 1 else 0) →
                      1 / δ * Real.exp (-(↑n * (1 / 4 * (1 - Real.exp (-r))))) ≤ 1 / 4 →
                        ∃ A, DPTheory.HallRatio.Learns C Set.univ n ε A
```

### `DPTheory.HallRatio.cd_three_sample_separation` (`theorem`, L2480)

```lean
theorem DPTheory.HallRatio.cd_three_sample_separation :
∀ (B : ℝ) {ε : ℝ},
  0 < ε →
    ε ≤ 1 →
      ∃ n A,
        ∃ (i : DPTheory.HallRatio.Learnable (DPTheory.HallRatio.island A) Set.univ ε) (p :
          DPTheory.HallRatio.Learnable (DPTheory.HallRatio.island A) (DPTheory.HallRatio.island A)
            ε),
          DPTheory.HallRatio.CDexact (DPTheory.HallRatio.island A) 3 ∧
            ↑(DPTheory.HallRatio.samples i) * ε ≤ 9843200 ∧
              B < ↑(DPTheory.HallRatio.samples p) * ε ∧
                DPTheory.HallRatio.samples i < DPTheory.HallRatio.samples p
```

### `DPTheory.HallRatio.moment_explosion` (`theorem`, L3794)

```lean
theorem DPTheory.HallRatio.moment_explosion :
∀ (q : ℕ) [inst : Fact (Nat.Prime q)] (k : ℕ),
  2 ≤ k →
    2 ^ (4 * k) ≤ q →
      ∀ [inst_1 : MeasurableSpace (ZMod q)] [DiscreteMeasurableSpace (ZMod q)] {ε : ℝ},
        0 < ε →
          ε ≤ 1 →
            have C := DPTheory.HallRatio.Lines (ZMod q);
            DPTheory.HallRatio.CDexact C 3 ∧
              ∃ (l : DPTheory.HallRatio.ListExists C Set.univ) (i :
                DPTheory.HallRatio.Learnable C Set.univ ε),
                ↑k ≤ 128 * DPTheory.HallRatio.PRDim l ∧
                  DPTheory.HallRatio.PRDim l ≤ 3 * Real.log ↑q / Real.log 2 ∧
                    ↑k ≤ 128 * (↑(DPTheory.HallRatio.samples i) * ε) ∧
                      ↑(DPTheory.HallRatio.samples i) * ε ≤ 12 * Real.log (4 * ↑q ^ 3) + 1 ∧
                        ∀ (b : ℕ), DPTheory.HallRatio.OneWay C b → ↑k ≤ 256 * ↑b
```

### `DPTheory.HallRatio.hall_equivalence` (`theorem`, L4321)

```lean
theorem DPTheory.HallRatio.hall_equivalence :
∀ {X : Type} [inst : DecidableEq X] [inst_1 : MeasurableSpace X] [DiscreteMeasurableSpace X]
  {C : Set (X → Bool)},
  C.Nonempty →
    ∀ {B ε : ℝ},
      DPTheory.HallRatio.HallLE C B →
        0 < ε →
          ε ≤ 1 →
            (∃ (l : DPTheory.HallRatio.ListExists C Set.univ) (i :
                DPTheory.HallRatio.Learnable C Set.univ ε),
                ∃ b,
                  DPTheory.HallRatio.PRDim l ≤ 128000 * B ∧
                    ↑(DPTheory.HallRatio.samples i) * ε ≤ 12800 * B ∧
                      DPTheory.HallRatio.PublicCoin C b ∧ ↑b ≤ 386 * B) ∧
              (∀ (l : DPTheory.HallRatio.ListExists C Set.univ),
                  DPTheory.HallRatio.HallLE C (1024 * DPTheory.HallRatio.PRDim l)) ∧
                (∀ (i : DPTheory.HallRatio.Learnable C Set.univ ε),
                    DPTheory.HallRatio.HallLE C (1024 * (↑(DPTheory.HallRatio.samples i) * ε))) ∧
                  ∀ (b : ℕ),
                    DPTheory.HallRatio.PublicCoin C b → DPTheory.HallRatio.HallLE C (2048 * ↑b)
```

### `DPTheory.HallRatio.dense_cycles` (`theorem`, L4438)

```lean
theorem DPTheory.HallRatio.dense_cycles :
∀ {X : Type} [Fintype X] {C : Set (X → Bool)} {I : Type} [Fintype I] [Nonempty I],
  ¬DPTheory.HallRatio.Saturates C 3 →
    ∀ (b : X → Bool) (x : I → X) (p q : Equiv.Perm I),
      (∀ (i : I), x (q i) = x i) →
        (∀ (i : I),
            DPTheory.HallRatio.Batch C 2 fun g =>
              DPTheory.HallRatio.sameScore b g (x i) (x (p i)) (x (p (p i)))) →
          (∀ (i : I),
              DPTheory.HallRatio.Batch C 4 fun g =>
                DPTheory.HallRatio.edgeScore b g (x i) (x (p i)) +
                  DPTheory.HallRatio.edgeScore b g (x i) (x (p (q i)))) →
            (∀ (i : I),
                DPTheory.HallRatio.Batch C 4 fun g =>
                  DPTheory.HallRatio.edgeScore b g (x i) (x ((Equiv.symm p) ((Equiv.symm p) i))) +
                    DPTheory.HallRatio.edgeScore b g (x i)
                      (x ((Equiv.symm p) ((Equiv.symm p) (q i))))) →
              False
```

### `DPTheory.HallRatio.narrow_columns` (`theorem`, L5318)

```lean
theorem DPTheory.HallRatio.narrow_columns :
∀ {I : Type} [inst : Fintype I] {w : I → ℝ},
  (∀ (i : I), 0 ≤ w i) →
    ∑ i, w i = 1 →
      ∀ {A : Finset (I → Bool)} {d : ℝ},
        DPTheory.HallRatio.MarginCode w A d →
          ∀ {b : ℝ},
            0 < b →
              b ≤ 1 →
                ∀ (z : I → Bool),
                  (∀ x ∈ A, DPTheory.HallRatio.discrepancy w x z ≤ b ^ 2) →
                    ∀ (n : ℕ),
                      1 ≤ n →
                        Real.exp (-(↑n * d)) ≤ b / 4 * (b ^ 2 / 4) →
                          ∃ B ⊆ A,
                            ∃ y,
                              (∀ x ∈ B, DPTheory.HallRatio.discrepancy w x y ≤ b ^ 2 / 4) ∧
                                ↑A.card ≤ Real.exp (5 * ↑n * b) * ↑B.card
```

### `DPTheory.HallRatio.prepared_costs` (`theorem`, L6167)

```lean
theorem DPTheory.HallRatio.prepared_costs :
∀ {X : Type} [DecidableEq X] (C : Finset (X → Bool)),
  (↑C).Nontrivial →
    ∀ {i p v : ℝ},
      1 ≤ i →
        i ≤ p →
          0 ≤ v →
            v = Real.log (Real.log ↑C.card / Real.log 2 / p) →
              DPTheory.HallRatio.Prepared (↑C) i p v →
                ∀ {I P δ η : ℝ} {μ : MeasureTheory.Measure ↑Set.univ}
                  {ν : MeasureTheory.Measure ↑↑C},
                  DPTheory.Paper05.IsFracCover (↑C) Set.univ (1 / 4) δ μ →
                    DPTheory.Paper05.IsFracCover (↑C) (↑C) (1 / 4) η ν →
                      0 < δ →
                        0 < η →
                          Real.log (1 / δ) ≤ 2 * I →
                            Real.log (1 / η) ≤ 2 * P →
                              I ≤ 10 ^ 12 * (i + v) →
                                P ≤ 1000000 * (p + v) →
                                  I ≤ P →
                                    DPTheory.HallRatio.Tracks (i + v / Real.log 2) I ∧
                                      DPTheory.HallRatio.Tracks (p + v / Real.log 2) P
```

### `DPTheory.HallRatio.matching_realization` (`theorem`, L6215)

```lean
theorem DPTheory.HallRatio.matching_realization :
∀ (N : ℕ),
  2 ≤ N →
    ∀ (i p : ℝ),
      1 ≤ i →
        i ≤ p →
          p ≤ Real.log ↑N / Real.log 2 →
            have v := Real.log (Real.log ↑N / Real.log 2 / p) / Real.log 2;
            ∃ b P C,
              C.card = N ∧
                have U := ↑C;
                (∃ (l : DPTheory.HallRatio.ListExists U Set.univ) (r :
                    DPTheory.HallRatio.ListExists U U),
                    DPTheory.HallRatio.Tracks (i + v) (DPTheory.HallRatio.PRDim l) ∧
                      DPTheory.HallRatio.Tracks (p + v) (DPTheory.HallRatio.PRDim r)) ∧
                  ∀ (ε : ℝ),
                    0 < ε →
                      ε ≤ 1 →
                        ∃ (l : DPTheory.HallRatio.Learnable U Set.univ ε) (r :
                          DPTheory.HallRatio.Learnable U U ε),
                          DPTheory.HallRatio.Tracks (i + v) (↑(DPTheory.HallRatio.samples l) * ε) ∧
                            DPTheory.HallRatio.Tracks (p + v) (↑(DPTheory.HallRatio.samples r) * ε)
```

### `DPTheory.HallRatio.moment_rates` (`theorem`, L6547)

```lean
theorem DPTheory.HallRatio.moment_rates :
∀ (q : ℕ) [inst : Fact (Nat.Prime q)],
  3 ≤ q →
    ∀ {ε : ℝ},
      0 < ε →
        ε ≤ 1 →
          have U := DPTheory.HallRatio.Lines (ZMod q);
          DPTheory.HallRatio.CDexact U 3 ∧
            DPTheory.HallRatio.HallLE U (6144 * Real.log ↑q) ∧
              (∀ (B : ℝ), DPTheory.HallRatio.HallLE U B → Real.log ↑q ≤ 8 * B) ∧
                (∃ (l : DPTheory.HallRatio.ListExists U Set.univ) (i :
                    DPTheory.HallRatio.Learnable U Set.univ ε),
                    ∃ b,
                      DPTheory.HallRatio.PRDim l ≤ 128000 * (6144 * Real.log ↑q) ∧
                        ↑(DPTheory.HallRatio.samples i) * ε ≤ 12800 * (6144 * Real.log ↑q) ∧
                          DPTheory.HallRatio.PublicCoin U b ∧ ↑b ≤ 386 * (6144 * Real.log ↑q)) ∧
                  (∀ (l : DPTheory.HallRatio.ListExists U Set.univ),
                      Real.log ↑q ≤ 8192 * DPTheory.HallRatio.PRDim l) ∧
                    (∀ (i : DPTheory.HallRatio.Learnable U Set.univ ε),
                        Real.log ↑q ≤ 8192 * (↑(DPTheory.HallRatio.samples i) * ε)) ∧
                      ∀ (b : ℕ), DPTheory.HallRatio.PublicCoin U b → Real.log ↑q ≤ 16384 * ↑b
```

### `DPTheory.HallRatio.accuracy_upper` (`theorem`, L6895)

```lean
theorem DPTheory.HallRatio.accuracy_upper :
∀ {X : Type} [inst : DecidableEq X] [inst_1 : MeasurableSpace X] [DiscreteMeasurableSpace X]
  {C : Set (X → Bool)},
  C.Nontrivial →
    ∀ {B ε α β : ℝ},
      DPTheory.HallRatio.HallLE C B →
        0 < ε →
          ε ≤ 1 →
            0 < α →
              0 < β →
                β < 1 / 2 →
                  ∀ {t : ℕ},
                    (17 / 18) ^ t ≤ α / 4 →
                      have U := 8 * (386 * ↑t * Real.log 2 - Real.log β) / α + 1;
                      have V := -Real.log β / (1 - β);
                      (∃ n A, DPTheory.HallRatio.PACAt C Set.univ n ε α β A ∧ ↑n * ε ≤ U * B) ∧
                        ∃ K ν,
                          DPTheory.HallRatio.ListAt C Set.univ K α β ν ∧
                            Real.log ↑K ≤ (U + Real.log (V + 1)) * B
```

### `DPTheory.HallRatio.fixed_accuracy_equivalence` (`theorem`, L7021)

```lean
theorem DPTheory.HallRatio.fixed_accuracy_equivalence :
∀ (α β : ℝ),
  0 < α →
    α < 1 / 2 →
      0 < β →
        β < 1 / 2 →
          ∃ U V,
            0 < U ∧
              0 < V ∧
                ∀ (Y : Type) [inst : DecidableEq Y] [inst_1 : MeasurableSpace Y]
                  [DiscreteMeasurableSpace Y] (C : Set (Y → Bool)),
                  C.Nonempty →
                    ∀ (ε : ℝ),
                      0 < ε →
                        ε ≤ 1 →
                          (∀ (B : ℝ),
                              DPTheory.HallRatio.HallLE C B →
                                (∃ n A,
                                    DPTheory.HallRatio.PACAt C Set.univ n ε α β A ∧
                                      ↑n * ε ≤ U * B) ∧
                                  ∃ K ν,
                                    DPTheory.HallRatio.ListAt C Set.univ K α β ν ∧
                                      Real.log ↑K ≤ U * B) ∧
                            (∀ (n : ℕ) (A : (Fin n → Y × Bool) → MeasureTheory.Measure ↑Set.univ),
                                DPTheory.HallRatio.PACAt C Set.univ n ε α β A →
                                  DPTheory.HallRatio.HallLE C (V * (↑n * ε))) ∧
                              ∀ (K : ℕ) (ν : MeasureTheory.Measure (Fin K → ↑Set.univ)),
                                DPTheory.HallRatio.ListAt C Set.univ K α β ν →
                                  DPTheory.HallRatio.HallLE C (V * Real.log ↑K)
```

### `DPTheory.HallRatio.moment_list_separation` (`theorem`, L7428)

```lean
theorem DPTheory.HallRatio.moment_list_separation :
∀ (q : ℕ) [inst : Fact (Nat.Prime q)],
  5 ≤ q →
    have C := DPTheory.HallRatio.Lines (ZMod q);
    ∃ (i : DPTheory.HallRatio.ListExists C Set.univ) (p : DPTheory.HallRatio.ListExists C C),
      DPTheory.HallRatio.listSize i ≤ 16 * q ∧
        3 / 4 * ↑q ^ 3 ≤ ↑(DPTheory.HallRatio.listSize p) ∧
          DPTheory.HallRatio.PRDim i < DPTheory.HallRatio.PRDim p
```

### `DPTheory.HallRatio.prime_257_list_separation` (`theorem`, L7449)

```lean
theorem DPTheory.HallRatio.prime_257_list_separation :
have C := DPTheory.HallRatio.Lines (ZMod 257);
DPTheory.HallRatio.CDexact C 3 ∧
  ¬DPTheory.HallRatio.HallLE C 15 ∧
    ¬DPTheory.HallRatio.Guarantee C 4 (1 / 8) ∧
      ∃ (i : DPTheory.HallRatio.ListExists C Set.univ) (p : DPTheory.HallRatio.ListExists C C),
        DPTheory.HallRatio.listSize i ≤ 4112 ∧
          12730945 ≤ DPTheory.HallRatio.listSize p ∧
            DPTheory.HallRatio.PRDim i < DPTheory.HallRatio.PRDim p
```

### `DPTheory.HallRatio.hall_characterization` (`theorem`, L7465)

```lean
theorem DPTheory.HallRatio.hall_characterization :
∀ {X : Type} [inst : DecidableEq X] [inst_1 : MeasurableSpace X] [DiscreteMeasurableSpace X]
  {C : Set (X → Bool)},
  C.Nonempty →
    ∀ {ε : ℝ},
      0 < ε →
        ε ≤ 1 →
          (∀ (B : ℝ),
              DPTheory.HallRatio.HallLE C B →
                ∃ (l : DPTheory.HallRatio.ListExists C Set.univ) (i :
                  DPTheory.HallRatio.Learnable C Set.univ ε),
                  ∃ b,
                    DPTheory.HallRatio.PRDim l ≤ 128000 * B ∧
                      ↑(DPTheory.HallRatio.samples i) * ε ≤ 12800 * B ∧
                        DPTheory.HallRatio.PublicCoin C b ∧ ↑b ≤ 386 * B) ∧
            (∀ (l : DPTheory.HallRatio.ListExists C Set.univ),
                DPTheory.HallRatio.HallLE C (1024 * DPTheory.HallRatio.PRDim l)) ∧
              (∀ (i : DPTheory.HallRatio.Learnable C Set.univ ε),
                  DPTheory.HallRatio.HallLE C (1024 * (↑(DPTheory.HallRatio.samples i) * ε))) ∧
                ∀ (b : ℕ),
                  DPTheory.HallRatio.PublicCoin C b → DPTheory.HallRatio.HallLE C (2048 * ↑b)
```

### `DPTheory.HallRatio.necessary_tradeoff` (`theorem`, L7494)

```lean
theorem DPTheory.HallRatio.necessary_tradeoff :
∀ {X : Type} [inst : DecidableEq X] [inst_1 : MeasurableSpace X] [DiscreteMeasurableSpace X]
  (C : Finset (X → Bool)),
  2 ≤ C.card →
    ∀ {ε : ℝ},
      0 < ε →
        ε ≤ 1 →
          have U := ↑C;
          ∃ (l : DPTheory.HallRatio.ListExists U Set.univ) (r : DPTheory.HallRatio.ListExists U U)
            (i : DPTheory.HallRatio.Learnable U Set.univ ε) (p :
            DPTheory.HallRatio.Learnable U U ε),
            (DPTheory.HallRatio.PRDim l ≤ DPTheory.HallRatio.PRDim r ∧
                DPTheory.HallRatio.PRDim r ≤ Real.log ↑C.card / Real.log 2 ∧
                  1 + max 0 (Real.log (Real.log ↑C.card / DPTheory.HallRatio.PRDim r)) ≤
                    (8 + 8 * DPTheory.HallRatio.packingConstant) * DPTheory.HallRatio.PRDim l) ∧
              ↑(DPTheory.HallRatio.samples i) * ε ≤ ↑(DPTheory.HallRatio.samples p) * ε ∧
                ↑(DPTheory.HallRatio.samples p) * ε ≤ 12 * Real.log (4 * ↑C.card) + 1 ∧
                  1 + max 0 (Real.log (Real.log ↑C.card / (↑(DPTheory.HallRatio.samples p) * ε))) ≤
                    (8 + 8 * DPTheory.HallRatio.packingConstant) *
                      (↑(DPTheory.HallRatio.samples i) * ε)
```

## 3. Compiled Non-Vacuity Witnesses (5)

### `DPTheory.HallRatio.tagged_witness` (`theorem`, L625)

```lean
theorem DPTheory.HallRatio.tagged_witness :
∀ (d : ℕ),
  0 < d → ∃ F c, DPTheory.HallRatio.HallWitness (Set.range DPTheory.HallRatio.word) (d + 1) F c
```

### `DPTheory.HallRatio.padded_witness` (`theorem`, L988)

```lean
theorem DPTheory.HallRatio.padded_witness :
∀ {X : Type} [DecidableEq X] {I : Type} {m : ℕ} [Infinite X] {C : Set (X → Bool)} (J : Finset I),
  J.Nonempty →
    ∀ (s : I → Finset X) (c : I → X → Bool),
      (∀ i ∈ J, (s i).card ≤ m ∧ c i ∈ C) →
        (∀ (h : X → Bool),
            (∑ i ∈ J, if DPTheory.HallRatio.Fits (c i) h (s i) then 1 else 0) ≤
              Real.exp (-↑(m + 1) * Real.log 2 / 8) * ↑J.card) →
          ∃ F d, DPTheory.HallRatio.HallWitness C (m + 1) F d
```

### `DPTheory.HallRatio.cover_nontrivial` (`theorem`, L1069)

```lean
theorem DPTheory.HallRatio.cover_nontrivial :
∀ {X : Type} [DecidableEq X] {C H : Set (X → Bool)} {μ : MeasureTheory.Measure ↑H} {δ : ℝ},
  DPTheory.Paper05.IsFracCover C H (1 / 4) δ μ → C.Nontrivial → δ ≤ 1 / 2
```

### `DPTheory.HallRatio.moment_hall_witness` (`theorem`, L3765)

```lean
theorem DPTheory.HallRatio.moment_hall_witness :
∀ (q : ℕ) [inst : Fact (Nat.Prime q)] (k : ℕ),
  2 ≤ k →
    2 ^ (4 * k) ≤ q →
      ∃ F c,
        DPTheory.HallRatio.HallWitness (DPTheory.HallRatio.Lines (ZMod q)) (8 * k) F c ∧
          F.biUnion id = Finset.univ ∧
            F.card = 4 * Fintype.card (DPTheory.HallRatio.Triple (ZMod q)) * 2 ^ k
```

### `DPTheory.HallRatio.lift_witness` (`theorem`, L3918)

```lean
theorem DPTheory.HallRatio.lift_witness :
∀ {X : Type} [inst : DecidableEq X] {C : Set (X → Bool)} (F : Finset X) {r : ℕ}
  {J : Finset (Finset ↥F)} {c : Finset ↥F → ↥F → Bool},
  DPTheory.HallRatio.HallWitness ((fun c x => c ↑x) '' C) r J c →
    ∃ G b,
      DPTheory.HallRatio.HallWitness C r G b ∧
        G.card = J.card ∧ (J.biUnion id = Finset.univ → G.biUnion id = F)
```

## 4. Negative-Control / Anti-Gaming Theorems (3)

### `DPTheory.HallRatio.zero_rejected` (`theorem`, L592)

```lean
theorem DPTheory.HallRatio.zero_rejected :
∀ (ε : ℝ), ¬DPTheory.ProbPureDP (fun x => 0) DPTheory.HammingAdj ε
```

### `DPTheory.HallRatio.deterministic_rejected` (`theorem`, L597)

```lean
theorem DPTheory.HallRatio.deterministic_rejected :
∀ (ε : ℝ),
  ¬DPTheory.ProbPureDP
      (fun S => MeasureTheory.Measure.dirac ⟨DPTheory.Paper05.pointConcept (S 0).1, ⋯⟩)
      DPTheory.HammingAdj ε
```

### `DPTheory.HallRatio.independent_rejected` (`theorem`, L602)

```lean
theorem DPTheory.HallRatio.independent_rejected :
∀ (n : ℕ) (ε : ℝ) (H : Set (Fin 2 → Bool)) (μ : MeasureTheory.Measure ↑H),
  ¬DPTheory.HallRatio.Learns (DPTheory.Paper05.POINT (Fin 2)) H n ε fun x => μ
```

## 5. Index of Remaining Public Declarations (295)

| Line | Kind | Declaration |
|---:|---|---|
| L130 | `theorem` | `DPTheory.HallRatio.learns_iff` |
| L137 | `theorem` | `DPTheory.HallRatio.proper_iff_finite` |
| L143 | `theorem` | `DPTheory.HallRatio.proper_upper` |
| L152 | `def` | `DPTheory.HallRatio.instDecidableFits` |
| L163 | `theorem` | `DPTheory.HallRatio.compatible_iff` |
| L179 | `theorem` | `DPTheory.HallRatio.cylinder` |
| L202 | `theorem` | `DPTheory.HallRatio.common_outcome` |
| L234 | `def` | `DPTheory.HallRatio.odds` |
| L237 | `def` | `DPTheory.HallRatio.update` |
| L241 | `theorem` | `DPTheory.HallRatio.odds_update` |
| L246 | `def` | `DPTheory.HallRatio.potential` |
| L249 | `def` | `DPTheory.HallRatio.tilt` |
| L260 | `theorem` | `DPTheory.HallRatio.improves` |
| L284 | `theorem` | `DPTheory.HallRatio.boost` |
| L318 | `theorem` | `DPTheory.HallRatio.average_hits` |
| L359 | `def` | `DPTheory.HallRatio.logistic` |
| L362 | `theorem` | `DPTheory.HallRatio.logistic_sum` |
| L369 | `theorem` | `DPTheory.HallRatio.logistic_lower` |
| L379 | `theorem` | `DPTheory.HallRatio.hall_cover_lower` |
| L401 | `theorem` | `DPTheory.HallRatio.hall_private_lower` |
| L420 | `theorem` | `DPTheory.HallRatio.list_prior` |
| L444 | `theorem` | `DPTheory.HallRatio.prior_list` |
| L472 | `theorem` | `DPTheory.HallRatio.hall_list_lower` |
| L483 | `theorem` | `DPTheory.HallRatio.private_list` |
| L505 | `theorem` | `DPTheory.HallRatio.fair_bound` |
| L538 | `theorem` | `DPTheory.HallRatio.cube_CD` |
| L555 | `theorem` | `DPTheory.HallRatio.disagreement_bound` |
| L575 | `theorem` | `DPTheory.HallRatio.cd_two` |
| L577 | `theorem` | `DPTheory.HallRatio.cd_three` |
| L617 | `def` | `DPTheory.HallRatio.tag` |
| L620 | `theorem` | `DPTheory.HallRatio.tag_inj` |
| L661 | `theorem` | `DPTheory.HallRatio.tagged_private_lower` |
| L668 | `theorem` | `DPTheory.HallRatio.tagged_list_lower` |
| L688 | `theorem` | `DPTheory.HallRatio.listSize_spec` |
| L702 | `theorem` | `DPTheory.HallRatio.samples_spec` |
| L708 | `theorem` | `DPTheory.HallRatio.allow_improper` |
| L723 | `theorem` | `DPTheory.HallRatio.proper_dominates` |
| L734 | `theorem` | `DPTheory.HallRatio.hall_PRDim` |
| L748 | `theorem` | `DPTheory.HallRatio.hall_samples` |
| L757 | `theorem` | `DPTheory.HallRatio.PRDim_samples` |
| L784 | `theorem` | `DPTheory.HallRatio.point_unique` |
| L795 | `theorem` | `DPTheory.HallRatio.no_triangle` |
| L815 | `theorem` | `DPTheory.HallRatio.endpoints` |
| L818 | `theorem` | `DPTheory.HallRatio.line_identification` |
| L828 | `theorem` | `DPTheory.HallRatio.lines_cover_lower` |
| L849 | `theorem` | `DPTheory.HallRatio.moment_proper_list` |
| L858 | `theorem` | `DPTheory.HallRatio.moment_proper_samples` |
| L871 | `theorem` | `DPTheory.HallRatio.enumeration` |
| L888 | `theorem` | `DPTheory.HallRatio.finite_normalized_upper` |
| L917 | `theorem` | `DPTheory.HallRatio.moment_three_lists` |
| L931 | `theorem` | `DPTheory.HallRatio.tagged_list_exists` |
| L936 | `theorem` | `DPTheory.HallRatio.tagged_learner_exists` |
| L953 | `theorem` | `DPTheory.HallRatio.fresh` |
| L1011 | `theorem` | `DPTheory.HallRatio.infinite_weight_removal` |
| L1076 | `theorem` | `DPTheory.HallRatio.normalized_floor` |
| L1087 | `theorem` | `DPTheory.HallRatio.HallLE.mono` |
| L1091 | `theorem` | `DPTheory.HallRatio.hall_le_normalized` |
| L1098 | `theorem` | `DPTheory.HallRatio.hall_le_dimension` |
| L1115 | `theorem` | `DPTheory.HallRatio.dimension_le_normalized` |
| L1152 | `theorem` | `DPTheory.HallRatio.tagged_costs` |
| L1194 | `theorem` | `DPTheory.HallRatio.many_subsets` |
| L1207 | `theorem` | `DPTheory.HallRatio.fresh_support` |
| L1262 | `theorem` | `DPTheory.HallRatio.room_for_padding` |
| L1359 | `theorem` | `DPTheory.HallRatio.finite_hall_prior` |
| L1391 | `theorem` | `DPTheory.HallRatio.guarantee_of_strategy` |
| L1414 | `theorem` | `DPTheory.HallRatio.finite_weight_removal` |
| L1423 | `theorem` | `DPTheory.HallRatio.exact_weight_removal` |
| L1464 | `theorem` | `DPTheory.HallRatio.shrink_bad` |
| L1522 | `theorem` | `DPTheory.HallRatio.finite_hall_cover` |
| L1560 | `theorem` | `DPTheory.HallRatio.finite_hall_lists` |
| L1581 | `theorem` | `DPTheory.HallRatio.finite_dimension_le_hall` |
| L1612 | `theorem` | `DPTheory.HallRatio.packingConstant_pos` |
| L1620 | `theorem` | `DPTheory.HallRatio.mixed_packing` |
| L1670 | `theorem` | `DPTheory.HallRatio.cost_packing` |
| L1697 | `theorem` | `DPTheory.HallRatio.list_cost` |
| L1712 | `theorem` | `DPTheory.HallRatio.sample_cost` |
| L1726 | `theorem` | `DPTheory.HallRatio.necessary_sample_tradeoff` |
| L1744 | `theorem` | `DPTheory.HallRatio.allow_improper_list` |
| L1760 | `theorem` | `DPTheory.HallRatio.necessary_list_tradeoff` |
| L1789 | `def` | `DPTheory.HallRatio.bias` |
| L1794 | `theorem` | `DPTheory.HallRatio.island_product` |
| L1853 | `theorem` | `DPTheory.HallRatio.mixture_guarantee` |
| L1906 | `theorem` | `DPTheory.HallRatio.point_mixture_gain` |
| L1918 | `theorem` | `DPTheory.HallRatio.island_strict` |
| L1947 | `theorem` | `DPTheory.HallRatio.island_cd_three` |
| L1963 | `theorem` | `DPTheory.HallRatio.sparse_hall` |
| L2004 | `theorem` | `DPTheory.HallRatio.island_proper_floor` |
| L2094 | `theorem` | `DPTheory.HallRatio.gibbs_partition` |
| L2354 | `theorem` | `DPTheory.HallRatio.fixed_hall_private` |
| L2391 | `theorem` | `DPTheory.HallRatio.finite_hall_private` |
| L2411 | `theorem` | `DPTheory.HallRatio.finite_normalized_le_hall` |
| L2431 | `theorem` | `DPTheory.HallRatio.finite_hall_equivalence` |
| L2445 | `theorem` | `DPTheory.HallRatio.cd_two_collapse` |
| L2526 | `theorem` | `DPTheory.HallRatio.weighted_hit` |
| L2550 | `theorem` | `DPTheory.HallRatio.decoder_pool` |
| L2595 | `theorem` | `DPTheory.HallRatio.weighted_protocol` |
| L2637 | `theorem` | `DPTheory.HallRatio.list_one_way` |
| L2704 | `theorem` | `DPTheory.HallRatio.seed_prob` |
| L2712 | `theorem` | `DPTheory.HallRatio.seed_bound` |
| L2725 | `theorem` | `DPTheory.HallRatio.finite_seed_coin` |
| L2731 | `theorem` | `DPTheory.HallRatio.public_coin_hall` |
| L2869 | `theorem` | `DPTheory.HallRatio.one_way_hall` |
| L2873 | `theorem` | `DPTheory.HallRatio.finite_hall_communication` |
| L2889 | `theorem` | `DPTheory.HallRatio.cube_two_communication` |
| L2914 | `theorem` | `DPTheory.HallRatio.Batch.add` |
| L2927 | `theorem` | `DPTheory.HallRatio.Batch.total` |
| L2940 | `theorem` | `DPTheory.HallRatio.Batch.test` |
| L2949 | `def` | `DPTheory.HallRatio.shift` |
| L2953 | `theorem` | `DPTheory.HallRatio.shift_center` |
| L2957 | `theorem` | `DPTheory.HallRatio.shift_inverse` |
| L2961 | `theorem` | `DPTheory.HallRatio.off_center` |
| L2968 | `def` | `DPTheory.HallRatio.transition` |
| L2972 | `theorem` | `DPTheory.HallRatio.path_batch` |
| L2997 | `theorem` | `DPTheory.HallRatio.path_total` |
| L3008 | `def` | `DPTheory.HallRatio.monoScore` |
| L3013 | `theorem` | `DPTheory.HallRatio.mono_batch` |
| L3023 | `theorem` | `DPTheory.HallRatio.moment_saturates_three` |
| L3045 | `theorem` | `DPTheory.HallRatio.prime_moment_saturation` |
| L3069 | `theorem` | `DPTheory.HallRatio.SignedLaw.sub` |
| L3075 | `theorem` | `DPTheory.HallRatio.SignedLaw.scale` |
| L3081 | `theorem` | `DPTheory.HallRatio.SignedLaw.total` |
| L3089 | `theorem` | `DPTheory.HallRatio.product_law` |
| L3097 | `theorem` | `DPTheory.HallRatio.flat_law` |
| L3100 | `theorem` | `DPTheory.HallRatio.strict_of_signed` |
| L3159 | `def` | `DPTheory.HallRatio.positivePart` |
| L3160 | `def` | `DPTheory.HallRatio.negativePart` |
| L3163 | `theorem` | `DPTheory.HallRatio.split_size` |
| L3167 | `def` | `DPTheory.HallRatio.lineGain` |
| L3172 | `theorem` | `DPTheory.HallRatio.forced_law` |
| L3199 | `theorem` | `DPTheory.HallRatio.gain_law` |
| L3216 | `theorem` | `DPTheory.HallRatio.tilt_law` |
| L3226 | `def` | `DPTheory.HallRatio.perturbation` |
| L3231 | `theorem` | `DPTheory.HallRatio.perturbation_law` |
| L3238 | `theorem` | `DPTheory.HallRatio.gain_bound` |
| L3254 | `theorem` | `DPTheory.HallRatio.perturbation_lower` |
| L3301 | `def` | `DPTheory.HallRatio.supportLine` |
| L3303 | `theorem` | `DPTheory.HallRatio.mem_supportLine` |
| L3307 | `theorem` | `DPTheory.HallRatio.meet_unique` |
| L3314 | `theorem` | `DPTheory.HallRatio.moment_perturbation` |
| L3340 | `theorem` | `DPTheory.HallRatio.moment_strict` |
| L3359 | `theorem` | `DPTheory.HallRatio.moment_cd_three` |
| L3370 | `def` | `DPTheory.HallRatio.move` |
| L3373 | `def` | `DPTheory.HallRatio.project` |
| L3377 | `theorem` | `DPTheory.HallRatio.move_add` |
| L3382 | `theorem` | `DPTheory.HallRatio.move_comm` |
| L3387 | `theorem` | `DPTheory.HallRatio.project_comm` |
| L3395 | `theorem` | `DPTheory.HallRatio.project_fixed` |
| L3402 | `theorem` | `DPTheory.HallRatio.move_equiv` |
| L3407 | `theorem` | `DPTheory.HallRatio.project_inner` |
| L3417 | `theorem` | `DPTheory.HallRatio.project_three` |
| L3442 | `theorem` | `DPTheory.HallRatio.cross_project` |
| L3457 | `theorem` | `DPTheory.HallRatio.projection_bound` |
| L3484 | `theorem` | `DPTheory.HallRatio.projection_energy` |
| L3504 | `abbrev` | `DPTheory.HallRatio.Offset` |
| L3507 | `def` | `DPTheory.HallRatio.translate` |
| L3510 | `def` | `DPTheory.HallRatio.through` |
| L3513 | `def` | `DPTheory.HallRatio.probe` |
| L3516 | `theorem` | `DPTheory.HallRatio.probe_label` |
| L3529 | `theorem` | `DPTheory.HallRatio.offset_average` |
| L3552 | `def` | `DPTheory.HallRatio.signal` |
| L3553 | `def` | `DPTheory.HallRatio.center` |
| L3556 | `theorem` | `DPTheory.HallRatio.center_mean` |
| L3562 | `theorem` | `DPTheory.HallRatio.center_variance` |
| L3576 | `def` | `DPTheory.HallRatio.biasLine` |
| L3579 | `theorem` | `DPTheory.HallRatio.offset_card` |
| L3584 | `theorem` | `DPTheory.HallRatio.probe_accuracy` |
| L3610 | `theorem` | `DPTheory.HallRatio.bias_mean` |
| L3620 | `theorem` | `DPTheory.HallRatio.bias_second` |
| L3642 | `theorem` | `DPTheory.HallRatio.power_remainder` |
| L3657 | `theorem` | `DPTheory.HallRatio.test_moment` |
| L3673 | `theorem` | `DPTheory.HallRatio.iid_tests` |
| L3702 | `theorem` | `DPTheory.HallRatio.moment_profile` |
| L3725 | `theorem` | `DPTheory.HallRatio.prime_profile` |
| L3730 | `theorem` | `DPTheory.HallRatio.cd_three_profile_sup` |
| L3750 | `theorem` | `DPTheory.HallRatio.amsy_uniform_polynomial_false` |
| L3851 | `theorem` | `DPTheory.HallRatio.clopen_limit` |
| L3882 | `theorem` | `DPTheory.HallRatio.cylinder_domination` |
| L3959 | `theorem` | `DPTheory.HallRatio.hall_restrict` |
| L3970 | `theorem` | `DPTheory.HallRatio.CappedHallLE.forbids` |
| L3988 | `theorem` | `DPTheory.HallRatio.capped_hall_bound` |
| L4035 | `theorem` | `DPTheory.HallRatio.law_restriction` |
| L4071 | `theorem` | `DPTheory.HallRatio.clopen_ball` |
| L4086 | `theorem` | `DPTheory.HallRatio.accuracy_compact` |
| L4159 | `theorem` | `DPTheory.HallRatio.learner_compact` |
| L4170 | `theorem` | `DPTheory.HallRatio.normalized_le_hall` |
| L4206 | `theorem` | `DPTheory.HallRatio.dimension_le_hall` |
| L4220 | `theorem` | `DPTheory.HallRatio.protocol_compact` |
| L4264 | `theorem` | `DPTheory.HallRatio.public_coin_le_hall` |
| L4287 | `theorem` | `DPTheory.HallRatio.singleton_costs` |
| L4351 | `theorem` | `DPTheory.HallRatio.rotate_three` |
| L4378 | `theorem` | `DPTheory.HallRatio.no_eight` |
| L4397 | `theorem` | `DPTheory.HallRatio.path_test` |
| L4413 | `theorem` | `DPTheory.HallRatio.mono_test` |
| L4425 | `theorem` | `DPTheory.HallRatio.edge_cycle` |
| L4463 | `theorem` | `DPTheory.HallRatio.rotate_fibers` |
| L4488 | `theorem` | `DPTheory.HallRatio.no_core` |
| L4588 | `theorem` | `DPTheory.HallRatio.narrow_branch` |
| L4614 | `theorem` | `DPTheory.HallRatio.peel` |
| L4665 | `theorem` | `DPTheory.HallRatio.compressed` |
| L4726 | `theorem` | `DPTheory.HallRatio.hash_collision` |
| L4752 | `theorem` | `DPTheory.HallRatio.pair_of_small` |
| L4761 | `abbrev` | `DPTheory.HallRatio.TripleMsg` |
| L4764 | `theorem` | `DPTheory.HallRatio.hash_protocol` |
| L4832 | `theorem` | `DPTheory.HallRatio.finite_messages` |
| L4845 | `theorem` | `DPTheory.HallRatio.finite_cd_two_protocol` |
| L4852 | `theorem` | `DPTheory.HallRatio.finite_cd_two_profile` |
| L4914 | `theorem` | `DPTheory.HallRatio.guarantee_restrict` |
| L4932 | `theorem` | `DPTheory.HallRatio.guarantee_local` |
| L4957 | `theorem` | `DPTheory.HallRatio.nonsaturation_restrict` |
| L4964 | `theorem` | `DPTheory.HallRatio.cd_two_profile` |
| L4969 | `theorem` | `DPTheory.HallRatio.cd_two_protocol` |
| L4980 | `theorem` | `DPTheory.HallRatio.universal_cd_two_collapse` |
| L4994 | `theorem` | `DPTheory.HallRatio.cube_two_full_audit` |
| L5016 | `theorem` | `DPTheory.HallRatio.instFactPrimeOfNatNat_dPTheory` |
| L5018 | `theorem` | `DPTheory.HallRatio.prime_257_audit` |
| L5044 | `theorem` | `DPTheory.HallRatio.box_game` |
| L5096 | `theorem` | `DPTheory.HallRatio.exp_vote` |
| L5106 | `theorem` | `DPTheory.HallRatio.proper_votes` |
| L5201 | `def` | `DPTheory.HallRatio.iidWeight` |
| L5203 | `theorem` | `DPTheory.HallRatio.iid_total` |
| L5209 | `theorem` | `DPTheory.HallRatio.iid_sum` |
| L5228 | `def` | `DPTheory.HallRatio.decode` |
| L5231 | `theorem` | `DPTheory.HallRatio.decode_error` |
| L5263 | `def` | `DPTheory.HallRatio.wordCost` |
| L5266 | `theorem` | `DPTheory.HallRatio.kraft_bound` |
| L5285 | `theorem` | `DPTheory.HallRatio.weighted_success` |
| L5375 | `def` | `DPTheory.HallRatio.reserve` |
| L5378 | `theorem` | `DPTheory.HallRatio.rounding_schedule` |
| L5413 | `theorem` | `DPTheory.HallRatio.iterate_rounding` |
| L5438 | `theorem` | `DPTheory.HallRatio.rounding_count` |
| L5465 | `theorem` | `DPTheory.HallRatio.iterative_rounding` |
| L5506 | `theorem` | `DPTheory.HallRatio.sharp_proper_packing` |
| L5640 | `def` | `DPTheory.HallRatio.floorFactor` |
| L5643 | `theorem` | `DPTheory.HallRatio.sharpened_proper_floor` |
| L5694 | `theorem` | `DPTheory.HallRatio.net_private` |
| L5738 | `theorem` | `DPTheory.HallRatio.agreement_code` |
| L5803 | `def` | `DPTheory.HallRatio.cubeRow` |
| L5809 | `def` | `DPTheory.HallRatio.isolatedRow` |
| L5812 | `def` | `DPTheory.HallRatio.padRow` |
| L5815 | `def` | `DPTheory.HallRatio.baseNet` |
| L5818 | `theorem` | `DPTheory.HallRatio.base_size` |
| L5824 | `theorem` | `DPTheory.HallRatio.base_members` |
| L5828 | `theorem` | `DPTheory.HallRatio.fill_rows` |
| L5844 | `theorem` | `DPTheory.HallRatio.padded_net` |
| L5878 | `theorem` | `DPTheory.HallRatio.padded_protocol` |
| L5918 | `theorem` | `DPTheory.HallRatio.padded_shatters` |
| L5931 | `theorem` | `DPTheory.HallRatio.padded_floor` |
| L5977 | `theorem` | `DPTheory.HallRatio.blocks_ready` |
| L6002 | `theorem` | `DPTheory.HallRatio.exp_ten` |
| L6007 | `theorem` | `DPTheory.HallRatio.parameter_bounds` |
| L6096 | `theorem` | `DPTheory.HallRatio.prepared_class` |
| L6138 | `theorem` | `DPTheory.HallRatio.tradeoffFactor_large` |
| L6142 | `theorem` | `DPTheory.HallRatio.overhead_bound` |
| L6286 | `theorem` | `DPTheory.HallRatio.partial_mono` |
| L6291 | `theorem` | `DPTheory.HallRatio.dominated_law` |
| L6321 | `def` | `DPTheory.HallRatio.failed` |
| L6325 | `theorem` | `DPTheory.HallRatio.bad_iff` |
| L6352 | `theorem` | `DPTheory.HallRatio.failure_limit` |
| L6377 | `theorem` | `DPTheory.HallRatio.failure_probability` |
| L6385 | `theorem` | `DPTheory.HallRatio.countable_prior` |
| L6415 | `theorem` | `DPTheory.HallRatio.countable_list_at` |
| L6434 | `theorem` | `DPTheory.HallRatio.learner_failure` |
| L6454 | `theorem` | `DPTheory.HallRatio.countable_learner_at` |
| L6498 | `theorem` | `DPTheory.HallRatio.countable_list` |
| L6505 | `theorem` | `DPTheory.HallRatio.countable_learner` |
| L6514 | `theorem` | `DPTheory.HallRatio.restriction_weight_removal` |
| L6525 | `theorem` | `DPTheory.HallRatio.proper_cover_finite` |
| L6530 | `theorem` | `DPTheory.HallRatio.capped_equivalence` |
| L6607 | `theorem` | `DPTheory.HallRatio.list_prior_at` |
| L6631 | `theorem` | `DPTheory.HallRatio.prior_list_at` |
| L6659 | `theorem` | `DPTheory.HallRatio.disagreement_at` |
| L6678 | `def` | `DPTheory.HallRatio.voteUpdate` |
| L6681 | `theorem` | `DPTheory.HallRatio.vote_improves` |
| L6720 | `theorem` | `DPTheory.HallRatio.boost_at` |
| L6753 | `theorem` | `DPTheory.HallRatio.hall_cover_at` |
| L6776 | `def` | `DPTheory.HallRatio.majority` |
| L6778 | `theorem` | `DPTheory.HallRatio.majority_error` |
| L6807 | `theorem` | `DPTheory.HallRatio.repeated_partition` |
| L6853 | `theorem` | `DPTheory.HallRatio.protocol_private` |
| L6888 | `theorem` | `DPTheory.HallRatio.pac_prior` |
| L6964 | `theorem` | `DPTheory.HallRatio.accuracy_lower` |
| L6996 | `theorem` | `DPTheory.HallRatio.singleton_accuracy` |
| L7084 | `theorem` | `DPTheory.HallRatio.proper_optimum` |
| L7143 | `theorem` | `DPTheory.HallRatio.effective_columns` |
| L7165 | `theorem` | `DPTheory.HallRatio.optimal_proper_floor` |
| L7192 | `def` | `DPTheory.HallRatio.tripleVote` |
| L7194 | `theorem` | `DPTheory.HallRatio.triple_miss` |
| L7228 | `theorem` | `DPTheory.HallRatio.amplify_coin` |
| L7252 | `theorem` | `DPTheory.HallRatio.coin_error_change` |
| L7263 | `theorem` | `DPTheory.HallRatio.fixed_communication_equivalence` |
| L7292 | `theorem` | `DPTheory.HallRatio.cd_three_unbounded` |
| L7316 | `theorem` | `DPTheory.HallRatio.proper_iff_finite_at` |
| L7330 | `theorem` | `DPTheory.HallRatio.moment_hash_list` |
| L7447 | `theorem` | `DPTheory.HallRatio.primeAudit` |
| L7479 | `theorem` | `DPTheory.HallRatio.sharp_profile` |
