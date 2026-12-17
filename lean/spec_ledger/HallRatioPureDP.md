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
| Headline Transitive Local Defs Included | 83 / 83 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 5 |
| Negative-Control / Anti-Gaming Theorems | 3 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (83)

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

### `DPTheory.HallRatio.odds` (`def`, L234)

```lean
def DPTheory.HallRatio.odds :
{X : Type} → (X → ℝ) → X → Bool → ℝ
:=
fun {X} u x b => Real.exp (if b = true then -u x else u x)
```

### `DPTheory.HallRatio.update` (`def`, L237)

```lean
def DPTheory.HallRatio.update :
{X : Type} → (X → ℝ) → (X → Bool) → X → ℝ
:=
fun {X} u h x => u x + if h x = true then Real.log 2 else -Real.log 2
```

### `DPTheory.HallRatio.potential` (`def`, L246)

```lean
def DPTheory.HallRatio.potential :
{X : Type} → Finset X → (X → Bool) → (X → ℝ) → ℝ
:=
fun {X} s c u => ∑ x ∈ s, DPTheory.HallRatio.odds u x (c x)
```

### `DPTheory.HallRatio.tilt` (`def`, L249)

```lean
def DPTheory.HallRatio.tilt :
{X : Type} →
  [DecidableEq X] → (s : Finset X) → (X → Bool) → (X → ℝ) → s.Nonempty → DPTheory.Paper05.FinDist X
:=
fun {X} [DecidableEq X] s c u hs =>
  { supp := s,
    weight := fun x =>
      if x ∈ s then DPTheory.HallRatio.odds u x (c x) / DPTheory.HallRatio.potential s c u else 0,
    weight_nonneg := ⋯, weight_eq_zero_of_notMem := ⋯, sum_weight := ⋯ }
```

### `DPTheory.HallRatio.logistic` (`def`, L359)

```lean
def DPTheory.HallRatio.logistic :
{X : Type} → (X → ℝ) → X → Bool → ℝ
:=
fun {X} u x b => (1 + DPTheory.HallRatio.odds u x b)⁻¹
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

### `DPTheory.HallRatio.tag` (`def`, L617)

```lean
def DPTheory.HallRatio.tag :
{d : ℕ} → (Fin d → Bool) → Finset (DPTheory.HallRatio.Tagged d)
:=
fun {d} a => insert (Sum.inr a) (Finset.image Sum.inl Finset.univ)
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

### `DPTheory.HallRatio.bias` (`def`, L1789)

```lean
def DPTheory.HallRatio.bias :
{X : Type} → [DecidableEq X] → Finset X → ℝ → ℝ → X → Bool → ℝ
:=
fun {X} [DecidableEq X] A p q x b =>
  have t := if x ∈ A then p else q;
  if b = true then t else 1 - t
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

### `DPTheory.HallRatio.shift` (`def`, L2949)

```lean
def DPTheory.HallRatio.shift :
{K : Type} → [Field K] → K → K → DPTheory.HallRatio.Triple K → DPTheory.HallRatio.Triple K
:=
fun {K} [Field K] x t l => (l.1 + t, l.2.1 - t * x, l.2.2 + l.1 ^ 2 * x - (l.1 + t) ^ 2 * x)
```

### `DPTheory.HallRatio.transition` (`def`, L2968)

```lean
def DPTheory.HallRatio.transition :
{K : Type} →
  [Field K] → (DPTheory.HallRatio.Triple K → Bool) → K → K → DPTheory.HallRatio.Triple K → ℝ
:=
fun {K} [Field K] h x y l =>
  if h (DPTheory.HallRatio.point l x) = true ∧ h (DPTheory.HallRatio.point l y) = false then 1
  else 0
```

### `DPTheory.HallRatio.monoScore` (`def`, L3008)

```lean
def DPTheory.HallRatio.monoScore :
{K : Type} →
  [Field K] → K → K → K → DPTheory.HallRatio.Triple K → (DPTheory.HallRatio.Triple K → Bool) → ℝ
:=
fun {K} [Field K] x y z l h =>
  (if
        h (DPTheory.HallRatio.point l x) = true ∧
          h (DPTheory.HallRatio.point l y) = true ∧ h (DPTheory.HallRatio.point l z) = true then
      1
    else 0) +
    if
        h (DPTheory.HallRatio.point l x) = false ∧
          h (DPTheory.HallRatio.point l y) = false ∧ h (DPTheory.HallRatio.point l z) = false then
      1
    else 0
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

### `DPTheory.HallRatio.positivePart` (`def`, L3159)

```lean
def DPTheory.HallRatio.positivePart :
{X : Type} → Finset X → (X → Bool) → Finset X
:=
fun {X} s c => {x ∈ s | c x = true}
```

### `DPTheory.HallRatio.negativePart` (`def`, L3160)

```lean
def DPTheory.HallRatio.negativePart :
{X : Type} → Finset X → (X → Bool) → Finset X
:=
fun {X} s c => {x ∈ s | c x ≠ true}
```

### `DPTheory.HallRatio.lineGain` (`def`, L3167)

```lean
def DPTheory.HallRatio.lineGain :
{X : Type} → [DecidableEq X] → Finset X → Finset X → (X → Bool) → ℝ
:=
fun {X} [DecidableEq X] L s c =>
  have p := (L ∩ DPTheory.HallRatio.positivePart s c).card;
  have z := (L ∩ DPTheory.HallRatio.negativePart s c).card;
  (if z = 0 then 2 ^ p else 0) - 1 - ↑p + ↑z
```

### `DPTheory.HallRatio.perturbation` (`def`, L3226)

```lean
def DPTheory.HallRatio.perturbation :
{X : Type} →
  [DecidableEq X] → {I : Type} → [Fintype I] → (I → Finset X) → ℕ → Finset X → (X → Bool) → ℝ
:=
fun {X} [DecidableEq X] {I} [Fintype I] L m s c =>
  ∑ i, DPTheory.HallRatio.lineGain (L i) s c -
    (3 / 2) ^ m * (2 ^ (DPTheory.HallRatio.positivePart s c).card * (2 / 3) ^ s.card - 1)
```

### `DPTheory.HallRatio.supportLine` (`def`, L3301)

```lean
def DPTheory.HallRatio.supportLine :
{K : Type} →
  [Field K] →
    [DecidableEq K] →
      [Fintype K] → DPTheory.HallRatio.Triple K → Finset (DPTheory.HallRatio.Triple K)
:=
fun {K} [Field K] [DecidableEq K] [Fintype K] l => {p | DPTheory.HallRatio.line l p = true}
```

### `DPTheory.HallRatio.move` (`def`, L3370)

```lean
def DPTheory.HallRatio.move :
{K : Type} → [Field K] → K → K → DPTheory.HallRatio.Triple K → DPTheory.HallRatio.Triple K
:=
fun {K} [Field K] t x p => (p.1 + x, p.2.1 + t * x, p.2.2 + t ^ 2 * x)
```

### `DPTheory.HallRatio.project` (`def`, L3373)

```lean
def DPTheory.HallRatio.project :
{K : Type} →
  [Field K] → [Fintype K] → K → (DPTheory.HallRatio.Triple K → ℝ) → DPTheory.HallRatio.Triple K → ℝ
:=
fun {K} [Field K] [Fintype K] t f p => Finset.univ.expect fun x => f (DPTheory.HallRatio.move t x p)
```

### `DPTheory.HallRatio.Offset` (`abbrev`, L3504)

```lean
abbrev DPTheory.HallRatio.Offset :
(K : Type) → [Field K] → [DecidableEq K] → [Fintype K] → Type
:=
fun K [Field K] [DecidableEq K] [Fintype K] => ↥(Finset.univ.erase 0)
```

### `DPTheory.HallRatio.translate` (`def`, L3507)

```lean
def DPTheory.HallRatio.translate :
{K : Type} → [Field K] → DPTheory.HallRatio.Triple K → K × K → DPTheory.HallRatio.Triple K
:=
fun {K} [Field K] p z => (p.1, p.2.1 + z.1, p.2.2 + z.2)
```

### `DPTheory.HallRatio.through` (`def`, L3510)

```lean
def DPTheory.HallRatio.through :
{K : Type} → [Field K] → K → DPTheory.HallRatio.Triple K → DPTheory.HallRatio.Triple K
:=
fun {K} [Field K] t p => (t, p.2.1 - t * p.1, p.2.2 - t ^ 2 * p.1)
```

### `DPTheory.HallRatio.probe` (`def`, L3513)

```lean
def DPTheory.HallRatio.probe :
{K : Type} →
  [inst : Field K] →
    [inst_1 : DecidableEq K] →
      [inst_2 : Fintype K] →
        K →
          DPTheory.HallRatio.Triple K →
            Bool × DPTheory.HallRatio.Offset K × K → DPTheory.HallRatio.Triple K
:=
fun {K} [Field K] [DecidableEq K] [Fintype K] t p i =>
  DPTheory.HallRatio.move t i.2.2 (if i.1 = true then p else DPTheory.HallRatio.translate p ↑i.2.1)
```

### `DPTheory.HallRatio.signal` (`def`, L3552)

```lean
def DPTheory.HallRatio.signal :
{K : Type} → (DPTheory.HallRatio.Triple K → Bool) → DPTheory.HallRatio.Triple K → ℝ
:=
fun {K} h x => if h x = true then 1 else 0
```

### `DPTheory.HallRatio.center` (`def`, L3553)

```lean
def DPTheory.HallRatio.center :
{K : Type} → [Fintype K] → (DPTheory.HallRatio.Triple K → Bool) → DPTheory.HallRatio.Triple K → ℝ
:=
fun {K} [Fintype K] h x =>
  DPTheory.HallRatio.signal h x - Finset.univ.expect fun y => DPTheory.HallRatio.signal h y
```

### `DPTheory.HallRatio.biasLine` (`def`, L3576)

```lean
def DPTheory.HallRatio.biasLine :
{K : Type} →
  [Field K] →
    [DecidableEq K] →
      [Fintype K] → (DPTheory.HallRatio.Triple K → Bool) → K → DPTheory.HallRatio.Triple K → ℝ
:=
fun {K} [Field K] [DecidableEq K] [Fintype K] h t p =>
  (1 + 1 / ↑(Fintype.card (DPTheory.HallRatio.Offset K))) *
    DPTheory.HallRatio.project t (DPTheory.HallRatio.center h) p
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

### `DPTheory.HallRatio.TripleMsg` (`abbrev`, L4761)

```lean
abbrev DPTheory.HallRatio.TripleMsg :
ℕ → Type
:=
fun M => Fin M × Fin M × Fin M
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

### `DPTheory.HallRatio.iidWeight` (`def`, L5201)

```lean
def DPTheory.HallRatio.iidWeight :
{I : Type} → (I → ℝ) → {n : ℕ} → (Fin n → I) → ℝ
:=
fun {I} w {n} s => ∏ k, w (s k)
```

### `DPTheory.HallRatio.decode` (`def`, L5228)

```lean
def DPTheory.HallRatio.decode :
{I : Type} → (I → I → ℝ) → {n : ℕ} → (Fin n → I) → (Fin n → Bool) → I → Bool
:=
fun {I} V {n} s y i => decide (0 ≤ ∑ k, V i (s k) * DPTheory.HallRatio.vote (y k))
```

### `DPTheory.HallRatio.wordCost` (`def`, L5263)

```lean
def DPTheory.HallRatio.wordCost :
{n : ℕ} → (Fin n → Bool) → (Fin n → Bool) → ℝ
:=
fun {n} y z => ∑ k, if y k ≠ z k then 1 else 0
```

### `DPTheory.HallRatio.reserve` (`def`, L5375)

```lean
def DPTheory.HallRatio.reserve :
ℝ → ℕ → ℝ
:=
fun d t => 90 * (↑t + 2) * (1 / 2) ^ t / d
```

### `DPTheory.HallRatio.floorFactor` (`def`, L5640)

```lean
def DPTheory.HallRatio.floorFactor :
ℝ → ℝ
:=
fun α => (720 / (1 - 2 * α) ^ 2 + 1) / (Real.log 2 - DPTheory.Paper05.binEntNat α)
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

### `DPTheory.HallRatio.cubeRow` (`def`, L5803)

```lean
def DPTheory.HallRatio.cubeRow :
{b P N : ℕ} → (Fin b → Bool) → DPTheory.HallRatio.Blocks b P N → Bool
:=
fun {b P N} u => Sum.elim u fun x => false
```

### `DPTheory.HallRatio.helperRow` (`def`, L5806)

```lean
def DPTheory.HallRatio.helperRow :
{b P N M T : ℕ} → (Fin T → Fin N → Fin M) → Fin T × Fin M → DPTheory.HallRatio.Blocks b P N → Bool
:=
fun {b P N M T} f a =>
  Sum.elim (fun x => false) (Sum.elim (fun x => false) fun x => decide (f a.1 x = a.2))
```

### `DPTheory.HallRatio.isolatedRow` (`def`, L5809)

```lean
def DPTheory.HallRatio.isolatedRow :
{b P N : ℕ} → Fin P → DPTheory.HallRatio.Blocks b P N → Bool
:=
fun {b P N} j => DPTheory.Paper05.pointConcept (Sum.inr (Sum.inl j))
```

### `DPTheory.HallRatio.padRow` (`def`, L5812)

```lean
def DPTheory.HallRatio.padRow :
{b P N : ℕ} → Fin N → DPTheory.HallRatio.Blocks b P N → Bool
:=
fun {b P N} j => DPTheory.Paper05.pointConcept (Sum.inr (Sum.inr j))
```

### `DPTheory.HallRatio.baseNet` (`def`, L5815)

```lean
def DPTheory.HallRatio.baseNet :
{N M T : ℕ} → (b P : ℕ) → (Fin T → Fin N → Fin M) → Finset (DPTheory.HallRatio.Blocks b P N → Bool)
:=
fun {N M T} b P f =>
  Finset.image DPTheory.HallRatio.cubeRow Finset.univ ∪
      Finset.image DPTheory.HallRatio.isolatedRow Finset.univ ∪
    Finset.image (DPTheory.HallRatio.helperRow f) Finset.univ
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

### `DPTheory.HallRatio.failed` (`def`, L6321)

```lean
def DPTheory.HallRatio.failed :
{X : Type} → ℝ → (X → ℝ) → (X → Bool) → (H : Set (X → Bool)) → Set ↑H
:=
fun {X} α w c H => {h | α < DPTheory.HallRatio.discreteError w c ↑h}
```

### `DPTheory.HallRatio.voteUpdate` (`def`, L6678)

```lean
def DPTheory.HallRatio.voteUpdate :
{X : Type} → ℝ → (X → ℝ) → (X → Bool) → X → ℝ
:=
fun {X} t u h x => u x + t * DPTheory.HallRatio.vote (h x)
```

### `DPTheory.HallRatio.majority` (`def`, L6776)

```lean
def DPTheory.HallRatio.majority :
{t : ℕ} → (Fin t → Bool) → Bool
:=
fun {t} u => decide (0 ≤ ∑ j, DPTheory.HallRatio.vote (u j))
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

### `DPTheory.HallRatio.tripleVote` (`def`, L7192)

```lean
def DPTheory.HallRatio.tripleVote :
Bool → Bool → Bool → Bool
:=
fun i j k => if i = j then i else k
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (276)

### `DPTheory.HallRatio.learns_iff` (`theorem`, L130)

```lean
theorem DPTheory.HallRatio.learns_iff :
∀ {X : Type} [inst : DecidableEq X] [inst_1 : MeasurableSpace X] {C H : Set (X → Bool)} {n : ℕ}
  {ε : ℝ} {A : (Fin n → X × Bool) → MeasureTheory.Measure ↑H},
  DPTheory.HallRatio.Learns C H n ε A ↔
    0 ≤ ε ∧ DPTheory.Paper05.IsPureDPPACLearner C H n ε (1 / 4) (1 / 4) A
```

### `DPTheory.HallRatio.proper_iff_finite` (`theorem`, L137)

```lean
theorem DPTheory.HallRatio.proper_iff_finite :
∀ {X : Type} [inst : DecidableEq X] [inst_1 : MeasurableSpace X] [DiscreteMeasurableSpace X]
  {C : Set (X → Bool)},
  C.Nonempty → ∀ {ε : ℝ}, 0 < ε → ((∃ n A, DPTheory.HallRatio.Learns C C n ε A) ↔ C.Finite)
```

### `DPTheory.HallRatio.proper_upper` (`theorem`, L143)

```lean
theorem DPTheory.HallRatio.proper_upper :
∀ {X : Type} [inst : DecidableEq X] [inst_1 : MeasurableSpace X] [DiscreteMeasurableSpace X]
  (C : Finset (X → Bool)),
  C.Nonempty →
    ∀ {ε : ℝ},
      0 < ε →
        ∃ A,
          DPTheory.HallRatio.Learns ↑C ↑C
            ⌈Real.log (↑C.card / (1 / 4)) / (1 / 4 * (1 - Real.exp (-(ε / 2))))⌉₊ ε A
```

### `DPTheory.HallRatio.compatible_iff` (`theorem`, L163)

```lean
theorem DPTheory.HallRatio.compatible_iff :
∀ {X : Type} [DecidableEq X] {F : Finset (Finset X)} {c : Finset X → X → Bool},
  (∀ s ∈ F, ∀ t ∈ F, ∀ x ∈ s, x ∈ t → c s x = c t x) ↔
    ∃ h, ∀ s ∈ F, DPTheory.HallRatio.Fits (c s) h s
```

### `DPTheory.HallRatio.cylinder` (`theorem`, L179)

```lean
theorem DPTheory.HallRatio.cylinder :
∀ {X : Type} [inst : DecidableEq X] [inst_1 : Fintype X] (p : X → Bool → ℝ),
  (∀ (x : X), ∑ b, p x b = 1) →
    ∀ (s : Finset X) (c : X → Bool),
      (∑ h, (∏ x, p x (h x)) * if DPTheory.HallRatio.Fits c h s then 1 else 0) = ∏ x ∈ s, p x (c x)
```

### `DPTheory.HallRatio.common_outcome` (`theorem`, L202)

```lean
theorem DPTheory.HallRatio.common_outcome :
∀ {Y I : Type} [inst : MeasurableSpace Y] [Nonempty Y] (μ : MeasureTheory.Measure Y)
  [MeasureTheory.IsProbabilityMeasure μ] (F : Finset I) (E : I → Set Y),
  (∀ (i : I), MeasurableSet (E i)) →
    ∀ {δ : ℝ},
      (∀ i ∈ F, ENNReal.ofReal δ ≤ μ (E i)) → ∃ y, ∃ G ⊆ F, δ * ↑F.card ≤ ↑G.card ∧ ∀ i ∈ G, y ∈ E i
```

### `DPTheory.HallRatio.odds_update` (`theorem`, L241)

```lean
theorem DPTheory.HallRatio.odds_update :
∀ {X : Type} (u : X → ℝ) (h : X → Bool) (x : X) (b : Bool),
  DPTheory.HallRatio.odds (DPTheory.HallRatio.update u h) x b =
    DPTheory.HallRatio.odds u x b * (1 / 2 + 3 / 2 * if h x ≠ b then 1 else 0)
```

### `DPTheory.HallRatio.improves` (`theorem`, L260)

```lean
theorem DPTheory.HallRatio.improves :
∀ {X : Type} [inst : DecidableEq X] (s : Finset X) (c h : X → Bool) (u : X → ℝ) (hs : s.Nonempty),
  DPTheory.Paper05.trueErr (DPTheory.HallRatio.tilt s c u hs) c h ≤ 1 / 4 →
    DPTheory.HallRatio.potential s c (DPTheory.HallRatio.update u h) ≤
      7 / 8 * DPTheory.HallRatio.potential s c u
```

### `DPTheory.HallRatio.boost` (`theorem`, L284)

```lean
theorem DPTheory.HallRatio.boost :
∀ {X : Type} [DecidableEq X] {C H : Set (X → Bool)} {μ : MeasureTheory.Measure ↑H} {δ : ℝ},
  DPTheory.Paper05.IsFracCover C H (1 / 4) δ μ →
    0 ≤ δ →
      ∀ {F : Finset (Finset X)} {c : Finset X → X → Bool} {r : ℕ},
        DPTheory.HallRatio.HallWitness C r F c →
          ∀ (k : ℕ),
            ∃ G u,
              G ⊆ F ∧
                δ ^ k * ↑F.card ≤ ↑G.card ∧
                  ∀ s ∈ G, DPTheory.HallRatio.potential s (c s) u ≤ (7 / 8) ^ k * ↑r
```

### `DPTheory.HallRatio.average_hits` (`theorem`, L318)

```lean
theorem DPTheory.HallRatio.average_hits :
∀ {X : Type} (p : X → Bool → ℝ),
  (∀ (x : X), ∑ b, p x b = 1) →
    (∀ (x : X) (b : Bool), 0 ≤ p x b) →
      ∀ (F : Finset (Finset X)) (c : Finset X → X → Bool) {B : ℝ},
        (∀ (h : X → Bool), DPTheory.HallRatio.hits F c h ≤ B) → ∑ s ∈ F, ∏ x ∈ s, p x (c s x) ≤ B
```

### `DPTheory.HallRatio.logistic_sum` (`theorem`, L362)

```lean
theorem DPTheory.HallRatio.logistic_sum :
∀ {X : Type} (u : X → ℝ) (x : X), ∑ b, DPTheory.HallRatio.logistic u x b = 1
```

### `DPTheory.HallRatio.logistic_lower` (`theorem`, L369)

```lean
theorem DPTheory.HallRatio.logistic_lower :
∀ {X : Type} (u : X → ℝ) (s : Finset X) (c : X → Bool),
  Real.exp (-DPTheory.HallRatio.potential s c u) ≤ ∏ x ∈ s, DPTheory.HallRatio.logistic u x (c x)
```

### `DPTheory.HallRatio.hall_cover_lower` (`theorem`, L379)

```lean
theorem DPTheory.HallRatio.hall_cover_lower :
∀ {X : Type} [DecidableEq X] {C H : Set (X → Bool)} {μ : MeasureTheory.Measure ↑H} {δ : ℝ},
  DPTheory.Paper05.IsFracCover C H (1 / 4) δ μ →
    0 < δ →
      ∀ {F : Finset (Finset X)} {c : Finset X → X → Bool} {r : ℕ},
        DPTheory.HallRatio.HallWitness C r F c → ↑r ≤ 512 * -Real.log δ
```

### `DPTheory.HallRatio.hall_private_lower` (`theorem`, L401)

```lean
theorem DPTheory.HallRatio.hall_private_lower :
∀ {X : Type} [inst : DecidableEq X] [inst_1 : MeasurableSpace X] {C H : Set (X → Bool)} {n : ℕ}
  {ε : ℝ} {A : (Fin n → X × Bool) → MeasureTheory.Measure ↑H},
  DPTheory.HallRatio.Learns C H n ε A →
    ∀ {F : Finset (Finset X)} {c : Finset X → X → Bool} {r : ℕ},
      DPTheory.HallRatio.HallWitness C r F c → ↑r ≤ 512 * (↑n * ε + Real.log (4 / 3))
```

### `DPTheory.HallRatio.list_prior` (`theorem`, L420)

```lean
theorem DPTheory.HallRatio.list_prior :
∀ {X : Type} {C H : Set (X → Bool)} {K : ℕ} {ν : MeasureTheory.Measure (Fin K → ↑H)},
  DPTheory.HallRatio.ListCover C H K ν →
    ∃ μ, DPTheory.Paper05.IsFracCover C H (1 / 4) (3 / 4 / ↑K) μ
```

### `DPTheory.HallRatio.prior_list` (`theorem`, L444)

```lean
theorem DPTheory.HallRatio.prior_list :
∀ {X : Type} {C H : Set (X → Bool)} {δ : ℝ} {μ : MeasureTheory.Measure ↑H},
  DPTheory.Paper05.IsFracCover C H (1 / 4) δ μ →
    ∀ {K : ℕ},
      0 < K →
        Real.log 4 ≤ ↑K * δ →
          DPTheory.HallRatio.ListCover C H K (MeasureTheory.Measure.pi fun x => μ)
```

### `DPTheory.HallRatio.hall_list_lower` (`theorem`, L472)

```lean
theorem DPTheory.HallRatio.hall_list_lower :
∀ {X : Type} [DecidableEq X] {C H : Set (X → Bool)} {K : ℕ}
  {ν : MeasureTheory.Measure (Fin K → ↑H)},
  DPTheory.HallRatio.ListCover C H K ν →
    ∀ {F : Finset (Finset X)} {c : Finset X → X → Bool} {r : ℕ},
      DPTheory.HallRatio.HallWitness C r F c → ↑r ≤ 512 * (Real.log ↑K + Real.log (4 / 3))
```

### `DPTheory.HallRatio.private_list` (`theorem`, L483)

```lean
theorem DPTheory.HallRatio.private_list :
∀ {X : Type} [inst : DecidableEq X] [inst_1 : MeasurableSpace X] [Nonempty X] {C H : Set (X → Bool)}
  {n : ℕ} {ε : ℝ} {A : (Fin n → X × Bool) → MeasureTheory.Measure ↑H},
  DPTheory.HallRatio.Learns C H n ε A →
    ∃ ν, DPTheory.HallRatio.ListCover C H ⌈Real.log 4 / (3 / 4 * Real.exp (-(↑n * ε)))⌉₊ ν
```

### `DPTheory.HallRatio.fair_bound` (`theorem`, L505)

```lean
theorem DPTheory.HallRatio.fair_bound :
∀ {X : Type} [DecidableEq X] [inst : Fintype X] (C : Set (X → Bool)) (m d : ℕ),
  m ≤ d ∨ Fintype.card X ≤ d → DPTheory.HallRatio.Guarantee C m ((1 / 2) ^ d)
```

### `DPTheory.HallRatio.cube_CD` (`theorem`, L538)

```lean
theorem DPTheory.HallRatio.cube_CD :
∀ (d : ℕ), 0 < d → DPTheory.HallRatio.CDexact Set.univ d
```

### `DPTheory.HallRatio.disagreement_bound` (`theorem`, L555)

```lean
theorem DPTheory.HallRatio.disagreement_bound :
∀ {X : Type} [DecidableEq X] {C H : Set (X → Bool)} {μ : MeasureTheory.Measure ↑H} {δ : ℝ},
  DPTheory.Paper05.IsFracCover C H (1 / 4) δ μ →
    ∀ {c d : X → Bool}, c ∈ C → d ∈ C → ∀ (x : X), c x ≠ d x → δ ≤ 1 / 2
```

### `DPTheory.HallRatio.cd_two` (`theorem`, L575)

```lean
theorem DPTheory.HallRatio.cd_two :
DPTheory.HallRatio.CDexact Set.univ 2
```

### `DPTheory.HallRatio.cd_three` (`theorem`, L577)

```lean
theorem DPTheory.HallRatio.cd_three :
DPTheory.HallRatio.CDexact Set.univ 3
```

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

### `DPTheory.HallRatio.tag_inj` (`theorem`, L620)

```lean
theorem DPTheory.HallRatio.tag_inj :
∀ (d : ℕ), Function.Injective DPTheory.HallRatio.tag
```

### `DPTheory.HallRatio.tagged_private_lower` (`theorem`, L661)

```lean
theorem DPTheory.HallRatio.tagged_private_lower :
∀ (d : ℕ),
  0 < d →
    ∀ {n : ℕ} {ε : ℝ} {H : Set (DPTheory.HallRatio.Tagged d → Bool)}
      {A : (Fin n → DPTheory.HallRatio.Tagged d × Bool) → MeasureTheory.Measure ↑H},
      DPTheory.HallRatio.Learns (Set.range DPTheory.HallRatio.word) H n ε A →
        ↑(d + 1) ≤ 512 * (↑n * ε + Real.log (4 / 3))
```

### `DPTheory.HallRatio.tagged_list_lower` (`theorem`, L668)

```lean
theorem DPTheory.HallRatio.tagged_list_lower :
∀ (d : ℕ),
  0 < d →
    ∀ {K : ℕ} {H : Set (DPTheory.HallRatio.Tagged d → Bool)}
      {ν : MeasureTheory.Measure (Fin K → ↑H)},
      DPTheory.HallRatio.ListCover (Set.range DPTheory.HallRatio.word) H K ν →
        ↑(d + 1) ≤ 512 * (Real.log ↑K + Real.log (4 / 3))
```

### `DPTheory.HallRatio.listSize_spec` (`theorem`, L688)

```lean
theorem DPTheory.HallRatio.listSize_spec :
∀ {X : Type} {C H : Set (X → Bool)} (l : DPTheory.HallRatio.ListExists C H),
  ∃ ν, DPTheory.HallRatio.ListCover C H (DPTheory.HallRatio.listSize l) ν
```

### `DPTheory.HallRatio.samples_spec` (`theorem`, L702)

```lean
theorem DPTheory.HallRatio.samples_spec :
∀ {X : Type} [inst : DecidableEq X] {C H : Set (X → Bool)} [inst_1 : MeasurableSpace X] {ε : ℝ}
  (l : DPTheory.HallRatio.Learnable C H ε),
  ∃ A, DPTheory.HallRatio.Learns C H (DPTheory.HallRatio.samples l) ε A
```

### `DPTheory.HallRatio.allow_improper` (`theorem`, L708)

```lean
theorem DPTheory.HallRatio.allow_improper :
∀ {X : Type} [inst : DecidableEq X] {C : Set (X → Bool)} [inst_1 : MeasurableSpace X] {ε : ℝ}
  {n : ℕ} {A : (Fin n → X × Bool) → MeasureTheory.Measure ↑C},
  DPTheory.HallRatio.Learns C C n ε A → ∃ B, DPTheory.HallRatio.Learns C Set.univ n ε B
```

### `DPTheory.HallRatio.proper_dominates` (`theorem`, L723)

```lean
theorem DPTheory.HallRatio.proper_dominates :
∀ {X : Type} [inst : DecidableEq X] {C : Set (X → Bool)} [inst_1 : MeasurableSpace X] {ε : ℝ}
  (p : DPTheory.HallRatio.Learnable C C ε) (i : DPTheory.HallRatio.Learnable C Set.univ ε),
  DPTheory.HallRatio.samples i ≤ DPTheory.HallRatio.samples p
```

### `DPTheory.HallRatio.hall_PRDim` (`theorem`, L734)

```lean
theorem DPTheory.HallRatio.hall_PRDim :
∀ {X : Type} [DecidableEq X] {C H : Set (X → Bool)} (l : DPTheory.HallRatio.ListExists C H),
  DPTheory.HallRatio.HallLE C (512 * (DPTheory.HallRatio.PRDim l * Real.log 2 + Real.log (4 / 3)))
```

### `DPTheory.HallRatio.hall_samples` (`theorem`, L748)

```lean
theorem DPTheory.HallRatio.hall_samples :
∀ {X : Type} [inst : DecidableEq X] {C H : Set (X → Bool)} [inst_1 : MeasurableSpace X] {ε : ℝ}
  (l : DPTheory.HallRatio.Learnable C H ε),
  DPTheory.HallRatio.HallLE C (512 * (↑(DPTheory.HallRatio.samples l) * ε + Real.log (4 / 3)))
```

### `DPTheory.HallRatio.PRDim_samples` (`theorem`, L757)

```lean
theorem DPTheory.HallRatio.PRDim_samples :
∀ {X : Type} [inst : DecidableEq X] {C H : Set (X → Bool)} [inst_1 : MeasurableSpace X] [Nonempty X]
  {ε : ℝ} (l : DPTheory.HallRatio.Learnable C H ε) (k : DPTheory.HallRatio.ListExists C H),
  DPTheory.HallRatio.PRDim k ≤
    Real.log ↑⌈Real.log 4 / (3 / 4 * Real.exp (-(↑(DPTheory.HallRatio.samples l) * ε)))⌉₊ /
      Real.log 2
```

### `DPTheory.HallRatio.point_unique` (`theorem`, L784)

```lean
theorem DPTheory.HallRatio.point_unique :
∀ {K : Type} [inst : Field K] {l m : DPTheory.HallRatio.Triple K} {x y : K},
  x ≠ y →
    DPTheory.HallRatio.point l x = DPTheory.HallRatio.point m x →
      DPTheory.HallRatio.point l y = DPTheory.HallRatio.point m y → l = m
```

### `DPTheory.HallRatio.no_triangle` (`theorem`, L795)

```lean
theorem DPTheory.HallRatio.no_triangle :
∀ {K : Type} [inst : Field K] (l m n : DPTheory.HallRatio.Triple K) (x y z : K),
  DPTheory.HallRatio.point l x = DPTheory.HallRatio.point m x →
    DPTheory.HallRatio.point m y = DPTheory.HallRatio.point n y →
      DPTheory.HallRatio.point n z = DPTheory.HallRatio.point l z → x ≠ y → z ≠ x → l = m
```

### `DPTheory.HallRatio.endpoints` (`theorem`, L815)

```lean
theorem DPTheory.HallRatio.endpoints :
∀ {K : Type} [inst : Field K] (l : DPTheory.HallRatio.Triple K),
  DPTheory.HallRatio.point l 0 ≠ DPTheory.HallRatio.point l 1
```

### `DPTheory.HallRatio.line_identification` (`theorem`, L818)

```lean
theorem DPTheory.HallRatio.line_identification :
∀ {K : Type} [inst : Field K] [inst_1 : DecidableEq K] (l m : DPTheory.HallRatio.Triple K),
  DPTheory.Paper05.trueErr
        (DPTheory.Paper05.FinDist.twoPoint (DPTheory.HallRatio.point l 0)
          (DPTheory.HallRatio.point l 1) ⋯)
        (DPTheory.HallRatio.line l) (DPTheory.HallRatio.line m) ≤
      1 / 4 →
    m = l
```

### `DPTheory.HallRatio.lines_cover_lower` (`theorem`, L828)

```lean
theorem DPTheory.HallRatio.lines_cover_lower :
∀ {K : Type} [inst : Field K] [inst_1 : DecidableEq K] [inst_2 : Fintype K]
  {μ : MeasureTheory.Measure ↑(DPTheory.HallRatio.Lines K)} {δ : ℝ},
  DPTheory.Paper05.IsFracCover (DPTheory.HallRatio.Lines K) (DPTheory.HallRatio.Lines K) (1 / 4) δ
      μ →
    δ * ↑(Fintype.card K) ^ 3 ≤ 1
```

### `DPTheory.HallRatio.moment_proper_list` (`theorem`, L849)

```lean
theorem DPTheory.HallRatio.moment_proper_list :
∀ (q : ℕ) [inst : Fact (Nat.Prime q)] {k : ℕ}
  {ν : MeasureTheory.Measure (Fin k → ↑(DPTheory.HallRatio.Lines (ZMod q)))},
  DPTheory.HallRatio.ListCover (DPTheory.HallRatio.Lines (ZMod q))
      (DPTheory.HallRatio.Lines (ZMod q)) k ν →
    3 / 4 * ↑q ^ 3 ≤ ↑k
```

### `DPTheory.HallRatio.moment_proper_samples` (`theorem`, L858)

```lean
theorem DPTheory.HallRatio.moment_proper_samples :
∀ (q : ℕ) [inst : Fact (Nat.Prime q)] [inst_1 : MeasurableSpace (ZMod q)] {n : ℕ} {ε : ℝ}
  {A :
    (Fin n → DPTheory.HallRatio.Triple (ZMod q) × Bool) →
      MeasureTheory.Measure ↑(DPTheory.HallRatio.Lines (ZMod q))},
  DPTheory.HallRatio.Learns (DPTheory.HallRatio.Lines (ZMod q)) (DPTheory.HallRatio.Lines (ZMod q))
      n ε A →
    3 / 4 * ↑q ^ 3 ≤ Real.exp (↑n * ε)
```

### `DPTheory.HallRatio.enumeration` (`theorem`, L871)

```lean
theorem DPTheory.HallRatio.enumeration :
∀ {X I : Type} [inst : Fintype I] [Nonempty I] (f : I → X → Bool) {H : Set (X → Bool)},
  Set.range f ⊆ H → ∃ ν, DPTheory.HallRatio.ListCover (Set.range f) H (Fintype.card I) ν
```

### `DPTheory.HallRatio.finite_normalized_upper` (`theorem`, L888)

```lean
theorem DPTheory.HallRatio.finite_normalized_upper :
∀ {X : Type} [inst : DecidableEq X] [inst_1 : MeasurableSpace X] [DiscreteMeasurableSpace X]
  (C : Finset (X → Bool)),
  C.Nonempty →
    ∀ {ε : ℝ},
      0 < ε →
        ε ≤ 1 →
          ∃ n A,
            DPTheory.HallRatio.Learns (↑C) (↑C) n ε A ∧ ↑n * ε ≤ 12 * Real.log (4 * ↑C.card) + 1
```

### `DPTheory.HallRatio.moment_three_lists` (`theorem`, L917)

```lean
theorem DPTheory.HallRatio.moment_three_lists :
(∃ ν,
    DPTheory.HallRatio.ListCover (DPTheory.HallRatio.Lines (ZMod 3))
      (DPTheory.HallRatio.Lines (ZMod 3)) 27 ν) ∧
  ∀ (k : ℕ) (ν : MeasureTheory.Measure (Fin k → ↑(DPTheory.HallRatio.Lines (ZMod 3)))),
    DPTheory.HallRatio.ListCover (DPTheory.HallRatio.Lines (ZMod 3))
        (DPTheory.HallRatio.Lines (ZMod 3)) k ν →
      21 ≤ k
```

### `DPTheory.HallRatio.tagged_list_exists` (`theorem`, L931)

```lean
theorem DPTheory.HallRatio.tagged_list_exists :
∀ (d : ℕ), ∃ ν, DPTheory.HallRatio.ListCover (Set.range DPTheory.HallRatio.word) Set.univ (2 ^ d) ν
```

### `DPTheory.HallRatio.tagged_learner_exists` (`theorem`, L936)

```lean
theorem DPTheory.HallRatio.tagged_learner_exists :
∀ (d : ℕ) {ε : ℝ},
  0 < ε → DPTheory.HallRatio.Learnable (Set.range DPTheory.HallRatio.word) Set.univ ε
```

### `DPTheory.HallRatio.fresh` (`theorem`, L953)

```lean
theorem DPTheory.HallRatio.fresh :
∀ {X : Type} [DecidableEq X] {I : Type} {m : ℕ} [Infinite X] (J : Finset I) (s : I → Finset X),
  (∀ i ∈ J, (s i).card ≤ m) → ∃ t, Set.InjOn t ↑J ∧ ∀ i ∈ J, s i ⊆ t i ∧ (t i).card = m + 1
```

### `DPTheory.HallRatio.infinite_weight_removal` (`theorem`, L1011)

```lean
theorem DPTheory.HallRatio.infinite_weight_removal :
∀ {X : Type} [DecidableEq X] {m : ℕ} [Infinite X] {C : Set (X → Bool)},
  (¬∃ F d, DPTheory.HallRatio.HallWitness C (m + 1) F d) →
    DPTheory.HallRatio.Guarantee C m (Real.exp (-↑(m + 1) * Real.log 2 / 8) / 2)
```

### `DPTheory.HallRatio.normalized_floor` (`theorem`, L1076)

```lean
theorem DPTheory.HallRatio.normalized_floor :
∀ {X : Type} [inst : DecidableEq X] {C H : Set (X → Bool)} [inst_1 : MeasurableSpace X] {ε : ℝ}
  (l : DPTheory.HallRatio.Learnable C H ε),
  C.Nontrivial → Real.log (3 / 2) ≤ ↑(DPTheory.HallRatio.samples l) * ε
```

### `DPTheory.HallRatio.HallLE.mono` (`theorem`, L1087)

```lean
theorem DPTheory.HallRatio.HallLE.mono :
∀ {X : Type} {C : Set (X → Bool)} {a b : ℝ},
  DPTheory.HallRatio.HallLE C a → a ≤ b → DPTheory.HallRatio.HallLE C b
```

### `DPTheory.HallRatio.hall_le_normalized` (`theorem`, L1091)

```lean
theorem DPTheory.HallRatio.hall_le_normalized :
∀ {X : Type} [inst : DecidableEq X] {C H : Set (X → Bool)} [inst_1 : MeasurableSpace X] {ε : ℝ}
  (l : DPTheory.HallRatio.Learnable C H ε),
  C.Nontrivial → DPTheory.HallRatio.HallLE C (1024 * (↑(DPTheory.HallRatio.samples l) * ε))
```

### `DPTheory.HallRatio.hall_le_dimension` (`theorem`, L1098)

```lean
theorem DPTheory.HallRatio.hall_le_dimension :
∀ {X : Type} [DecidableEq X] {C H : Set (X → Bool)} (k : DPTheory.HallRatio.ListExists C H),
  C.Nontrivial → DPTheory.HallRatio.HallLE C (1024 * DPTheory.HallRatio.PRDim k)
```

### `DPTheory.HallRatio.dimension_le_normalized` (`theorem`, L1115)

```lean
theorem DPTheory.HallRatio.dimension_le_normalized :
∀ {X : Type} [inst : DecidableEq X] {C H : Set (X → Bool)} [inst_1 : MeasurableSpace X] [Nonempty X]
  {ε : ℝ} (l : DPTheory.HallRatio.Learnable C H ε) (k : DPTheory.HallRatio.ListExists C H),
  C.Nontrivial → DPTheory.HallRatio.PRDim k ≤ 10 * (↑(DPTheory.HallRatio.samples l) * ε)
```

### `DPTheory.HallRatio.tagged_costs` (`theorem`, L1152)

```lean
theorem DPTheory.HallRatio.tagged_costs :
∀ (d : ℕ),
  0 < d →
    ∀ {ε : ℝ},
      0 < ε →
        ε ≤ 1 →
          have C := Set.range DPTheory.HallRatio.word;
          ∃ (l : DPTheory.HallRatio.ListExists C Set.univ) (i :
            DPTheory.HallRatio.Learnable C Set.univ ε) (p : DPTheory.HallRatio.Learnable C C ε),
            ↑d + 1 ≤ 1024 * DPTheory.HallRatio.PRDim l ∧
              DPTheory.HallRatio.PRDim l ≤ 10 * (↑(DPTheory.HallRatio.samples i) * ε) ∧
                ↑d + 1 ≤ 1024 * (↑(DPTheory.HallRatio.samples i) * ε) ∧
                  DPTheory.HallRatio.samples i ≤ DPTheory.HallRatio.samples p ∧
                    ↑(DPTheory.HallRatio.samples p) * ε ≤ 12 * Real.log (4 * 2 ^ d) + 1
```

### `DPTheory.HallRatio.many_subsets` (`theorem`, L1194)

```lean
theorem DPTheory.HallRatio.many_subsets :
∀ (n k : ℕ), 8 * k ≤ n → 8 ^ k ≤ n.choose k
```

### `DPTheory.HallRatio.fresh_support` (`theorem`, L1207)

```lean
theorem DPTheory.HallRatio.fresh_support :
∀ {X : Type} [DecidableEq X] [inst : Fintype X] (m : ℕ),
  4 ≤ m →
    16 * m ≤ Fintype.card X →
      ∀ (s : Finset X),
        s.card ≤ m →
          ∀ (x : X) (F : Finset (Finset X)),
            F.card < 4 * Fintype.card X * 2 ^ (m - 2) → ∃ t ∉ F, s ⊆ t ∧ x ∈ t ∧ t.card = 2 * m
```

### `DPTheory.HallRatio.room_for_padding` (`theorem`, L1262)

```lean
theorem DPTheory.HallRatio.room_for_padding :
∀ {X : Type} [DecidableEq X] [inst : Fintype X] (k : ℕ),
  1 ≤ k →
    64 * k ≤ Fintype.card X →
      ∀ (s : Finset X),
        s.card ≤ 4 * k →
          ∀ (x : X) (F : Finset (Finset X)),
            F.card < 4 * Fintype.card X * 2 ^ k → ∃ t ∉ F, s ⊆ t ∧ x ∈ t ∧ t.card = 8 * k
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

### `DPTheory.HallRatio.finite_hall_prior` (`theorem`, L1359)

```lean
theorem DPTheory.HallRatio.finite_hall_prior :
∀ {X : Type} [inst : DecidableEq X] [inst_1 : Fintype X] {C : Set (X → Bool)} (k : ℕ),
  1 ≤ k →
    64 * k ≤ Fintype.card X →
      (¬∃ F c,
            DPTheory.HallRatio.HallWitness C (8 * k) F c ∧
              F.biUnion id = Finset.univ ∧ F.card = 4 * Fintype.card X * 2 ^ k) →
        ∃ w,
          (∀ (h : X → Bool), 0 < w h) ∧
            ∑ h, w h = 1 ∧
              ∀ c ∈ C,
                ∀ (s : Finset X),
                  s.card ≤ 4 * k →
                    (1 / 2) ^ k / 4 ≤ ∑ h, w h * if DPTheory.HallRatio.Fits c h s then 1 else 0
```

### `DPTheory.HallRatio.guarantee_of_strategy` (`theorem`, L1391)

```lean
theorem DPTheory.HallRatio.guarantee_of_strategy :
∀ {X : Type} [inst : DecidableEq X] [inst_1 : Fintype X] {C : Set (X → Bool)} {m : ℕ} {q : ℝ}
  (v : (X → Bool) → ℝ),
  (∀ (h : X → Bool), 0 < v h) →
    ∑ h, v h = 1 →
      (∀ c ∈ C,
          ∀ (s : Finset X),
            s.card ≤ m → q ≤ ∑ h, v h * if DPTheory.HallRatio.Fits c h s then 1 else 0) →
        DPTheory.HallRatio.Guarantee C m q
```

### `DPTheory.HallRatio.finite_weight_removal` (`theorem`, L1414)

```lean
theorem DPTheory.HallRatio.finite_weight_removal :
∀ {X : Type} [inst : DecidableEq X] [inst_1 : Fintype X] {C : Set (X → Bool)} (k : ℕ),
  1 ≤ k →
    64 * k ≤ Fintype.card X →
      (¬∃ F c,
            DPTheory.HallRatio.HallWitness C (8 * k) F c ∧
              F.biUnion id = Finset.univ ∧ F.card = 4 * Fintype.card X * 2 ^ k) →
        DPTheory.HallRatio.Guarantee C (4 * k) ((1 / 2) ^ k / 4)
```

### `DPTheory.HallRatio.exact_weight_removal` (`theorem`, L1423)

```lean
theorem DPTheory.HallRatio.exact_weight_removal :
∀ {X : Type} [inst : DecidableEq X] [inst_1 : Fintype X] {C : Set (X → Bool)} (m : ℕ),
  4 ≤ m →
    16 * m ≤ Fintype.card X →
      ¬DPTheory.HallRatio.Guarantee C m (Real.exp (-↑m * Real.log 2 / 2)) →
        ∃ F c,
          DPTheory.HallRatio.HallWitness C (2 * m) F c ∧
            F.biUnion id = Finset.univ ∧
              F.card = ⌈4 * ↑(Fintype.card X) * Real.exp (↑m * Real.log 2 / 2)⌉₊
```

### `DPTheory.HallRatio.shrink_bad` (`theorem`, L1464)

```lean
theorem DPTheory.HallRatio.shrink_bad :
∀ {X : Type} [inst : DecidableEq X] [inst_1 : Fintype X] (c : X → Bool)
  (D : DPTheory.Paper05.FinDist X) (w : (X → Bool) → ℝ),
  (∀ (h : X → Bool), 0 ≤ w h) →
    ∑ h, w h = 1 →
      ∀ (m : ℕ),
        ∃ s,
          s.card ≤ m ∧
            (∑ h, w h * if DPTheory.HallRatio.Fits c h s then 1 else 0) ≤
              (∑ h, if DPTheory.Paper05.trueErr D c h ≤ 1 / 4 then w h else 0) + (3 / 4) ^ m
```

### `DPTheory.HallRatio.finite_hall_cover` (`theorem`, L1522)

```lean
theorem DPTheory.HallRatio.finite_hall_cover :
∀ {X : Type} [inst : DecidableEq X] [inst_1 : Fintype X] {C : Set (X → Bool)} (k : ℕ),
  6 ≤ k →
    64 * k ≤ Fintype.card X →
      (¬∃ F c,
            DPTheory.HallRatio.HallWitness C (8 * k) F c ∧
              F.biUnion id = Finset.univ ∧ F.card = 4 * Fintype.card X * 2 ^ k) →
        ∃ μ, DPTheory.Paper05.IsFracCover C Set.univ (1 / 4) ((1 / 2) ^ k / 8) μ
```

### `DPTheory.HallRatio.finite_hall_lists` (`theorem`, L1560)

```lean
theorem DPTheory.HallRatio.finite_hall_lists :
∀ {X : Type} [inst : DecidableEq X] [inst_1 : Fintype X] {C : Set (X → Bool)} (k : ℕ),
  6 ≤ k →
    (¬∃ F c,
          DPTheory.HallRatio.HallWitness C (8 * k) F c ∧
            F.biUnion id = Finset.univ ∧ F.card = 4 * Fintype.card X * 2 ^ k) →
      ∃ K ≤ 2 ^ (64 * k), ∃ ν, DPTheory.HallRatio.ListCover C Set.univ K ν
```

### `DPTheory.HallRatio.finite_dimension_le_hall` (`theorem`, L1581)

```lean
theorem DPTheory.HallRatio.finite_dimension_le_hall :
∀ {X : Type} [DecidableEq X] [Fintype X] {C : Set (X → Bool)},
  C.Nontrivial →
    ∀ {B : ℝ},
      DPTheory.HallRatio.HallLE C B →
        ∃ (l : DPTheory.HallRatio.ListExists C Set.univ), DPTheory.HallRatio.PRDim l ≤ 384 * B
```

### `DPTheory.HallRatio.packingConstant_pos` (`theorem`, L1612)

```lean
theorem DPTheory.HallRatio.packingConstant_pos :
0 < DPTheory.HallRatio.packingConstant
```

### `DPTheory.HallRatio.mixed_packing` (`theorem`, L1620)

```lean
theorem DPTheory.HallRatio.mixed_packing :
∀ {X : Type} [DecidableEq X] (C : Finset (X → Bool)),
  (↑C).Nontrivial →
    ∀ {H : Set (X → Bool)} {δ η : ℝ} {μ : MeasureTheory.Measure ↑H} {ν : MeasureTheory.Measure ↑↑C},
      DPTheory.Paper05.IsFracCover (↑C) H (1 / 4) δ μ →
        DPTheory.Paper05.IsFracCover (↑C) (↑C) (1 / 4) η ν →
          0 < δ →
            0 < η →
              Real.log ↑C.card ≤ DPTheory.HallRatio.packingConstant * (1 / δ) ^ 2 * Real.log (1 / η)
```

### `DPTheory.HallRatio.cost_packing` (`theorem`, L1670)

```lean
theorem DPTheory.HallRatio.cost_packing :
∀ {X : Type} [DecidableEq X] (C : Finset (X → Bool)),
  (↑C).Nontrivial →
    ∀ {H : Set (X → Bool)} {δ η I P : ℝ} {μ : MeasureTheory.Measure ↑H}
      {ν : MeasureTheory.Measure ↑↑C},
      DPTheory.Paper05.IsFracCover (↑C) H (1 / 4) δ μ →
        DPTheory.Paper05.IsFracCover (↑C) (↑C) (1 / 4) η ν →
          0 < δ →
            0 < η →
              Real.log (1 / δ) ≤ 2 * I →
                Real.log (1 / η) ≤ 2 * P →
                  1 + max 0 (Real.log (Real.log ↑C.card / P)) ≤
                    (8 + 8 * DPTheory.HallRatio.packingConstant) * I
```

### `DPTheory.HallRatio.list_cost` (`theorem`, L1697)

```lean
theorem DPTheory.HallRatio.list_cost :
∀ {X : Type} [DecidableEq X] {C H : Set (X → Bool)},
  C.Nontrivial →
    ∀ (l : DPTheory.HallRatio.ListExists C H),
      ∃ δ μ,
        DPTheory.Paper05.IsFracCover C H (1 / 4) δ μ ∧
          0 < δ ∧ Real.log (1 / δ) ≤ 2 * DPTheory.HallRatio.PRDim l
```

### `DPTheory.HallRatio.sample_cost` (`theorem`, L1712)

```lean
theorem DPTheory.HallRatio.sample_cost :
∀ {X : Type} [inst : DecidableEq X] [inst_1 : MeasurableSpace X] {C H : Set (X → Bool)},
  C.Nontrivial →
    ∀ {ε : ℝ} (l : DPTheory.HallRatio.Learnable C H ε),
      ∃ δ μ,
        DPTheory.Paper05.IsFracCover C H (1 / 4) δ μ ∧
          0 < δ ∧ Real.log (1 / δ) ≤ 2 * (↑(DPTheory.HallRatio.samples l) * ε)
```

### `DPTheory.HallRatio.necessary_sample_tradeoff` (`theorem`, L1726)

```lean
theorem DPTheory.HallRatio.necessary_sample_tradeoff :
∀ {X : Type} [inst : DecidableEq X] [inst_1 : MeasurableSpace X] [DiscreteMeasurableSpace X]
  (C : Finset (X → Bool)),
  (↑C).Nontrivial →
    ∀ {ε : ℝ},
      0 < ε →
        ε ≤ 1 →
          ∀ (i : DPTheory.HallRatio.Learnable (↑C) Set.univ ε)
            (p : DPTheory.HallRatio.Learnable (↑C) (↑C) ε),
            ↑(DPTheory.HallRatio.samples i) * ε ≤ ↑(DPTheory.HallRatio.samples p) * ε ∧
              ↑(DPTheory.HallRatio.samples p) * ε ≤ 12 * Real.log (4 * ↑C.card) + 1 ∧
                1 + max 0 (Real.log (Real.log ↑C.card / (↑(DPTheory.HallRatio.samples p) * ε))) ≤
                  (8 + 8 * DPTheory.HallRatio.packingConstant) *
                    (↑(DPTheory.HallRatio.samples i) * ε)
```

### `DPTheory.HallRatio.allow_improper_list` (`theorem`, L1744)

```lean
theorem DPTheory.HallRatio.allow_improper_list :
∀ {X : Type} {C : Set (X → Bool)} {K : ℕ} {ν : MeasureTheory.Measure (Fin K → ↑C)},
  DPTheory.HallRatio.ListCover C C K ν → ∃ ν', DPTheory.HallRatio.ListCover C Set.univ K ν'
```

### `DPTheory.HallRatio.necessary_list_tradeoff` (`theorem`, L1760)

```lean
theorem DPTheory.HallRatio.necessary_list_tradeoff :
∀ {X : Type} [DecidableEq X] (C : Finset (X → Bool)),
  (↑C).Nontrivial →
    ∀ (i : DPTheory.HallRatio.ListExists (↑C) Set.univ) (p : DPTheory.HallRatio.ListExists ↑C ↑C),
      DPTheory.HallRatio.PRDim i ≤ DPTheory.HallRatio.PRDim p ∧
        DPTheory.HallRatio.PRDim p ≤ Real.log ↑C.card / Real.log 2 ∧
          1 + max 0 (Real.log (Real.log ↑C.card / DPTheory.HallRatio.PRDim p)) ≤
            (8 + 8 * DPTheory.HallRatio.packingConstant) * DPTheory.HallRatio.PRDim i
```

### `DPTheory.HallRatio.island_product` (`theorem`, L1794)

```lean
theorem DPTheory.HallRatio.island_product :
∀ {X : Type} [inst : DecidableEq X] (A s : Finset X) (q : ℝ),
  0 ≤ q →
    q ≤ 1 / 2 →
      ∀ c ∈ DPTheory.HallRatio.island A,
        have a := (s ∩ A).card;
        have b := (s \ A).card;
        have u := ∏ x ∈ s, DPTheory.HallRatio.bias A (1 / 2) q x (c x);
        have v := ∏ x ∈ s, DPTheory.HallRatio.bias A 0 q x (c x);
        (1 / 2) ^ a * (1 - q) ^ b ≤ u ∧ 0 ≤ v ∨
          0 < b ∧ (1 / 2) ^ a * (q * (1 - q) ^ (b - 1)) ≤ u ∧ q * (1 - q) ^ (b - 1) ≤ v
```

### `DPTheory.HallRatio.mixture_guarantee` (`theorem`, L1853)

```lean
theorem DPTheory.HallRatio.mixture_guarantee :
∀ {X : Type} [inst : DecidableEq X] [inst_1 : Fintype X] (A : Finset X) {m : ℕ} {q t : ℝ},
  0 ≤ q →
    q ≤ 1 / 2 →
      (∀ c ∈ DPTheory.HallRatio.island A,
          ∀ (s : Finset X),
            s.card = m →
              t ≤
                17 / 25 * ∏ x ∈ s, DPTheory.HallRatio.bias A (1 / 2) q x (c x) +
                  8 / 25 * ∏ x ∈ s, DPTheory.HallRatio.bias A 0 q x (c x)) →
        m ≤ Fintype.card X → DPTheory.HallRatio.Guarantee (DPTheory.HallRatio.island A) m t
```

### `DPTheory.HallRatio.point_mixture_gain` (`theorem`, L1906)

```lean
theorem DPTheory.HallRatio.point_mixture_gain :
∀ (a b : ℕ),
  a ≤ 3 →
    0 < b →
      4 ≤ a + b →
        101 / 100 * (1 / 2) ^ (a + b) ≤
          17 / 25 * ((1 / 2) ^ a * (1 / 4 * (3 / 4) ^ (b - 1))) +
            8 / 25 * (1 / 4 * (3 / 4) ^ (b - 1))
```

### `DPTheory.HallRatio.island_strict` (`theorem`, L1918)

```lean
theorem DPTheory.HallRatio.island_strict :
∀ {X : Type} [inst : DecidableEq X] [Fintype X] (A : Finset X),
  A.card ≤ 3 → ∀ (m : ℕ), 4 ≤ m → ¬DPTheory.HallRatio.Saturates (DPTheory.HallRatio.island A) m
```

### `DPTheory.HallRatio.island_cd_three` (`theorem`, L1947)

```lean
theorem DPTheory.HallRatio.island_cd_three :
∀ {X : Type} [inst : DecidableEq X] [Fintype X] (A : Finset X),
  A.card = 3 → DPTheory.HallRatio.CDexact (DPTheory.HallRatio.island A) 3
```

### `DPTheory.HallRatio.sparse_hall` (`theorem`, L1963)

```lean
theorem DPTheory.HallRatio.sparse_hall :
∀ {X : Type} {C : Set (X → Bool)} (d : ℕ),
  (∀ c ∈ C, ∀ (s : Finset X), {x ∈ s | c x = true}.card ≤ d) →
    DPTheory.HallRatio.HallLE C (1 + 256 * ↑d)
```

### `DPTheory.HallRatio.island_proper_floor` (`theorem`, L2004)

```lean
theorem DPTheory.HallRatio.island_proper_floor :
∀ {X : Type} [inst : DecidableEq X] (A T : Finset X),
  Disjoint A T →
    ∀ {δ : ℝ} {μ : MeasureTheory.Measure ↑(DPTheory.HallRatio.island A)},
      DPTheory.Paper05.IsFracCover (DPTheory.HallRatio.island A) (DPTheory.HallRatio.island A)
          (1 / 4) δ μ →
        δ * ↑T.card ≤ 1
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

### `DPTheory.HallRatio.gibbs_partition` (`theorem`, L2094)

```lean
theorem DPTheory.HallRatio.gibbs_partition :
∀ {X : Type} [inst : DecidableEq X] [inst_1 : Fintype X] {n m : ℕ},
  0 < ↑n →
    ∀ {r δ : ℝ},
      ↑n * r = ↑m →
        ∀ (w : (X → Bool) → ℝ),
          (∀ (h : X → Bool), 0 < w h) →
            ∀ (c : X → Bool),
              (∀ (s : Finset X),
                  s.card ≤ m → δ ≤ ∑ h, w h * if DPTheory.HallRatio.Fits c h s then 1 else 0) →
                ∀ (x : Fin n → X),
                  δ ≤
                    ∑ h,
                      w h *
                        Real.exp (-r * ↑(DPTheory.Paper05.empErrCount (fun i => (x i, c (x i))) h))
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

### `DPTheory.HallRatio.fixed_hall_private` (`theorem`, L2354)

```lean
theorem DPTheory.HallRatio.fixed_hall_private :
∀ {X : Type} [inst : DecidableEq X] [inst_1 : Fintype X] [inst_2 : MeasurableSpace X]
  [DiscreteMeasurableSpace X] {C : Set (X → Bool)} (k : ℕ),
  16 ≤ k →
    64 * k ≤ Fintype.card X →
      (¬∃ F c,
            DPTheory.HallRatio.HallWitness C (8 * k) F c ∧
              F.biUnion id = Finset.univ ∧ F.card = 4 * Fintype.card X * 2 ^ k) →
        ∀ {ε : ℝ},
          0 < ε →
            ε ≤ 1 →
              have n := ⌈64 * ↑k / ε⌉₊;
              ∃ A, DPTheory.HallRatio.Learns C Set.univ n ε A ∧ ↑n * ε ≤ 800 * ↑k
```

### `DPTheory.HallRatio.finite_hall_private` (`theorem`, L2391)

```lean
theorem DPTheory.HallRatio.finite_hall_private :
∀ {X : Type} [inst : DecidableEq X] [inst_1 : Fintype X] [inst_2 : MeasurableSpace X]
  [DiscreteMeasurableSpace X] {C : Set (X → Bool)} (k : ℕ),
  16 ≤ k →
    (¬∃ F c,
          DPTheory.HallRatio.HallWitness C (8 * k) F c ∧
            F.biUnion id = Finset.univ ∧ F.card = 4 * Fintype.card X * 2 ^ k) →
      ∀ {ε : ℝ},
        0 < ε → ε ≤ 1 → ∃ n A, DPTheory.HallRatio.Learns C Set.univ n ε A ∧ ↑n * ε ≤ 800 * ↑k
```

### `DPTheory.HallRatio.finite_normalized_le_hall` (`theorem`, L2411)

```lean
theorem DPTheory.HallRatio.finite_normalized_le_hall :
∀ {X : Type} [inst : DecidableEq X] [Fintype X] [inst_2 : MeasurableSpace X]
  [DiscreteMeasurableSpace X] {C : Set (X → Bool)},
  C.Nontrivial →
    ∀ {B ε : ℝ},
      DPTheory.HallRatio.HallLE C B →
        0 < ε →
          ε ≤ 1 →
            ∃ (l : DPTheory.HallRatio.Learnable C Set.univ ε),
              ↑(DPTheory.HallRatio.samples l) * ε ≤ 12800 * B
```

### `DPTheory.HallRatio.finite_hall_equivalence` (`theorem`, L2431)

```lean
theorem DPTheory.HallRatio.finite_hall_equivalence :
∀ {X : Type} [inst : DecidableEq X] [Fintype X] [inst_2 : MeasurableSpace X]
  [DiscreteMeasurableSpace X] {C : Set (X → Bool)},
  C.Nontrivial →
    ∀ {B ε : ℝ},
      DPTheory.HallRatio.HallLE C B →
        0 < ε →
          ε ≤ 1 →
            ∃ (l : DPTheory.HallRatio.ListExists C Set.univ) (i :
              DPTheory.HallRatio.Learnable C Set.univ ε),
              DPTheory.HallRatio.PRDim l ≤ 384 * B ∧
                ↑(DPTheory.HallRatio.samples i) * ε ≤ 12800 * B ∧
                  DPTheory.HallRatio.HallLE C (1024 * DPTheory.HallRatio.PRDim l) ∧
                    DPTheory.HallRatio.HallLE C (1024 * (↑(DPTheory.HallRatio.samples i) * ε))
```

### `DPTheory.HallRatio.cd_two_collapse` (`theorem`, L2445)

```lean
theorem DPTheory.HallRatio.cd_two_collapse :
∀ {ε : ℝ},
  0 < ε →
    ε ≤ 1 →
      have C := Set.univ;
      DPTheory.HallRatio.CDexact C 2 ∧
        DPTheory.HallRatio.HallLE C 2 ∧
          ∃ (l : DPTheory.HallRatio.ListExists C Set.univ) (i :
            DPTheory.HallRatio.Learnable C Set.univ ε),
            DPTheory.HallRatio.PRDim l ≤ 2 ∧
              ↑(DPTheory.HallRatio.samples i) * ε ≤ 12 * Real.log 16 + 1 ∧
                DPTheory.HallRatio.HallLE C (1024 * DPTheory.HallRatio.PRDim l) ∧
                  DPTheory.HallRatio.HallLE C (1024 * (↑(DPTheory.HallRatio.samples i) * ε))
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

### `DPTheory.HallRatio.weighted_hit` (`theorem`, L2526)

```lean
theorem DPTheory.HallRatio.weighted_hit :
∀ {Y I : Type} [inst : MeasurableSpace Y] [Nonempty Y] [Fintype Y] [inst_3 : Fintype I]
  (μ : MeasureTheory.Measure Y) [MeasureTheory.IsProbabilityMeasure μ] (E : I → Set Y),
  (∀ (i : I), MeasurableSet (E i)) →
    ∀ {δ : ℝ},
      (∀ (i : I), ENNReal.ofReal δ ≤ μ (E i)) →
        ∀ (w : I → ℝ),
          (∀ (i : I), 0 ≤ w i) → ∃ y, δ * ∑ i, w i ≤ ∑ i, (E i).indicator (fun x => w i) y
```

### `DPTheory.HallRatio.decoder_pool` (`theorem`, L2550)

```lean
theorem DPTheory.HallRatio.decoder_pool :
∀ {X : Type} [Fintype X] {C : Set (X → Bool)} [inst : Fintype ↑C] {K : ℕ}
  {ν : MeasureTheory.Measure (Fin K → ↑Set.univ)},
  DPTheory.HallRatio.ListCover C Set.univ K ν →
    ∀ (D : ↑C → DPTheory.Paper05.FinDist X) (w : ↑C → ℝ),
      (∀ (c : ↑C), 0 ≤ w c) →
        ∀ (t : ℕ),
          ∃ L,
            (∑ c,
                if ∀ (j : Fin (t * K)), ¬DPTheory.Paper05.trueErr (D c) (↑c) (L j) ≤ 1 / 4 then w c
                else 0) ≤
              (1 / 4) ^ t * ∑ c, w c
```

### `DPTheory.HallRatio.weighted_protocol` (`theorem`, L2595)

```lean
theorem DPTheory.HallRatio.weighted_protocol :
∀ {X : Type} [inst : Fintype X] [Nonempty X] {C : Set (X → Bool)} [inst_2 : Fintype ↑C] {K b : ℕ}
  {ν : MeasureTheory.Measure (Fin K → ↑Set.univ)},
  DPTheory.HallRatio.ListCover C Set.univ K ν →
    3 * K ≤ 2 ^ b →
      ∀ (w : ↑C → X → ℝ),
        (∀ (c : ↑C) (x : X), 0 < w c x) →
          ∃ E L, (∑ c, ∑ x, w c x * if L (E c) x ≠ ↑c x then 1 else 0) ≤ 17 / 64 * ∑ c, ∑ x, w c x
```

### `DPTheory.HallRatio.list_one_way` (`theorem`, L2637)

```lean
theorem DPTheory.HallRatio.list_one_way :
∀ {X : Type} [Fintype X] [Nonempty X] {C : Set (X → Bool)} [Fintype ↑C] {K b : ℕ}
  {ν : MeasureTheory.Measure (Fin K → ↑Set.univ)},
  DPTheory.HallRatio.ListCover C Set.univ K ν → 3 * K ≤ 2 ^ b → DPTheory.HallRatio.OneWay C b
```

### `DPTheory.HallRatio.seed_prob` (`theorem`, L2704)

```lean
theorem DPTheory.HallRatio.seed_prob :
∀ (n : ℕ), 0 < n → MeasureTheory.IsProbabilityMeasure (DPTheory.HallRatio.uniformSeed n)
```

### `DPTheory.HallRatio.seed_bound` (`theorem`, L2712)

```lean
theorem DPTheory.HallRatio.seed_bound :
∀ {n : ℕ},
  0 < n →
    ∀ (p : Fin n → Prop) [inst : DecidablePred p],
      (∑ j, if p j then 1 else 0) ≤ ↑n / 3 →
        (DPTheory.HallRatio.uniformSeed n) {j | p j} ≤ ENNReal.ofReal (1 / 3)
```

### `DPTheory.HallRatio.finite_seed_coin` (`theorem`, L2725)

```lean
theorem DPTheory.HallRatio.finite_seed_coin :
∀ {X : Type} {C : Set (X → Bool)} {b : ℕ},
  DPTheory.HallRatio.OneWay C b → DPTheory.HallRatio.PublicCoin C b
```

### `DPTheory.HallRatio.public_coin_hall` (`theorem`, L2731)

```lean
theorem DPTheory.HallRatio.public_coin_hall :
∀ {X : Type} {C : Set (X → Bool)} {b : ℕ},
  DPTheory.HallRatio.PublicCoin C b → DPTheory.HallRatio.HallLE C (2048 * ↑b)
```

### `DPTheory.HallRatio.one_way_hall` (`theorem`, L2869)

```lean
theorem DPTheory.HallRatio.one_way_hall :
∀ {X : Type} {C : Set (X → Bool)} {b : ℕ},
  DPTheory.HallRatio.OneWay C b → DPTheory.HallRatio.HallLE C (2048 * ↑b)
```

### `DPTheory.HallRatio.finite_hall_communication` (`theorem`, L2873)

```lean
theorem DPTheory.HallRatio.finite_hall_communication :
∀ {X : Type} [Fintype X] [Nonempty X] {C : Set (X → Bool)},
  C.Nontrivial →
    ∀ {B : ℝ},
      DPTheory.HallRatio.HallLE C B →
        ∃ b, DPTheory.HallRatio.OneWay C b ∧ ↑b ≤ 386 * B ∧ DPTheory.HallRatio.HallLE C (2048 * ↑b)
```

### `DPTheory.HallRatio.cube_two_communication` (`theorem`, L2889)

```lean
theorem DPTheory.HallRatio.cube_two_communication :
∃ b,
  DPTheory.HallRatio.OneWay Set.univ b ∧ ↑b ≤ 772 ∧ DPTheory.HallRatio.HallLE Set.univ (2048 * ↑b)
```

### `DPTheory.HallRatio.Batch.add` (`theorem`, L2914)

```lean
theorem DPTheory.HallRatio.Batch.add :
∀ {X : Type} {C : Set (X → Bool)} {a b : ℝ} {f g : (X → Bool) → ℝ},
  DPTheory.HallRatio.Batch C a f →
    DPTheory.HallRatio.Batch C b g → DPTheory.HallRatio.Batch C (a + b) fun h => f h + g h
```

### `DPTheory.HallRatio.Batch.total` (`theorem`, L2927)

```lean
theorem DPTheory.HallRatio.Batch.total :
∀ {X : Type} {C : Set (X → Bool)} {a : ℝ} {I : Type} [inst : Fintype I] (v : I → (X → Bool) → ℝ),
  (∀ (i : I), DPTheory.HallRatio.Batch C a (v i)) →
    DPTheory.HallRatio.Batch C (↑(Fintype.card I) * a) fun h => ∑ i, v i h
```

### `DPTheory.HallRatio.Batch.test` (`theorem`, L2940)

```lean
theorem DPTheory.HallRatio.Batch.test :
∀ {X : Type} [DecidableEq X] {C : Set (X → Bool)} (x y z : X),
  ∀ c ∈ C, DPTheory.HallRatio.Batch C 1 fun h => if h x = c x ∧ h y = c y ∧ h z = c z then 1 else 0
```

### `DPTheory.HallRatio.shift_center` (`theorem`, L2953)

```lean
theorem DPTheory.HallRatio.shift_center :
∀ {K : Type} [inst : Field K] (x t : K) (l : DPTheory.HallRatio.Triple K),
  DPTheory.HallRatio.point (DPTheory.HallRatio.shift x t l) x = DPTheory.HallRatio.point l x
```

### `DPTheory.HallRatio.shift_inverse` (`theorem`, L2957)

```lean
theorem DPTheory.HallRatio.shift_inverse :
∀ {K : Type} [inst : Field K] (x t : K) (l : DPTheory.HallRatio.Triple K),
  DPTheory.HallRatio.shift x (-t) (DPTheory.HallRatio.shift x t l) = l
```

### `DPTheory.HallRatio.off_center` (`theorem`, L2961)

```lean
theorem DPTheory.HallRatio.off_center :
∀ {K : Type} [inst : Field K] [inst_1 : DecidableEq K] (x y t u : K)
  (l : DPTheory.HallRatio.Triple K),
  x ≠ y →
    t ≠ u →
      DPTheory.HallRatio.line (DPTheory.HallRatio.shift x t l)
          (DPTheory.HallRatio.point (DPTheory.HallRatio.shift x u l) y) =
        false
```

### `DPTheory.HallRatio.path_batch` (`theorem`, L2972)

```lean
theorem DPTheory.HallRatio.path_batch :
∀ {K : Type} [inst : Field K] [inst_1 : DecidableEq K] (x y t : K),
  x ≠ y →
    t ≠ 0 →
      t ≠ 1 →
        ∀ (l : DPTheory.HallRatio.Triple K),
          DPTheory.HallRatio.Batch (DPTheory.HallRatio.Lines K) 4 fun h =>
            DPTheory.HallRatio.transition h x y l +
              DPTheory.HallRatio.transition h x y (DPTheory.HallRatio.shift x 1 l)
```

### `DPTheory.HallRatio.path_total` (`theorem`, L2997)

```lean
theorem DPTheory.HallRatio.path_total :
∀ {K : Type} [inst : Field K] [inst_1 : DecidableEq K] [inst_2 : Fintype K] (x y t : K),
  x ≠ y →
    t ≠ 0 →
      t ≠ 1 →
        DPTheory.HallRatio.Batch (DPTheory.HallRatio.Lines K)
          (↑(Fintype.card (DPTheory.HallRatio.Triple K)) * 4) fun h =>
          2 * ∑ l, DPTheory.HallRatio.transition h x y l
```

### `DPTheory.HallRatio.mono_batch` (`theorem`, L3013)

```lean
theorem DPTheory.HallRatio.mono_batch :
∀ {K : Type} [inst : Field K] [inst_1 : DecidableEq K] (x y z : K)
  (l : DPTheory.HallRatio.Triple K),
  DPTheory.HallRatio.Batch (DPTheory.HallRatio.Lines K) 2 (DPTheory.HallRatio.monoScore x y z l)
```

### `DPTheory.HallRatio.moment_saturates_three` (`theorem`, L3023)

```lean
theorem DPTheory.HallRatio.moment_saturates_three :
∀ {K : Type} [inst : Field K] [inst_1 : DecidableEq K] [Fintype K] (t : K),
  t ≠ 0 → t ≠ 1 → DPTheory.HallRatio.Saturates (DPTheory.HallRatio.Lines K) 3
```

### `DPTheory.HallRatio.prime_moment_saturation` (`theorem`, L3045)

```lean
theorem DPTheory.HallRatio.prime_moment_saturation :
∀ (q : ℕ) [inst : Fact (Nat.Prime q)],
  3 ≤ q → DPTheory.HallRatio.Saturates (DPTheory.HallRatio.Lines (ZMod q)) 3
```

### `DPTheory.HallRatio.SignedLaw.sub` (`theorem`, L3069)

```lean
theorem DPTheory.HallRatio.SignedLaw.sub :
∀ {X : Type} [inst : DecidableEq X] [inst_1 : Fintype X] {f g : Finset X → (X → Bool) → ℝ},
  DPTheory.HallRatio.SignedLaw f →
    DPTheory.HallRatio.SignedLaw g → DPTheory.HallRatio.SignedLaw fun s c => f s c - g s c
```

### `DPTheory.HallRatio.SignedLaw.scale` (`theorem`, L3075)

```lean
theorem DPTheory.HallRatio.SignedLaw.scale :
∀ {X : Type} [inst : DecidableEq X] [inst_1 : Fintype X] {f : Finset X → (X → Bool) → ℝ},
  DPTheory.HallRatio.SignedLaw f → ∀ (r : ℝ), DPTheory.HallRatio.SignedLaw fun s c => r * f s c
```

### `DPTheory.HallRatio.SignedLaw.total` (`theorem`, L3081)

```lean
theorem DPTheory.HallRatio.SignedLaw.total :
∀ {X : Type} [inst : DecidableEq X] [inst_1 : Fintype X] {I : Type} (J : Finset I)
  (v : I → Finset X → (X → Bool) → ℝ),
  (∀ (i : I), DPTheory.HallRatio.SignedLaw (v i)) →
    DPTheory.HallRatio.SignedLaw fun s c => ∑ i ∈ J, v i s c
```

### `DPTheory.HallRatio.product_law` (`theorem`, L3089)

```lean
theorem DPTheory.HallRatio.product_law :
∀ {X : Type} [inst : DecidableEq X] [inst_1 : Fintype X] (p : X → Bool → ℝ),
  (∀ (x : X), p x true + p x false = 2) → DPTheory.HallRatio.SignedLaw fun s c => ∏ x ∈ s, p x (c x)
```

### `DPTheory.HallRatio.flat_law` (`theorem`, L3097)

```lean
theorem DPTheory.HallRatio.flat_law :
∀ {X : Type} [inst : DecidableEq X] [inst_1 : Fintype X],
  DPTheory.HallRatio.SignedLaw fun x x_1 => 1
```

### `DPTheory.HallRatio.strict_of_signed` (`theorem`, L3100)

```lean
theorem DPTheory.HallRatio.strict_of_signed :
∀ {X : Type} [inst : DecidableEq X] [inst_1 : Fintype X] {f : Finset X → (X → Bool) → ℝ}
  {C : Set (X → Bool)} {m : ℕ},
  m ≤ Fintype.card X →
    DPTheory.HallRatio.SignedLaw f →
      (∀ (c : X → Bool), f ∅ c = 0) →
        ∀ {d : ℝ},
          0 < d →
            (∀ c ∈ C, ∀ (s : Finset X), s.card = m → d ≤ f s c) → ¬DPTheory.HallRatio.Saturates C m
```

### `DPTheory.HallRatio.split_size` (`theorem`, L3163)

```lean
theorem DPTheory.HallRatio.split_size :
∀ {X : Type} (s : Finset X) (c : X → Bool),
  (DPTheory.HallRatio.positivePart s c).card + (DPTheory.HallRatio.negativePart s c).card = s.card
```

### `DPTheory.HallRatio.forced_law` (`theorem`, L3172)

```lean
theorem DPTheory.HallRatio.forced_law :
∀ {X : Type} [inst : DecidableEq X] [inst_1 : Fintype X] (L : Finset X),
  DPTheory.HallRatio.SignedLaw fun s c =>
    if (L ∩ DPTheory.HallRatio.negativePart s c).card = 0 then
      2 ^ (L ∩ DPTheory.HallRatio.positivePart s c).card
    else 0
```

### `DPTheory.HallRatio.gain_law` (`theorem`, L3199)

```lean
theorem DPTheory.HallRatio.gain_law :
∀ {X : Type} [inst : DecidableEq X] [inst_1 : Fintype X] (L : Finset X),
  DPTheory.HallRatio.SignedLaw (DPTheory.HallRatio.lineGain L)
```

### `DPTheory.HallRatio.tilt_law` (`theorem`, L3216)

```lean
theorem DPTheory.HallRatio.tilt_law :
∀ {X : Type} [inst : DecidableEq X] [inst_1 : Fintype X],
  DPTheory.HallRatio.SignedLaw fun s c =>
    2 ^ (DPTheory.HallRatio.positivePart s c).card * (2 / 3) ^ s.card
```

### `DPTheory.HallRatio.perturbation_law` (`theorem`, L3231)

```lean
theorem DPTheory.HallRatio.perturbation_law :
∀ {X : Type} [inst : DecidableEq X] [inst_1 : Fintype X] {I : Type} [inst_2 : Fintype I]
  (L : I → Finset X) (m : ℕ), DPTheory.HallRatio.SignedLaw (DPTheory.HallRatio.perturbation L m)
```

### `DPTheory.HallRatio.gain_bound` (`theorem`, L3238)

```lean
theorem DPTheory.HallRatio.gain_bound :
∀ {X : Type} [inst : DecidableEq X] (L s : Finset X) (c : X → Bool),
  (L ∩ DPTheory.HallRatio.positivePart s c).card ≤ 1 →
    (if
          (L ∩ DPTheory.HallRatio.positivePart s c).Nonempty ∧
            (L ∩ DPTheory.HallRatio.negativePart s c).Nonempty then
        -1
      else 0) ≤
      DPTheory.HallRatio.lineGain L s c
```

### `DPTheory.HallRatio.perturbation_lower` (`theorem`, L3254)

```lean
theorem DPTheory.HallRatio.perturbation_lower :
∀ {X : Type} [inst : DecidableEq X] {I : Type} [inst_1 : Fintype I] (L : I → Finset X) (m : ℕ)
  (s : Finset X),
  s.card = m →
    ∀ (c : X → Bool) (l : I),
      (∀ (x : X), x ∈ L l ↔ c x = true) →
        (∀ (i : I), i ≠ l → (L i ∩ DPTheory.HallRatio.positivePart s c).card ≤ 1) →
          (∀ (i j : I),
              (L i ∩ DPTheory.HallRatio.positivePart s c).Nonempty →
                (L j ∩ DPTheory.HallRatio.positivePart s c).Nonempty →
                  ∀ x ∈ DPTheory.HallRatio.negativePart s c, x ∈ L i → x ∈ L j → i = j) →
            (3 / 2) ^ m - 1 - ↑m ≤ DPTheory.HallRatio.perturbation L m s c
```

### `DPTheory.HallRatio.mem_supportLine` (`theorem`, L3303)

```lean
theorem DPTheory.HallRatio.mem_supportLine :
∀ {K : Type} [inst : Field K] [inst_1 : DecidableEq K] [inst_2 : Fintype K]
  (l p : DPTheory.HallRatio.Triple K),
  p ∈ DPTheory.HallRatio.supportLine l ↔ DPTheory.HallRatio.point l p.1 = p
```

### `DPTheory.HallRatio.meet_unique` (`theorem`, L3307)

```lean
theorem DPTheory.HallRatio.meet_unique :
∀ {K : Type} [inst : Field K] {l i : DPTheory.HallRatio.Triple K},
  i ≠ l →
    ∀ {x y : DPTheory.HallRatio.Triple K},
      DPTheory.HallRatio.point l x.1 = x →
        DPTheory.HallRatio.point i x.1 = x →
          DPTheory.HallRatio.point l y.1 = y → DPTheory.HallRatio.point i y.1 = y → x = y
```

### `DPTheory.HallRatio.moment_perturbation` (`theorem`, L3314)

```lean
theorem DPTheory.HallRatio.moment_perturbation :
∀ {K : Type} [inst : Field K] [inst_1 : DecidableEq K] [inst_2 : Fintype K] (m : ℕ)
  (s : Finset (DPTheory.HallRatio.Triple K)),
  s.card = m →
    ∀ (l : DPTheory.HallRatio.Triple K),
      (3 / 2) ^ m - 1 - ↑m ≤
        DPTheory.HallRatio.perturbation DPTheory.HallRatio.supportLine m s
          (DPTheory.HallRatio.line l)
```

### `DPTheory.HallRatio.moment_strict` (`theorem`, L3340)

```lean
theorem DPTheory.HallRatio.moment_strict :
∀ {K : Type} [inst : Field K] [inst_1 : DecidableEq K] [Fintype K] (m : ℕ),
  4 ≤ m → ¬DPTheory.HallRatio.Saturates (DPTheory.HallRatio.Lines K) m
```

### `DPTheory.HallRatio.moment_cd_three` (`theorem`, L3359)

```lean
theorem DPTheory.HallRatio.moment_cd_three :
∀ (q : ℕ) [inst : Fact (Nat.Prime q)],
  3 ≤ q → DPTheory.HallRatio.CDexact (DPTheory.HallRatio.Lines (ZMod q)) 3
```

### `DPTheory.HallRatio.move_add` (`theorem`, L3377)

```lean
theorem DPTheory.HallRatio.move_add :
∀ {K : Type} [inst : Field K] (t x y : K) (p : DPTheory.HallRatio.Triple K),
  DPTheory.HallRatio.move t x (DPTheory.HallRatio.move t y p) = DPTheory.HallRatio.move t (x + y) p
```

### `DPTheory.HallRatio.move_comm` (`theorem`, L3382)

```lean
theorem DPTheory.HallRatio.move_comm :
∀ {K : Type} [inst : Field K] (t u x y : K) (p : DPTheory.HallRatio.Triple K),
  DPTheory.HallRatio.move t x (DPTheory.HallRatio.move u y p) =
    DPTheory.HallRatio.move u y (DPTheory.HallRatio.move t x p)
```

### `DPTheory.HallRatio.project_comm` (`theorem`, L3387)

```lean
theorem DPTheory.HallRatio.project_comm :
∀ {K : Type} [inst : Field K] [inst_1 : Fintype K] (t u : K) (f : DPTheory.HallRatio.Triple K → ℝ),
  DPTheory.HallRatio.project t (DPTheory.HallRatio.project u f) =
    DPTheory.HallRatio.project u (DPTheory.HallRatio.project t f)
```

### `DPTheory.HallRatio.project_fixed` (`theorem`, L3395)

```lean
theorem DPTheory.HallRatio.project_fixed :
∀ {K : Type} [inst : Field K] [inst_1 : Fintype K] (t x : K) (f : DPTheory.HallRatio.Triple K → ℝ)
  (p : DPTheory.HallRatio.Triple K),
  DPTheory.HallRatio.project t f (DPTheory.HallRatio.move t x p) = DPTheory.HallRatio.project t f p
```

### `DPTheory.HallRatio.move_equiv` (`theorem`, L3402)

```lean
theorem DPTheory.HallRatio.move_equiv :
∀ {K : Type} [inst : Field K] (t x : K), Function.Bijective (DPTheory.HallRatio.move t x)
```

### `DPTheory.HallRatio.project_inner` (`theorem`, L3407)

```lean
theorem DPTheory.HallRatio.project_inner :
∀ {K : Type} [inst : Field K] [inst_1 : Fintype K] (t : K) (f g : DPTheory.HallRatio.Triple K → ℝ),
  ∑ p, DPTheory.HallRatio.project t f p * DPTheory.HallRatio.project t g p =
    ∑ p, f p * DPTheory.HallRatio.project t g p
```

### `DPTheory.HallRatio.project_three` (`theorem`, L3417)

```lean
theorem DPTheory.HallRatio.project_three :
∀ {K : Type} [inst : Field K] [inst_1 : Fintype K] (t u v : K),
  t ≠ u →
    t ≠ v →
      u ≠ v →
        ∀ (f : DPTheory.HallRatio.Triple K → ℝ) (p : DPTheory.HallRatio.Triple K),
          DPTheory.HallRatio.project t
              (DPTheory.HallRatio.project u (DPTheory.HallRatio.project v f)) p =
            Finset.univ.expect fun q => f q
```

### `DPTheory.HallRatio.cross_project` (`theorem`, L3442)

```lean
theorem DPTheory.HallRatio.cross_project :
∀ {K : Type} [inst : Field K] [inst_1 : Fintype K] (t u : K) (f : DPTheory.HallRatio.Triple K → ℝ),
  ∑ p, DPTheory.HallRatio.project t f p * DPTheory.HallRatio.project u f p =
    ∑ p, DPTheory.HallRatio.project u (DPTheory.HallRatio.project t f) p ^ 2
```

### `DPTheory.HallRatio.projection_bound` (`theorem`, L3457)

```lean
theorem DPTheory.HallRatio.projection_bound :
∀ {K : Type} [inst : Field K] [inst_1 : Fintype K] (f : DPTheory.HallRatio.Triple K → ℝ)
  (J : Finset K) {d : ℝ},
  0 < d →
    (∀ t ∈ J,
        ∑ u ∈ J, ∑ p, DPTheory.HallRatio.project u (DPTheory.HallRatio.project t f) p ^ 2 ≤
          d * ∑ p, DPTheory.HallRatio.project t f p ^ 2) →
      ∑ t ∈ J, ∑ p, DPTheory.HallRatio.project t f p ^ 2 ≤ d * ∑ p, f p ^ 2
```

### `DPTheory.HallRatio.projection_energy` (`theorem`, L3484)

```lean
theorem DPTheory.HallRatio.projection_energy :
∀ {K : Type} [inst : Field K] [DecidableEq K] [inst_2 : Fintype K]
  (f : DPTheory.HallRatio.Triple K → ℝ),
  (Finset.univ.expect fun p => f p) = 0 →
    ∑ t, ∑ p, DPTheory.HallRatio.project t f p ^ 2 ≤ 2 * ∑ p, f p ^ 2
```

### `DPTheory.HallRatio.probe_label` (`theorem`, L3516)

```lean
theorem DPTheory.HallRatio.probe_label :
∀ {K : Type} [inst : Field K] [inst_1 : DecidableEq K] [inst_2 : Fintype K] (t : K)
  (p : DPTheory.HallRatio.Triple K) (i : Bool × DPTheory.HallRatio.Offset K × K),
  DPTheory.HallRatio.line (DPTheory.HallRatio.through t p) (DPTheory.HallRatio.probe t p i) = i.1
```

### `DPTheory.HallRatio.offset_average` (`theorem`, L3529)

```lean
theorem DPTheory.HallRatio.offset_average :
∀ {K : Type} [inst : Field K] [inst_1 : DecidableEq K] [inst_2 : Fintype K]
  (f : DPTheory.HallRatio.Triple K → ℝ) (t : K) (p : DPTheory.HallRatio.Triple K),
  (Finset.univ.expect fun q => f q) = 0 →
    (↑(Fintype.card (DPTheory.HallRatio.Offset K)) *
        Finset.univ.expect fun z =>
          DPTheory.HallRatio.project t f (DPTheory.HallRatio.translate p ↑z)) =
      -DPTheory.HallRatio.project t f p
```

### `DPTheory.HallRatio.center_mean` (`theorem`, L3556)

```lean
theorem DPTheory.HallRatio.center_mean :
∀ {K : Type} [Field K] [inst : Fintype K] (h : DPTheory.HallRatio.Triple K → Bool),
  (Finset.univ.expect fun p => DPTheory.HallRatio.center h p) = 0
```

### `DPTheory.HallRatio.center_variance` (`theorem`, L3562)

```lean
theorem DPTheory.HallRatio.center_variance :
∀ {K : Type} [inst : Fintype K] (h : DPTheory.HallRatio.Triple K → Bool),
  ∑ p, DPTheory.HallRatio.center h p ^ 2 ≤ ↑(Fintype.card (DPTheory.HallRatio.Triple K)) / 4
```

### `DPTheory.HallRatio.offset_card` (`theorem`, L3579)

```lean
theorem DPTheory.HallRatio.offset_card :
∀ {K : Type} [inst : Field K] [inst_1 : DecidableEq K] [inst_2 : Fintype K],
  3 ≤ Fintype.card K → 8 ≤ Fintype.card (DPTheory.HallRatio.Offset K)
```

### `DPTheory.HallRatio.probe_accuracy` (`theorem`, L3584)

```lean
theorem DPTheory.HallRatio.probe_accuracy :
∀ {K : Type} [inst : Field K] [inst_1 : DecidableEq K] [inst_2 : Fintype K],
  3 ≤ Fintype.card K →
    ∀ (h : DPTheory.HallRatio.Triple K → Bool) (t : K) (p : DPTheory.HallRatio.Triple K),
      (Finset.univ.expect fun i =>
          if
              h (DPTheory.HallRatio.probe t p i) =
                DPTheory.HallRatio.line (DPTheory.HallRatio.through t p)
                  (DPTheory.HallRatio.probe t p i) then
            1
          else 0) =
        (1 + DPTheory.HallRatio.biasLine h t p) / 2
```

### `DPTheory.HallRatio.bias_mean` (`theorem`, L3610)

```lean
theorem DPTheory.HallRatio.bias_mean :
∀ {K : Type} [inst : Field K] [inst_1 : DecidableEq K] [inst_2 : Fintype K]
  (h : DPTheory.HallRatio.Triple K → Bool),
  (Finset.univ.expect fun i => DPTheory.HallRatio.biasLine h i.1 i.2) = 0
```

### `DPTheory.HallRatio.bias_second` (`theorem`, L3620)

```lean
theorem DPTheory.HallRatio.bias_second :
∀ {K : Type} [inst : Field K] [inst_1 : DecidableEq K] [inst_2 : Fintype K],
  3 ≤ Fintype.card K →
    ∀ (h : DPTheory.HallRatio.Triple K → Bool),
      (Finset.univ.expect fun i => DPTheory.HallRatio.biasLine h i.1 i.2 ^ 2) ≤
        1 / ↑(Fintype.card K)
```

### `DPTheory.HallRatio.power_remainder` (`theorem`, L3642)

```lean
theorem DPTheory.HallRatio.power_remainder :
∀ (m : ℕ) {z : ℝ}, -1 ≤ z → z ≤ 1 → (1 + z) ^ m ≤ 1 + ↑m * z + (2 ^ m - 1 - ↑m) * z ^ 2
```

### `DPTheory.HallRatio.test_moment` (`theorem`, L3657)

```lean
theorem DPTheory.HallRatio.test_moment :
∀ {I : Type} [inst : Fintype I] [Nonempty I] (v : I → ℝ),
  (∀ (i : I), -1 ≤ v i ∧ v i ≤ 1) →
    (Finset.univ.expect fun i => v i) = 0 →
      ∀ {q : ℝ},
        (Finset.univ.expect fun i => v i ^ 2) ≤ 1 / q →
          ∀ (m : ℕ),
            (Finset.univ.expect fun i => ((1 + v i) / 2) ^ m) ≤ (1 + (2 ^ m - 1 - ↑m) / q) / 2 ^ m
```

### `DPTheory.HallRatio.iid_tests` (`theorem`, L3673)

```lean
theorem DPTheory.HallRatio.iid_tests :
∀ {X : Type} [DecidableEq X] {I J : Type} [inst : Fintype I] [Nonempty I] [inst_2 : Fintype J]
  [Nonempty J] {C : Set (X → Bool)} (x : I → J → X) (c : I → X → Bool),
  (∀ (i : I), c i ∈ C) →
    ∀ {m : ℕ},
      0 < m →
        ∀ {d : ℝ},
          DPTheory.HallRatio.Guarantee C m d →
            ∃ h,
              d ≤
                Finset.univ.expect fun i =>
                  (Finset.univ.expect fun j => if h (x i j) = c i (x i j) then 1 else 0) ^ m
```

### `DPTheory.HallRatio.moment_profile` (`theorem`, L3702)

```lean
theorem DPTheory.HallRatio.moment_profile :
∀ {K : Type} [inst : Field K] [inst_1 : DecidableEq K] [inst_2 : Fintype K],
  3 ≤ Fintype.card K →
    ∀ (m : ℕ),
      0 < m →
        ∀ {d : ℝ},
          DPTheory.HallRatio.Guarantee (DPTheory.HallRatio.Lines K) m d →
            d ≤ (1 + (2 ^ m - 1 - ↑m) / ↑(Fintype.card K)) / 2 ^ m
```

### `DPTheory.HallRatio.prime_profile` (`theorem`, L3725)

```lean
theorem DPTheory.HallRatio.prime_profile :
∀ (q : ℕ) [inst : Fact (Nat.Prime q)],
  3 ≤ q →
    ∀ (m : ℕ),
      0 < m →
        ∀ {d : ℝ},
          DPTheory.HallRatio.Guarantee (DPTheory.HallRatio.Lines (ZMod q)) m d →
            d ≤ (1 + (2 ^ m - 1 - ↑m) / ↑q) / 2 ^ m
```

### `DPTheory.HallRatio.cd_three_profile_sup` (`theorem`, L3730)

```lean
theorem DPTheory.HallRatio.cd_three_profile_sup :
∀ (m : ℕ),
  0 < m →
    ∀ {d : ℝ},
      (1 / 2) ^ m < d →
        ∀ (N : ℕ),
          ∃ q ≥ N,
            ∃ (x : Fact (Nat.Prime q)),
              3 ≤ q ∧
                DPTheory.HallRatio.CDexact (DPTheory.HallRatio.Lines (ZMod q)) 3 ∧
                  ¬DPTheory.HallRatio.Guarantee (DPTheory.HallRatio.Lines (ZMod q)) m d
```

### `DPTheory.HallRatio.amsy_uniform_polynomial_false` (`theorem`, L3750)

```lean
theorem DPTheory.HallRatio.amsy_uniform_polynomial_false :
∀ (A : ℝ),
  0 < A →
    ∀ (k : ℕ),
      ∃ m,
        ∃ (_ : 0 < m),
          ∃ q,
            ∃ (x : Fact (Nat.Prime q)),
              DPTheory.HallRatio.CDexact (DPTheory.HallRatio.Lines (ZMod q)) 3 ∧
                ¬DPTheory.HallRatio.Guarantee (DPTheory.HallRatio.Lines (ZMod q)) m
                    (1 / (A * ↑m ^ k))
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

### `DPTheory.HallRatio.clopen_limit` (`theorem`, L3851)

```lean
theorem DPTheory.HallRatio.clopen_limit :
∀ {I Y : Type} [inst : TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [m : MeasurableSpace Y],
  m ≤ borel Y →
    ∀ (U : Ultrafilter I) {Ω : I → Type} [inst_3 : (i : I) → MeasurableSpace (Ω i)]
      [∀ (i : I), Finite (Ω i)] [∀ (i : I), MeasurableSingletonClass (Ω i)]
      (μ : (i : I) → MeasureTheory.Measure (Ω i)),
      (∀ (i : I), MeasureTheory.IsProbabilityMeasure (μ i)) →
        ∀ (f : (i : I) → Ω i → Y),
          ∃ ν,
            MeasureTheory.IsProbabilityMeasure ν ∧
              ∀ (s : Set Y),
                MeasurableSet s →
                  IsClopen s → Filter.Tendsto (fun i => (μ i) (f i ⁻¹' s)) (↑U) (nhds (ν s))
```

### `DPTheory.HallRatio.cylinder_domination` (`theorem`, L3882)

```lean
theorem DPTheory.HallRatio.cylinder_domination :
∀ {X : Type} (μ ν : MeasureTheory.Measure (X → Bool)) [MeasureTheory.IsFiniteMeasure μ]
  [MeasureTheory.IsFiniteMeasure ν],
  (∀ (s : Set (X → Bool)), MeasurableSet s → IsClopen s → μ s ≤ ν s) → μ ≤ ν
```

### `DPTheory.HallRatio.hall_restrict` (`theorem`, L3959)

```lean
theorem DPTheory.HallRatio.hall_restrict :
∀ {X : Type} [DecidableEq X] {C : Set (X → Bool)} {B : ℝ},
  DPTheory.HallRatio.HallLE C B →
    ∀ (F : Finset X), DPTheory.HallRatio.HallLE ((fun c x => c ↑x) '' C) B
```

### `DPTheory.HallRatio.CappedHallLE.forbids` (`theorem`, L3970)

```lean
theorem DPTheory.HallRatio.CappedHallLE.forbids :
∀ {X : Type} [inst : DecidableEq X] {C : Set (X → Bool)} {B : ℝ},
  DPTheory.HallRatio.CappedHallLE C B →
    ∀ (F : Finset X) (k : ℕ),
      B < 8 * ↑k →
        ¬∃ G c,
            DPTheory.HallRatio.HallWitness ((fun c x => c ↑x) '' C) (8 * k) G c ∧
              G.biUnion id = Finset.univ ∧ G.card = 4 * Fintype.card ↥F * 2 ^ k
```

### `DPTheory.HallRatio.capped_hall_bound` (`theorem`, L3988)

```lean
theorem DPTheory.HallRatio.capped_hall_bound :
∀ {X : Type} [inst : DecidableEq X] {C : Set (X → Bool)},
  C.Nontrivial →
    ∀ {B : ℝ}, DPTheory.HallRatio.CappedHallLE C B → DPTheory.HallRatio.HallLE C (790528 * B)
```

### `DPTheory.HallRatio.law_restriction` (`theorem`, L4035)

```lean
theorem DPTheory.HallRatio.law_restriction :
∀ {X : Type} [DecidableEq X] (D : DPTheory.Paper05.FinDist X) (F : Finset X),
  D.supp ⊆ F →
    ∃ R e,
      (∀ (i : ↥D.supp), ↑↑(e i) = ↑i) ∧
        (∀ (i : ↥D.supp), R.weight ↑(e i) = D.weight ↑i) ∧
          ∀ (c : X → Bool) (g : ↥F → Bool) (b : X → Bool),
            (∀ (x : ↥F), b ↑x = g x) →
              DPTheory.Paper05.trueErr R (fun x => c ↑x) g = DPTheory.Paper05.trueErr D c b
```

### `DPTheory.HallRatio.clopen_ball` (`theorem`, L4071)

```lean
theorem DPTheory.HallRatio.clopen_ball :
∀ {X : Type} (D : DPTheory.Paper05.FinDist X) (c : X → Bool) (α : ℝ),
  IsClopen {g | DPTheory.Paper05.trueErr D c g ≤ α}
```

### `DPTheory.HallRatio.accuracy_compact` (`theorem`, L4086)

```lean
theorem DPTheory.HallRatio.accuracy_compact :
∀ {X : Type} [inst : DecidableEq X] {α β : ℝ} [inst_1 : MeasurableSpace X]
  [DiscreteMeasurableSpace X] {C : Set (X → Bool)} {n : ℕ} {ε : ℝ},
  0 < ε →
    ∀ (J : Finset X → Finset X),
      (∀ (F : Finset X), F ⊆ J F) →
        (∀ (F : Finset X), (J F).Nonempty) →
          (∀ (F : Finset X),
              ∃ A, DPTheory.HallRatio.PACAt ((fun c x => c ↑x) '' C) Set.univ n ε α β A) →
            ∃ A, DPTheory.HallRatio.PACAt C Set.univ n ε α β A
```

### `DPTheory.HallRatio.learner_compact` (`theorem`, L4159)

```lean
theorem DPTheory.HallRatio.learner_compact :
∀ {X : Type} [inst : DecidableEq X] [inst_1 : MeasurableSpace X] [DiscreteMeasurableSpace X]
  {C : Set (X → Bool)} {n : ℕ} {ε : ℝ},
  0 < ε →
    ∀ (J : Finset X → Finset X),
      (∀ (F : Finset X), F ⊆ J F) →
        (∀ (F : Finset X), (J F).Nonempty) →
          (∀ (F : Finset X),
              ∃ A, DPTheory.HallRatio.Learns ((fun c x => c ↑x) '' C) Set.univ n ε A) →
            ∃ A, DPTheory.HallRatio.Learns C Set.univ n ε A
```

### `DPTheory.HallRatio.normalized_le_hall` (`theorem`, L4170)

```lean
theorem DPTheory.HallRatio.normalized_le_hall :
∀ {X : Type} [inst : DecidableEq X] [inst_1 : MeasurableSpace X] [DiscreteMeasurableSpace X]
  {C : Set (X → Bool)},
  C.Nontrivial →
    ∀ {B ε : ℝ},
      DPTheory.HallRatio.HallLE C B →
        0 < ε →
          ε ≤ 1 →
            ∃ (l : DPTheory.HallRatio.Learnable C Set.univ ε),
              ↑(DPTheory.HallRatio.samples l) * ε ≤ 12800 * B
```

### `DPTheory.HallRatio.dimension_le_hall` (`theorem`, L4206)

```lean
theorem DPTheory.HallRatio.dimension_le_hall :
∀ {X : Type} [DecidableEq X] [inst : MeasurableSpace X] [DiscreteMeasurableSpace X]
  {C : Set (X → Bool)},
  C.Nontrivial →
    ∀ {B : ℝ},
      DPTheory.HallRatio.HallLE C B →
        ∃ (k : DPTheory.HallRatio.ListExists C Set.univ), DPTheory.HallRatio.PRDim k ≤ 128000 * B
```

### `DPTheory.HallRatio.protocol_compact` (`theorem`, L4220)

```lean
theorem DPTheory.HallRatio.protocol_compact :
∀ {X : Type} [inst : DecidableEq X] {C : Set (X → Bool)} (x₀ : X) (b : ℕ),
  (∀ (F : Finset X), DPTheory.HallRatio.OneWay ((fun c x => c ↑x) '' C) b) →
    DPTheory.HallRatio.PublicCoin C b
```

### `DPTheory.HallRatio.public_coin_le_hall` (`theorem`, L4264)

```lean
theorem DPTheory.HallRatio.public_coin_le_hall :
∀ {X : Type} [DecidableEq X] {C : Set (X → Bool)},
  C.Nontrivial →
    ∀ {B : ℝ}, DPTheory.HallRatio.HallLE C B → ∃ b, DPTheory.HallRatio.PublicCoin C b ∧ ↑b ≤ 386 * B
```

### `DPTheory.HallRatio.singleton_costs` (`theorem`, L4287)

```lean
theorem DPTheory.HallRatio.singleton_costs :
∀ {X : Type} [inst : DecidableEq X] [inst_1 : MeasurableSpace X] (c : X → Bool) {ε : ℝ},
  0 < ε →
    DPTheory.HallRatio.HallLE {c} 0 ∧
      DPTheory.HallRatio.PublicCoin {c} 0 ∧
        ∃ (l : DPTheory.HallRatio.ListExists {c} Set.univ) (i :
          DPTheory.HallRatio.Learnable {c} Set.univ ε),
          DPTheory.HallRatio.PRDim l = 0 ∧ DPTheory.HallRatio.samples i = 0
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

### `DPTheory.HallRatio.rotate_three` (`theorem`, L4351)

```lean
theorem DPTheory.HallRatio.rotate_three :
∀ {I : Type} [inst : Fintype I],
  3 ≤ Fintype.card I → ∃ p, (∀ (i : I), p i ≠ i) ∧ ∀ (i : I), p (p i) ≠ i
```

### `DPTheory.HallRatio.no_eight` (`theorem`, L4378)

```lean
theorem DPTheory.HallRatio.no_eight :
∀ {X : Type} [Fintype X] {C : Set (X → Bool)},
  ¬DPTheory.HallRatio.Saturates C 3 →
    ∀ {n : ℝ} {f : (X → Bool) → ℝ},
      DPTheory.HallRatio.Batch C n f → 0 < n → (∀ (g : X → Bool), f g ≤ n / 8) → False
```

### `DPTheory.HallRatio.path_test` (`theorem`, L4397)

```lean
theorem DPTheory.HallRatio.path_test :
∀ {X : Type} [DecidableEq X] {C : Set (X → Bool)} (b : X → Bool) (x y z : X) {i j k : X → Bool},
  i ∈ C →
    j ∈ C →
      k ∈ C →
        i x = b x →
          i y = b y →
            i z ≠ b z →
              j x = b x →
                j y ≠ b y →
                  j z = b z →
                    k x = b x →
                      k y ≠ b y →
                        k z ≠ b z →
                          DPTheory.HallRatio.Batch C 4 fun h =>
                            DPTheory.HallRatio.edgeScore b h x y +
                              DPTheory.HallRatio.edgeScore b h x z
```

### `DPTheory.HallRatio.mono_test` (`theorem`, L4413)

```lean
theorem DPTheory.HallRatio.mono_test :
∀ {X : Type} [DecidableEq X] {C : Set (X → Bool)} (b : X → Bool) (x y z : X) {i j : X → Bool},
  i ∈ C →
    j ∈ C →
      i x = b x →
        i y = b y →
          i z = b z →
            j x ≠ b x →
              j y ≠ b y →
                j z ≠ b z →
                  DPTheory.HallRatio.Batch C 2 fun h => DPTheory.HallRatio.sameScore b h x y z
```

### `DPTheory.HallRatio.edge_cycle` (`theorem`, L4425)

```lean
theorem DPTheory.HallRatio.edge_cycle :
∀ {X : Type} {C : Set (X → Bool)} {I : Type} [inst : Fintype I] (b : X → Bool) (x y : I → X)
  (p : Equiv.Perm I),
  (∀ (i : I),
      DPTheory.HallRatio.Batch C 4 fun g =>
        DPTheory.HallRatio.edgeScore b g (x i) (y i) +
          DPTheory.HallRatio.edgeScore b g (x i) (y (p i))) →
    (∀ (i : I), x (p i) = x i) →
      DPTheory.HallRatio.Batch C (↑(Fintype.card I) * 4) fun g =>
        2 * ∑ i, DPTheory.HallRatio.edgeScore b g (x i) (y i)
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

### `DPTheory.HallRatio.rotate_fibers` (`theorem`, L4463)

```lean
theorem DPTheory.HallRatio.rotate_fibers :
∀ {I A : Type} [inst : Fintype I] [inst_1 : DecidableEq A] (f : I → A),
  (∀ (a : A), 3 ≤ Fintype.card { i // f i = a }) →
    ∃ p, (∀ (i : I), f (p i) = f i) ∧ (∀ (i : I), p i ≠ i) ∧ ∀ (i : I), p (p i) ≠ i
```

### `DPTheory.HallRatio.no_core` (`theorem`, L4488)

```lean
theorem DPTheory.HallRatio.no_core :
∀ {X : Type} [DecidableEq X] [Fintype X] {C : Set (X → Bool)},
  ¬DPTheory.HallRatio.Saturates C 3 →
    ∀ (b : X → Bool) (R : Finset (X → Bool)) (T : Finset X),
      R.Nonempty →
        (∀ c ∈ R, c ∈ C) →
          DPTheory.HallRatio.LinearOn R T b →
            (∀ c ∈ R, 3 ≤ {x ∈ T | c x = b x}.card) →
              (∀ x ∈ T, 4 ≤ {c ∈ R | c x = b x}.card) → False
```

### `DPTheory.HallRatio.narrow_branch` (`theorem`, L4588)

```lean
theorem DPTheory.HallRatio.narrow_branch :
∀ {X : Type} [DecidableEq X] [Fintype X] {C : Set (X → Bool)},
  ¬DPTheory.HallRatio.Saturates C 3 →
    ∀ (x : X), ∃ b, ∀ (y : X), ∃ d, {c | c ∈ C ∧ c x = b ∧ c y = d}.Subsingleton
```

### `DPTheory.HallRatio.peel` (`theorem`, L4614)

```lean
theorem DPTheory.HallRatio.peel :
∀ {X : Type} [DecidableEq X] [Fintype X] {C : Set (X → Bool)},
  ¬DPTheory.HallRatio.Saturates C 3 →
    ∀ (b : X → Bool) (R : Finset (X → Bool)) (T : Finset X),
      (∀ c ∈ R, c ∈ C) →
        DPTheory.HallRatio.LinearOn R T b →
          ∃ u v,
            (∀ (c : X → Bool), (u c).card ≤ 2 ∧ u c ⊆ T) ∧
              (∀ (x : X), (v x).card ≤ 3 ∧ v x ⊆ R) ∧
                ∀ c ∈ R, ∀ x ∈ T, c x = b x ↔ x ∈ u c ∨ c ∈ v x
```

### `DPTheory.HallRatio.compressed` (`theorem`, L4665)

```lean
theorem DPTheory.HallRatio.compressed :
∀ {X : Type} [DecidableEq X] [Fintype X] {C : Set (X → Bool)},
  ¬DPTheory.HallRatio.Saturates C 3 →
    ∃ b r u v E,
      (∀ (c : X → Bool), (u c).card ≤ 2) ∧
        (∀ (x : X), (v x).card ≤ 3) ∧
          (∀ (x : X), (E x).card ≤ 2) ∧
            ∀ c ∈ C, ∀ (x : X), c x = b x ↔ (r x ∈ u c ∨ c ∈ v (r x) ↔ c ∉ E x)
```

### `DPTheory.HallRatio.hash_collision` (`theorem`, L4726)

```lean
theorem DPTheory.HallRatio.hash_collision :
∀ {X : Type} [inst : DecidableEq X] [inst_1 : Fintype X] (M : ℕ) [NeZero M] (a b : X),
  (∑ g, if a ≠ b ∧ g a = g b then 1 else 0) ≤ ↑(Fintype.card (X → Fin M)) / ↑M
```

### `DPTheory.HallRatio.pair_of_small` (`theorem`, L4752)

```lean
theorem DPTheory.HallRatio.pair_of_small :
∀ {X : Type} [DecidableEq X] {s : Finset X},
  s.card ≤ 2 → ∃ a b, ∀ (x : X), x ∈ s ↔ some x = a ∨ some x = b
```

### `DPTheory.HallRatio.hash_protocol` (`theorem`, L4764)

```lean
theorem DPTheory.HallRatio.hash_protocol :
∀ {X : Type} [DecidableEq X] [Fintype X] {C : Set (X → Bool)},
  ¬DPTheory.HallRatio.Saturates C 3 →
    ∀ (M : ℕ) [NeZero M],
      ∃ G x,
        ∃ (_ : Nonempty G),
          ∃ E D,
            ∀ (c : ↑C) (x_2 : X),
              (∑ j, if D j (E j c) x_2 ≠ ↑c x_2 then 1 else 0) ≤ 7 * (↑(Fintype.card G) / ↑M)
```

### `DPTheory.HallRatio.finite_messages` (`theorem`, L4832)

```lean
theorem DPTheory.HallRatio.finite_messages :
∀ {X : Type} {C : Set (X → Bool)} {G D : Type} [inst : Fintype G] [Nonempty G] [inst_2 : Fintype D]
  [Nonempty D] (e : G → ↑C → D) (d : G → D → X → Bool) {b : ℕ},
  Fintype.card D ≤ 2 ^ b →
    (∀ (c : ↑C) (x : X), (∑ j, if d j (e j c) x ≠ ↑c x then 1 else 0) ≤ ↑(Fintype.card G) / 3) →
      DPTheory.HallRatio.OneWay C b
```

### `DPTheory.HallRatio.finite_cd_two_protocol` (`theorem`, L4845)

```lean
theorem DPTheory.HallRatio.finite_cd_two_protocol :
∀ {X : Type} [DecidableEq X] [Fintype X] {C : Set (X → Bool)},
  ¬DPTheory.HallRatio.Saturates C 3 → DPTheory.HallRatio.OneWay C 15
```

### `DPTheory.HallRatio.finite_cd_two_profile` (`theorem`, L4852)

```lean
theorem DPTheory.HallRatio.finite_cd_two_profile :
∀ {X : Type} [DecidableEq X] [Fintype X] {C : Set (X → Bool)},
  ¬DPTheory.HallRatio.Saturates C 3 →
    ∀ (m : ℕ), 0 < m → DPTheory.HallRatio.Guarantee C m (1 / (2 * (14 * ↑m) ^ 3))
```

### `DPTheory.HallRatio.guarantee_restrict` (`theorem`, L4914)

```lean
theorem DPTheory.HallRatio.guarantee_restrict :
∀ {X : Type} {C : Set (X → Bool)} {m : ℕ} {q : ℝ},
  DPTheory.HallRatio.Guarantee C m q →
    ∀ (F : Finset X), DPTheory.HallRatio.Guarantee ((fun c x => c ↑x) '' C) m q
```

### `DPTheory.HallRatio.guarantee_local` (`theorem`, L4932)

```lean
theorem DPTheory.HallRatio.guarantee_local :
∀ {X : Type} [DecidableEq X] {C : Set (X → Bool)} {m : ℕ} {q : ℝ},
  (∀ (F : Finset X), DPTheory.HallRatio.Guarantee ((fun c x => c ↑x) '' C) m q) →
    DPTheory.HallRatio.Guarantee C m q
```

### `DPTheory.HallRatio.nonsaturation_restrict` (`theorem`, L4957)

```lean
theorem DPTheory.HallRatio.nonsaturation_restrict :
∀ {X : Type} [DecidableEq X] {C : Set (X → Bool)},
  ¬DPTheory.HallRatio.Saturates C 3 →
    ∀ (F : Finset X), ¬DPTheory.HallRatio.Saturates ((fun c x => c ↑x) '' C) 3
```

### `DPTheory.HallRatio.cd_two_profile` (`theorem`, L4964)

```lean
theorem DPTheory.HallRatio.cd_two_profile :
∀ {X : Type} [DecidableEq X] {C : Set (X → Bool)},
  ¬DPTheory.HallRatio.Saturates C 3 →
    ∀ (m : ℕ), 0 < m → DPTheory.HallRatio.Guarantee C m (1 / (2 * (14 * ↑m) ^ 3))
```

### `DPTheory.HallRatio.cd_two_protocol` (`theorem`, L4969)

```lean
theorem DPTheory.HallRatio.cd_two_protocol :
∀ {X : Type} [DecidableEq X] {C : Set (X → Bool)},
  ¬DPTheory.HallRatio.Saturates C 3 → DPTheory.HallRatio.PublicCoin C 15
```

### `DPTheory.HallRatio.universal_cd_two_collapse` (`theorem`, L4980)

```lean
theorem DPTheory.HallRatio.universal_cd_two_collapse :
∀ {X : Type} [inst : DecidableEq X] {C : Set (X → Bool)} [inst_1 : MeasurableSpace X]
  [DiscreteMeasurableSpace X],
  C.Nonempty →
    ¬DPTheory.HallRatio.Saturates C 3 →
      ∀ {ε : ℝ},
        0 < ε →
          ε ≤ 1 →
            (∀ (m : ℕ), 0 < m → DPTheory.HallRatio.Guarantee C m (1 / (2 * (14 * ↑m) ^ 3))) ∧
              DPTheory.HallRatio.PublicCoin C 15 ∧
                DPTheory.HallRatio.HallLE C 30720 ∧
                  ∃ (l : DPTheory.HallRatio.ListExists C Set.univ) (i :
                    DPTheory.HallRatio.Learnable C Set.univ ε),
                    DPTheory.HallRatio.PRDim l ≤ 3932160000 ∧
                      ↑(DPTheory.HallRatio.samples i) * ε ≤ 393216000
```

### `DPTheory.HallRatio.cube_two_full_audit` (`theorem`, L4994)

```lean
theorem DPTheory.HallRatio.cube_two_full_audit :
have C := Set.univ;
DPTheory.HallRatio.CDexact C 2 ∧
  DPTheory.HallRatio.PublicCoin C 15 ∧
    DPTheory.HallRatio.HallLE C 2 ∧
      (∀ (m : ℕ), 0 < m → DPTheory.HallRatio.Guarantee C m (1 / (2 * (14 * ↑m) ^ 3))) ∧
        ∃ (l : DPTheory.HallRatio.ListExists C Set.univ) (i :
          DPTheory.HallRatio.Learnable C Set.univ 1),
          0 < DPTheory.HallRatio.PRDim l ∧
            DPTheory.HallRatio.PRDim l ≤ 2 ∧
              0 < DPTheory.HallRatio.samples i ∧
                DPTheory.HallRatio.samples i ≤ 49 ∧
                  DPTheory.HallRatio.HallLE C (1024 * DPTheory.HallRatio.PRDim l) ∧
                    DPTheory.HallRatio.HallLE C (1024 * ↑(DPTheory.HallRatio.samples i))
```

### `DPTheory.HallRatio.instFactPrimeOfNatNat_dPTheory` (`theorem`, L5016)

```lean
theorem DPTheory.HallRatio.instFactPrimeOfNatNat_dPTheory :
Fact (Nat.Prime 257)
```

### `DPTheory.HallRatio.prime_257_audit` (`theorem`, L5018)

```lean
theorem DPTheory.HallRatio.prime_257_audit :
have C := DPTheory.HallRatio.Lines (ZMod 257);
DPTheory.HallRatio.CDexact C 3 ∧
  ¬DPTheory.HallRatio.HallLE C 15 ∧
    ¬DPTheory.HallRatio.Guarantee C 4 (1 / 8) ∧
      ∃ (l : DPTheory.HallRatio.ListExists C Set.univ) (i :
        DPTheory.HallRatio.Learnable C Set.univ 1),
        1 / 64 ≤ DPTheory.HallRatio.PRDim l ∧
          1 / 64 ≤ ↑(DPTheory.HallRatio.samples i) ∧
            DPTheory.HallRatio.HallLE C (1024 * DPTheory.HallRatio.PRDim l) ∧
              DPTheory.HallRatio.HallLE C (1024 * ↑(DPTheory.HallRatio.samples i))
```

### `DPTheory.HallRatio.box_game` (`theorem`, L5044)

```lean
theorem DPTheory.HallRatio.box_game :
∀ {I : Type} [inst : Fintype I] {J : Type} [inst_1 : Fintype J] (a : J → I → ℝ) (b : ℝ),
  (∀ (w : J → ℝ),
      (∀ (j : J), 0 ≤ w j) →
        ∃ p, (∀ (i : I), p i ∈ Set.Icc 0 1) ∧ ∑ j, w j * b ≤ ∑ j, w j * ∑ i, p i * a j i) →
    ∃ p, (∀ (i : I), p i ∈ Set.Icc 0 1) ∧ ∀ (j : J), b ≤ ∑ i, p i * a j i
```

### `DPTheory.HallRatio.exp_vote` (`theorem`, L5096)

```lean
theorem DPTheory.HallRatio.exp_vote :
∀ {p t : ℝ}, p ∈ Set.Icc 0 1 → |t| ≤ 1 → Real.exp (p * t) ≤ 1 + p * t + p * t ^ 2
```

### `DPTheory.HallRatio.proper_votes` (`theorem`, L5106)

```lean
theorem DPTheory.HallRatio.proper_votes :
∀ {X : Type} [DecidableEq X] {C : Set (X → Bool)} [inst : Fintype ↑C] {μ : MeasureTheory.Measure ↑C}
  {α δ : ℝ},
  0 ≤ α →
    α < 1 / 2 →
      DPTheory.Paper05.IsFracCover C C α δ μ →
        ∀ (F : Finset X),
          DPTheory.HallRatio.MarginCode (fun j => μ.real {j}) (Finset.image (fun x j => ↑j x) F)
            (δ * (1 / 2 - α) ^ 2)
```

### `DPTheory.HallRatio.iid_total` (`theorem`, L5203)

```lean
theorem DPTheory.HallRatio.iid_total :
∀ {I : Type} [inst : Fintype I] {w : I → ℝ},
  ∑ j, w j = 1 → ∀ (n : ℕ), ∑ s, DPTheory.HallRatio.iidWeight w s = 1
```

### `DPTheory.HallRatio.iid_sum` (`theorem`, L5209)

```lean
theorem DPTheory.HallRatio.iid_sum :
∀ {I : Type} [inst : Fintype I] {w : I → ℝ},
  ∑ j, w j = 1 →
    ∀ (n : ℕ) (f : I → ℝ),
      ∑ s, DPTheory.HallRatio.iidWeight w s * ∑ k, f (s k) = ↑n * ∑ j, w j * f j
```

### `DPTheory.HallRatio.decode_error` (`theorem`, L5231)

```lean
theorem DPTheory.HallRatio.decode_error :
∀ {I : Type} [inst : Fintype I] {w : I → ℝ},
  (∀ (i : I), 0 ≤ w i) →
    ∑ i, w i = 1 →
      ∀ (V : I → I → ℝ) (x : I → Bool) {d : ℝ},
        (∀ (i : I),
            ∑ j,
                w j *
                  Real.exp
                    (-DPTheory.HallRatio.vote (x i) * V i j * DPTheory.HallRatio.vote (x j)) ≤
              Real.exp (-d)) →
          ∀ (n : ℕ),
            ∑ s,
                DPTheory.HallRatio.iidWeight w s *
                  DPTheory.HallRatio.discrepancy w x (DPTheory.HallRatio.decode V s (x ∘ s)) ≤
              Real.exp (-(↑n * d))
```

### `DPTheory.HallRatio.kraft_bound` (`theorem`, L5266)

```lean
theorem DPTheory.HallRatio.kraft_bound :
∀ {n : ℕ} (z : Fin n → Bool) {b : ℝ},
  0 < b → ∑ y, Real.exp (-(DPTheory.HallRatio.wordCost y z / b)) ≤ Real.exp (↑n * b)
```

### `DPTheory.HallRatio.weighted_success` (`theorem`, L5285)

```lean
theorem DPTheory.HallRatio.weighted_success :
∀ {J : Type} [inst : Fintype J] (p L T : J → ℝ),
  (∀ (j : J), 0 ≤ p j) →
    ∑ j, p j = 1 →
      (∀ (j : J), 0 ≤ L j) →
        (∀ (j : J), 0 ≤ T j) →
          ∀ {r b z : ℝ},
            0 < r →
              0 < b →
                b ≤ 1 →
                  b ≤ z →
                    ∑ j, p j * L j ≤ b / 4 * r →
                      ∑ j, p j * T j ≤ z →
                        Real.exp (-(4 * z)) ≤ ∑ j, p j * if L j ≤ r then Real.exp (-T j) else 0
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

### `DPTheory.HallRatio.rounding_schedule` (`theorem`, L5378)

```lean
theorem DPTheory.HallRatio.rounding_schedule :
∀ {d : ℝ},
  0 < d →
    d ≤ 1 →
      ∀ (t : ℕ),
        ∃ n,
          1 ≤ n ∧
            Real.exp (-(↑n * d)) ≤ (1 / 2) ^ t / 4 * (((1 / 2) ^ t) ^ 2 / 4) ∧
              5 * ↑n * (1 / 2) ^ t + DPTheory.HallRatio.reserve d (t + 1) ≤
                DPTheory.HallRatio.reserve d t
```

### `DPTheory.HallRatio.iterate_rounding` (`theorem`, L5413)

```lean
theorem DPTheory.HallRatio.iterate_rounding :
∀ {I : Type} [inst : Fintype I] {w : I → ℝ},
  (∀ (i : I), 0 ≤ w i) →
    ∑ i, w i = 1 →
      ∀ {A : Finset (I → Bool)} {d : ℝ},
        0 < d →
          d ≤ 1 →
            DPTheory.HallRatio.MarginCode w A d →
              ∀ (t : ℕ),
                ∃ B ⊆ A,
                  ∃ z,
                    (∀ x ∈ B, DPTheory.HallRatio.discrepancy w x z ≤ ((1 / 2) ^ t) ^ 2) ∧
                      ↑A.card * Real.exp (DPTheory.HallRatio.reserve d t) ≤
                        Real.exp (180 / d) * ↑B.card
```

### `DPTheory.HallRatio.rounding_count` (`theorem`, L5438)

```lean
theorem DPTheory.HallRatio.rounding_count :
∀ {I : Type} [inst : Fintype I] {w : I → ℝ},
  (∀ (i : I), 0 ≤ w i) →
    ∑ i, w i = 1 →
      ∀ {A : Finset (I → Bool)} {d : ℝ},
        0 < d →
          d ≤ 1 →
            DPTheory.HallRatio.MarginCode w A d →
              (∀ x ∈ A, ∀ y ∈ A, x ≠ y → d ≤ DPTheory.HallRatio.discrepancy w x y) →
                ↑A.card ≤ Real.exp (180 / d)
```

### `DPTheory.HallRatio.iterative_rounding` (`theorem`, L5465)

```lean
theorem DPTheory.HallRatio.iterative_rounding :
∀ {X : Type} [DecidableEq X] {C : Set (X → Bool)} [inst : Fintype ↑C] {μ : MeasureTheory.Measure ↑C}
  {α δ : ℝ},
  0 ≤ α →
    α < 1 / 2 →
      0 < δ →
        δ ≤ 1 →
          DPTheory.Paper05.IsFracCover C C α δ μ →
            ∀ (F : Finset X),
              ↑(Finset.image (fun x j => ↑j x) F).card ≤ Real.exp (720 * (1 / δ) / (1 - 2 * α) ^ 2)
```

### `DPTheory.HallRatio.sharp_proper_packing` (`theorem`, L5506)

```lean
theorem DPTheory.HallRatio.sharp_proper_packing :
∀ {X : Type} [DecidableEq X] (C : Finset (X → Bool)),
  1 < C.card →
    ∀ {α δ : ℝ} {μ : MeasureTheory.Measure ↑↑C},
      DPTheory.Paper05.IsFracCover (↑C) (↑C) α δ μ →
        0 < α →
          α < 1 / 2 →
            0 < δ →
              δ ≤ 1 →
                Real.log ↑C.card ≤
                  Real.log (1 / δ) / (Real.log 2 - DPTheory.Paper05.binEntNat α) *
                    (720 * (1 / δ) / (1 - 2 * α) ^ 2 + 1)
```

### `DPTheory.HallRatio.sharpened_proper_floor` (`theorem`, L5643)

```lean
theorem DPTheory.HallRatio.sharpened_proper_floor :
∀ {X : Type} [DecidableEq X] (C : Finset (X → Bool)),
  1 < C.card →
    ∀ {α δ : ℝ} {μ : MeasureTheory.Measure ↑↑C},
      DPTheory.Paper05.IsFracCover (↑C) (↑C) α δ μ →
        0 < α →
          α < 1 / 2 →
            0 < δ →
              δ ≤ 1 →
                have M := 1 / δ;
                have L := Real.log ↑C.card;
                L ≤ DPTheory.HallRatio.floorFactor α * M * Real.log M ∧
                  Real.log L - Real.log (1 + Real.log L) -
                      (2 + |Real.log (DPTheory.HallRatio.floorFactor α)|) ≤
                    Real.log M
```

### `DPTheory.HallRatio.net_private` (`theorem`, L5694)

```lean
theorem DPTheory.HallRatio.net_private :
∀ {X : Type} [inst : DecidableEq X] [inst_1 : MeasurableSpace X] [DiscreteMeasurableSpace X]
  {C : Set (X → Bool)} {H : Finset (X → Bool)},
  DPTheory.HallRatio.EmpiricalNet C H →
    ∀ {ε : ℝ},
      0 < ε →
        ε ≤ 1 →
          ∃ (p : DPTheory.HallRatio.Learnable C C ε),
            ↑(DPTheory.HallRatio.samples p) * ε ≤ 32 * Real.log (4 * ↑H.card) + 1
```

### `DPTheory.HallRatio.agreement_code` (`theorem`, L5738)

```lean
theorem DPTheory.HallRatio.agreement_code :
∀ {X : Type} [DecidableEq X] [inst : Fintype X] (q : ℝ),
  1 ≤ q →
    ∀ (T M : ℕ) [NeZero M],
      Real.exp (64 * q) ≤ ↑M →
        Real.log ↑(Fintype.card X) ≤ ↑T * q →
          ∃ f, ∀ (x y : X), x ≠ y → ↑{k | f k x = f k y}.card ≤ ↑T / 16
```

### `DPTheory.HallRatio.base_size` (`theorem`, L5818)

```lean
theorem DPTheory.HallRatio.base_size :
∀ {b P N M T : ℕ} (f : Fin T → Fin N → Fin M),
  (DPTheory.HallRatio.baseNet b P f).card ≤ 2 ^ b + P + T * M
```

### `DPTheory.HallRatio.base_members` (`theorem`, L5824)

```lean
theorem DPTheory.HallRatio.base_members :
∀ {b P N M T : ℕ} (f : Fin T → Fin N → Fin M) (c : DPTheory.HallRatio.Blocks b P N → Bool),
  c ∈ DPTheory.HallRatio.baseNet b P f ↔
    (∃ u, DPTheory.HallRatio.cubeRow u = c) ∨
      (∃ j, DPTheory.HallRatio.isolatedRow j = c) ∨ ∃ a, DPTheory.HallRatio.helperRow f a = c
```

### `DPTheory.HallRatio.fill_rows` (`theorem`, L5828)

```lean
theorem DPTheory.HallRatio.fill_rows :
∀ {b P N M T : ℕ} (f : Fin T → Fin N → Fin M),
  2 ^ b + P + T * M ≤ N →
    ∃ C,
      C.card = N ∧
        DPTheory.HallRatio.baseNet b P f ⊆ C ∧
          ∀ c ∈ C, c ∈ DPTheory.HallRatio.baseNet b P f ∨ ∃ j, DPTheory.HallRatio.padRow j = c
```

### `DPTheory.HallRatio.padded_net` (`theorem`, L5844)

```lean
theorem DPTheory.HallRatio.padded_net :
∀ {b P N M T : ℕ} {f : Fin T → Fin N → Fin M},
  0 < T →
    (∀ (i j : Fin N), i ≠ j → ↑{k | f k i = f k j}.card ≤ ↑T / 16) →
      ∀ {C : Finset (DPTheory.HallRatio.Blocks b P N → Bool)},
        DPTheory.HallRatio.baseNet b P f ⊆ C →
          (∀ c ∈ C, c ∈ DPTheory.HallRatio.baseNet b P f ∨ ∃ j, DPTheory.HallRatio.padRow j = c) →
            DPTheory.HallRatio.EmpiricalNet (↑C) (DPTheory.HallRatio.baseNet b P f)
```

### `DPTheory.HallRatio.padded_protocol` (`theorem`, L5878)

```lean
theorem DPTheory.HallRatio.padded_protocol :
∀ {b P N M T : ℕ} {f : Fin T → Fin N → Fin M} {C : Finset (DPTheory.HallRatio.Blocks b P N → Bool)},
  (∀ c ∈ C, c ∈ DPTheory.HallRatio.baseNet b P f ∨ ∃ j, DPTheory.HallRatio.padRow j = c) →
    ∀ {k : ℕ}, 2 ^ b + (3 + T * 3) ≤ 2 ^ k → DPTheory.HallRatio.OneWay (↑C) k
```

### `DPTheory.HallRatio.padded_shatters` (`theorem`, L5918)

```lean
theorem DPTheory.HallRatio.padded_shatters :
∀ {b P N M T : ℕ} {f : Fin T → Fin N → Fin M} {C : Finset (DPTheory.HallRatio.Blocks b P N → Bool)},
  DPTheory.HallRatio.baseNet b P f ⊆ C → ∃ S, DPTheory.Paper05.PrimalShatters (↑C) S ∧ S.card = b
```

### `DPTheory.HallRatio.padded_floor` (`theorem`, L5931)

```lean
theorem DPTheory.HallRatio.padded_floor :
∀ {b P N M T : ℕ} {f : Fin T → Fin N → Fin M} {C : Finset (DPTheory.HallRatio.Blocks b P N → Bool)},
  DPTheory.HallRatio.baseNet b P f ⊆ C →
    (∀ c ∈ C, c ∈ DPTheory.HallRatio.baseNet b P f ∨ ∃ j, DPTheory.HallRatio.padRow j = c) →
      ∀ {δ : ℝ} {μ : MeasureTheory.Measure ↑↑C},
        DPTheory.Paper05.IsFracCover (↑C) (↑C) (1 / 4) δ μ → δ * ↑P ≤ 1
```

### `DPTheory.HallRatio.blocks_ready` (`theorem`, L5977)

```lean
theorem DPTheory.HallRatio.blocks_ready :
∀ {b P N M T : ℕ} {q : ℝ},
  1 ≤ q →
    Real.exp (64 * q) ≤ ↑M →
      Real.log ↑N ≤ ↑T * q →
        0 < T →
          2 ^ b + P + T * M ≤ N →
            ∀ {i p v : ℝ},
              i ≤ 1024 * ↑b →
                p ≤ 2048 * Real.log ↑P →
                  0 < P →
                    Real.log (2 ^ b + ↑P + ↑T * ↑M) ≤ 2048 * (p + v) →
                      ∀ {k : ℕ},
                        ↑k ≤ 2048 * (i + v) →
                          2 ^ b + (3 + T * 3) ≤ 2 ^ k →
                            ∃ C, C.card = N ∧ DPTheory.HallRatio.Prepared (↑C) i p v
```

### `DPTheory.HallRatio.exp_ten` (`theorem`, L6002)

```lean
theorem DPTheory.HallRatio.exp_ten :
4096 ≤ Real.exp 10
```

### `DPTheory.HallRatio.parameter_bounds` (`theorem`, L6007)

```lean
theorem DPTheory.HallRatio.parameter_bounds :
∀ {N : ℕ} {L i p v : ℝ},
  1 ≤ i →
    i ≤ p →
      p ≤ L →
        v = Real.log (L / p) →
          Real.log ↑N = L * Real.log 2 →
            1024 ≤ L → ∃ b P C, C.card = N ∧ DPTheory.HallRatio.Prepared (↑C) i p v
```

### `DPTheory.HallRatio.prepared_class` (`theorem`, L6096)

```lean
theorem DPTheory.HallRatio.prepared_class :
∀ (N : ℕ),
  2 ≤ N →
    ∀ (i p : ℝ),
      1 ≤ i →
        i ≤ p →
          p ≤ Real.log ↑N / Real.log 2 →
            have v := Real.log (Real.log ↑N / Real.log 2 / p);
            ∃ b P C, C.card = N ∧ DPTheory.HallRatio.Prepared (↑C) i p v
```

### `DPTheory.HallRatio.tradeoffFactor_large` (`theorem`, L6138)

```lean
theorem DPTheory.HallRatio.tradeoffFactor_large :
10 ^ 14 ≤ DPTheory.HallRatio.tradeoffFactor
```

### `DPTheory.HallRatio.overhead_bound` (`theorem`, L6142)

```lean
theorem DPTheory.HallRatio.overhead_bound :
∀ {l p v I P : ℝ},
  0 < l →
    1 ≤ p →
      0 ≤ v →
        v = Real.log (l / Real.log 2 / p) →
          1 / 4 ≤ I →
            0 < P →
              P ≤ 1000000 * (p + v) →
                1 + max 0 (Real.log (l / P)) ≤ (8 + 8 * DPTheory.HallRatio.packingConstant) * I →
                  v ≤ 100000000 * (1 + DPTheory.HallRatio.packingConstant) * I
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

### `DPTheory.HallRatio.partial_mono` (`theorem`, L6286)

```lean
theorem DPTheory.HallRatio.partial_mono :
∀ {X : Type} {w : X → ℝ},
  (∀ (x : X), 0 ≤ w x) → ∀ (c h : X → Bool), Monotone (DPTheory.HallRatio.partialError w c h)
```

### `DPTheory.HallRatio.dominated_law` (`theorem`, L6291)

```lean
theorem DPTheory.HallRatio.dominated_law :
∀ {X : Type} [DecidableEq X] {w : X → ℝ},
  (∀ (x : X), 0 ≤ w x) →
    HasSum w 1 →
      ∀ (F : Finset X),
        ∃ D,
          F ⊆ D.supp ∧
            (∀ x ∈ F, w x ≤ D.weight x) ∧
              ∀ (c h : X → Bool),
                DPTheory.HallRatio.partialError w c h F ≤ DPTheory.Paper05.trueErr D c h
```

### `DPTheory.HallRatio.bad_iff` (`theorem`, L6325)

```lean
theorem DPTheory.HallRatio.bad_iff :
∀ {X : Type} [inst : DecidableEq X] {w : X → ℝ} {α : ℝ},
  (∀ (x : X), 0 ≤ w x) →
    HasSum w 1 →
      ∀ (c h : X → Bool),
        α < DPTheory.HallRatio.discreteError w c h ↔
          ∃ s, α < DPTheory.HallRatio.partialError w c h (Finset.image Subtype.val s)
```

### `DPTheory.HallRatio.failure_limit` (`theorem`, L6352)

```lean
theorem DPTheory.HallRatio.failure_limit :
∀ {X : Type} [DecidableEq X] {w : X → ℝ} {α : ℝ},
  (∀ (x : X), 0 ≤ w x) →
    HasSum w 1 →
      ∀ {Y : Type} [inst : MeasurableSpace Y] (μ : MeasureTheory.Measure Y) {K : ℕ}
        (f : Y → Fin K → X → Bool) (c : X → Bool) {r : ENNReal},
        (∀ (F : Finset X),
            μ {y | ∀ (i : Fin K), α < DPTheory.HallRatio.partialError w c (f y i) F} ≤ r) →
          μ {y | ∀ (i : Fin K), α < DPTheory.HallRatio.discreteError w c (f y i)} ≤ r
```

### `DPTheory.HallRatio.failure_probability` (`theorem`, L6377)

```lean
theorem DPTheory.HallRatio.failure_probability :
∀ {β : ℝ},
  0 ≤ β → β ≤ 1 → ∀ {a b : ENNReal}, ENNReal.ofReal (1 - β) ≤ a → a + b = 1 → b ≤ ENNReal.ofReal β
```

### `DPTheory.HallRatio.countable_prior` (`theorem`, L6385)

```lean
theorem DPTheory.HallRatio.countable_prior :
∀ {X : Type} [DecidableEq X] {C H : Set (X → Bool)} {w : X → ℝ} {α δ : ℝ},
  0 ≤ δ →
    δ ≤ 1 →
      ∀ {μ : MeasureTheory.Measure ↑H},
        DPTheory.Paper05.IsFracCover C H α δ μ →
          (∀ (x : X), 0 ≤ w x) →
            HasSum w 1 →
              ∀ c ∈ C, ENNReal.ofReal δ ≤ μ {h | DPTheory.HallRatio.discreteError w c ↑h ≤ α}
```

### `DPTheory.HallRatio.countable_list_at` (`theorem`, L6415)

```lean
theorem DPTheory.HallRatio.countable_list_at :
∀ {X : Type} [DecidableEq X] {C H : Set (X → Bool)} {w : X → ℝ} {α β : ℝ},
  0 ≤ β →
    β ≤ 1 →
      ∀ {K : ℕ} {ν : MeasureTheory.Measure (Fin K → ↑H)},
        DPTheory.HallRatio.ListAt C H K α β ν →
          (∀ (x : X), 0 ≤ w x) →
            HasSum w 1 →
              ∀ c ∈ C,
                ν {L | ∀ (i : Fin K), α < DPTheory.HallRatio.discreteError w c ↑(L i)} ≤
                  ENNReal.ofReal β
```

### `DPTheory.HallRatio.learner_failure` (`theorem`, L6434)

```lean
theorem DPTheory.HallRatio.learner_failure :
∀ {X : Type} [inst : DecidableEq X] {C H : Set (X → Bool)} {α β : ℝ},
  0 ≤ β →
    β ≤ 1 →
      ∀ [inst_1 : MeasurableSpace X] [DiscreteMeasurableSpace X] {n : ℕ} {ε : ℝ}
        {A : (Fin n → X × Bool) → MeasureTheory.Measure ↑H},
        DPTheory.HallRatio.PACAt C H n ε α β A →
          ∀ c ∈ C,
            ∀ (D : DPTheory.Paper05.FinDist X),
              ∑ f,
                  ENNReal.ofReal (∏ i, D.weight ↑(f i)) *
                    (A fun i => (↑(f i), c ↑(f i))) (DPTheory.Paper05.errorBall H D c α)ᶜ ≤
                ENNReal.ofReal β
```

### `DPTheory.HallRatio.countable_learner_at` (`theorem`, L6454)

```lean
theorem DPTheory.HallRatio.countable_learner_at :
∀ {X : Type} [inst : DecidableEq X] {C H : Set (X → Bool)} {w : X → ℝ} {α β : ℝ},
  0 ≤ β →
    β ≤ 1 →
      ∀ [inst_1 : MeasurableSpace X] [DiscreteMeasurableSpace X] {n : ℕ} {ε : ℝ}
        {A : (Fin n → X × Bool) → MeasureTheory.Measure ↑H},
        DPTheory.HallRatio.PACAt C H n ε α β A →
          (∀ (x : X), 0 ≤ w x) →
            HasSum w 1 →
              ∀ c ∈ C,
                ∑' (s : Fin n → ↑(Function.support w)),
                    ENNReal.ofReal (∏ i, w ↑(s i)) *
                      (A fun i => (↑(s i), c ↑(s i))) (DPTheory.HallRatio.failed α w c H) ≤
                  ENNReal.ofReal β
```

### `DPTheory.HallRatio.countable_list` (`theorem`, L6498)

```lean
theorem DPTheory.HallRatio.countable_list :
∀ {X : Type} [DecidableEq X] {C H : Set (X → Bool)} {w : X → ℝ} {K : ℕ}
  {ν : MeasureTheory.Measure (Fin K → ↑H)},
  DPTheory.HallRatio.ListCover C H K ν →
    (∀ (x : X), 0 ≤ w x) →
      HasSum w 1 →
        ∀ c ∈ C,
          ν {L | ∀ (i : Fin K), 1 / 4 < DPTheory.HallRatio.discreteError w c ↑(L i)} ≤
            ENNReal.ofReal (1 / 4)
```

### `DPTheory.HallRatio.countable_learner` (`theorem`, L6505)

```lean
theorem DPTheory.HallRatio.countable_learner :
∀ {X : Type} [inst : DecidableEq X] {C H : Set (X → Bool)} {w : X → ℝ} [inst_1 : MeasurableSpace X]
  [DiscreteMeasurableSpace X] {n : ℕ} {ε : ℝ} {A : (Fin n → X × Bool) → MeasureTheory.Measure ↑H},
  DPTheory.HallRatio.Learns C H n ε A →
    (∀ (x : X), 0 ≤ w x) →
      HasSum w 1 →
        ∀ c ∈ C,
          ∑' (s : Fin n → ↑(Function.support w)),
              ENNReal.ofReal (∏ i, w ↑(s i)) *
                (A fun i => (↑(s i), c ↑(s i))) (DPTheory.HallRatio.failed (1 / 4) w c H) ≤
            ENNReal.ofReal (1 / 4)
```

### `DPTheory.HallRatio.restriction_weight_removal` (`theorem`, L6514)

```lean
theorem DPTheory.HallRatio.restriction_weight_removal :
∀ {X : Type} [inst : DecidableEq X] (C : Set (X → Bool)) (F : Finset X) (m : ℕ),
  4 ≤ m →
    16 * m ≤ F.card →
      ¬DPTheory.HallRatio.Guarantee ((fun c x => c ↑x) '' C) m (Real.exp (-↑m * Real.log 2 / 2)) →
        ∃ G c,
          DPTheory.HallRatio.HallWitness C (2 * m) G c ∧
            G.biUnion id = F ∧ G.card = ⌈4 * ↑F.card * Real.exp (↑m * Real.log 2 / 2)⌉₊
```

### `DPTheory.HallRatio.proper_cover_finite` (`theorem`, L6525)

```lean
theorem DPTheory.HallRatio.proper_cover_finite :
∀ {X : Type} [DecidableEq X] {C : Set (X → Bool)} {α δ : ℝ} {μ : MeasureTheory.Measure ↑C},
  DPTheory.Paper05.IsFracCover C C α δ μ → α < 1 / 2 → 0 < δ → δ ≤ 1 → C.Finite
```

### `DPTheory.HallRatio.capped_equivalence` (`theorem`, L6530)

```lean
theorem DPTheory.HallRatio.capped_equivalence :
∀ {X : Type} [inst : DecidableEq X] {C : Set (X → Bool)} {B : ℝ},
  C.Nonempty →
    (DPTheory.HallRatio.HallLE C B → DPTheory.HallRatio.CappedHallLE C B) ∧
      (DPTheory.HallRatio.CappedHallLE C B → DPTheory.HallRatio.HallLE C (790528 * B))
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

### `DPTheory.HallRatio.list_prior_at` (`theorem`, L6607)

```lean
theorem DPTheory.HallRatio.list_prior_at :
∀ {X : Type} {α β : ℝ} {C H : Set (X → Bool)} {K : ℕ} {ν : MeasureTheory.Measure (Fin K → ↑H)},
  DPTheory.HallRatio.ListAt C H K α β ν → ∃ μ, DPTheory.Paper05.IsFracCover C H α ((1 - β) / ↑K) μ
```

### `DPTheory.HallRatio.prior_list_at` (`theorem`, L6631)

```lean
theorem DPTheory.HallRatio.prior_list_at :
∀ {X : Type} {α β : ℝ},
  0 < β →
    ∀ {C H : Set (X → Bool)} {δ : ℝ} {μ : MeasureTheory.Measure ↑H},
      DPTheory.Paper05.IsFracCover C H α δ μ →
        ∀ {K : ℕ},
          0 < K →
            -Real.log β ≤ ↑K * δ →
              DPTheory.HallRatio.ListAt C H K α β (MeasureTheory.Measure.pi fun x => μ)
```

### `DPTheory.HallRatio.disagreement_at` (`theorem`, L6659)

```lean
theorem DPTheory.HallRatio.disagreement_at :
∀ {X : Type} [DecidableEq X] {α : ℝ},
  α < 1 / 2 →
    ∀ {C H : Set (X → Bool)} {μ : MeasureTheory.Measure ↑H} {δ : ℝ},
      DPTheory.Paper05.IsFracCover C H α δ μ →
        ∀ {c d : X → Bool}, c ∈ C → d ∈ C → ∀ (x : X), c x ≠ d x → δ ≤ 1 / 2
```

### `DPTheory.HallRatio.vote_improves` (`theorem`, L6681)

```lean
theorem DPTheory.HallRatio.vote_improves :
∀ {X : Type} [inst : DecidableEq X] {α : ℝ},
  0 < α →
    α < 1 / 2 →
      ∀ (s : Finset X) (c h : X → Bool) (u : X → ℝ) (hs : s.Nonempty),
        DPTheory.Paper05.trueErr (DPTheory.HallRatio.tilt s c u hs) c h ≤ α →
          DPTheory.HallRatio.potential s c (DPTheory.HallRatio.voteUpdate (1 / 2 - α) u h) ≤
            (1 - (1 / 2 - α) ^ 2) * DPTheory.HallRatio.potential s c u
```

### `DPTheory.HallRatio.boost_at` (`theorem`, L6720)

```lean
theorem DPTheory.HallRatio.boost_at :
∀ {X : Type} [DecidableEq X] {α : ℝ},
  0 < α →
    α < 1 / 2 →
      ∀ {C H : Set (X → Bool)} {μ : MeasureTheory.Measure ↑H} {δ : ℝ},
        DPTheory.Paper05.IsFracCover C H α δ μ →
          0 ≤ δ →
            ∀ {F : Finset (Finset X)} {c : Finset X → X → Bool} {r : ℕ},
              DPTheory.HallRatio.HallWitness C r F c →
                ∀ (k : ℕ),
                  ∃ G u,
                    G ⊆ F ∧
                      δ ^ k * ↑F.card ≤ ↑G.card ∧
                        ∀ s ∈ G,
                          DPTheory.HallRatio.potential s (c s) u ≤ (1 - (1 / 2 - α) ^ 2) ^ k * ↑r
```

### `DPTheory.HallRatio.hall_cover_at` (`theorem`, L6753)

```lean
theorem DPTheory.HallRatio.hall_cover_at :
∀ {X : Type} [DecidableEq X] {α : ℝ},
  0 < α →
    α < 1 / 2 →
      ∀ {t : ℕ},
        (1 - (1 / 2 - α) ^ 2) ^ t ≤ 1 / 64 →
          ∀ {C H : Set (X → Bool)} {μ : MeasureTheory.Measure ↑H} {δ : ℝ},
            DPTheory.Paper05.IsFracCover C H α δ μ →
              0 < δ →
                ∀ {F : Finset (Finset X)} {c : Finset X → X → Bool} {r : ℕ},
                  DPTheory.HallRatio.HallWitness C r F c → ↑r ≤ 16 * ↑t * -Real.log δ
```

### `DPTheory.HallRatio.majority_error` (`theorem`, L6778)

```lean
theorem DPTheory.HallRatio.majority_error :
∀ {N : ℕ} (t : ℕ) (u : Fin N → Bool) (a : Bool),
  (∑ j, if u j ≠ a then 1 else 0) ≤ ↑N / 3 →
    (∑ s, if DPTheory.HallRatio.majority (u ∘ s) ≠ a then 1 else 0) ≤ ↑N ^ t * (17 / 18) ^ t
```

### `DPTheory.HallRatio.repeated_partition` (`theorem`, L6807)

```lean
theorem DPTheory.HallRatio.repeated_partition :
∀ {X : Type} {C : Set (X → Bool)} {b N n t : ℕ} (E : Fin N → ↑C → Fin (2 ^ b))
  (D : Fin N → Fin (2 ^ b) → X → Bool),
  (∀ (c : ↑C) (x : X), (∑ j, if D j (E j c) x ≠ ↑c x then 1 else 0) ≤ ↑N / 3) →
    ∀ {r α : ℝ},
      0 < r →
        (17 / 18) ^ t ≤ α / 4 →
          ∀ (c : ↑C) (x : Fin n → X),
            ↑N ^ t * Real.exp (-r * (↑n * α / 4)) ≤
              ∑ z,
                1 *
                  Real.exp
                    (-r *
                      ↑(DPTheory.Paper05.empErrCount (fun i => (x i, ↑c (x i))) fun y =>
                          DPTheory.HallRatio.majority fun j => D (z.1 j) (z.2 j) y))
```

### `DPTheory.HallRatio.protocol_private` (`theorem`, L6853)

```lean
theorem DPTheory.HallRatio.protocol_private :
∀ {X : Type} [inst : DecidableEq X] [inst_1 : MeasurableSpace X] [DiscreteMeasurableSpace X]
  {C : Set (X → Bool)} {b t n : ℕ},
  DPTheory.HallRatio.OneWay C b →
    ∀ {ε α β : ℝ},
      0 < ε →
        ε ≤ 1 →
          0 < α →
            0 < β →
              (17 / 18) ^ t ≤ α / 4 →
                ↑t * ↑b * Real.log 2 - Real.log β ≤ ↑n * ε * α / 8 →
                  ∃ A, DPTheory.HallRatio.PACAt C Set.univ n ε α β A
```

### `DPTheory.HallRatio.pac_prior` (`theorem`, L6888)

```lean
theorem DPTheory.HallRatio.pac_prior :
∀ {X : Type} [inst : DecidableEq X] [inst_1 : MeasurableSpace X] {C H : Set (X → Bool)} {n : ℕ}
  {ε α β : ℝ} {A : (Fin n → X × Bool) → MeasureTheory.Measure ↑H},
  DPTheory.HallRatio.PACAt C H n ε α β A →
    ∀ (x : X), ∃ μ, DPTheory.Paper05.IsFracCover C H α ((1 - β) * Real.exp (-(↑n * ε))) μ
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

### `DPTheory.HallRatio.accuracy_lower` (`theorem`, L6964)

```lean
theorem DPTheory.HallRatio.accuracy_lower :
∀ {X : Type} [DecidableEq X] {C H : Set (X → Bool)},
  C.Nontrivial →
    ∀ {α β : ℝ},
      0 < α →
        α < 1 / 2 →
          0 < β →
            β < 1 / 2 →
              ∀ {t : ℕ},
                (1 - (1 / 2 - α) ^ 2) ^ t ≤ 1 / 64 →
                  ∀ {x : ℝ} {μ : MeasureTheory.Measure ↑H},
                    DPTheory.Paper05.IsFracCover C H α ((1 - β) * Real.exp (-x)) μ →
                      DPTheory.HallRatio.HallLE C
                        ((16 * (↑t + 1) * (1 + -Real.log (1 - β) / Real.log (2 * (1 - β))) +
                            1 / Real.log (2 * (1 - β))) *
                          x)
```

### `DPTheory.HallRatio.singleton_accuracy` (`theorem`, L6996)

```lean
theorem DPTheory.HallRatio.singleton_accuracy :
∀ {X : Type} [inst : DecidableEq X] [inst_1 : MeasurableSpace X] (c : X → Bool) {ε α β : ℝ},
  0 < ε →
    0 < α →
      0 < β →
        (∃ A, DPTheory.HallRatio.PACAt {c} Set.univ 0 ε α β A) ∧
          ∃ ν, DPTheory.HallRatio.ListAt {c} Set.univ 1 α β ν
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

### `DPTheory.HallRatio.proper_optimum` (`theorem`, L7084)

```lean
theorem DPTheory.HallRatio.proper_optimum :
∀ {X : Type} (C : Set (X → Bool)) [Fintype ↑C],
  C.Nonempty →
    ∀ {α : ℝ},
      0 ≤ α → ∃ M, IsLeast {r | 1 ≤ r ∧ ∃ μ, DPTheory.Paper05.IsFracCover C C α (1 / r) μ} M
```

### `DPTheory.HallRatio.effective_columns` (`theorem`, L7143)

```lean
theorem DPTheory.HallRatio.effective_columns :
∀ {X : Type} [DecidableEq X] {C : Set (X → Bool)} [Fintype ↑C] {μ : MeasureTheory.Measure ↑C}
  {α δ : ℝ},
  0 ≤ α →
    α < 1 / 2 →
      0 < δ →
        δ ≤ 1 →
          DPTheory.Paper05.IsFracCover C C α δ μ →
            ↑(Set.range fun x j => ↑j x).ncard ≤ Real.exp (720 * (1 / δ) / (1 - 2 * α) ^ 2)
```

### `DPTheory.HallRatio.optimal_proper_floor` (`theorem`, L7165)

```lean
theorem DPTheory.HallRatio.optimal_proper_floor :
∀ {X : Type} [DecidableEq X] (C : Finset (X → Bool)),
  1 < C.card →
    ∀ {α : ℝ},
      0 < α →
        α < 1 / 2 →
          have U := ↑C;
          have L := Real.log ↑C.card;
          ∃ M,
            IsLeast {r | 1 ≤ r ∧ ∃ μ, DPTheory.Paper05.IsFracCover U U α (1 / r) μ} M ∧
              ↑(Set.range fun x j => ↑j x).ncard ≤ Real.exp (720 * M / (1 - 2 * α) ^ 2) ∧
                L ≤ DPTheory.HallRatio.floorFactor α * M * Real.log M ∧
                  Real.log L - Real.log (1 + Real.log L) -
                      (2 + |Real.log (DPTheory.HallRatio.floorFactor α)|) ≤
                    Real.log M
```

### `DPTheory.HallRatio.triple_miss` (`theorem`, L7194)

```lean
theorem DPTheory.HallRatio.triple_miss :
∀ {Y : Type} [inst : MeasurableSpace Y] (μ : MeasureTheory.Measure Y)
  [MeasureTheory.IsProbabilityMeasure μ] (f : Y → Bool) (a : Bool) {u q : ℝ},
  0 ≤ u →
    u ≤ q →
      q < 1 / 2 →
        MeasurableSet {y | f y ≠ a} →
          μ {y | f y ≠ a} ≤ ENNReal.ofReal u →
            have S := {y | DPTheory.HallRatio.tripleVote (f y.1) (f y.2.1) (f y.2.2) ≠ a};
            MeasurableSet S ∧ (μ.prod (μ.prod μ)) S ≤ ENNReal.ofReal (u * (3 * q - 2 * q ^ 2))
```

### `DPTheory.HallRatio.amplify_coin` (`theorem`, L7228)

```lean
theorem DPTheory.HallRatio.amplify_coin :
∀ {X : Type} {C : Set (X → Bool)} {b : ℕ} {q : ℝ},
  0 < q →
    q < 1 / 2 →
      DPTheory.HallRatio.CoinAt C b q →
        ∀ (n : ℕ), DPTheory.HallRatio.CoinAt C (b * 3 ^ n) (q * (3 * q - 2 * q ^ 2) ^ n)
```

### `DPTheory.HallRatio.coin_error_change` (`theorem`, L7252)

```lean
theorem DPTheory.HallRatio.coin_error_change :
∀ {q r : ℝ},
  0 < q →
    q < 1 / 2 →
      0 < r →
        ∃ k,
          0 < k ∧
            ∀ (Y : Type) (C : Set (Y → Bool)) (b : ℕ),
              DPTheory.HallRatio.CoinAt C b q → DPTheory.HallRatio.CoinAt C (b * k) r
```

### `DPTheory.HallRatio.fixed_communication_equivalence` (`theorem`, L7263)

```lean
theorem DPTheory.HallRatio.fixed_communication_equivalence :
∀ (q : ℝ),
  0 < q →
    q < 1 / 2 →
      ∃ U V,
        0 < U ∧
          0 < V ∧
            ∀ (Y : Type) [DecidableEq Y] (C : Set (Y → Bool)),
              C.Nonempty →
                (∀ (B : ℝ),
                    DPTheory.HallRatio.HallLE C B →
                      ∃ b, DPTheory.HallRatio.CoinAt C b q ∧ ↑b ≤ U * B) ∧
                  ∀ (b : ℕ), DPTheory.HallRatio.CoinAt C b q → DPTheory.HallRatio.HallLE C (V * ↑b)
```

### `DPTheory.HallRatio.cd_three_unbounded` (`theorem`, L7292)

```lean
theorem DPTheory.HallRatio.cd_three_unbounded :
∀ (B : ℝ),
  ∃ q,
    ∃ (x : Fact (Nat.Prime q)),
      3 ≤ q ∧
        have C := DPTheory.HallRatio.Lines (ZMod q);
        DPTheory.HallRatio.CDexact C 3 ∧
          ¬DPTheory.HallRatio.HallLE C B ∧
            (∃ (l : DPTheory.HallRatio.ListExists C Set.univ), B < DPTheory.HallRatio.PRDim l) ∧
              (∀ (b : ℕ), DPTheory.HallRatio.PublicCoin C b → B < ↑b) ∧
                ∀ (ε : ℝ),
                  0 < ε →
                    ε ≤ 1 →
                      ∃ (i : DPTheory.HallRatio.Learnable C Set.univ ε),
                        B < ↑(DPTheory.HallRatio.samples i) * ε
```

### `DPTheory.HallRatio.proper_iff_finite_at` (`theorem`, L7316)

```lean
theorem DPTheory.HallRatio.proper_iff_finite_at :
∀ {X : Type} [inst : DecidableEq X] [inst_1 : MeasurableSpace X] [DiscreteMeasurableSpace X]
  {C : Set (X → Bool)},
  C.Nonempty →
    ∀ {ε α β : ℝ},
      0 < ε →
        0 < α →
          α < 1 / 2 → 0 < β → β < 1 → ((∃ n A, DPTheory.HallRatio.PACAt C C n ε α β A) ↔ C.Finite)
```

### `DPTheory.HallRatio.moment_hash_list` (`theorem`, L7330)

```lean
theorem DPTheory.HallRatio.moment_hash_list :
∀ (q : ℕ) [inst : Fact (Nat.Prime q)],
  ∃ ν, DPTheory.HallRatio.ListCover (DPTheory.HallRatio.Lines (ZMod q)) Set.univ (16 * q) ν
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

### `DPTheory.HallRatio.primeAudit` (`theorem`, L7447)

```lean
theorem DPTheory.HallRatio.primeAudit :
Fact (Nat.Prime 257)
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

### `DPTheory.HallRatio.sharp_profile` (`theorem`, L7479)

```lean
theorem DPTheory.HallRatio.sharp_profile :
∀ (m : ℕ),
  0 < m →
    IsGreatest
      {d |
        ∀ (Y : Type) (C : Set (Y → Bool)),
          (∀ (j : ℕ), 3 < j → ¬DPTheory.HallRatio.Saturates C j) →
            DPTheory.HallRatio.Guarantee C m d}
      ((1 / 2) ^ m)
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

## 5. Index of Remaining Public Declarations (1)

| Line | Kind | Declaration |
|---:|---|---|
| L152 | `def` | `DPTheory.HallRatio.instDecidableFits` |
