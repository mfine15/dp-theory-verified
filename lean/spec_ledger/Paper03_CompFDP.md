# Kernel SpecAudit Ledger: `Paper03_CompFDP.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/Paper03_CompFDP.lean` |
| Module | `DPTheory.Papers.Paper03_CompFDP` |
| SHA-256 | `6bd60eaf8989fba028a1c04b26c35ad1fd5f76ec6eaaf3c9ac604a9cdc0e6112` |
| Line Count | 8,445 |
| Total Local Kernel Declarations | 980 |
| User-Visible Declarations | 282 (258 public, 24 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 1 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 6 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 1 |
| Headline Transitive Local Defs Included | 56 / 56 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 7 |
| Negative-Control / Anti-Gaming Theorems | 5 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (78)

### `DPTheory.Paper03.IsContinuousTradeoff` (`def`, L153)

```lean
def DPTheory.Paper03.IsContinuousTradeoff :
(ℝ → ℝ) → Prop
:=
fun f => DPTheory.IsValidTradeoff f ∧ ContinuousOn f (Set.Icc 0 1)
```

### `DPTheory.Paper03.tradeoffModulus` (`def`, L178)

```lean
def DPTheory.Paper03.tradeoffModulus :
(ℝ → ℝ) → ℝ → ℝ
:=
fun f η => f 0 - f η
```

### `DPTheory.Paper03.IsPolyBounded` (`def`, L340)

```lean
def DPTheory.Paper03.IsPolyBounded :
(ℕ → ℝ) → Prop
:=
fun g => ∃ C d, 0 < C ∧ ∀ (κ : ℕ), g κ ≤ C * (↑κ + 1) ^ d
```

### `DPTheory.Paper03.IsNegligible` (`def`, L345)

```lean
def DPTheory.Paper03.IsNegligible :
(ℕ → ℝ) → Prop
:=
fun ν => ∀ (d : ℕ), ∃ K, ∀ κ ≥ K, ν κ ≤ 1 / (↑κ + 1) ^ d
```

### `DPTheory.Paper03.HasPolyLogInvModulus` (`def`, L350)

```lean
def DPTheory.Paper03.HasPolyLogInvModulus :
(ℕ → ℕ) → (ℕ → ℕ → ℝ → ℝ) → Prop
:=
fun k fs =>
  ∀ (d : ℕ),
    ∃ R,
      (∀ (κ : ℕ), 0 < R κ) ∧
        DPTheory.Paper03.IsPolyBounded R ∧
          ∀ (κ : ℕ) (j : Fin (k κ)),
            DPTheory.Paper03.tradeoffModulus (fs κ ↑j) (Real.exp (-R κ)) ≤ 1 / (↑κ + 1) ^ d
```

### `DPTheory.Paper03.bernMeasure` (`def`, L418)

```lean
def DPTheory.Paper03.bernMeasure :
ℝ → MeasureTheory.Measure Bool
:=
fun p =>
  ENNReal.ofReal p • MeasureTheory.Measure.dirac true +
    ENNReal.ofReal (1 - p) • MeasureTheory.Measure.dirac false
```

### `DPTheory.Paper03.BinaryObserver` (`structure`, L530)

```lean
structure DPTheory.Paper03.BinaryObserver : (Y : Type u_1) → [MeasurableSpace Y] → Type u_1 where
  .acceptProb : {Y : Type u_1} → [inst : MeasurableSpace Y] → DPTheory.Paper03.BinaryObserver Y → Y → ℝ
  .measurable_acceptProb : ∀ {Y : Type u_1} [inst : MeasurableSpace Y] (self : DPTheory.Paper03.BinaryObserver Y),
  Measurable self.acceptProb
  .acceptProb_mem_Icc : ∀ {Y : Type u_1} [inst : MeasurableSpace Y] (self : DPTheory.Paper03.BinaryObserver Y) (y : Y),
  self.acceptProb y ∈ Set.Icc 0 1
```

### `DPTheory.Paper03.BinaryObserver.compl` (`def`, L538)

```lean
def DPTheory.Paper03.BinaryObserver.compl :
{Y : Type u_1} →
  [inst : MeasurableSpace Y] → DPTheory.Paper03.BinaryObserver Y → DPTheory.Paper03.BinaryObserver Y
:=
fun {Y} [MeasurableSpace Y] D =>
  { acceptProb := fun y => 1 - D.acceptProb y, measurable_acceptProb := ⋯, acceptProb_mem_Icc := ⋯ }
```

### `DPTheory.Paper03.BinaryObserver.prob` (`def`, L546)

```lean
def DPTheory.Paper03.BinaryObserver.prob :
{Y : Type u_1} →
  [inst : MeasurableSpace Y] → DPTheory.Paper03.BinaryObserver Y → MeasureTheory.Measure Y → ℝ
:=
fun {Y} [MeasurableSpace Y] D μ => ∫ (y : Y), D.acceptProb y ∂μ
```

### `DPTheory.Paper03.BinaryObserver.pushMeasure` (`def`, L574)

```lean
def DPTheory.Paper03.BinaryObserver.pushMeasure :
{Y : Type u_1} →
  [inst : MeasurableSpace Y] →
    DPTheory.Paper03.BinaryObserver Y → MeasureTheory.Measure Y → MeasureTheory.Measure Bool
:=
fun {Y} [MeasurableSpace Y] D μ => DPTheory.Paper03.bernMeasure (D.prob μ)
```

### `DPTheory.Paper03.BinaryObserver.toKernel` (`def`, L579)

```lean
def DPTheory.Paper03.BinaryObserver.toKernel :
{Y : Type u_1} →
  [inst : MeasurableSpace Y] → DPTheory.Paper03.BinaryObserver Y → Y → MeasureTheory.Measure Bool
:=
fun {Y} [MeasurableSpace Y] D y => DPTheory.Paper03.bernMeasure (D.acceptProb y)
```

### `DPTheory.Paper03.CompFDP` (`def`, L729)

```lean
def DPTheory.Paper03.CompFDP :
{Y : ℕ → Type u_1} →
  [inst : (κ : ℕ) → MeasurableSpace (Y κ)] →
    Set ((κ : ℕ) → DPTheory.Paper03.BinaryObserver (Y κ)) →
      ((κ : ℕ) → MeasureTheory.Measure (Y κ)) →
        ((κ : ℕ) → MeasureTheory.Measure (Y κ)) → (ℕ → ℝ → ℝ) → Prop
:=
fun {Y} [(κ : ℕ) → MeasurableSpace (Y κ)] O P Q f =>
  ∀ D ∈ O,
    ∃ ν,
      (∀ (κ : ℕ), 0 ≤ ν κ) ∧
        DPTheory.Paper03.IsNegligible ν ∧
          ∀ (κ : ℕ),
            ∀ α ∈ Set.Icc 0 1,
              max 0 (f κ α - ν κ) ≤
                DPTheory.tradeoffFn ((D κ).pushMeasure (P κ)) ((D κ).pushMeasure (Q κ)) α
```

### `DPTheory.Paper03.observerTradeoff` (`def`, L814)

```lean
def DPTheory.Paper03.observerTradeoff :
{Y : Type u_1} →
  {Z : Type u_2} →
    [inst : MeasurableSpace Y] →
      [inst_1 : MeasurableSpace Z] →
        Set (Y → MeasureTheory.Measure Z) →
          MeasureTheory.Measure Y → MeasureTheory.Measure Y → ℝ → ℝ
:=
fun {Y} {Z} [MeasurableSpace Y] [MeasurableSpace Z] O P Q α =>
  sInf {r | ∃ K ∈ O, r = DPTheory.tradeoffFn (P.bind K) (Q.bind K) α}
```

### `DPTheory.Paper03.bernoulliMixKernel` (`def`, L820)

```lean
def DPTheory.Paper03.bernoulliMixKernel :
{Y : Type u_1} →
  {Z : Type u_2} →
    [inst : MeasurableSpace Z] →
      (Y → MeasureTheory.Measure Z) →
        (Y → MeasureTheory.Measure Z) → ℝ → Y → MeasureTheory.Measure (Bool × Z)
:=
fun {Y} {Z} [MeasurableSpace Z] K₁ K₂ w y =>
  ENNReal.ofReal w • (MeasureTheory.Measure.dirac true).prod (K₁ y) +
    ENNReal.ofReal (1 - w) • (MeasureTheory.Measure.dirac false).prod (K₂ y)
```

### `DPTheory.Paper03.IsBernoulliMixtureClosed` (`def`, L994)

```lean
def DPTheory.Paper03.IsBernoulliMixtureClosed :
{Y : Type u_1} →
  {Z : Type u_2} →
    [MeasurableSpace Y] → [inst : MeasurableSpace Z] → Set (Y → MeasureTheory.Measure Z) → Prop
:=
fun {Y} {Z} [MeasurableSpace Y] [MeasurableSpace Z] O =>
  ∀ K₁ ∈ O,
    ∀ K₂ ∈ O,
      ∀ w ∈ Set.Icc 0 1,
        ∃ K ∈ O,
          ∃ dec,
            Measurable dec ∧
              ∀ (y : Y),
                MeasureTheory.Measure.map dec (K y) = DPTheory.Paper03.bernoulliMixKernel K₁ K₂ w y
```

### `DPTheory.Paper03.idTradeoff` (`def`, L1180)

```lean
def DPTheory.Paper03.idTradeoff :
ℝ → ℝ
:=
fun t => 1 - t
```

### `DPTheory.Paper03.canonicalStieltjes` (`def`, L1193)

```lean
def DPTheory.Paper03.canonicalStieltjes :
(f : ℝ → ℝ) → DPTheory.Paper03.IsContinuousTradeoff f → StieltjesFunction ℝ
:=
fun f hf =>
  { toFun := fun x => if x < 0 then 0 else if x ≤ 1 then 1 - f x else 1, mono' := ⋯,
    right_continuous' := ⋯ }
```

### `DPTheory.Paper03.canonicalQ` (`def`, L1297)

```lean
def DPTheory.Paper03.canonicalQ :
(f : ℝ → ℝ) → DPTheory.Paper03.IsContinuousTradeoff f → MeasureTheory.Measure ℝ
:=
fun f hf => (DPTheory.Paper03.canonicalStieltjes f hf).measure
```

### `DPTheory.Paper03.canonicalP` (`def`, L1302)

```lean
def DPTheory.Paper03.canonicalP :
MeasureTheory.Measure ℝ
:=
DPTheory.Paper03.canonicalQ DPTheory.Paper03.idTradeoff DPTheory.Paper03.isContinuousTradeoff_id
```

### `DPTheory.Paper03.tensorTradeoff` (`def`, L1802)

```lean
def DPTheory.Paper03.tensorTradeoff :
(k : ℕ) →
  (fs : Fin k → ℝ → ℝ) → (∀ (j : Fin k), DPTheory.Paper03.IsContinuousTradeoff (fs j)) → ℝ → ℝ
:=
fun k fs hfs α =>
  DPTheory.tradeoffFn (MeasureTheory.Measure.pi fun x => DPTheory.Paper03.canonicalP)
    (MeasureTheory.Measure.pi fun j => DPTheory.Paper03.canonicalQ (fs j) ⋯) α
```

### `DPTheory.Paper03.stdNormalCDF` (`def`, L2035)

```lean
def DPTheory.Paper03.stdNormalCDF :
ℝ → ℝ
:=
fun x => (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic x)
```

### `DPTheory.Paper03.gaussianTradeoff` (`def`, L2039)

```lean
def DPTheory.Paper03.gaussianTradeoff :
ℝ → ℝ → ℝ
:=
fun μ α =>
  DPTheory.tradeoffFn (ProbabilityTheory.gaussianReal 0 1) (ProbabilityTheory.gaussianReal μ 1) α
```

### `DPTheory.Paper03.pmfExpect` (`def`, L3025)

```lean
def DPTheory.Paper03.pmfExpect :
{Y : Type u_1} → [Fintype Y] → PMF Y → (Y → ℝ) → ℝ
:=
fun {Y} [Fintype Y] P g => ∑ y, (P y).toReal * g y
```

### `DPTheory.Paper03.pmfTailProb` (`def`, L3029)

```lean
def DPTheory.Paper03.pmfTailProb :
{Y : Type u_1} → [Fintype Y] → PMF Y → (Y → ℝ) → ℝ → ℝ
:=
fun {Y} [Fintype Y] P E t => ∑ y, if t < E y then (P y).toReal else 0
```

### `DPTheory.Paper03.pmfLeProb` (`def`, L3033)

```lean
def DPTheory.Paper03.pmfLeProb :
{Y : Type u_1} → [Fintype Y] → PMF Y → (Y → ℝ) → ℝ → ℝ
:=
fun {Y} [Fintype Y] P E t => ∑ y, if E y ≤ t then (P y).toReal else 0
```

### `DPTheory.Paper03.pmfBoolProb` (`def`, L3037)

```lean
def DPTheory.Paper03.pmfBoolProb :
{Y : Type u_1} → [Fintype Y] → PMF Y → (Y → Bool) → ℝ
:=
fun {Y} [Fintype Y] P C => ∑ y, if C y = true then (P y).toReal else 0
```

### `DPTheory.Paper03.scoreMax` (`def`, L3131)

```lean
def DPTheory.Paper03.scoreMax :
{Y : Type u_1} → [Fintype Y] → [Nonempty Y] → (Y → ℝ) → ℝ
:=
fun {Y} [Fintype Y] [Nonempty Y] E => Finset.univ.sup' ⋯ E
```

### `DPTheory.Paper03.bathtubOrder` (`def`, L3144)

```lean
def DPTheory.Paper03.bathtubOrder :
{Y : Type u_1} → [inst : Fintype Y] → (Y → ℝ) → Fin (Fintype.card Y) ≃ Y
:=
fun {Y} [Fintype Y] E =>
  have e := (Fintype.equivFin Y).symm;
  Equiv.trans (Tuple.sort fun i => OrderDual.toDual (E (e i))) e
```

### `DPTheory.Paper03.bathtubPrefix` (`def`, L3162)

```lean
def DPTheory.Paper03.bathtubPrefix :
{Y : Type u_1} → [Fintype Y] → PMF Y → (Y → ℝ) → ℕ → ℝ
:=
fun {Y} [Fintype Y] P E r => ∑ i with ↑i < r, (P ((DPTheory.Paper03.bathtubOrder E) i)).toReal
```

### `DPTheory.Paper03.bathtubWeight` (`def`, L3207)

```lean
def DPTheory.Paper03.bathtubWeight :
{Y : Type u_1} → [inst : Fintype Y] → PMF Y → (ℝ → ℝ) → (Y → ℝ) → Fin (Fintype.card Y) → ℝ
:=
fun {Y} [Fintype Y] P f E i =>
  if ↑i = 0 then 1 - f (DPTheory.Paper03.bathtubPrefix P E 1)
  else f (DPTheory.Paper03.bathtubPrefix P E ↑i) - f (DPTheory.Paper03.bathtubPrefix P E (↑i + 1))
```

### `DPTheory.Paper03.bathtubPMF` (`def`, L3260)

```lean
def DPTheory.Paper03.bathtubPMF :
{Y : Type u_1} →
  [Fintype Y] → [Nonempty Y] → PMF Y → (f : ℝ → ℝ) → DPTheory.IsValidTradeoff f → (Y → ℝ) → PMF Y
:=
fun {Y} [Fintype Y] [Nonempty Y] P f hf E =>
  PMF.ofFintype
    (fun y =>
      ENNReal.ofReal
        (DPTheory.Paper03.bathtubWeight P f E ((DPTheory.Paper03.bathtubOrder E).symm y)))
    ⋯
```

### `DPTheory.Paper03.boolToReal` (`def`, L3737)

```lean
def DPTheory.Paper03.boolToReal :
Bool → ℝ
:=
fun b => if b = true then 1 else 0
```

### `DPTheory.Paper03.scoreOfCircuit` (`def`, L3748)

```lean
def DPTheory.Paper03.scoreOfCircuit :
{Y : Type u_1} →
  {Ω : Type u_2} → [inst : MeasurableSpace Ω] → (Y → Ω → Bool) → MeasureTheory.Measure Ω → Y → ℝ
:=
fun {Y} {Ω} [MeasurableSpace Ω] B μ y => ∫ (ω : Ω), DPTheory.Paper03.boolToReal (B y ω) ∂μ
```

### `DPTheory.Paper03.empiricalScore` (`def`, L3768)

```lean
def DPTheory.Paper03.empiricalScore :
{Y : Type u_1} → {Ω : Type u_2} → (Y → Ω → Bool) → (M : ℕ) → Y → (Fin M → Ω) → ℝ
:=
fun {Y} {Ω} B M y ρ => (∑ m, DPTheory.Paper03.boolToReal (B y (ρ m))) / ↑M
```

### `DPTheory.Paper03.thresholdCircuit` (`def`, L3773)

```lean
def DPTheory.Paper03.thresholdCircuit :
{Y : Type u_1} → {Ω : Type u_2} → (Y → Ω → Bool) → (M : ℕ) → (Fin M → Ω) → ℕ → Y → Bool
:=
fun {Y} {Ω} B M ρ τ y => decide (τ ≤ {m | B y (ρ m) = true}.card)
```

### `DPTheory.Paper03.adaptiveTranscriptPMF` (`def`, L4745)

```lean
def DPTheory.Paper03.adaptiveTranscriptPMF :
{Y : Type u_1} → ((j : ℕ) → (Fin j → Y) → PMF Y) → (k : ℕ) → PMF (Fin k → Y)
:=
fun {Y} P x => Nat.brecOn x (DPTheory.Paper03.adaptiveTranscriptPMF._f P)
```

### `DPTheory.Paper03.suffixRun` (`def`, L5178)

```lean
def DPTheory.Paper03.suffixRun :
{Y : Type u_1} → ((j : ℕ) → (Fin j → Y) → PMF Y) → (r d : ℕ) → (Fin r → Y) → PMF (Fin (r + d) → Y)
:=
fun {Y} Q x x_1 x_2 =>
  Nat.brecOn (motive := fun x => (x_3 : ℕ) → (Fin x_3 → Y) → PMF (Fin (x_3 + x) → Y)) x_1
    (DPTheory.Paper03.suffixRun._f Q) x x_2
```

### `DPTheory.Paper03.hybridKernel` (`def`, L5240)

```lean
def DPTheory.Paper03.hybridKernel :
{Y : Type u_1} →
  ((r : ℕ) → (Fin r → Y) → PMF Y) →
    ((r : ℕ) → (Fin r → Y) → PMF Y) → ℕ → (r : ℕ) → (Fin r → Y) → PMF Y
:=
fun {Y} Q' Q j r => if r < j then Q' r else Q r
```

### `DPTheory.Paper03.realSuffixScore` (`def`, L5246)

```lean
def DPTheory.Paper03.realSuffixScore :
{Y : Type u_1} →
  [Fintype Y] →
    ((r : ℕ) → (Fin r → Y) → PMF Y) →
      (k : ℕ) → {j : ℕ} → j < k → ((Fin k → Y) → ℝ) → (Fin j → Y) → Y → ℝ
:=
fun {Y} [Fintype Y] Q k {j} hj φ y_lt y =>
  DPTheory.Paper03.pmfExpect (DPTheory.Paper03.suffixRun Q (j + 1) (k - (j + 1)) (Fin.snoc y_lt y))
    fun z => φ (z ∘ Fin.cast ⋯)
```

### `DPTheory.Paper03.hybridBathtubKernels` (`def`, L5348)

```lean
def DPTheory.Paper03.hybridBathtubKernels :
{Y : Type u_1} →
  [Fintype Y] →
    [Nonempty Y] →
      ((r : ℕ) → (Fin r → Y) → PMF Y) →
        ((r : ℕ) → (Fin r → Y) → PMF Y) →
          (k : ℕ) →
            (fs : ℕ → ℝ → ℝ) →
              (∀ (j : ℕ), DPTheory.Paper03.IsContinuousTradeoff (fs j)) →
                ((Fin k → Y) → ℝ) → (j : ℕ) → (Fin j → Y) → PMF Y
:=
fun {Y} [Fintype Y] [Nonempty Y] P Q k fs hfs φ j y_lt =>
  if hj : j < k then
    DPTheory.Paper03.bathtubPMF (P j y_lt) (fs j) ⋯ (DPTheory.Paper03.realSuffixScore Q k hj φ y_lt)
  else P j y_lt
```

### `DPTheory.Paper03.CircuitCostModel` (`structure`, L5815)

```lean
structure DPTheory.Paper03.CircuitCostModel : (ℕ → Type) → Type where
  .size : {Y : ℕ → Type} → DPTheory.Paper03.CircuitCostModel Y → (κ : ℕ) → (Y κ → Bool) → ℝ
  .c : {Y : ℕ → Type} → DPTheory.Paper03.CircuitCostModel Y → ℝ
  .hc : ∀ {Y : ℕ → Type} (self : DPTheory.Paper03.CircuitCostModel Y), 0 < self.c
  .d_thr : {Y : ℕ → Type} → DPTheory.Paper03.CircuitCostModel Y → ℕ
  .size_nonneg : ∀ {Y : ℕ → Type} (self : DPTheory.Paper03.CircuitCostModel Y) (κ : ℕ) (f : Y κ → Bool),
  0 ≤ self.size κ f
  .size_false_le : ∀ {Y : ℕ → Type} (self : DPTheory.Paper03.CircuitCostModel Y) (κ : ℕ),
  (self.size κ fun x => false) ≤ self.c
  .size_threshold_le : ∀ {Y : ℕ → Type} (self : DPTheory.Paper03.CircuitCostModel Y) (κ M : ℕ) (b : Fin M → Y κ → Bool)
  (τ : ℕ),
  (self.size κ fun y => decide (τ ≤ {m | b m y = true}.card)) ≤
    self.c * (∑ m, self.size κ (b m) + ↑M ^ self.d_thr + 1)
```

### `DPTheory.Paper03.PolySizeCircuits` (`def`, L5832)

```lean
def DPTheory.Paper03.PolySizeCircuits :
{Y : ℕ → Type} → DPTheory.Paper03.CircuitCostModel Y → Set ((κ : ℕ) → Y κ → Bool)
:=
fun {Y} cost => {C | DPTheory.Paper03.IsPolyBounded fun κ => cost.size κ (C κ)}
```

### `DPTheory.Paper03.SuffixMechanismSamplers` (`structure`, L5889)

```lean
structure DPTheory.Paper03.SuffixMechanismSamplers : (Y : ℕ → Type) →
  [(κ : ℕ) → Fintype (Y κ)] →
    [inst : (κ : ℕ) → MeasurableSpace (Y κ)] →
      [∀ (κ : ℕ), DiscreteMeasurableSpace (Y κ)] → ((κ r : ℕ) → (Fin r → Y κ) → PMF (Y κ)) → Type 1 where
  .Ω : {Y : ℕ → Type} →
  [inst : (κ : ℕ) → Fintype (Y κ)] →
    [inst_1 : (κ : ℕ) → MeasurableSpace (Y κ)] →
      [inst_2 : ∀ (κ : ℕ), DiscreteMeasurableSpace (Y κ)] →
        {Q : (κ r : ℕ) → (Fin r → Y κ) → PMF (Y κ)} →
          DPTheory.Paper03.SuffixMechanismSamplers Y Q → ℕ → ℕ → Type
  .instM : {Y : ℕ → Type} →
  [inst : (κ : ℕ) → Fintype (Y κ)] →
    [inst_1 : (κ : ℕ) → MeasurableSpace (Y κ)] →
      [inst_2 : ∀ (κ : ℕ), DiscreteMeasurableSpace (Y κ)] →
        {Q : (κ r : ℕ) → (Fin r → Y κ) → PMF (Y κ)} →
          (self : DPTheory.Paper03.SuffixMechanismSamplers Y Q) →
            (κ r : ℕ) → MeasurableSpace (self.Ω κ r)
  .μ : {Y : ℕ → Type} →
  [inst : (κ : ℕ) → Fintype (Y κ)] →
    [inst_1 : (κ : ℕ) → MeasurableSpace (Y κ)] →
      [inst_2 : ∀ (κ : ℕ), DiscreteMeasurableSpace (Y κ)] →
        {Q : (κ r : ℕ) → (Fin r → Y κ) → PMF (Y κ)} →
          (self : DPTheory.Paper03.SuffixMechanismSamplers Y Q) →
            (κ r : ℕ) → MeasureTheory.Measure (self.Ω κ r)
  .instP : ∀ {Y : ℕ → Type} [inst : (κ : ℕ) → Fintype (Y κ)] [inst_1 : (κ : ℕ) → MeasurableSpace (Y κ)]
  [inst_2 : ∀ (κ : ℕ), DiscreteMeasurableSpace (Y κ)] {Q : (κ r : ℕ) → (Fin r → Y κ) → PMF (Y κ)}
  (self : DPTheory.Paper03.SuffixMechanismSamplers Y Q) (κ r : ℕ),
  MeasureTheory.IsProbabilityMeasure (self.μ κ r)
  .sample : {Y : ℕ → Type} →
  [inst : (κ : ℕ) → Fintype (Y κ)] →
    [inst_1 : (κ : ℕ) → MeasurableSpace (Y κ)] →
      [inst_2 : ∀ (κ : ℕ), DiscreteMeasurableSpace (Y κ)] →
        {Q : (κ r : ℕ) → (Fin r → Y κ) → PMF (Y κ)} →
          (self : DPTheory.Paper03.SuffixMechanismSamplers Y Q) →
            (κ r : ℕ) → (Fin (r + 1) → Y κ) → self.Ω κ r → Y κ
  .measurable_sample : ∀ {Y : ℕ → Type} [inst : (κ : ℕ) → Fintype (Y κ)] [inst_1 : (κ : ℕ) → MeasurableSpace (Y κ)]
  [inst_2 : ∀ (κ : ℕ), DiscreteMeasurableSpace (Y κ)] {Q : (κ r : ℕ) → (Fin r → Y κ) → PMF (Y κ)}
  (self : DPTheory.Paper03.SuffixMechanismSamplers Y Q) (κ r : ℕ) (z : Fin (r + 1) → Y κ),
  Measurable (self.sample κ r z)
  .law_sample : ∀ {Y : ℕ → Type} [inst : (κ : ℕ) → Fintype (Y κ)] [inst_1 : (κ : ℕ) → MeasurableSpace (Y κ)]
  [inst_2 : ∀ (κ : ℕ), DiscreteMeasurableSpace (Y κ)] {Q : (κ r : ℕ) → (Fin r → Y κ) → PMF (Y κ)}
  (self : DPTheory.Paper03.SuffixMechanismSamplers Y Q) (κ r : ℕ) (z : Fin (r + 1) → Y κ),
  MeasureTheory.Measure.map (self.sample κ r z) (self.μ κ r) = (Q κ (r + 1) z).toMeasure
```

### `DPTheory.Paper03.SuffixMechanismSamplers.runSuffix` (`def`, L5915)

```lean
def DPTheory.Paper03.SuffixMechanismSamplers.runSuffix :
{Y : ℕ → Type} →
  [inst : (κ : ℕ) → Fintype (Y κ)] →
    [inst_1 : (κ : ℕ) → MeasurableSpace (Y κ)] →
      [inst_2 : ∀ (κ : ℕ), DiscreteMeasurableSpace (Y κ)] →
        {Q : (κ r : ℕ) → (Fin r → Y κ) → PMF (Y κ)} →
          (sam : DPTheory.Paper03.SuffixMechanismSamplers Y Q) →
            (κ r d : ℕ) →
              (Fin (r + 1) → Y κ) → ((i : Fin d) → sam.Ω κ (r + ↑i)) → Fin (r + 1 + d) → Y κ
:=
fun {Y} [(κ : ℕ) → Fintype (Y κ)] [(κ : ℕ) → MeasurableSpace (Y κ)]
    [∀ (κ : ℕ), DiscreteMeasurableSpace (Y κ)] {Q} sam κ r x x_1 x_2 =>
  Nat.brecOn (motive := fun x =>
    (Fin (r + 1) → Y κ) → ((i : Fin x) → sam.Ω κ (r + ↑i)) → Fin (r + 1 + x) → Y κ) x
    (DPTheory.Paper03.SuffixMechanismSamplers.runSuffix._f sam κ r) x_1 x_2
```

### `DPTheory.Paper03.realSuffixCircuit` (`def`, L6085)

```lean
def DPTheory.Paper03.realSuffixCircuit :
{Y : ℕ → Type} →
  [inst : (κ : ℕ) → Fintype (Y κ)] →
    [inst_1 : (κ : ℕ) → MeasurableSpace (Y κ)] →
      [inst_2 : ∀ (κ : ℕ), DiscreteMeasurableSpace (Y κ)] →
        {k : ℕ → ℕ} →
          {Q : (κ r : ℕ) → (Fin r → Y κ) → PMF (Y κ)} →
            (sam : DPTheory.Paper03.SuffixMechanismSamplers Y Q) →
              {Ω_D : ℕ → Type} →
                ((κ : ℕ) → (Fin (k κ) → Y κ) → Ω_D κ → Bool) →
                  (κ : ℕ) →
                    (j : Fin (k κ)) →
                      (Fin ↑j → Y κ) →
                        Y κ → ((i : Fin (k κ - (↑j + 1))) → sam.Ω κ (↑j + ↑i)) × Ω_D κ → Bool
:=
fun {Y} [(κ : ℕ) → Fintype (Y κ)] [(κ : ℕ) → MeasurableSpace (Y κ)]
    [∀ (κ : ℕ), DiscreteMeasurableSpace (Y κ)] {k} {Q} sam {Ω_D} D_circ κ j y_lt y ω =>
  D_circ κ (sam.runSuffix κ (↑j) (k κ - (↑j + 1)) (Fin.snoc y_lt y) ω.1 ∘ Fin.cast ⋯) ω.2
```

### `DPTheory.Paper03.BoolGate` (`inductive`, L6382)

```lean
inductive DPTheory.Paper03.BoolGate : Type
  | DPTheory.Paper03.BoolGate.const : Bool → DPTheory.Paper03.BoolGate
  | DPTheory.Paper03.BoolGate.not : ℕ → DPTheory.Paper03.BoolGate
  | DPTheory.Paper03.BoolGate.and : ℕ → ℕ → DPTheory.Paper03.BoolGate
  | DPTheory.Paper03.BoolGate.or : ℕ → ℕ → DPTheory.Paper03.BoolGate
  | DPTheory.Paper03.BoolGate.xor : ℕ → ℕ → DPTheory.Paper03.BoolGate
```

### `DPTheory.Paper03.evalGate` (`def`, L6398)

```lean
def DPTheory.Paper03.evalGate :
(ℕ → Bool) → DPTheory.Paper03.BoolGate → Bool
:=
fun v x =>
  match x with
  | DPTheory.Paper03.BoolGate.const b => b
  | DPTheory.Paper03.BoolGate.not w => !v w
  | DPTheory.Paper03.BoolGate.and w₁ w₂ => v w₁ && v w₂
  | DPTheory.Paper03.BoolGate.or w₁ w₂ => v w₁ || v w₂
  | DPTheory.Paper03.BoolGate.xor w₁ w₂ => v w₁ ^^ v w₂
```

### `DPTheory.Paper03.evalWire` (`def`, L6405)

```lean
def DPTheory.Paper03.evalWire :
{n : ℕ} → (Fin n → Bool) → List DPTheory.Paper03.BoolGate → ℕ → Bool
:=
fun {n} x x_1 x_2 =>
  List.brecOn (motive := fun x => ℕ → Bool) x_1 (DPTheory.Paper03.evalWire._f x) x_2
```

### `DPTheory.Paper03.GateWF` (`def`, L6410)

```lean
def DPTheory.Paper03.GateWF :
ℕ → DPTheory.Paper03.BoolGate → Prop
:=
fun limit x =>
  match x with
  | DPTheory.Paper03.BoolGate.const b => True
  | DPTheory.Paper03.BoolGate.not w => w < limit
  | DPTheory.Paper03.BoolGate.and w₁ w₂ => w₁ < limit ∧ w₂ < limit
  | DPTheory.Paper03.BoolGate.or w₁ w₂ => w₁ < limit ∧ w₂ < limit
  | DPTheory.Paper03.BoolGate.xor w₁ w₂ => w₁ < limit ∧ w₂ < limit
```

### `DPTheory.Paper03.DagWF` (`def`, L6417)

```lean
def DPTheory.Paper03.DagWF :
ℕ → List DPTheory.Paper03.BoolGate → Prop
:=
fun n x => List.brecOn x (DPTheory.Paper03.DagWF._f n)
```

### `DPTheory.Paper03.BoolCircuit` (`structure`, L6512)

```lean
structure DPTheory.Paper03.BoolCircuit : ℕ → Type where
  .gates : {n : ℕ} → DPTheory.Paper03.BoolCircuit n → List DPTheory.Paper03.BoolGate
  .out : {n : ℕ} → DPTheory.Paper03.BoolCircuit n → ℕ
  .wf_gates : ∀ {n : ℕ} (self : DPTheory.Paper03.BoolCircuit n), DPTheory.Paper03.DagWF n self.gates
  .wf_out : ∀ {n : ℕ} (self : DPTheory.Paper03.BoolCircuit n), self.out < n + self.gates.length
```

### `DPTheory.Paper03.BoolCircuit.size` (`def`, L6519)

```lean
def DPTheory.Paper03.BoolCircuit.size :
{n : ℕ} → DPTheory.Paper03.BoolCircuit n → ℕ
:=
fun {n} C => C.gates.length
```

### `DPTheory.Paper03.BoolCircuit.eval` (`def`, L6520)

```lean
def DPTheory.Paper03.BoolCircuit.eval :
{n : ℕ} → DPTheory.Paper03.BoolCircuit n → (Fin n → Bool) → Bool
:=
fun {n} C x => DPTheory.Paper03.evalWire x C.gates C.out
```

### `DPTheory.Paper03.MultiBoolCircuit` (`structure`, L6523)

```lean
structure DPTheory.Paper03.MultiBoolCircuit : ℕ → ℕ → Type where
  .gates : {n m : ℕ} → DPTheory.Paper03.MultiBoolCircuit n m → List DPTheory.Paper03.BoolGate
  .outs : {n m : ℕ} → DPTheory.Paper03.MultiBoolCircuit n m → Fin m → ℕ
  .wf_gates : ∀ {n m : ℕ} (self : DPTheory.Paper03.MultiBoolCircuit n m), DPTheory.Paper03.DagWF n self.gates
  .wf_outs : ∀ {n m : ℕ} (self : DPTheory.Paper03.MultiBoolCircuit n m) (i : Fin m),
  self.outs i < n + self.gates.length
```

### `DPTheory.Paper03.MultiBoolCircuit.size` (`def`, L6531)

```lean
def DPTheory.Paper03.MultiBoolCircuit.size :
{n m : ℕ} → DPTheory.Paper03.MultiBoolCircuit n m → ℕ
:=
fun {n m} C => C.gates.length
```

### `DPTheory.Paper03.MultiBoolCircuit.eval` (`def`, L6532)

```lean
def DPTheory.Paper03.MultiBoolCircuit.eval :
{n m : ℕ} → DPTheory.Paper03.MultiBoolCircuit n m → (Fin n → Bool) → Fin m → Bool
:=
fun {n m} C x i => DPTheory.Paper03.evalWire x C.gates (C.outs i)
```

### `DPTheory.Paper03.minBoolCircuitSize` (`def`, L6882)

```lean
def DPTheory.Paper03.minBoolCircuitSize :
{n : ℕ} → ((Fin n → Bool) → Bool) → ℝ
:=
fun {n} f => ↑(Nat.find ⋯)
```

### `DPTheory.Paper03.boolCircuitCostModel` (`def`, L6903)

```lean
def DPTheory.Paper03.boolCircuitCostModel :
(ℓ : ℕ → ℕ) → DPTheory.Paper03.CircuitCostModel fun κ => Fin (ℓ κ) → Bool
:=
fun ℓ =>
  { size := fun x f => DPTheory.Paper03.minBoolCircuitSize f, c := 2,
    hc := DPTheory.Paper03.boolCircuitCostModel._proof_1, d_thr := 2, size_nonneg := ⋯,
    size_false_le := ⋯, size_threshold_le := ⋯ }
```

### `DPTheory.Paper03.splitFlatIdx` (`def`, L6943)

```lean
def DPTheory.Paper03.splitFlatIdx :
{a ℓ : ℕ} → Fin (a * ℓ) → Fin a × Fin ℓ
:=
fun {a ℓ} idx =>
  have hℓ := ⋯;
  (⟨↑idx / ℓ, ⋯⟩, ⟨↑idx % ℓ, ⋯⟩)
```

### `DPTheory.Paper03.flattenTranscript` (`def`, L7086)

```lean
def DPTheory.Paper03.flattenTranscript :
{a ℓ : ℕ} → (Fin a → Fin ℓ → Bool) → Fin (a * ℓ) → Bool
:=
fun {a ℓ} z idx => z (DPTheory.Paper03.splitFlatIdx idx).1 (DPTheory.Paper03.splitFlatIdx idx).2
```

### `DPTheory.Paper03.RandPolyBoolCircuits` (`def`, L7101)

```lean
def DPTheory.Paper03.RandPolyBoolCircuits :
(k ℓ : ℕ → ℕ) → Set ((κ : ℕ) → DPTheory.Paper03.BinaryObserver (Fin (k κ) → Fin (ℓ κ) → Bool))
:=
fun k ℓ =>
  {D |
    ∃ Ω x μ,
      ∃ (_ : ∀ (κ : ℕ), MeasureTheory.IsProbabilityMeasure (μ κ)),
        ∃ C S,
          (∀ (κ : ℕ) (z : Fin (k κ) → Fin (ℓ κ) → Bool),
              Measurable fun ω => (C κ ω).eval (DPTheory.Paper03.flattenTranscript z)) ∧
            (∀ (κ : ℕ) (z : Fin (k κ) → Fin (ℓ κ) → Bool),
                (D κ).acceptProb z =
                  ∫ (ω : Ω κ),
                    DPTheory.Paper03.boolToReal
                      ((C κ ω).eval (DPTheory.Paper03.flattenTranscript z)) ∂μ κ) ∧
              (∀ (κ : ℕ), 0 ≤ S κ) ∧
                DPTheory.Paper03.IsPolyBounded S ∧ ∀ (κ : ℕ) (ω : Ω κ), ↑(C κ ω).size ≤ S κ}
```

### `DPTheory.Paper03.BoolCircuitSuffixSamplers` (`structure`, L7112)

```lean
structure DPTheory.Paper03.BoolCircuitSuffixSamplers : (ℓ : ℕ → ℕ) → ((κ r : ℕ) → (Fin r → Fin (ℓ κ) → Bool) → PMF (Fin (ℓ κ) → Bool)) → Type 1 where
  .Ω : {ℓ : ℕ → ℕ} →
  {Q : (κ r : ℕ) → (Fin r → Fin (ℓ κ) → Bool) → PMF (Fin (ℓ κ) → Bool)} →
    DPTheory.Paper03.BoolCircuitSuffixSamplers ℓ Q → ℕ → ℕ → Type
  .instM : {ℓ : ℕ → ℕ} →
  {Q : (κ r : ℕ) → (Fin r → Fin (ℓ κ) → Bool) → PMF (Fin (ℓ κ) → Bool)} →
    (self : DPTheory.Paper03.BoolCircuitSuffixSamplers ℓ Q) →
      (κ r : ℕ) → MeasurableSpace (self.Ω κ r)
  .μ : {ℓ : ℕ → ℕ} →
  {Q : (κ r : ℕ) → (Fin r → Fin (ℓ κ) → Bool) → PMF (Fin (ℓ κ) → Bool)} →
    (self : DPTheory.Paper03.BoolCircuitSuffixSamplers ℓ Q) →
      (κ r : ℕ) → MeasureTheory.Measure (self.Ω κ r)
  .instP : ∀ {ℓ : ℕ → ℕ} {Q : (κ r : ℕ) → (Fin r → Fin (ℓ κ) → Bool) → PMF (Fin (ℓ κ) → Bool)}
  (self : DPTheory.Paper03.BoolCircuitSuffixSamplers ℓ Q) (κ r : ℕ),
  MeasureTheory.IsProbabilityMeasure (self.μ κ r)
  .C : {ℓ : ℕ → ℕ} →
  {Q : (κ r : ℕ) → (Fin r → Fin (ℓ κ) → Bool) → PMF (Fin (ℓ κ) → Bool)} →
    (self : DPTheory.Paper03.BoolCircuitSuffixSamplers ℓ Q) →
      (κ r : ℕ) → self.Ω κ r → DPTheory.Paper03.MultiBoolCircuit ((r + 1) * ℓ κ) (ℓ κ)
  .meas : ∀ {ℓ : ℕ → ℕ} {Q : (κ r : ℕ) → (Fin r → Fin (ℓ κ) → Bool) → PMF (Fin (ℓ κ) → Bool)}
  (self : DPTheory.Paper03.BoolCircuitSuffixSamplers ℓ Q) (κ r : ℕ)
  (z : Fin (r + 1) → Fin (ℓ κ) → Bool),
  Measurable fun ω => (self.C κ r ω).eval (DPTheory.Paper03.flattenTranscript z)
  .law : ∀ {ℓ : ℕ → ℕ} {Q : (κ r : ℕ) → (Fin r → Fin (ℓ κ) → Bool) → PMF (Fin (ℓ κ) → Bool)}
  (self : DPTheory.Paper03.BoolCircuitSuffixSamplers ℓ Q) (κ r : ℕ)
  (z : Fin (r + 1) → Fin (ℓ κ) → Bool),
  MeasureTheory.Measure.map (fun ω => (self.C κ r ω).eval (DPTheory.Paper03.flattenTranscript z))
      (self.μ κ r) =
    (Q κ (r + 1) z).toMeasure
  .S : {ℓ : ℕ → ℕ} →
  {Q : (κ r : ℕ) → (Fin r → Fin (ℓ κ) → Bool) → PMF (Fin (ℓ κ) → Bool)} →
    DPTheory.Paper03.BoolCircuitSuffixSamplers ℓ Q → ℕ → ℕ → ℝ
  .S_nonneg : ∀ {ℓ : ℕ → ℕ} {Q : (κ r : ℕ) → (Fin r → Fin (ℓ κ) → Bool) → PMF (Fin (ℓ κ) → Bool)}
  (self : DPTheory.Paper03.BoolCircuitSuffixSamplers ℓ Q) (κ r : ℕ), 0 ≤ self.S κ r
  .size_le : ∀ {ℓ : ℕ → ℕ} {Q : (κ r : ℕ) → (Fin r → Fin (ℓ κ) → Bool) → PMF (Fin (ℓ κ) → Bool)}
  (self : DPTheory.Paper03.BoolCircuitSuffixSamplers ℓ Q) (κ r : ℕ) (ω : self.Ω κ r),
  ↑(self.C κ r ω).size ≤ self.S κ r
```

### `DPTheory.Paper03.BoolCircuitSuffixSamplers.toSuffixSamplers` (`def`, L7129)

```lean
def DPTheory.Paper03.BoolCircuitSuffixSamplers.toSuffixSamplers :
{ℓ : ℕ → ℕ} →
  {Q : (κ r : ℕ) → (Fin r → Fin (ℓ κ) → Bool) → PMF (Fin (ℓ κ) → Bool)} →
    DPTheory.Paper03.BoolCircuitSuffixSamplers ℓ Q →
      DPTheory.Paper03.SuffixMechanismSamplers (fun κ => Fin (ℓ κ) → Bool) Q
:=
fun {ℓ} {Q} cs =>
  { Ω := cs.Ω, instM := cs.instM, μ := cs.μ, instP := ⋯,
    sample := fun κ r z ω => (cs.C κ r ω).eval (DPTheory.Paper03.flattenTranscript z),
    measurable_sample := ⋯, law_sample := ⋯ }
```

### `DPTheory.Paper03.PKE` (`structure`, L7501)

```lean
structure DPTheory.Paper03.PKE : Type → Type → Type → Type where
  .keyGen : {PK SK CT : Type} → DPTheory.Paper03.PKE PK SK CT → PMF (PK × SK)
  .enc : {PK SK CT : Type} → DPTheory.Paper03.PKE PK SK CT → PK → Bool → PMF CT
  .dec : {PK SK CT : Type} → DPTheory.Paper03.PKE PK SK CT → SK → CT → Bool
  .correct : ∀ {PK SK CT : Type} (self : DPTheory.Paper03.PKE PK SK CT) (pk : PK) (sk : SK),
  self.keyGen (pk, sk) ≠ 0 → ∀ (w : Bool) (c : CT), (self.enc pk w) c ≠ 0 → self.dec sk c = w
```

### `DPTheory.Paper03.PKE.M₁` (`def`, L7509)

```lean
def DPTheory.Paper03.PKE.M₁ :
{PK SK CT : Type} → DPTheory.Paper03.PKE PK SK CT → Bool → PMF (PK × CT)
:=
fun {PK SK CT} E w => E.keyGen.bind fun p => PMF.map (fun c => (p.1, c)) (E.enc p.1 w)
```

### `DPTheory.Paper03.PKE.brute` (`def`, L7515)

```lean
def DPTheory.Paper03.PKE.brute :
{PK SK CT : Type} → DPTheory.Paper03.PKE PK SK CT → PK × CT → Bool
:=
fun {PK SK CT} E y => if h : ∃ sk, E.keyGen (y.1, sk) ≠ 0 then E.dec h.choose y.2 else false
```

### `DPTheory.Paper03.PKE.M₂` (`def`, L7529)

```lean
def DPTheory.Paper03.PKE.M₂ :
{PK SK CT : Type} → DPTheory.Paper03.PKE PK SK CT → Bool → PK × CT → PMF Bool
:=
fun {PK SK CT} E x y₁ => PMF.pure (E.brute y₁)
```

### `DPTheory.Paper03.PKE.M₁₂` (`def`, L7533)

```lean
def DPTheory.Paper03.PKE.M₁₂ :
{PK SK CT : Type} → DPTheory.Paper03.PKE PK SK CT → Bool → PMF ((PK × CT) × Bool)
:=
fun {PK SK CT} E w => (E.M₁ w).bind fun y₁ => PMF.map (fun y₂ => (y₁, y₂)) (E.M₂ w y₁)
```

### `DPTheory.Paper03.wire2` (`def`, L7537)

```lean
def DPTheory.Paper03.wire2 :
(A : Type u_1) → [inst : MeasurableSpace A] → DPTheory.Paper03.BinaryObserver (A × Bool)
:=
fun A [MeasurableSpace A] =>
  { acceptProb := fun p => DPTheory.Paper03.boolToReal p.2, measurable_acceptProb := ⋯,
    acceptProb_mem_Icc := ⋯ }
```

### `DPTheory.Paper03.PKE.challengeBits` (`def`, L7643)

```lean
def DPTheory.Paper03.PKE.challengeBits :
{p c : ℕ} →
  {SK : Type} →
    DPTheory.Paper03.PKE (Fin p → Bool) SK (Fin c → Bool) → Bool → PMF (Fin (p + c) → Bool)
:=
fun {p c} {SK} E w => PMF.map (fun y => Fin.append y.1 y.2) (E.M₁ w)
```

### `DPTheory.Paper03.unifBoolPMF` (`def`, L7721)

```lean
def DPTheory.Paper03.unifBoolPMF :
PMF Bool
:=
PMF.ofFintype (fun x => 2⁻¹) DPTheory.Paper03.unifBoolPMF._proof_1
```

### `DPTheory.Paper03.otpPKE` (`def`, L7725)

```lean
def DPTheory.Paper03.otpPKE :
DPTheory.Paper03.PKE Bool Bool Bool
:=
{ keyGen := PMF.map (fun b => (b, b)) DPTheory.Paper03.unifBoolPMF,
  enc := fun pk w => PMF.pure (w ^^ pk), dec := fun sk c => c ^^ sk,
  correct := DPTheory.Paper03.otpPKE._proof_1 }
```

### `DPTheory.Paper03.oneCoordObservers` (`def`, L7741)

```lean
def DPTheory.Paper03.oneCoordObservers :
Set (ℕ → DPTheory.Paper03.BinaryObserver (Bool × Bool))
:=
{D |
  ∀ (κ : ℕ),
    (∃ g, ∀ (p : Bool × Bool), (D κ).acceptProb p = g p.1) ∨
      ∃ g, ∀ (p : Bool × Bool), (D κ).acceptProb p = g p.2}
```

### `DPTheory.Paper03.witnessBernBoolPMF` (`def`, L7825)

```lean
def DPTheory.Paper03.witnessBernBoolPMF :
(p : ℝ) → p ∈ Set.Icc 0 1 → PMF Bool
:=
fun p hp => PMF.ofFintype (fun b => if b = true then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) ⋯
```

### `DPTheory.Paper03.witnessBitPMF` (`def`, L7832)

```lean
def DPTheory.Paper03.witnessBitPMF :
(p : ℝ) → p ∈ Set.Icc 0 1 → PMF (Fin 1 → Bool)
:=
fun p hp => PMF.map (fun b x => b) (DPTheory.Paper03.witnessBernBoolPMF p hp)
```

### `DPTheory.Paper03.witnessUnifAdaptiveP` (`def`, L7863)

```lean
def DPTheory.Paper03.witnessUnifAdaptiveP :
ℕ → (r : ℕ) → (Fin r → Fin 1 → Bool) → PMF (Fin 1 → Bool)
:=
fun x x_1 x_2 =>
  DPTheory.Paper03.witnessBitPMF (1 / 2) DPTheory.Paper03.witnessUnifAdaptiveP._proof_3
```

### `DPTheory.Paper03.witnessXorAdaptiveQ` (`def`, L7868)

```lean
def DPTheory.Paper03.witnessXorAdaptiveQ :
(q : ℝ) → q ∈ Set.Icc 0 1 → ℕ → (r : ℕ) → (Fin r → Fin 1 → Bool) → PMF (Fin 1 → Bool)
:=
fun q hq x x_1 x_2 =>
  match x, x_1, x_2 with
  | x, 0, x_3 => DPTheory.Paper03.witnessBitPMF q hq
  | x, n.succ, z =>
    if z 0 0 = true then DPTheory.Paper03.witnessBitPMF (1 - q) ⋯
    else DPTheory.Paper03.witnessBitPMF q hq
```

### `DPTheory.Paper03.witnessXorSuffixSamplers` (`def`, L7877)

```lean
def DPTheory.Paper03.witnessXorSuffixSamplers :
(q : ℝ) →
  (hq : q ∈ Set.Icc 0 1) →
    DPTheory.Paper03.BoolCircuitSuffixSamplers (fun x => 1)
      (DPTheory.Paper03.witnessXorAdaptiveQ q hq)
:=
fun q hq =>
  { Ω := fun x x_1 => Bool, instM := fun x x_1 => inferInstance,
    μ := fun x x_1 => (DPTheory.Paper03.witnessBernBoolPMF q hq).toMeasure, instP := ⋯,
    C := fun x r ω =>
      if ω = true then
        { gates := [DPTheory.Paper03.BoolGate.not 0], outs := fun x => (r + 1) * 1, wf_gates := ⋯,
          wf_outs := ⋯ }
      else { gates := [], outs := fun x => 0, wf_gates := trivial, wf_outs := ⋯ },
    meas := DPTheory.Paper03.witnessXorSuffixSamplers._proof_6, law := ⋯, S := fun x x_1 => 1,
    S_nonneg := ⋯, size_le := ⋯ }
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (20)

### `DPTheory.Paper03.binary_observer_tradeoff_iff` (`theorem`, L637)

```lean
theorem DPTheory.Paper03.binary_observer_tradeoff_iff :
∀ {Y : Type u_1} [inst : MeasurableSpace Y] (P Q : MeasureTheory.Measure Y)
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q]
  (O : Set (DPTheory.Paper03.BinaryObserver Y)),
  (∀ D ∈ O, D.compl ∈ O) →
    ∀ {f : ℝ → ℝ},
      DPTheory.IsValidTradeoff f →
        ∀ {ν : ℝ},
          0 ≤ ν →
            ((∀ D ∈ O,
                ∀ α ∈ Set.Icc 0 1,
                  max 0 (f α - ν) ≤ DPTheory.tradeoffFn (D.pushMeasure P) (D.pushMeasure Q) α) ↔
              ∀ D ∈ O, f (D.prob P) - ν ≤ 1 - D.prob Q)
```

### `DPTheory.Paper03.binary_observer_epsDelta_iff` (`theorem`, L664)

```lean
theorem DPTheory.Paper03.binary_observer_epsDelta_iff :
∀ {Y : Type u_1} [inst : MeasurableSpace Y] (P Q : MeasureTheory.Measure Y)
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q]
  (O : Set (DPTheory.Paper03.BinaryObserver Y)),
  (∀ D ∈ O, D.compl ∈ O) →
    ∀ {ε δ ν : ℝ},
      0 ≤ ε →
        0 ≤ δ →
          0 ≤ ν →
            (((∀ D ∈ O,
                  ∀ α ∈ Set.Icc 0 1,
                    max 0 (DPTheory.epsDeltaSymTradeoff ε δ α - ν) ≤
                      DPTheory.tradeoffFn (D.pushMeasure P) (D.pushMeasure Q) α) ∧
                ∀ D ∈ O,
                  ∀ α ∈ Set.Icc 0 1,
                    max 0 (DPTheory.epsDeltaSymTradeoff ε δ α - ν) ≤
                      DPTheory.tradeoffFn (D.pushMeasure Q) (D.pushMeasure P) α) ↔
              ∀ D ∈ O,
                D.prob Q ≤ Real.exp ε * D.prob P + δ + ν ∧ D.prob P ≤ Real.exp ε * D.prob Q + δ + ν)
```

### `DPTheory.Paper03.approxDP_iff_binary_observer_epsDelta` (`theorem`, L742)

```lean
theorem DPTheory.Paper03.approxDP_iff_binary_observer_epsDelta :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {M : α → MeasureTheory.Measure β}
  [∀ (x : α), MeasureTheory.IsProbabilityMeasure (M x)] {Adj : α → α → Prop},
  (∀ (x y : α), Adj x y → Adj y x) →
    ∀ {ε δ : ℝ},
      0 ≤ ε →
        0 ≤ δ →
          (DPTheory.ApproxDP M Adj ε δ ↔
            ∀ (x y : α),
              Adj x y →
                ∀ (D : DPTheory.Paper03.BinaryObserver β),
                  ∀ t ∈ Set.Icc 0 1,
                    DPTheory.epsDeltaSymTradeoff ε δ t ≤
                      DPTheory.tradeoffFn (D.pushMeasure (M y)) (D.pushMeasure (M x)) t)
```

### `DPTheory.Paper03.tradeoffFn_bernoulliMixKernel_le` (`theorem`, L891)

```lean
theorem DPTheory.Paper03.tradeoffFn_bernoulliMixKernel_le :
∀ {Y : Type u_1} {Z : Type u_2} [inst : MeasurableSpace Y] [inst_1 : MeasurableSpace Z]
  (P Q : MeasureTheory.Measure Y) [MeasureTheory.IsProbabilityMeasure P]
  [MeasureTheory.IsProbabilityMeasure Q] {K₁ K₂ : Y → MeasureTheory.Measure Z},
  Measurable K₁ →
    Measurable K₂ →
      (∀ (y : Y), MeasureTheory.IsProbabilityMeasure (K₁ y)) →
        (∀ (y : Y), MeasureTheory.IsProbabilityMeasure (K₂ y)) →
          ∀ {w : ℝ},
            w ∈ Set.Icc 0 1 →
              ∀ {α₁ α₂ : ℝ},
                α₁ ∈ Set.Icc 0 1 →
                  α₂ ∈ Set.Icc 0 1 →
                    DPTheory.tradeoffFn (P.bind (DPTheory.Paper03.bernoulliMixKernel K₁ K₂ w))
                        (Q.bind (DPTheory.Paper03.bernoulliMixKernel K₁ K₂ w))
                        (w * α₁ + (1 - w) * α₂) ≤
                      w * DPTheory.tradeoffFn (P.bind K₁) (Q.bind K₁) α₁ +
                        (1 - w) * DPTheory.tradeoffFn (P.bind K₂) (Q.bind K₂) α₂
```

### `DPTheory.Paper03.bathtub_isGreatest_expect` (`theorem`, L3713)

```lean
theorem DPTheory.Paper03.bathtub_isGreatest_expect :
∀ {Y : Type u_1} [inst : Fintype Y] [inst_1 : Nonempty Y] [inst_2 : MeasurableSpace Y]
  [DiscreteMeasurableSpace Y] (P : PMF Y) {f : ℝ → ℝ} (hf : DPTheory.IsValidTradeoff f) {E : Y → ℝ},
  (∀ (y : Y), E y ∈ Set.Icc 0 1) →
    IsGreatest
      {v |
        ∃ Q',
          (∀ α ∈ Set.Icc 0 1, f α ≤ DPTheory.tradeoffFn P.toMeasure Q'.toMeasure α) ∧
            v = DPTheory.Paper03.pmfExpect Q' E}
      (DPTheory.Paper03.pmfExpect (DPTheory.Paper03.bathtubPMF P f hf E) E)
```

### `DPTheory.Paper03.horizontal_shift_threshold_extraction_tight` (`theorem`, L4454)

```lean
theorem DPTheory.Paper03.horizontal_shift_threshold_extraction_tight :
∀ {Y : Type u_1} {Ω : Type u_2} [inst : Fintype Y] [inst_1 : MeasurableSpace Ω]
  [inst_2 : Nonempty Y] (P Q : PMF Y) {f : ℝ → ℝ} (hf : DPTheory.Paper03.IsContinuousTradeoff f)
  (B : Y → Ω → Bool) (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ],
  (∀ (y : Y), Measurable (B y)) →
    ∀ {γ θ η δ₁ δ₂ R : ℝ} {M : ℕ},
      0 < γ →
        0 < θ →
          θ < 1 →
            0 < η →
              0 < δ₁ →
                0 < δ₂ →
                  η + δ₁ + δ₂ = θ * γ →
                    0 < R →
                      DPTheory.Paper03.tradeoffModulus f (Real.exp (-R)) ≤ δ₁ →
                        1 / (4 * δ₂ ^ 2) ≤ ↑M →
                          R / (2 * η ^ 2) ≤ ↑M →
                            γ <
                                DPTheory.Paper03.pmfExpect Q (DPTheory.Paper03.scoreOfCircuit B μ) -
                                  DPTheory.Paper03.pmfExpect
                                    (DPTheory.Paper03.bathtubPMF P f ⋯
                                      (DPTheory.Paper03.scoreOfCircuit B μ))
                                    (DPTheory.Paper03.scoreOfCircuit B μ) →
                              ∃ ρ τ,
                                1 ≤ τ ∧
                                  τ ≤ M + 1 ∧
                                    1 -
                                        DPTheory.Paper03.pmfBoolProb Q
                                          (DPTheory.Paper03.thresholdCircuit B M ρ τ) <
                                      f
                                          (DPTheory.Paper03.pmfBoolProb P
                                            (DPTheory.Paper03.thresholdCircuit B M ρ τ)) -
                                        (1 - θ) * γ
```

### `DPTheory.Paper03.horizontal_shift_threshold_extraction` (`theorem`, L4592)

```lean
theorem DPTheory.Paper03.horizontal_shift_threshold_extraction :
∀ {Y : Type u_1} {Ω : Type u_2} [inst : Fintype Y] [inst_1 : MeasurableSpace Ω]
  [inst_2 : Nonempty Y] (P Q : PMF Y) {f : ℝ → ℝ} (hf : DPTheory.Paper03.IsContinuousTradeoff f)
  (B : Y → Ω → Bool) (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ],
  (∀ (y : Y), Measurable (B y)) →
    ∀ {γ R : ℝ} {M : ℕ},
      0 < γ →
        0 < R →
          DPTheory.Paper03.tradeoffModulus f (Real.exp (-R)) ≤ γ / 4 →
            4 / γ ^ 2 ≤ ↑M →
              8 * R / γ ^ 2 ≤ ↑M →
                γ <
                    DPTheory.Paper03.pmfExpect Q (DPTheory.Paper03.scoreOfCircuit B μ) -
                      DPTheory.Paper03.pmfExpect
                        (DPTheory.Paper03.bathtubPMF P f ⋯ (DPTheory.Paper03.scoreOfCircuit B μ))
                        (DPTheory.Paper03.scoreOfCircuit B μ) →
                  ∃ ρ τ,
                    1 ≤ τ ∧
                      τ ≤ M + 1 ∧
                        1 -
                            DPTheory.Paper03.pmfBoolProb Q
                              (DPTheory.Paper03.thresholdCircuit B M ρ τ) <
                          f
                              (DPTheory.Paper03.pmfBoolProb P
                                (DPTheory.Paper03.thresholdCircuit B M ρ τ)) -
                            γ / 4
```

### `DPTheory.Paper03.uniform_mc_threshold_extraction` (`theorem`, L4619)

```lean
theorem DPTheory.Paper03.uniform_mc_threshold_extraction :
∀ {Y : Type u_1} {Ω : Type u_2} [inst : Fintype Y] [inst_1 : MeasurableSpace Ω]
  [inst_2 : Nonempty Y] (P Q : PMF Y) {f : ℝ → ℝ} (hf : DPTheory.Paper03.IsContinuousTradeoff f)
  (B : Y → Ω → Bool) (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ],
  (∀ (y : Y), Measurable (B y)) →
    ∀ {γ R : ℝ} {M : ℕ},
      0 < γ →
        0 < R →
          DPTheory.Paper03.tradeoffModulus f (Real.exp (-R)) ≤ γ / 4 →
            4 / γ ^ 2 ≤ ↑M →
              8 * R / γ ^ 2 ≤ ↑M →
                γ <
                    DPTheory.Paper03.pmfExpect Q (DPTheory.Paper03.scoreOfCircuit B μ) -
                      DPTheory.Paper03.pmfExpect
                        (DPTheory.Paper03.bathtubPMF P f ⋯ (DPTheory.Paper03.scoreOfCircuit B μ))
                        (DPTheory.Paper03.scoreOfCircuit B μ) →
                  γ / 8 <
                    ((MeasureTheory.Measure.pi fun x => μ).prod
                          (MeasureTheory.volume.restrict (Set.Ioc 0 1))).real
                      {p |
                        p.2 ≤ DPTheory.Paper03.scoreMax (DPTheory.Paper03.scoreOfCircuit B μ) ∧
                          γ / 8 <
                            f
                                (DPTheory.Paper03.pmfTailProb P
                                  (fun x => DPTheory.Paper03.empiricalScore B M x p.1) p.2) -
                              DPTheory.Paper03.pmfLeProb Q
                                (fun x => DPTheory.Paper03.empiricalScore B M x p.1) p.2}
```

### `DPTheory.Paper03.backward_canonical_pullback` (`theorem`, L5117)

```lean
theorem DPTheory.Paper03.backward_canonical_pullback :
∀ {Y : Type u_1} [Fintype Y] [inst : MeasurableSpace Y] [DiscreteMeasurableSpace Y]
  (P Q' : (j : ℕ) → (Fin j → Y) → PMF Y) (k : ℕ) (fs : ℕ → ℝ → ℝ)
  (hfs : ∀ (j : ℕ), DPTheory.Paper03.IsContinuousTradeoff (fs j)),
  (∀ j < k,
      ∀ (y_lt : Fin j → Y),
        ∀ α ∈ Set.Icc 0 1,
          fs j α ≤ DPTheory.tradeoffFn (P j y_lt).toMeasure (Q' j y_lt).toMeasure α) →
    ∀ α ∈ Set.Icc 0 1,
      DPTheory.Paper03.tensorTradeoff k (fun j => fs ↑j) ⋯ α ≤
        DPTheory.tradeoffFn (DPTheory.Paper03.adaptiveTranscriptPMF P k).toMeasure
          (DPTheory.Paper03.adaptiveTranscriptPMF Q' k).toMeasure α
```

### `DPTheory.Paper03.exact_k_round_hybrid_dichotomy` (`theorem`, L5359)

```lean
theorem DPTheory.Paper03.exact_k_round_hybrid_dichotomy :
∀ {Y : Type u_1} [inst : Fintype Y] [Nonempty Y] [inst_2 : MeasurableSpace Y]
  [DiscreteMeasurableSpace Y] (P Q : (r : ℕ) → (Fin r → Y) → PMF Y) (k : ℕ) (fs : ℕ → ℝ → ℝ)
  (hfs : ∀ (j : ℕ), DPTheory.Paper03.IsContinuousTradeoff (fs j)) (φ : (Fin k → Y) → ℝ),
  (∀ (z : Fin k → Y), φ z ∈ Set.Icc 0 1) →
    ∀ {Ω : Fin k → Type u_2} [inst_4 : (j : Fin k) → MeasurableSpace (Ω j)]
      (μ : (j : Fin k) → MeasureTheory.Measure (Ω j))
      [∀ (j : Fin k), MeasureTheory.IsProbabilityMeasure (μ j)]
      (B : (j : Fin k) → (Fin ↑j → Y) → Y → Ω j → Bool),
      (∀ (j : Fin k) (y_lt : Fin ↑j → Y) (y : Y), Measurable (B j y_lt y)) →
        (∀ (j : Fin k) (y_lt : Fin ↑j → Y) (y : Y),
            DPTheory.Paper03.scoreOfCircuit (B j y_lt) (μ j) y =
              DPTheory.Paper03.realSuffixScore Q k ⋯ φ y_lt y) →
          ∀ {γ θ η δ₁ δ₂ R : ℝ} {M : ℕ},
            0 < γ →
              0 < θ →
                θ < 1 →
                  0 < η →
                    0 < δ₁ →
                      0 < δ₂ →
                        η + δ₁ + δ₂ = θ * γ →
                          0 < R →
                            (∀ (j : Fin k),
                                DPTheory.Paper03.tradeoffModulus (fs ↑j) (Real.exp (-R)) ≤ δ₁) →
                              1 / (4 * δ₂ ^ 2) ≤ ↑M →
                                R / (2 * η ^ 2) ≤ ↑M →
                                  DPTheory.Paper03.tensorTradeoff k (fun j => fs ↑j) ⋯
                                          (DPTheory.Paper03.pmfExpect
                                            (DPTheory.Paper03.adaptiveTranscriptPMF P k) φ) -
                                        ↑k * γ ≤
                                      1 -
                                        DPTheory.Paper03.pmfExpect
                                          (DPTheory.Paper03.adaptiveTranscriptPMF Q k) φ ∨
                                    ∃ j y_lt ρ τ,
                                      1 ≤ τ ∧
                                        τ ≤ M + 1 ∧
                                          1 -
                                              DPTheory.Paper03.pmfBoolProb (Q (↑j) y_lt)
                                                (DPTheory.Paper03.thresholdCircuit (B j y_lt) M ρ
                                                  τ) <
                                            fs (↑j)
                                                (DPTheory.Paper03.pmfBoolProb (P (↑j) y_lt)
                                                  (DPTheory.Paper03.thresholdCircuit (B j y_lt) M ρ
                                                    τ)) -
                                              (1 - θ) * γ
```

### `DPTheory.Paper03.bounded_class_k_round_tensor_composition` (`theorem`, L5479)

```lean
theorem DPTheory.Paper03.bounded_class_k_round_tensor_composition :
∀ {Y : Type u_1} [inst : Fintype Y] [Nonempty Y] [inst_2 : MeasurableSpace Y]
  [DiscreteMeasurableSpace Y] (P Q : (r : ℕ) → (Fin r → Y) → PMF Y) (k : ℕ) (fs : ℕ → ℝ → ℝ)
  (hfs : ∀ (j : ℕ), DPTheory.Paper03.IsContinuousTradeoff (fs j))
  (O : Set (DPTheory.Paper03.BinaryObserver (Fin k → Y))),
  (∀ D ∈ O, D.compl ∈ O) →
    ∀ (C_round : Set (Y → Bool)) {γ θ η δ₁ δ₂ R ν : ℝ} {M : ℕ},
      0 < γ →
        0 < θ →
          θ < 1 →
            0 < η →
              0 < δ₁ →
                0 < δ₂ →
                  η + δ₁ + δ₂ = θ * γ →
                    0 < R →
                      (∀ (j : Fin k),
                          DPTheory.Paper03.tradeoffModulus (fs ↑j) (Real.exp (-R)) ≤ δ₁) →
                        1 / (4 * δ₂ ^ 2) ≤ ↑M →
                          R / (2 * η ^ 2) ≤ ↑M →
                            ν ≤ (1 - θ) * γ →
                              (∀ D ∈ O,
                                  ∃ Ω x μ,
                                    ∃ (_ : ∀ (j : Fin k), MeasureTheory.IsProbabilityMeasure (μ j)),
                                      ∃ B,
                                        (∀ (j : Fin k) (y_lt : Fin ↑j → Y) (y : Y),
                                            Measurable (B j y_lt y)) ∧
                                          (∀ (j : Fin k) (y_lt : Fin ↑j → Y) (y : Y),
                                              DPTheory.Paper03.scoreOfCircuit (B j y_lt) (μ j) y =
                                                DPTheory.Paper03.realSuffixScore Q k ⋯ D.acceptProb
                                                  y_lt y) ∧
                                            ∀ (j : Fin k) (y_lt : Fin ↑j → Y) (ρ : Fin M → Ω j)
                                              (τ : ℕ),
                                              1 ≤ τ →
                                                τ ≤ M + 1 →
                                                  DPTheory.Paper03.thresholdCircuit (B j y_lt) M ρ
                                                      τ ∈
                                                    C_round) →
                                (∀ C ∈ C_round,
                                    ∀ (j : Fin k) (y_lt : Fin ↑j → Y),
                                      fs (↑j) (DPTheory.Paper03.pmfBoolProb (P (↑j) y_lt) C) - ν ≤
                                        1 - DPTheory.Paper03.pmfBoolProb (Q (↑j) y_lt) C) →
                                  ∀ D ∈ O,
                                    ∀ α ∈ Set.Icc 0 1,
                                      max 0
                                          (DPTheory.Paper03.tensorTradeoff k (fun j => fs ↑j) ⋯ α -
                                            ↑k * γ) ≤
                                        DPTheory.tradeoffFn
                                          (D.pushMeasure
                                            (DPTheory.Paper03.adaptiveTranscriptPMF P k).toMeasure)
                                          (D.pushMeasure
                                            (DPTheory.Paper03.adaptiveTranscriptPMF Q k).toMeasure)
                                          α
```

### `DPTheory.Paper03.abstract_class_poly_round_composition` (`theorem`, L5534)

```lean
theorem DPTheory.Paper03.abstract_class_poly_round_composition :
∀ (Y : ℕ → Type) [inst : (κ : ℕ) → Fintype (Y κ)] [∀ (κ : ℕ), Nonempty (Y κ)]
  [inst_2 : (κ : ℕ) → MeasurableSpace (Y κ)] [∀ (κ : ℕ), DiscreteMeasurableSpace (Y κ)] (k : ℕ → ℕ),
  (DPTheory.Paper03.IsPolyBounded fun κ => ↑(k κ)) →
    ∀ (P Q : (κ r : ℕ) → (Fin r → Y κ) → PMF (Y κ)) (fs : ℕ → ℕ → ℝ → ℝ)
      (hfs : ∀ (κ j : ℕ), DPTheory.Paper03.IsContinuousTradeoff (fs κ j)),
      DPTheory.Paper03.HasPolyLogInvModulus k fs →
        ∀ (O_poly : Set ((κ : ℕ) → DPTheory.Paper03.BinaryObserver (Fin (k κ) → Y κ))),
          (∀ D ∈ O_poly, (fun κ => (D κ).compl) ∈ O_poly) →
            ∀ (C_poly : Set ((κ : ℕ) → Y κ → Bool)),
              (∀ D ∈ O_poly,
                  ∃ Ω x μ,
                    ∃ (_ : ∀ (κ : ℕ) (j : Fin (k κ)), MeasureTheory.IsProbabilityMeasure (μ κ j)),
                      ∃ B,
                        (∀ (κ : ℕ) (j : Fin (k κ)) (y_lt : Fin ↑j → Y κ) (y : Y κ),
                            Measurable (B κ j y_lt y)) ∧
                          (∀ (κ : ℕ) (j : Fin (k κ)) (y_lt : Fin ↑j → Y κ) (y : Y κ),
                              DPTheory.Paper03.scoreOfCircuit (B κ j y_lt) (μ κ j) y =
                                DPTheory.Paper03.realSuffixScore (Q κ) (k κ) ⋯ (D κ).acceptProb y_lt
                                  y) ∧
                            ∀ (M : ℕ → ℕ),
                              (DPTheory.Paper03.IsPolyBounded fun κ => ↑(M κ)) →
                                ∀
                                  (sel :
                                    (κ : ℕ) →
                                      Option
                                        ((j : Fin (k κ)) ×
                                          (Fin ↑j → Y κ) × (Fin (M κ) → Ω κ j) × ℕ)),
                                  (fun κ y =>
                                      match sel κ with
                                      | none => false
                                      | some ⟨j, (y_lt, ρ, τ)⟩ =>
                                        DPTheory.Paper03.thresholdCircuit (B κ j y_lt) (M κ) ρ τ
                                          y) ∈
                                    C_poly) →
                (∀ C ∈ C_poly,
                    ∃ ν,
                      (∀ (κ : ℕ), 0 ≤ ν κ) ∧
                        DPTheory.Paper03.IsNegligible ν ∧
                          ∀ (κ : ℕ) (j : Fin (k κ)) (y_lt : Fin ↑j → Y κ),
                            fs κ (↑j) (DPTheory.Paper03.pmfBoolProb (P κ (↑j) y_lt) (C κ)) - ν κ ≤
                              1 - DPTheory.Paper03.pmfBoolProb (Q κ (↑j) y_lt) (C κ)) →
                  DPTheory.Paper03.CompFDP O_poly
                    (fun κ => (DPTheory.Paper03.adaptiveTranscriptPMF (P κ) (k κ)).toMeasure)
                    (fun κ => (DPTheory.Paper03.adaptiveTranscriptPMF (Q κ) (k κ)).toMeasure)
                    fun κ => DPTheory.Paper03.tensorTradeoff (k κ) (fun j => fs κ ↑j) ⋯
```

### `DPTheory.Paper03.poly_round_comp_fdp_composition` (`theorem`, L6153)

```lean
theorem DPTheory.Paper03.poly_round_comp_fdp_composition :
∀ (Y : ℕ → Type) [inst : (κ : ℕ) → Fintype (Y κ)] [∀ (κ : ℕ), Nonempty (Y κ)]
  [inst_2 : (κ : ℕ) → MeasurableSpace (Y κ)] [inst_3 : ∀ (κ : ℕ), DiscreteMeasurableSpace (Y κ)]
  (cost : DPTheory.Paper03.CircuitCostModel Y) (k : ℕ → ℕ),
  (DPTheory.Paper03.IsPolyBounded fun κ => ↑(k κ)) →
    ∀ (P Q : (κ r : ℕ) → (Fin r → Y κ) → PMF (Y κ))
      (sam : DPTheory.Paper03.SuffixMechanismSamplers Y Q) (S_suf : ℕ → ℝ),
      (∀ (κ : ℕ), 0 ≤ S_suf κ) →
        DPTheory.Paper03.IsPolyBounded S_suf →
          ∀ (fs : ℕ → ℕ → ℝ → ℝ)
            (hfs : ∀ (κ j : ℕ), DPTheory.Paper03.IsContinuousTradeoff (fs κ j)),
            DPTheory.Paper03.HasPolyLogInvModulus k fs →
              ∀ (O_poly : Set ((κ : ℕ) → DPTheory.Paper03.BinaryObserver (Fin (k κ) → Y κ))),
                (∀ D ∈ O_poly, (fun κ => (D κ).compl) ∈ O_poly) →
                  (∀ D ∈ O_poly,
                      ∃ Ω_D x μ_D,
                        ∃ (_ : ∀ (κ : ℕ), MeasureTheory.IsProbabilityMeasure (μ_D κ)),
                          ∃ D_circ S_D,
                            (∀ (κ : ℕ) (z : Fin (k κ) → Y κ), Measurable (D_circ κ z)) ∧
                              (∀ (κ : ℕ) (z : Fin (k κ) → Y κ),
                                  (D κ).acceptProb z =
                                    ∫ (ω_D : Ω_D κ),
                                      DPTheory.Paper03.boolToReal (D_circ κ z ω_D) ∂μ_D κ) ∧
                                (∀ (κ : ℕ), 0 ≤ S_D κ) ∧
                                  DPTheory.Paper03.IsPolyBounded S_D ∧
                                    ∀ (κ : ℕ) (j : Fin (k κ)) (y_lt : Fin ↑j → Y κ)
                                      (ω :
                                        ((i : Fin (k κ - (↑j + 1))) → sam.Ω κ (↑j + ↑i)) × Ω_D κ),
                                      (cost.size κ fun y =>
                                          DPTheory.Paper03.realSuffixCircuit sam D_circ κ j y_lt y
                                            ω) ≤
                                        S_D κ + S_suf κ) →
                    (∀ C ∈ DPTheory.Paper03.PolySizeCircuits cost,
                        ∃ ν,
                          (∀ (κ : ℕ), 0 ≤ ν κ) ∧
                            DPTheory.Paper03.IsNegligible ν ∧
                              ∀ (κ : ℕ) (j : Fin (k κ)) (y_lt : Fin ↑j → Y κ),
                                fs κ (↑j) (DPTheory.Paper03.pmfBoolProb (P κ (↑j) y_lt) (C κ)) -
                                    ν κ ≤
                                  1 - DPTheory.Paper03.pmfBoolProb (Q κ (↑j) y_lt) (C κ)) →
                      DPTheory.Paper03.CompFDP O_poly
                        (fun κ => (DPTheory.Paper03.adaptiveTranscriptPMF (P κ) (k κ)).toMeasure)
                        (fun κ => (DPTheory.Paper03.adaptiveTranscriptPMF (Q κ) (k κ)).toMeasure)
                        fun κ => DPTheory.Paper03.tensorTradeoff (k κ) (fun j => fs κ ↑j) ⋯
```

### `DPTheory.Paper03.poly_round_comp_gdp_composition` (`theorem`, L6248)

```lean
theorem DPTheory.Paper03.poly_round_comp_gdp_composition :
∀ (Y : ℕ → Type) [inst : (κ : ℕ) → Fintype (Y κ)] [∀ (κ : ℕ), Nonempty (Y κ)]
  [inst_2 : (κ : ℕ) → MeasurableSpace (Y κ)] [inst_3 : ∀ (κ : ℕ), DiscreteMeasurableSpace (Y κ)]
  (cost : DPTheory.Paper03.CircuitCostModel Y) (k : ℕ → ℕ),
  (DPTheory.Paper03.IsPolyBounded fun κ => ↑(k κ)) →
    ∀ (P Q : (κ r : ℕ) → (Fin r → Y κ) → PMF (Y κ))
      (sam : DPTheory.Paper03.SuffixMechanismSamplers Y Q) (S_suf : ℕ → ℝ),
      (∀ (κ : ℕ), 0 ≤ S_suf κ) →
        DPTheory.Paper03.IsPolyBounded S_suf →
          ∀ (μ : ℕ → ℕ → ℝ),
            (∀ (κ : ℕ) (j : Fin (k κ)), 0 ≤ μ κ ↑j) →
              ∀ {M_μ : ℕ → ℝ},
                (∀ (κ : ℕ), 0 ≤ M_μ κ) →
                  DPTheory.Paper03.IsPolyBounded M_μ →
                    (∀ (κ : ℕ) (j : Fin (k κ)), μ κ ↑j ≤ M_μ κ) →
                      ∀
                        (O_poly :
                          Set ((κ : ℕ) → DPTheory.Paper03.BinaryObserver (Fin (k κ) → Y κ))),
                        (∀ D ∈ O_poly, (fun κ => (D κ).compl) ∈ O_poly) →
                          (∀ D ∈ O_poly,
                              ∃ Ω_D x μ_D,
                                ∃ (_ : ∀ (κ : ℕ), MeasureTheory.IsProbabilityMeasure (μ_D κ)),
                                  ∃ D_circ S_D,
                                    (∀ (κ : ℕ) (z : Fin (k κ) → Y κ), Measurable (D_circ κ z)) ∧
                                      (∀ (κ : ℕ) (z : Fin (k κ) → Y κ),
                                          (D κ).acceptProb z =
                                            ∫ (ω_D : Ω_D κ),
                                              DPTheory.Paper03.boolToReal (D_circ κ z ω_D) ∂μ_D κ) ∧
                                        (∀ (κ : ℕ), 0 ≤ S_D κ) ∧
                                          DPTheory.Paper03.IsPolyBounded S_D ∧
                                            ∀ (κ : ℕ) (j : Fin (k κ)) (y_lt : Fin ↑j → Y κ)
                                              (ω :
                                                ((i : Fin (k κ - (↑j + 1))) → sam.Ω κ (↑j + ↑i)) ×
                                                  Ω_D κ),
                                              (cost.size κ fun y =>
                                                  DPTheory.Paper03.realSuffixCircuit sam D_circ κ j
                                                    y_lt y ω) ≤
                                                S_D κ + S_suf κ) →
                            (∀ C ∈ DPTheory.Paper03.PolySizeCircuits cost,
                                ∃ ν,
                                  (∀ (κ : ℕ), 0 ≤ ν κ) ∧
                                    DPTheory.Paper03.IsNegligible ν ∧
                                      ∀ (κ : ℕ) (j : Fin (k κ)) (y_lt : Fin ↑j → Y κ),
                                        DPTheory.Paper03.gaussianTradeoff (μ κ ↑j)
                                              (DPTheory.Paper03.pmfBoolProb (P κ (↑j) y_lt) (C κ)) -
                                            ν κ ≤
                                          1 - DPTheory.Paper03.pmfBoolProb (Q κ (↑j) y_lt) (C κ)) →
                              DPTheory.Paper03.CompFDP O_poly
                                (fun κ =>
                                  (DPTheory.Paper03.adaptiveTranscriptPMF (P κ) (k κ)).toMeasure)
                                (fun κ =>
                                  (DPTheory.Paper03.adaptiveTranscriptPMF (Q κ) (k κ)).toMeasure)
                                fun κ => DPTheory.Paper03.gaussianTradeoff √(∑ j, μ κ ↑j ^ 2)
```

### `DPTheory.Paper03.poly_round_comp_gdp_const_composition` (`theorem`, L6294)

```lean
theorem DPTheory.Paper03.poly_round_comp_gdp_const_composition :
∀ (Y : ℕ → Type) [inst : (κ : ℕ) → Fintype (Y κ)] [∀ (κ : ℕ), Nonempty (Y κ)]
  [inst_2 : (κ : ℕ) → MeasurableSpace (Y κ)] [inst_3 : ∀ (κ : ℕ), DiscreteMeasurableSpace (Y κ)]
  (cost : DPTheory.Paper03.CircuitCostModel Y) (k : ℕ → ℕ),
  (DPTheory.Paper03.IsPolyBounded fun κ => ↑(k κ)) →
    ∀ (P Q : (κ r : ℕ) → (Fin r → Y κ) → PMF (Y κ))
      (sam : DPTheory.Paper03.SuffixMechanismSamplers Y Q) (S_suf : ℕ → ℝ),
      (∀ (κ : ℕ), 0 ≤ S_suf κ) →
        DPTheory.Paper03.IsPolyBounded S_suf →
          ∀ (μ : ℕ → ℝ),
            (∀ (κ : ℕ), 0 ≤ μ κ) →
              DPTheory.Paper03.IsPolyBounded μ →
                ∀ (O_poly : Set ((κ : ℕ) → DPTheory.Paper03.BinaryObserver (Fin (k κ) → Y κ))),
                  (∀ D ∈ O_poly, (fun κ => (D κ).compl) ∈ O_poly) →
                    (∀ D ∈ O_poly,
                        ∃ Ω_D x μ_D,
                          ∃ (_ : ∀ (κ : ℕ), MeasureTheory.IsProbabilityMeasure (μ_D κ)),
                            ∃ D_circ S_D,
                              (∀ (κ : ℕ) (z : Fin (k κ) → Y κ), Measurable (D_circ κ z)) ∧
                                (∀ (κ : ℕ) (z : Fin (k κ) → Y κ),
                                    (D κ).acceptProb z =
                                      ∫ (ω_D : Ω_D κ),
                                        DPTheory.Paper03.boolToReal (D_circ κ z ω_D) ∂μ_D κ) ∧
                                  (∀ (κ : ℕ), 0 ≤ S_D κ) ∧
                                    DPTheory.Paper03.IsPolyBounded S_D ∧
                                      ∀ (κ : ℕ) (j : Fin (k κ)) (y_lt : Fin ↑j → Y κ)
                                        (ω :
                                          ((i : Fin (k κ - (↑j + 1))) → sam.Ω κ (↑j + ↑i)) × Ω_D κ),
                                        (cost.size κ fun y =>
                                            DPTheory.Paper03.realSuffixCircuit sam D_circ κ j y_lt y
                                              ω) ≤
                                          S_D κ + S_suf κ) →
                      (∀ C ∈ DPTheory.Paper03.PolySizeCircuits cost,
                          ∃ ν,
                            (∀ (κ : ℕ), 0 ≤ ν κ) ∧
                              DPTheory.Paper03.IsNegligible ν ∧
                                ∀ (κ : ℕ) (j : Fin (k κ)) (y_lt : Fin ↑j → Y κ),
                                  DPTheory.Paper03.gaussianTradeoff (μ κ)
                                        (DPTheory.Paper03.pmfBoolProb (P κ (↑j) y_lt) (C κ)) -
                                      ν κ ≤
                                    1 - DPTheory.Paper03.pmfBoolProb (Q κ (↑j) y_lt) (C κ)) →
                        DPTheory.Paper03.CompFDP O_poly
                          (fun κ => (DPTheory.Paper03.adaptiveTranscriptPMF (P κ) (k κ)).toMeasure)
                          (fun κ => (DPTheory.Paper03.adaptiveTranscriptPMF (Q κ) (k κ)).toMeasure)
                          fun κ => DPTheory.Paper03.gaussianTradeoff (√↑(k κ) * μ κ)
```

### `DPTheory.Paper03.poly_round_comp_epsDelta_composition` (`theorem`, L6338)

```lean
theorem DPTheory.Paper03.poly_round_comp_epsDelta_composition :
∀ (Y : ℕ → Type) [inst : (κ : ℕ) → Fintype (Y κ)] [∀ (κ : ℕ), Nonempty (Y κ)]
  [inst_2 : (κ : ℕ) → MeasurableSpace (Y κ)] [inst_3 : ∀ (κ : ℕ), DiscreteMeasurableSpace (Y κ)]
  (cost : DPTheory.Paper03.CircuitCostModel Y) (k : ℕ → ℕ),
  (DPTheory.Paper03.IsPolyBounded fun κ => ↑(k κ)) →
    ∀ (P Q : (κ r : ℕ) → (Fin r → Y κ) → PMF (Y κ))
      (sam : DPTheory.Paper03.SuffixMechanismSamplers Y Q) (S_suf : ℕ → ℝ),
      (∀ (κ : ℕ), 0 ≤ S_suf κ) →
        DPTheory.Paper03.IsPolyBounded S_suf →
          ∀ (ε δ : ℕ → ℕ → ℝ) (hε0 : ∀ (κ j : ℕ), 0 ≤ ε κ j) (hδ0 : ∀ (κ j : ℕ), 0 ≤ δ κ j),
            (∀ (κ : ℕ) (j : Fin (k κ)), δ κ ↑j ≤ 1) →
              ∀ {E : ℕ → ℝ},
                (∀ (κ : ℕ), 0 ≤ E κ) →
                  DPTheory.Paper03.IsPolyBounded E →
                    (∀ (κ : ℕ) (j : Fin (k κ)), ε κ ↑j ≤ E κ) →
                      ∀
                        (O_poly :
                          Set ((κ : ℕ) → DPTheory.Paper03.BinaryObserver (Fin (k κ) → Y κ))),
                        (∀ D ∈ O_poly, (fun κ => (D κ).compl) ∈ O_poly) →
                          (∀ D ∈ O_poly,
                              ∃ Ω_D x μ_D,
                                ∃ (_ : ∀ (κ : ℕ), MeasureTheory.IsProbabilityMeasure (μ_D κ)),
                                  ∃ D_circ S_D,
                                    (∀ (κ : ℕ) (z : Fin (k κ) → Y κ), Measurable (D_circ κ z)) ∧
                                      (∀ (κ : ℕ) (z : Fin (k κ) → Y κ),
                                          (D κ).acceptProb z =
                                            ∫ (ω_D : Ω_D κ),
                                              DPTheory.Paper03.boolToReal (D_circ κ z ω_D) ∂μ_D κ) ∧
                                        (∀ (κ : ℕ), 0 ≤ S_D κ) ∧
                                          DPTheory.Paper03.IsPolyBounded S_D ∧
                                            ∀ (κ : ℕ) (j : Fin (k κ)) (y_lt : Fin ↑j → Y κ)
                                              (ω :
                                                ((i : Fin (k κ - (↑j + 1))) → sam.Ω κ (↑j + ↑i)) ×
                                                  Ω_D κ),
                                              (cost.size κ fun y =>
                                                  DPTheory.Paper03.realSuffixCircuit sam D_circ κ j
                                                    y_lt y ω) ≤
                                                S_D κ + S_suf κ) →
                            (∀ C ∈ DPTheory.Paper03.PolySizeCircuits cost,
                                ∃ ν,
                                  (∀ (κ : ℕ), 0 ≤ ν κ) ∧
                                    DPTheory.Paper03.IsNegligible ν ∧
                                      ∀ (κ : ℕ) (j : Fin (k κ)) (y_lt : Fin ↑j → Y κ),
                                        DPTheory.epsDeltaSymTradeoff (ε κ ↑j) (δ κ ↑j)
                                              (DPTheory.Paper03.pmfBoolProb (P κ (↑j) y_lt) (C κ)) -
                                            ν κ ≤
                                          1 - DPTheory.Paper03.pmfBoolProb (Q κ (↑j) y_lt) (C κ)) →
                              DPTheory.Paper03.CompFDP O_poly
                                (fun κ =>
                                  (DPTheory.Paper03.adaptiveTranscriptPMF (P κ) (k κ)).toMeasure)
                                (fun κ =>
                                  (DPTheory.Paper03.adaptiveTranscriptPMF (Q κ) (k κ)).toMeasure)
                                fun κ =>
                                DPTheory.Paper03.tensorTradeoff (k κ)
                                  (fun j => DPTheory.epsDeltaSymTradeoff (ε κ ↑j) (δ κ ↑j)) ⋯
```

### `DPTheory.Paper03.boolCircuit_poly_round_comp_fdp_composition` (`theorem`, L7182)

```lean
theorem DPTheory.Paper03.boolCircuit_poly_round_comp_fdp_composition :
∀ (ℓ k : ℕ → ℕ),
  (DPTheory.Paper03.IsPolyBounded fun κ => ↑(k κ)) →
    ∀ (P Q : (κ r : ℕ) → (Fin r → Fin (ℓ κ) → Bool) → PMF (Fin (ℓ κ) → Bool))
      (cs : DPTheory.Paper03.BoolCircuitSuffixSamplers ℓ Q),
      (DPTheory.Paper03.IsPolyBounded fun κ => ∑ r ∈ Finset.range (k κ - 1), cs.S κ r) →
        ∀ (fs : ℕ → ℕ → ℝ → ℝ) (hfs : ∀ (κ j : ℕ), DPTheory.Paper03.IsContinuousTradeoff (fs κ j)),
          DPTheory.Paper03.HasPolyLogInvModulus k fs →
            (∀ C ∈ DPTheory.Paper03.PolySizeCircuits (DPTheory.Paper03.boolCircuitCostModel ℓ),
                ∃ ν,
                  (∀ (κ : ℕ), 0 ≤ ν κ) ∧
                    DPTheory.Paper03.IsNegligible ν ∧
                      ∀ (κ : ℕ) (j : Fin (k κ)) (y_lt : Fin ↑j → Fin (ℓ κ) → Bool),
                        fs κ (↑j) (DPTheory.Paper03.pmfBoolProb (P κ (↑j) y_lt) (C κ)) - ν κ ≤
                          1 - DPTheory.Paper03.pmfBoolProb (Q κ (↑j) y_lt) (C κ)) →
              DPTheory.Paper03.CompFDP (DPTheory.Paper03.RandPolyBoolCircuits k ℓ)
                (fun κ => (DPTheory.Paper03.adaptiveTranscriptPMF (P κ) (k κ)).toMeasure)
                (fun κ => (DPTheory.Paper03.adaptiveTranscriptPMF (Q κ) (k κ)).toMeasure) fun κ =>
                DPTheory.Paper03.tensorTradeoff (k κ) (fun j => fs κ ↑j) ⋯
```

### `DPTheory.Paper03.boolCircuit_poly_round_comp_gdp_composition` (`theorem`, L7297)

```lean
theorem DPTheory.Paper03.boolCircuit_poly_round_comp_gdp_composition :
∀ (ℓ k : ℕ → ℕ),
  (DPTheory.Paper03.IsPolyBounded fun κ => ↑(k κ)) →
    ∀ (P Q : (κ r : ℕ) → (Fin r → Fin (ℓ κ) → Bool) → PMF (Fin (ℓ κ) → Bool))
      (cs : DPTheory.Paper03.BoolCircuitSuffixSamplers ℓ Q),
      (DPTheory.Paper03.IsPolyBounded fun κ => ∑ r ∈ Finset.range (k κ - 1), cs.S κ r) →
        ∀ (μ : ℕ → ℕ → ℝ),
          (∀ (κ : ℕ) (j : Fin (k κ)), 0 ≤ μ κ ↑j) →
            ∀ {M_μ : ℕ → ℝ},
              (∀ (κ : ℕ), 0 ≤ M_μ κ) →
                DPTheory.Paper03.IsPolyBounded M_μ →
                  (∀ (κ : ℕ) (j : Fin (k κ)), μ κ ↑j ≤ M_μ κ) →
                    (∀
                        C ∈
                          DPTheory.Paper03.PolySizeCircuits
                            (DPTheory.Paper03.boolCircuitCostModel ℓ),
                        ∃ ν,
                          (∀ (κ : ℕ), 0 ≤ ν κ) ∧
                            DPTheory.Paper03.IsNegligible ν ∧
                              ∀ (κ : ℕ) (j : Fin (k κ)) (y_lt : Fin ↑j → Fin (ℓ κ) → Bool),
                                DPTheory.Paper03.gaussianTradeoff (μ κ ↑j)
                                      (DPTheory.Paper03.pmfBoolProb (P κ (↑j) y_lt) (C κ)) -
                                    ν κ ≤
                                  1 - DPTheory.Paper03.pmfBoolProb (Q κ (↑j) y_lt) (C κ)) →
                      DPTheory.Paper03.CompFDP (DPTheory.Paper03.RandPolyBoolCircuits k ℓ)
                        (fun κ => (DPTheory.Paper03.adaptiveTranscriptPMF (P κ) (k κ)).toMeasure)
                        (fun κ => (DPTheory.Paper03.adaptiveTranscriptPMF (Q κ) (k κ)).toMeasure)
                        fun κ => DPTheory.Paper03.gaussianTradeoff √(∑ j, μ κ ↑j ^ 2)
```

### `DPTheory.Paper03.boolCircuit_poly_round_comp_gdp_const_composition` (`theorem`, L7330)

```lean
theorem DPTheory.Paper03.boolCircuit_poly_round_comp_gdp_const_composition :
∀ (ℓ k : ℕ → ℕ),
  (DPTheory.Paper03.IsPolyBounded fun κ => ↑(k κ)) →
    ∀ (P Q : (κ r : ℕ) → (Fin r → Fin (ℓ κ) → Bool) → PMF (Fin (ℓ κ) → Bool))
      (cs : DPTheory.Paper03.BoolCircuitSuffixSamplers ℓ Q),
      (DPTheory.Paper03.IsPolyBounded fun κ => ∑ r ∈ Finset.range (k κ - 1), cs.S κ r) →
        ∀ (μ : ℕ → ℝ),
          (∀ (κ : ℕ), 0 ≤ μ κ) →
            DPTheory.Paper03.IsPolyBounded μ →
              (∀ C ∈ DPTheory.Paper03.PolySizeCircuits (DPTheory.Paper03.boolCircuitCostModel ℓ),
                  ∃ ν,
                    (∀ (κ : ℕ), 0 ≤ ν κ) ∧
                      DPTheory.Paper03.IsNegligible ν ∧
                        ∀ (κ : ℕ) (j : Fin (k κ)) (y_lt : Fin ↑j → Fin (ℓ κ) → Bool),
                          DPTheory.Paper03.gaussianTradeoff (μ κ)
                                (DPTheory.Paper03.pmfBoolProb (P κ (↑j) y_lt) (C κ)) -
                              ν κ ≤
                            1 - DPTheory.Paper03.pmfBoolProb (Q κ (↑j) y_lt) (C κ)) →
                DPTheory.Paper03.CompFDP (DPTheory.Paper03.RandPolyBoolCircuits k ℓ)
                  (fun κ => (DPTheory.Paper03.adaptiveTranscriptPMF (P κ) (k κ)).toMeasure)
                  (fun κ => (DPTheory.Paper03.adaptiveTranscriptPMF (Q κ) (k κ)).toMeasure) fun κ =>
                  DPTheory.Paper03.gaussianTradeoff (√↑(k κ) * μ κ)
```

### `DPTheory.Paper03.boolCircuit_poly_round_comp_epsDelta_composition` (`theorem`, L7361)

```lean
theorem DPTheory.Paper03.boolCircuit_poly_round_comp_epsDelta_composition :
∀ (ℓ k : ℕ → ℕ),
  (DPTheory.Paper03.IsPolyBounded fun κ => ↑(k κ)) →
    ∀ (P Q : (κ r : ℕ) → (Fin r → Fin (ℓ κ) → Bool) → PMF (Fin (ℓ κ) → Bool))
      (cs : DPTheory.Paper03.BoolCircuitSuffixSamplers ℓ Q),
      (DPTheory.Paper03.IsPolyBounded fun κ => ∑ r ∈ Finset.range (k κ - 1), cs.S κ r) →
        ∀ (ε δ : ℕ → ℕ → ℝ) (hε0 : ∀ (κ j : ℕ), 0 ≤ ε κ j) (hδ0 : ∀ (κ j : ℕ), 0 ≤ δ κ j),
          (∀ (κ : ℕ) (j : Fin (k κ)), δ κ ↑j ≤ 1) →
            ∀ {E : ℕ → ℝ},
              (∀ (κ : ℕ), 0 ≤ E κ) →
                DPTheory.Paper03.IsPolyBounded E →
                  (∀ (κ : ℕ) (j : Fin (k κ)), ε κ ↑j ≤ E κ) →
                    (∀
                        C ∈
                          DPTheory.Paper03.PolySizeCircuits
                            (DPTheory.Paper03.boolCircuitCostModel ℓ),
                        ∃ ν,
                          (∀ (κ : ℕ), 0 ≤ ν κ) ∧
                            DPTheory.Paper03.IsNegligible ν ∧
                              ∀ (κ : ℕ) (j : Fin (k κ)) (y_lt : Fin ↑j → Fin (ℓ κ) → Bool),
                                DPTheory.epsDeltaSymTradeoff (ε κ ↑j) (δ κ ↑j)
                                      (DPTheory.Paper03.pmfBoolProb (P κ (↑j) y_lt) (C κ)) -
                                    ν κ ≤
                                  1 - DPTheory.Paper03.pmfBoolProb (Q κ (↑j) y_lt) (C κ)) →
                      DPTheory.Paper03.CompFDP (DPTheory.Paper03.RandPolyBoolCircuits k ℓ)
                        (fun κ => (DPTheory.Paper03.adaptiveTranscriptPMF (P κ) (k κ)).toMeasure)
                        (fun κ => (DPTheory.Paper03.adaptiveTranscriptPMF (Q κ) (k κ)).toMeasure)
                        fun κ =>
                        DPTheory.Paper03.tensorTradeoff (k κ)
                          (fun j => DPTheory.epsDeltaSymTradeoff (ε κ ↑j) (δ κ ↑j)) ⋯
```

## 3. Compiled Non-Vacuity Witnesses (7)

### `DPTheory.Paper03.witness_ind_cpa_poly_circuit_composition` (`theorem`, L7675)

```lean
theorem DPTheory.Paper03.witness_ind_cpa_poly_circuit_composition :
∀ (p c k : ℕ → ℕ),
  (DPTheory.Paper03.IsPolyBounded fun κ => ↑(k κ)) →
    ∀ {SK : ℕ → Type}
      (E : (κ : ℕ) → DPTheory.Paper03.PKE (Fin (p κ) → Bool) (SK κ) (Fin (c κ) → Bool)),
      (∀
          C ∈
            DPTheory.Paper03.PolySizeCircuits
              (DPTheory.Paper03.boolCircuitCostModel fun κ => p κ + c κ),
          ∃ ν,
            (∀ (κ : ℕ), 0 ≤ ν κ) ∧
              DPTheory.Paper03.IsNegligible ν ∧
                ∀ (κ : ℕ),
                  |DPTheory.Paper03.pmfBoolProb ((E κ).challengeBits false) (C κ) -
                        DPTheory.Paper03.pmfBoolProb ((E κ).challengeBits true) (C κ)| ≤
                    ν κ) →
        DPTheory.Paper03.CompFDP (DPTheory.Paper03.RandPolyBoolCircuits k fun κ => p κ + c κ)
          (fun κ =>
            (DPTheory.Paper03.adaptiveTranscriptPMF (fun x x_1 => (E κ).challengeBits false)
                (k κ)).toMeasure)
          (fun κ =>
            (DPTheory.Paper03.adaptiveTranscriptPMF (fun x x_1 => (E κ).challengeBits true)
                (k κ)).toMeasure)
          fun κ => DPTheory.Paper03.tensorTradeoff (k κ) (fun x => DPTheory.Paper03.idTradeoff) ⋯
```

### `DPTheory.Paper03.prop1_nonvacuous` (`theorem`, L7795)

```lean
theorem DPTheory.Paper03.prop1_nonvacuous :
(DPTheory.Paper03.CompFDP DPTheory.Paper03.oneCoordObservers
    (fun x => (DPTheory.Paper03.otpPKE.M₁ false).toMeasure)
    (fun x => (DPTheory.Paper03.otpPKE.M₁ true).toMeasure) fun x => DPTheory.Paper03.idTradeoff) ∧
  (∀ (x : ℕ) (y₁ : Bool × Bool),
      ∀ α ∈ Set.Icc 0 1,
        DPTheory.tradeoffFn (DPTheory.Paper03.otpPKE.M₂ false y₁).toMeasure
            (DPTheory.Paper03.otpPKE.M₂ true y₁).toMeasure α =
          DPTheory.Paper03.idTradeoff α) ∧
    (∀ (x : ℕ),
        DPTheory.tradeoffFn
            ((DPTheory.Paper03.wire2 (Bool × Bool)).pushMeasure
              (DPTheory.Paper03.otpPKE.M₁₂ false).toMeasure)
            ((DPTheory.Paper03.wire2 (Bool × Bool)).pushMeasure
              (DPTheory.Paper03.otpPKE.M₁₂ true).toMeasure)
            0 =
          0) ∧
      ∀ (O₁₂ : Set (ℕ → DPTheory.Paper03.BinaryObserver ((Bool × Bool) × Bool))),
        (fun x => DPTheory.Paper03.wire2 (Bool × Bool)) ∈ O₁₂ →
          ¬DPTheory.Paper03.CompFDP O₁₂ (fun x => (DPTheory.Paper03.otpPKE.M₁₂ false).toMeasure)
              (fun x => (DPTheory.Paper03.otpPKE.M₁₂ true).toMeasure) fun x =>
              DPTheory.Paper03.tensorTradeoff 2 (fun x => DPTheory.Paper03.idTradeoff) ⋯
```

### `DPTheory.Paper03.witness_boolCircuit_theorem1_fdp` (`theorem`, L7995)

```lean
theorem DPTheory.Paper03.witness_boolCircuit_theorem1_fdp :
have hq := ⋯;
DPTheory.Paper03.witnessUnifAdaptiveP 0 0 Fin.elim0 ≠
    DPTheory.Paper03.witnessXorAdaptiveQ (2 / 3) hq 0 0 Fin.elim0 ∧
  DPTheory.Paper03.CompFDP (DPTheory.Paper03.RandPolyBoolCircuits (fun κ => κ + 1) fun x => 1)
    (fun κ =>
      (DPTheory.Paper03.adaptiveTranscriptPMF (DPTheory.Paper03.witnessUnifAdaptiveP κ)
          (κ + 1)).toMeasure)
    (fun κ =>
      (DPTheory.Paper03.adaptiveTranscriptPMF (DPTheory.Paper03.witnessXorAdaptiveQ (2 / 3) hq κ)
          (κ + 1)).toMeasure)
    fun κ =>
    DPTheory.Paper03.tensorTradeoff (κ + 1) (fun x => DPTheory.epsDeltaSymTradeoff (Real.log 2) 0) ⋯
```

### `DPTheory.Paper03.witness_boolCircuit_cor1_gdp_const` (`theorem`, L8051)

```lean
theorem DPTheory.Paper03.witness_boolCircuit_cor1_gdp_const :
let q := DPTheory.Paper03.stdNormalCDF 1;
have hq := ⋯;
DPTheory.Paper03.witnessUnifAdaptiveP 0 0 Fin.elim0 ≠
    DPTheory.Paper03.witnessXorAdaptiveQ q hq 0 0 Fin.elim0 ∧
  DPTheory.Paper03.CompFDP (DPTheory.Paper03.RandPolyBoolCircuits (fun κ => κ + 1) fun x => 1)
    (fun κ =>
      (DPTheory.Paper03.adaptiveTranscriptPMF (DPTheory.Paper03.witnessUnifAdaptiveP κ)
          (κ + 1)).toMeasure)
    (fun κ =>
      (DPTheory.Paper03.adaptiveTranscriptPMF (DPTheory.Paper03.witnessXorAdaptiveQ q hq κ)
          (κ + 1)).toMeasure)
    fun κ => DPTheory.Paper03.gaussianTradeoff (√↑(κ + 1) * 1)
```

### `DPTheory.Paper03.witness_boolCircuit_cor1_gdp_heterogeneous` (`theorem`, L8089)

```lean
theorem DPTheory.Paper03.witness_boolCircuit_cor1_gdp_heterogeneous :
let q := DPTheory.Paper03.stdNormalCDF 1;
have hq := ⋯;
have μ := fun x j => if j = 0 then 1 else 2;
DPTheory.Paper03.CompFDP (DPTheory.Paper03.RandPolyBoolCircuits (fun κ => κ + 1) fun x => 1)
  (fun κ =>
    (DPTheory.Paper03.adaptiveTranscriptPMF (DPTheory.Paper03.witnessUnifAdaptiveP κ)
        (κ + 1)).toMeasure)
  (fun κ =>
    (DPTheory.Paper03.adaptiveTranscriptPMF (DPTheory.Paper03.witnessXorAdaptiveQ q hq κ)
        (κ + 1)).toMeasure)
  fun κ => DPTheory.Paper03.gaussianTradeoff √(∑ j, μ κ ↑j ^ 2)
```

### `DPTheory.Paper03.witness_boolCircuit_cor_epsDelta` (`theorem`, L8132)

```lean
theorem DPTheory.Paper03.witness_boolCircuit_cor_epsDelta :
have hq := ⋯;
DPTheory.Paper03.CompFDP (DPTheory.Paper03.RandPolyBoolCircuits (fun κ => κ + 1) fun x => 1)
  (fun κ =>
    (DPTheory.Paper03.adaptiveTranscriptPMF (DPTheory.Paper03.witnessUnifAdaptiveP κ)
        (κ + 1)).toMeasure)
  (fun κ =>
    (DPTheory.Paper03.adaptiveTranscriptPMF (DPTheory.Paper03.witnessXorAdaptiveQ (2 / 3) hq κ)
        (κ + 1)).toMeasure)
  fun κ =>
  DPTheory.Paper03.tensorTradeoff (κ + 1) (fun x => DPTheory.epsDeltaSymTradeoff (Real.log 2) 0) ⋯
```

### `DPTheory.Paper03.witness_bathtub_and_backward_pullback` (`theorem`, L8164)

```lean
theorem DPTheory.Paper03.witness_bathtub_and_backward_pullback :
have hlog2 := ⋯;
let f := DPTheory.epsDeltaSymTradeoff (Real.log 2) 0;
have hf := ⋯;
have P := DPTheory.Paper03.witnessBernBoolPMF (1 / 2) ⋯;
have E := DPTheory.Paper03.boolToReal;
(∀ α ∈ Set.Icc 0 1,
    f α ≤ DPTheory.tradeoffFn P.toMeasure (DPTheory.Paper03.bathtubPMF P f ⋯ E).toMeasure α) ∧
  (∀ (Q' : PMF Bool),
      (∀ α ∈ Set.Icc 0 1, f α ≤ DPTheory.tradeoffFn P.toMeasure Q'.toMeasure α) →
        DPTheory.Paper03.pmfExpect Q' E ≤
          DPTheory.Paper03.pmfExpect (DPTheory.Paper03.bathtubPMF P f ⋯ E) E) ∧
    ∀ α ∈ Set.Icc 0 1,
      DPTheory.Paper03.tensorTradeoff 2 (fun x => f) ⋯ α ≤
        DPTheory.tradeoffFn (DPTheory.Paper03.adaptiveTranscriptPMF (fun x x_1 => P) 2).toMeasure
          (DPTheory.Paper03.adaptiveTranscriptPMF (fun x x_1 => DPTheory.Paper03.bathtubPMF P f ⋯ E)
              2).toMeasure
          α
```

## 4. Negative-Control / Anti-Gaming Theorems (5)

### `DPTheory.Paper03.decryptable_transcript_reveals_input` (`theorem`, L7394)

```lean
theorem DPTheory.Paper03.decryptable_transcript_reveals_input :
∀ {PK : Type u_1} {CT : Type u_2} [Countable PK] [Countable CT] [inst : MeasurableSpace PK]
  [DiscreteMeasurableSpace PK] [inst_2 : MeasurableSpace CT] [DiscreteMeasurableSpace CT]
  (M₁ : Bool → PMF (PK × CT)) (decrypt : PK × CT → Bool),
  (∀ (w : Bool) (y₁ : PK × CT), (M₁ w) y₁ ≠ 0 → decrypt y₁ = w) →
    have M₂ := fun x y₁ => PMF.pure (decrypt y₁);
    have M₁₂ := fun w => (M₁ w).bind fun y₁ => PMF.map (fun y₂ => (y₁, y₂)) (M₂ w y₁);
    have D :=
      { acceptProb := fun p => DPTheory.Paper03.boolToReal p.2, measurable_acceptProb := ⋯,
        acceptProb_mem_Icc := ⋯ };
    (∀ (y₁ : PK × CT),
        ∀ α ∈ Set.Icc 0 1,
          DPTheory.tradeoffFn (M₂ false y₁).toMeasure (M₂ true y₁).toMeasure α =
            DPTheory.Paper03.idTradeoff α) ∧
      D.prob (M₁₂ false).toMeasure = 0 ∧
        D.prob (M₁₂ true).toMeasure = 1 ∧
          DPTheory.tradeoffFn (D.pushMeasure (M₁₂ false).toMeasure)
              (D.pushMeasure (M₁₂ true).toMeasure) 0 =
            0
```

### `DPTheory.Paper03.unbounded_M2_breaks_comp_k2` (`theorem`, L7541)

```lean
theorem DPTheory.Paper03.unbounded_M2_breaks_comp_k2 :
∀ (PK SK CT : ℕ → Type) [∀ (κ : ℕ), Countable (PK κ)] [∀ (κ : ℕ), Countable (CT κ)]
  [inst : (κ : ℕ) → MeasurableSpace (PK κ)] [∀ (κ : ℕ), DiscreteMeasurableSpace (PK κ)]
  [inst_2 : (κ : ℕ) → MeasurableSpace (CT κ)] [∀ (κ : ℕ), DiscreteMeasurableSpace (CT κ)]
  (E : (κ : ℕ) → DPTheory.Paper03.PKE (PK κ) (SK κ) (CT κ))
  (O₁ : Set ((κ : ℕ) → DPTheory.Paper03.BinaryObserver (PK κ × CT κ))),
  (∀ D ∈ O₁,
      ∃ ν,
        (∀ (κ : ℕ), 0 ≤ ν κ) ∧
          DPTheory.Paper03.IsNegligible ν ∧
            ∀ (κ : ℕ),
              |(D κ).prob ((E κ).M₁ false).toMeasure - (D κ).prob ((E κ).M₁ true).toMeasure| ≤
                ν κ) →
    (DPTheory.Paper03.CompFDP O₁ (fun κ => ((E κ).M₁ false).toMeasure)
        (fun κ => ((E κ).M₁ true).toMeasure) fun x => DPTheory.Paper03.idTradeoff) ∧
      (∀ (κ : ℕ) (y₁ : PK κ × CT κ),
          ∀ α ∈ Set.Icc 0 1,
            DPTheory.tradeoffFn ((E κ).M₂ false y₁).toMeasure ((E κ).M₂ true y₁).toMeasure α =
              DPTheory.Paper03.idTradeoff α) ∧
        (∀ (κ : ℕ),
            DPTheory.tradeoffFn
                ((DPTheory.Paper03.wire2 (PK κ × CT κ)).pushMeasure ((E κ).M₁₂ false).toMeasure)
                ((DPTheory.Paper03.wire2 (PK κ × CT κ)).pushMeasure ((E κ).M₁₂ true).toMeasure) 0 =
              0) ∧
          ∀ (O₁₂ : Set ((κ : ℕ) → DPTheory.Paper03.BinaryObserver ((PK κ × CT κ) × Bool))),
            (fun κ => DPTheory.Paper03.wire2 (PK κ × CT κ)) ∈ O₁₂ →
              ¬DPTheory.Paper03.CompFDP O₁₂ (fun κ => ((E κ).M₁₂ false).toMeasure)
                  (fun κ => ((E κ).M₁₂ true).toMeasure) fun x =>
                  DPTheory.Paper03.tensorTradeoff 2 (fun x => DPTheory.Paper03.idTradeoff) ⋯
```

### `DPTheory.Paper03.plaintext_fails_ind_cpa` (`theorem`, L7610)

```lean
theorem DPTheory.Paper03.plaintext_fails_ind_cpa :
∀ (O₁ : Set (ℕ → DPTheory.Paper03.BinaryObserver (Unit × Bool))),
  (fun x => DPTheory.Paper03.wire2 Unit) ∈ O₁ →
    have E_plain :=
      { keyGen := PMF.pure ((), ()), enc := fun x w => PMF.pure w, dec := fun x c => c,
        correct := ⋯ };
    ¬∀ D ∈ O₁,
        ∃ ν,
          (∀ (κ : ℕ), 0 ≤ ν κ) ∧
            DPTheory.Paper03.IsNegligible ν ∧
              ∀ (κ : ℕ),
                |(D κ).prob (E_plain.M₁ false).toMeasure - (D κ).prob (E_plain.M₁ true).toMeasure| ≤
                  ν κ
```

### `DPTheory.Paper03.unnoised_transcript_fails_boolCircuit_compFDP` (`theorem`, L8189)

```lean
theorem DPTheory.Paper03.unnoised_transcript_fails_boolCircuit_compFDP :
have k := fun κ => κ + 1;
have ℓ := fun x => 1;
have P_det := fun κ => (PMF.pure fun x x_1 => false).toMeasure;
have Q_det := fun κ => (PMF.pure fun x x_1 => true).toMeasure;
(¬DPTheory.Paper03.CompFDP (DPTheory.Paper03.RandPolyBoolCircuits k ℓ) P_det Q_det fun κ =>
      DPTheory.Paper03.gaussianTradeoff √↑(k κ)) ∧
  ¬DPTheory.Paper03.CompFDP (DPTheory.Paper03.RandPolyBoolCircuits k ℓ) P_det Q_det fun κ =>
      DPTheory.Paper03.tensorTradeoff (k κ) (fun x => DPTheory.epsDeltaSymTradeoff (Real.log 2) 0) ⋯
```

### `DPTheory.Paper03.zero_measure_not_probApproxDP_paper03` (`theorem`, L8324)

```lean
theorem DPTheory.Paper03.zero_measure_not_probApproxDP_paper03 :
∀ {α : Type u_1} {β : Type u_2} [Nonempty α] [inst : MeasurableSpace β] (Adj : α → α → Prop)
  (ε δ : ℝ), ¬DPTheory.ProbApproxDP (fun x => 0) Adj ε δ
```

## 5. Index of Remaining Public Declarations (148)

| Line | Kind | Declaration |
|---:|---|---|
| L158 | `theorem` | `DPTheory.Paper03.validTradeoff_f_one_eq_zero` |
| L162 | `theorem` | `DPTheory.Paper03.validTradeoff_f_zero_le_one` |
| L166 | `theorem` | `DPTheory.Paper03.validTradeoff_f_nonneg` |
| L170 | `theorem` | `DPTheory.Paper03.validTradeoff_f_le_one_sub` |
| L174 | `theorem` | `DPTheory.Paper03.validTradeoff_f_le_one` |
| L183 | `theorem` | `DPTheory.Paper03.tradeoffModulus_nonneg` |
| L189 | `theorem` | `DPTheory.Paper03.validTradeoff_sub_le_modulus` |
| L222 | `theorem` | `DPTheory.Paper03.tradeoffModulus_bound` |
| L248 | `theorem` | `DPTheory.Paper03.validTradeoff_le_shift_add_modulus` |
| L264 | `theorem` | `DPTheory.Paper03.isContinuousTradeoff_epsDeltaSym` |
| L312 | `theorem` | `DPTheory.Paper03.tradeoffModulus_epsDeltaSym` |
| L332 | `theorem` | `DPTheory.Paper03.tradeoffModulus_epsDeltaSym_exp_neg` |
| L356 | `theorem` | `DPTheory.Paper03.hasPolyLogInvModulus_epsDeltaSym` |
| L423 | `theorem` | `DPTheory.Paper03.bernMeasure_isProbability` |
| L431 | `theorem` | `DPTheory.Paper03.bernMeasure_true` |
| L434 | `theorem` | `DPTheory.Paper03.bernMeasure_false` |
| L437 | `theorem` | `DPTheory.Paper03.integral_bernMeasure` |
| L449 | `theorem` | `DPTheory.Paper03.tradeoffFn_bernMeasure_le_vertex` |
| L465 | `theorem` | `DPTheory.Paper03.tradeoffFn_bernMeasure_ge` |
| L551 | `theorem` | `DPTheory.Paper03.BinaryObserver.integrable` |
| L559 | `theorem` | `DPTheory.Paper03.BinaryObserver.prob_mem_Icc` |
| L567 | `theorem` | `DPTheory.Paper03.BinaryObserver.prob_compl` |
| L584 | `theorem` | `DPTheory.Paper03.BinaryObserver.bind_eq_pushMeasure` |
| L828 | `theorem` | `DPTheory.Paper03.measurable_bernoulliMixKernel` |
| L849 | `theorem` | `DPTheory.Paper03.bind_bernoulliMixKernel` |
| L1009 | `theorem` | `DPTheory.Paper03.isBernoulliMixtureClosed_nat_markov` |
| L1027 | `theorem` | `DPTheory.Paper03.observerTradeoff_convex_and_lipschitz` |
| L1183 | `theorem` | `DPTheory.Paper03.isContinuousTradeoff_id` |
| L1269 | `theorem` | `DPTheory.Paper03.canonicalStieltjes_apply_of_neg` |
| L1274 | `theorem` | `DPTheory.Paper03.canonicalStieltjes_apply_of_mem_Icc` |
| L1279 | `theorem` | `DPTheory.Paper03.canonicalStieltjes_apply_of_gt_one` |
| L1285 | `theorem` | `DPTheory.Paper03.canonicalStieltjes_tendsto_atBot` |
| L1291 | `theorem` | `DPTheory.Paper03.canonicalStieltjes_tendsto_atTop` |
| L1306 | `theorem` | `DPTheory.Paper03.instIsProbabilityMeasureCanonicalQ` |
| L1311 | `theorem` | `DPTheory.Paper03.instIsProbabilityMeasureCanonicalP` |
| L1314 | `theorem` | `DPTheory.Paper03.canonicalQ_Iic` |
| L1323 | `theorem` | `DPTheory.Paper03.canonicalP_Iic` |
| L1330 | `theorem` | `DPTheory.Paper03.canonicalP_eq_volume_restrict_Icc` |
| L1360 | `theorem` | `DPTheory.Paper03.integral_indicator_Iic_canonicalQ` |
| L1367 | `theorem` | `DPTheory.Paper03.integral_indicator_Iic_canonicalP` |
| L1499 | `theorem` | `DPTheory.Paper03.tradeoffFn_canonicalPair` |
| L1812 | `theorem` | `DPTheory.Paper03.isValidTradeoff_tensorTradeoff` |
| L1819 | `theorem` | `DPTheory.Paper03.continuousOn_tradeoffFn` |
| L1984 | `theorem` | `DPTheory.Paper03.isContinuousTradeoff_tradeoffFn` |
| L1991 | `theorem` | `DPTheory.Paper03.isContinuousTradeoff_tensorTradeoff` |
| L1998 | `theorem` | `DPTheory.Paper03.tensorTradeoff_id` |
| L2007 | `theorem` | `DPTheory.Paper03.tensorTradeoff_one` |
| L2043 | `theorem` | `DPTheory.Paper03.isContinuousTradeoff_gaussianTradeoff` |
| L2047 | `theorem` | `DPTheory.Paper03.gaussianReal_apply_eq_integral` |
| L2055 | `theorem` | `DPTheory.Paper03.stdNormalCDF_eq_integral` |
| L2059 | `theorem` | `DPTheory.Paper03.stdNormalCDF_strictMono` |
| L2078 | `theorem` | `DPTheory.Paper03.stdNormalCDF_continuous` |
| L2102 | `theorem` | `DPTheory.Paper03.stdNormalCDF_mem_Ioo` |
| L2129 | `theorem` | `DPTheory.Paper03.stdNormalCDF_tendsto_atTop` |
| L2150 | `theorem` | `DPTheory.Paper03.stdNormalCDF_neg` |
| L2171 | `theorem` | `DPTheory.Paper03.stdNormalCDF_tendsto_atBot` |
| L2178 | `theorem` | `DPTheory.Paper03.exists_stdNormalCDF_eq` |
| L2186 | `theorem` | `DPTheory.Paper03.gaussianReal_Iic_eq_stdNormalCDF` |
| L2195 | `theorem` | `DPTheory.Paper03.gaussianTradeoff_one_sub_cdf` |
| L2295 | `theorem` | `DPTheory.Paper03.gaussianTradeoff_zero_eq_one` |
| L2313 | `theorem` | `DPTheory.Paper03.gaussian_tail_upper` |
| L2363 | `theorem` | `DPTheory.Paper03.gaussian_tail_lower` |
| L2407 | `theorem` | `DPTheory.Paper03.tradeoffModulus_gaussianTradeoff_exp_neg` |
| L2459 | `theorem` | `DPTheory.Paper03.hasPolyLogInvModulus_gaussian` |
| L2568 | `theorem` | `DPTheory.Paper03.gaussianReal_pi_map_linear` |
| L2641 | `theorem` | `DPTheory.Paper03.gaussian_pi_tradeoff_eq` |
| L2838 | `theorem` | `DPTheory.Paper03.tensorTradeoff_gaussian` |
| L3003 | `theorem` | `DPTheory.Paper03.tensorTradeoff_gaussian_const` |
| L3041 | `theorem` | `DPTheory.Paper03.pmf_sum_toReal` |
| L3048 | `theorem` | `DPTheory.Paper03.integral_pmf_toMeasure` |
| L3056 | `theorem` | `DPTheory.Paper03.pmfTailProb_add_leProb` |
| L3068 | `theorem` | `DPTheory.Paper03.pmfTailProb_mem_Icc` |
| L3075 | `theorem` | `DPTheory.Paper03.pmfLeProb_mem_Icc` |
| L3081 | `theorem` | `DPTheory.Paper03.pmfBoolProb_mem_Icc` |
| L3088 | `theorem` | `DPTheory.Paper03.pmfTailProb_antitone` |
| L3099 | `theorem` | `DPTheory.Paper03.pmfExpect_eq_integral_tailProb` |
| L3135 | `theorem` | `DPTheory.Paper03.le_scoreMax` |
| L3138 | `theorem` | `DPTheory.Paper03.scoreMax_mem_Icc` |
| L3150 | `theorem` | `DPTheory.Paper03.bathtubOrder_antitone` |
| L3154 | `theorem` | `DPTheory.Paper03.bathtubOrder_zero_eq_scoreMax` |
| L3167 | `theorem` | `DPTheory.Paper03.bathtubPrefix_zero` |
| L3170 | `theorem` | `DPTheory.Paper03.bathtubPrefix_card` |
| L3178 | `theorem` | `DPTheory.Paper03.bathtubPrefix_succ` |
| L3190 | `theorem` | `DPTheory.Paper03.bathtubPrefix_mono` |
| L3198 | `theorem` | `DPTheory.Paper03.bathtubPrefix_mem_Icc` |
| L3215 | `theorem` | `DPTheory.Paper03.bathtubWeight_nonneg` |
| L3224 | `theorem` | `DPTheory.Paper03.bathtubWeight_sum_prefix` |
| L3251 | `theorem` | `DPTheory.Paper03.bathtubWeight_sum_all` |
| L3269 | `theorem` | `DPTheory.Paper03.bathtubPMF_apply_order` |
| L3331 | `theorem` | `DPTheory.Paper03.bathtub_fdp` |
| L3578 | `theorem` | `DPTheory.Paper03.bathtub_superlevel_prob` |
| L3641 | `theorem` | `DPTheory.Paper03.bathtub_layer_cake_gap` |
| L3669 | `theorem` | `DPTheory.Paper03.bathtub_lp_optimal` |
| L3740 | `theorem` | `DPTheory.Paper03.boolToReal_mem_Icc` |
| L3743 | `theorem` | `DPTheory.Paper03.boolToReal_sq` |
| L3746 | `theorem` | `DPTheory.Paper03.measurable_boolToReal` |
| L3754 | `theorem` | `DPTheory.Paper03.scoreOfCircuit_mem_Icc` |
| L3778 | `theorem` | `DPTheory.Paper03.empiricalScore_eq_card_div` |
| L3788 | `theorem` | `DPTheory.Paper03.empiricalScore_mem_Icc` |
| L3796 | `theorem` | `DPTheory.Paper03.measurable_empiricalScore` |
| L3803 | `theorem` | `DPTheory.Paper03.thresholdCircuit_iff_empiricalScore_gt` |
| L3823 | `theorem` | `DPTheory.Paper03.hoeffding_empirical_tail` |
| L3869 | `theorem` | `DPTheory.Paper03.empirical_overshoot_variance_bound` |
| L4030 | `theorem` | `DPTheory.Paper03.horizontal_shift_expected_gap` |
| L4754 | `theorem` | `DPTheory.Paper03.pmfExpect_adaptiveTranscriptPMF_succ` |
| L4807 | `theorem` | `DPTheory.Paper03.discreteMeasurableSpace_fin_pi` |
| L4820 | `theorem` | `DPTheory.Paper03.adaptiveTranscriptPMF_toMeasure_eq_adaptivePi` |
| L5188 | `theorem` | `DPTheory.Paper03.adaptiveTranscriptPMF_eq_bind_suffixRun` |
| L5203 | `theorem` | `DPTheory.Paper03.adaptiveTranscriptPMF_congr` |
| L5214 | `theorem` | `DPTheory.Paper03.suffixRun_congr` |
| L5225 | `theorem` | `DPTheory.Paper03.pmfExpect_bind` |
| L5256 | `theorem` | `DPTheory.Paper03.realSuffixScore_mem_Icc` |
| L5275 | `theorem` | `DPTheory.Paper03.hybrid_step_identity` |
| L5319 | `theorem` | `DPTheory.Paper03.hybrid_telescope_identity` |
| L5837 | `theorem` | `DPTheory.Paper03.polySize_threshold_closure` |
| L5929 | `theorem` | `DPTheory.Paper03.SuffixMechanismSamplers.measurable_runSuffix` |
| L5974 | `theorem` | `DPTheory.Paper03.SuffixMechanismSamplers.law_runSuffix` |
| L6099 | `theorem` | `DPTheory.Paper03.scoreOfCircuit_realSuffixCircuit` |
| L6391 | `def` | `DPTheory.Paper03.BoolGate.mapWires` |
| L6421 | `theorem` | `DPTheory.Paper03.evalWire_cons_of_lt` |
| L6436 | `def` | `DPTheory.Paper03.remapWire` |
| L6439 | `def` | `DPTheory.Paper03.appendDag` |
| L6446 | `theorem` | `DPTheory.Paper03.appendDag_length` |
| L6452 | `theorem` | `DPTheory.Paper03.appendDag_wf` |
| L6473 | `theorem` | `DPTheory.Paper03.evalWire_appendDag_old` |
| L6483 | `theorem` | `DPTheory.Paper03.evalWire_appendDag` |
| L6535 | `def` | `DPTheory.Paper03.BoolCircuit.constFalse` |
| L6538 | `theorem` | `DPTheory.Paper03.BoolCircuit.eval_constFalse` |
| L6542 | `theorem` | `DPTheory.Paper03.exists_boolCircuit` |
| L6631 | `def` | `DPTheory.Paper03.buildThresholdRow` |
| L6714 | `theorem` | `DPTheory.Paper03.exists_boolCircuit_threshold` |
| L6888 | `theorem` | `DPTheory.Paper03.minBoolCircuitSize_nonneg` |
| L6892 | `theorem` | `DPTheory.Paper03.minBoolCircuitSize_le` |
| L6951 | `def` | `DPTheory.Paper03.evalBoolSuffix` |
| L6965 | `theorem` | `DPTheory.Paper03.boolCircuit_suffixCompose_size_le` |
| L7090 | `def` | `DPTheory.Paper03.BoolCircuit.bnot` |
| L7094 | `theorem` | `DPTheory.Paper03.BoolCircuit.eval_bnot` |
| L7098 | `theorem` | `DPTheory.Paper03.BoolCircuit.size_bnot` |
| L7142 | `def` | `DPTheory.Paper03.MultiBoolCircuit.castInput` |
| L7146 | `theorem` | `DPTheory.Paper03.MultiBoolCircuit.castInput_size` |
| L7150 | `theorem` | `DPTheory.Paper03.MultiBoolCircuit.castInput_eval_flat` |
| L7157 | `theorem` | `DPTheory.Paper03.BoolCircuitSuffixSamplers.runSuffix_eq_evalBoolSuffix` |
| L7281 | `theorem` | `DPTheory.Paper03.boolCircuit_hround_of_unconditional` |
| L7520 | `theorem` | `DPTheory.Paper03.PKE.brute_correct` |
| L7747 | `theorem` | `DPTheory.Paper03.wire2_mem_oneCoordObservers` |
| L7750 | `theorem` | `DPTheory.Paper03.otpPKE_M₁` |
| L7753 | `theorem` | `DPTheory.Paper03.toy_xor_encryption_broken_by_two_input_circuit` |
| L7776 | `theorem` | `DPTheory.Paper03.otpPKE_ind_cpa` |
