# Kernel SpecAudit Ledger: `DistributedDPSeparations.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/DistributedDPSeparations.lean` |
| Module | `DPTheory.Papers.DistributedDPSeparations` |
| SHA-256 | `4b4059b003eeced949e93ed811606ae1b2840bc85eb4b3c47ac20ceff4039a88` |
| Line Count | 7,964 |
| Total Local Kernel Declarations | 1,056 |
| User-Visible Declarations | 502 (502 public, 0 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 5 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 175 / 175 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 14 |
| Negative-Control / Anti-Gaming Theorems | 6 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (177)

### `DPTheory.Distributed.Ball` (`abbrev`, L186)

```lean
abbrev DPTheory.Distributed.Ball :
ℕ → Type
:=
fun d => { x // ∑ j, x j ^ 2 ≤ 1 }
```

### `DPTheory.Distributed.encode` (`def`, L189)

```lean
def DPTheory.Distributed.encode :
{d : ℕ} → ℕ → DPTheory.Distributed.Ball d → Fin d → ℤ
:=
fun {d} n x j => ⌊↑n * (↑x j + 1)⌋
```

### `DPTheory.Distributed.counts` (`def`, L205)

```lean
def DPTheory.Distributed.counts :
{d n : ℕ} → (Fin n → DPTheory.Distributed.Ball d) → Fin d → ℤ
:=
fun {d n} D j => ∑ i, DPTheory.Distributed.encode n (D i) j
```

### `DPTheory.Distributed.query` (`def`, L206)

```lean
def DPTheory.Distributed.query :
{d n : ℕ} → (Fin n → DPTheory.Distributed.Ball d) → Fin d → ℝ
:=
fun {d n} D j => ↑(DPTheory.Distributed.counts D j)
```

### `DPTheory.Distributed.Vec` (`abbrev`, L264)

```lean
abbrev DPTheory.Distributed.Vec :
ℕ → Type
:=
fun d => Fin d → ℝ
```

### `DPTheory.Distributed.Hist` (`abbrev`, L265)

```lean
abbrev DPTheory.Distributed.Hist :
ℕ → Type
:=
fun d => Fin d → ℤ
```

### `DPTheory.Distributed.noise` (`def`, L267)

```lean
def DPTheory.Distributed.noise :
(d : ℕ) → NNReal → MeasureTheory.Measure (DPTheory.Distributed.Vec d)
:=
fun d v => MeasureTheory.Measure.pi fun x => ProbabilityTheory.gaussianReal 0 v
```

### `DPTheory.Distributed.bad` (`def`, L274)

```lean
def DPTheory.Distributed.bad :
(d : ℕ) → ℕ → Set (DPTheory.Distributed.Vec d)
:=
fun d B => {z | ↑B < ‖z‖}
```

### `DPTheory.Distributed.jitter` (`def`, L290)

```lean
def DPTheory.Distributed.jitter :
{d : ℕ} → ℕ → DPTheory.Distributed.Vec d → Fin d → ℤ
:=
fun {d} B z j => if z ∈ DPTheory.Distributed.bad d B then 0 else ⌊z j⌋
```

### `DPTheory.Distributed.reports` (`def`, L312)

```lean
def DPTheory.Distributed.reports :
{d n : ℕ} → ℕ → Fin n → DPTheory.Distributed.Ball d → DPTheory.Distributed.Vec d → Fin d → ℤ
:=
fun {d n} B i x z j =>
  DPTheory.Distributed.encode n x j + if ↑i = 0 then ↑B + DPTheory.Distributed.jitter B z j else 0
```

### `DPTheory.Distributed.view` (`def`, L328)

```lean
def DPTheory.Distributed.view :
{d n : ℕ} → ℕ → (Fin n → DPTheory.Distributed.Ball d) → DPTheory.Distributed.Vec d → Fin d → ℤ
:=
fun {d n} B D z j => DPTheory.Distributed.counts D j + ↑B + DPTheory.Distributed.jitter B z j
```

### `DPTheory.Distributed.law` (`def`, L345)

```lean
def DPTheory.Distributed.law :
{d n : ℕ} → ℕ → NNReal → (Fin n → DPTheory.Distributed.Ball d) → MeasureTheory.Measure (Fin d → ℤ)
:=
fun {d n} B v D =>
  MeasureTheory.Measure.map (DPTheory.Distributed.view B D) (DPTheory.Distributed.noise d v)
```

### `DPTheory.Distributed.decode` (`def`, L364)

```lean
def DPTheory.Distributed.decode :
{d : ℕ} → ℕ → ℕ → DPTheory.Distributed.Hist d → Fin d → ℝ
:=
fun {d} n B h j => (↑(h j) - ↑B) / ↑n - ↑n
```

### `DPTheory.Distributed.target` (`def`, L366)

```lean
def DPTheory.Distributed.target :
{d n : ℕ} → (Fin n → DPTheory.Distributed.Ball d) → Fin d → ℝ
:=
fun {d n} D j => ∑ i, ↑(D i) j
```

### `DPTheory.Distributed.sumRisk` (`def`, L398)

```lean
def DPTheory.Distributed.sumRisk :
{d n : ℕ} → ℕ → NNReal → (Fin n → DPTheory.Distributed.Ball d) → ENNReal
:=
fun {d n} B v D =>
  ∫⁻ (h : Fin d → ℤ),
    ENNReal.ofReal
      (∑ j,
        (DPTheory.Distributed.decode n B h j - DPTheory.Distributed.target D j) ^
          2) ∂DPTheory.Distributed.law B v D
```

### `DPTheory.Distributed.shifted` (`def`, L437)

```lean
def DPTheory.Distributed.shifted :
{d n : ℕ} → NNReal → (Fin n → DPTheory.Distributed.Ball d) → MeasureTheory.Measure (Fin d → ℝ)
:=
fun {d n} v D =>
  MeasureTheory.Measure.pi fun j =>
    ProbabilityTheory.gaussianReal (DPTheory.Distributed.query D j) v
```

### `DPTheory.Distributed.post` (`def`, L447)

```lean
def DPTheory.Distributed.post :
{d : ℕ} → ℕ → DPTheory.Distributed.Vec d → Fin d → ℤ
:=
fun {d} B z j => ⌊z j⌋ + ↑B
```

### `DPTheory.Distributed.corner` (`def`, L553)

```lean
def DPTheory.Distributed.corner :
{d : ℕ} → 1 ≤ d → (Fin d → Bool) → DPTheory.Distributed.Ball d
:=
fun {d} hd x => ⟨DPTheory.Paper13.embedHypercube d x, ⋯⟩
```

### `DPTheory.Distributed.restrictCube` (`def`, L556)

```lean
def DPTheory.Distributed.restrictCube :
{d n : ℕ} →
  {W : Type u_1} →
    {M : Type u_2} →
      [inst : Fintype W] →
        [inst_1 : Fintype M] →
          [inst_2 : DecidableEq M] →
            1 ≤ d →
              DPTheory.Paper13.ShuffleProtocol (DPTheory.Distributed.Ball d) W M n 1 →
                DPTheory.Paper13.ShuffleProtocol (Fin d → Bool) W M n 1
:=
fun {d n} {W} {M} [Fintype W] [Fintype M] [DecidableEq M] hd P =>
  { publicCoin := P.publicCoin,
    randomizer := fun i w x => P.randomizer i w (DPTheory.Distributed.corner hd x) }
```

### `DPTheory.Distributed.singleRisk` (`def`, L572)

```lean
def DPTheory.Distributed.singleRisk :
{d n : ℕ} →
  {W : Type u_1} →
    {M : Type u_2} →
      [inst : Fintype W] →
        [inst_1 : Fintype M] →
          [inst_2 : DecidableEq M] →
            DPTheory.Paper13.ShuffleProtocol (DPTheory.Distributed.Ball d) W M n 1 →
              (W →
                  DPTheory.Paper13.BoundedMultiset M (n * 1) →
                    MeasureTheory.Measure (DPTheory.Distributed.Vec d)) →
                (Fin n → DPTheory.Distributed.Ball d) → ENNReal
:=
fun {d n} {W} {M} [Fintype W] [Fintype M] [DecidableEq M] P A D =>
  ENNReal.ofReal (↑n ^ 2) *
    ∑ wh,
      (P.shuffleViewPMF D) wh *
        ∫⁻ (u : DPTheory.Distributed.Vec d),
          ENNReal.ofReal
            (DPTheory.Paper13.sqL2Dist d u fun j =>
              1 / ↑n * DPTheory.Distributed.target D j) ∂A wh.1 wh.2
```

### `DPTheory.Distributed.bit` (`def`, L612)

```lean
def DPTheory.Distributed.bit :
{d : ℕ} → Finset (Fin d) → DPTheory.Paper14.StaircaseSample d → PMF Bool
:=
fun {d} S x =>
  DPTheory.Paper13.pmfOfReal (DPTheory.Paper13.bernBit (1 / 2 + DPTheory.Paper14.yWalsh S x / 6)) ⋯
    ⋯
```

### `DPTheory.Distributed.data` (`def`, L627)

```lean
def DPTheory.Distributed.data :
{d L : ℕ} → 1 ≤ L → (Fin L ↪ Fin d) → PMF (DPTheory.Paper14.StaircaseSample d)
:=
fun {d L} hL j => DPTheory.Paper13.pmfOfReal (DPTheory.Paper14.truncProb j L) ⋯ ⋯
```

### `DPTheory.Distributed.answer` (`def`, L631)

```lean
def DPTheory.Distributed.answer :
{d L : ℕ} → 1 ≤ L → (Fin L ↪ Fin d) → Finset (Fin d) → PMF Bool
:=
fun {d L} hL j S => (DPTheory.Distributed.data hL j).bind (DPTheory.Distributed.bit S)
```

### `DPTheory.Distributed.margin` (`def`, L701)

```lean
def DPTheory.Distributed.margin :
ℕ → ℝ
:=
fun L => 1 / (24 * ↑L)
```

### `DPTheory.Distributed.Votes` (`abbrev`, L713)

```lean
abbrev DPTheory.Distributed.Votes :
ℕ → Type
:=
fun m => Fin m → Bool
```

### `DPTheory.Distributed.Batch` (`abbrev`, L714)

```lean
abbrev DPTheory.Distributed.Batch :
ℕ → ℕ → Type
:=
fun d m => Fin d → DPTheory.Distributed.Votes m
```

### `DPTheory.Distributed.History` (`abbrev`, L715)

```lean
abbrev DPTheory.Distributed.History :
ℕ → ℕ → ℕ → Type
:=
fun d m t => Fin t → DPTheory.Distributed.Batch d m
```

### `DPTheory.Distributed.tally` (`def`, L717)

```lean
def DPTheory.Distributed.tally :
{m : ℕ} → DPTheory.Distributed.Votes m → ℝ
:=
fun {m} x => ∑ i, if x i = true then 1 else 0
```

### `DPTheory.Distributed.pass` (`def`, L718)

```lean
def DPTheory.Distributed.pass :
{m : ℕ} → ℕ → DPTheory.Distributed.Votes m → Prop
:=
fun {m} L x => ↑m * (1 / 2 + DPTheory.Distributed.margin L) ≤ DPTheory.Distributed.tally x
```

### `DPTheory.Distributed.tailProb` (`def`, L719)

```lean
def DPTheory.Distributed.tailProb :
ℕ → ℕ → ℝ
:=
fun L m => Real.exp (-2 * ↑m * DPTheory.Distributed.margin L ^ 2)
```

### `DPTheory.Distributed.winners` (`def`, L751)

```lean
def DPTheory.Distributed.winners :
{d m : ℕ} → ℕ → Finset (Fin d) → DPTheory.Distributed.Batch d m → Finset (Fin d)
:=
fun {d m} L S x => {i | i ∉ S ∧ DPTheory.Distributed.pass L (x i)}
```

### `DPTheory.Distributed.batchLaw` (`def`, L754)

```lean
def DPTheory.Distributed.batchLaw :
{d L : ℕ} →
  1 ≤ L → (Fin L ↪ Fin d) → (m : ℕ) → Finset (Fin d) → PMF (DPTheory.Distributed.Batch d m)
:=
fun {d L} hL j m S =>
  DPTheory.Paper13.pmfPiFintype fun i =>
    DPTheory.Paper13.pmfPi fun x => DPTheory.Distributed.answer hL j (insert i S)
```

### `DPTheory.Distributed.selected` (`def`, L792)

```lean
def DPTheory.Distributed.selected :
{d m : ℕ} → ℕ → {t : ℕ} → DPTheory.Distributed.History d m t → Finset (Fin d)
:=
fun {d m} L x x_1 =>
  Nat.brecOn (motive := fun x => DPTheory.Distributed.History d m x → Finset (Fin d)) x
    (DPTheory.Distributed.selected._f L) x_1
```

### `DPTheory.Distributed.transcript` (`def`, L798)

```lean
def DPTheory.Distributed.transcript :
{d L : ℕ} → 1 ≤ L → (Fin L ↪ Fin d) → (m t : ℕ) → PMF (DPTheory.Distributed.History d m t)
:=
fun {d L} hL j m x => Nat.brecOn x (DPTheory.Distributed.transcript._f hL j m)
```

### `DPTheory.Distributed.rightPath` (`def`, L804)

```lean
def DPTheory.Distributed.rightPath :
{d L m : ℕ} → (Fin L ↪ Fin d) → {t : ℕ} → DPTheory.Distributed.History d m t → Prop
:=
fun {d L m} j x x_1 =>
  Nat.brecOn (motive := fun x => DPTheory.Distributed.History d m x → Prop) x
    (DPTheory.Distributed.rightPath._f j) x_1
```

### `DPTheory.Distributed.predictor` (`def`, L875)

```lean
def DPTheory.Distributed.predictor :
{d L m : ℕ} → DPTheory.Distributed.History d m L → (Fin d → Bool) → ℝ
:=
fun {d L m} h x =>
  1 / (2 * ↑L) * ∑ a, DPTheory.Paper14.walshX (DPTheory.Distributed.selected L fun i => h ⟨↑i, ⋯⟩) x
```

### `DPTheory.Distributed.repetitions` (`def`, L885)

```lean
def DPTheory.Distributed.repetitions :
ℕ → ℕ → ℕ
:=
fun L d => ⌈288 * ↑L ^ 2 * Real.log (3 * ↑L * ↑d)⌉₊
```

### `DPTheory.Distributed.Packing.E` (`abbrev`, L1161)

```lean
abbrev DPTheory.Distributed.Packing.E :
ℕ → Type
:=
fun d => EuclideanSpace ℝ (Fin d)
```

### `DPTheory.Distributed.Packing.center` (`def`, L1336)

```lean
def DPTheory.Distributed.Packing.center :
{X : Type u_1} → [Fintype X] → (X → ℝ) → (X → ℝ) → ℝ
:=
fun {X} [Fintype X] p f => (∑ x, p x * f x) / ∑ x, p x
```

### `DPTheory.Distributed.Packing.conditional` (`def`, L1413)

```lean
def DPTheory.Distributed.Packing.conditional :
{d : ℕ} → {X : Type u_1} → [Fintype X] → (X → ℝ) → (X → DPTheory.Distributed.Vec d) → Fin d → ℝ
:=
fun {d} {X} [Fintype X] p f k => DPTheory.Distributed.Packing.center p fun x => f x k
```

### `DPTheory.Distributed.Packing.avg` (`def`, L1426)

```lean
def DPTheory.Distributed.Packing.avg :
{X : Type u_1} → [Fintype X] → PMF X → (X → ℝ) → ℝ
:=
fun {X} [Fintype X] p f => ∑ x, DPTheory.Paper13.pmfReal p x * f x
```

### `DPTheory.Distributed.Packing.bayes` (`def`, L1461)

```lean
def DPTheory.Distributed.Packing.bayes :
{d n : ℕ} →
  {X : Type u_1} →
    {Y : Type u_2} →
      [Fintype X] →
        PMF X → (Fin n → X → PMF Y) → (X → DPTheory.Distributed.Vec d) → Fin n → Y → Fin d → ℝ
:=
fun {d n} {X} {Y} [Fintype X] π K f i y =>
  DPTheory.Distributed.Packing.conditional
    (fun x => DPTheory.Paper13.pmfReal π x * DPTheory.Paper13.pmfReal (K i x) y) f
```

### `DPTheory.Distributed.Packing.unshuffleView` (`def`, L1568)

```lean
def DPTheory.Distributed.Packing.unshuffleView :
{n : ℕ} →
  {W : Type u_3} →
    {M : Type u_4} → W × (Fin n → Sym (Option M) 1) → W × DPTheory.Paper13.BoundedMultiset M (n * 1)
:=
fun {n} {W} {M} wy =>
  (wy.1, DPTheory.Paper13.unpadFromSym (DPTheory.Paper13.paddedShuffleHist wy.2))
```

### `DPTheory.Distributed.Packing.scaled` (`def`, L1584)

```lean
def DPTheory.Distributed.Packing.scaled :
{d : ℕ} → ℕ → MeasureTheory.Measure (DPTheory.Distributed.Vec d) → DPTheory.Distributed.Vec d
:=
fun {d} n μ j => ↑n * ∫ (u : DPTheory.Distributed.Vec d), u j ∂μ
```

### `DPTheory.Distributed.gapFactor` (`def`, L1699)

```lean
def DPTheory.Distributed.gapFactor :
ℕ → ℝ → ℝ → ℝ
:=
fun n ε p => √↑n / Real.log ↑n * (ε / √(10000000 * (264 + 256 * p)))
```

### `DPTheory.Distributed.firstBit` (`def`, L1753)

```lean
def DPTheory.Distributed.firstBit :
DPTheory.Distributed.Ball 60 → Bool
:=
fun x => decide (0 ≤ ↑x 0)
```

### `DPTheory.Distributed.rrBall` (`def`, L1755)

```lean
def DPTheory.Distributed.rrBall :
(n : ℕ) → DPTheory.Paper13.ShuffleProtocol (DPTheory.Distributed.Ball 60) Unit Bool n 1
:=
fun n =>
  { publicCoin := PMF.pure (),
    randomizer := fun i w x =>
      (DPTheory.Paper13.rrOneMsgShuffleProtocol n 1).randomizer i w
        (DPTheory.Distributed.firstBit x) }
```

### `DPTheory.Distributed.rrAnalyze` (`def`, L1770)

```lean
def DPTheory.Distributed.rrAnalyze :
(n : ℕ) →
  Unit →
    DPTheory.Paper13.BoundedMultiset Bool (n * 1) →
      MeasureTheory.Measure (DPTheory.Distributed.Vec 60)
:=
fun n x h =>
  MeasureTheory.Measure.dirac fun j => if j = 0 then 2 * ↑(Multiset.count true ↑h) / ↑n - 1 else 0
```

### `DPTheory.Distributed.Sources` (`abbrev`, L1808)

```lean
abbrev DPTheory.Distributed.Sources :
ℕ → ℕ → Type
:=
fun d m => ℕ → Fin d → Fin m → PMF (DPTheory.Paper14.StaircaseSample d)
```

### `DPTheory.Distributed.sourceBatch` (`def`, L1812)

```lean
def DPTheory.Distributed.sourceBatch :
{d m : ℕ} →
  DPTheory.Distributed.Sources d m → ℕ → Finset (Fin d) → PMF (DPTheory.Distributed.Batch d m)
:=
fun {d m} P t S =>
  DPTheory.Paper13.pmfPiFintype fun i =>
    DPTheory.Paper13.pmfPi fun k => (P t i k).bind (DPTheory.Distributed.bit (insert i S))
```

### `DPTheory.Distributed.execute` (`def`, L1815)

```lean
def DPTheory.Distributed.execute :
{d m : ℕ} →
  ℕ → DPTheory.Distributed.Sources d m → (t : ℕ) → PMF (DPTheory.Distributed.History d m t)
:=
fun {d m} L P x => Nat.brecOn x (DPTheory.Distributed.execute._f L P)
```

### `DPTheory.Distributed.changes` (`def`, L1849)

```lean
def DPTheory.Distributed.changes :
{d m : ℕ} →
  DPTheory.Distributed.Sources d m → DPTheory.Distributed.Sources d m → ℕ → Fin d → Fin m → Prop
:=
fun {d m} P Q b i k => ∀ (t : ℕ) (j : Fin d) (l : Fin m), t ≠ b ∨ j ≠ i ∨ l ≠ k → P t j l = Q t j l
```

### `DPTheory.Distributed.Blocks.liftPoint` (`def`, L2025)

```lean
def DPTheory.Distributed.Blocks.liftPoint :
{d b g : ℕ} →
  (Fin g × Fin b ↪ Fin d) → Fin g → DPTheory.Distributed.Ball b → DPTheory.Distributed.Ball d
:=
fun {d b g} e i c =>
  let f := fun j => e (i, j);
  have hf := ⋯;
  ⟨Function.extend f (↑c) 0, ⋯⟩
```

### `DPTheory.Distributed.Blocks.zeroPoint` (`def`, L2046)

```lean
def DPTheory.Distributed.Blocks.zeroPoint :
(d : ℕ) → DPTheory.Distributed.Ball d
:=
fun d => ⟨0, ⋯⟩
```

### `DPTheory.Distributed.Blocks.db` (`def`, L2048)

```lean
def DPTheory.Distributed.Blocks.db :
{d n b g t m : ℕ} →
  (Fin g × Fin b ↪ Fin d) →
    (Fin g × Fin t ↪ Fin n) →
      (Fin m → DPTheory.Distributed.Ball b) → (Fin g → Fin m) → Fin n → DPTheory.Distributed.Ball d
:=
fun {d n b g t m} e r c w =>
  Function.extend (⇑r) (fun p => DPTheory.Distributed.Blocks.liftPoint e p.1 (c (w p.1))) fun x =>
    DPTheory.Distributed.Blocks.zeroPoint d
```

### `DPTheory.Distributed.cappedRisk` (`def`, L2279)

```lean
def DPTheory.Distributed.cappedRisk :
{d n : ℕ} →
  {W : Type u_1} →
    {M : Type u_2} →
      [inst : Fintype W] →
        [inst_1 : Fintype M] →
          [inst_2 : DecidableEq M] →
            {k : ℕ} →
              DPTheory.Paper13.ShuffleProtocol (DPTheory.Distributed.Ball d) W M n k →
                (W →
                    DPTheory.Paper13.BoundedMultiset M (n * k) →
                      MeasureTheory.Measure (DPTheory.Distributed.Vec d)) →
                  (Fin n → DPTheory.Distributed.Ball d) → ENNReal
:=
fun {d n} {W} {M} [Fintype W] [Fintype M] [DecidableEq M] {k} P A D =>
  ENNReal.ofReal (↑n ^ 2) *
    ∑ wh,
      (P.shuffleViewPMF D) wh *
        ∫⁻ (u : DPTheory.Distributed.Vec d),
          ENNReal.ofReal
            (DPTheory.Paper13.sqL2Dist d u fun j =>
              1 / ↑n * DPTheory.Distributed.target D j) ∂A wh.1 wh.2
```

### `DPTheory.Distributed.Regression.response` (`def`, L2452)

```lean
def DPTheory.Distributed.Regression.response :
{d : ℕ} → DPTheory.Distributed.Vec d → ℝ → DPTheory.Distributed.Vec (d + 1) → ℝ
:=
fun {d} θ σ z => ∑ j, θ j * z j.succ + σ * z 0
```

### `DPTheory.Distributed.Regression.risk` (`def`, L2457)

```lean
def DPTheory.Distributed.Regression.risk :
{d : ℕ} → DPTheory.Distributed.Vec d → ℝ → DPTheory.Distributed.Vec d → ℝ
:=
fun {d} θ σ w =>
  ∫ (z : DPTheory.Distributed.Vec (d + 1)),
    1 / 2 *
      (∑ j, w j * z j.succ - DPTheory.Distributed.Regression.response θ σ z) ^
        2 ∂DPTheory.Distributed.noise (d + 1) 1
```

### `DPTheory.Distributed.Regression.weight` (`def`, L2510)

```lean
def DPTheory.Distributed.Regression.weight :
{d L : ℕ} → ℝ → (Fin L ↪ Fin d) → DPTheory.Distributed.Vec d
:=
fun {d L} ρ j => Function.extend (⇑j) (fun a => ρ ^ ↑a) 0
```

### `DPTheory.Distributed.Regression.huber` (`def`, L2572)

```lean
def DPTheory.Distributed.Regression.huber :
ℝ → ℝ
:=
fun u => if |u| ≤ 4 then u ^ 2 / 8 else |u| - 2
```

### `DPTheory.Distributed.Regression.weighted` (`def`, L2601)

```lean
def DPTheory.Distributed.Regression.weighted :
{d : ℕ} → DPTheory.Distributed.Packing.E d → ℝ → DPTheory.Distributed.Packing.E d → ℝ
:=
fun {d} x y w =>
  1 / (2 * max √(2 * ↑d) ‖x‖) * DPTheory.Distributed.Regression.huber (2 * inner ℝ w x - y)
```

### `DPTheory.Distributed.Regression.joint` (`def`, L2726)

```lean
def DPTheory.Distributed.Regression.joint :
(d : ℕ) → MeasureTheory.Measure (DPTheory.Distributed.Packing.E d × ℝ)
:=
fun d =>
  (ProbabilityTheory.stdGaussian (DPTheory.Distributed.Packing.E d)).prod
    (ProbabilityTheory.gaussianReal 0 1)
```

### `DPTheory.Distributed.Regression.cost` (`def`, L2730)

```lean
def DPTheory.Distributed.Regression.cost :
{d : ℕ} →
  DPTheory.Distributed.Packing.E d →
    ℝ → DPTheory.Distributed.Packing.E d → DPTheory.Distributed.Packing.E d × ℝ → ℝ
:=
fun {d} θ σ w s => DPTheory.Distributed.Regression.weighted s.1 (inner ℝ θ s.1 + σ * s.2) w
```

### `DPTheory.Distributed.Regression.population` (`def`, L2733)

```lean
def DPTheory.Distributed.Regression.population :
{d : ℕ} → DPTheory.Distributed.Packing.E d → ℝ → DPTheory.Distributed.Packing.E d → ℝ
:=
fun {d} θ σ w =>
  ∫ (s : DPTheory.Distributed.Packing.E d × ℝ),
    DPTheory.Distributed.Regression.cost θ σ w s ∂DPTheory.Distributed.Regression.joint d
```

### `DPTheory.Distributed.Regression.flip` (`def`, L2766)

```lean
def DPTheory.Distributed.Regression.flip :
{d : ℕ} → DPTheory.Distributed.Packing.E d × ℝ → DPTheory.Distributed.Packing.E d × ℝ
:=
fun {d} s => (s.1, -s.2)
```

### `DPTheory.Distributed.Regression.testFn` (`def`, L2773)

```lean
def DPTheory.Distributed.Regression.testFn :
{d : ℕ} → DPTheory.Distributed.Packing.E d → DPTheory.Distributed.Packing.E d × ℝ → ℝ
:=
fun {d} u s => 1 - Real.cos (inner ℝ s.1 u) - ‖s.1‖ ^ 2 / (8 * ↑d) - s.2 ^ 2 / 8
```

### `DPTheory.Distributed.Regression.sparse` (`def`, L2887)

```lean
def DPTheory.Distributed.Regression.sparse :
{d L : ℕ} → ℝ → (Fin L ↪ Fin d) → DPTheory.Distributed.Packing.E d
:=
fun {d L} ρ j => WithLp.toLp 2 (DPTheory.Distributed.Regression.weight ρ j)
```

### `DPTheory.Distributed.Regression.phase` (`def`, L3168)

```lean
def DPTheory.Distributed.Regression.phase :
{d L : ℕ} → ℝ → ℕ → (Fin L ↪ Fin d) → Fin d → DPTheory.Distributed.Vec d × ℝ → ℝ
:=
fun {d L} ρ t g i s => (s.2 - ∑ a, if ↑a < t then ρ ^ ↑a * s.1 (g a) else 0) / ρ ^ t - s.1 i
```

### `DPTheory.Distributed.Regression.Bias` (`abbrev`, L3171)

```lean
abbrev DPTheory.Distributed.Regression.Bias :
Type
:=
{ a // 0 < a ∧ a ≤ 1 }
```

### `DPTheory.Distributed.Regression.cosineBit` (`def`, L3179)

```lean
def DPTheory.Distributed.Regression.cosineBit :
DPTheory.Distributed.Regression.Bias → ℝ → PMF Bool
:=
fun β x => DPTheory.Paper13.pmfOfReal (DPTheory.Paper13.bernBit (1 / 2 + ↑β * Real.cos x / 6)) ⋯ ⋯
```

### `DPTheory.Distributed.Regression.draw` (`def`, L3201)

```lean
def DPTheory.Distributed.Regression.draw :
{d L : ℕ} → ℝ → (Fin L ↪ Fin d) → DPTheory.Distributed.Vec (d + 1) → DPTheory.Distributed.Vec d × ℝ
:=
fun {d L} ρ j z =>
  (fun i => z i.succ,
    DPTheory.Distributed.Regression.response (DPTheory.Distributed.Regression.weight ρ j)
      (ρ ^ (L - 1)) z)
```

### `DPTheory.Distributed.Regression.mixed` (`def`, L3204)

```lean
def DPTheory.Distributed.Regression.mixed :
{d L : ℕ} →
  DPTheory.Distributed.Regression.Bias → ℝ → ℕ → (Fin L ↪ Fin d) → (Fin L ↪ Fin d) → Fin d → ℝ
:=
fun {d L} β ρ t g j i =>
  ∫ (z : DPTheory.Distributed.Vec (d + 1)),
    DPTheory.Paper13.pmfReal
      (DPTheory.Distributed.Regression.cosineBit β
        (DPTheory.Distributed.Regression.phase ρ t g i
          (DPTheory.Distributed.Regression.draw ρ j z)))
      true ∂DPTheory.Distributed.noise (d + 1) 1
```

### `DPTheory.Distributed.Regression.agree` (`def`, L3225)

```lean
def DPTheory.Distributed.Regression.agree :
{d L : ℕ} → ℕ → (Fin L ↪ Fin d) → (Fin L ↪ Fin d) → Prop
:=
fun {d L} t g j => ∀ (a : Fin L), ↑a < t → g a = j a
```

### `DPTheory.Distributed.Regression.residual` (`def`, L3227)

```lean
def DPTheory.Distributed.Regression.residual :
{d L : ℕ} → ℝ → ℕ → (Fin L ↪ Fin d) → DPTheory.Distributed.Vec d
:=
fun {d L} ρ t j => Function.extend (⇑j) (fun a => if ↑a < t then 0 else ρ ^ (↑a - t)) 0
```

### `DPTheory.Distributed.Regression.coef` (`def`, L3230)

```lean
def DPTheory.Distributed.Regression.coef :
{d L : ℕ} → ℝ → ℕ → (Fin L ↪ Fin d) → Fin d → DPTheory.Distributed.Vec (d + 1)
:=
fun {d L} ρ t j i =>
  Fin.cons (ρ ^ (L - 1 - t)) fun k =>
    DPTheory.Distributed.Regression.residual ρ t j k - if k = i then 1 else 0
```

### `DPTheory.Distributed.Regression.offset` (`def`, L3263)

```lean
def DPTheory.Distributed.Regression.offset :
ℕ → ℕ → ℝ → ℝ
:=
fun L t ρ => -((ρ ^ (L - 1 - t)) ^ 2 + ∑ a, (if ↑a < t then 0 else ρ ^ (↑a - t)) ^ 2 + 1) / 2
```

### `DPTheory.Distributed.Regression.rad` (`def`, L3327)

```lean
def DPTheory.Distributed.Regression.rad :
DPTheory.Distributed.Regression.Bias → ℝ → ℕ → ℝ
:=
fun β ρ q => ↑β * ρ ^ (q - 1) / 160
```

### `DPTheory.Distributed.Regression.report` (`def`, L3401)

```lean
def DPTheory.Distributed.Regression.report :
{d L : ℕ} →
  DPTheory.Distributed.Regression.Bias →
    ℝ → ℕ → (Fin L ↪ Fin d) → (Fin L ↪ Fin d) → Fin d → PMF Bool
:=
fun {d L} β ρ t g j i =>
  DPTheory.Paper13.pmfOfReal
    (DPTheory.Paper13.bernBit (DPTheory.Distributed.Regression.mixed β ρ t g j i)) ⋯ ⋯
```

### `DPTheory.Distributed.Regression.batch` (`def`, L3405)

```lean
def DPTheory.Distributed.Regression.batch :
{d L : ℕ} →
  DPTheory.Distributed.Regression.Bias →
    ℝ → ℕ → (m : ℕ) → (Fin L ↪ Fin d) → (Fin L ↪ Fin d) → PMF (DPTheory.Distributed.Batch d m)
:=
fun {d L} β ρ t m g j =>
  DPTheory.Paper13.pmfPiFintype fun i =>
    DPTheory.Paper13.pmfPi fun x => DPTheory.Distributed.Regression.report β ρ t g j i
```

### `DPTheory.Distributed.Regression.fits` (`def`, L3408)

```lean
def DPTheory.Distributed.Regression.fits :
{d L m : ℕ} →
  DPTheory.Distributed.Regression.Bias →
    ℝ → ℕ → ℕ → (Fin L ↪ Fin d) → (Fin L ↪ Fin d) → DPTheory.Distributed.Batch d m → Prop
:=
fun {d L m} β ρ t q g j x =>
  DPTheory.Distributed.Regression.agree t g j ∧
    ∀ (i : Fin d),
      |DPTheory.Distributed.tally (x i) - ↑m * DPTheory.Distributed.Regression.mixed β ρ t g j i| ≤
        ↑m * DPTheory.Distributed.Regression.rad β ρ q
```

### `DPTheory.Distributed.Regression.estimate` (`def`, L3412)

```lean
def DPTheory.Distributed.Regression.estimate :
{d L m : ℕ} →
  DPTheory.Distributed.Regression.Bias →
    ℝ → ℕ → ℕ → (Fin L ↪ Fin d) → DPTheory.Distributed.Batch d m → Fin L ↪ Fin d
:=
fun {d L m} β ρ t q g x =>
  if h : ∃ j, DPTheory.Distributed.Regression.fits β ρ t q g j x then h.choose else g
```

### `DPTheory.Distributed.Regression.tail` (`def`, L3426)

```lean
def DPTheory.Distributed.Regression.tail :
DPTheory.Distributed.Regression.Bias → ℝ → ℕ → ℕ → ℝ
:=
fun β ρ q m => 2 * Real.exp (-2 * ↑m * DPTheory.Distributed.Regression.rad β ρ q ^ 2)
```

### `DPTheory.Distributed.Regression.run` (`def`, L3474)

```lean
def DPTheory.Distributed.Regression.run :
{d L : ℕ} →
  DPTheory.Distributed.Regression.Bias →
    ℝ → ℕ → ℕ → (Fin L ↪ Fin d) → (Fin L ↪ Fin d) → ℕ → PMF (Fin L ↪ Fin d)
:=
fun {d L} β ρ q m g₀ j x => Nat.brecOn x (DPTheory.Distributed.Regression.run._f β ρ q m g₀ j)
```

### `DPTheory.Distributed.Regression.groupSize` (`def`, L3502)

```lean
def DPTheory.Distributed.Regression.groupSize :
DPTheory.Distributed.Regression.Bias → ℝ → ℕ → ℕ → ℕ → ℕ
:=
fun β ρ L k d =>
  ⌈12800 * Real.log (6 * ↑k * ↑d) / (↑β * ρ ^ (DPTheory.Paper14.ceilDiv L k - 1)) ^ 2⌉₊
```

### `DPTheory.Distributed.Regression.privacyBias` (`def`, L3558)

```lean
def DPTheory.Distributed.Regression.privacyBias :
{ε : ℝ} → 0 < ε → DPTheory.Distributed.Regression.Bias
:=
fun {ε} he => ⟨min ε 1, ⋯⟩
```

### `DPTheory.Distributed.Amplification.score` (`def`, L3740)

```lean
def DPTheory.Distributed.Amplification.score :
{X : Type u_1} → PMF X → PMF X → PMF X → ℝ → X → X → ℝ
:=
fun {X} a b p ε z y =>
  DPTheory.Paper13.pmfReal p z / DPTheory.Paper13.pmfReal a z *
    (DPTheory.Paper13.pmfReal a y / DPTheory.Paper13.pmfReal p y -
      (1 + ε) * (DPTheory.Paper13.pmfReal b y / DPTheory.Paper13.pmfReal p y))
```

### `DPTheory.Distributed.SignTuple.Msg` (`abbrev`, L3878)

```lean
abbrev DPTheory.Distributed.SignTuple.Msg :
ℕ → ℕ → Type
:=
fun d k => Fin k → Fin d → Bool
```

### `DPTheory.Distributed.SignTuple.sgn` (`def`, L3879)

```lean
def DPTheory.Distributed.SignTuple.sgn :
Bool → ℝ
:=
fun b => if b = true then 1 else -1
```

### `DPTheory.Distributed.SignTuple.coin` (`def`, L3881)

```lean
def DPTheory.Distributed.SignTuple.coin :
{d : ℕ} → DPTheory.Distributed.Ball d → Fin d → PMF Bool
:=
fun {d} x j =>
  have h := ⋯;
  DPTheory.Paper13.pmfOfReal (DPTheory.Paper13.bernBit ((1 + ↑x j) / 2)) ⋯ ⋯
```

### `DPTheory.Distributed.SignTuple.zero` (`def`, L3886)

```lean
def DPTheory.Distributed.SignTuple.zero :
(d : ℕ) → DPTheory.Distributed.Ball d
:=
fun d => ⟨0, ⋯⟩
```

### `DPTheory.Distributed.SignTuple.raw` (`def`, L3887)

```lean
def DPTheory.Distributed.SignTuple.raw :
{d : ℕ} → (k : ℕ) → DPTheory.Distributed.Ball d → PMF (DPTheory.Distributed.SignTuple.Msg d k)
:=
fun {d} k x =>
  DPTheory.Paper13.pmfPi fun x_1 => DPTheory.Paper13.pmfPi (DPTheory.Distributed.SignTuple.coin x)
```

### `DPTheory.Distributed.SignTuple.base` (`def`, L3889)

```lean
def DPTheory.Distributed.SignTuple.base :
(d k : ℕ) → PMF (DPTheory.Distributed.SignTuple.Msg d k)
:=
fun d k => DPTheory.Distributed.SignTuple.raw k (DPTheory.Distributed.SignTuple.zero d)
```

### `DPTheory.Distributed.SignTuple.tilt` (`def`, L3890)

```lean
def DPTheory.Distributed.SignTuple.tilt :
{d k : ℕ} → DPTheory.Distributed.Ball d → DPTheory.Distributed.SignTuple.Msg d k → ℝ
:=
fun {d k} x y => ∏ i, ∏ j, (1 + ↑x j * DPTheory.Distributed.SignTuple.sgn (y i j))
```

### `DPTheory.Distributed.SignTuple.cap` (`def`, L3941)

```lean
def DPTheory.Distributed.SignTuple.cap :
ℕ → ℝ
:=
fun k => Real.exp (512 * ↑k)
```

### `DPTheory.Distributed.SignTuple.drop` (`def`, L3942)

```lean
def DPTheory.Distributed.SignTuple.drop :
{d k : ℕ} → DPTheory.Distributed.Ball d → DPTheory.Distributed.SignTuple.Msg d k → ℝ
:=
fun {d k} x y =>
  if DPTheory.Distributed.SignTuple.cap k < DPTheory.Distributed.SignTuple.tilt x y then
    DPTheory.Paper13.pmfReal (DPTheory.Distributed.SignTuple.raw k x) y
  else 0
```

### `DPTheory.Distributed.SignTuple.lost` (`def`, L3943)

```lean
def DPTheory.Distributed.SignTuple.lost :
{d : ℕ} → ℕ → DPTheory.Distributed.Ball d → ℝ
:=
fun {d} k x => ∑ y, DPTheory.Distributed.SignTuple.drop x y
```

### `DPTheory.Distributed.SignTuple.mass` (`def`, L3944)

```lean
def DPTheory.Distributed.SignTuple.mass :
{d k : ℕ} → DPTheory.Distributed.Ball d → DPTheory.Distributed.SignTuple.Msg d k → ℝ
:=
fun {d k} x y =>
  (DPTheory.Paper13.pmfReal (DPTheory.Distributed.SignTuple.raw k x) y -
        DPTheory.Distributed.SignTuple.drop x y +
      (1 + DPTheory.Distributed.SignTuple.lost k x) *
        DPTheory.Paper13.pmfReal (DPTheory.Distributed.SignTuple.base d k) y) /
    2
```

### `DPTheory.Distributed.SignTuple.channel` (`def`, L3995)

```lean
def DPTheory.Distributed.SignTuple.channel :
{d : ℕ} → (k : ℕ) → DPTheory.Distributed.Ball d → PMF (DPTheory.Distributed.SignTuple.Msg d k)
:=
fun {d} k x => DPTheory.Paper13.pmfOfReal (DPTheory.Distributed.SignTuple.mass x) ⋯ ⋯
```

### `DPTheory.Distributed.SignTuple.pack` (`def`, L4011)

```lean
def DPTheory.Distributed.SignTuple.pack :
{d k : ℕ} →
  DPTheory.Distributed.SignTuple.Msg d k →
    DPTheory.Paper13.BoundedMultiset (DPTheory.Distributed.SignTuple.Msg d k) 1
:=
fun {d k} y => ⟨{y}, ⋯⟩
```

### `DPTheory.Distributed.SignTuple.protocol` (`def`, L4013)

```lean
def DPTheory.Distributed.SignTuple.protocol :
(n d k : ℕ) →
  DPTheory.Paper13.ShuffleProtocol (DPTheory.Distributed.Ball d) Unit
    (DPTheory.Distributed.SignTuple.Msg d k) n 1
:=
fun n d k =>
  { publicCoin := PMF.pure (),
    randomizer := fun x x_1 x_2 =>
      PMF.map DPTheory.Distributed.SignTuple.pack (DPTheory.Distributed.SignTuple.channel k x_2) }
```

### `DPTheory.Distributed.SignTuple.observe` (`def`, L4016)

```lean
def DPTheory.Distributed.SignTuple.observe :
{d n k : ℕ} →
  (Fin n → DPTheory.Distributed.SignTuple.Msg d k) →
    Unit × DPTheory.Paper13.BoundedMultiset (DPTheory.Distributed.SignTuple.Msg d k) (n * 1)
:=
fun {d n k} y =>
  ((), DPTheory.Paper13.shuffleHist fun i => DPTheory.Distributed.SignTuple.pack (y i))
```

### `DPTheory.Distributed.SignTuple.read` (`def`, L4123)

```lean
def DPTheory.Distributed.SignTuple.read :
{d k : ℕ} → Fin d → DPTheory.Distributed.SignTuple.Msg d k → ℝ
:=
fun {d k} j y => 2 / ↑k * ∑ i, DPTheory.Distributed.SignTuple.sgn (y i j)
```

### `DPTheory.Distributed.SignTuple.total` (`def`, L4245)

```lean
def DPTheory.Distributed.SignTuple.total :
{d k : ℕ} → Fin d → Multiset (DPTheory.Distributed.SignTuple.Msg d k) →+ ℝ
:=
fun {d k} j =>
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (DPTheory.Distributed.SignTuple.read j))
```

### `DPTheory.Distributed.SignTuple.analyze` (`def`, L4248)

```lean
def DPTheory.Distributed.SignTuple.analyze :
{d k : ℕ} →
  (n : ℕ) →
    Unit →
      DPTheory.Paper13.BoundedMultiset (DPTheory.Distributed.SignTuple.Msg d k) (n * 1) →
        MeasureTheory.Measure (DPTheory.Distributed.Vec d)
:=
fun {d k} n x h =>
  MeasureTheory.Measure.dirac fun j => 1 / ↑n * (DPTheory.Distributed.SignTuple.total j) ↑h
```

### `DPTheory.Distributed.SignTuple.length` (`def`, L4285)

```lean
def DPTheory.Distributed.SignTuple.length :
ℕ → ℕ
:=
fun n => ⌈Real.log ↑n / 15360⌉₊
```

### `DPTheory.Distributed.SignTuple.bound` (`def`, L4286)

```lean
def DPTheory.Distributed.SignTuple.bound :
ℕ → ℝ
:=
fun n => 4 * DPTheory.Distributed.SignTuple.cap (DPTheory.Distributed.SignTuple.length n)
```

### `DPTheory.Distributed.Environment.Strategy` (`structure`, L4495)

```lean
structure DPTheory.Distributed.Environment.Strategy : ℕ → ℕ → (Z : Type u_4) → [MeasurableSpace Z] → Type u_4 where
  .play : {n k : ℕ} →
  {Z : Type u_4} →
    [inst : MeasurableSpace Z] →
      DPTheory.Distributed.Environment.Strategy n k Z →
        (t : Fin k) → Fin n → (Fin ↑t → Fin n → Z) → Z
  .meas : ∀ {n k : ℕ} {Z : Type u_4} [inst : MeasurableSpace Z]
  (self : DPTheory.Distributed.Environment.Strategy n k Z) (t : Fin k) (j : Fin n),
  Measurable (self.play t j)
```

### `DPTheory.Distributed.Environment.replace` (`def`, L4501)

```lean
def DPTheory.Distributed.Environment.replace :
{n k : ℕ} →
  {X : Type u_1} →
    {R : Type u_2} →
      {Z : Type u_3} →
        [inst : MeasurableSpace R] →
          [inst_1 : MeasurableSpace Z] →
            DPTheory.Paper14.BlackboardProtocol n k X R Z →
              Fin n →
                DPTheory.Distributed.Environment.Strategy n k Z →
                  DPTheory.Paper14.BlackboardProtocol n k X R Z
:=
fun {n k} {X} {R} {Z} [MeasurableSpace R] [MeasurableSpace Z] P i E =>
  { ρ := P.ρ, hρ_prob := ⋯, f := fun t j x r h => if j = i then P.f t j x r h else E.play t j h,
    hf_meas := ⋯ }
```

### `DPTheory.Distributed.Environment.law` (`def`, L4513)

```lean
def DPTheory.Distributed.Environment.law :
{n k : ℕ} →
  {X : Type u_1} →
    {R : Type u_2} →
      {Z : Type u_3} →
        [inst : MeasurableSpace R] →
          [inst_1 : MeasurableSpace Z] →
            DPTheory.Paper14.BlackboardProtocol n k X R Z →
              Fin n →
                DPTheory.Distributed.Environment.Strategy n k Z →
                  X → MeasureTheory.Measure (Fin k → Fin n → Z)
:=
fun {n k} {X} {R} {Z} [MeasurableSpace R] [MeasurableSpace Z] P i E x =>
  (DPTheory.Distributed.Environment.replace P i E).transcriptMeasure fun x_1 => x
```

### `DPTheory.Distributed.Environment.Private` (`def`, L4516)

```lean
def DPTheory.Distributed.Environment.Private :
{n k : ℕ} →
  {X : Type u_1} →
    {R : Type u_2} →
      {Z : Type u_3} →
        [inst : MeasurableSpace R] →
          [inst_1 : MeasurableSpace Z] →
            DPTheory.Paper14.BlackboardProtocol n k X R Z → ℝ → ℝ → Prop
:=
fun {n k} {X} {R} {Z} [MeasurableSpace R] [MeasurableSpace Z] P ε δ =>
  ∀ (i : Fin n) (E : DPTheory.Distributed.Environment.Strategy n k Z),
    DPTheory.ProbApproxDP (DPTheory.Distributed.Environment.law P i E) (fun x x_1 => True) ε δ
```

### `DPTheory.Distributed.Environment.report` (`def`, L4523)

```lean
def DPTheory.Distributed.Environment.report :
{n : ℕ} →
  {X : Type u_1} →
    {R : Type u_2} →
      {Z : Type u_3} →
        [inst : MeasurableSpace R] →
          [inst_1 : MeasurableSpace Z] →
            DPTheory.Paper14.BlackboardProtocol n 1 X R Z → Fin n → X → R → Z
:=
fun {n} {X} {R} {Z} [MeasurableSpace R] [MeasurableSpace Z] P i x r => P.f 0 i x r Fin.elim0
```

### `DPTheory.Distributed.Environment.channel` (`def`, L4528)

```lean
def DPTheory.Distributed.Environment.channel :
{n : ℕ} →
  {X : Type u_1} →
    {R : Type u_2} →
      {Z : Type u_3} →
        [inst : MeasurableSpace R] →
          [inst_1 : MeasurableSpace Z] →
            DPTheory.Paper14.BlackboardProtocol n 1 X R Z → Fin n → X → MeasureTheory.Measure Z
:=
fun {n} {X} {R} {Z} [MeasurableSpace R] [MeasurableSpace Z] P i x =>
  MeasureTheory.Measure.map (DPTheory.Distributed.Environment.report P i x) (P.ρ i)
```

### `DPTheory.Distributed.Environment.broadcast` (`def`, L4534)

```lean
def DPTheory.Distributed.Environment.broadcast :
{n : ℕ} →
  {X : Type u_1} →
    {R : Type u_2} →
      {Z : Type u_3} →
        [inst : MeasurableSpace R] →
          [inst_1 : MeasurableSpace Z] →
            DPTheory.Paper14.BlackboardProtocol n 1 X R Z →
              [Nonempty Z] → DPTheory.Paper14.SeqLDPProtocol n 1 X Z
:=
fun {n} {X} {R} {Z} [MeasurableSpace R] [MeasurableSpace Z] P [Nonempty Z] =>
  { bot := Classical.arbitrary Z, batch := fun x x_1 => Finset.univ, hbatch_meas := ⋯, hdisj := ⋯,
    Q := fun x i x_1 => DPTheory.Distributed.Environment.channel P i, hQ_meas := ⋯, hQ_prob := ⋯ }
```

### `DPTheory.Distributed.silentPeer` (`def`, L4618)

```lean
def DPTheory.Distributed.silentPeer :
DPTheory.Paper14.BlackboardProtocol 2 2 Bool Unit Bool
:=
{ ρ := fun x => MeasureTheory.Measure.dirac (), hρ_prob := DPTheory.Distributed.silentPeer._proof_1,
  f := fun t i x x_1 h => if ht : 0 < ↑t then i == 0 && h ⟨0, ht⟩ 1 && x else false,
  hf_meas := DPTheory.Distributed.silentPeer._proof_3 }
```

### `DPTheory.Distributed.interruptPeer` (`def`, L4626)

```lean
def DPTheory.Distributed.interruptPeer :
DPTheory.Distributed.Environment.Strategy 2 2 Bool
:=
{ play := fun x x_1 x_2 => true, meas := DPTheory.Distributed.interruptPeer._proof_1 }
```

### `DPTheory.Distributed.Geometric.scalar` (`def`, L4659)

```lean
def DPTheory.Distributed.Geometric.scalar :
{α : ℝ} → 0 < α → MeasureTheory.Measure ℝ
:=
fun {α} hα => MeasureTheory.Measure.map (fun k => ↑k) (DPTheory.discLapPMF α hα).toMeasure
```

### `DPTheory.Distributed.Geometric.product` (`def`, L4665)

```lean
def DPTheory.Distributed.Geometric.product :
{α : ℝ} → (d : ℕ) → 0 < α → MeasureTheory.Measure (DPTheory.Distributed.Vec d)
:=
fun {α} d hα => MeasureTheory.Measure.pi fun x => DPTheory.Distributed.Geometric.scalar hα
```

### `DPTheory.Distributed.Geometric.output` (`def`, L4685)

```lean
def DPTheory.Distributed.Geometric.output :
{d n : ℕ} →
  {α : ℝ} → 0 < α → (Fin n → DPTheory.Distributed.Ball d) → MeasureTheory.Measure (Fin d → ℝ)
:=
fun {d n} {α} hα D =>
  MeasureTheory.Measure.map (fun z j => z j + DPTheory.Distributed.query D j)
    (DPTheory.Distributed.Geometric.product d hα)
```

### `DPTheory.Distributed.Geometric.coordLaw` (`def`, L4688)

```lean
def DPTheory.Distributed.Geometric.coordLaw :
{d n : ℕ} →
  {α : ℝ} → 0 < α → Fin d → (Fin n → DPTheory.Distributed.Ball d) → MeasureTheory.Measure ℝ
:=
fun {d n} {α} hα j D =>
  MeasureTheory.Measure.map (fun z => z + DPTheory.Distributed.query D j)
    (DPTheory.Distributed.Geometric.scalar hα)
```

### `DPTheory.Distributed.Rectangle.Transcript` (`abbrev`, L5058)

```lean
abbrev DPTheory.Distributed.Rectangle.Transcript :
ℕ → ℕ → Type u_4 → Type u_4
:=
fun n k Z => Fin k → Fin n → Z
```

### `DPTheory.Distributed.Rectangle.w` (`def`, L5079)

```lean
def DPTheory.Distributed.Rectangle.w :
{X : Type u_1} →
  {R : Type u_2} →
    {Z : Type u_3} →
      [inst : MeasurableSpace R] →
        [inst_1 : MeasurableSpace Z] →
          {n k : ℕ} →
            DPTheory.Paper14.BlackboardProtocol n k X R Z →
              DPTheory.Distributed.Rectangle.Transcript n k Z → Fin n → X → ℝ
:=
fun {X} {R} {Z} [MeasurableSpace R] [MeasurableSpace Z] {n k} P z i x =>
  (P.ρ i).real {r | P.compat i k ⋯ z x r}
```

### `DPTheory.Distributed.Rectangle.meanW` (`def`, L5097)

```lean
def DPTheory.Distributed.Rectangle.meanW :
{X : Type u_1} →
  {R : Type u_2} →
    {Z : Type u_3} →
      [Fintype X] →
        [inst : MeasurableSpace R] →
          [inst_1 : MeasurableSpace Z] →
            {n k : ℕ} →
              DPTheory.Paper14.BlackboardProtocol n k X R Z →
                (X → ℝ) → DPTheory.Distributed.Rectangle.Transcript n k Z → Fin n → ℝ
:=
fun {X} {R} {Z} [Fintype X] [MeasurableSpace R] [MeasurableSpace Z] {n k} P p z i =>
  ∑ x, p x * DPTheory.Distributed.Rectangle.w P z i x
```

### `DPTheory.Distributed.Rectangle.mix` (`def`, L5110)

```lean
def DPTheory.Distributed.Rectangle.mix :
{X : Type u_1} →
  {R : Type u_2} →
    {Z : Type u_3} →
      [Fintype X] →
        [inst : MeasurableSpace R] →
          [inst_1 : MeasurableSpace Z] →
            {n k : ℕ} →
              DPTheory.Paper14.BlackboardProtocol n k X R Z →
                (X → ℝ) → Fin n → X → DPTheory.Distributed.Rectangle.Transcript n k Z → ℝ
:=
fun {X} {R} {Z} [Fintype X] [MeasurableSpace R] [MeasurableSpace Z] {n k} P p i x z =>
  ∑ D, (∏ a, p (D a)) * (P.transcriptMeasure (Function.update D i x)).real {z}
```

### `DPTheory.Distributed.Rectangle.density` (`def`, L5139)

```lean
def DPTheory.Distributed.Rectangle.density :
{X : Type u_1} →
  {R : Type u_2} →
    {Z : Type u_3} →
      [Fintype X] →
        [inst : MeasurableSpace R] →
          [inst_1 : MeasurableSpace Z] →
            {n k : ℕ} →
              DPTheory.Paper14.BlackboardProtocol n k X R Z →
                (X → ℝ) → Fin n → DPTheory.Distributed.Rectangle.Transcript n k Z → X → ℝ
:=
fun {X} {R} {Z} [Fintype X] [MeasurableSpace R] [MeasurableSpace Z] {n k} P p i z x =>
  if (P.transcriptLaw p).real {z} = 0 then 1
  else DPTheory.Distributed.Rectangle.mix P p i x z / (P.transcriptLaw p).real {z}
```

### `DPTheory.Distributed.Rectangle.ratio` (`def`, L5167)

```lean
def DPTheory.Distributed.Rectangle.ratio :
{X : Type u_1} →
  {R : Type u_2} →
    {Z : Type u_3} →
      [Fintype X] →
        [inst : MeasurableSpace R] →
          [inst_1 : MeasurableSpace Z] →
            {n k : ℕ} →
              DPTheory.Paper14.BlackboardProtocol n k X R Z →
                (X → ℝ) → (X → ℝ) → Fin n → DPTheory.Distributed.Rectangle.Transcript n k Z → ℝ
:=
fun {X} {R} {Z} [Fintype X] [MeasurableSpace R] [MeasurableSpace Z] {n k} P p q i z =>
  ∑ x, q x * DPTheory.Distributed.Rectangle.density P p i z x
```

### `DPTheory.Distributed.Rectangle.energy` (`def`, L5224)

```lean
def DPTheory.Distributed.Rectangle.energy :
{X : Type u_1} →
  {R : Type u_2} →
    {Z : Type u_3} →
      [Fintype X] →
        [inst : MeasurableSpace R] →
          [inst_1 : MeasurableSpace Z] →
            [Fintype Z] →
              {n k : ℕ} →
                DPTheory.Paper14.BlackboardProtocol n k X R Z → (X → ℝ) → (X → ℝ) → Fin n → ℝ
:=
fun {X} {R} {Z} [Fintype X] [MeasurableSpace R] [MeasurableSpace Z] [Fintype Z] {n k} P p q i =>
  ∑ z, (P.transcriptLaw p).real {z} * (DPTheory.Distributed.Rectangle.ratio P p q i z - 1) ^ 2
```

### `DPTheory.Distributed.Rectangle.clip` (`def`, L5319)

```lean
def DPTheory.Distributed.Rectangle.clip :
ℝ → ℝ → ℝ
:=
fun ε r => min (Real.exp ε) (max (Real.exp (-ε)) r)
```

### `DPTheory.Distributed.Rectangle.base` (`def`, L5436)

```lean
def DPTheory.Distributed.Rectangle.base :
(d : ℕ) → DPTheory.Paper14.StaircaseSample d → ℝ
:=
fun d x => DPTheory.Paper14.unifSampleProb d
```

### `DPTheory.Distributed.Scalar.hit` (`def`, L5645)

```lean
def DPTheory.Distributed.Scalar.hit :
{X : Type u_1} → PMF X → X → X → ℝ
:=
fun {X} p x y => if y = x then (DPTheory.Paper13.pmfReal p x)⁻¹ else 0
```

### `DPTheory.Distributed.Scalar.count` (`def`, L5727)

```lean
def DPTheory.Distributed.Scalar.count :
{n : ℕ} → {X : Type u_1} → (Fin n → PMF X) → Fin n → X → (Fin n → X) → ℝ
:=
fun {n} {X} p i x y => ∑ j ∈ Finset.univ.erase i, DPTheory.Distributed.Scalar.hit (p j) x (y j)
```

### `DPTheory.Distributed.Scalar.Grid` (`abbrev`, L5820)

```lean
abbrev DPTheory.Distributed.Scalar.Grid :
ℕ → Type
:=
fun m => Fin (m + 1)
```

### `DPTheory.Distributed.Scalar.scaled` (`def`, L5823)

```lean
def DPTheory.Distributed.Scalar.scaled :
ℕ → DPTheory.Distributed.Ball 1 → ℝ
:=
fun m x => (↑x 0 + 1) * ↑m / 2
```

### `DPTheory.Distributed.Scalar.left` (`def`, L5824)

```lean
def DPTheory.Distributed.Scalar.left :
ℕ → DPTheory.Distributed.Ball 1 → ℕ
:=
fun m x => min (m - 1) ⌊DPTheory.Distributed.Scalar.scaled m x⌋₊
```

### `DPTheory.Distributed.Scalar.frac` (`def`, L5825)

```lean
def DPTheory.Distributed.Scalar.frac :
ℕ → DPTheory.Distributed.Ball 1 → ℝ
:=
fun m x => DPTheory.Distributed.Scalar.scaled m x - ↑(DPTheory.Distributed.Scalar.left m x)
```

### `DPTheory.Distributed.Scalar.val` (`def`, L5826)

```lean
def DPTheory.Distributed.Scalar.val :
{m : ℕ} → DPTheory.Distributed.Scalar.Grid m → ℝ
:=
fun {m} j => 2 * ↑↑j / ↑m - 1
```

### `DPTheory.Distributed.Scalar.mix` (`def`, L5827)

```lean
def DPTheory.Distributed.Scalar.mix :
ℕ → ℝ
:=
fun m => 1 / ↑m ^ 2
```

### `DPTheory.Distributed.Scalar.sample` (`def`, L5849)

```lean
def DPTheory.Distributed.Scalar.sample :
{m : ℕ} → 2 ≤ m → DPTheory.Distributed.Ball 1 → Bool → DPTheory.Distributed.Scalar.Grid m
:=
fun {m} hm x b => ⟨DPTheory.Distributed.Scalar.left m x + if b = true then 1 else 0, ⋯⟩
```

### `DPTheory.Distributed.Scalar.rounded` (`def`, L5855)

```lean
def DPTheory.Distributed.Scalar.rounded :
{m : ℕ} → 2 ≤ m → DPTheory.Distributed.Ball 1 → PMF (DPTheory.Distributed.Scalar.Grid m)
:=
fun {m} hm x =>
  PMF.map (DPTheory.Distributed.Scalar.sample hm x)
    (DPTheory.Paper13.pmfOfReal (DPTheory.Paper13.bernBit (DPTheory.Distributed.Scalar.frac m x)) ⋯
      ⋯)
```

### `DPTheory.Distributed.Scalar.uniform` (`def`, L5859)

```lean
def DPTheory.Distributed.Scalar.uniform :
(m : ℕ) → PMF (DPTheory.Distributed.Scalar.Grid m)
:=
fun m => DPTheory.Paper13.uniformFintypePMF (DPTheory.Distributed.Scalar.Grid m)
```

### `DPTheory.Distributed.Scalar.channel` (`def`, L5861)

```lean
def DPTheory.Distributed.Scalar.channel :
{m : ℕ} → 2 ≤ m → DPTheory.Distributed.Ball 1 → PMF (DPTheory.Distributed.Scalar.Grid m)
:=
fun {m} hm x =>
  DPTheory.Paper13.pmfOfReal
    (fun y =>
      (1 - DPTheory.Distributed.Scalar.mix m) *
          DPTheory.Paper13.pmfReal (DPTheory.Distributed.Scalar.rounded hm x) y +
        DPTheory.Distributed.Scalar.mix m *
          DPTheory.Paper13.pmfReal (DPTheory.Distributed.Scalar.uniform m) y)
    ⋯ ⋯
```

### `DPTheory.Distributed.Scalar.read` (`def`, L5879)

```lean
def DPTheory.Distributed.Scalar.read :
{m : ℕ} → DPTheory.Distributed.Scalar.Grid m → ℝ
:=
fun {m} z =>
  (DPTheory.Distributed.Scalar.val z -
      DPTheory.Distributed.Scalar.mix m *
        DPTheory.Distributed.Packing.avg (DPTheory.Distributed.Scalar.uniform m)
          DPTheory.Distributed.Scalar.val) /
    (1 - DPTheory.Distributed.Scalar.mix m)
```

### `DPTheory.Distributed.Scalar.pack` (`def`, L5939)

```lean
def DPTheory.Distributed.Scalar.pack :
{m : ℕ} →
  DPTheory.Distributed.Scalar.Grid m →
    DPTheory.Paper13.BoundedMultiset (DPTheory.Distributed.Scalar.Grid m) 1
:=
fun {m} y => ⟨{y}, ⋯⟩
```

### `DPTheory.Distributed.Scalar.protocol` (`def`, L5941)

```lean
def DPTheory.Distributed.Scalar.protocol :
{m : ℕ} →
  (n : ℕ) →
    2 ≤ m →
      DPTheory.Paper13.ShuffleProtocol (DPTheory.Distributed.Ball 1) Unit
        (DPTheory.Distributed.Scalar.Grid m) n 1
:=
fun {m} n hm =>
  { publicCoin := PMF.pure (),
    randomizer := fun x x_1 x_2 =>
      PMF.map DPTheory.Distributed.Scalar.pack (DPTheory.Distributed.Scalar.channel hm x_2) }
```

### `DPTheory.Distributed.Scalar.observe` (`def`, L5944)

```lean
def DPTheory.Distributed.Scalar.observe :
{n m : ℕ} →
  (Fin n → DPTheory.Distributed.Scalar.Grid m) →
    Unit × DPTheory.Paper13.BoundedMultiset (DPTheory.Distributed.Scalar.Grid m) (n * 1)
:=
fun {n m} y => ((), DPTheory.Paper13.shuffleHist fun i => DPTheory.Distributed.Scalar.pack (y i))
```

### `DPTheory.Distributed.Scalar.floorMass` (`def`, L5961)

```lean
def DPTheory.Distributed.Scalar.floorMass :
ℕ → ℝ
:=
fun m => DPTheory.Distributed.Scalar.mix m / (↑m + 1)
```

### `DPTheory.Distributed.Scalar.total` (`def`, L6022)

```lean
def DPTheory.Distributed.Scalar.total :
{m : ℕ} → Multiset (DPTheory.Distributed.Scalar.Grid m) →+ ℝ
:=
fun {m} => Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom DPTheory.Distributed.Scalar.read)
```

### `DPTheory.Distributed.Scalar.analyze` (`def`, L6025)

```lean
def DPTheory.Distributed.Scalar.analyze :
{m : ℕ} →
  (n : ℕ) →
    Unit →
      DPTheory.Paper13.BoundedMultiset (DPTheory.Distributed.Scalar.Grid m) (n * 1) →
        MeasureTheory.Measure (DPTheory.Distributed.Vec 1)
:=
fun {m} n x h => MeasureTheory.Measure.dirac fun x => 1 / ↑n * DPTheory.Distributed.Scalar.total ↑h
```

### `DPTheory.Distributed.Converse.Symbol` (`abbrev`, L6116)

```lean
abbrev DPTheory.Distributed.Converse.Symbol :
Type u_4 → Type u_4
:=
fun M => Sym (Option M) 1
```

### `DPTheory.Distributed.Converse.miss` (`def`, L6132)

```lean
def DPTheory.Distributed.Converse.miss :
{Y : Type u_3} → [Fintype Y] → PMF Y → Set Y → ℝ
:=
fun {Y} [Fintype Y] p T => DPTheory.Distributed.Packing.avg p fun y => if y ∈ T then 0 else 1
```

### `DPTheory.Distributed.Converse.absent` (`def`, L6140)

```lean
def DPTheory.Distributed.Converse.absent :
{n : ℕ} →
  {W : Type u_1} →
    {M : Type u_2} →
      (W → Set (DPTheory.Distributed.Converse.Symbol M)) → Set W → Set (W × Sym (Option M) (n * 1))
:=
fun {n} {W} {M} T U => {z | z.1 ∈ U ∧ ∀ u ∈ T z.1, ¬↑u ≤ ↑z.2}
```

### `DPTheory.Distributed.Converse.threshold` (`def`, L6173)

```lean
def DPTheory.Distributed.Converse.threshold :
ℕ → ℝ
:=
fun n => Real.log ↑n / (4 * ↑n)
```

### `DPTheory.Distributed.Converse.Common` (`def`, L6205)

```lean
def DPTheory.Distributed.Converse.Common :
{d n : ℕ} →
  {W : Type u_1} →
    {M : Type u_2} →
      [inst : Fintype W] →
        [inst_1 : Fintype M] →
          [inst_2 : DecidableEq M] →
            DPTheory.Paper13.ShuffleProtocol (DPTheory.Distributed.Ball d) W M n 1 → Prop
:=
fun {d n} {W} {M} [Fintype W] [Fintype M] [DecidableEq M] P =>
  ∀ (i j : Fin n) (w : W) (x : DPTheory.Distributed.Ball d),
    P.paddedRandomizer i w x = P.paddedRandomizer j w x
```

### `DPTheory.Distributed.Converse.mark` (`def`, L6286)

```lean
def DPTheory.Distributed.Converse.mark :
{M : Type u_2} → ℝ → Set (DPTheory.Distributed.Converse.Symbol M) → Option M → ℝ
:=
fun {M} r T a => if ⟨{a}, ⋯⟩ ∈ T then 1 + r else 1
```

### `DPTheory.Distributed.Converse.score` (`def`, L6305)

```lean
def DPTheory.Distributed.Converse.score :
{n : ℕ} →
  {W : Type u_1} →
    {M : Type u_2} →
      ℝ → Set (DPTheory.Distributed.Converse.Symbol M) → W → W × Sym (Option M) (n * 1) → ℝ
:=
fun {n} {W} {M} r T w h =>
  if h.1 = w then (Multiset.map (DPTheory.Distributed.Converse.mark r T) ↑h.2).prod else 0
```

### `DPTheory.Distributed.Converse.prior` (`def`, L6393)

```lean
def DPTheory.Distributed.Converse.prior :
(m : ℕ) → [NeZero m] → PMF (Fin m × Bool)
:=
fun m [NeZero m] =>
  DPTheory.Paper13.jointPMF (DPTheory.Paper13.uniformFintypePMF (Fin m)) fun x =>
    DPTheory.Paper13.uniformFintypePMF Bool
```

### `DPTheory.Distributed.Converse.alt` (`def`, L6396)

```lean
def DPTheory.Distributed.Converse.alt :
{d m : ℕ} →
  DPTheory.Distributed.Ball d →
    (Fin m → DPTheory.Distributed.Ball d) → Fin m × Bool → DPTheory.Distributed.Ball d
:=
fun {d m} b c z => if z.2 = true then c z.1 else b
```

### `DPTheory.Distributed.Regression.sqSet` (`def`, L6842)

```lean
def DPTheory.Distributed.Regression.sqSet :
{d L : ℕ} → ℝ → (Fin (L + 1) ↪ Fin d) → Set (DPTheory.Distributed.Vec d)
:=
fun {d L} ρ j =>
  {z |
    DPTheory.Distributed.Regression.risk (DPTheory.Distributed.Regression.weight ρ j) (ρ ^ L) z -
        DPTheory.Distributed.Regression.risk (DPTheory.Distributed.Regression.weight ρ j) (ρ ^ L)
          (DPTheory.Distributed.Regression.weight ρ j) <
      (ρ ^ L) ^ 2 / 4}
```

### `DPTheory.Distributed.Regression.scoSet` (`def`, L6876)

```lean
def DPTheory.Distributed.Regression.scoSet :
{d L : ℕ} → ℝ → (Fin (L + 1) ↪ Fin d) → Set (DPTheory.Distributed.Packing.E d)
:=
fun {d L} ρ j =>
  {w |
    ‖w‖ ≤ 1 ∧
      DPTheory.Distributed.Regression.population (DPTheory.Distributed.Regression.sparse ρ j)
            (ρ ^ L) w -
          DPTheory.Distributed.Regression.population (DPTheory.Distributed.Regression.sparse ρ j)
            (ρ ^ L) ((1 / 2) • DPTheory.Distributed.Regression.sparse ρ j) <
        (ρ ^ L) ^ 2 / (4000 * √↑d)}
```

### `DPTheory.Distributed.Regression.success` (`def`, L6891)

```lean
def DPTheory.Distributed.Regression.success :
{d n L k : ℕ} →
  {U : Type u_1} →
    {R : Type u_2} →
      {Z : Type u_3} →
        [inst : MeasurableSpace U] →
          [inst_1 : MeasurableSpace R] →
            [inst_2 : MeasurableSpace Z] →
              MeasureTheory.Measure U →
                (U → DPTheory.Paper14.BlackboardProtocol n k (DPTheory.Distributed.Vec d × ℝ) R Z) →
                  ℝ →
                    (Fin (L + 1) ↪ Fin d) →
                      (U → Set (DPTheory.Distributed.Rectangle.Transcript n k Z)) → ℝ
:=
fun {d n L k} {U} {R} {Z} [MeasurableSpace U] [MeasurableSpace R] [MeasurableSpace Z] μ P ρ j S =>
  ∫ (u : U × (Fin n → DPTheory.Distributed.Vec (d + 1))),
    ((P u.1).transcriptMeasure fun i => DPTheory.Distributed.Regression.draw ρ j (u.2 i)).real
      (S u.1) ∂μ.prod (MeasureTheory.Measure.pi fun x => DPTheory.Distributed.noise (d + 1) 1)
```

### `DPTheory.Distributed.Regression.scale` (`def`, L6930)

```lean
def DPTheory.Distributed.Regression.scale :
ℕ → ℝ
:=
fun d => ↑d ^ (-1 / 6)
```

### `DPTheory.Distributed.Lattice.points` (`def`, L7023)

```lean
def DPTheory.Distributed.Lattice.points :
(d : ℕ) → ℝ → Set (Fin d → ℤ)
:=
fun d m => {z | ∑ i, ↑(z i) ^ 2 ≤ 4 * ↑d * m ^ 2}
```

### `DPTheory.Distributed.Lattice.scale` (`def`, L7105)

```lean
def DPTheory.Distributed.Lattice.scale :
ℕ → ℝ → ℝ
:=
fun d m => √↑d * m
```

### `DPTheory.Distributed.Lattice.coin` (`def`, L7110)

```lean
def DPTheory.Distributed.Lattice.coin :
ℝ → PMF Bool
:=
fun x => DPTheory.Paper13.pmfOfReal (DPTheory.Paper13.bernBit (Int.fract x)) ⋯ ⋯
```

### `DPTheory.Distributed.Lattice.quant` (`def`, L7113)

```lean
def DPTheory.Distributed.Lattice.quant :
ℝ → Bool → ℤ
:=
fun x b => ⌊x⌋ + if b = true then 1 else 0
```

### `DPTheory.Distributed.Lattice.round` (`def`, L7125)

```lean
def DPTheory.Distributed.Lattice.round :
{d : ℕ} →
  {m : ℝ} →
    2 ≤ m →
      DPTheory.Distributed.Ball d → (Fin d → Bool) → ↑(DPTheory.Distributed.Lattice.points d m)
:=
fun {d} {m} hm x y =>
  ⟨fun i =>
    DPTheory.Distributed.Lattice.quant (DPTheory.Distributed.Lattice.scale d m * ↑x i) (y i), ⋯⟩
```

### `DPTheory.Distributed.Lattice.val` (`def`, L7140)

```lean
def DPTheory.Distributed.Lattice.val :
{d : ℕ} → {m : ℝ} → ↑(DPTheory.Distributed.Lattice.points d m) → Fin d → ℝ
:=
fun {d} {m} z i => ↑(↑z i) / DPTheory.Distributed.Lattice.scale d m
```

### `DPTheory.Distributed.Lattice.rounded` (`def`, L7142)

```lean
def DPTheory.Distributed.Lattice.rounded :
{d : ℕ} →
  {m : ℝ} → 2 ≤ m → DPTheory.Distributed.Ball d → PMF ↑(DPTheory.Distributed.Lattice.points d m)
:=
fun {d} {m} hm x =>
  PMF.map (DPTheory.Distributed.Lattice.round hm x)
    (DPTheory.Paper13.pmfPi fun i =>
      DPTheory.Distributed.Lattice.coin (DPTheory.Distributed.Lattice.scale d m * ↑x i))
```

### `DPTheory.Distributed.Lattice.uniform` (`def`, L7171)

```lean
def DPTheory.Distributed.Lattice.uniform :
(d : ℕ) → (m : ℝ) → PMF ↑(DPTheory.Distributed.Lattice.points d m)
:=
fun d m => DPTheory.Paper13.uniformFintypePMF ↑(DPTheory.Distributed.Lattice.points d m)
```

### `DPTheory.Distributed.Lattice.mix` (`def`, L7172)

```lean
def DPTheory.Distributed.Lattice.mix :
ℝ → ℝ
:=
fun m => 1 / m ^ 2
```

### `DPTheory.Distributed.Lattice.channel` (`def`, L7181)

```lean
def DPTheory.Distributed.Lattice.channel :
{d : ℕ} →
  {m : ℝ} → 2 ≤ m → DPTheory.Distributed.Ball d → PMF ↑(DPTheory.Distributed.Lattice.points d m)
:=
fun {d} {m} hm x =>
  DPTheory.Paper13.pmfOfReal
    (fun y =>
      (1 - DPTheory.Distributed.Lattice.mix m) *
          DPTheory.Paper13.pmfReal (DPTheory.Distributed.Lattice.rounded hm x) y +
        DPTheory.Distributed.Lattice.mix m *
          DPTheory.Paper13.pmfReal (DPTheory.Distributed.Lattice.uniform d m) y)
    ⋯ ⋯
```

### `DPTheory.Distributed.Lattice.read` (`def`, L7192)

```lean
def DPTheory.Distributed.Lattice.read :
{d : ℕ} → {m : ℝ} → Fin d → ↑(DPTheory.Distributed.Lattice.points d m) → ℝ
:=
fun {d} {m} i z =>
  (DPTheory.Distributed.Lattice.val z i -
      DPTheory.Distributed.Lattice.mix m *
        DPTheory.Distributed.Packing.avg (DPTheory.Distributed.Lattice.uniform d m) fun u =>
          DPTheory.Distributed.Lattice.val u i) /
    (1 - DPTheory.Distributed.Lattice.mix m)
```

### `DPTheory.Distributed.Lattice.pack` (`def`, L7274)

```lean
def DPTheory.Distributed.Lattice.pack :
{d : ℕ} →
  {m : ℝ} →
    ↑(DPTheory.Distributed.Lattice.points d m) →
      DPTheory.Paper13.BoundedMultiset (↑(DPTheory.Distributed.Lattice.points d m)) 1
:=
fun {d} {m} y => ⟨{y}, ⋯⟩
```

### `DPTheory.Distributed.Lattice.protocol` (`def`, L7276)

```lean
def DPTheory.Distributed.Lattice.protocol :
{m : ℝ} →
  (n d : ℕ) →
    2 ≤ m →
      DPTheory.Paper13.ShuffleProtocol (DPTheory.Distributed.Ball d) Unit
        (↑(DPTheory.Distributed.Lattice.points d m)) n 1
:=
fun {m} n d hm =>
  { publicCoin := PMF.pure (),
    randomizer := fun x x_1 x_2 =>
      PMF.map DPTheory.Distributed.Lattice.pack (DPTheory.Distributed.Lattice.channel hm x_2) }
```

### `DPTheory.Distributed.Lattice.observe` (`def`, L7279)

```lean
def DPTheory.Distributed.Lattice.observe :
{d n : ℕ} →
  {m : ℝ} →
    (Fin n → ↑(DPTheory.Distributed.Lattice.points d m)) →
      Unit × DPTheory.Paper13.BoundedMultiset (↑(DPTheory.Distributed.Lattice.points d m)) (n * 1)
:=
fun {d n} {m} y =>
  ((), DPTheory.Paper13.shuffleHist fun i => DPTheory.Distributed.Lattice.pack (y i))
```

### `DPTheory.Distributed.Lattice.floorMass` (`def`, L7296)

```lean
def DPTheory.Distributed.Lattice.floorMass :
ℕ → ℝ → ℝ
:=
fun d m =>
  DPTheory.Distributed.Lattice.mix m / ↑(Fintype.card ↑(DPTheory.Distributed.Lattice.points d m))
```

### `DPTheory.Distributed.Lattice.total` (`def`, L7333)

```lean
def DPTheory.Distributed.Lattice.total :
{d : ℕ} → {m : ℝ} → Fin d → Multiset ↑(DPTheory.Distributed.Lattice.points d m) →+ ℝ
:=
fun {d} {m} j =>
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (DPTheory.Distributed.Lattice.read j))
```

### `DPTheory.Distributed.Lattice.analyze` (`def`, L7336)

```lean
def DPTheory.Distributed.Lattice.analyze :
{d : ℕ} →
  {m : ℝ} →
    (n : ℕ) →
      Unit →
        DPTheory.Paper13.BoundedMultiset (↑(DPTheory.Distributed.Lattice.points d m)) (n * 1) →
          MeasureTheory.Measure (DPTheory.Distributed.Vec d)
:=
fun {d} {m} n x h =>
  MeasureTheory.Measure.dirac fun j => 1 / ↑n * (DPTheory.Distributed.Lattice.total j) ↑h
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (304)

### `DPTheory.Distributed.coord` (`theorem`, L191)

```lean
theorem DPTheory.Distributed.coord :
∀ {d : ℕ} (x : DPTheory.Distributed.Ball d) (j : Fin d), ↑x j ^ 2 ≤ 1
```

### `DPTheory.Distributed.encode_range` (`theorem`, L195)

```lean
theorem DPTheory.Distributed.encode_range :
∀ {d : ℕ} (n : ℕ) (x : DPTheory.Distributed.Ball d) (j : Fin d),
  0 ≤ DPTheory.Distributed.encode n x j ∧ DPTheory.Distributed.encode n x j ≤ 2 * ↑n
```

### `DPTheory.Distributed.encode_err` (`theorem`, L208)

```lean
theorem DPTheory.Distributed.encode_err :
∀ {d : ℕ} (n : ℕ) (x : DPTheory.Distributed.Ball d) (j : Fin d),
  |↑(DPTheory.Distributed.encode n x j) - ↑n * (↑x j + 1)| ≤ 1
```

### `DPTheory.Distributed.encode_norm_sq` (`theorem`, L215)

```lean
theorem DPTheory.Distributed.encode_norm_sq :
∀ {d n : ℕ},
  d ≤ n ^ 2 →
    ∀ (x : DPTheory.Distributed.Ball d),
      ∑ j, (↑(DPTheory.Distributed.encode n x j) - ↑n) ^ 2 ≤ 4 * ↑n ^ 2
```

### `DPTheory.Distributed.encode_norm` (`theorem`, L229)

```lean
theorem DPTheory.Distributed.encode_norm :
∀ {d n : ℕ},
  d ≤ n →
    ∀ (x : DPTheory.Distributed.Ball d),
      ∑ j, (↑(DPTheory.Distributed.encode n x j) - ↑n) ^ 2 ≤ 4 * ↑n ^ 2
```

### `DPTheory.Distributed.sensitivity_sq` (`theorem`, L234)

```lean
theorem DPTheory.Distributed.sensitivity_sq :
∀ {d n : ℕ},
  1 ≤ n →
    d ≤ n ^ 2 →
      ∀ (D E : Fin n → DPTheory.Distributed.Ball d),
        DPTheory.HammingAdj D E →
          ∑ j, (DPTheory.Distributed.query D j - DPTheory.Distributed.query E j) ^ 2 ≤ (4 * ↑n) ^ 2
```

### `DPTheory.Distributed.sensitivity` (`theorem`, L260)

```lean
theorem DPTheory.Distributed.sensitivity :
∀ {d n : ℕ},
  1 ≤ n →
    d ≤ n →
      ∀ (D E : Fin n → DPTheory.Distributed.Ball d),
        DPTheory.HammingAdj D E →
          ∑ j, (DPTheory.Distributed.query D j - DPTheory.Distributed.query E j) ^ 2 ≤ (4 * ↑n) ^ 2
```

### `DPTheory.Distributed.instIsProbabilityMeasureVecNoise` (`theorem`, L270)

```lean
theorem DPTheory.Distributed.instIsProbabilityMeasureVecNoise :
∀ (d : ℕ) (v : NNReal), MeasureTheory.IsProbabilityMeasure (DPTheory.Distributed.noise d v)
```

### `DPTheory.Distributed.exists_cap` (`theorem`, L276)

```lean
theorem DPTheory.Distributed.exists_cap :
∀ {d : ℕ} (μ : MeasureTheory.Measure (DPTheory.Distributed.Vec d))
  [MeasureTheory.IsProbabilityMeasure μ] {a : ℝ},
  0 < a → ∃ B, μ (DPTheory.Distributed.bad d B) ≤ ENNReal.ofReal a
```

### `DPTheory.Distributed.jitter_bound` (`theorem`, L293)

```lean
theorem DPTheory.Distributed.jitter_bound :
∀ {d : ℕ} (B : ℕ) (z : DPTheory.Distributed.Vec d) (j : Fin d),
  -↑B ≤ DPTheory.Distributed.jitter B z j ∧ DPTheory.Distributed.jitter B z j ≤ ↑B
```

### `DPTheory.Distributed.jitter_meas` (`theorem`, L306)

```lean
theorem DPTheory.Distributed.jitter_meas :
∀ {d : ℕ} (B : ℕ), Measurable (DPTheory.Distributed.jitter B)
```

### `DPTheory.Distributed.finite_cap` (`theorem`, L317)

```lean
theorem DPTheory.Distributed.finite_cap :
∀ {d n : ℕ} (B : ℕ) (i : Fin n) (x : DPTheory.Distributed.Ball d) (z : DPTheory.Distributed.Vec d),
  (∀ (j : Fin d), 0 ≤ DPTheory.Distributed.reports B i x z j) ∧
    ∑ j, DPTheory.Distributed.reports B i x z j ≤ ↑d * (2 * ↑n + 2 * ↑B)
```

### `DPTheory.Distributed.view_is_shuffle` (`theorem`, L331)

```lean
theorem DPTheory.Distributed.view_is_shuffle :
∀ {d n : ℕ},
  1 ≤ n →
    ∀ (B : ℕ) (D : Fin n → DPTheory.Distributed.Ball d) (z : DPTheory.Distributed.Vec d),
      DPTheory.Distributed.view B D z = ∑ i, DPTheory.Distributed.reports B i (D i) z
```

### `DPTheory.Distributed.view_meas` (`theorem`, L342)

```lean
theorem DPTheory.Distributed.view_meas :
∀ {d n : ℕ} (B : ℕ) (D : Fin n → DPTheory.Distributed.Ball d),
  Measurable (DPTheory.Distributed.view B D)
```

### `DPTheory.Distributed.instIsProbabilityMeasureForallFinIntLaw` (`theorem`, L347)

```lean
theorem DPTheory.Distributed.instIsProbabilityMeasureForallFinIntLaw :
∀ {d n : ℕ} (B : ℕ) (v : NNReal) (D : Fin n → DPTheory.Distributed.Ball d),
  MeasureTheory.IsProbabilityMeasure (DPTheory.Distributed.law B v D)
```

### `DPTheory.Distributed.second_moment` (`theorem`, L350)

```lean
theorem DPTheory.Distributed.second_moment :
∀ {d : ℕ} (v : NNReal) (j : Fin d),
  ∫⁻ (z : DPTheory.Distributed.Vec d), ENNReal.ofReal (z j ^ 2) ∂DPTheory.Distributed.noise d v =
    ENNReal.ofReal ↑v
```

### `DPTheory.Distributed.deterministic_error` (`theorem`, L368)

```lean
theorem DPTheory.Distributed.deterministic_error :
∀ {d n : ℕ},
  1 ≤ n →
    ∀ (B : ℕ) (D : Fin n → DPTheory.Distributed.Ball d) (z : DPTheory.Distributed.Vec d)
      (j : Fin d),
      (DPTheory.Distributed.decode n B (DPTheory.Distributed.view B D z) j -
            DPTheory.Distributed.target D j) ^
          2 ≤
        8 + 2 / ↑n ^ 2 * z j ^ 2
```

### `DPTheory.Distributed.noise_error_of_bound` (`theorem`, L401)

```lean
theorem DPTheory.Distributed.noise_error_of_bound :
∀ {d n : ℕ} (B : ℕ) {v : ℝ},
  0 ≤ v →
    ∀ (μ : MeasureTheory.Measure (DPTheory.Distributed.Vec d))
      [MeasureTheory.IsProbabilityMeasure μ],
      (∀ (j : Fin d),
          ∫⁻ (z : DPTheory.Distributed.Vec d), ENNReal.ofReal (z j ^ 2) ∂μ = ENNReal.ofReal v) →
        ∀ (D : Fin n → DPTheory.Distributed.Ball d)
          (obs : DPTheory.Distributed.Vec d → DPTheory.Distributed.Hist d),
          Measurable obs →
            (∀ (z : DPTheory.Distributed.Vec d) (j : Fin d),
                (DPTheory.Distributed.decode n B (obs z) j - DPTheory.Distributed.target D j) ^ 2 ≤
                  8 + 2 / ↑n ^ 2 * z j ^ 2) →
              ∫⁻ (h : DPTheory.Distributed.Hist d),
                  ENNReal.ofReal
                    (∑ j,
                      (DPTheory.Distributed.decode n B h j - DPTheory.Distributed.target D j) ^
                        2) ∂MeasureTheory.Measure.map obs μ ≤
                ENNReal.ofReal (↑d * (8 + 2 / ↑n ^ 2 * v))
```

### `DPTheory.Distributed.noise_error` (`theorem`, L426)

```lean
theorem DPTheory.Distributed.noise_error :
∀ {d n : ℕ},
  1 ≤ n →
    ∀ (B : ℕ) {v : ℝ},
      0 ≤ v →
        ∀ (μ : MeasureTheory.Measure (DPTheory.Distributed.Vec d))
          [MeasureTheory.IsProbabilityMeasure μ],
          (∀ (j : Fin d),
              ∫⁻ (z : DPTheory.Distributed.Vec d), ENNReal.ofReal (z j ^ 2) ∂μ = ENNReal.ofReal v) →
            ∀ (D : Fin n → DPTheory.Distributed.Ball d),
              ∫⁻ (h : Fin d → ℤ),
                  ENNReal.ofReal
                    (∑ j,
                      (DPTheory.Distributed.decode n B h j - DPTheory.Distributed.target D j) ^
                        2) ∂MeasureTheory.Measure.map (DPTheory.Distributed.view B D) μ ≤
                ENNReal.ofReal (↑d * (8 + 2 / ↑n ^ 2 * v))
```

### `DPTheory.Distributed.multi_error` (`theorem`, L433)

```lean
theorem DPTheory.Distributed.multi_error :
∀ {d n : ℕ},
  1 ≤ n →
    ∀ (B : ℕ) (v : NNReal) (D : Fin n → DPTheory.Distributed.Ball d),
      DPTheory.Distributed.sumRisk B v D ≤ ENNReal.ofReal (↑d * (8 + 2 / ↑n ^ 2 * ↑v))
```

### `DPTheory.Distributed.shift_map` (`theorem`, L440)

```lean
theorem DPTheory.Distributed.shift_map :
∀ {d n : ℕ} (v : NNReal) (D : Fin n → DPTheory.Distributed.Ball d),
  MeasureTheory.Measure.map (fun z j => z j + DPTheory.Distributed.query D j)
      (DPTheory.Distributed.noise d v) =
    DPTheory.Distributed.shifted v D
```

### `DPTheory.Distributed.post_meas` (`theorem`, L449)

```lean
theorem DPTheory.Distributed.post_meas :
∀ {d : ℕ} (B : ℕ), Measurable (DPTheory.Distributed.post B)
```

### `DPTheory.Distributed.compare_noise` (`theorem`, L453)

```lean
theorem DPTheory.Distributed.compare_noise :
∀ {d n : ℕ} (μ : MeasureTheory.Measure (DPTheory.Distributed.Vec d))
  (D : Fin n → DPTheory.Distributed.Ball d) (B : ℕ) (s : Set (DPTheory.Distributed.Hist d)),
  MeasurableSet s →
    (MeasureTheory.Measure.map (DPTheory.Distributed.view B D) μ) s ≤
        (MeasureTheory.Measure.map (fun z j => z j + DPTheory.Distributed.query D j) μ)
            (DPTheory.Distributed.post B ⁻¹' s) +
          μ (DPTheory.Distributed.bad d B) ∧
      (MeasureTheory.Measure.map (fun z j => z j + DPTheory.Distributed.query D j) μ)
          (DPTheory.Distributed.post B ⁻¹' s) ≤
        (MeasureTheory.Measure.map (DPTheory.Distributed.view B D) μ) s +
          μ (DPTheory.Distributed.bad d B)
```

### `DPTheory.Distributed.compare` (`theorem`, L481)

```lean
theorem DPTheory.Distributed.compare :
∀ {d n : ℕ} (v : NNReal) (D : Fin n → DPTheory.Distributed.Ball d) (B : ℕ)
  (s : Set (DPTheory.Distributed.Hist d)),
  MeasurableSet s →
    (DPTheory.Distributed.law B v D) s ≤
        (DPTheory.Distributed.shifted v D) (DPTheory.Distributed.post B ⁻¹' s) +
          (DPTheory.Distributed.noise d v) (DPTheory.Distributed.bad d B) ∧
      (DPTheory.Distributed.shifted v D) (DPTheory.Distributed.post B ⁻¹' s) ≤
        (DPTheory.Distributed.law B v D) s +
          (DPTheory.Distributed.noise d v) (DPTheory.Distributed.bad d B)
```

### `DPTheory.Distributed.cap_noise` (`theorem`, L487)

```lean
theorem DPTheory.Distributed.cap_noise :
∀ {d n : ℕ} {ε δ : ℝ},
  ε ≤ 1 →
    0 < δ →
      ∀ (μ : MeasureTheory.Measure (DPTheory.Distributed.Vec d))
        [MeasureTheory.IsProbabilityMeasure μ],
        DPTheory.ProbApproxDP
            (fun D => MeasureTheory.Measure.map (fun z j => z j + DPTheory.Distributed.query D j) μ)
            DPTheory.HammingAdj ε (δ / 2) →
          ∃ B,
            DPTheory.ProbApproxDP
              (fun D => MeasureTheory.Measure.map (DPTheory.Distributed.view B D) μ)
              DPTheory.HammingAdj ε δ
```

### `DPTheory.Distributed.finite_noise_privacy` (`theorem`, L510)

```lean
theorem DPTheory.Distributed.finite_noise_privacy :
∀ {d n : ℕ} {ε δ : ℝ},
  ε ≤ 1 →
    0 < δ →
      ∀ {v : NNReal},
        DPTheory.ProbApproxDP (DPTheory.Distributed.shifted v) DPTheory.HammingAdj ε (δ / 2) →
          ∃ B, DPTheory.ProbApproxDP (DPTheory.Distributed.law B v) DPTheory.HammingAdj ε δ
```

### `DPTheory.Distributed.multi_upper_sq` (`theorem`, L516)

```lean
theorem DPTheory.Distributed.multi_upper_sq :
∀ {d n : ℕ},
  1 ≤ n →
    d ≤ n ^ 2 →
      ∀ {ε δ : ℝ},
        0 < ε →
          ε ≤ 1 →
            0 < δ →
              δ < 1 →
                ∃ B v,
                  DPTheory.ProbApproxDP (DPTheory.Distributed.law B v) DPTheory.HammingAdj ε δ ∧
                    ∀ (D : Fin n → DPTheory.Distributed.Ball d),
                      DPTheory.Distributed.sumRisk B v D ≤
                        ENNReal.ofReal (↑d * (8 + 256 * Real.log (2 / δ) / ε ^ 2))
```

### `DPTheory.Distributed.multi_upper` (`theorem`, L541)

```lean
theorem DPTheory.Distributed.multi_upper :
∀ {d n : ℕ},
  1 ≤ n →
    d ≤ n →
      ∀ {ε δ : ℝ},
        0 < ε →
          ε ≤ 1 →
            0 < δ →
              δ < 1 →
                ∃ B v,
                  DPTheory.ProbApproxDP (DPTheory.Distributed.law B v) DPTheory.HammingAdj ε δ ∧
                    ∀ (D : Fin n → DPTheory.Distributed.Ball d),
                      DPTheory.Distributed.sumRisk B v D ≤
                        ENNReal.ofReal (↑d * (8 + 256 * Real.log (2 / δ) / ε ^ 2))
```

### `DPTheory.Distributed.restrict_private` (`theorem`, L561)

```lean
theorem DPTheory.Distributed.restrict_private :
∀ {d n : ℕ} {W : Type u_1} {M : Type u_2} [inst : Fintype W] [inst_1 : Fintype M]
  [inst_2 : DecidableEq M] (hd : 1 ≤ d)
  {P : DPTheory.Paper13.ShuffleProtocol (DPTheory.Distributed.Ball d) W M n 1} {ε δ : ℝ},
  P.IsShuffleDP ε δ → (DPTheory.Distributed.restrictCube hd P).IsShuffleDP ε δ
```

### `DPTheory.Distributed.single_lower` (`theorem`, L581)

```lean
theorem DPTheory.Distributed.single_lower :
∀ {d n : ℕ} {W : Type u_1} {M : Type u_2} [inst : Fintype W] [inst_1 : Fintype M]
  [inst_2 : DecidableEq M],
  160 ≤ n →
    1 ≤ d →
      d ≤ n →
        ∀ (P : DPTheory.Paper13.ShuffleProtocol (DPTheory.Distributed.Ball d) W M n 1)
          (A :
            W →
              DPTheory.Paper13.BoundedMultiset M (n * 1) →
                MeasureTheory.Measure (DPTheory.Distributed.Vec d))
          [∀ (w : W) (h : DPTheory.Paper13.BoundedMultiset M (n * 1)),
              MeasureTheory.IsProbabilityMeasure (A w h)]
          {ε δ : ℝ},
          P.IsShuffleDP ε δ →
            δ ≤ 1 / (8 * ↑n) →
              400 * (ε + 1 + Real.log ↑n) ≤ ↑d →
                ∃ D,
                  ENNReal.ofReal (↑n * ↑d / (400 * (ε + 1 + Real.log ↑n))) ≤
                    DPTheory.Distributed.singleRisk P A D
```

### `DPTheory.Distributed.local_private` (`theorem`, L617)

```lean
theorem DPTheory.Distributed.local_private :
∀ {d : ℕ} (S : Finset (Fin d)),
  DPTheory.ProbPureDP (fun x => (DPTheory.Distributed.bit S x).toMeasure) (fun x x_1 => True)
    (Real.log 2)
```

### `DPTheory.Distributed.mix_true` (`theorem`, L634)

```lean
theorem DPTheory.Distributed.mix_true :
∀ {d L : ℕ} (hL : 1 ≤ L) (j : Fin L ↪ Fin d) (S : Finset (Fin d)),
  DPTheory.Paper13.pmfReal (DPTheory.Distributed.answer hL j S) true =
    1 / 2 + 1 / (12 * ↑L) * ∑ a, if DPTheory.Paper14.prefixSet j (↑a + 1) = S then 1 else 0
```

### `DPTheory.Distributed.next_set` (`theorem`, L663)

```lean
theorem DPTheory.Distributed.next_set :
∀ {d L : ℕ} (j : Fin L ↪ Fin d) (a : Fin L),
  DPTheory.Paper14.prefixSet j (↑a + 1) = insert (j a) (DPTheory.Paper14.prefixSet j ↑a)
```

### `DPTheory.Distributed.prefix_mem` (`theorem`, L677)

```lean
theorem DPTheory.Distributed.prefix_mem :
∀ {d L : ℕ} (j : Fin L ↪ Fin d) (a : Fin L) (t : ℕ), j a ∈ DPTheory.Paper14.prefixSet j t ↔ ↑a < t
```

### `DPTheory.Distributed.extension` (`theorem`, L680)

```lean
theorem DPTheory.Distributed.extension :
∀ {d L : ℕ} (j : Fin L ↪ Fin d) (a b : Fin L),
  ∀ i ∉ DPTheory.Paper14.prefixSet j ↑a,
    DPTheory.Paper14.prefixSet j (↑b + 1) = insert i (DPTheory.Paper14.prefixSet j ↑a) ↔
      b = a ∧ i = j a
```

### `DPTheory.Distributed.answer_rate` (`theorem`, L703)

```lean
theorem DPTheory.Distributed.answer_rate :
∀ {d L : ℕ} (hL : 1 ≤ L) (j : Fin L ↪ Fin d) (a : Fin L),
  ∀ i ∉ DPTheory.Paper14.prefixSet j ↑a,
    DPTheory.Paper13.pmfReal
        (DPTheory.Distributed.answer hL j (insert i (DPTheory.Paper14.prefixSet j ↑a))) true =
      if i = j a then 1 / 2 + 2 * DPTheory.Distributed.margin L else 1 / 2
```

### `DPTheory.Distributed.vote_error` (`theorem`, L721)

```lean
theorem DPTheory.Distributed.vote_error :
∀ (p : PMF Bool) (L m : ℕ) (b : Prop) [inst : Decidable b],
  (DPTheory.Paper13.pmfReal p true =
      if b then 1 / 2 + 2 * DPTheory.Distributed.margin L else 1 / 2) →
    ((DPTheory.Paper13.pmfPi fun x => p).toMeasure
          {x | ¬(DPTheory.Distributed.pass L x ↔ b)}).toReal ≤
      DPTheory.Distributed.tailProb L m
```

### `DPTheory.Distributed.batch_error` (`theorem`, L758)

```lean
theorem DPTheory.Distributed.batch_error :
∀ {d L : ℕ} (hL : 1 ≤ L) (j : Fin L ↪ Fin d) (a : Fin L) (m : ℕ),
  ((DPTheory.Distributed.batchLaw hL j m (DPTheory.Paper14.prefixSet j ↑a)).toMeasure
        {x | DPTheory.Distributed.winners L (DPTheory.Paper14.prefixSet j ↑a) x ≠ {j a}}).toReal ≤
    ↑d * DPTheory.Distributed.tailProb L m
```

### `DPTheory.Distributed.correct_state` (`theorem`, L808)

```lean
theorem DPTheory.Distributed.correct_state :
∀ {d L m t : ℕ} (j : Fin L ↪ Fin d) (h : DPTheory.Distributed.History d m t),
  DPTheory.Distributed.rightPath j h →
    DPTheory.Distributed.selected L h = DPTheory.Paper14.prefixSet j t
```

### `DPTheory.Distributed.step_ok` (`theorem`, L814)

```lean
theorem DPTheory.Distributed.step_ok :
∀ {d L m t : ℕ} (j : Fin L ↪ Fin d) (ht : t < L) (h : DPTheory.Distributed.History d m t),
  DPTheory.Distributed.rightPath j h →
    ∀ (x : DPTheory.Distributed.Batch d m),
      DPTheory.Distributed.winners L (DPTheory.Paper14.prefixSet j t) x = {j ⟨t, ht⟩} →
        DPTheory.Distributed.rightPath j (Fin.snoc h x)
```

### `DPTheory.Distributed.failure_step` (`theorem`, L822)

```lean
theorem DPTheory.Distributed.failure_step :
∀ {α β : Type} [Fintype α] [Fintype β] [inst : MeasurableSpace α] [inst_1 : MeasurableSpace β]
  [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β] (p : PMF α) (K : α → PMF β) (s : Set α)
  (u : Set β) {r : ℝ},
  0 ≤ r →
    (∀ x ∉ s, ((K x).toMeasure u).toReal ≤ r) →
      ((p.bind K).toMeasure u).toReal ≤ (p.toMeasure s).toReal + r
```

### `DPTheory.Distributed.path_error` (`theorem`, L844)

```lean
theorem DPTheory.Distributed.path_error :
∀ {d L t : ℕ} (hL : 1 ≤ L) (j : Fin L ↪ Fin d) (m : ℕ),
  t ≤ L →
    ((DPTheory.Distributed.transcript hL j m t).toMeasure
          {h | ¬DPTheory.Distributed.rightPath j h}).toReal ≤
      ↑t * (↑d * DPTheory.Distributed.tailProb L m)
```

### `DPTheory.Distributed.read_prefix` (`theorem`, L863)

```lean
theorem DPTheory.Distributed.read_prefix :
∀ {d L m t : ℕ} (j : Fin L ↪ Fin d) (h : DPTheory.Distributed.History d m t),
  DPTheory.Distributed.rightPath j h →
    ∀ (a : Fin t),
      (DPTheory.Distributed.selected L fun i => h ⟨↑i, ⋯⟩) = DPTheory.Paper14.prefixSet j (↑a + 1)
```

### `DPTheory.Distributed.correct_predictor` (`theorem`, L879)

```lean
theorem DPTheory.Distributed.correct_predictor :
∀ {d L m : ℕ} (j : Fin L ↪ Fin d) (h : DPTheory.Distributed.History d m L),
  DPTheory.Distributed.rightPath j h →
    DPTheory.Distributed.predictor h = DPTheory.Paper14.staircaseFn j
```

### `DPTheory.Distributed.repetitions_bound` (`theorem`, L887)

```lean
theorem DPTheory.Distributed.repetitions_bound :
∀ {d L m : ℕ},
  1 ≤ L →
    1 ≤ d →
      DPTheory.Distributed.repetitions L d ≤ m →
        ↑L * (↑d * DPTheory.Distributed.tailProb L m) ≤ 1 / 3
```

### `DPTheory.Distributed.staircase_upper` (`theorem`, L903)

```lean
theorem DPTheory.Distributed.staircase_upper :
∀ {d L m : ℕ} (hL : 1 ≤ L),
  1 ≤ d →
    DPTheory.Distributed.repetitions L d ≤ m →
      (∀ (S : Finset (Fin d)),
          DPTheory.ProbPureDP (fun x => (DPTheory.Distributed.bit S x).toMeasure)
            (fun x x_1 => True) (Real.log 2)) ∧
        ∀ (j : Fin L ↪ Fin d),
          2 / 3 ≤
            ((DPTheory.Distributed.transcript hL j m L).toMeasure
                {h |
                  DPTheory.Paper14.excessSqRisk (DPTheory.Distributed.predictor h) j <
                    1 / (8 * ↑L ^ 2)}).toReal
```

### `DPTheory.Distributed.two_steps` (`theorem`, L929)

```lean
theorem DPTheory.Distributed.two_steps :
∀ {r : ℕ}, 1 ≤ r → DPTheory.Paper14.ceilDiv (r + 1) r = 2
```

### `DPTheory.Distributed.sequential_lower` (`theorem`, L933)

```lean
theorem DPTheory.Distributed.sequential_lower :
∀ {n r d : ℕ} {𝒰 : Type u_1} {𝒵 : Type u_2} [inst : MeasurableSpace 𝒰]
  (μ_U : MeasureTheory.Measure 𝒰) [MeasureTheory.IsProbabilityMeasure μ_U]
  [inst_2 : MeasurableSpace 𝒵] [StandardBorelSpace 𝒵],
  1 ≤ r →
    4 * (r + 1) ≤ d →
      ∀ (prot : 𝒰 → DPTheory.Paper14.SeqLDPProtocol n r (DPTheory.Paper14.StaircaseSample d) 𝒵)
        {δ : ℝ},
        0 ≤ δ →
          ↑n * δ ≤ 1 / 100 →
            (∀ (u : 𝒰) (t : Fin r) (i : Fin n) (h : Fin ↑t → Fin n → 𝒵),
                DPTheory.ProbApproxDP ((prot u).Q t i h) (fun x x_1 => True) (Real.log 2) δ) →
              ∀ (est : 𝒰 → (Fin r → Fin n → 𝒵) → (Fin d → Bool) → ℝ),
                (∀ (u : 𝒰) (j : Fin (r + 1) ↪ Fin d),
                    MeasurableSet
                      {z | DPTheory.Paper14.excessSqRisk (est u z) j < 1 / (8 * ↑(r + 1) ^ 2)}) →
                  (∀ (j : Fin (r + 1) ↪ Fin d),
                      MeasureTheory.AEStronglyMeasurable
                        (fun u =>
                          (((prot u).transcriptLaw (DPTheory.Paper14.truncProb j (r + 1)))
                              {z |
                                DPTheory.Paper14.excessSqRisk (est u z) j <
                                  1 / (8 * ↑(r + 1) ^ 2)}).toReal)
                        μ_U) →
                    (∀ (j : Fin (r + 1) ↪ Fin d),
                        2 / 3 ≤
                          ∫ (u : 𝒰),
                            (((prot u).transcriptLaw (DPTheory.Paper14.truncProb j (r + 1)))
                                {z |
                                  DPTheory.Paper14.excessSqRisk (est u z) j <
                                    1 / (8 * ↑(r + 1) ^ 2)}).toReal ∂μ_U) →
                      64 / 25 * (↑r + 1) ^ 2 * ↑((d - (r - 1)).choose 2) ≤ ↑n
```

### `DPTheory.Distributed.blackboard_lower` (`theorem`, L961)

```lean
theorem DPTheory.Distributed.blackboard_lower :
∀ {n r d : ℕ} {𝒰 : Type u_1} {ℛ : Type u_2} {𝒵 : Type u_3} [inst : MeasurableSpace 𝒰]
  (μ_U : MeasureTheory.Measure 𝒰) [MeasureTheory.IsProbabilityMeasure μ_U]
  [inst_2 : MeasurableSpace ℛ] [inst_3 : MeasurableSpace 𝒵] [StandardBorelSpace 𝒵] [Nonempty 𝒵],
  1 ≤ r →
    4 * (r + 1) ≤ d →
      ∀
        (prot :
          𝒰 → DPTheory.Paper14.BlackboardProtocol n r (DPTheory.Paper14.StaircaseSample d) ℛ 𝒵),
        (∀ (u : 𝒰),
            DPTheory.ProbPureDP (prot u).transcriptMeasure DPTheory.HammingAdj (Real.log 2)) →
          ∀ (est : 𝒰 → (Fin r → Fin n → 𝒵) → (Fin d → Bool) → ℝ),
            (∀ (u : 𝒰) (j : Fin (r + 1) ↪ Fin d),
                MeasurableSet
                  {z | DPTheory.Paper14.excessSqRisk (est u z) j < 1 / (8 * ↑(r + 1) ^ 2)}) →
              (∀ (j : Fin (r + 1) ↪ Fin d),
                  MeasureTheory.AEStronglyMeasurable
                    (fun u =>
                      (((prot u).transcriptLaw (DPTheory.Paper14.truncProb j (r + 1)))
                          {z |
                            DPTheory.Paper14.excessSqRisk (est u z) j <
                              1 / (8 * ↑(r + 1) ^ 2)}).toReal)
                    μ_U) →
                (∀ (j : Fin (r + 1) ↪ Fin d),
                    2 / 3 ≤
                      ∫ (u : 𝒰),
                        (((prot u).transcriptLaw (DPTheory.Paper14.truncProb j (r + 1)))
                            {z |
                              DPTheory.Paper14.excessSqRisk (est u z) j <
                                1 / (8 * ↑(r + 1) ^ 2)}).toReal ∂μ_U) →
                  4 * (↑r + 1) ^ 2 / (3 * ↑r) * ↑((d - (r - 1)).choose 2) ≤ ↑n
```

### `DPTheory.Distributed.log_two_le_one` (`theorem`, L1041)

```lean
theorem DPTheory.Distributed.log_two_le_one :
Real.log 2 ≤ 1
```

### `DPTheory.Distributed.Packing.exists_euclidean_packing` (`theorem`, L1162)

```lean
theorem DPTheory.Distributed.Packing.exists_euclidean_packing :
∀ {d : ℕ},
  0 < d →
    ∀ {R r₀ : ℝ},
      0 < R →
        0 < r₀ →
          ∃ M c,
            0 < M ∧
              (R / (2 * r₀)) ^ d ≤ ↑M ∧
                (∀ (j : Fin M), ‖c j‖ ≤ R) ∧ Pairwise fun i j => 2 * r₀ ≤ ‖c i - c j‖
```

### `DPTheory.Distributed.Packing.as_sq` (`theorem`, L1291)

```lean
theorem DPTheory.Distributed.Packing.as_sq :
∀ {d : ℕ} (x y : DPTheory.Distributed.Packing.E d),
  ‖x - y‖ ^ 2 = DPTheory.Paper13.sqL2Dist d x.ofLp y.ofLp
```

### `DPTheory.Distributed.Packing.packed_card` (`theorem`, L1294)

```lean
theorem DPTheory.Distributed.Packing.packed_card :
∀ {d : ℕ},
  0 < d →
    ∃ m c,
      32 ^ d ≤ ↑m ∧
        ∀ (a : DPTheory.Distributed.Vec d) (i j : Fin m),
          DPTheory.Paper13.sqL2Dist d a ↑(c i) < 1 / 4096 →
            DPTheory.Paper13.sqL2Dist d a ↑(c j) < 1 / 4096 → i = j
```

### `DPTheory.Distributed.Packing.packed` (`theorem`, L1316)

```lean
theorem DPTheory.Distributed.Packing.packed :
∀ {d n : ℕ},
  160 ≤ n →
    Real.log ↑n ≤ ↑d →
      ∃ m c,
        12 * ↑n ≤ ↑m ∧
          ∀ (a : DPTheory.Distributed.Vec d) (i j : Fin m),
            DPTheory.Paper13.sqL2Dist d a ↑(c i) < 1 / 4096 →
              DPTheory.Paper13.sqL2Dist d a ↑(c j) < 1 / 4096 → i = j
```

### `DPTheory.Distributed.Packing.centered` (`theorem`, L1338)

```lean
theorem DPTheory.Distributed.Packing.centered :
∀ {X : Type u_1} [inst : Fintype X] (p f : X → ℝ),
  (∀ (x : X), 0 ≤ p x) → ∑ x, p x * (f x - DPTheory.Distributed.Packing.center p f) = 0
```

### `DPTheory.Distributed.Packing.zero_product` (`theorem`, L1347)

```lean
theorem DPTheory.Distributed.Packing.zero_product :
∀ {n : ℕ} {X : Type u_1} [inst : Fintype X] (p : Fin n → X → ℝ) (i : Fin n) (f : X → ℝ),
  ∑ x, p i x * f x = 0 → ∑ z, (∏ j, p j (z j)) * f (z i) = 0
```

### `DPTheory.Distributed.Packing.cross_zero` (`theorem`, L1364)

```lean
theorem DPTheory.Distributed.Packing.cross_zero :
∀ {n : ℕ} {X : Type u_1} [inst : Fintype X] (p : Fin n → X → ℝ) (i j : Fin n),
  i ≠ j → ∀ (f g : X → ℝ), ∑ x, p i x * f x = 0 → ∑ z, (∏ k, p k (z k)) * (f (z i) * g (z j)) = 0
```

### `DPTheory.Distributed.Packing.tensor` (`theorem`, L1380)

```lean
theorem DPTheory.Distributed.Packing.tensor :
∀ {n : ℕ} {X : Type u_1} [inst : Fintype X] (p : Fin n → X → ℝ),
  (∀ (i : Fin n) (x : X), 0 ≤ p i x) →
    ∀ (f : X → ℝ) (a : ℝ),
      ∑ i, ∑ z, (∏ j, p j (z j)) * (DPTheory.Distributed.Packing.center (p i) f - f (z i)) ^ 2 ≤
        ∑ z, (∏ j, p j (z j)) * (a - ∑ i, f (z i)) ^ 2
```

### `DPTheory.Distributed.Packing.vector_tensor` (`theorem`, L1416)

```lean
theorem DPTheory.Distributed.Packing.vector_tensor :
∀ {d n : ℕ} {X : Type u_1} [inst : Fintype X] (p : Fin n → X → ℝ),
  (∀ (i : Fin n) (x : X), 0 ≤ p i x) →
    ∀ (f : X → DPTheory.Distributed.Vec d) (a : DPTheory.Distributed.Vec d),
      ∑ i,
          ∑ z,
            (∏ j, p j (z j)) *
              DPTheory.Paper13.sqL2Dist d (DPTheory.Distributed.Packing.conditional (p i) f)
                (f (z i)) ≤
        ∑ z, (∏ j, p j (z j)) * DPTheory.Paper13.sqL2Dist d a fun k => ∑ i, f (z i) k
```

### `DPTheory.Distributed.Packing.avg_mono` (`theorem`, L1428)

```lean
theorem DPTheory.Distributed.Packing.avg_mono :
∀ {X : Type u_1} [inst : Fintype X] (p : PMF X) {f g : X → ℝ},
  (∀ (x : X), f x ≤ g x) →
    DPTheory.Distributed.Packing.avg p f ≤ DPTheory.Distributed.Packing.avg p g
```

### `DPTheory.Distributed.Packing.avg_comm` (`theorem`, L1432)

```lean
theorem DPTheory.Distributed.Packing.avg_comm :
∀ {X : Type u_1} {Y : Type u_2} [inst : Fintype X] [inst_1 : Fintype Y] (p : PMF X) (q : PMF Y)
  (f : X → Y → ℝ),
  (DPTheory.Distributed.Packing.avg p fun x => DPTheory.Distributed.Packing.avg q (f x)) =
    DPTheory.Distributed.Packing.avg q fun y => DPTheory.Distributed.Packing.avg p fun x => f x y
```

### `DPTheory.Distributed.Packing.avg_sum` (`theorem`, L1438)

```lean
theorem DPTheory.Distributed.Packing.avg_sum :
∀ {n : ℕ} {X : Type u_1} [inst : Fintype X] (p : PMF X) (f : Fin n → X → ℝ),
  (DPTheory.Distributed.Packing.avg p fun x => ∑ i, f i x) =
    ∑ i, DPTheory.Distributed.Packing.avg p (f i)
```

### `DPTheory.Distributed.Packing.avg_pi` (`theorem`, L1443)

```lean
theorem DPTheory.Distributed.Packing.avg_pi :
∀ {n : ℕ} {X : Type u_1} [inst : Fintype X] (p : Fin n → PMF X) (i : Fin n) (f : X → ℝ),
  (DPTheory.Distributed.Packing.avg (DPTheory.Paper13.pmfPi p) fun z => f (z i)) =
    DPTheory.Distributed.Packing.avg (p i) f
```

### `DPTheory.Distributed.Packing.avg_map` (`theorem`, L1448)

```lean
theorem DPTheory.Distributed.Packing.avg_map :
∀ {X : Type u_1} {Y : Type u_2} [inst : Fintype X] [inst_1 : Fintype Y] (p : PMF X) (g : X → Y)
  (f : Y → ℝ),
  DPTheory.Distributed.Packing.avg (PMF.map g p) f =
    DPTheory.Distributed.Packing.avg p fun x => f (g x)
```

### `DPTheory.Distributed.Packing.product_risk` (`theorem`, L1464)

```lean
theorem DPTheory.Distributed.Packing.product_risk :
∀ {d n : ℕ} {X : Type u_1} {Y : Type u_2} [inst : Fintype X] [inst_1 : Fintype Y] (π : PMF X)
  (K : Fin n → X → PMF Y) (f : X → DPTheory.Distributed.Vec d)
  (A : (Fin n → Y) → DPTheory.Distributed.Vec d),
  (∑ i,
      DPTheory.Distributed.Packing.avg π fun x =>
        DPTheory.Distributed.Packing.avg (K i x) fun y =>
          DPTheory.Paper13.sqL2Dist d (DPTheory.Distributed.Packing.bayes π K f i y) (f x)) ≤
    DPTheory.Distributed.Packing.avg (DPTheory.Paper13.pmfPi fun x => π) fun z =>
      DPTheory.Distributed.Packing.avg (DPTheory.Paper13.pmfPi fun i => K i (z i)) fun y =>
        DPTheory.Paper13.sqL2Dist d (A y) fun k => ∑ i, f (z i) k
```

### `DPTheory.Distributed.Packing.avg_const` (`theorem`, L1489)

```lean
theorem DPTheory.Distributed.Packing.avg_const :
∀ {X : Type u_1} [inst : Fintype X] (p : PMF X) (a : ℝ),
  (DPTheory.Distributed.Packing.avg p fun x => a) = a
```

### `DPTheory.Distributed.Packing.avg_sub` (`theorem`, L1492)

```lean
theorem DPTheory.Distributed.Packing.avg_sub :
∀ {X : Type u_1} [inst : Fintype X] (p : PMF X) (f g : X → ℝ),
  (DPTheory.Distributed.Packing.avg p fun x => f x - g x) =
    DPTheory.Distributed.Packing.avg p f - DPTheory.Distributed.Packing.avg p g
```

### `DPTheory.Distributed.Packing.avg_scale` (`theorem`, L1496)

```lean
theorem DPTheory.Distributed.Packing.avg_scale :
∀ {X : Type u_1} [inst : Fintype X] (p : PMF X) (a : ℝ) (f : X → ℝ),
  (DPTheory.Distributed.Packing.avg p fun x => a * f x) = a * DPTheory.Distributed.Packing.avg p f
```

### `DPTheory.Distributed.Packing.decoder_risk` (`theorem`, L1503)

```lean
theorem DPTheory.Distributed.Packing.decoder_risk :
∀ {d : ℕ} {Y : Type u_2} [inst : Fintype Y] {W : Type u_3} [inst_1 : Fintype W] {m : ℕ}
  [inst_2 : NeZero m] (c : Fin m → DPTheory.Distributed.Vec d),
  (∀ (a : DPTheory.Distributed.Vec d) (i j : Fin m),
      DPTheory.Paper13.sqL2Dist d a (c i) < 1 / 4096 →
        DPTheory.Paper13.sqL2Dist d a (c j) < 1 / 4096 → i = j) →
    ∀ (coin : PMF W) (K : W → Fin m → PMF Y) (Q : W → PMF Y) {G δ : ℝ},
      0 ≤ G →
        4 * G ≤ ↑m →
          δ ≤ 1 / 4 →
            (∀ (x : Fin m) (T : W → Finset Y),
                (DPTheory.Distributed.Packing.avg coin fun w =>
                    ∑ y ∈ T w, DPTheory.Paper13.pmfReal (K w x) y) ≤
                  (G *
                      DPTheory.Distributed.Packing.avg coin fun w =>
                        ∑ y ∈ T w, DPTheory.Paper13.pmfReal (Q w) y) +
                    δ) →
              ∀ (g : W → Y → DPTheory.Distributed.Vec d),
                1 / 8192 ≤
                  DPTheory.Distributed.Packing.avg coin fun w =>
                    DPTheory.Distributed.Packing.avg (DPTheory.Paper13.uniformFintypePMF (Fin m))
                      fun x =>
                      DPTheory.Distributed.Packing.avg (K w x) fun y =>
                        DPTheory.Paper13.sqL2Dist d (g w y) (c x)
```

### `DPTheory.Distributed.Packing.avg_joint` (`theorem`, L1562)

```lean
theorem DPTheory.Distributed.Packing.avg_joint :
∀ {X : Type u_1} {Y : Type u_2} [inst : Fintype X] [inst_1 : Fintype Y] (p : PMF X) (K : X → PMF Y)
  (f : X × Y → ℝ),
  DPTheory.Distributed.Packing.avg (DPTheory.Paper13.jointPMF p K) f =
    DPTheory.Distributed.Packing.avg p fun x =>
      DPTheory.Distributed.Packing.avg (K x) fun y => f (x, y)
```

### `DPTheory.Distributed.Packing.histogram` (`theorem`, L1571)

```lean
theorem DPTheory.Distributed.Packing.histogram :
∀ {d n : ℕ} {W : Type u_3} [inst : Fintype W] {M : Type u_4} [inst_1 : Fintype M]
  [inst_2 : DecidableEq M]
  (P : DPTheory.Paper13.ShuffleProtocol (DPTheory.Distributed.Ball d) W M n 1)
  (D : Fin n → DPTheory.Distributed.Ball d),
  P.shuffleViewPMF D = PMF.map DPTheory.Distributed.Packing.unshuffleView (P.paddedJointPMF D)
```

### `DPTheory.Distributed.Packing.risk_bridge` (`theorem`, L1586)

```lean
theorem DPTheory.Distributed.Packing.risk_bridge :
∀ {d n : ℕ} {W : Type u_3} [inst : Fintype W] {M : Type u_4} [inst_1 : Fintype M]
  [inst_2 : DecidableEq M],
  1 ≤ n →
    ∀ (P : DPTheory.Paper13.ShuffleProtocol (DPTheory.Distributed.Ball d) W M n 1)
      (A :
        W →
          DPTheory.Paper13.BoundedMultiset M (n * 1) →
            MeasureTheory.Measure (DPTheory.Distributed.Vec d))
      [∀ (w : W) (h : DPTheory.Paper13.BoundedMultiset M (n * 1)),
          MeasureTheory.IsProbabilityMeasure (A w h)]
      (D : Fin n → DPTheory.Distributed.Ball d),
      ENNReal.ofReal
          (DPTheory.Distributed.Packing.avg (P.shuffleViewPMF D) fun wh =>
            DPTheory.Paper13.sqL2Dist d (DPTheory.Distributed.Packing.scaled n (A wh.1 wh.2))
              (DPTheory.Distributed.target D)) ≤
        DPTheory.Distributed.singleRisk P A D
```

### `DPTheory.Distributed.Packing.exists_avg_ge` (`theorem`, L1613)

```lean
theorem DPTheory.Distributed.Packing.exists_avg_ge :
∀ {X : Type u_1} [inst : Fintype X] (p : PMF X) (f : X → ℝ) {a : ℝ},
  a ≤ DPTheory.Distributed.Packing.avg p f → ∃ x, a ≤ f x
```

### `DPTheory.Distributed.Packing.boundary` (`theorem`, L1621)

```lean
theorem DPTheory.Distributed.Packing.boundary :
∀ {d n : ℕ} {W : Type u_3} [inst : Fintype W] {M : Type u_4} [inst_1 : Fintype M]
  [inst_2 : DecidableEq M],
  160 ≤ n →
    Real.log ↑n ≤ ↑d →
      ∀ (P : DPTheory.Paper13.ShuffleProtocol (DPTheory.Distributed.Ball d) W M n 1)
        (A :
          W →
            DPTheory.Paper13.BoundedMultiset M (n * 1) →
              MeasureTheory.Measure (DPTheory.Distributed.Vec d))
        [∀ (w : W) (h : DPTheory.Paper13.BoundedMultiset M (n * 1)),
            MeasureTheory.IsProbabilityMeasure (A w h)]
        {ε δ : ℝ},
        P.IsShuffleDP ε δ →
          ε ≤ 1 →
            δ ≤ 1 / 4 → ∃ D, ENNReal.ofReal (↑n / 8192) ≤ DPTheory.Distributed.singleRisk P A D
```

### `DPTheory.Distributed.log_ge_one` (`theorem`, L1668)

```lean
theorem DPTheory.Distributed.log_ge_one :
∀ {n : ℕ}, 160 ≤ n → 1 ≤ Real.log ↑n
```

### `DPTheory.Distributed.single_full_range` (`theorem`, L1674)

```lean
theorem DPTheory.Distributed.single_full_range :
∀ {d n : ℕ} {W : Type u_1} {M : Type u_2} [inst : Fintype W] [inst_1 : Fintype M]
  [inst_2 : DecidableEq M],
  160 ≤ n →
    Real.log ↑n ≤ ↑d →
      d ≤ n →
        ∀ (P : DPTheory.Paper13.ShuffleProtocol (DPTheory.Distributed.Ball d) W M n 1)
          (A :
            W →
              DPTheory.Paper13.BoundedMultiset M (n * 1) →
                MeasureTheory.Measure (DPTheory.Distributed.Vec d))
          [∀ (w : W) (h : DPTheory.Paper13.BoundedMultiset M (n * 1)),
              MeasureTheory.IsProbabilityMeasure (A w h)]
          {ε δ : ℝ},
          P.IsShuffleDP ε δ →
            ε ≤ 1 →
              δ ≤ 1 / ↑n ^ 2 →
                ∃ D,
                  ENNReal.ofReal (↑n * ↑d / (10000000 * Real.log ↑n)) ≤
                    DPTheory.Distributed.singleRisk P A D
```

### `DPTheory.Distributed.gap_identity` (`theorem`, L1702)

```lean
theorem DPTheory.Distributed.gap_identity :
∀ {d n : ℕ},
  160 ≤ n →
    ∀ {ε p : ℝ},
      0 < ε →
        2 ≤ p →
          DPTheory.Distributed.gapFactor n ε p ^ 2 * (↑d * (264 + 256 * p) * Real.log ↑n / ε ^ 2) =
            ↑n * ↑d / (10000000 * Real.log ↑n)
```

### `DPTheory.Distributed.shuffle_gap` (`theorem`, L1711)

```lean
theorem DPTheory.Distributed.shuffle_gap :
∀ {d n : ℕ},
  160 ≤ n →
    Real.log ↑n ≤ ↑d →
      d ≤ n →
        ∀ {ε p : ℝ},
          0 < ε →
            ε ≤ 1 →
              2 ≤ p →
                have δ := ↑n ^ (-p);
                ∃ B v,
                  DPTheory.ProbApproxDP (DPTheory.Distributed.law B v) DPTheory.HammingAdj ε δ ∧
                    ∀ {W M : Type} [inst : Fintype W] [inst_1 : Fintype M] [inst_2 : DecidableEq M]
                      (P : DPTheory.Paper13.ShuffleProtocol (DPTheory.Distributed.Ball d) W M n 1)
                      (A :
                        W →
                          DPTheory.Paper13.BoundedMultiset M (n * 1) →
                            MeasureTheory.Measure (DPTheory.Distributed.Vec d))
                      [∀ (w : W) (h : DPTheory.Paper13.BoundedMultiset M (n * 1)),
                          MeasureTheory.IsProbabilityMeasure (A w h)],
                      P.IsShuffleDP ε δ →
                        ∃ D,
                          ∀ (X : Fin n → DPTheory.Distributed.Ball d),
                            ENNReal.ofReal (DPTheory.Distributed.gapFactor n ε p ^ 2) *
                                DPTheory.Distributed.sumRisk B v X ≤
                              DPTheory.Distributed.singleRisk P A D
```

### `DPTheory.Distributed.rrBall_private` (`theorem`, L1759)

```lean
theorem DPTheory.Distributed.rrBall_private :
∀ (n : ℕ) {δ : ℝ}, 0 ≤ δ → (DPTheory.Distributed.rrBall n).IsShuffleDP 1 δ
```

### `DPTheory.Distributed.instIsProbabilityMeasureVecOfNatNatRrAnalyze` (`theorem`, L1773)

```lean
theorem DPTheory.Distributed.instIsProbabilityMeasureVecOfNatNatRrAnalyze :
∀ (n : ℕ) (w : Unit) (h : DPTheory.Paper13.BoundedMultiset Bool (n * 1)),
  MeasureTheory.IsProbabilityMeasure (DPTheory.Distributed.rrAnalyze n w h)
```

### `DPTheory.Distributed.execute_iid` (`theorem`, L1820)

```lean
theorem DPTheory.Distributed.execute_iid :
∀ {d L : ℕ} (hL : 1 ≤ L) (j : Fin L ↪ Fin d) (m t : ℕ),
  DPTheory.Distributed.execute L (fun x x_1 x_2 => DPTheory.Distributed.data hL j) t =
    DPTheory.Distributed.transcript hL j m t
```

### `DPTheory.Distributed.pointwise_mix` (`theorem`, L1826)

```lean
theorem DPTheory.Distributed.pointwise_mix :
∀ {α : Type u_1} {β : Type u_2} (p q : PMF α) (K : α → PMF β) (b : β),
  (∀ (x y : α), (K x) b ≤ 2 * (K y) b) → (p.bind K) b ≤ 2 * (q.bind K) b
```

### `DPTheory.Distributed.product_one` (`theorem`, L1840)

```lean
theorem DPTheory.Distributed.product_one :
∀ {ι : Type u_1} [inst : Fintype ι] [DecidableEq ι] {p q : ι → ENNReal} (i : ι),
  p i ≤ 2 * q i → (∀ (k : ι), k ≠ i → p k = q k) → ∏ k, p k ≤ 2 * ∏ k, q k
```

### `DPTheory.Distributed.source_bound` (`theorem`, L1852)

```lean
theorem DPTheory.Distributed.source_bound :
∀ {d m : ℕ} {P Q : DPTheory.Distributed.Sources d m} {b : ℕ} {i : Fin d} {k : Fin m},
  DPTheory.Distributed.changes P Q b i k →
    ∀ (t : ℕ) (S : Finset (Fin d)) (x : DPTheory.Distributed.Batch d m),
      (DPTheory.Distributed.sourceBatch P t S) x ≤
        (if t = b then 2 else 1) * (DPTheory.Distributed.sourceBatch Q t S) x
```

### `DPTheory.Distributed.snoc_bound` (`theorem`, L1873)

```lean
theorem DPTheory.Distributed.snoc_bound :
∀ {α : Type u_1} {β : Type u_2} {γ : Type u_3} (p q : PMF α) (K R : α → PMF β) (f : α → β → γ)
  {u v : ENNReal},
  (∀ (x : α), p x ≤ u * q x) →
    (∀ (x : α) (y : β), (K x) y ≤ v * (R x) y) →
      ∀ (z : γ),
        (p.bind fun x => PMF.map (f x) (K x)) z ≤ u * v * (q.bind fun x => PMF.map (f x) (R x)) z
```

### `DPTheory.Distributed.execute_bound` (`theorem`, L1886)

```lean
theorem DPTheory.Distributed.execute_bound :
∀ {d L m : ℕ} {P Q : DPTheory.Distributed.Sources d m} {b : ℕ} {i : Fin d} {k : Fin m},
  DPTheory.Distributed.changes P Q b i k →
    ∀ (t : ℕ) (z : DPTheory.Distributed.History d m t),
      (DPTheory.Distributed.execute L P t) z ≤
        (if b < t then 2 else 1) * (DPTheory.Distributed.execute L Q t) z
```

### `DPTheory.Distributed.transcript_private` (`theorem`, L1901)

```lean
theorem DPTheory.Distributed.transcript_private :
∀ (L d m t : ℕ),
  DPTheory.ProbPureDP (fun P => (DPTheory.Distributed.execute L P t).toMeasure)
    (fun P Q => ∃ b i k, DPTheory.Distributed.changes P Q b i k) (Real.log 2)
```

### `DPTheory.Distributed.gap_unbounded` (`theorem`, L1915)

```lean
theorem DPTheory.Distributed.gap_unbounded :
∀ {ε p C : ℝ},
  0 < ε → 2 ≤ p → 0 < C → ∀ᶠ (n : ℕ) in Filter.atTop, C < DPTheory.Distributed.gapFactor n ε p
```

### `DPTheory.Distributed.staircase_hierarchy` (`theorem`, L1934)

```lean
theorem DPTheory.Distributed.staircase_hierarchy :
∀ {r : ℕ},
  1 ≤ r →
    ∀ {C : ℝ},
      0 < C →
        ∀ᶠ (d : ℕ) in Filter.atTop,
          4 * (r + 1) ≤ d ∧
            C * (↑r + 1) * ↑d * ↑(DPTheory.Distributed.repetitions (r + 1) d) <
              min (64 / 25 * (↑r + 1) ^ 2 * ↑((d - (r - 1)).choose 2))
                (4 * (↑r + 1) ^ 2 / (3 * ↑r) * ↑((d - (r - 1)).choose 2))
```

### `DPTheory.Distributed.Blocks.test` (`theorem`, L1982)

```lean
theorem DPTheory.Distributed.Blocks.test :
∀ {d n t m : ℕ} {Y : Type u_1} [inst : MeasurableSpace Y]
  {Q : (Fin n → DPTheory.Distributed.Ball d) → MeasureTheory.Measure Y} {ε δ : ℝ},
  DPTheory.ProbApproxDP Q DPTheory.HammingAdj ε δ →
    ∀ (x : Fin m → Fin n → DPTheory.Distributed.Ball d) (z : Fin n → DPTheory.Distributed.Ball d),
      (∀ (i : Fin m), DPTheory.HammingDist (x i) z ≤ t) →
        ∀ (E : Fin m → Set Y),
          (∀ (i : Fin m), MeasurableSet (E i)) →
            (Pairwise fun i j => Disjoint (E i) (E j)) →
              4 * Real.exp (↑t * ε) ≤ ↑m →
                (∑ j ∈ Finset.range t, Real.exp (↑j * ε)) * δ ≤ 1 / 4 →
                  ↑m / 2 ≤ ∑ i, (Q (x i)).real (E i)ᶜ
```

### `DPTheory.Distributed.Blocks.resample` (`theorem`, L2012)

```lean
theorem DPTheory.Distributed.Blocks.resample :
∀ {g m : ℕ} (i : Fin g) (f : (Fin g → Fin m) → ℝ),
  ∑ w, ∑ a, f (Function.update w i a) = ↑m * ∑ w, f w
```

### `DPTheory.Distributed.Blocks.readPoint` (`theorem`, L2036)

```lean
theorem DPTheory.Distributed.Blocks.readPoint :
∀ {d b g : ℕ} (e : Fin g × Fin b ↪ Fin d) (i l : Fin g) (c : DPTheory.Distributed.Ball b)
  (j : Fin b), ↑(DPTheory.Distributed.Blocks.liftPoint e i c) (e (l, j)) = if i = l then ↑c j else 0
```

### `DPTheory.Distributed.Blocks.readDB` (`theorem`, L2052)

```lean
theorem DPTheory.Distributed.Blocks.readDB :
∀ {d n b g t m : ℕ} (e : Fin g × Fin b ↪ Fin d) (r : Fin g × Fin t ↪ Fin n)
  (c : Fin m → DPTheory.Distributed.Ball b) (w : Fin g → Fin m) (i : Fin g) (j : Fin b),
  DPTheory.Distributed.target (DPTheory.Distributed.Blocks.db e r c w) (e (i, j)) =
    ↑t * ↑(c (w i)) j
```

### `DPTheory.Distributed.Blocks.edit` (`theorem`, L2062)

```lean
theorem DPTheory.Distributed.Blocks.edit :
∀ {d n b g t m : ℕ} (e : Fin g × Fin b ↪ Fin d) (r : Fin g × Fin t ↪ Fin n)
  (c : Fin m → DPTheory.Distributed.Ball b) (w : Fin g → Fin m) (i : Fin g) (a : Fin m),
  DPTheory.HammingDist (DPTheory.Distributed.Blocks.db e r c (Function.update w i a))
      (DPTheory.Distributed.Blocks.db e r c w) ≤
    t
```

### `DPTheory.Distributed.Blocks.many_failures` (`theorem`, L2080)

```lean
theorem DPTheory.Distributed.Blocks.many_failures :
∀ {d n b g t m : ℕ} {Y : Type u_1} [inst : MeasurableSpace Y]
  {Q : (Fin n → DPTheory.Distributed.Ball d) → MeasureTheory.Measure Y} {ε δ : ℝ},
  DPTheory.ProbApproxDP Q DPTheory.HammingAdj ε δ →
    ∀ (e : Fin g × Fin b ↪ Fin d) (r : Fin g × Fin t ↪ Fin n)
      (c : Fin m → DPTheory.Distributed.Ball b) (E : Fin g → Fin m → Set Y),
      (∀ (i : Fin g) (a : Fin m), MeasurableSet (E i a)) →
        (∀ (i : Fin g), Pairwise fun a a' => Disjoint (E i a) (E i a')) →
          4 * Real.exp (↑t * ε) ≤ ↑m →
            (∑ j ∈ Finset.range t, Real.exp (↑j * ε)) * δ ≤ 1 / 4 →
              ∃ w, ↑g / 2 ≤ ∑ i, (Q (DPTheory.Distributed.Blocks.db e r c w)).real (E i (w i))ᶜ
```

### `DPTheory.Distributed.Blocks.direct_sum` (`theorem`, L2104)

```lean
theorem DPTheory.Distributed.Blocks.direct_sum :
∀ {d n b g t m : ℕ} {Y : Type u_1} [inst : MeasurableSpace Y]
  {Q : (Fin n → DPTheory.Distributed.Ball d) → MeasureTheory.Measure Y} {ε δ : ℝ},
  DPTheory.ProbApproxDP Q DPTheory.HammingAdj ε δ →
    ∀ (A : Y → DPTheory.Distributed.Vec d),
      Measurable A →
        g * b ≤ d →
          g * t ≤ n →
            0 < t →
              ∀ (c : Fin m → DPTheory.Distributed.Ball b),
                (∀ (a : DPTheory.Distributed.Vec b) (i j : Fin m),
                    DPTheory.Paper13.sqL2Dist b a ↑(c i) < 1 / 4096 →
                      DPTheory.Paper13.sqL2Dist b a ↑(c j) < 1 / 4096 → i = j) →
                  4 * Real.exp (↑t * ε) ≤ ↑m →
                    (∑ j ∈ Finset.range t, Real.exp (↑j * ε)) * δ ≤ 1 / 4 →
                      ∃ D,
                        ENNReal.ofReal (↑g * ↑t ^ 2 / 8192) ≤
                          ∫⁻ (y : Y),
                            ENNReal.ofReal
                              (DPTheory.Paper13.sqL2Dist d (A y)
                                (DPTheory.Distributed.target D)) ∂Q D
```

### `DPTheory.Distributed.central_blocks` (`theorem`, L2187)

```lean
theorem DPTheory.Distributed.central_blocks :
∀ {d n : ℕ} {Y : Type u_1} [inst : MeasurableSpace Y] {ε δ : ℝ}
  {Q : (Fin n → DPTheory.Distributed.Ball d) → MeasureTheory.Measure Y},
  DPTheory.ProbApproxDP Q DPTheory.HammingAdj ε δ →
    ∀ (A : Y → DPTheory.Distributed.Vec d),
      Measurable A →
        ∀ {g b t : ℕ},
          g * b ≤ d →
            g * t ≤ n →
              0 < b →
                0 < t →
                  ↑t * ε ≤ ↑b →
                    ↑t * Real.exp (↑t * ε) * δ ≤ 1 / 4 →
                      ∃ D,
                        ENNReal.ofReal (↑g * ↑t ^ 2 / 8192) ≤
                          ∫⁻ (y : Y),
                            ENNReal.ofReal
                              (DPTheory.Paper13.sqL2Dist d (A y)
                                (DPTheory.Distributed.target D)) ∂Q D
```

### `DPTheory.Distributed.multi_lower` (`theorem`, L2212)

```lean
theorem DPTheory.Distributed.multi_lower :
∀ {d n : ℕ} {Y : Type u_1} [inst : MeasurableSpace Y] {ε δ : ℝ}
  {Q : (Fin n → DPTheory.Distributed.Ball d) → MeasureTheory.Measure Y},
  160 ≤ n →
    1 ≤ d →
      d ≤ n →
        DPTheory.ProbApproxDP Q DPTheory.HammingAdj ε δ →
          ε ≤ 1 →
            δ ≤ 1 / ↑n ^ 2 →
              ∀ (A : Y → DPTheory.Distributed.Vec d),
                Measurable A →
                  ∃ D,
                    ENNReal.ofReal (↑d * min (↑d) (Real.log ↑n) / 32768) ≤
                      ∫⁻ (y : Y),
                        ENNReal.ofReal
                          (DPTheory.Paper13.sqL2Dist d (A y) (DPTheory.Distributed.target D)) ∂Q D
```

### `DPTheory.Distributed.zero_budget_lower` (`theorem`, L2258)

```lean
theorem DPTheory.Distributed.zero_budget_lower :
∀ {d n : ℕ} {Y : Type u_1} [inst : MeasurableSpace Y] {δ : ℝ}
  {Q : (Fin n → DPTheory.Distributed.Ball d) → MeasureTheory.Measure Y},
  4 ≤ n →
    1 ≤ d →
      DPTheory.ProbApproxDP Q DPTheory.HammingAdj 0 δ →
        δ ≤ 1 / ↑n ^ 2 →
          ∀ (A : Y → DPTheory.Distributed.Vec d),
            Measurable A →
              ∃ D,
                ENNReal.ofReal (↑n ^ 2 / 8192) ≤
                  ∫⁻ (y : Y),
                    ENNReal.ofReal
                      (DPTheory.Paper13.sqL2Dist d (A y) (DPTheory.Distributed.target D)) ∂Q D
```

### `DPTheory.Distributed.analyzer_reduction` (`theorem`, L2286)

```lean
theorem DPTheory.Distributed.analyzer_reduction :
∀ {d n : ℕ} {W : Type u_1} {M : Type u_2} [inst : Fintype W] [inst_1 : Fintype M]
  [inst_2 : DecidableEq M] {k : ℕ},
  1 ≤ n →
    ∀ (P : DPTheory.Paper13.ShuffleProtocol (DPTheory.Distributed.Ball d) W M n k)
      (A :
        W →
          DPTheory.Paper13.BoundedMultiset M (n * k) →
            MeasureTheory.Measure (DPTheory.Distributed.Vec d))
      [∀ (w : W) (h : DPTheory.Paper13.BoundedMultiset M (n * k)),
          MeasureTheory.IsProbabilityMeasure (A w h)]
      {ε δ : ℝ},
      P.IsShuffleDP ε δ →
        ∃ Q,
          DPTheory.ProbApproxDP Q DPTheory.HammingAdj ε δ ∧
            ∀ (D : Fin n → DPTheory.Distributed.Ball d),
              ∫⁻ (y : DPTheory.Distributed.Vec d),
                  ENNReal.ofReal
                    (DPTheory.Paper13.sqL2Dist d (fun j => ↑n * y j)
                      (DPTheory.Distributed.target D)) ∂Q D =
                DPTheory.Distributed.cappedRisk P A D
```

### `DPTheory.Distributed.capped_lower` (`theorem`, L2322)

```lean
theorem DPTheory.Distributed.capped_lower :
∀ {d n : ℕ} {W : Type u_1} {M : Type u_2} [inst : Fintype W] [inst_1 : Fintype M]
  [inst_2 : DecidableEq M] {k : ℕ},
  160 ≤ n →
    1 ≤ d →
      d ≤ n →
        ∀ (P : DPTheory.Paper13.ShuffleProtocol (DPTheory.Distributed.Ball d) W M n k)
          (A :
            W →
              DPTheory.Paper13.BoundedMultiset M (n * k) →
                MeasureTheory.Measure (DPTheory.Distributed.Vec d))
          [∀ (w : W) (h : DPTheory.Paper13.BoundedMultiset M (n * k)),
              MeasureTheory.IsProbabilityMeasure (A w h)]
          {ε δ : ℝ},
          P.IsShuffleDP ε δ →
            ε ≤ 1 →
              δ ≤ 1 / ↑n ^ 2 →
                ∃ D,
                  ENNReal.ofReal (↑d * min (↑d) (Real.log ↑n) / 32768) ≤
                    DPTheory.Distributed.cappedRisk P A D
```

### `DPTheory.Distributed.target_sq` (`theorem`, L2333)

```lean
theorem DPTheory.Distributed.target_sq :
∀ {d n : ℕ} (D : Fin n → DPTheory.Distributed.Ball d),
  ∑ j, DPTheory.Distributed.target D j ^ 2 ≤ ↑n ^ 2
```

### `DPTheory.Distributed.single_saturation_upper` (`theorem`, L2345)

```lean
theorem DPTheory.Distributed.single_saturation_upper :
∀ {n : ℕ},
  1 ≤ n →
    ∀ (d : ℕ) {ε δ : ℝ},
      0 ≤ ε →
        0 ≤ δ →
          (DPTheory.Paper13.constShuffleProtocol (DPTheory.Distributed.Ball d) n 1).IsShuffleDP ε
              δ ∧
            ∀ (D : Fin n → DPTheory.Distributed.Ball d),
              DPTheory.Distributed.singleRisk
                  (DPTheory.Paper13.constShuffleProtocol (DPTheory.Distributed.Ball d) n 1)
                  (fun x x_1 => MeasureTheory.Measure.dirac 0) D ≤
                ENNReal.ofReal (↑n ^ 2)
```

### `DPTheory.Distributed.single_zero_budget` (`theorem`, L2363)

```lean
theorem DPTheory.Distributed.single_zero_budget :
∀ {d n : ℕ} {W : Type u_1} {M : Type u_2} [inst : Fintype W] [inst_1 : Fintype M]
  [inst_2 : DecidableEq M],
  4 ≤ n →
    1 ≤ d →
      ∀ (P : DPTheory.Paper13.ShuffleProtocol (DPTheory.Distributed.Ball d) W M n 1)
        (A :
          W →
            DPTheory.Paper13.BoundedMultiset M (n * 1) →
              MeasureTheory.Measure (DPTheory.Distributed.Vec d))
        [∀ (w : W) (h : DPTheory.Paper13.BoundedMultiset M (n * 1)),
            MeasureTheory.IsProbabilityMeasure (A w h)]
        {δ : ℝ},
        P.IsShuffleDP 0 δ →
          δ ≤ 1 / ↑n ^ 2 →
            ∃ D, ENNReal.ofReal (↑n ^ 2 / 8192) ≤ DPTheory.Distributed.singleRisk P A D
```

### `DPTheory.Distributed.blackboard_through_266` (`theorem`, L2375)

```lean
theorem DPTheory.Distributed.blackboard_through_266 :
∀ {n k d L : ℕ} {𝒰 : Type u_1} {ℛ : Type u_2} {𝒵 : Type u_3} [inst : MeasurableSpace 𝒰]
  (μ_U : MeasureTheory.Measure 𝒰) [MeasureTheory.IsProbabilityMeasure μ_U]
  [inst_2 : MeasurableSpace ℛ] [inst_3 : MeasurableSpace 𝒵] [StandardBorelSpace 𝒵] [Nonempty 𝒵],
  2 ≤ L →
    4 * L ≤ d →
      1 ≤ k →
        k ≤ L →
          k ≤ 266 →
            ∀
              (prot :
                𝒰 →
                  DPTheory.Paper14.BlackboardProtocol n k (DPTheory.Paper14.StaircaseSample d) ℛ 𝒵)
              {ε : ℝ},
              0 < ε →
                (∀ (u : 𝒰), (prot u).IsPureLDP ε) →
                  ∀ (est : 𝒰 → (Fin k → Fin n → 𝒵) → (Fin d → Bool) → ℝ),
                    (∀ (u : 𝒰) (j : Fin L ↪ Fin d),
                        MeasurableSet
                          {z | DPTheory.Paper14.excessSqRisk (est u z) j < 1 / (8 * ↑L ^ 2)}) →
                      (∀ (j : Fin L ↪ Fin d),
                          MeasureTheory.AEStronglyMeasurable
                            (fun u =>
                              (((prot u).transcriptLaw (DPTheory.Paper14.truncProb j L))
                                  {z |
                                    DPTheory.Paper14.excessSqRisk (est u z) j <
                                      1 / (8 * ↑L ^ 2)}).toReal)
                            μ_U) →
                        (∀ (j : Fin L ↪ Fin d),
                            2 / 3 ≤
                              ∫ (u : 𝒰),
                                (((prot u).transcriptLaw (DPTheory.Paper14.truncProb j L))
                                    {z |
                                      DPTheory.Paper14.excessSqRisk (est u z) j <
                                        1 / (8 * ↑L ^ 2)}).toReal ∂μ_U) →
                          ↑L ^ 2 / (1600 * Real.sinh (ε / 2) ^ 2) *
                              ↑((d - DPTheory.Paper14.progTrunc L k (k - 1)).choose
                                  (DPTheory.Paper14.ceilDiv L k)) ≤
                            ↑n
```

### `DPTheory.Distributed.hellinger_split` (`theorem`, L2419)

```lean
theorem DPTheory.Distributed.hellinger_split :
∀ {u v a b : ℝ},
  1 / 2 ≤ u →
    1 / 2 ≤ v →
      u - v = a + b →
        (√u - √v) ^ 2 ≤ min (|a| + |b|) ((a + b) ^ 2 / 2) ∧
          min (|a| + |b|) ((a + b) ^ 2 / 2) ≤ a ^ 2 + 2 * |b|
```

### `DPTheory.Distributed.Regression.isotropic` (`theorem`, L2460)

```lean
theorem DPTheory.Distributed.Regression.isotropic :
∀ {d : ℕ} (a : DPTheory.Distributed.Vec d),
  ∫ (z : DPTheory.Distributed.Vec d), (∑ i, a i * z i) ^ 2 ∂DPTheory.Distributed.noise d 1 =
    ∑ i, a i ^ 2
```

### `DPTheory.Distributed.Regression.risk_formula` (`theorem`, L2488)

```lean
theorem DPTheory.Distributed.Regression.risk_formula :
∀ {d : ℕ} (θ : DPTheory.Distributed.Vec d) (σ : ℝ) (w : DPTheory.Distributed.Vec d),
  DPTheory.Distributed.Regression.risk θ σ w = (σ ^ 2 + DPTheory.Paper13.sqL2Dist d w θ) / 2
```

### `DPTheory.Distributed.Regression.excess` (`theorem`, L2502)

```lean
theorem DPTheory.Distributed.Regression.excess :
∀ {d : ℕ} (θ : DPTheory.Distributed.Vec d) (σ : ℝ) (w : DPTheory.Distributed.Vec d),
  DPTheory.Distributed.Regression.risk θ σ w - DPTheory.Distributed.Regression.risk θ σ θ =
    DPTheory.Paper13.sqL2Dist d w θ / 2
```

### `DPTheory.Distributed.Regression.weight_norm` (`theorem`, L2513)

```lean
theorem DPTheory.Distributed.Regression.weight_norm :
∀ {d L : ℕ} (ρ : ℝ) (j : Fin L ↪ Fin d),
  ∑ i, DPTheory.Distributed.Regression.weight ρ j i ^ 2 = ∑ a, (ρ ^ 2) ^ ↑a
```

### `DPTheory.Distributed.Regression.weight_bound` (`theorem`, L2525)

```lean
theorem DPTheory.Distributed.Regression.weight_bound :
∀ {d L : ℕ} {ρ : ℝ},
  |ρ| ≤ 1 / 4 →
    ∀ (j : Fin L ↪ Fin d), ∑ i, DPTheory.Distributed.Regression.weight ρ j i ^ 2 ≤ 16 / 15
```

### `DPTheory.Distributed.Regression.last_separation` (`theorem`, L2533)

```lean
theorem DPTheory.Distributed.Regression.last_separation :
∀ {d L : ℕ} {j j' : Fin (L + 1) ↪ Fin d},
  (∀ (a : Fin L), j a.castSucc = j' a.castSucc) →
    j (Fin.last L) ≠ j' (Fin.last L) →
      ∀ (ρ σ : ℝ) (w : DPTheory.Distributed.Vec d),
        ¬(DPTheory.Distributed.Regression.risk (DPTheory.Distributed.Regression.weight ρ j) σ w -
                DPTheory.Distributed.Regression.risk (DPTheory.Distributed.Regression.weight ρ j) σ
                  (DPTheory.Distributed.Regression.weight ρ j) <
              (ρ ^ L) ^ 2 / 4 ∧
            DPTheory.Distributed.Regression.risk (DPTheory.Distributed.Regression.weight ρ j') σ w -
                DPTheory.Distributed.Regression.risk (DPTheory.Distributed.Regression.weight ρ j') σ
                  (DPTheory.Distributed.Regression.weight ρ j') <
              (ρ ^ L) ^ 2 / 4)
```

### `DPTheory.Distributed.Regression.huber_dual` (`theorem`, L2574)

```lean
theorem DPTheory.Distributed.Regression.huber_dual :
∀ (u p : ℝ), |p| ≤ 1 → p * u - 2 * p ^ 2 ≤ DPTheory.Distributed.Regression.huber u
```

### `DPTheory.Distributed.Regression.huber_attained` (`theorem`, L2582)

```lean
theorem DPTheory.Distributed.Regression.huber_attained :
∀ (u : ℝ), ∃ p, |p| ≤ 1 ∧ DPTheory.Distributed.Regression.huber u = p * u - 2 * p ^ 2
```

### `DPTheory.Distributed.Regression.huber_diff` (`theorem`, L2593)

```lean
theorem DPTheory.Distributed.Regression.huber_diff :
∀ (u v : ℝ),
  DPTheory.Distributed.Regression.huber u - DPTheory.Distributed.Regression.huber v ≤ |u - v|
```

### `DPTheory.Distributed.Regression.weighted_geometry` (`theorem`, L2604)

```lean
theorem DPTheory.Distributed.Regression.weighted_geometry :
∀ {d : ℕ} (x : DPTheory.Distributed.Packing.E d) (y : ℝ),
  ConvexOn ℝ Set.univ (DPTheory.Distributed.Regression.weighted x y) ∧
    LipschitzWith 1 (DPTheory.Distributed.Regression.weighted x y)
```

### `DPTheory.Distributed.Regression.huber_even` (`theorem`, L2646)

```lean
theorem DPTheory.Distributed.Regression.huber_even :
∀ (u : ℝ), DPTheory.Distributed.Regression.huber (-u) = DPTheory.Distributed.Regression.huber u
```

### `DPTheory.Distributed.Regression.sym_nonneg` (`theorem`, L2648)

```lean
theorem DPTheory.Distributed.Regression.sym_nonneg :
∀ (u v : ℝ),
  0 ≤
    DPTheory.Distributed.Regression.huber (u + v) + DPTheory.Distributed.Regression.huber (u - v) -
      2 * DPTheory.Distributed.Regression.huber v
```

### `DPTheory.Distributed.Regression.sym_bound` (`theorem`, L2652)

```lean
theorem DPTheory.Distributed.Regression.sym_bound :
∀ {v t : ℝ},
  |v| ≤ 1 →
    0 ≤ t →
      t ≤ 2 →
        ∀ (z : ℝ),
          t ^ 2 / 2 * (1 - Real.cos z) ≤
            DPTheory.Distributed.Regression.huber (2 * t * z + v) +
                DPTheory.Distributed.Regression.huber (2 * t * z - v) -
              2 * DPTheory.Distributed.Regression.huber v
```

### `DPTheory.Distributed.Regression.normal_cos` (`theorem`, L2684)

```lean
theorem DPTheory.Distributed.Regression.normal_cos :
∀ {d : ℕ} (u : DPTheory.Distributed.Packing.E d),
  ‖u‖ = 1 →
    ∫ (x : DPTheory.Distributed.Packing.E d),
        Real.cos (inner ℝ x u) ∂ProbabilityTheory.stdGaussian (DPTheory.Distributed.Packing.E d) ≤
      2 / 3
```

### `DPTheory.Distributed.Regression.scalar_square` (`theorem`, L2698)

```lean
theorem DPTheory.Distributed.Regression.scalar_square :
MeasureTheory.Integrable (fun x => x ^ 2) (ProbabilityTheory.gaussianReal 0 1) ∧
  ∫ (x : ℝ), x ^ 2 ∂ProbabilityTheory.gaussianReal 0 1 = 1
```

### `DPTheory.Distributed.Regression.design_square` (`theorem`, L2705)

```lean
theorem DPTheory.Distributed.Regression.design_square :
∀ (d : ℕ),
  MeasureTheory.Integrable (fun x => ‖x‖ ^ 2)
      (ProbabilityTheory.stdGaussian (DPTheory.Distributed.Packing.E d)) ∧
    ∫ (x : DPTheory.Distributed.Packing.E d),
        ‖x‖ ^ 2 ∂ProbabilityTheory.stdGaussian (DPTheory.Distributed.Packing.E d) =
      ↑d
```

### `DPTheory.Distributed.Regression.instIsProbabilityMeasureProdERealJoint` (`theorem`, L2728)

```lean
theorem DPTheory.Distributed.Regression.instIsProbabilityMeasureProdERealJoint :
∀ (d : ℕ), MeasureTheory.IsProbabilityMeasure (DPTheory.Distributed.Regression.joint d)
```

### `DPTheory.Distributed.Regression.cost_meas` (`theorem`, L2736)

```lean
theorem DPTheory.Distributed.Regression.cost_meas :
∀ {d : ℕ} (θ : DPTheory.Distributed.Packing.E d) (σ : ℝ) (w : DPTheory.Distributed.Packing.E d),
  Measurable (DPTheory.Distributed.Regression.cost θ σ w)
```

### `DPTheory.Distributed.Regression.cost_int` (`theorem`, L2742)

```lean
theorem DPTheory.Distributed.Regression.cost_int :
∀ {d : ℕ},
  1 ≤ d →
    ∀ (θ : DPTheory.Distributed.Packing.E d) (σ : ℝ) (w : DPTheory.Distributed.Packing.E d),
      MeasureTheory.Integrable (DPTheory.Distributed.Regression.cost θ σ w)
        (DPTheory.Distributed.Regression.joint d)
```

### `DPTheory.Distributed.Regression.reflect` (`theorem`, L2768)

```lean
theorem DPTheory.Distributed.Regression.reflect :
∀ (d : ℕ),
  MeasureTheory.MeasurePreserving DPTheory.Distributed.Regression.flip
    (DPTheory.Distributed.Regression.joint d) (DPTheory.Distributed.Regression.joint d)
```

### `DPTheory.Distributed.Regression.test_mean` (`theorem`, L2778)

```lean
theorem DPTheory.Distributed.Regression.test_mean :
∀ {d : ℕ},
  1 ≤ d →
    ∀ (u : DPTheory.Distributed.Packing.E d),
      ‖u‖ = 1 →
        MeasureTheory.Integrable (DPTheory.Distributed.Regression.testFn u)
            (DPTheory.Distributed.Regression.joint d) ∧
          1 / 12 ≤
            ∫ (s : DPTheory.Distributed.Packing.E d × ℝ),
              DPTheory.Distributed.Regression.testFn u s ∂DPTheory.Distributed.Regression.joint d
```

### `DPTheory.Distributed.Regression.cost_bound` (`theorem`, L2797)

```lean
theorem DPTheory.Distributed.Regression.cost_bound :
∀ {d : ℕ},
  1 ≤ d →
    ∀ (θ w u : DPTheory.Distributed.Packing.E d) {σ t : ℝ},
      |σ| ≤ 1 / 4 →
        0 ≤ t →
          t ≤ 2 →
            w - (1 / 2) • θ = t • u →
              ∀ (s : DPTheory.Distributed.Packing.E d × ℝ),
                t ^ 2 / (16 * √↑d) * DPTheory.Distributed.Regression.testFn u s ≤
                  DPTheory.Distributed.Regression.cost θ σ w s +
                      DPTheory.Distributed.Regression.cost θ σ w
                        (DPTheory.Distributed.Regression.flip s) -
                    2 * DPTheory.Distributed.Regression.cost θ σ ((1 / 2) • θ) s
```

### `DPTheory.Distributed.Regression.weighted_growth` (`theorem`, L2848)

```lean
theorem DPTheory.Distributed.Regression.weighted_growth :
∀ {d : ℕ},
  1 ≤ d →
    ∀ (θ w : DPTheory.Distributed.Packing.E d) {σ : ℝ},
      |σ| ≤ 1 / 4 →
        ‖w - (1 / 2) • θ‖ ≤ 2 →
          ‖w - (1 / 2) • θ‖ ^ 2 / (384 * √↑d) ≤
            DPTheory.Distributed.Regression.population θ σ w -
              DPTheory.Distributed.Regression.population θ σ ((1 / 2) • θ)
```

### `DPTheory.Distributed.Regression.sparse_growth` (`theorem`, L2889)

```lean
theorem DPTheory.Distributed.Regression.sparse_growth :
∀ {d L : ℕ},
  1 ≤ d →
    ∀ (j : Fin L ↪ Fin d) {ρ σ : ℝ},
      |ρ| ≤ 1 / 4 →
        |σ| ≤ 1 / 4 →
          ∀ (w : DPTheory.Distributed.Packing.E d),
            ‖w‖ ≤ 1 →
              have θ := DPTheory.Distributed.Regression.sparse ρ j;
              have v := (1 / 2) • θ;
              ‖v‖ ≤ 1 ∧
                ‖w - v‖ ^ 2 / (384 * √↑d) ≤
                  DPTheory.Distributed.Regression.population θ σ w -
                    DPTheory.Distributed.Regression.population θ σ v
```

### `DPTheory.Distributed.Regression.transfer` (`theorem`, L2907)

```lean
theorem DPTheory.Distributed.Regression.transfer :
∀ {d L : ℕ},
  1 ≤ d →
    ∀ (j : Fin (L + 1) ↪ Fin d) {ρ σ : ℝ},
      |ρ| ≤ 1 / 4 →
        |σ| ≤ 1 / 4 →
          ∀ (w : DPTheory.Distributed.Packing.E d),
            ‖w‖ ≤ 1 →
              DPTheory.Distributed.Regression.population
                      (DPTheory.Distributed.Regression.sparse ρ j) σ w -
                    DPTheory.Distributed.Regression.population
                      (DPTheory.Distributed.Regression.sparse ρ j) σ
                      ((1 / 2) • DPTheory.Distributed.Regression.sparse ρ j) <
                  (ρ ^ L) ^ 2 / (4000 * √↑d) →
                (DPTheory.Distributed.Regression.risk (DPTheory.Distributed.Regression.weight ρ j) σ
                      fun i => 2 * w.ofLp i) -
                    DPTheory.Distributed.Regression.risk
                      (DPTheory.Distributed.Regression.weight ρ j) σ
                      (DPTheory.Distributed.Regression.weight ρ j) <
                  (ρ ^ L) ^ 2 / 4
```

### `DPTheory.Distributed.Regression.weighted_separation` (`theorem`, L2928)

```lean
theorem DPTheory.Distributed.Regression.weighted_separation :
∀ {d L : ℕ},
  1 ≤ d →
    ∀ {j j' : Fin (L + 1) ↪ Fin d},
      (∀ (a : Fin L), j a.castSucc = j' a.castSucc) →
        j (Fin.last L) ≠ j' (Fin.last L) →
          ∀ {ρ σ : ℝ},
            |ρ| ≤ 1 / 4 →
              |σ| ≤ 1 / 4 →
                ∀ (w : DPTheory.Distributed.Packing.E d),
                  ‖w‖ ≤ 1 →
                    ¬(DPTheory.Distributed.Regression.population
                              (DPTheory.Distributed.Regression.sparse ρ j) σ w -
                            DPTheory.Distributed.Regression.population
                              (DPTheory.Distributed.Regression.sparse ρ j) σ
                              ((1 / 2) • DPTheory.Distributed.Regression.sparse ρ j) <
                          (ρ ^ L) ^ 2 / (4000 * √↑d) ∧
                        DPTheory.Distributed.Regression.population
                              (DPTheory.Distributed.Regression.sparse ρ j') σ w -
                            DPTheory.Distributed.Regression.population
                              (DPTheory.Distributed.Regression.sparse ρ j') σ
                              ((1 / 2) • DPTheory.Distributed.Regression.sparse ρ j') <
                          (ρ ^ L) ^ 2 / (4000 * √↑d))
```

### `DPTheory.Distributed.central_packing` (`theorem`, L3016)

```lean
theorem DPTheory.Distributed.central_packing :
∀ {d n : ℕ} {Y : Type u_1} [inst : MeasurableSpace Y]
  {Q : (Fin n → DPTheory.Distributed.Ball d) → MeasureTheory.Measure Y} {ε δ : ℝ},
  160 ≤ n →
    1 ≤ d →
      DPTheory.ProbApproxDP Q DPTheory.HammingAdj ε δ →
        0 < ε →
          ε ≤ 1 →
            δ = 0 ∨ δ ≤ 1 / ↑n ^ 2 ∧ ↑d ≤ Real.log ↑n →
              ∀ (A : Y → DPTheory.Distributed.Vec d),
                Measurable A →
                  ∃ D,
                    ENNReal.ofReal (min (↑n) (↑d / ε) ^ 2 / 131072) ≤
                      ∫⁻ (y : Y),
                        ENNReal.ofReal
                          (DPTheory.Paper13.sqL2Dist d (A y) (DPTheory.Distributed.target D)) ∂Q D
```

### `DPTheory.Distributed.two_vs_three_blackboard` (`theorem`, L3086)

```lean
theorem DPTheory.Distributed.two_vs_three_blackboard :
∀ {n : ℕ} {𝒰 : Type u_1} {ℛ : Type u_2} {𝒵 : Type u_3} [inst : MeasurableSpace 𝒰]
  (μ_U : MeasureTheory.Measure 𝒰) [MeasureTheory.IsProbabilityMeasure μ_U]
  [inst_2 : MeasurableSpace ℛ] [inst_3 : MeasurableSpace 𝒵] [StandardBorelSpace 𝒵] [Nonempty 𝒵]
  (prot :
    𝒰 → DPTheory.Paper14.BlackboardProtocol n 2 (DPTheory.Paper14.StaircaseSample 1073741824) ℛ 𝒵),
  (∀ (u : 𝒰), (prot u).IsPureLDP (Real.log 2)) →
    ∀ (est : 𝒰 → (Fin 2 → Fin n → 𝒵) → (Fin 1073741824 → Bool) → ℝ),
      (∀ (u : 𝒰) (j : Fin 3 ↪ Fin 1073741824),
          MeasurableSet {z | DPTheory.Paper14.excessSqRisk (est u z) j < 1 / (8 * 3 ^ 2)}) →
        (∀ (j : Fin 3 ↪ Fin 1073741824),
            MeasureTheory.AEStronglyMeasurable
              (fun u =>
                (((prot u).transcriptLaw (DPTheory.Paper14.truncProb j 3))
                    {z | DPTheory.Paper14.excessSqRisk (est u z) j < 1 / (8 * 3 ^ 2)}).toReal)
              μ_U) →
          (∀ (j : Fin 3 ↪ Fin 1073741824),
              2 / 3 ≤
                ∫ (u : 𝒰),
                  (((prot u).transcriptLaw (DPTheory.Paper14.truncProb j 3))
                      {z |
                        DPTheory.Paper14.excessSqRisk (est u z) j < 1 / (8 * 3 ^ 2)}).toReal ∂μ_U) →
            3 * 1073741824 * 131072 < n
```

### `DPTheory.Distributed.multi_two_sided` (`theorem`, L3121)

```lean
theorem DPTheory.Distributed.multi_two_sided :
∀ {d n : ℕ},
  160 ≤ n →
    Real.log ↑n ≤ ↑d →
      d ≤ n →
        ∀ {ε p : ℝ},
          0 < ε →
            ε ≤ 1 →
              2 ≤ p →
                have δ := ↑n ^ (-p);
                (∃ B v,
                    DPTheory.ProbApproxDP (DPTheory.Distributed.law B v) DPTheory.HammingAdj ε δ ∧
                      ∀ (X : Fin n → DPTheory.Distributed.Ball d),
                        DPTheory.Distributed.sumRisk B v X ≤
                          ENNReal.ofReal (↑d * (264 + 256 * p) * Real.log ↑n / ε ^ 2)) ∧
                  ∀ {Y : Type u_1} [inst : MeasurableSpace Y]
                    (Q : (Fin n → DPTheory.Distributed.Ball d) → MeasureTheory.Measure Y),
                    DPTheory.ProbApproxDP Q DPTheory.HammingAdj ε δ →
                      ∀ (A : Y → DPTheory.Distributed.Vec d),
                        Measurable A →
                          ∃ D,
                            ENNReal.ofReal (↑d * Real.log ↑n / 32768) ≤
                              ∫⁻ (y : Y),
                                ENNReal.ofReal
                                  (DPTheory.Paper13.sqL2Dist d (A y)
                                    (DPTheory.Distributed.target D)) ∂Q D
```

### `DPTheory.Distributed.Regression.bias_bound` (`theorem`, L3175)

```lean
theorem DPTheory.Distributed.Regression.bias_bound :
∀ (β : DPTheory.Distributed.Regression.Bias) (x : ℝ), |↑β * Real.cos x| ≤ ↑β
```

### `DPTheory.Distributed.Regression.cosine_private` (`theorem`, L3184)

```lean
theorem DPTheory.Distributed.Regression.cosine_private :
∀ {d L : ℕ} (β : DPTheory.Distributed.Regression.Bias) (ρ : ℝ) (t : ℕ) (g : Fin L ↪ Fin d)
  (i : Fin d),
  DPTheory.ProbPureDP
    (fun s =>
      (DPTheory.Distributed.Regression.cosineBit β
          (DPTheory.Distributed.Regression.phase ρ t g i s)).toMeasure)
    (fun x x_1 => True) (Real.log (1 + ↑β))
```

### `DPTheory.Distributed.Regression.cosine_mean` (`theorem`, L3207)

```lean
theorem DPTheory.Distributed.Regression.cosine_mean :
∀ {d : ℕ} (v : DPTheory.Distributed.Vec d),
  ∫ (z : DPTheory.Distributed.Vec d), Real.cos (∑ i, v i * z i) ∂DPTheory.Distributed.noise d 1 =
    Real.exp ((-∑ i, v i ^ 2) / 2)
```

### `DPTheory.Distributed.Regression.phase_eq` (`theorem`, L3233)

```lean
theorem DPTheory.Distributed.Regression.phase_eq :
∀ {d L t : ℕ} {ρ : ℝ},
  0 < ρ →
    t < L →
      ∀ {g j : Fin L ↪ Fin d},
        DPTheory.Distributed.Regression.agree t g j →
          ∀ (i : Fin d) (z : DPTheory.Distributed.Vec (d + 1)),
            DPTheory.Distributed.Regression.phase ρ t g i
                (DPTheory.Distributed.Regression.draw ρ j z) =
              ∑ k, DPTheory.Distributed.Regression.coef ρ t j i k * z k
```

### `DPTheory.Distributed.Regression.formula` (`theorem`, L3266)

```lean
theorem DPTheory.Distributed.Regression.formula :
∀ {d L t : ℕ} (β : DPTheory.Distributed.Regression.Bias) {ρ : ℝ},
  0 < ρ →
    t < L →
      ∀ {g j : Fin L ↪ Fin d},
        DPTheory.Distributed.Regression.agree t g j →
          ∀ (i : Fin d),
            DPTheory.Distributed.Regression.mixed β ρ t g j i =
              1 / 2 +
                ↑β *
                    Real.exp
                      (DPTheory.Distributed.Regression.offset L t ρ +
                        DPTheory.Distributed.Regression.residual ρ t j i) /
                  6
```

### `DPTheory.Distributed.Regression.offset_bound` (`theorem`, L3295)

```lean
theorem DPTheory.Distributed.Regression.offset_bound :
∀ {L t : ℕ} {ρ : ℝ}, 0 < ρ → ρ ≤ 1 / 4 → t < L → -2 ≤ DPTheory.Distributed.Regression.offset L t ρ
```

### `DPTheory.Distributed.Regression.distinguish` (`theorem`, L3329)

```lean
theorem DPTheory.Distributed.Regression.distinguish :
∀ {d L q t : ℕ} (β : DPTheory.Distributed.Regression.Bias) {ρ : ℝ},
  0 < ρ →
    ρ ≤ 1 / 4 →
      ∀ {g j j' : Fin L ↪ Fin d},
        DPTheory.Distributed.Regression.agree t g j →
          DPTheory.Distributed.Regression.agree t g j' →
            (∀ (i : Fin d),
                DPTheory.Distributed.Regression.mixed β ρ t g j i -
                    DPTheory.Distributed.Regression.mixed β ρ t g j' i ≤
                  2 * DPTheory.Distributed.Regression.rad β ρ q) →
              DPTheory.Distributed.Regression.agree (t + q) j j'
```

### `DPTheory.Distributed.Regression.mixed_range` (`theorem`, L3388)

```lean
theorem DPTheory.Distributed.Regression.mixed_range :
∀ {d L : ℕ} (β : DPTheory.Distributed.Regression.Bias) (ρ : ℝ) (t : ℕ) (g j : Fin L ↪ Fin d)
  (i : Fin d),
  0 ≤ DPTheory.Distributed.Regression.mixed β ρ t g j i ∧
    DPTheory.Distributed.Regression.mixed β ρ t g j i ≤ 1
```

### `DPTheory.Distributed.Regression.advance` (`theorem`, L3415)

```lean
theorem DPTheory.Distributed.Regression.advance :
∀ {d L m q t : ℕ} (β : DPTheory.Distributed.Regression.Bias) {ρ : ℝ},
  0 < ρ →
    ρ ≤ 1 / 4 →
      0 < m →
        ∀ {g j : Fin L ↪ Fin d} {x : DPTheory.Distributed.Batch d m},
          DPTheory.Distributed.Regression.fits β ρ t q g j x →
            DPTheory.Distributed.Regression.agree (t + q)
              (DPTheory.Distributed.Regression.estimate β ρ t q g x) j
```

### `DPTheory.Distributed.Regression.concentration` (`theorem`, L3428)

```lean
theorem DPTheory.Distributed.Regression.concentration :
∀ {d L : ℕ} (β : DPTheory.Distributed.Regression.Bias) {ρ : ℝ},
  0 < ρ →
    ∀ (t q m : ℕ) (g j : Fin L ↪ Fin d) (i : Fin d),
      (DPTheory.Paper13.pmfPi fun x =>
                DPTheory.Distributed.Regression.report β ρ t g j i).toMeasure.real
          {x |
            ¬|DPTheory.Distributed.tally x -
                    ↑m * DPTheory.Distributed.Regression.mixed β ρ t g j i| ≤
                ↑m * DPTheory.Distributed.Regression.rad β ρ q} ≤
        DPTheory.Distributed.Regression.tail β ρ q m
```

### `DPTheory.Distributed.Regression.batch_miss` (`theorem`, L3452)

```lean
theorem DPTheory.Distributed.Regression.batch_miss :
∀ {d L m t : ℕ} (β : DPTheory.Distributed.Regression.Bias) {ρ : ℝ},
  0 < ρ →
    ρ ≤ 1 / 4 →
      0 < m →
        ∀ {g j : Fin L ↪ Fin d},
          DPTheory.Distributed.Regression.agree t g j →
            ∀ (q : ℕ),
              (DPTheory.Distributed.Regression.batch β ρ t m g j).toMeasure.real
                  {x |
                    ¬DPTheory.Distributed.Regression.agree (t + q)
                        (DPTheory.Distributed.Regression.estimate β ρ t q g x) j} ≤
                ↑d * DPTheory.Distributed.Regression.tail β ρ q m
```

### `DPTheory.Distributed.Regression.run_error` (`theorem`, L3481)

```lean
theorem DPTheory.Distributed.Regression.run_error :
∀ {d L m : ℕ} (β : DPTheory.Distributed.Regression.Bias) {ρ : ℝ},
  0 < ρ →
    ρ ≤ 1 / 4 →
      0 < m →
        ∀ (q : ℕ) (g₀ j : Fin L ↪ Fin d) (k : ℕ),
          (DPTheory.Distributed.Regression.run β ρ q m g₀ j k).toMeasure.real
              {g | ¬DPTheory.Distributed.Regression.agree (k * q) g j} ≤
            ↑k * (↑d * DPTheory.Distributed.Regression.tail β ρ q m)
```

### `DPTheory.Distributed.Regression.gaussian_upper` (`theorem`, L3505)

```lean
theorem DPTheory.Distributed.Regression.gaussian_upper :
∀ {d L m : ℕ} (β : DPTheory.Distributed.Regression.Bias) {ρ : ℝ},
  0 < ρ →
    ρ ≤ 1 / 4 →
      ∀ {k : ℕ},
        1 ≤ k →
          1 ≤ d →
            DPTheory.Distributed.Regression.groupSize β ρ L k d ≤ m →
              ∀ (g₀ : Fin L ↪ Fin d),
                (∀ (t : ℕ) (g : Fin L ↪ Fin d) (i : Fin d),
                    DPTheory.ProbPureDP
                      (fun s =>
                        (DPTheory.Distributed.Regression.cosineBit β
                            (DPTheory.Distributed.Regression.phase ρ t g i s)).toMeasure)
                      (fun x x_1 => True) (Real.log (1 + ↑β))) ∧
                  ∀ (j : Fin L ↪ Fin d),
                    2 / 3 ≤
                      (DPTheory.Distributed.Regression.run β ρ (DPTheory.Paper14.ceilDiv L k) m g₀ j
                              k).toMeasure.real
                        {j}
```

### `DPTheory.Distributed.Regression.private_recovery` (`theorem`, L3561)

```lean
theorem DPTheory.Distributed.Regression.private_recovery :
∀ {d L m : ℕ} {ρ ε : ℝ} (he : 0 < ε),
  0 < ρ →
    ρ ≤ 1 / 4 →
      ∀ {k : ℕ},
        1 ≤ k →
          1 ≤ d →
            DPTheory.Distributed.Regression.groupSize
                  (DPTheory.Distributed.Regression.privacyBias he) ρ L k d ≤
                m →
              ∀ (g₀ : Fin L ↪ Fin d),
                (∀ (t : ℕ) (g : Fin L ↪ Fin d) (i : Fin d),
                    DPTheory.ProbPureDP
                      (fun s =>
                        (DPTheory.Distributed.Regression.cosineBit
                            (DPTheory.Distributed.Regression.privacyBias he)
                            (DPTheory.Distributed.Regression.phase ρ t g i s)).toMeasure)
                      (fun x x_1 => True) ε) ∧
                  ∀ (j : Fin L ↪ Fin d),
                    2 / 3 ≤
                      (DPTheory.Distributed.Regression.run
                              (DPTheory.Distributed.Regression.privacyBias he) ρ
                              (DPTheory.Paper14.ceilDiv L k) m g₀ j k).toMeasure.real
                        {j}
```

### `DPTheory.Distributed.Regression.report_marginal` (`theorem`, L3606)

```lean
theorem DPTheory.Distributed.Regression.report_marginal :
∀ {d L : ℕ} (β : DPTheory.Distributed.Regression.Bias) (ρ : ℝ) (t : ℕ) (g j : Fin L ↪ Fin d)
  (i : Fin d) (b : Bool),
  DPTheory.Paper13.pmfReal (DPTheory.Distributed.Regression.report β ρ t g j i) b =
    ∫ (z : DPTheory.Distributed.Vec (d + 1)),
      DPTheory.Paper13.pmfReal
        (DPTheory.Distributed.Regression.cosineBit β
          (DPTheory.Distributed.Regression.phase ρ t g i
            (DPTheory.Distributed.Regression.draw ρ j z)))
        b ∂DPTheory.Distributed.noise (d + 1) 1
```

### `DPTheory.Distributed.Regression.joint_upper` (`theorem`, L3628)

```lean
theorem DPTheory.Distributed.Regression.joint_upper :
∀ {d L m : ℕ} {ρ ε : ℝ} (he : 0 < ε),
  0 < ρ →
    ρ ≤ 1 / 4 →
      ∀ {k : ℕ},
        1 ≤ k →
          1 ≤ d →
            DPTheory.Distributed.Regression.groupSize
                  (DPTheory.Distributed.Regression.privacyBias he) ρ L k d ≤
                m →
              ∀ (g₀ j : Fin L ↪ Fin d),
                have σ := ρ ^ (L - 1);
                have v := fun a => (1 / 2) • DPTheory.Distributed.Regression.sparse ρ a;
                2 / 3 ≤
                  (DPTheory.Distributed.Regression.run
                          (DPTheory.Distributed.Regression.privacyBias he) ρ
                          (DPTheory.Paper14.ceilDiv L k) m g₀ j k).toMeasure.real
                    {a |
                      ‖v a‖ ≤ 1 ∧
                        DPTheory.Distributed.Regression.risk
                                (DPTheory.Distributed.Regression.weight ρ j) σ
                                (DPTheory.Distributed.Regression.weight ρ a) -
                              DPTheory.Distributed.Regression.risk
                                (DPTheory.Distributed.Regression.weight ρ j) σ
                                (DPTheory.Distributed.Regression.weight ρ j) =
                            0 ∧
                          DPTheory.Distributed.Regression.population
                                (DPTheory.Distributed.Regression.sparse ρ j) σ (v a) -
                              DPTheory.Distributed.Regression.population
                                (DPTheory.Distributed.Regression.sparse ρ j) σ (v j) =
                            0}
```

### `DPTheory.Distributed.Amplification.prod_avg` (`theorem`, L3697)

```lean
theorem DPTheory.Distributed.Amplification.prod_avg :
∀ {n : ℕ} {X : Type u_1} [inst : Fintype X] (p : Fin n → PMF X) (f : Fin n → X → ℝ),
  (DPTheory.Distributed.Packing.avg (DPTheory.Paper13.pmfPi p) fun y => ∏ i, f i (y i)) =
    ∏ i, DPTheory.Distributed.Packing.avg (p i) (f i)
```

### `DPTheory.Distributed.Amplification.mgf_sum` (`theorem`, L3702)

```lean
theorem DPTheory.Distributed.Amplification.mgf_sum :
∀ {n : ℕ} {X : Type u_1} [inst : Fintype X] (p : Fin n → PMF X) (i : Fin n) (f : X → Fin n → X → ℝ)
  {c : ℝ},
  (∀ (z : X) (j : Fin n),
      j ≠ i → (DPTheory.Distributed.Packing.avg (p j) fun y => Real.exp (f z j y)) ≤ Real.exp c) →
    (DPTheory.Distributed.Packing.avg (DPTheory.Paper13.pmfPi p) fun y =>
        Real.exp (∑ j ∈ Finset.univ.erase i, f (y i) j (y j))) ≤
      Real.exp (↑(n - 1) * c)
```

### `DPTheory.Distributed.Amplification.score_mgf` (`theorem`, L3743)

```lean
theorem DPTheory.Distributed.Amplification.score_mgf :
∀ {X : Type u_1} [inst : Fintype X] (a b p : PMF X) (z : X) {ε K t : ℝ},
  0 < ε →
    ε ≤ 1 →
      1 ≤ K →
        0 < t →
          t * (2 * K ^ 2) ^ 2 ≤ ε / (2 * K) →
            0 < DPTheory.Paper13.pmfReal a z →
              (∀ (y : X), 0 < DPTheory.Paper13.pmfReal p y) →
                (∀ (y : X), DPTheory.Paper13.pmfReal a y ≤ K * DPTheory.Paper13.pmfReal p y) →
                  (∀ (y : X), DPTheory.Paper13.pmfReal b y ≤ K * DPTheory.Paper13.pmfReal p y) →
                    DPTheory.Paper13.pmfReal p z ≤ K * DPTheory.Paper13.pmfReal a z →
                      (DPTheory.Distributed.Packing.avg p fun y =>
                          Real.exp (t * DPTheory.Distributed.Amplification.score a b p ε z y)) ≤
                        Real.exp (-(t * ε / (2 * K)))
```

### `DPTheory.Distributed.Amplification.exchange` (`theorem`, L3789)

```lean
theorem DPTheory.Distributed.Amplification.exchange :
∀ {n : ℕ} {X : Type u_1} [inst : Fintype X] (p q : Fin n → PMF X) (i j : Fin n),
  j ≠ i →
    (∀ (a : Fin n) (x : X), 0 < DPTheory.Paper13.pmfReal (p a) x) →
      (∀ (a : Fin n), a ≠ i → p a = q a) →
        ∀ (F : (Fin n → X) → ℝ),
          (∀ (y : Fin n → X), F (y ∘ ⇑(Equiv.swap i j)) = F y) →
            ∀ (ε : ℝ),
              (DPTheory.Distributed.Packing.avg (DPTheory.Paper13.pmfPi p) fun y =>
                  DPTheory.Distributed.Amplification.score (p i) (q i) (p j) ε (y i) (y j) * F y) =
                DPTheory.Distributed.Packing.avg (DPTheory.Paper13.pmfPi p) F -
                  (1 + ε) * DPTheory.Distributed.Packing.avg (DPTheory.Paper13.pmfPi q) F
```

### `DPTheory.Distributed.Amplification.amplify` (`theorem`, L3818)

```lean
theorem DPTheory.Distributed.Amplification.amplify :
∀ {n : ℕ} {X : Type u_1} [inst : Fintype X] (p q : Fin n → PMF X) (i : Fin n),
  (∀ (a : Fin n) (x : X), 0 < DPTheory.Paper13.pmfReal (p a) x) →
    (∀ (a : Fin n), a ≠ i → p a = q a) →
      ∀ (F : (Fin n → X) → ℝ),
        (∀ (j : Fin n) (y : Fin n → X), F (y ∘ ⇑(Equiv.swap i j)) = F y) →
          (∀ (y : Fin n → X), 0 ≤ F y ∧ F y ≤ 1) →
            ∀ {ε K t δ : ℝ},
              0 < ε →
                ε ≤ 1 →
                  1 ≤ K →
                    0 < t →
                      t * (2 * K ^ 2) ^ 2 ≤ ε / (2 * K) →
                        1 ≤ ↑(n - 1) * t →
                          Real.exp (↑(n - 1) * -(t * ε / (2 * K))) ≤ δ →
                            (∀ (j : Fin n) (y : X),
                                DPTheory.Paper13.pmfReal (p i) y ≤
                                  K * DPTheory.Paper13.pmfReal (p j) y) →
                              (∀ (j : Fin n) (y : X),
                                  DPTheory.Paper13.pmfReal (q i) y ≤
                                    K * DPTheory.Paper13.pmfReal (p j) y) →
                                (∀ (j : Fin n) (y : X),
                                    DPTheory.Paper13.pmfReal (p j) y ≤
                                      K * DPTheory.Paper13.pmfReal (p i) y) →
                                  DPTheory.Distributed.Packing.avg (DPTheory.Paper13.pmfPi p) F ≤
                                    Real.exp ε *
                                        DPTheory.Distributed.Packing.avg (DPTheory.Paper13.pmfPi q)
                                          F +
                                      δ
```

### `DPTheory.Distributed.SignTuple.coin_mass` (`theorem`, L3893)

```lean
theorem DPTheory.Distributed.SignTuple.coin_mass :
∀ {d : ℕ} (x : DPTheory.Distributed.Ball d) (j : Fin d) (b : Bool),
  DPTheory.Paper13.pmfReal (DPTheory.Distributed.SignTuple.coin x j) b =
    (1 + ↑x j * DPTheory.Distributed.SignTuple.sgn b) / 2
```

### `DPTheory.Distributed.SignTuple.base_pos` (`theorem`, L3897)

```lean
theorem DPTheory.Distributed.SignTuple.base_pos :
∀ {d k : ℕ} (y : DPTheory.Distributed.SignTuple.Msg d k),
  0 < DPTheory.Paper13.pmfReal (DPTheory.Distributed.SignTuple.base d k) y
```

### `DPTheory.Distributed.SignTuple.factor` (`theorem`, L3900)

```lean
theorem DPTheory.Distributed.SignTuple.factor :
∀ {d k : ℕ} (x : DPTheory.Distributed.Ball d) (y : DPTheory.Distributed.SignTuple.Msg d k),
  DPTheory.Paper13.pmfReal (DPTheory.Distributed.SignTuple.raw k x) y =
    DPTheory.Paper13.pmfReal (DPTheory.Distributed.SignTuple.base d k) y *
      DPTheory.Distributed.SignTuple.tilt x y
```

### `DPTheory.Distributed.SignTuple.moment_coin` (`theorem`, L3910)

```lean
theorem DPTheory.Distributed.SignTuple.moment_coin :
∀ {d : ℕ} (x : DPTheory.Distributed.Ball d) (j : Fin d),
  (DPTheory.Distributed.Packing.avg
      (DPTheory.Distributed.SignTuple.coin (DPTheory.Distributed.SignTuple.zero d) j) fun b =>
      (1 + ↑x j * DPTheory.Distributed.SignTuple.sgn b) ^ 32) ≤
    Real.exp (512 * ↑x j ^ 2)
```

### `DPTheory.Distributed.SignTuple.moment` (`theorem`, L3926)

```lean
theorem DPTheory.Distributed.SignTuple.moment :
∀ {d : ℕ} (x : DPTheory.Distributed.Ball d) (k : ℕ),
  (DPTheory.Distributed.Packing.avg (DPTheory.Distributed.SignTuple.base d k) fun y =>
      DPTheory.Distributed.SignTuple.tilt x y ^ 32) ≤
    Real.exp (512 * ↑k)
```

### `DPTheory.Distributed.SignTuple.drop_range` (`theorem`, L3947)

```lean
theorem DPTheory.Distributed.SignTuple.drop_range :
∀ {d k : ℕ} (x : DPTheory.Distributed.Ball d) (y : DPTheory.Distributed.SignTuple.Msg d k),
  0 ≤ DPTheory.Distributed.SignTuple.drop x y ∧
    DPTheory.Distributed.SignTuple.drop x y ≤
      DPTheory.Paper13.pmfReal (DPTheory.Distributed.SignTuple.raw k x) y
```

### `DPTheory.Distributed.SignTuple.lost_range` (`theorem`, L3952)

```lean
theorem DPTheory.Distributed.SignTuple.lost_range :
∀ {d : ℕ} (k : ℕ) (x : DPTheory.Distributed.Ball d),
  0 ≤ DPTheory.Distributed.SignTuple.lost k x ∧ DPTheory.Distributed.SignTuple.lost k x ≤ 1
```

### `DPTheory.Distributed.SignTuple.tail_bound` (`theorem`, L3956)

```lean
theorem DPTheory.Distributed.SignTuple.tail_bound :
∀ {d : ℕ} (k : ℕ) (x : DPTheory.Distributed.Ball d),
  DPTheory.Distributed.SignTuple.lost k x ≤ Real.exp (-(15360 * ↑k))
```

### `DPTheory.Distributed.SignTuple.mass_range` (`theorem`, L3978)

```lean
theorem DPTheory.Distributed.SignTuple.mass_range :
∀ {d k : ℕ} (x : DPTheory.Distributed.Ball d) (y : DPTheory.Distributed.SignTuple.Msg d k),
  DPTheory.Paper13.pmfReal (DPTheory.Distributed.SignTuple.base d k) y / 2 ≤
      DPTheory.Distributed.SignTuple.mass x y ∧
    DPTheory.Distributed.SignTuple.mass x y ≤
      2 * DPTheory.Distributed.SignTuple.cap k *
        DPTheory.Paper13.pmfReal (DPTheory.Distributed.SignTuple.base d k) y
```

### `DPTheory.Distributed.SignTuple.positive` (`theorem`, L4001)

```lean
theorem DPTheory.Distributed.SignTuple.positive :
∀ {d k : ℕ} (x : DPTheory.Distributed.Ball d) (y : DPTheory.Distributed.SignTuple.Msg d k),
  0 < DPTheory.Paper13.pmfReal (DPTheory.Distributed.SignTuple.channel k x) y
```

### `DPTheory.Distributed.SignTuple.ratio` (`theorem`, L4005)

```lean
theorem DPTheory.Distributed.SignTuple.ratio :
∀ {d k : ℕ} (x x' : DPTheory.Distributed.Ball d) (y : DPTheory.Distributed.SignTuple.Msg d k),
  DPTheory.Paper13.pmfReal (DPTheory.Distributed.SignTuple.channel k x) y ≤
    4 * DPTheory.Distributed.SignTuple.cap k *
      DPTheory.Paper13.pmfReal (DPTheory.Distributed.SignTuple.channel k x') y
```

### `DPTheory.Distributed.SignTuple.mapped` (`theorem`, L4018)

```lean
theorem DPTheory.Distributed.SignTuple.mapped :
∀ {n : ℕ} {X : Type u_1} {Y : Type u_2} [inst : Fintype X] [inst_1 : Fintype Y] (p : Fin n → PMF X)
  (f : X → Y),
  (DPTheory.Paper13.pmfPi fun i => PMF.map f (p i)) =
    PMF.map (fun y i => f (y i)) (DPTheory.Paper13.pmfPi p)
```

### `DPTheory.Distributed.SignTuple.view_eq` (`theorem`, L4032)

```lean
theorem DPTheory.Distributed.SignTuple.view_eq :
∀ {d n : ℕ} (D : Fin n → DPTheory.Distributed.Ball d) (k : ℕ),
  (DPTheory.Distributed.SignTuple.protocol n d k).shuffleViewPMF D =
    PMF.map DPTheory.Distributed.SignTuple.observe
      (DPTheory.Paper13.pmfPi fun i => DPTheory.Distributed.SignTuple.channel k (D i))
```

### `DPTheory.Distributed.SignTuple.observe_swap` (`theorem`, L4041)

```lean
theorem DPTheory.Distributed.SignTuple.observe_swap :
∀ {d n k : ℕ} (i j : Fin n) (y : Fin n → DPTheory.Distributed.SignTuple.Msg d k),
  DPTheory.Distributed.SignTuple.observe (y ∘ ⇑(Equiv.swap i j)) =
    DPTheory.Distributed.SignTuple.observe y
```

### `DPTheory.Distributed.SignTuple.private_view` (`theorem`, L4048)

```lean
theorem DPTheory.Distributed.SignTuple.private_view :
∀ {d n k : ℕ},
  1 ≤ n →
    ∀ {ε δ t : ℝ},
      0 < ε →
        ε ≤ 1 →
          0 < t →
            t * (2 * (4 * DPTheory.Distributed.SignTuple.cap k) ^ 2) ^ 2 ≤
                ε / (2 * (4 * DPTheory.Distributed.SignTuple.cap k)) →
              1 ≤ ↑(n - 1) * t →
                Real.exp (↑(n - 1) * -(t * ε / (2 * (4 * DPTheory.Distributed.SignTuple.cap k)))) ≤
                    δ →
                  (DPTheory.Distributed.SignTuple.protocol n d k).IsShuffleDP ε δ
```

### `DPTheory.Distributed.SignTuple.avg_add` (`theorem`, L4084)

```lean
theorem DPTheory.Distributed.SignTuple.avg_add :
∀ {X : Type u_1} [inst : Fintype X] (p : PMF X) (f g : X → ℝ),
  (DPTheory.Distributed.Packing.avg p fun y => f y + g y) =
    DPTheory.Distributed.Packing.avg p f + DPTheory.Distributed.Packing.avg p g
```

### `DPTheory.Distributed.SignTuple.squares` (`theorem`, L4088)

```lean
theorem DPTheory.Distributed.SignTuple.squares :
∀ {n : ℕ} {X : Type u_1} [inst : Fintype X] (p : Fin n → PMF X) (f : X → ℝ) (a : ℝ),
  (DPTheory.Distributed.Packing.avg (DPTheory.Paper13.pmfPi p) fun y => (∑ i, f (y i) - a) ^ 2) ≤
    (∑ i, DPTheory.Distributed.Packing.avg (p i) fun x => f x ^ 2) +
      (∑ i, DPTheory.Distributed.Packing.avg (p i) f - a) ^ 2
```

### `DPTheory.Distributed.SignTuple.sgn_mean` (`theorem`, L4125)

```lean
theorem DPTheory.Distributed.SignTuple.sgn_mean :
∀ {d : ℕ} (x : DPTheory.Distributed.Ball d) (j : Fin d),
  (DPTheory.Distributed.Packing.avg (DPTheory.Paper13.pmfPi (DPTheory.Distributed.SignTuple.coin x))
      fun v => DPTheory.Distributed.SignTuple.sgn (v j)) =
    ↑x j
```

### `DPTheory.Distributed.SignTuple.read_mean` (`theorem`, L4131)

```lean
theorem DPTheory.Distributed.SignTuple.read_mean :
∀ {d k : ℕ},
  0 < k →
    ∀ (x : DPTheory.Distributed.Ball d) (j : Fin d),
      DPTheory.Distributed.Packing.avg (DPTheory.Distributed.SignTuple.raw k x)
          (DPTheory.Distributed.SignTuple.read j) =
        2 * ↑x j
```

### `DPTheory.Distributed.SignTuple.read_sq` (`theorem`, L4142)

```lean
theorem DPTheory.Distributed.SignTuple.read_sq :
∀ {d k : ℕ},
  0 < k →
    ∀ (x : DPTheory.Distributed.Ball d) (j : Fin d),
      (DPTheory.Distributed.Packing.avg (DPTheory.Distributed.SignTuple.raw k x) fun y =>
          DPTheory.Distributed.SignTuple.read j y ^ 2) ≤
        4 / ↑k + 4 * ↑x j ^ 2
```

### `DPTheory.Distributed.SignTuple.read_bound` (`theorem`, L4155)

```lean
theorem DPTheory.Distributed.SignTuple.read_bound :
∀ {d k : ℕ},
  0 < k →
    ∀ (j : Fin d) (y : DPTheory.Distributed.SignTuple.Msg d k),
      |DPTheory.Distributed.SignTuple.read j y| ≤ 2
```

### `DPTheory.Distributed.SignTuple.bias` (`theorem`, L4166)

```lean
theorem DPTheory.Distributed.SignTuple.bias :
∀ {d k : ℕ},
  0 < k →
    ∀ (x : DPTheory.Distributed.Ball d) (j : Fin d),
      |DPTheory.Distributed.Packing.avg (DPTheory.Distributed.SignTuple.channel k x)
              (DPTheory.Distributed.SignTuple.read j) -
            ↑x j| ≤
        DPTheory.Distributed.SignTuple.lost k x
```

### `DPTheory.Distributed.SignTuple.channel_sq` (`theorem`, L4184)

```lean
theorem DPTheory.Distributed.SignTuple.channel_sq :
∀ {d k : ℕ},
  0 < k →
    ∀ (x : DPTheory.Distributed.Ball d) (j : Fin d),
      (DPTheory.Distributed.Packing.avg (DPTheory.Distributed.SignTuple.channel k x) fun y =>
          DPTheory.Distributed.SignTuple.read j y ^ 2) ≤
        6 / ↑k + 2 * ↑x j ^ 2
```

### `DPTheory.Distributed.SignTuple.error` (`theorem`, L4206)

```lean
theorem DPTheory.Distributed.SignTuple.error :
∀ {d n k : ℕ} (D : Fin n → DPTheory.Distributed.Ball d),
  0 < n →
    0 < k →
      k ≤ d →
        k ≤ n →
          Real.log ↑n ≤ 15360 * ↑k →
            (DPTheory.Distributed.Packing.avg
                (DPTheory.Paper13.pmfPi fun i => DPTheory.Distributed.SignTuple.channel k (D i))
                fun y =>
                DPTheory.Paper13.sqL2Dist d
                  (fun j => ∑ i, DPTheory.Distributed.SignTuple.read j (y i))
                  (DPTheory.Distributed.target D)) ≤
              9 * ↑n * ↑d / ↑k
```

### `DPTheory.Distributed.SignTuple.instIsProbabilityMeasureVecAnalyze` (`theorem`, L4251)

```lean
theorem DPTheory.Distributed.SignTuple.instIsProbabilityMeasureVecAnalyze :
∀ {d n k : ℕ} (w : Unit)
  (h : DPTheory.Paper13.BoundedMultiset (DPTheory.Distributed.SignTuple.Msg d k) (n * 1)),
  MeasureTheory.IsProbabilityMeasure (DPTheory.Distributed.SignTuple.analyze n w h)
```

### `DPTheory.Distributed.SignTuple.single_error` (`theorem`, L4254)

```lean
theorem DPTheory.Distributed.SignTuple.single_error :
∀ {d n k : ℕ} (D : Fin n → DPTheory.Distributed.Ball d),
  0 < n →
    0 < k →
      k ≤ d →
        k ≤ n →
          Real.log ↑n ≤ 15360 * ↑k →
            DPTheory.Distributed.singleRisk (DPTheory.Distributed.SignTuple.protocol n d k)
                (DPTheory.Distributed.SignTuple.analyze n) D ≤
              ENNReal.ofReal (9 * ↑n * ↑d / ↑k)
```

### `DPTheory.Distributed.SignTuple.calibration` (`theorem`, L4289)

```lean
theorem DPTheory.Distributed.SignTuple.calibration :
∀ {d n : ℕ} {ε p : ℝ},
  160 ≤ n →
    0 < ε →
      ε ≤ 1 →
        2 ≤ p →
          16 * DPTheory.Distributed.SignTuple.bound n ^ 6 * (p * Real.log ↑n) ≤ ↑(n - 1) * ε ^ 2 →
            (DPTheory.Distributed.SignTuple.protocol n d
                  (DPTheory.Distributed.SignTuple.length n)).IsShuffleDP
              ε (↑n ^ (-p))
```

### `DPTheory.Distributed.SignTuple.eventual_size` (`theorem`, L4320)

```lean
theorem DPTheory.Distributed.SignTuple.eventual_size :
∀ {ε p : ℝ},
  0 < ε →
    2 ≤ p →
      ∀ᶠ (n : ℕ) in Filter.atTop,
        16 * DPTheory.Distributed.SignTuple.bound n ^ 6 * (p * Real.log ↑n) ≤ ↑(n - 1) * ε ^ 2
```

### `DPTheory.Distributed.single_upper_all` (`theorem`, L4355)

```lean
theorem DPTheory.Distributed.single_upper_all :
∀ {ε p : ℝ},
  0 < ε →
    ε ≤ 1 →
      2 ≤ p →
        ∀ᶠ (n : ℕ) in Filter.atTop,
          ∀ (d : ℕ),
            Real.log ↑n ≤ ↑d →
              have P :=
                DPTheory.Distributed.SignTuple.protocol n d
                  (DPTheory.Distributed.SignTuple.length n);
              P.IsShuffleDP ε (↑n ^ (-p)) ∧
                ∀ (D : Fin n → DPTheory.Distributed.Ball d),
                  DPTheory.Distributed.singleRisk P (DPTheory.Distributed.SignTuple.analyze n) D ≤
                    ENNReal.ofReal (138240 * ↑n * ↑d / Real.log ↑n)
```

### `DPTheory.Distributed.single_upper` (`theorem`, L4376)

```lean
theorem DPTheory.Distributed.single_upper :
∀ {ε p : ℝ},
  0 < ε →
    ε ≤ 1 →
      2 ≤ p →
        ∀ᶠ (n : ℕ) in Filter.atTop,
          ∀ (d : ℕ),
            Real.log ↑n ≤ ↑d →
              d ≤ n →
                have P :=
                  DPTheory.Distributed.SignTuple.protocol n d
                    (DPTheory.Distributed.SignTuple.length n);
                P.IsShuffleDP ε (↑n ^ (-p)) ∧
                  ∀ (D : Fin n → DPTheory.Distributed.Ball d),
                    DPTheory.Distributed.singleRisk P (DPTheory.Distributed.SignTuple.analyze n) D ≤
                      ENNReal.ofReal (138240 * ↑n * ↑d / Real.log ↑n)
```

### `DPTheory.Distributed.shuffle_two_sided` (`theorem`, L4385)

```lean
theorem DPTheory.Distributed.shuffle_two_sided :
∀ {ε p : ℝ},
  0 < ε →
    ε ≤ 1 →
      2 ≤ p →
        ∀ᶠ (n : ℕ) in Filter.atTop,
          ∀ (d : ℕ),
            Real.log ↑n ≤ ↑d →
              d ≤ n →
                have δ := ↑n ^ (-p);
                have P :=
                  DPTheory.Distributed.SignTuple.protocol n d
                    (DPTheory.Distributed.SignTuple.length n);
                (∃ B v,
                    DPTheory.ProbApproxDP (DPTheory.Distributed.law B v) DPTheory.HammingAdj ε δ ∧
                      ∀ {W M : Type} [inst : Fintype W] [inst_1 : Fintype M]
                        [inst_2 : DecidableEq M]
                        (Q : DPTheory.Paper13.ShuffleProtocol (DPTheory.Distributed.Ball d) W M n 1)
                        (A :
                          W →
                            DPTheory.Paper13.BoundedMultiset M (n * 1) →
                              MeasureTheory.Measure (DPTheory.Distributed.Vec d))
                        [∀ (w : W) (h : DPTheory.Paper13.BoundedMultiset M (n * 1)),
                            MeasureTheory.IsProbabilityMeasure (A w h)],
                        Q.IsShuffleDP ε δ →
                          ∃ D,
                            ∀ (X : Fin n → DPTheory.Distributed.Ball d),
                              ENNReal.ofReal (DPTheory.Distributed.gapFactor n ε p ^ 2) *
                                  DPTheory.Distributed.sumRisk B v X ≤
                                DPTheory.Distributed.singleRisk Q A D) ∧
                  P.IsShuffleDP ε δ ∧
                    ∀ {Y : Type u_1} [inst : MeasurableSpace Y]
                      (Q : (Fin n → DPTheory.Distributed.Ball d) → MeasureTheory.Measure Y),
                      DPTheory.ProbApproxDP Q DPTheory.HammingAdj ε δ →
                        ∀ (A : Y → DPTheory.Distributed.Vec d),
                          Measurable A →
                            ∃ D,
                              ∀ (X : Fin n → DPTheory.Distributed.Ball d),
                                DPTheory.Distributed.singleRisk P
                                    (DPTheory.Distributed.SignTuple.analyze n) X ≤
                                  ENNReal.ofReal ((70000 * √↑n / Real.log ↑n) ^ 2) *
                                    ∫⁻ (y : Y),
                                      ENNReal.ofReal
                                        (DPTheory.Paper13.sqL2Dist d (A y)
                                          (DPTheory.Distributed.target D)) ∂Q D
```

### `DPTheory.Distributed.Environment.report_meas` (`theorem`, L4525)

```lean
theorem DPTheory.Distributed.Environment.report_meas :
∀ {n : ℕ} {X : Type u_1} {R : Type u_2} {Z : Type u_3} [inst : MeasurableSpace R]
  [inst_1 : MeasurableSpace Z] (P : DPTheory.Paper14.BlackboardProtocol n 1 X R Z) (i : Fin n)
  (x : X), Measurable (DPTheory.Distributed.Environment.report P i x)
```

### `DPTheory.Distributed.Environment.channel_prob` (`theorem`, L4530)

```lean
theorem DPTheory.Distributed.Environment.channel_prob :
∀ {n : ℕ} {X : Type u_1} {R : Type u_2} {Z : Type u_3} [inst : MeasurableSpace R]
  [inst_1 : MeasurableSpace Z] (P : DPTheory.Paper14.BlackboardProtocol n 1 X R Z) (i : Fin n)
  (x : X), MeasureTheory.IsProbabilityMeasure (DPTheory.Distributed.Environment.channel P i x)
```

### `DPTheory.Distributed.Environment.marginal` (`theorem`, L4543)

```lean
theorem DPTheory.Distributed.Environment.marginal :
∀ {n : ℕ} {X : Type u_1} {R : Type u_2} {Z : Type u_3} [inst : MeasurableSpace R]
  [inst_1 : MeasurableSpace Z] (P : DPTheory.Paper14.BlackboardProtocol n 1 X R Z) (i : Fin n)
  (E : DPTheory.Distributed.Environment.Strategy n 1 Z) (x : X),
  MeasureTheory.Measure.map (fun z => z 0 i) (DPTheory.Distributed.Environment.law P i E x) =
    DPTheory.Distributed.Environment.channel P i x
```

### `DPTheory.Distributed.Environment.channel_private` (`theorem`, L4559)

```lean
theorem DPTheory.Distributed.Environment.channel_private :
∀ {n : ℕ} {X : Type u_1} {R : Type u_2} {Z : Type u_3} [inst : MeasurableSpace R]
  [inst_1 : MeasurableSpace Z] (P : DPTheory.Paper14.BlackboardProtocol n 1 X R Z)
  [inst_2 : Nonempty Z] {ε δ : ℝ},
  DPTheory.Distributed.Environment.Private P ε δ →
    (DPTheory.Distributed.Environment.broadcast P).IsApproxLDP ε δ
```

### `DPTheory.Distributed.Environment.data_eq` (`theorem`, L4567)

```lean
theorem DPTheory.Distributed.Environment.data_eq :
∀ {n : ℕ} {X : Type u_1} {R : Type u_2} {Z : Type u_3} [inst : MeasurableSpace R]
  [inst_1 : MeasurableSpace Z] (P : DPTheory.Paper14.BlackboardProtocol n 1 X R Z)
  [inst_2 : Nonempty Z] (x : Fin n → X),
  (DPTheory.Distributed.Environment.broadcast P).transcriptMeasureData x = P.transcriptMeasure x
```

### `DPTheory.Distributed.Environment.iid_eq` (`theorem`, L4581)

```lean
theorem DPTheory.Distributed.Environment.iid_eq :
∀ {n : ℕ} {R : Type u_2} {Z : Type u_3} [inst : MeasurableSpace R] [inst_1 : MeasurableSpace Z]
  {d L : ℕ},
  2 ≤ L →
    ∀ [inst_2 : Nonempty Z]
      (B : DPTheory.Paper14.BlackboardProtocol n 1 (DPTheory.Paper14.StaircaseSample d) R Z)
      (j : Fin L ↪ Fin d),
      (DPTheory.Distributed.Environment.broadcast B).transcriptLaw
          (DPTheory.Paper14.truncProb j L) =
        B.transcriptLaw (DPTheory.Paper14.truncProb j L)
```

### `DPTheory.Distributed.Environment.one_round_lower` (`theorem`, L4590)

```lean
theorem DPTheory.Distributed.Environment.one_round_lower :
∀ {n : ℕ} {R : Type u_2} {Z : Type u_3} [inst : MeasurableSpace R] [inst_1 : MeasurableSpace Z]
  {d L : ℕ} {U : Type u_4} [inst_2 : MeasurableSpace U] (μ : MeasureTheory.Measure U)
  [MeasureTheory.IsProbabilityMeasure μ] [StandardBorelSpace Z] [Nonempty Z],
  2 ≤ L →
    4 * L ≤ d →
      ∀ (B : U → DPTheory.Paper14.BlackboardProtocol n 1 (DPTheory.Paper14.StaircaseSample d) R Z)
        {ε δ : ℝ},
        0 < ε →
          0 ≤ δ →
            ↑n * δ ≤ 1 / 100 →
              (∀ (u : U), DPTheory.Distributed.Environment.Private (B u) ε δ) →
                ∀ (est : U → (Fin 1 → Fin n → Z) → (Fin d → Bool) → ℝ),
                  (∀ (u : U) (j : Fin L ↪ Fin d),
                      MeasurableSet
                        {z | DPTheory.Paper14.excessSqRisk (est u z) j < 1 / (8 * ↑L ^ 2)}) →
                    (∀ (j : Fin L ↪ Fin d),
                        MeasureTheory.AEStronglyMeasurable
                          (fun u =>
                            (((B u).transcriptLaw (DPTheory.Paper14.truncProb j L))
                                {z |
                                  DPTheory.Paper14.excessSqRisk (est u z) j <
                                    1 / (8 * ↑L ^ 2)}).toReal)
                          μ) →
                      (∀ (j : Fin L ↪ Fin d),
                          2 / 3 ≤
                            ∫ (u : U),
                              (((B u).transcriptLaw (DPTheory.Paper14.truncProb j L))
                                  {z |
                                    DPTheory.Paper14.excessSqRisk (est u z) j <
                                      1 / (8 * ↑L ^ 2)}).toReal ∂μ) →
                        8 * ↑L ^ 2 / (25 * Real.sinh (ε / 2) ^ 2) * ↑(d.choose L) ≤ ↑n
```

### `DPTheory.Distributed.Geometric.instIsProbabilityMeasureRealScalar` (`theorem`, L4662)

```lean
theorem DPTheory.Distributed.Geometric.instIsProbabilityMeasureRealScalar :
∀ {α : ℝ} (hα : 0 < α),
  MeasureTheory.IsProbabilityMeasure (DPTheory.Distributed.Geometric.scalar hα)
```

### `DPTheory.Distributed.Geometric.instIsProbabilityMeasureVecProduct` (`theorem`, L4667)

```lean
theorem DPTheory.Distributed.Geometric.instIsProbabilityMeasureVecProduct :
∀ {d : ℕ} {α : ℝ} (hα : 0 < α),
  MeasureTheory.IsProbabilityMeasure (DPTheory.Distributed.Geometric.product d hα)
```

### `DPTheory.Distributed.Geometric.moment` (`theorem`, L4671)

```lean
theorem DPTheory.Distributed.Geometric.moment :
∀ {d : ℕ} {α : ℝ} (hα : 0 < α) (j : Fin d),
  ∫⁻ (z : DPTheory.Distributed.Vec d),
      ENNReal.ofReal (z j ^ 2) ∂DPTheory.Distributed.Geometric.product d hα =
    ENNReal.ofReal (2 * Real.exp (-α) / (1 - Real.exp (-α)) ^ 2)
```

### `DPTheory.Distributed.Geometric.instIsProbabilityMeasureRealCoordLaw` (`theorem`, L4691)

```lean
theorem DPTheory.Distributed.Geometric.instIsProbabilityMeasureRealCoordLaw :
∀ {d n : ℕ} {α : ℝ} (hα : 0 < α) (j : Fin d) (D : Fin n → DPTheory.Distributed.Ball d),
  MeasureTheory.IsProbabilityMeasure (DPTheory.Distributed.Geometric.coordLaw hα j D)
```

### `DPTheory.Distributed.Geometric.output_pi` (`theorem`, L4695)

```lean
theorem DPTheory.Distributed.Geometric.output_pi :
∀ {d n : ℕ} {α : ℝ} (hα : 0 < α) (D : Fin n → DPTheory.Distributed.Ball d),
  DPTheory.Distributed.Geometric.output hα D =
    MeasureTheory.Measure.pi fun j => DPTheory.Distributed.Geometric.coordLaw hα j D
```

### `DPTheory.Distributed.Geometric.coord_private` (`theorem`, L4700)

```lean
theorem DPTheory.Distributed.Geometric.coord_private :
∀ {d n : ℕ} {α : ℝ} (hα : 0 < α) (D E : Fin n → DPTheory.Distributed.Ball d) (j : Fin d),
  DPTheory.PureDP (DPTheory.Distributed.Geometric.coordLaw hα j) (fun X Y => X = D ∧ Y = E)
    (α * (1 + |DPTheory.Distributed.query D j - DPTheory.Distributed.query E j|))
```

### `DPTheory.Distributed.Geometric.private_output` (`theorem`, L4725)

```lean
theorem DPTheory.Distributed.Geometric.private_output :
∀ {d n : ℕ} {α : ℝ},
  1 ≤ n →
    d ≤ n →
      ∀ (hα : 0 < α),
        DPTheory.ProbPureDP (DPTheory.Distributed.Geometric.output hα) DPTheory.HammingAdj
          (α * (5 * ↑n * √↑d))
```

### `DPTheory.Distributed.Geometric.variance_bound` (`theorem`, L4752)

```lean
theorem DPTheory.Distributed.Geometric.variance_bound :
∀ {α : ℝ}, 0 < α → α ≤ 1 → 2 * Real.exp (-α) / (1 - Real.exp (-α)) ^ 2 ≤ 8 / α ^ 2
```

### `DPTheory.Distributed.Geometric.low_dimensional` (`theorem`, L4767)

```lean
theorem DPTheory.Distributed.Geometric.low_dimensional :
∀ {d n : ℕ} {ε δ : ℝ},
  1 ≤ n →
    1 ≤ d →
      d ≤ n →
        0 < ε →
          ε ≤ 1 →
            0 < δ →
              ∃ α,
                ∃ (hα : 0 < α),
                  DPTheory.ProbPureDP (DPTheory.Distributed.Geometric.output hα) DPTheory.HammingAdj
                      ε ∧
                    (∀ (D : Fin n → DPTheory.Distributed.Ball d),
                        ∫⁻ (y : Fin d → ℝ),
                            ENNReal.ofReal
                              (DPTheory.Paper13.sqL2Dist d
                                (DPTheory.Distributed.decode n 0 (DPTheory.Distributed.post 0 y))
                                (DPTheory.Distributed.target
                                  D)) ∂DPTheory.Distributed.Geometric.output hα D ≤
                          ENNReal.ofReal (408 * ↑d ^ 2 / ε ^ 2)) ∧
                      ∃ B,
                        DPTheory.ProbApproxDP
                            (fun D =>
                              MeasureTheory.Measure.map (DPTheory.Distributed.view B D)
                                (DPTheory.Distributed.Geometric.product d hα))
                            DPTheory.HammingAdj ε δ ∧
                          ∀ (D : Fin n → DPTheory.Distributed.Ball d),
                            ∫⁻ (h : Fin d → ℤ),
                                ENNReal.ofReal
                                  (DPTheory.Paper13.sqL2Dist d (DPTheory.Distributed.decode n B h)
                                    (DPTheory.Distributed.target
                                      D)) ∂MeasureTheory.Measure.map (DPTheory.Distributed.view B D)
                                  (DPTheory.Distributed.Geometric.product d hα) ≤
                              ENNReal.ofReal (408 * ↑d ^ 2 / ε ^ 2)
```

### `DPTheory.Distributed.log_slack` (`theorem`, L4835)

```lean
theorem DPTheory.Distributed.log_slack :
∀ {n : ℕ} {δ : ℝ}, 160 ≤ n → 0 < δ → δ ≤ 1 / ↑n ^ 2 → 4 ≤ Real.log (1 / δ)
```

### `DPTheory.Distributed.group_slack` (`theorem`, L4849)

```lean
theorem DPTheory.Distributed.group_slack :
∀ {n : ℕ} {ε δ : ℝ},
  160 ≤ n →
    0 < δ →
      δ ≤ 1 / ↑n ^ 2 →
        ∀ {t : ℕ}, ↑t ≤ ↑n → ↑t * ε ≤ Real.log (1 / δ) / 4 → ↑t * Real.exp (↑t * ε) * δ ≤ 1 / 4
```

### `DPTheory.Distributed.block_sizes` (`theorem`, L4872)

```lean
theorem DPTheory.Distributed.block_sizes :
∀ {d n : ℕ} {ε δ : ℝ},
  160 ≤ n →
    1 ≤ d →
      0 < ε →
        ε ≤ 1 →
          ↑d ≤ ↑n * ε →
            0 < δ →
              δ ≤ 1 / ↑n ^ 2 →
                ∃ g b t,
                  g * b ≤ d ∧
                    g * t ≤ n ∧
                      0 < b ∧
                        0 < t ∧
                          ↑t * ε ≤ ↑b ∧
                            ↑t * Real.exp (↑t * ε) * δ ≤ 1 / 4 ∧
                              ↑d * min (↑d) (Real.log (1 / δ)) / (524288 * ε ^ 2) ≤
                                ↑g * ↑t ^ 2 / 8192
```

### `DPTheory.Distributed.multi_unsaturated` (`theorem`, L4925)

```lean
theorem DPTheory.Distributed.multi_unsaturated :
∀ {d n : ℕ} {ε δ : ℝ},
  160 ≤ n →
    1 ≤ d →
      0 < ε →
        ε ≤ 1 →
          d ≤ n ^ 2 →
            (↑d ≤ Real.log (1 / δ) → d ≤ n) →
              0 < δ →
                δ ≤ 1 / ↑n ^ 2 →
                  ∃ μ B,
                    MeasureTheory.IsProbabilityMeasure μ ∧
                      DPTheory.ProbApproxDP
                          (fun D => MeasureTheory.Measure.map (DPTheory.Distributed.view B D) μ)
                          DPTheory.HammingAdj ε δ ∧
                        ∀ (D : Fin n → DPTheory.Distributed.Ball d),
                          ∫⁻ (h : Fin d → ℤ),
                              ENNReal.ofReal
                                (DPTheory.Paper13.sqL2Dist d (DPTheory.Distributed.decode n B h)
                                  (DPTheory.Distributed.target
                                    D)) ∂MeasureTheory.Measure.map (DPTheory.Distributed.view B D)
                                μ ≤
                            ENNReal.ofReal (520 * ↑d * min (↑d) (Real.log (1 / δ)) / ε ^ 2)
```

### `DPTheory.Distributed.multi_parameterized` (`theorem`, L4959)

```lean
theorem DPTheory.Distributed.multi_parameterized :
∀ {d n : ℕ} {ε δ : ℝ} {Y : Type u_1} [inst : MeasurableSpace Y],
  160 ≤ n →
    1 ≤ d →
      0 < ε →
        ε ≤ 1 →
          ↑d ≤ ↑n * ε →
            0 < δ →
              δ ≤ 1 / ↑n ^ 2 →
                (∃ μ B,
                    MeasureTheory.IsProbabilityMeasure μ ∧
                      DPTheory.ProbApproxDP
                          (fun D => MeasureTheory.Measure.map (DPTheory.Distributed.view B D) μ)
                          DPTheory.HammingAdj ε δ ∧
                        ∀ (D : Fin n → DPTheory.Distributed.Ball d),
                          ∫⁻ (h : Fin d → ℤ),
                              ENNReal.ofReal
                                (DPTheory.Paper13.sqL2Dist d (DPTheory.Distributed.decode n B h)
                                  (DPTheory.Distributed.target
                                    D)) ∂MeasureTheory.Measure.map (DPTheory.Distributed.view B D)
                                μ ≤
                            ENNReal.ofReal (520 * ↑d * min (↑d) (Real.log (1 / δ)) / ε ^ 2)) ∧
                  ∀ (Q : (Fin n → DPTheory.Distributed.Ball d) → MeasureTheory.Measure Y),
                    DPTheory.ProbApproxDP Q DPTheory.HammingAdj ε δ →
                      ∀ (A : Y → DPTheory.Distributed.Vec d),
                        Measurable A →
                          ∃ D,
                            ENNReal.ofReal (↑d * min (↑d) (Real.log (1 / δ)) / (524288 * ε ^ 2)) ≤
                              ∫⁻ (y : Y),
                                ENNReal.ofReal
                                  (DPTheory.Paper13.sqL2Dist d (A y)
                                    (DPTheory.Distributed.target D)) ∂Q D
```

### `DPTheory.Distributed.central_pure_two_sided` (`theorem`, L4986)

```lean
theorem DPTheory.Distributed.central_pure_two_sided :
∀ {d n : ℕ} {Y : Type u_1} [inst : MeasurableSpace Y],
  160 ≤ n →
    1 ≤ d →
      ∀ {ε : ℝ},
        0 < ε →
          ε ≤ 1 →
            (∃ Q A,
                DPTheory.ProbPureDP Q DPTheory.HammingAdj ε ∧
                  Measurable A ∧
                    ∀ (D : Fin n → DPTheory.Distributed.Ball d),
                      ∫⁻ (y : DPTheory.Distributed.Vec d),
                          ENNReal.ofReal
                            (DPTheory.Paper13.sqL2Dist d (A y)
                              (DPTheory.Distributed.target D)) ∂Q D ≤
                        ENNReal.ofReal (408 * min (↑n) (↑d / ε) ^ 2)) ∧
              ∀ (Q : (Fin n → DPTheory.Distributed.Ball d) → MeasureTheory.Measure Y),
                DPTheory.ProbPureDP Q DPTheory.HammingAdj ε →
                  ∀ (A : Y → DPTheory.Distributed.Vec d),
                    Measurable A →
                      ∃ D,
                        ENNReal.ofReal (min (↑n) (↑d / ε) ^ 2 / 131072) ≤
                          ∫⁻ (y : Y),
                            ENNReal.ofReal
                              (DPTheory.Paper13.sqL2Dist d (A y)
                                (DPTheory.Distributed.target D)) ∂Q D
```

### `DPTheory.Distributed.Rectangle.atoms` (`theorem`, L5060)

```lean
theorem DPTheory.Distributed.Rectangle.atoms :
∀ {T : Type u_4} [inst : Fintype T] [inst_1 : MeasurableSpace T] [MeasurableSingletonClass T]
  (μ : MeasureTheory.Measure T) [MeasureTheory.IsProbabilityMeasure μ] (S : Set T),
  (∑ z, if z ∈ Sᶜ then μ.real {z} else 0) = μ.real Sᶜ
```

### `DPTheory.Distributed.Rectangle.mass_one` (`theorem`, L5072)

```lean
theorem DPTheory.Distributed.Rectangle.mass_one :
∀ {T : Type u_4} [inst : Fintype T] [inst_1 : MeasurableSpace T] [MeasurableSingletonClass T]
  (μ : MeasureTheory.Measure T) [MeasureTheory.IsProbabilityMeasure μ], ∑ z, μ.real {z} = 1
```

### `DPTheory.Distributed.Rectangle.rectangle` (`theorem`, L5083)

```lean
theorem DPTheory.Distributed.Rectangle.rectangle :
∀ {X : Type u_1} {R : Type u_2} {Z : Type u_3} [inst : MeasurableSpace R]
  [inst_1 : MeasurableSpace Z] [MeasurableSingletonClass Z] {n k : ℕ}
  (P : DPTheory.Paper14.BlackboardProtocol n k X R Z)
  (z : DPTheory.Distributed.Rectangle.Transcript n k Z) (D : Fin n → X),
  (P.transcriptMeasure D).real {z} = ∏ i, DPTheory.Distributed.Rectangle.w P z i (D i)
```

### `DPTheory.Distributed.Rectangle.iid_mass` (`theorem`, L5100)

```lean
theorem DPTheory.Distributed.Rectangle.iid_mass :
∀ {X : Type u_1} {R : Type u_2} {Z : Type u_3} [inst : Fintype X] [inst_1 : MeasurableSpace R]
  [inst_2 : MeasurableSpace Z] [MeasurableSingletonClass Z] {n k : ℕ}
  (P : DPTheory.Paper14.BlackboardProtocol n k X R Z) (p : X → ℝ),
  (∀ (x : X), 0 ≤ p x) →
    ∀ (z : DPTheory.Distributed.Rectangle.Transcript n k Z),
      (P.transcriptLaw p).real {z} = ∏ i, DPTheory.Distributed.Rectangle.meanW P p z i
```

### `DPTheory.Distributed.Rectangle.mix_eq` (`theorem`, L5114)

```lean
theorem DPTheory.Distributed.Rectangle.mix_eq :
∀ {X : Type u_1} {R : Type u_2} {Z : Type u_3} [inst : Fintype X] [inst_1 : MeasurableSpace R]
  [inst_2 : MeasurableSpace Z] [MeasurableSingletonClass Z] {n k : ℕ}
  (P : DPTheory.Paper14.BlackboardProtocol n k X R Z) (p : X → ℝ),
  ∑ x, p x = 1 →
    ∀ (i : Fin n) (x : X) (z : DPTheory.Distributed.Rectangle.Transcript n k Z),
      DPTheory.Distributed.Rectangle.mix P p i x z =
        DPTheory.Distributed.Rectangle.w P z i x *
          ∏ a ∈ Finset.univ.erase i, DPTheory.Distributed.Rectangle.meanW P p z a
```

### `DPTheory.Distributed.Rectangle.mix_mean` (`theorem`, L5133)

```lean
theorem DPTheory.Distributed.Rectangle.mix_mean :
∀ {X : Type u_1} {R : Type u_2} {Z : Type u_3} [inst : Fintype X] [inst_1 : MeasurableSpace R]
  [inst_2 : MeasurableSpace Z] [MeasurableSingletonClass Z] {n k : ℕ}
  (P : DPTheory.Paper14.BlackboardProtocol n k X R Z) (p : X → ℝ),
  (∀ (x : X), 0 ≤ p x) →
    ∑ x, p x = 1 →
      ∀ (i : Fin n) (z : DPTheory.Distributed.Rectangle.Transcript n k Z),
        ∑ x, p x * DPTheory.Distributed.Rectangle.mix P p i x z = (P.transcriptLaw p).real {z}
```

### `DPTheory.Distributed.Rectangle.mass_density` (`theorem`, L5145)

```lean
theorem DPTheory.Distributed.Rectangle.mass_density :
∀ {X : Type u_1} {R : Type u_2} {Z : Type u_3} [inst : Fintype X] [inst_1 : MeasurableSpace R]
  [inst_2 : MeasurableSpace Z] [MeasurableSingletonClass Z] {n k : ℕ}
  (P : DPTheory.Paper14.BlackboardProtocol n k X R Z) (p : X → ℝ),
  (∀ (x : X), 0 < p x) →
    ∑ x, p x = 1 →
      ∀ (i : Fin n) (z : DPTheory.Distributed.Rectangle.Transcript n k Z) (x : X),
        0 ≤ DPTheory.Distributed.Rectangle.density P p i z x ∧
          (P.transcriptLaw p).real {z} * DPTheory.Distributed.Rectangle.density P p i z x =
            DPTheory.Distributed.Rectangle.mix P p i x z
```

### `DPTheory.Distributed.Rectangle.normalized` (`theorem`, L5160)

```lean
theorem DPTheory.Distributed.Rectangle.normalized :
∀ {X : Type u_1} {R : Type u_2} {Z : Type u_3} [inst : Fintype X] [inst_1 : MeasurableSpace R]
  [inst_2 : MeasurableSpace Z] [MeasurableSingletonClass Z] {n k : ℕ}
  (P : DPTheory.Paper14.BlackboardProtocol n k X R Z) (p : X → ℝ),
  (∀ (x : X), 0 ≤ p x) →
    ∑ x, p x = 1 →
      ∀ (i : Fin n) (z : DPTheory.Distributed.Rectangle.Transcript n k Z),
        ∑ x, p x * DPTheory.Distributed.Rectangle.density P p i z x = 1
```

### `DPTheory.Distributed.Rectangle.total` (`theorem`, L5170)

```lean
theorem DPTheory.Distributed.Rectangle.total :
∀ {X : Type u_1} {R : Type u_2} {Z : Type u_3} [inst : Fintype X] [inst_1 : MeasurableSpace R]
  [inst_2 : MeasurableSpace Z] [inst_3 : Fintype Z] [MeasurableSingletonClass Z] {n k : ℕ}
  (P : DPTheory.Paper14.BlackboardProtocol n k X R Z) (p : X → ℝ),
  (∀ (x : X), 0 < p x) →
    ∑ x, p x = 1 →
      ∀ (q : X → ℝ),
        ∑ x, q x = 1 →
          ∀ (i : Fin n),
            ∑ z, (P.transcriptLaw p).real {z} * DPTheory.Distributed.Rectangle.ratio P p q i z = 1
```

### `DPTheory.Distributed.Rectangle.factor` (`theorem`, L5189)

```lean
theorem DPTheory.Distributed.Rectangle.factor :
∀ {X : Type u_1} {R : Type u_2} {Z : Type u_3} [inst : Fintype X] [inst_1 : MeasurableSpace R]
  [inst_2 : MeasurableSpace Z] [MeasurableSingletonClass Z] {n k : ℕ}
  (P : DPTheory.Paper14.BlackboardProtocol n k X R Z) (p : X → ℝ),
  (∀ (x : X), 0 ≤ p x) →
    ∑ x, p x = 1 →
      ∀ (q : X → ℝ),
        (∀ (x : X), 0 ≤ q x) →
          ∀ (z : DPTheory.Distributed.Rectangle.Transcript n k Z),
            (P.transcriptLaw p).real {z} ≠ 0 →
              (P.transcriptLaw p).real {z} * ∏ i, DPTheory.Distributed.Rectangle.ratio P p q i z =
                (P.transcriptLaw q).real {z}
```

### `DPTheory.Distributed.Rectangle.test_product` (`theorem`, L5203)

```lean
theorem DPTheory.Distributed.Rectangle.test_product :
∀ {n : ℕ} (r : Fin n → ℝ),
  (∀ (i : Fin n), 1 / 2 ≤ r i) →
    ∀ (b : ℝ), b = 0 ∨ b = 1 → 1 + b / 2 + ∑ i, (r i - 1 - 2 * (r i - 1) ^ 2) ≤ (1 + b) * ∏ i, r i
```

### `DPTheory.Distributed.Rectangle.change_measure` (`theorem`, L5227)

```lean
theorem DPTheory.Distributed.Rectangle.change_measure :
∀ {X : Type u_1} {R : Type u_2} {Z : Type u_3} [inst : Fintype X] [inst_1 : MeasurableSpace R]
  [inst_2 : MeasurableSpace Z] [inst_3 : Fintype Z] [MeasurableSingletonClass Z] {n k : ℕ}
  (P : DPTheory.Paper14.BlackboardProtocol n k X R Z) (p : X → ℝ),
  (∀ (x : X), 0 < p x) →
    ∑ x, p x = 1 →
      ∀ (q : X → ℝ),
        (∀ (x : X), 1 / 2 * p x ≤ q x) →
          ∑ x, q x = 1 →
            ∀ (S : Set (DPTheory.Distributed.Rectangle.Transcript n k Z)),
              (P.transcriptLaw q).real S ≤
                1 / 2 + (P.transcriptLaw p).real S / 2 +
                  2 * ∑ i, DPTheory.Distributed.Rectangle.energy P p q i
```

### `DPTheory.Distributed.Rectangle.mix_set` (`theorem`, L5278)

```lean
theorem DPTheory.Distributed.Rectangle.mix_set :
∀ {X : Type u_1} {R : Type u_2} {Z : Type u_3} [inst : Fintype X] [inst_1 : MeasurableSpace R]
  [inst_2 : MeasurableSpace Z] [MeasurableSingletonClass Z] {n k : ℕ}
  (P : DPTheory.Paper14.BlackboardProtocol n k X R Z) (p : X → ℝ),
  (∀ (x : X), 0 < p x) →
    ∑ x, p x = 1 →
      ∀ [inst_4 : DecidableEq X] {ε δ : ℝ},
        DPTheory.ProbApproxDP P.transcriptMeasure DPTheory.HammingAdj ε δ →
          ∀ (i : Fin n) (x y : X) (S : Finset (DPTheory.Distributed.Rectangle.Transcript n k Z)),
            ∑ z ∈ S, DPTheory.Distributed.Rectangle.mix P p i x z ≤
              Real.exp ε * ∑ z ∈ S, DPTheory.Distributed.Rectangle.mix P p i y z + δ
```

### `DPTheory.Distributed.Rectangle.tails` (`theorem`, L5321)

```lean
theorem DPTheory.Distributed.Rectangle.tails :
∀ {X : Type u_1} {R : Type u_2} {Z : Type u_3} [inst : Fintype X] [inst_1 : MeasurableSpace R]
  [inst_2 : MeasurableSpace Z] [inst_3 : Fintype Z] [MeasurableSingletonClass Z] {n k : ℕ}
  (P : DPTheory.Paper14.BlackboardProtocol n k X R Z) (p : X → ℝ),
  (∀ (x : X), 0 < p x) →
    ∑ x, p x = 1 →
      ∀ [inst_5 : DecidableEq X] {ε δ : ℝ},
        DPTheory.ProbApproxDP P.transcriptMeasure DPTheory.HammingAdj ε δ →
          ∀ (i : Fin n) (x : X),
            ∑ z,
                (P.transcriptLaw p).real {z} *
                  |DPTheory.Distributed.Rectangle.density P p i z x -
                      DPTheory.Distributed.Rectangle.clip ε
                        (DPTheory.Distributed.Rectangle.density P p i z x)| ≤
              2 * δ
```

### `DPTheory.Distributed.Rectangle.clip_sq` (`theorem`, L5379)

```lean
theorem DPTheory.Distributed.Rectangle.clip_sq :
∀ {ε r : ℝ},
  0 ≤ ε →
    0 ≤ r → (DPTheory.Distributed.Rectangle.clip ε r - 1) ^ 2 ≤ 4 * Real.sinh (ε / 2) ^ 2 * (r + 1)
```

### `DPTheory.Distributed.Rectangle.spectral` (`theorem`, L5400)

```lean
theorem DPTheory.Distributed.Rectangle.spectral :
∀ {d L : ℕ},
  2 ≤ L →
    4 * L ≤ d →
      ∀ (g : DPTheory.Paper14.StaircaseSample d → ℝ) {A : ℝ},
        ∑ x, DPTheory.Paper14.unifSampleProb d * (g x - 1) ^ 2 ≤ A →
          (↑(Fintype.card (Fin L ↪ Fin d)))⁻¹ *
              ∑ j,
                (∑ x,
                    (DPTheory.Paper14.truncProb j L x - DPTheory.Paper14.unifSampleProb d) * g x) ^
                  2 ≤
            3 / (8 * ↑L ^ 2 * ↑d) * A
```

### `DPTheory.Distributed.Rectangle.clipped_error` (`theorem`, L5438)

```lean
theorem DPTheory.Distributed.Rectangle.clipped_error :
∀ {d L : ℕ},
  2 ≤ L →
    ∀ (j : Fin L ↪ Fin d) (r g : DPTheory.Paper14.StaircaseSample d → ℝ),
      (∀ (x : DPTheory.Paper14.StaircaseSample d), 0 ≤ r x) →
        ∑ x, DPTheory.Distributed.Rectangle.base d x * r x = 1 →
          (∑ x, DPTheory.Paper14.truncProb j L x * r x - 1) ^ 2 ≤
            (∑ x, (DPTheory.Paper14.truncProb j L x - DPTheory.Paper14.unifSampleProb d) * g x) ^
                2 +
              ∑ x, DPTheory.Distributed.Rectangle.base d x * |r x - g x|
```

### `DPTheory.Distributed.Rectangle.energy_avg` (`theorem`, L5472)

```lean
theorem DPTheory.Distributed.Rectangle.energy_avg :
∀ {R : Type u_2} {Z : Type u_3} [inst : MeasurableSpace R] [inst_1 : MeasurableSpace Z]
  [inst_2 : Fintype Z] [MeasurableSingletonClass Z] {n k d L : ℕ},
  2 ≤ L →
    4 * L ≤ d →
      ∀ (B : DPTheory.Paper14.BlackboardProtocol n k (DPTheory.Paper14.StaircaseSample d) R Z)
        {ε δ : ℝ},
        DPTheory.ProbApproxDP B.transcriptMeasure DPTheory.HammingAdj ε δ →
          ∀ (i : Fin n),
            (↑(Fintype.card (Fin L ↪ Fin d)))⁻¹ *
                ∑ j,
                  DPTheory.Distributed.Rectangle.energy B (DPTheory.Distributed.Rectangle.base d)
                    (DPTheory.Paper14.truncProb j L) i ≤
              3 / (8 * ↑L ^ 2 * ↑d) * (8 * Real.sinh (ε / 2) ^ 2) + 2 * δ
```

### `DPTheory.Distributed.Rectangle.approx_avg` (`theorem`, L5523)

```lean
theorem DPTheory.Distributed.Rectangle.approx_avg :
∀ {R : Type u_2} {Z : Type u_3} [inst : MeasurableSpace R] [inst_1 : MeasurableSpace Z] [Fintype Z]
  [MeasurableSingletonClass Z] {n k d L : ℕ},
  2 ≤ L →
    4 * L ≤ d →
      ∀ (B : DPTheory.Paper14.BlackboardProtocol n k (DPTheory.Paper14.StaircaseSample d) R Z)
        {ε δ : ℝ},
        0 < ε →
          ↑n * δ ≤ 1 / 200 →
            DPTheory.ProbApproxDP B.transcriptMeasure DPTheory.HammingAdj ε δ →
              ∀ (est : DPTheory.Distributed.Rectangle.Transcript n k Z → (Fin d → Bool) → ℝ),
                2 / 3 ≤
                    (↑(Fintype.card (Fin L ↪ Fin d)))⁻¹ *
                      ∑ j,
                        (B.transcriptLaw (DPTheory.Paper14.truncProb j L)).real
                          {z | DPTheory.Paper14.excessSqRisk (est z) j < 1 / (8 * ↑L ^ 2)} →
                  ↑L ^ 2 / (96 * Real.sinh (ε / 2) ^ 2) * ↑d ≤ ↑n
```

### `DPTheory.Distributed.Rectangle.approx_arbitrary_rounds` (`theorem`, L5571)

```lean
theorem DPTheory.Distributed.Rectangle.approx_arbitrary_rounds :
∀ {R : Type u_2} {Z : Type u_3} [inst : MeasurableSpace R] [inst_1 : MeasurableSpace Z] [Fintype Z]
  [MeasurableSingletonClass Z] {n k d L : ℕ} {U : Type u_4} [inst_4 : MeasurableSpace U]
  (μ : MeasureTheory.Measure U) [MeasureTheory.IsProbabilityMeasure μ],
  2 ≤ L →
    4 * L ≤ d →
      ∀ (B : U → DPTheory.Paper14.BlackboardProtocol n k (DPTheory.Paper14.StaircaseSample d) R Z)
        {ε δ : ℝ},
        0 < ε →
          ↑n * δ ≤ 1 / 200 →
            (∀ (u : U), DPTheory.ProbApproxDP (B u).transcriptMeasure DPTheory.HammingAdj ε δ) →
              ∀ (est : U → DPTheory.Distributed.Rectangle.Transcript n k Z → (Fin d → Bool) → ℝ),
                (∀ (j : Fin L ↪ Fin d),
                    MeasureTheory.AEStronglyMeasurable
                      (fun u =>
                        ((B u).transcriptLaw (DPTheory.Paper14.truncProb j L)).real
                          {z | DPTheory.Paper14.excessSqRisk (est u z) j < 1 / (8 * ↑L ^ 2)})
                      μ) →
                  (∀ (j : Fin L ↪ Fin d),
                      2 / 3 ≤
                        ∫ (u : U),
                          ((B u).transcriptLaw (DPTheory.Paper14.truncProb j L)).real
                            {z | DPTheory.Paper14.excessSqRisk (est u z) j < 1 / (8 * ↑L ^ 2)} ∂μ) →
                    ↑L ^ 2 / (96 * Real.sinh (ε / 2) ^ 2) * ↑d ≤ ↑n
```

### `DPTheory.Distributed.Rectangle.arbitrary_rounds` (`theorem`, L5598)

```lean
theorem DPTheory.Distributed.Rectangle.arbitrary_rounds :
∀ {R : Type u_2} {Z : Type u_3} [inst : MeasurableSpace R] [inst_1 : MeasurableSpace Z] [Fintype Z]
  [MeasurableSingletonClass Z] {n k d L : ℕ} {U : Type u_4} [inst_4 : MeasurableSpace U]
  (μ : MeasureTheory.Measure U) [MeasureTheory.IsProbabilityMeasure μ],
  2 ≤ L →
    4 * L ≤ d →
      ∀ (B : U → DPTheory.Paper14.BlackboardProtocol n k (DPTheory.Paper14.StaircaseSample d) R Z)
        {ε : ℝ},
        0 < ε →
          (∀ (u : U), (B u).IsPureLDP ε) →
            ∀ (est : U → DPTheory.Distributed.Rectangle.Transcript n k Z → (Fin d → Bool) → ℝ),
              (∀ (j : Fin L ↪ Fin d),
                  MeasureTheory.AEStronglyMeasurable
                    (fun u =>
                      ((B u).transcriptLaw (DPTheory.Paper14.truncProb j L)).real
                        {z | DPTheory.Paper14.excessSqRisk (est u z) j < 1 / (8 * ↑L ^ 2)})
                    μ) →
                (∀ (j : Fin L ↪ Fin d),
                    2 / 3 ≤
                      ∫ (u : U),
                        ((B u).transcriptLaw (DPTheory.Paper14.truncProb j L)).real
                          {z | DPTheory.Paper14.excessSqRisk (est u z) j < 1 / (8 * ↑L ^ 2)} ∂μ) →
                  ↑L ^ 2 / (96 * Real.sinh (ε / 2) ^ 2) * ↑d ≤ ↑n
```

### `DPTheory.Distributed.Scalar.hit_mgf` (`theorem`, L5647)

```lean
theorem DPTheory.Distributed.Scalar.hit_mgf :
∀ {X : Type u_1} [inst : Fintype X] (p : PMF X) (x : X) {s q : ℝ},
  0 < q →
    q ≤ DPTheory.Paper13.pmfReal p x →
      |s| ≤ q →
        (DPTheory.Distributed.Packing.avg p fun y =>
            Real.exp (s * DPTheory.Distributed.Scalar.hit p x y)) ≤
          Real.exp (s + s ^ 2 / q)
```

### `DPTheory.Distributed.Scalar.condition` (`theorem`, L5667)

```lean
theorem DPTheory.Distributed.Scalar.condition :
∀ {n : ℕ} {X : Type u_1} [inst : Fintype X] (p : Fin n → PMF X) (i : Fin n) (r : PMF X)
  (F : (Fin n → X) → ℝ),
  (DPTheory.Distributed.Packing.avg r fun x =>
      DPTheory.Distributed.Packing.avg (DPTheory.Paper13.pmfPi p) fun y =>
        F (Function.update y i x)) =
    DPTheory.Distributed.Packing.avg (DPTheory.Paper13.pmfPi (Function.update p i r)) F
```

### `DPTheory.Distributed.Scalar.swap_weight` (`theorem`, L5696)

```lean
theorem DPTheory.Distributed.Scalar.swap_weight :
∀ {n : ℕ} {X : Type u_1} [inst : Fintype X] (p : Fin n → PMF X) (i j : Fin n),
  j ≠ i →
    ∀ (x u : X),
      (∀ (a : X), 0 < DPTheory.Paper13.pmfReal (p j) a) →
        ∀ (F : (Fin n → X) → ℝ),
          (∀ (y : Fin n → X), F (y ∘ ⇑(Equiv.swap i j)) = F y) →
            (DPTheory.Distributed.Packing.avg (DPTheory.Paper13.pmfPi p) fun y =>
                DPTheory.Distributed.Scalar.hit (p j) u (y j) * F (Function.update y i x)) =
              DPTheory.Distributed.Packing.avg (DPTheory.Paper13.pmfPi p) fun y =>
                DPTheory.Distributed.Scalar.hit (p j) x (y j) * F (Function.update y i u)
```

### `DPTheory.Distributed.Scalar.linear` (`theorem`, L5730)

```lean
theorem DPTheory.Distributed.Scalar.linear :
∀ {n : ℕ} {X : Type u_1} [inst : Fintype X] (p : Fin n → PMF X) (i : Fin n) (x : X)
  (F : (Fin n → X) → ℝ),
  (∀ (y : Fin n → X), 0 ≤ F y ∧ F y ≤ 1) →
    ∀ {s q c : ℝ},
      0 < q →
        (∀ (j : Fin n), q ≤ DPTheory.Paper13.pmfReal (p j) x) →
          |s| ≤ q →
            s *
                ((DPTheory.Distributed.Packing.avg (DPTheory.Paper13.pmfPi p) fun y =>
                    DPTheory.Distributed.Scalar.count p i x y * F y) -
                  ↑(n - 1) * c * DPTheory.Distributed.Packing.avg (DPTheory.Paper13.pmfPi p) F) ≤
              Real.exp (↑(n - 1) * (s + s ^ 2 / q - s * c))
```

### `DPTheory.Distributed.Scalar.blanket` (`theorem`, L5759)

```lean
theorem DPTheory.Distributed.Scalar.blanket :
∀ {n : ℕ} {X : Type u_1} [inst : Fintype X] (p r : Fin n → PMF X) (i : Fin n),
  (∀ (a : Fin n), a ≠ i → p a = r a) →
    ∀ (F : (Fin n → X) → ℝ),
      (∀ (j : Fin n) (y : Fin n → X), F (y ∘ ⇑(Equiv.swap i j)) = F y) →
        (∀ (y : Fin n → X), 0 ≤ F y ∧ F y ≤ 1) →
          ∀ {ε q δ : ℝ},
            0 < ε →
              ε ≤ 1 →
                0 < q →
                  (∀ (j : Fin n) (x : X), q ≤ DPTheory.Paper13.pmfReal (p j) x) →
                    16 ≤ ↑(n - 1) * q * ε →
                      2 * Real.exp (-(↑(n - 1) * q * ε ^ 2 / 36)) ≤ δ →
                        DPTheory.Distributed.Packing.avg (DPTheory.Paper13.pmfPi p) F ≤
                          Real.exp ε *
                              DPTheory.Distributed.Packing.avg (DPTheory.Paper13.pmfPi r) F +
                            δ
```

### `DPTheory.Distributed.Scalar.mix_range` (`theorem`, L5829)

```lean
theorem DPTheory.Distributed.Scalar.mix_range :
∀ {m : ℕ}, 2 ≤ m → 0 < DPTheory.Distributed.Scalar.mix m ∧ DPTheory.Distributed.Scalar.mix m ≤ 1 / 2
```

### `DPTheory.Distributed.Scalar.frac_range` (`theorem`, L5836)

```lean
theorem DPTheory.Distributed.Scalar.frac_range :
∀ {m : ℕ},
  2 ≤ m →
    ∀ (x : DPTheory.Distributed.Ball 1),
      0 ≤ DPTheory.Distributed.Scalar.frac m x ∧ DPTheory.Distributed.Scalar.frac m x ≤ 1
```

### `DPTheory.Distributed.Scalar.average` (`theorem`, L5868)

```lean
theorem DPTheory.Distributed.Scalar.average :
∀ {m : ℕ} (hm : 2 ≤ m) (x : DPTheory.Distributed.Ball 1)
  (f : DPTheory.Distributed.Scalar.Grid m → ℝ),
  DPTheory.Distributed.Packing.avg (DPTheory.Distributed.Scalar.channel hm x) f =
    (1 - DPTheory.Distributed.Scalar.mix m) *
        DPTheory.Distributed.Packing.avg (DPTheory.Distributed.Scalar.rounded hm x) f +
      DPTheory.Distributed.Scalar.mix m *
        DPTheory.Distributed.Packing.avg (DPTheory.Distributed.Scalar.uniform m) f
```

### `DPTheory.Distributed.Scalar.mean` (`theorem`, L5872)

```lean
theorem DPTheory.Distributed.Scalar.mean :
∀ {m : ℕ} (hm : 2 ≤ m) (x : DPTheory.Distributed.Ball 1),
  DPTheory.Distributed.Packing.avg (DPTheory.Distributed.Scalar.rounded hm x)
      DPTheory.Distributed.Scalar.val =
    ↑x 0
```

### `DPTheory.Distributed.Scalar.centered` (`theorem`, L5881)

```lean
theorem DPTheory.Distributed.Scalar.centered :
∀ {m : ℕ} (hm : 2 ≤ m) (x : DPTheory.Distributed.Ball 1),
  (DPTheory.Distributed.Packing.avg (DPTheory.Distributed.Scalar.channel hm x) fun y =>
      DPTheory.Distributed.Scalar.read y - ↑x 0) =
    0
```

### `DPTheory.Distributed.Scalar.rounded_error` (`theorem`, L5891)

```lean
theorem DPTheory.Distributed.Scalar.rounded_error :
∀ {m : ℕ} (hm : 2 ≤ m) (x : DPTheory.Distributed.Ball 1),
  (DPTheory.Distributed.Packing.avg (DPTheory.Distributed.Scalar.rounded hm x) fun z =>
      (DPTheory.Distributed.Scalar.val z - ↑x 0) ^ 2) ≤
    4 * DPTheory.Distributed.Scalar.mix m
```

### `DPTheory.Distributed.Scalar.variance` (`theorem`, L5908)

```lean
theorem DPTheory.Distributed.Scalar.variance :
∀ {m : ℕ} (hm : 2 ≤ m) (x : DPTheory.Distributed.Ball 1),
  (DPTheory.Distributed.Packing.avg (DPTheory.Distributed.Scalar.channel hm x) fun z =>
      (DPTheory.Distributed.Scalar.read z - ↑x 0) ^ 2) ≤
    32 * DPTheory.Distributed.Scalar.mix m
```

### `DPTheory.Distributed.Scalar.view_eq` (`theorem`, L5946)

```lean
theorem DPTheory.Distributed.Scalar.view_eq :
∀ {n m : ℕ} (D : Fin n → DPTheory.Distributed.Ball 1) (hm : 2 ≤ m),
  (DPTheory.Distributed.Scalar.protocol n hm).shuffleViewPMF D =
    PMF.map DPTheory.Distributed.Scalar.observe
      (DPTheory.Paper13.pmfPi fun i => DPTheory.Distributed.Scalar.channel hm (D i))
```

### `DPTheory.Distributed.Scalar.observe_swap` (`theorem`, L5955)

```lean
theorem DPTheory.Distributed.Scalar.observe_swap :
∀ {n m : ℕ} (i j : Fin n) (y : Fin n → DPTheory.Distributed.Scalar.Grid m),
  DPTheory.Distributed.Scalar.observe (y ∘ ⇑(Equiv.swap i j)) =
    DPTheory.Distributed.Scalar.observe y
```

### `DPTheory.Distributed.Scalar.private_view` (`theorem`, L5963)

```lean
theorem DPTheory.Distributed.Scalar.private_view :
∀ {n m : ℕ},
  1 ≤ n →
    ∀ (hm : 2 ≤ m) {ε δ : ℝ},
      0 < ε →
        ε ≤ 1 →
          16 ≤ ↑(n - 1) * DPTheory.Distributed.Scalar.floorMass m * ε →
            2 * Real.exp (-(↑(n - 1) * DPTheory.Distributed.Scalar.floorMass m * ε ^ 2 / 36)) ≤ δ →
              (DPTheory.Distributed.Scalar.protocol n hm).IsShuffleDP ε δ
```

### `DPTheory.Distributed.Scalar.error` (`theorem`, L5999)

```lean
theorem DPTheory.Distributed.Scalar.error :
∀ {n m : ℕ} (hm : 2 ≤ m) (D : Fin n → DPTheory.Distributed.Ball 1),
  (DPTheory.Distributed.Packing.avg
      (DPTheory.Paper13.pmfPi fun i => DPTheory.Distributed.Scalar.channel hm (D i)) fun y =>
      (∑ i, DPTheory.Distributed.Scalar.read (y i) - DPTheory.Distributed.target D 0) ^ 2) ≤
    32 * ↑n * DPTheory.Distributed.Scalar.mix m
```

### `DPTheory.Distributed.Scalar.instIsProbabilityMeasureVecOfNatNatAnalyze` (`theorem`, L6028)

```lean
theorem DPTheory.Distributed.Scalar.instIsProbabilityMeasureVecOfNatNatAnalyze :
∀ {n m : ℕ} (w : Unit)
  (h : DPTheory.Paper13.BoundedMultiset (DPTheory.Distributed.Scalar.Grid m) (n * 1)),
  MeasureTheory.IsProbabilityMeasure (DPTheory.Distributed.Scalar.analyze n w h)
```

### `DPTheory.Distributed.Scalar.single_error` (`theorem`, L6031)

```lean
theorem DPTheory.Distributed.Scalar.single_error :
∀ {n m : ℕ} (D : Fin n → DPTheory.Distributed.Ball 1),
  0 < n →
    ∀ (hm : 2 ≤ m),
      DPTheory.Distributed.singleRisk (DPTheory.Distributed.Scalar.protocol n hm)
          (DPTheory.Distributed.Scalar.analyze n) D ≤
        ENNReal.ofReal (32 * ↑n * DPTheory.Distributed.Scalar.mix m)
```

### `DPTheory.Distributed.Scalar.calibrated` (`theorem`, L6061)

```lean
theorem DPTheory.Distributed.Scalar.calibrated :
∀ {n : ℕ},
  2 ≤ n →
    ∀ {ε δ : ℝ},
      0 < ε →
        ε ≤ 1 →
          0 < δ →
            1 ≤ Real.log (2 / δ) →
              576 * Real.log (2 / δ) ≤ ↑(n - 1) * ε ^ 2 →
                have A := ↑(n - 1) * ε ^ 2 / (72 * Real.log (2 / δ));
                ∃ m,
                  ∃ (hm : 2 ≤ m),
                    (DPTheory.Distributed.Scalar.protocol n hm).IsShuffleDP ε δ ∧
                      ∀ (D : Fin n → DPTheory.Distributed.Ball 1),
                        DPTheory.Distributed.singleRisk (DPTheory.Distributed.Scalar.protocol n hm)
                            (DPTheory.Distributed.Scalar.analyze n) D ≤
                          ENNReal.ofReal (128 * ↑n / A ^ (2 / 3))
```

### `DPTheory.Distributed.Converse.present` (`theorem`, L6119)

```lean
theorem DPTheory.Distributed.Converse.present :
∀ {n : ℕ} {M : Type u_2} (z : DPTheory.Distributed.Converse.Symbol M)
  (y : Fin n → DPTheory.Distributed.Converse.Symbol M),
  ↑z ≤ ↑(DPTheory.Paper13.paddedShuffleHist y) ↔ ∃ i, z = y i
```

### `DPTheory.Distributed.Converse.miss_range` (`theorem`, L6134)

```lean
theorem DPTheory.Distributed.Converse.miss_range :
∀ {Y : Type u_3} [inst : Fintype Y] (p : PMF Y) (T : Set Y),
  0 ≤ DPTheory.Distributed.Converse.miss p T ∧ DPTheory.Distributed.Converse.miss p T ≤ 1
```

### `DPTheory.Distributed.Converse.absent_prob` (`theorem`, L6145)

```lean
theorem DPTheory.Distributed.Converse.absent_prob :
∀ {d n : ℕ} {W : Type u_1} {M : Type u_2} [inst : Fintype W] [inst_1 : Fintype M]
  [inst_2 : DecidableEq M]
  (P : DPTheory.Paper13.ShuffleProtocol (DPTheory.Distributed.Ball d) W M n 1)
  (D : Fin n → DPTheory.Distributed.Ball d) (T : W → Set (DPTheory.Distributed.Converse.Symbol M))
  (U : Set W),
  (P.paddedShuffleViewPMF D).toMeasure.real (DPTheory.Distributed.Converse.absent T U) =
    DPTheory.Distributed.Packing.avg P.publicCoin fun w =>
      if w ∈ U then ∏ i, DPTheory.Distributed.Converse.miss (P.paddedRandomizer i w (D i)) (T w)
      else 0
```

### `DPTheory.Distributed.Converse.power_bound` (`theorem`, L6175)

```lean
theorem DPTheory.Distributed.Converse.power_bound :
∀ {n : ℕ},
  160 ≤ n →
    ∀ {q : ℝ}, 1 - q ≤ DPTheory.Distributed.Converse.threshold n → 3 / 4 ≤ q ∧ 1 / ↑n ≤ q ^ (n - 1)
```

### `DPTheory.Distributed.Converse.test` (`theorem`, L6208)

```lean
theorem DPTheory.Distributed.Converse.test :
∀ {d n : ℕ} {W : Type u_1} {M : Type u_2} [inst : Fintype W] [inst_1 : Fintype M]
  [inst_2 : DecidableEq M]
  (P : DPTheory.Paper13.ShuffleProtocol (DPTheory.Distributed.Ball d) W M n 1),
  160 ≤ n →
    DPTheory.Distributed.Converse.Common P →
      ∀ {ε δ : ℝ},
        P.IsShuffleDP ε δ →
          ε ≤ 1 →
            δ ≤ 1 / ↑n ^ 2 →
              ∀ (i : Fin n) (x b : DPTheory.Distributed.Ball d)
                (T : W → Set (DPTheory.Distributed.Converse.Symbol M)),
                1 / 16 ≤
                  (DPTheory.Distributed.Packing.avg P.publicCoin fun w =>
                      DPTheory.Distributed.Converse.miss (P.paddedRandomizer i w x) (T w)) +
                    1 / DPTheory.Distributed.Converse.threshold n *
                      DPTheory.Distributed.Packing.avg P.publicCoin fun w =>
                        1 - DPTheory.Distributed.Converse.miss (P.paddedRandomizer i w b) (T w)
```

### `DPTheory.Distributed.Converse.mark_prod` (`theorem`, L6290)

```lean
theorem DPTheory.Distributed.Converse.mark_prod :
∀ {n : ℕ} {M : Type u_2} (r : ℝ) (T : Set (DPTheory.Distributed.Converse.Symbol M))
  (y : Fin n → DPTheory.Distributed.Converse.Symbol M),
  (Multiset.map (DPTheory.Distributed.Converse.mark r T)
        ↑(DPTheory.Paper13.paddedShuffleHist y)).prod =
    ∏ j, (1 + r * (1 - if y j ∈ T then 0 else 1))
```

### `DPTheory.Distributed.Converse.mark_avg` (`theorem`, L6308)

```lean
theorem DPTheory.Distributed.Converse.mark_avg :
∀ {d n : ℕ} {W : Type u_1} {M : Type u_2} [inst : Fintype W] [inst_1 : Fintype M]
  [inst_2 : DecidableEq M]
  (P : DPTheory.Paper13.ShuffleProtocol (DPTheory.Distributed.Ball d) W M n 1) (r : ℝ)
  (T : Set (DPTheory.Distributed.Converse.Symbol M)) (w : W)
  (D : Fin n → DPTheory.Distributed.Ball d),
  DPTheory.Distributed.Packing.avg (P.paddedShuffleViewPMF D)
      (DPTheory.Distributed.Converse.score r T w) =
    DPTheory.Paper13.pmfReal P.publicCoin w *
      ∏ j, (1 + r * (1 - DPTheory.Distributed.Converse.miss (P.paddedRandomizer j w (D j)) T))
```

### `DPTheory.Distributed.Converse.pure_test` (`theorem`, L6325)

```lean
theorem DPTheory.Distributed.Converse.pure_test :
∀ {d n : ℕ} {W : Type u_1} {M : Type u_2} [inst : Fintype W] [inst_1 : Fintype M]
  [inst_2 : DecidableEq M]
  (P : DPTheory.Paper13.ShuffleProtocol (DPTheory.Distributed.Ball d) W M n 1) {ε : ℝ},
  P.IsShuffleDP ε 0 →
    ∀ (i : Fin n) (x b : DPTheory.Distributed.Ball d)
      (T : W → Set (DPTheory.Distributed.Converse.Symbol M)),
      1 / 16 ≤
        (DPTheory.Distributed.Packing.avg P.publicCoin fun w =>
            DPTheory.Distributed.Converse.miss (P.paddedRandomizer i w x) (T w)) +
          1 / Real.exp (-ε) *
            DPTheory.Distributed.Packing.avg P.publicCoin fun w =>
              1 - DPTheory.Distributed.Converse.miss (P.paddedRandomizer i w b) (T w)
```

### `DPTheory.Distributed.Converse.prior_avg` (`theorem`, L6398)

```lean
theorem DPTheory.Distributed.Converse.prior_avg :
∀ {m : ℕ} [inst : NeZero m] (f : Fin m × Bool → ℝ),
  DPTheory.Distributed.Packing.avg (DPTheory.Distributed.Converse.prior m) f =
    (∑ i, f (i, true) + ∑ i, f (i, false)) / (2 * ↑m)
```

### `DPTheory.Distributed.Converse.decoder` (`theorem`, L6404)

```lean
theorem DPTheory.Distributed.Converse.decoder :
∀ {d n : ℕ} {W : Type u_1} {M : Type u_2} [inst : Fintype W] [inst_1 : Fintype M]
  [inst_2 : DecidableEq M]
  (P : DPTheory.Paper13.ShuffleProtocol (DPTheory.Distributed.Ball d) W M n 1) {m : ℕ}
  [inst_3 : NeZero m],
  160 ≤ n →
    ∀ {ε δ t : ℝ},
      P.IsShuffleDP ε δ →
        δ = 0 ∧ t = Real.exp (-ε) ∨
            DPTheory.Distributed.Converse.Common P ∧
              ε ≤ 1 ∧ δ ≤ 1 / ↑n ^ 2 ∧ t = DPTheory.Distributed.Converse.threshold n →
          ∀ (i : Fin n) (b : DPTheory.Distributed.Ball d) (c : Fin m → DPTheory.Distributed.Ball d)
            {s : ℝ},
            0 < s →
              4 * s ≤ ↑m * t →
                (∀ (a : DPTheory.Distributed.Vec d) (j k : Fin m),
                    DPTheory.Paper13.sqL2Dist d a ↑(c j) < s →
                      DPTheory.Paper13.sqL2Dist d a ↑(c k) < s → j = k) →
                  (∀ (a : DPTheory.Distributed.Vec d) (j : Fin m),
                      DPTheory.Paper13.sqL2Dist d a ↑(c j) < s →
                        1 / 4 ≤ DPTheory.Paper13.sqL2Dist d a ↑b) →
                    ∀ (g : W → DPTheory.Distributed.Converse.Symbol M → DPTheory.Distributed.Vec d),
                      s / 32 ≤
                        DPTheory.Distributed.Packing.avg P.publicCoin fun w =>
                          DPTheory.Distributed.Packing.avg (DPTheory.Distributed.Converse.prior m)
                            fun z =>
                            DPTheory.Distributed.Packing.avg
                              (P.paddedRandomizer i w (DPTheory.Distributed.Converse.alt b c z))
                              fun y =>
                              DPTheory.Paper13.sqL2Dist d (g w y)
                                ↑(DPTheory.Distributed.Converse.alt b c z)
```

### `DPTheory.Distributed.Converse.geometry` (`theorem`, L6490)

```lean
theorem DPTheory.Distributed.Converse.geometry :
∀ {d : ℕ},
  1 ≤ d →
    ∀ {a : ℝ},
      1 ≤ a →
        ∃ m b c,
          0 < m ∧
            a ^ d ≤ ↑m ∧
              (∀ (u : DPTheory.Distributed.Vec d) (j k : Fin m),
                  DPTheory.Paper13.sqL2Dist d u ↑(c j) < (1 / (8 * a)) ^ 2 →
                    DPTheory.Paper13.sqL2Dist d u ↑(c k) < (1 / (8 * a)) ^ 2 → j = k) ∧
                ∀ (u : DPTheory.Distributed.Vec d) (j : Fin m),
                  DPTheory.Paper13.sqL2Dist d u ↑(c j) < (1 / (8 * a)) ^ 2 →
                    1 / 4 ≤ DPTheory.Paper13.sqL2Dist d u ↑b
```

### `DPTheory.Distributed.Converse.low_dimensional` (`theorem`, L6522)

```lean
theorem DPTheory.Distributed.Converse.low_dimensional :
∀ {d n : ℕ} {W : Type u_1} {M : Type u_2} [inst : Fintype W] [inst_1 : Fintype M]
  [inst_2 : DecidableEq M]
  (P : DPTheory.Paper13.ShuffleProtocol (DPTheory.Distributed.Ball d) W M n 1),
  160 ≤ n →
    1 ≤ d →
      ∀ {ε δ t : ℝ},
        P.IsShuffleDP ε δ →
          δ = 0 ∧ t = Real.exp (-ε) ∨
              DPTheory.Distributed.Converse.Common P ∧
                ε ≤ 1 ∧ δ ≤ 1 / ↑n ^ 2 ∧ t = DPTheory.Distributed.Converse.threshold n →
            ∀ {a : ℝ},
              1 ≤ a →
                1 ≤ t * a ^ (d + 2) →
                  ∀
                    (A :
                      W →
                        DPTheory.Paper13.BoundedMultiset M (n * 1) →
                          MeasureTheory.Measure (DPTheory.Distributed.Vec d))
                    [∀ (w : W) (h : DPTheory.Paper13.BoundedMultiset M (n * 1)),
                        MeasureTheory.IsProbabilityMeasure (A w h)],
                    ∃ D,
                      ENNReal.ofReal (↑n / (2048 * a ^ 2)) ≤ DPTheory.Distributed.singleRisk P A D
```

### `DPTheory.Distributed.Converse.rate` (`theorem`, L6571)

```lean
theorem DPTheory.Distributed.Converse.rate :
∀ {d n : ℕ} {W : Type u_1} {M : Type u_2} [inst : Fintype W] [inst_1 : Fintype M]
  [inst_2 : DecidableEq M]
  (P : DPTheory.Paper13.ShuffleProtocol (DPTheory.Distributed.Ball d) W M n 1),
  160 ≤ n →
    1 ≤ d →
      DPTheory.Distributed.Converse.Common P →
        ∀ {ε δ : ℝ},
          P.IsShuffleDP ε δ →
            ε ≤ 1 →
              δ ≤ 1 / ↑n ^ 2 →
                ∀
                  (A :
                    W →
                      DPTheory.Paper13.BoundedMultiset M (n * 1) →
                        MeasureTheory.Measure (DPTheory.Distributed.Vec d))
                  [∀ (w : W) (h : DPTheory.Paper13.BoundedMultiset M (n * 1)),
                      MeasureTheory.IsProbabilityMeasure (A w h)],
                  ∃ D,
                    ENNReal.ofReal (↑n / (2048 * (4 * ↑n / Real.log ↑n) ^ (2 / ↑(d + 2)))) ≤
                      DPTheory.Distributed.singleRisk P A D
```

### `DPTheory.Distributed.scalar_two_sided` (`theorem`, L6607)

```lean
theorem DPTheory.Distributed.scalar_two_sided :
∀ {ε p : ℝ},
  0 < ε →
    ε ≤ 1 →
      2 ≤ p →
        ∀ᶠ (n : ℕ) in Filter.atTop,
          have δ := ↑n ^ (-p);
          have R := 4 * ↑n / Real.log ↑n;
          (∃ m,
              ∃ (hm : 2 ≤ m),
                DPTheory.Distributed.Converse.Common (DPTheory.Distributed.Scalar.protocol n hm) ∧
                  (DPTheory.Distributed.Scalar.protocol n hm).IsShuffleDP ε δ ∧
                    ∀ (D : Fin n → DPTheory.Distributed.Ball 1),
                      DPTheory.Distributed.singleRisk (DPTheory.Distributed.Scalar.protocol n hm)
                          (DPTheory.Distributed.Scalar.analyze n) D ≤
                        ENNReal.ofReal
                          (128 * (576 * (p + 1) / ε ^ 2) ^ (2 / 3) * ↑n / R ^ (2 / 3))) ∧
            ∀ {W M : Type} [inst : Fintype W] [inst_1 : Fintype M] [inst_2 : DecidableEq M]
              (P : DPTheory.Paper13.ShuffleProtocol (DPTheory.Distributed.Ball 1) W M n 1)
              (A :
                W →
                  DPTheory.Paper13.BoundedMultiset M (n * 1) →
                    MeasureTheory.Measure (DPTheory.Distributed.Vec 1))
              [∀ (w : W) (h : DPTheory.Paper13.BoundedMultiset M (n * 1)),
                  MeasureTheory.IsProbabilityMeasure (A w h)],
              DPTheory.Distributed.Converse.Common P →
                P.IsShuffleDP ε δ →
                  ∃ D,
                    ENNReal.ofReal (↑n / (2048 * R ^ (2 / 3))) ≤
                      DPTheory.Distributed.singleRisk P A D
```

### `DPTheory.Distributed.Information.ratio_log` (`theorem`, L6680)

```lean
theorem DPTheory.Distributed.Information.ratio_log :
∀ {a t : ℝ}, 1 ≤ t → a ≤ t → 1 ≤ t * a → a - 1 - (t - 1) ^ 2 ≤ Real.log a
```

### `DPTheory.Distributed.Information.local_ratio` (`theorem`, L6697)

```lean
theorem DPTheory.Distributed.Information.local_ratio :
∀ {X : Type u_1} {R : Type u_2} {Z : Type u_3} [inst : DecidableEq X] [inst_1 : MeasurableSpace R]
  [inst_2 : MeasurableSpace Z] [MeasurableSingletonClass Z] {n k : ℕ}
  (B : DPTheory.Paper14.BlackboardProtocol n k X R Z) {ε : ℝ},
  B.IsPureLDP ε →
    ∀ (D E : Fin n → X) (i : Fin n) (z : DPTheory.Distributed.Rectangle.Transcript n k Z),
      have a := (B.transcriptMeasure D).real {z};
      have b := (B.transcriptMeasure (Function.update D i (E i))).real {z};
      a ≤ Real.exp ε * b ∧ b ≤ Real.exp ε * a
```

### `DPTheory.Distributed.Information.factors` (`theorem`, L6717)

```lean
theorem DPTheory.Distributed.Information.factors :
∀ {X : Type u_1} {R : Type u_2} {Z : Type u_3} [inst : MeasurableSpace R]
  [inst_1 : MeasurableSpace Z] [MeasurableSingletonClass Z] {n k : ℕ}
  (B : DPTheory.Paper14.BlackboardProtocol n k X R Z) (D E : Fin n → X)
  (z : DPTheory.Distributed.Rectangle.Transcript n k Z),
  (B.transcriptMeasure D).real {z} ≠ 0 →
    ∏ i,
        (B.transcriptMeasure (Function.update D i (E i))).real {z} /
          (B.transcriptMeasure D).real {z} =
      (B.transcriptMeasure E).real {z} / (B.transcriptMeasure D).real {z}
```

### `DPTheory.Distributed.Information.event` (`theorem`, L6734)

```lean
theorem DPTheory.Distributed.Information.event :
∀ {X : Type u_1} {R : Type u_2} {Z : Type u_3} [inst : DecidableEq X] [inst_1 : MeasurableSpace R]
  [inst_2 : MeasurableSpace Z] [Fintype Z] [MeasurableSingletonClass Z] {n k : ℕ}
  (B : DPTheory.Paper14.BlackboardProtocol n k X R Z) {ε : ℝ},
  0 ≤ ε →
    B.IsPureLDP ε →
      ∀ (D E : Fin n → X) (S : Set (DPTheory.Distributed.Rectangle.Transcript n k Z)) {N : ℝ},
        1 ≤ N →
          Real.log N * (B.transcriptMeasure D).real S ≤
            N * (B.transcriptMeasure E).real S + ↑n * (Real.exp ε - 1) ^ 2
```

### `DPTheory.Distributed.Information.packing` (`theorem`, L6798)

```lean
theorem DPTheory.Distributed.Information.packing :
∀ {X : Type u_1} {R : Type u_2} {Z : Type u_3} [inst : DecidableEq X] [inst_1 : MeasurableSpace R]
  [inst_2 : MeasurableSpace Z] [Fintype Z] [MeasurableSingletonClass Z] {n k : ℕ} {J : Type u_4}
  {U : Type u_5} [inst_5 : Fintype J] [Nonempty J] [inst_7 : MeasurableSpace U]
  (μ : MeasureTheory.Measure U) [MeasureTheory.IsProbabilityMeasure μ]
  (P : U → DPTheory.Paper14.BlackboardProtocol n k X R Z) {ε : ℝ},
  0 ≤ ε →
    (∀ (u : U), (P u).IsPureLDP ε) →
      ∀ (D : U → J → Fin n → X) (E : Fin n → X)
        (S : U → J → Set (DPTheory.Distributed.Rectangle.Transcript n k Z)),
        (∀ (u : U), Pairwise fun i j => Disjoint (S u i) (S u j)) →
          (∀ (j : J), 2 / 3 ≤ ∫ (u : U), ((P u).transcriptMeasure (D u j)).real (S u j) ∂μ) →
            2 / 3 * Real.log ↑(Fintype.card J) ≤ 1 + ↑n * (Real.exp ε - 1) ^ 2
```

### `DPTheory.Distributed.Regression.coeff_gap` (`theorem`, L6835)

```lean
theorem DPTheory.Distributed.Regression.coeff_gap :
∀ {L : ℕ} {ρ : ℝ}, 0 < ρ → ρ ≤ 1 / 4 → ∀ {a b : ℕ}, a < b → b ≤ L → 2 * ρ ^ L < ρ ^ a - ρ ^ b
```

### `DPTheory.Distributed.Regression.order_separation` (`theorem`, L6845)

```lean
theorem DPTheory.Distributed.Regression.order_separation :
∀ {d L : ℕ} {ρ : ℝ},
  0 < ρ →
    ρ ≤ 1 / 4 →
      ∀ {j j' : Fin (L + 1) ↪ Fin d} {z : DPTheory.Distributed.Vec d},
        z ∈ DPTheory.Distributed.Regression.sqSet ρ j →
          z ∈ DPTheory.Distributed.Regression.sqSet ρ j' → j = j'
```

### `DPTheory.Distributed.Regression.sco_order_separation` (`theorem`, L6880)

```lean
theorem DPTheory.Distributed.Regression.sco_order_separation :
∀ {d L : ℕ},
  1 ≤ d →
    1 ≤ L →
      ∀ {ρ : ℝ},
        0 < ρ →
          ρ ≤ 1 / 4 →
            ∀ {j j' : Fin (L + 1) ↪ Fin d} {z : DPTheory.Distributed.Packing.E d},
              z ∈ DPTheory.Distributed.Regression.scoSet ρ j →
                z ∈ DPTheory.Distributed.Regression.scoSet ρ j' → j = j'
```

### `DPTheory.Distributed.Regression.information_lower` (`theorem`, L6899)

```lean
theorem DPTheory.Distributed.Regression.information_lower :
∀ {d n L k : ℕ} {U : Type u_1} {R : Type u_2} {Z : Type u_3} [inst : MeasurableSpace U]
  [inst_1 : MeasurableSpace R] [inst_2 : MeasurableSpace Z] [Fintype Z] [MeasurableSingletonClass Z]
  (μ : MeasureTheory.Measure U) [MeasureTheory.IsProbabilityMeasure μ]
  (P : U → DPTheory.Paper14.BlackboardProtocol n k (DPTheory.Distributed.Vec d × ℝ) R Z) {ε ρ : ℝ},
  0 ≤ ε →
    (∀ (u : U), (P u).IsPureLDP ε) →
      0 < ρ →
        ρ ≤ 1 / 4 →
          1 ≤ L →
            L + 1 ≤ d →
              ((∃ A,
                    ∀ (j : Fin (L + 1) ↪ Fin d),
                      2 / 3 ≤
                        DPTheory.Distributed.Regression.success μ P ρ j fun u =>
                          A u ⁻¹' DPTheory.Distributed.Regression.sqSet ρ j) ∨
                  ∃ A,
                    ∀ (j : Fin (L + 1) ↪ Fin d),
                      2 / 3 ≤
                        DPTheory.Distributed.Regression.success μ P ρ j fun u =>
                          A u ⁻¹' DPTheory.Distributed.Regression.scoSet ρ j) →
                2 / 3 * Real.log ↑(Fintype.card (Fin (L + 1) ↪ Fin d)) ≤
                  1 + ↑n * (Real.exp ε - 1) ^ 2
```

### `DPTheory.Distributed.Regression.scale_range` (`theorem`, L6932)

```lean
theorem DPTheory.Distributed.Regression.scale_range :
∀ {d : ℕ},
  4096 ≤ d →
    0 < DPTheory.Distributed.Regression.scale d ∧ DPTheory.Distributed.Regression.scale d ≤ 1 / 4
```

### `DPTheory.Distributed.Regression.scale_exponent` (`theorem`, L6942)

```lean
theorem DPTheory.Distributed.Regression.scale_exponent :
∀ {d q : ℕ},
  1 ≤ q → 1 ≤ d → ↑d / (DPTheory.Distributed.Regression.scale d ^ (q - 1)) ^ 2 = ↑d ^ ((↑q + 2) / 3)
```

### `DPTheory.Distributed.Regression.sample_size` (`theorem`, L6950)

```lean
theorem DPTheory.Distributed.Regression.sample_size :
∀ {d L k : ℕ},
  1 ≤ L →
    1 ≤ k →
      1 ≤ d →
        ∀ {ε : ℝ} (he : 0 < ε),
          ↑k * ↑d *
              ↑(DPTheory.Distributed.Regression.groupSize
                  (DPTheory.Distributed.Regression.privacyBias he)
                  (DPTheory.Distributed.Regression.scale d) L k d) ≤
            ↑k * ↑d +
              12800 * ↑k * Real.log (6 * ↑k * ↑d) *
                  ↑d ^ ((↑(DPTheory.Paper14.ceilDiv L k) + 2) / 3) /
                min ε 1 ^ 2
```

### `DPTheory.Distributed.Regression.calibrated_upper` (`theorem`, L6968)

```lean
theorem DPTheory.Distributed.Regression.calibrated_upper :
∀ {d L k : ℕ},
  2 ≤ L →
    1 ≤ k →
      4096 ≤ d →
        ∀ {ε : ℝ} (he : 0 < ε) (g₀ : Fin L ↪ Fin d),
          have ρ := DPTheory.Distributed.Regression.scale d;
          have m :=
            DPTheory.Distributed.Regression.groupSize
              (DPTheory.Distributed.Regression.privacyBias he) ρ L k d;
          have σ := ρ ^ (L - 1);
          have v := fun a => (1 / 2) • DPTheory.Distributed.Regression.sparse ρ a;
          ↑k * ↑d * ↑m ≤
              ↑k * ↑d +
                12800 * ↑k * Real.log (6 * ↑k * ↑d) *
                    ↑d ^ ((↑(DPTheory.Paper14.ceilDiv L k) + 2) / 3) /
                  min ε 1 ^ 2 ∧
            (∀ (t : ℕ) (g : Fin L ↪ Fin d) (i : Fin d),
                DPTheory.ProbPureDP
                  (fun s =>
                    (DPTheory.Distributed.Regression.cosineBit
                        (DPTheory.Distributed.Regression.privacyBias he)
                        (DPTheory.Distributed.Regression.phase ρ t g i s)).toMeasure)
                  (fun x x_1 => True) ε) ∧
              ∀ (j : Fin L ↪ Fin d),
                2 / 3 ≤
                  (DPTheory.Distributed.Regression.run
                          (DPTheory.Distributed.Regression.privacyBias he) ρ
                          (DPTheory.Paper14.ceilDiv L k) m g₀ j k).toMeasure.real
                    {a |
                      ‖v a‖ ≤ 1 ∧
                        DPTheory.Distributed.Regression.risk
                                (DPTheory.Distributed.Regression.weight ρ j) σ
                                (DPTheory.Distributed.Regression.weight ρ a) -
                              DPTheory.Distributed.Regression.risk
                                (DPTheory.Distributed.Regression.weight ρ j) σ
                                (DPTheory.Distributed.Regression.weight ρ j) =
                            0 ∧
                          DPTheory.Distributed.Regression.population
                                (DPTheory.Distributed.Regression.sparse ρ j) σ (v a) -
                              DPTheory.Distributed.Regression.population
                                (DPTheory.Distributed.Regression.sparse ρ j) σ (v j) =
                            0}
```

### `DPTheory.Distributed.Lattice.instNonemptyElemForallFinIntPoints` (`theorem`, L7038)

```lean
theorem DPTheory.Distributed.Lattice.instNonemptyElemForallFinIntPoints :
∀ (d : ℕ) (m : ℝ), Nonempty ↑(DPTheory.Distributed.Lattice.points d m)
```

### `DPTheory.Distributed.Lattice.l1` (`theorem`, L7043)

```lean
theorem DPTheory.Distributed.Lattice.l1 :
∀ {d : ℕ} {m : ℝ},
  2 ≤ m → ∀ (z : ↑(DPTheory.Distributed.Lattice.points d m)), ∑ i, |↑(↑z i)| ≤ 2 * ↑d * m
```

### `DPTheory.Distributed.Lattice.cardinality` (`theorem`, L7053)

```lean
theorem DPTheory.Distributed.Lattice.cardinality :
∀ {m : ℝ} (d : ℕ), 2 ≤ m → ↑(Fintype.card ↑(DPTheory.Distributed.Lattice.points d m)) ≤ (36 * m) ^ d
```

### `DPTheory.Distributed.Lattice.scale_sq` (`theorem`, L7107)

```lean
theorem DPTheory.Distributed.Lattice.scale_sq :
∀ (d : ℕ) (m : ℝ), DPTheory.Distributed.Lattice.scale d m ^ 2 = ↑d * m ^ 2
```

### `DPTheory.Distributed.Lattice.quant_mean` (`theorem`, L7115)

```lean
theorem DPTheory.Distributed.Lattice.quant_mean :
∀ (x : ℝ),
  (DPTheory.Distributed.Packing.avg (DPTheory.Distributed.Lattice.coin x) fun b =>
      ↑(DPTheory.Distributed.Lattice.quant x b)) =
    x
```

### `DPTheory.Distributed.Lattice.quant_error` (`theorem`, L7121)

```lean
theorem DPTheory.Distributed.Lattice.quant_error :
∀ (x : ℝ) (b : Bool), (↑(DPTheory.Distributed.Lattice.quant x b) - x) ^ 2 ≤ 1
```

### `DPTheory.Distributed.Lattice.mean` (`theorem`, L7145)

```lean
theorem DPTheory.Distributed.Lattice.mean :
∀ {d : ℕ} {m : ℝ} (hm : 2 ≤ m) (x : DPTheory.Distributed.Ball d) (i : Fin d),
  (DPTheory.Distributed.Packing.avg (DPTheory.Distributed.Lattice.rounded hm x) fun z =>
      DPTheory.Distributed.Lattice.val z i) =
    ↑x i
```

### `DPTheory.Distributed.Lattice.approx` (`theorem`, L7155)

```lean
theorem DPTheory.Distributed.Lattice.approx :
∀ {d : ℕ} {m : ℝ},
  1 ≤ d →
    ∀ (hm : 2 ≤ m) (x : DPTheory.Distributed.Ball d),
      (DPTheory.Distributed.Packing.avg (DPTheory.Distributed.Lattice.rounded hm x) fun z =>
          DPTheory.Paper13.sqL2Dist d (DPTheory.Distributed.Lattice.val z) ↑x) ≤
        1 / m ^ 2
```

### `DPTheory.Distributed.Lattice.mix_range` (`theorem`, L7174)

```lean
theorem DPTheory.Distributed.Lattice.mix_range :
∀ {m : ℝ},
  2 ≤ m → 0 < DPTheory.Distributed.Lattice.mix m ∧ DPTheory.Distributed.Lattice.mix m ≤ 1 / 2
```

### `DPTheory.Distributed.Lattice.average` (`theorem`, L7188)

```lean
theorem DPTheory.Distributed.Lattice.average :
∀ {d : ℕ} {m : ℝ} (hm : 2 ≤ m) (x : DPTheory.Distributed.Ball d)
  (f : ↑(DPTheory.Distributed.Lattice.points d m) → ℝ),
  DPTheory.Distributed.Packing.avg (DPTheory.Distributed.Lattice.channel hm x) f =
    (1 - DPTheory.Distributed.Lattice.mix m) *
        DPTheory.Distributed.Packing.avg (DPTheory.Distributed.Lattice.rounded hm x) f +
      DPTheory.Distributed.Lattice.mix m *
        DPTheory.Distributed.Packing.avg (DPTheory.Distributed.Lattice.uniform d m) f
```

### `DPTheory.Distributed.Lattice.centered` (`theorem`, L7195)

```lean
theorem DPTheory.Distributed.Lattice.centered :
∀ {d : ℕ} {m : ℝ} (hm : 2 ≤ m) (x : DPTheory.Distributed.Ball d) (i : Fin d),
  (DPTheory.Distributed.Packing.avg (DPTheory.Distributed.Lattice.channel hm x) fun y =>
      DPTheory.Distributed.Lattice.read i y - ↑x i) =
    0
```

### `DPTheory.Distributed.Lattice.variance` (`theorem`, L7205)

```lean
theorem DPTheory.Distributed.Lattice.variance :
∀ {d : ℕ} {m : ℝ} (hm : 2 ≤ m) (x : DPTheory.Distributed.Ball d) (i : Fin d),
  (DPTheory.Distributed.Packing.avg (DPTheory.Distributed.Lattice.channel hm x) fun z =>
      (DPTheory.Distributed.Lattice.read i z - ↑x i) ^ 2) ≤
    4 *
      DPTheory.Distributed.Packing.avg (DPTheory.Distributed.Lattice.channel hm x) fun z =>
        (DPTheory.Distributed.Lattice.val z i - ↑x i) ^ 2
```

### `DPTheory.Distributed.Lattice.total_variance` (`theorem`, L7223)

```lean
theorem DPTheory.Distributed.Lattice.total_variance :
∀ {d : ℕ} {m : ℝ},
  1 ≤ d →
    ∀ (hm : 2 ≤ m) (x : DPTheory.Distributed.Ball d),
      (∑ i,
          DPTheory.Distributed.Packing.avg (DPTheory.Distributed.Lattice.channel hm x) fun z =>
            (DPTheory.Distributed.Lattice.read i z - ↑x i) ^ 2) ≤
        44 * DPTheory.Distributed.Lattice.mix m
```

### `DPTheory.Distributed.Lattice.error` (`theorem`, L7245)

```lean
theorem DPTheory.Distributed.Lattice.error :
∀ {d n : ℕ} {m : ℝ},
  1 ≤ d →
    ∀ (hm : 2 ≤ m) (D : Fin n → DPTheory.Distributed.Ball d),
      (DPTheory.Distributed.Packing.avg
          (DPTheory.Paper13.pmfPi fun i => DPTheory.Distributed.Lattice.channel hm (D i)) fun y =>
          DPTheory.Paper13.sqL2Dist d (fun j => ∑ i, DPTheory.Distributed.Lattice.read j (y i))
            (DPTheory.Distributed.target D)) ≤
        44 * ↑n * DPTheory.Distributed.Lattice.mix m
```

### `DPTheory.Distributed.Lattice.view_eq` (`theorem`, L7281)

```lean
theorem DPTheory.Distributed.Lattice.view_eq :
∀ {d n : ℕ} {m : ℝ} (D : Fin n → DPTheory.Distributed.Ball d) (hm : 2 ≤ m),
  (DPTheory.Distributed.Lattice.protocol n d hm).shuffleViewPMF D =
    PMF.map DPTheory.Distributed.Lattice.observe
      (DPTheory.Paper13.pmfPi fun i => DPTheory.Distributed.Lattice.channel hm (D i))
```

### `DPTheory.Distributed.Lattice.observe_swap` (`theorem`, L7290)

```lean
theorem DPTheory.Distributed.Lattice.observe_swap :
∀ {d n : ℕ} {m : ℝ} (i j : Fin n) (y : Fin n → ↑(DPTheory.Distributed.Lattice.points d m)),
  DPTheory.Distributed.Lattice.observe (y ∘ ⇑(Equiv.swap i j)) =
    DPTheory.Distributed.Lattice.observe y
```

### `DPTheory.Distributed.Lattice.private_view` (`theorem`, L7298)

```lean
theorem DPTheory.Distributed.Lattice.private_view :
∀ {d n : ℕ} {m : ℝ},
  1 ≤ n →
    ∀ (hm : 2 ≤ m) {ε δ : ℝ},
      0 < ε →
        ε ≤ 1 →
          16 ≤ ↑(n - 1) * DPTheory.Distributed.Lattice.floorMass d m * ε →
            2 * Real.exp (-(↑(n - 1) * DPTheory.Distributed.Lattice.floorMass d m * ε ^ 2 / 36)) ≤
                δ →
              (DPTheory.Distributed.Lattice.protocol n d hm).IsShuffleDP ε δ
```

### `DPTheory.Distributed.Lattice.instIsProbabilityMeasureVecAnalyze` (`theorem`, L7339)

```lean
theorem DPTheory.Distributed.Lattice.instIsProbabilityMeasureVecAnalyze :
∀ {d n : ℕ} {m : ℝ} (w : Unit)
  (h : DPTheory.Paper13.BoundedMultiset (↑(DPTheory.Distributed.Lattice.points d m)) (n * 1)),
  MeasureTheory.IsProbabilityMeasure (DPTheory.Distributed.Lattice.analyze n w h)
```

### `DPTheory.Distributed.Lattice.single_error` (`theorem`, L7342)

```lean
theorem DPTheory.Distributed.Lattice.single_error :
∀ {d n : ℕ} {m : ℝ},
  1 ≤ d →
    ∀ (D : Fin n → DPTheory.Distributed.Ball d),
      0 < n →
        ∀ (hm : 2 ≤ m),
          DPTheory.Distributed.singleRisk (DPTheory.Distributed.Lattice.protocol n d hm)
              (DPTheory.Distributed.Lattice.analyze n) D ≤
            ENNReal.ofReal (44 * ↑n * DPTheory.Distributed.Lattice.mix m)
```

### `DPTheory.Distributed.Lattice.calibrated` (`theorem`, L7372)

```lean
theorem DPTheory.Distributed.Lattice.calibrated :
∀ {d n : ℕ} {m : ℝ},
  2 ≤ n →
    1 ≤ d →
      ∀ {ε δ : ℝ},
        0 < ε →
          ε ≤ 1 →
            0 < δ →
              1 ≤ Real.log (2 / δ) →
                ∀ (hm : 2 ≤ m),
                  36 * Real.log (2 / δ) * (36 * m) ^ (d + 2) ≤ ↑(n - 1) * ε ^ 2 →
                    (DPTheory.Distributed.Lattice.protocol n d hm).IsShuffleDP ε δ ∧
                      ∀ (D : Fin n → DPTheory.Distributed.Ball d),
                        DPTheory.Distributed.singleRisk
                            (DPTheory.Distributed.Lattice.protocol n d hm)
                            (DPTheory.Distributed.Lattice.analyze n) D ≤
                          ENNReal.ofReal (44 * ↑n / m ^ 2)
```

### `DPTheory.Distributed.common_low_two_sided` (`theorem`, L7400)

```lean
theorem DPTheory.Distributed.common_low_two_sided :
∀ {ε p : ℝ},
  0 < ε →
    ε ≤ 1 →
      2 ≤ p →
        ∀ᶠ (n : ℕ) in Filter.atTop,
          ∀ (d : ℕ),
            1 ≤ d →
              ↑d ≤ Real.log ↑n →
                have δ := ↑n ^ (-p);
                have R := 4 * ↑n / Real.log ↑n;
                have C := 288 * (p + 1) / ε ^ 2;
                have rate := ↑n / R ^ (2 / ↑(d + 2));
                (∃ M x x_1 P A,
                    (∀ (w : Unit) (h : DPTheory.Paper13.BoundedMultiset M (n * 1)),
                        MeasureTheory.IsProbabilityMeasure (A w h)) ∧
                      DPTheory.Distributed.Converse.Common P ∧
                        P.IsShuffleDP ε δ ∧
                          ∀ (D : Fin n → DPTheory.Distributed.Ball d),
                            DPTheory.Distributed.singleRisk P A D ≤
                              ENNReal.ofReal (10 ^ 9 * C * rate)) ∧
                  ∀ {W M : Type} [inst : Fintype W] [inst_1 : Fintype M] [inst_2 : DecidableEq M]
                    (P : DPTheory.Paper13.ShuffleProtocol (DPTheory.Distributed.Ball d) W M n 1)
                    (A :
                      W →
                        DPTheory.Paper13.BoundedMultiset M (n * 1) →
                          MeasureTheory.Measure (DPTheory.Distributed.Vec d))
                    [∀ (w : W) (h : DPTheory.Paper13.BoundedMultiset M (n * 1)),
                        MeasureTheory.IsProbabilityMeasure (A w h)],
                    DPTheory.Distributed.Converse.Common P →
                      P.IsShuffleDP ε δ →
                        ∃ D, ENNReal.ofReal (rate / 2048) ≤ DPTheory.Distributed.singleRisk P A D
```

### `DPTheory.Distributed.Lattice.pure_view` (`theorem`, L7532)

```lean
theorem DPTheory.Distributed.Lattice.pure_view :
∀ {d n : ℕ} {m : ℝ},
  1 ≤ n →
    ∀ (hm : 2 ≤ m) {ε : ℝ},
      0 ≤ ε →
        (36 * m) ^ (d + 2) ≤ Real.exp ε →
          (DPTheory.Distributed.Lattice.protocol n d hm).IsShuffleDP ε 0
```

### `DPTheory.Distributed.pure_large_two_sided` (`theorem`, L7589)

```lean
theorem DPTheory.Distributed.pure_large_two_sided :
∀ {d n : ℕ},
  160 ≤ n →
    1 ≤ d →
      ∀ {ε : ℝ},
        0 ≤ ε →
          72 ≤ Real.exp (ε / ↑(d + 2)) →
            have a := Real.exp (ε / ↑(d + 2));
            (∃ m,
                ∃ (hm : 2 ≤ m),
                  DPTheory.Distributed.Converse.Common
                      (DPTheory.Distributed.Lattice.protocol n d hm) ∧
                    (DPTheory.Distributed.Lattice.protocol n d hm).IsShuffleDP ε 0 ∧
                      ∀ (D : Fin n → DPTheory.Distributed.Ball d),
                        DPTheory.Distributed.singleRisk
                            (DPTheory.Distributed.Lattice.protocol n d hm)
                            (DPTheory.Distributed.Lattice.analyze n) D ≤
                          ENNReal.ofReal (57024 * ↑n / a ^ 2)) ∧
              ∀ {W M : Type} [inst : Fintype W] [inst_1 : Fintype M] [inst_2 : DecidableEq M]
                (P : DPTheory.Paper13.ShuffleProtocol (DPTheory.Distributed.Ball d) W M n 1)
                (A :
                  W →
                    DPTheory.Paper13.BoundedMultiset M (n * 1) →
                      MeasureTheory.Measure (DPTheory.Distributed.Vec d))
                [∀ (w : W) (h : DPTheory.Paper13.BoundedMultiset M (n * 1)),
                    MeasureTheory.IsProbabilityMeasure (A w h)],
                P.IsShuffleDP ε 0 →
                  ∃ D, ENNReal.ofReal (↑n / (2048 * a ^ 2)) ≤ DPTheory.Distributed.singleRisk P A D
```

### `DPTheory.Distributed.multi_all_dimensions_upper` (`theorem`, L7620)

```lean
theorem DPTheory.Distributed.multi_all_dimensions_upper :
∀ {d n : ℕ},
  160 ≤ n →
    1 ≤ d →
      ∀ {ε δ : ℝ},
        0 < ε →
          ε ≤ 1 →
            0 < δ →
              δ ≤ 1 / ↑n ^ 2 →
                ∃ Q A,
                  ((Q = fun x => MeasureTheory.Measure.dirac 0) ∨
                      ∃ μ B,
                        MeasureTheory.IsProbabilityMeasure μ ∧
                          Q = fun D =>
                            MeasureTheory.Measure.map (DPTheory.Distributed.view B D) μ) ∧
                    DPTheory.ProbApproxDP Q DPTheory.HammingAdj ε δ ∧
                      Measurable A ∧
                        ∀ (D : Fin n → DPTheory.Distributed.Ball d),
                          ∫⁻ (y : DPTheory.Distributed.Hist d),
                              ENNReal.ofReal
                                (DPTheory.Paper13.sqL2Dist d (A y)
                                  (DPTheory.Distributed.target D)) ∂Q D ≤
                            ENNReal.ofReal
                              (520 * min (↑n ^ 2) (↑d * min (↑d) (Real.log (1 / δ)) / ε ^ 2))
```

### `DPTheory.Distributed.single_high_lower` (`theorem`, L7658)

```lean
theorem DPTheory.Distributed.single_high_lower :
∀ {d n : ℕ} {W : Type u_1} {M : Type u_2} [inst : Fintype W] [inst_1 : Fintype M]
  [inst_2 : DecidableEq M],
  160 ≤ n →
    Real.log ↑n ≤ ↑d →
      ∀ (P : DPTheory.Paper13.ShuffleProtocol (DPTheory.Distributed.Ball d) W M n 1)
        (A :
          W →
            DPTheory.Paper13.BoundedMultiset M (n * 1) →
              MeasureTheory.Measure (DPTheory.Distributed.Vec d))
        [∀ (w : W) (h : DPTheory.Paper13.BoundedMultiset M (n * 1)),
            MeasureTheory.IsProbabilityMeasure (A w h)]
        {ε δ : ℝ},
        P.IsShuffleDP ε δ →
          ε ≤ 1 →
            δ ≤ 1 / ↑n ^ 2 →
              ∃ D,
                ENNReal.ofReal (min (↑n ^ 2) (↑n * ↑d / Real.log ↑n) / 10000000) ≤
                  DPTheory.Distributed.singleRisk P A D
```

### `DPTheory.Distributed.single_high_two_sided` (`theorem`, L7699)

```lean
theorem DPTheory.Distributed.single_high_two_sided :
∀ {ε p : ℝ},
  0 < ε →
    ε ≤ 1 →
      2 ≤ p →
        ∀ᶠ (n : ℕ) in Filter.atTop,
          ∀ (d : ℕ),
            Real.log ↑n ≤ ↑d →
              have δ := ↑n ^ (-p);
              have rate := min (↑n ^ 2) (↑n * ↑d / Real.log ↑n);
              (∃ M x x_1 P A,
                  (∀ (w : Unit) (h : DPTheory.Paper13.BoundedMultiset M (n * 1)),
                      MeasureTheory.IsProbabilityMeasure (A w h)) ∧
                    DPTheory.Distributed.Converse.Common P ∧
                      P.IsShuffleDP ε δ ∧
                        ∀ (D : Fin n → DPTheory.Distributed.Ball d),
                          DPTheory.Distributed.singleRisk P A D ≤ ENNReal.ofReal (138240 * rate)) ∧
                ∀ {W M : Type} [inst : Fintype W] [inst_1 : Fintype M] [inst_2 : DecidableEq M]
                  (P : DPTheory.Paper13.ShuffleProtocol (DPTheory.Distributed.Ball d) W M n 1)
                  (A :
                    W →
                      DPTheory.Paper13.BoundedMultiset M (n * 1) →
                        MeasureTheory.Measure (DPTheory.Distributed.Vec d))
                  [∀ (w : W) (h : DPTheory.Paper13.BoundedMultiset M (n * 1)),
                      MeasureTheory.IsProbabilityMeasure (A w h)],
                  P.IsShuffleDP ε δ →
                    ∃ D, ENNReal.ofReal (rate / 10000000) ≤ DPTheory.Distributed.singleRisk P A D
```

### `DPTheory.Distributed.central_saturation` (`theorem`, L7742)

```lean
theorem DPTheory.Distributed.central_saturation :
∀ {d n : ℕ} {Y : Type u_1} [inst : MeasurableSpace Y],
  160 ≤ n →
    1 ≤ d →
      ∀ {ε δ : ℝ},
        0 < δ →
          δ ≤ 1 / ↑n ^ 2 →
            ↑n * ε ≤ ↑d →
              ↑n * ε ≤ Real.log (1 / δ) →
                ∀ (Q : (Fin n → DPTheory.Distributed.Ball d) → MeasureTheory.Measure Y),
                  DPTheory.ProbApproxDP Q DPTheory.HammingAdj ε δ →
                    ∀ (A : Y → DPTheory.Distributed.Vec d),
                      Measurable A →
                        ∃ D,
                          ENNReal.ofReal (↑n ^ 2 / 524288) ≤
                            ∫⁻ (y : Y),
                              ENNReal.ofReal
                                (DPTheory.Paper13.sqL2Dist d (A y)
                                  (DPTheory.Distributed.target D)) ∂Q D
```

### `DPTheory.Distributed.multi_extended_lower` (`theorem`, L7766)

```lean
theorem DPTheory.Distributed.multi_extended_lower :
∀ {d n : ℕ} {Y : Type u_1} [inst : MeasurableSpace Y],
  160 ≤ n →
    1 ≤ d →
      ∀ {ε δ : ℝ},
        0 < ε →
          ε ≤ 1 →
            0 < δ →
              δ ≤ 1 / ↑n ^ 2 →
                ↑d ≤ ↑n * ε ∨ ↑n * ε ≤ Real.log (1 / δ) →
                  ∀ (Q : (Fin n → DPTheory.Distributed.Ball d) → MeasureTheory.Measure Y),
                    DPTheory.ProbApproxDP Q DPTheory.HammingAdj ε δ →
                      ∀ (A : Y → DPTheory.Distributed.Vec d),
                        Measurable A →
                          ∃ D,
                            ENNReal.ofReal
                                (min (↑n ^ 2) (↑d * min (↑d) (Real.log (1 / δ)) / ε ^ 2) / 524288) ≤
                              ∫⁻ (y : Y),
                                ENNReal.ofReal
                                  (DPTheory.Paper13.sqL2Dist d (A y)
                                    (DPTheory.Distributed.target D)) ∂Q D
```

## 3. Compiled Non-Vacuity Witnesses (14)

### `DPTheory.Distributed.shuffle_witness` (`theorem`, L1046)

```lean
theorem DPTheory.Distributed.shuffle_witness :
have N := 2 ^ 40;
have D := 20000;
have δ := 1 / ↑N ^ 2;
(∃ B v,
    DPTheory.ProbApproxDP (DPTheory.Distributed.law B v) DPTheory.HammingAdj 1 δ ∧
      ∀ (X : Fin N → DPTheory.Distributed.Ball D),
        DPTheory.Distributed.sumRisk B v X ≤ ENNReal.ofReal (5 * 10 ^ 8)) ∧
  (∀ {W M : Type} [inst : Fintype W] [inst_1 : Fintype M] [inst_2 : DecidableEq M]
      (P : DPTheory.Paper13.ShuffleProtocol (DPTheory.Distributed.Ball D) W M N 1)
      (A :
        W →
          DPTheory.Paper13.BoundedMultiset M (N * 1) →
            MeasureTheory.Measure (DPTheory.Distributed.Vec D))
      [∀ (w : W) (h : DPTheory.Paper13.BoundedMultiset M (N * 1)),
          MeasureTheory.IsProbabilityMeasure (A w h)],
      P.IsShuffleDP 1 δ → ∃ X, ENNReal.ofReal (10 ^ 12) ≤ DPTheory.Distributed.singleRisk P A X) ∧
    ENNReal.ofReal (5 * 10 ^ 8) < ENNReal.ofReal (10 ^ 12)
```

### `DPTheory.Distributed.reps_witness` (`theorem`, L1085)

```lean
theorem DPTheory.Distributed.reps_witness :
DPTheory.Distributed.repetitions 2 262144 ≤ 32768
```

### `DPTheory.Distributed.two_round_witness` (`theorem`, L1096)

```lean
theorem DPTheory.Distributed.two_round_witness :
(∀ (S : Finset (Fin 262144)),
    DPTheory.ProbPureDP (fun x => (DPTheory.Distributed.bit S x).toMeasure) (fun x x_1 => True)
      (Real.log 2)) ∧
  ∀ (j : Fin 2 ↪ Fin 262144),
    2 / 3 ≤
      ((DPTheory.Distributed.transcript DPTheory.Distributed.two_round_witness._proof_1 j 32768
              2).toMeasure
          {h |
            DPTheory.Paper14.excessSqRisk (DPTheory.Distributed.predictor h) j <
              1 / (8 * ↑2 ^ 2)}).toReal
```

### `DPTheory.Distributed.one_round_sequential_witness` (`theorem`, L1104)

```lean
theorem DPTheory.Distributed.one_round_sequential_witness :
∀ {n : ℕ} {𝒰 : Type u_1} {𝒵 : Type u_2} [inst : MeasurableSpace 𝒰] (μ_U : MeasureTheory.Measure 𝒰)
  [MeasureTheory.IsProbabilityMeasure μ_U] [inst_2 : MeasurableSpace 𝒵] [StandardBorelSpace 𝒵]
  (prot : 𝒰 → DPTheory.Paper14.SeqLDPProtocol n 1 (DPTheory.Paper14.StaircaseSample 262144) 𝒵)
  {δ : ℝ},
  0 ≤ δ →
    ↑n * δ ≤ 1 / 100 →
      (∀ (u : 𝒰) (t : Fin 1) (i : Fin n) (h : Fin ↑t → Fin n → 𝒵),
          DPTheory.ProbApproxDP ((prot u).Q t i h) (fun x x_1 => True) (Real.log 2) δ) →
        ∀ (est : 𝒰 → (Fin 1 → Fin n → 𝒵) → (Fin 262144 → Bool) → ℝ),
          (∀ (u : 𝒰) (j : Fin 2 ↪ Fin 262144),
              MeasurableSet {z | DPTheory.Paper14.excessSqRisk (est u z) j < 1 / (8 * ↑2 ^ 2)}) →
            (∀ (j : Fin 2 ↪ Fin 262144),
                MeasureTheory.AEStronglyMeasurable
                  (fun u =>
                    (((prot u).transcriptLaw (DPTheory.Paper14.truncProb j 2))
                        {z | DPTheory.Paper14.excessSqRisk (est u z) j < 1 / (8 * ↑2 ^ 2)}).toReal)
                  μ_U) →
              (∀ (j : Fin 2 ↪ Fin 262144),
                  2 / 3 ≤
                    ∫ (u : 𝒰),
                      (((prot u).transcriptLaw (DPTheory.Paper14.truncProb j 2))
                          {z |
                            DPTheory.Paper14.excessSqRisk (est u z) j <
                              1 / (8 * ↑2 ^ 2)}).toReal ∂μ_U) →
                2 * 262144 * 32768 < n
```

### `DPTheory.Distributed.one_round_blackboard_witness` (`theorem`, L1128)

```lean
theorem DPTheory.Distributed.one_round_blackboard_witness :
∀ {n : ℕ} {𝒰 : Type u_1} {ℛ : Type u_2} {𝒵 : Type u_3} [inst : MeasurableSpace 𝒰]
  (μ_U : MeasureTheory.Measure 𝒰) [MeasureTheory.IsProbabilityMeasure μ_U]
  [inst_2 : MeasurableSpace ℛ] [inst_3 : MeasurableSpace 𝒵] [StandardBorelSpace 𝒵] [Nonempty 𝒵]
  (prot :
    𝒰 → DPTheory.Paper14.BlackboardProtocol n 1 (DPTheory.Paper14.StaircaseSample 262144) ℛ 𝒵),
  (∀ (u : 𝒰), DPTheory.ProbPureDP (prot u).transcriptMeasure DPTheory.HammingAdj (Real.log 2)) →
    ∀ (est : 𝒰 → (Fin 1 → Fin n → 𝒵) → (Fin 262144 → Bool) → ℝ),
      (∀ (u : 𝒰) (j : Fin 2 ↪ Fin 262144),
          MeasurableSet {z | DPTheory.Paper14.excessSqRisk (est u z) j < 1 / (8 * ↑2 ^ 2)}) →
        (∀ (j : Fin 2 ↪ Fin 262144),
            MeasureTheory.AEStronglyMeasurable
              (fun u =>
                (((prot u).transcriptLaw (DPTheory.Paper14.truncProb j 2))
                    {z | DPTheory.Paper14.excessSqRisk (est u z) j < 1 / (8 * ↑2 ^ 2)}).toReal)
              μ_U) →
          (∀ (j : Fin 2 ↪ Fin 262144),
              2 / 3 ≤
                ∫ (u : 𝒰),
                  (((prot u).transcriptLaw (DPTheory.Paper14.truncProb j 2))
                      {z |
                        DPTheory.Paper14.excessSqRisk (est u z) j <
                          1 / (8 * ↑2 ^ 2)}).toReal ∂μ_U) →
            2 * 262144 * 32768 < n
```

### `DPTheory.Distributed.boundary_witness` (`theorem`, L1777)

```lean
theorem DPTheory.Distributed.boundary_witness :
have N := 2 ^ 60;
have δ := ↑N ^ (-2);
4 < DPTheory.Distributed.gapFactor N 1 2 ^ 2 ∧
  ∃ B v,
    DPTheory.ProbApproxDP (DPTheory.Distributed.law B v) DPTheory.HammingAdj 1 δ ∧
      ∃ D,
        ∀ (X : Fin N → DPTheory.Distributed.Ball 60),
          ENNReal.ofReal (DPTheory.Distributed.gapFactor N 1 2 ^ 2) *
              DPTheory.Distributed.sumRisk B v X ≤
            DPTheory.Distributed.singleRisk (DPTheory.Distributed.rrBall N)
              (DPTheory.Distributed.rrAnalyze N) D
```

### `DPTheory.Distributed.multi_witness` (`theorem`, L2944)

```lean
theorem DPTheory.Distributed.multi_witness :
have N := 2 ^ 40;
have D := 20000;
have δ := 1 / ↑N ^ 2;
∃ B v,
  DPTheory.ProbApproxDP (DPTheory.Distributed.law B v) DPTheory.HammingAdj 1 δ ∧
    (∃ X, ENNReal.ofReal 12 ≤ DPTheory.Distributed.sumRisk B v X) ∧
      (∀ (X : Fin N → DPTheory.Distributed.Ball D),
          DPTheory.Distributed.sumRisk B v X ≤ ENNReal.ofReal (5 * 10 ^ 8)) ∧
        ∀ {W M : Type} [inst : Fintype W] [inst_1 : Fintype M] [inst_2 : DecidableEq M]
          (P : DPTheory.Paper13.ShuffleProtocol (DPTheory.Distributed.Ball D) W M N 1)
          (A :
            W →
              DPTheory.Paper13.BoundedMultiset M (N * 1) →
                MeasureTheory.Measure (DPTheory.Distributed.Vec D))
          [∀ (w : W) (h : DPTheory.Paper13.BoundedMultiset M (N * 1)),
              MeasureTheory.IsProbabilityMeasure (A w h)],
          P.IsShuffleDP 1 δ →
            ∃ Y,
              ∀ (X : Fin N → DPTheory.Distributed.Ball D),
                DPTheory.Distributed.sumRisk B v X < DPTheory.Distributed.singleRisk P A Y
```

### `DPTheory.Distributed.regression_witness` (`theorem`, L2983)

```lean
theorem DPTheory.Distributed.regression_witness :
∃ j j',
  j 0 = j' 0 ∧
    j 1 ≠ j' 1 ∧
      (∀ (w : DPTheory.Distributed.Vec 4096),
          ¬∀ a ∈ {j, j'},
              DPTheory.Distributed.Regression.risk
                    (DPTheory.Distributed.Regression.weight (1 / 4) a) (1 / 4) w -
                  DPTheory.Distributed.Regression.risk
                    (DPTheory.Distributed.Regression.weight (1 / 4) a) (1 / 4)
                    (DPTheory.Distributed.Regression.weight (1 / 4) a) <
                1 / 64) ∧
        ∀ (w : DPTheory.Distributed.Packing.E 4096),
          ‖w‖ ≤ 1 →
            ¬∀ a ∈ {j, j'},
                DPTheory.Distributed.Regression.population
                      (DPTheory.Distributed.Regression.sparse (1 / 4) a) (1 / 4) w -
                    DPTheory.Distributed.Regression.population
                      (DPTheory.Distributed.Regression.sparse (1 / 4) a) (1 / 4)
                      ((1 / 2) • DPTheory.Distributed.Regression.sparse (1 / 4) a) <
                  1 / 4096000
```

### `DPTheory.Distributed.three_round_witness` (`theorem`, L3068)

```lean
theorem DPTheory.Distributed.three_round_witness :
(∀ (S : Finset (Fin 1073741824)),
    DPTheory.ProbPureDP (fun x => (DPTheory.Distributed.bit S x).toMeasure) (fun x x_1 => True)
      (Real.log 2)) ∧
  ∀ (j : Fin 3 ↪ Fin 1073741824),
    2 / 3 ≤
      ((DPTheory.Distributed.transcript DPTheory.Distributed.three_round_witness._proof_1 j 131072
              3).toMeasure
          {h |
            DPTheory.Paper14.excessSqRisk (DPTheory.Distributed.predictor h) j <
              1 / (8 * ↑3 ^ 2)}).toReal
```

### `DPTheory.Distributed.gaussian_recovery_witness` (`theorem`, L3584)

```lean
theorem DPTheory.Distributed.gaussian_recovery_witness :
∀ (g₀ j : Fin 2 ↪ Fin 4096),
  2 / 3 ≤
    (DPTheory.Distributed.Regression.run
            ⟨1, DPTheory.Distributed.gaussian_recovery_witness._proof_1⟩ (1 / 4) 1 204800 g₀ j
            2).toMeasure.real
      {j}
```

### `DPTheory.Distributed.two_sided_witness` (`theorem`, L4423)

```lean
theorem DPTheory.Distributed.two_sided_witness :
have N := ⌈Real.exp 10000⌉₊;
have δ := ↑N ^ (-2);
have P := DPTheory.Distributed.SignTuple.protocol N 12000 1;
P.IsShuffleDP 1 δ ∧
  (∃ D,
      ENNReal.ofReal (10 ^ 12) ≤
        DPTheory.Distributed.singleRisk P (DPTheory.Distributed.SignTuple.analyze N) D) ∧
    (∀ (D : Fin N → DPTheory.Distributed.Ball 12000),
        DPTheory.Distributed.singleRisk P (DPTheory.Distributed.SignTuple.analyze N) D ≤
          ENNReal.ofReal (108000 * ↑N)) ∧
      ∃ B v,
        DPTheory.ProbApproxDP (DPTheory.Distributed.law B v) DPTheory.HammingAdj 1 δ ∧
          (∃ D, ENNReal.ofReal 3000 ≤ DPTheory.Distributed.sumRisk B v D) ∧
            ∀ (D : Fin N → DPTheory.Distributed.Ball 12000),
              DPTheory.Distributed.sumRisk B v D ≤ ENNReal.ofReal (10 ^ 11)
```

### `DPTheory.Distributed.scalar_multi_witness` (`theorem`, L5022)

```lean
theorem DPTheory.Distributed.scalar_multi_witness :
∀ {n : ℕ},
  160 ≤ n →
    ∃ μ B,
      MeasureTheory.IsProbabilityMeasure μ ∧
        DPTheory.ProbApproxDP (fun D => MeasureTheory.Measure.map (DPTheory.Distributed.view B D) μ)
            DPTheory.HammingAdj 1 (1 / ↑n ^ 2) ∧
          (∀ (D : Fin n → DPTheory.Distributed.Ball 1),
              ∫⁻ (h : Fin 1 → ℤ),
                  ENNReal.ofReal
                    (DPTheory.Paper13.sqL2Dist 1 (DPTheory.Distributed.decode n B h)
                      (DPTheory.Distributed.target
                        D)) ∂MeasureTheory.Measure.map (DPTheory.Distributed.view B D) μ ≤
                520) ∧
            ∃ D,
              ENNReal.ofReal (1 / 524288) ≤
                ∫⁻ (h : Fin 1 → ℤ),
                  ENNReal.ofReal
                    (DPTheory.Paper13.sqL2Dist 1 (DPTheory.Distributed.decode n B h)
                      (DPTheory.Distributed.target
                        D)) ∂MeasureTheory.Measure.map (DPTheory.Distributed.view B D) μ
```

### `DPTheory.Distributed.long_blackboard_witness` (`theorem`, L5616)

```lean
theorem DPTheory.Distributed.long_blackboard_witness :
∀ {n : ℕ} {U : Type u_1} {R : Type u_2} {Z : Type u_3} [inst : MeasurableSpace U]
  [inst_1 : MeasurableSpace R] [inst_2 : MeasurableSpace Z] [Fintype Z] [MeasurableSingletonClass Z]
  (μ : MeasureTheory.Measure U) [MeasureTheory.IsProbabilityMeasure μ]
  (B : U → DPTheory.Paper14.BlackboardProtocol n 267 (DPTheory.Paper14.StaircaseSample 4096) R Z)
  {δ : ℝ},
  ↑n * δ ≤ 1 / 200 →
    (∀ (u : U), DPTheory.ProbApproxDP (B u).transcriptMeasure DPTheory.HammingAdj (Real.log 2) δ) →
      ∀ (est : U → DPTheory.Distributed.Rectangle.Transcript n 267 Z → (Fin 4096 → Bool) → ℝ),
        (∀ (j : Fin 267 ↪ Fin 4096),
            MeasureTheory.AEStronglyMeasurable
              (fun u =>
                ((B u).transcriptLaw (DPTheory.Paper14.truncProb j 267)).real
                  {z | DPTheory.Paper14.excessSqRisk (est u z) j < 1 / (8 * ↑267 ^ 2)})
              μ) →
          (∀ (j : Fin 267 ↪ Fin 4096),
              2 / 3 ≤
                ∫ (u : U),
                  ((B u).transcriptLaw (DPTheory.Paper14.truncProb j 267)).real
                    {z | DPTheory.Paper14.excessSqRisk (est u z) j < 1 / (8 * ↑267 ^ 2)} ∂μ) →
            24333312 ≤ n
```

### `DPTheory.Distributed.gaussian_information_witness` (`theorem`, L6996)

```lean
theorem DPTheory.Distributed.gaussian_information_witness :
∀ {n : ℕ} {U : Type u_1} {R : Type u_2} {Z : Type u_3} [inst : MeasurableSpace U]
  [inst_1 : MeasurableSpace R] [inst_2 : MeasurableSpace Z] [Fintype Z] [MeasurableSingletonClass Z]
  {k : ℕ} (μ : MeasureTheory.Measure U) [MeasureTheory.IsProbabilityMeasure μ]
  (P : U → DPTheory.Paper14.BlackboardProtocol n k (DPTheory.Distributed.Vec 4096 × ℝ) R Z),
  (∀ (u : U), (P u).IsPureLDP (Real.log (101 / 100))) →
    ((∃ A,
          ∀ (j : Fin 2 ↪ Fin 4096),
            2 / 3 ≤
              DPTheory.Distributed.Regression.success μ P (1 / 4) j fun u =>
                A u ⁻¹' DPTheory.Distributed.Regression.sqSet (1 / 4) j) ∨
        ∃ A,
          ∀ (j : Fin 2 ↪ Fin 4096),
            2 / 3 ≤
              DPTheory.Distributed.Regression.success μ P (1 / 4) j fun u =>
                A u ⁻¹' DPTheory.Distributed.Regression.scoSet (1 / 4) j) →
      96000 ≤ n
```

## 4. Negative-Control / Anti-Gaming Theorems (6)

### `DPTheory.Distributed.reject_zero` (`theorem`, L991)

```lean
theorem DPTheory.Distributed.reject_zero :
∀ (ε δ : ℝ),
  ¬DPTheory.ProbPureDP (fun x => 0) (fun x x_1 => True) ε ∧
    ¬DPTheory.ProbApproxDP (fun x => 0) (fun x x_1 => True) ε δ
```

### `DPTheory.Distributed.reject_identity` (`theorem`, L997)

```lean
theorem DPTheory.Distributed.reject_identity :
∀ {n : ℕ},
  1 ≤ n →
    ∀ (ε δ : ℝ),
      δ < 1 →
        ¬(DPTheory.Paper13.noiselessIdShuffleProtocol n).IsShuffleDP ε δ ∧
          ¬DPTheory.ProbApproxDP (fun x => MeasureTheory.Measure.dirac x) (fun x x_1 => True) ε δ
```

### `DPTheory.Distributed.reject_blind_sum` (`theorem`, L1004)

```lean
theorem DPTheory.Distributed.reject_blind_sum :
∀ {d : ℕ} (n : ℕ),
  1 ≤ d →
    ∀ (μ : MeasureTheory.Measure (DPTheory.Distributed.Vec d))
      [MeasureTheory.IsProbabilityMeasure μ],
      ∃ D,
        ENNReal.ofReal (↑n ^ 2) ≤
          ∫⁻ (u : DPTheory.Distributed.Vec d),
            ENNReal.ofReal (DPTheory.Paper13.sqL2Dist d u (DPTheory.Distributed.target D)) ∂μ
```

### `DPTheory.Distributed.reject_blind` (`theorem`, L1025)

```lean
theorem DPTheory.Distributed.reject_blind :
∀ {d L : ℕ},
  2 ≤ L →
    4 * L ≤ d →
      ∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
        [MeasureTheory.IsProbabilityMeasure μ] (est : Ω → (Fin d → Bool) → ℝ),
        (∀ (j : Fin L ↪ Fin d),
            MeasurableSet {z | DPTheory.Paper14.excessSqRisk (est z) j < 1 / (8 * ↑L ^ 2)}) →
          ¬∀ (j : Fin L ↪ Fin d),
              2 / 3 ≤ (μ {z | DPTheory.Paper14.excessSqRisk (est z) j < 1 / (8 * ↑L ^ 2)}).toReal
```

### `DPTheory.Distributed.reject_blind_regression` (`theorem`, L3654)

```lean
theorem DPTheory.Distributed.reject_blind_regression :
∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure μ] (sq : Ω → DPTheory.Distributed.Vec 4096)
  (sco : Ω → DPTheory.Distributed.Packing.E 4096),
  (∀ (z : Ω), ‖sco z‖ ≤ 1) →
    have S := fun j =>
      {z |
        DPTheory.Distributed.Regression.risk (DPTheory.Distributed.Regression.weight (1 / 4) j)
              (1 / 4) (sq z) -
            DPTheory.Distributed.Regression.risk (DPTheory.Distributed.Regression.weight (1 / 4) j)
              (1 / 4) (DPTheory.Distributed.Regression.weight (1 / 4) j) <
          1 / 64};
    have T := fun j =>
      {z |
        DPTheory.Distributed.Regression.population
              (DPTheory.Distributed.Regression.sparse (1 / 4) j) (1 / 4) (sco z) -
            DPTheory.Distributed.Regression.population
              (DPTheory.Distributed.Regression.sparse (1 / 4) j) (1 / 4)
              ((1 / 2) • DPTheory.Distributed.Regression.sparse (1 / 4) j) <
          1 / 4096000};
    (∀ (j : Fin 2 ↪ Fin 4096), MeasurableSet (S j)) →
      (∀ (j : Fin 2 ↪ Fin 4096), MeasurableSet (T j)) →
        (¬∀ (j : Fin 2 ↪ Fin 4096), 2 / 3 ≤ μ.real (S j)) ∧
          ¬∀ (j : Fin 2 ↪ Fin 4096), 2 / 3 ≤ μ.real (T j)
```

### `DPTheory.Distributed.reject_fixed_profile` (`theorem`, L4629)

```lean
theorem DPTheory.Distributed.reject_fixed_profile :
∀ {ε δ : ℝ},
  δ < 1 →
    DPTheory.ProbPureDP DPTheory.Distributed.silentPeer.transcriptMeasure DPTheory.HammingAdj 0 ∧
      ¬DPTheory.Distributed.Environment.Private DPTheory.Distributed.silentPeer ε δ
```

## 5. Index of Remaining Public Declarations (1)

| Line | Kind | Declaration |
|---:|---|---|
| L7026 | `def` | `DPTheory.Distributed.Lattice.instFintypeElemForallFinIntPoints` |
