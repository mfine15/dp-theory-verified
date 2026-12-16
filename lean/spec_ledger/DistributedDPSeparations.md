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
| Headline Transitive Local Defs Included | 70 / 70 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 14 |
| Negative-Control / Anti-Gaming Theorems | 6 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (143)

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

### `DPTheory.Distributed.Converse.miss` (`def`, L6132)

```lean
def DPTheory.Distributed.Converse.miss :
{Y : Type u_3} → [Fintype Y] → PMF Y → Set Y → ℝ
:=
fun {Y} [Fintype Y] p T => DPTheory.Distributed.Packing.avg p fun y => if y ∈ T then 0 else 1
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

### `DPTheory.Distributed.Converse.prior` (`def`, L6393)

```lean
def DPTheory.Distributed.Converse.prior :
(m : ℕ) → [NeZero m] → PMF (Fin m × Bool)
:=
fun m [NeZero m] =>
  DPTheory.Paper13.jointPMF (DPTheory.Paper13.uniformFintypePMF (Fin m)) fun x =>
    DPTheory.Paper13.uniformFintypePMF Bool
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

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (20)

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

## 5. Index of Remaining Public Declarations (319)

| Line | Kind | Declaration |
|---:|---|---|
| L191 | `theorem` | `DPTheory.Distributed.coord` |
| L195 | `theorem` | `DPTheory.Distributed.encode_range` |
| L208 | `theorem` | `DPTheory.Distributed.encode_err` |
| L215 | `theorem` | `DPTheory.Distributed.encode_norm_sq` |
| L229 | `theorem` | `DPTheory.Distributed.encode_norm` |
| L234 | `theorem` | `DPTheory.Distributed.sensitivity_sq` |
| L260 | `theorem` | `DPTheory.Distributed.sensitivity` |
| L270 | `theorem` | `DPTheory.Distributed.instIsProbabilityMeasureVecNoise` |
| L276 | `theorem` | `DPTheory.Distributed.exists_cap` |
| L293 | `theorem` | `DPTheory.Distributed.jitter_bound` |
| L306 | `theorem` | `DPTheory.Distributed.jitter_meas` |
| L312 | `def` | `DPTheory.Distributed.reports` |
| L317 | `theorem` | `DPTheory.Distributed.finite_cap` |
| L331 | `theorem` | `DPTheory.Distributed.view_is_shuffle` |
| L342 | `theorem` | `DPTheory.Distributed.view_meas` |
| L347 | `theorem` | `DPTheory.Distributed.instIsProbabilityMeasureForallFinIntLaw` |
| L350 | `theorem` | `DPTheory.Distributed.second_moment` |
| L368 | `theorem` | `DPTheory.Distributed.deterministic_error` |
| L401 | `theorem` | `DPTheory.Distributed.noise_error_of_bound` |
| L426 | `theorem` | `DPTheory.Distributed.noise_error` |
| L433 | `theorem` | `DPTheory.Distributed.multi_error` |
| L440 | `theorem` | `DPTheory.Distributed.shift_map` |
| L449 | `theorem` | `DPTheory.Distributed.post_meas` |
| L453 | `theorem` | `DPTheory.Distributed.compare_noise` |
| L481 | `theorem` | `DPTheory.Distributed.compare` |
| L487 | `theorem` | `DPTheory.Distributed.cap_noise` |
| L510 | `theorem` | `DPTheory.Distributed.finite_noise_privacy` |
| L516 | `theorem` | `DPTheory.Distributed.multi_upper_sq` |
| L541 | `theorem` | `DPTheory.Distributed.multi_upper` |
| L553 | `def` | `DPTheory.Distributed.corner` |
| L556 | `def` | `DPTheory.Distributed.restrictCube` |
| L561 | `theorem` | `DPTheory.Distributed.restrict_private` |
| L581 | `theorem` | `DPTheory.Distributed.single_lower` |
| L617 | `theorem` | `DPTheory.Distributed.local_private` |
| L634 | `theorem` | `DPTheory.Distributed.mix_true` |
| L663 | `theorem` | `DPTheory.Distributed.next_set` |
| L677 | `theorem` | `DPTheory.Distributed.prefix_mem` |
| L680 | `theorem` | `DPTheory.Distributed.extension` |
| L703 | `theorem` | `DPTheory.Distributed.answer_rate` |
| L719 | `def` | `DPTheory.Distributed.tailProb` |
| L721 | `theorem` | `DPTheory.Distributed.vote_error` |
| L758 | `theorem` | `DPTheory.Distributed.batch_error` |
| L808 | `theorem` | `DPTheory.Distributed.correct_state` |
| L814 | `theorem` | `DPTheory.Distributed.step_ok` |
| L822 | `theorem` | `DPTheory.Distributed.failure_step` |
| L844 | `theorem` | `DPTheory.Distributed.path_error` |
| L863 | `theorem` | `DPTheory.Distributed.read_prefix` |
| L879 | `theorem` | `DPTheory.Distributed.correct_predictor` |
| L887 | `theorem` | `DPTheory.Distributed.repetitions_bound` |
| L903 | `theorem` | `DPTheory.Distributed.staircase_upper` |
| L929 | `theorem` | `DPTheory.Distributed.two_steps` |
| L1041 | `theorem` | `DPTheory.Distributed.log_two_le_one` |
| L1162 | `theorem` | `DPTheory.Distributed.Packing.exists_euclidean_packing` |
| L1291 | `theorem` | `DPTheory.Distributed.Packing.as_sq` |
| L1294 | `theorem` | `DPTheory.Distributed.Packing.packed_card` |
| L1316 | `theorem` | `DPTheory.Distributed.Packing.packed` |
| L1338 | `theorem` | `DPTheory.Distributed.Packing.centered` |
| L1347 | `theorem` | `DPTheory.Distributed.Packing.zero_product` |
| L1364 | `theorem` | `DPTheory.Distributed.Packing.cross_zero` |
| L1380 | `theorem` | `DPTheory.Distributed.Packing.tensor` |
| L1416 | `theorem` | `DPTheory.Distributed.Packing.vector_tensor` |
| L1428 | `theorem` | `DPTheory.Distributed.Packing.avg_mono` |
| L1432 | `theorem` | `DPTheory.Distributed.Packing.avg_comm` |
| L1438 | `theorem` | `DPTheory.Distributed.Packing.avg_sum` |
| L1443 | `theorem` | `DPTheory.Distributed.Packing.avg_pi` |
| L1448 | `theorem` | `DPTheory.Distributed.Packing.avg_map` |
| L1464 | `theorem` | `DPTheory.Distributed.Packing.product_risk` |
| L1489 | `theorem` | `DPTheory.Distributed.Packing.avg_const` |
| L1492 | `theorem` | `DPTheory.Distributed.Packing.avg_sub` |
| L1496 | `theorem` | `DPTheory.Distributed.Packing.avg_scale` |
| L1503 | `theorem` | `DPTheory.Distributed.Packing.decoder_risk` |
| L1562 | `theorem` | `DPTheory.Distributed.Packing.avg_joint` |
| L1571 | `theorem` | `DPTheory.Distributed.Packing.histogram` |
| L1586 | `theorem` | `DPTheory.Distributed.Packing.risk_bridge` |
| L1613 | `theorem` | `DPTheory.Distributed.Packing.exists_avg_ge` |
| L1621 | `theorem` | `DPTheory.Distributed.Packing.boundary` |
| L1668 | `theorem` | `DPTheory.Distributed.log_ge_one` |
| L1674 | `theorem` | `DPTheory.Distributed.single_full_range` |
| L1702 | `theorem` | `DPTheory.Distributed.gap_identity` |
| L1759 | `theorem` | `DPTheory.Distributed.rrBall_private` |
| L1773 | `theorem` | `DPTheory.Distributed.instIsProbabilityMeasureVecOfNatNatRrAnalyze` |
| L1820 | `theorem` | `DPTheory.Distributed.execute_iid` |
| L1826 | `theorem` | `DPTheory.Distributed.pointwise_mix` |
| L1840 | `theorem` | `DPTheory.Distributed.product_one` |
| L1852 | `theorem` | `DPTheory.Distributed.source_bound` |
| L1873 | `theorem` | `DPTheory.Distributed.snoc_bound` |
| L1886 | `theorem` | `DPTheory.Distributed.execute_bound` |
| L1901 | `theorem` | `DPTheory.Distributed.transcript_private` |
| L1915 | `theorem` | `DPTheory.Distributed.gap_unbounded` |
| L1934 | `theorem` | `DPTheory.Distributed.staircase_hierarchy` |
| L1982 | `theorem` | `DPTheory.Distributed.Blocks.test` |
| L2012 | `theorem` | `DPTheory.Distributed.Blocks.resample` |
| L2025 | `def` | `DPTheory.Distributed.Blocks.liftPoint` |
| L2036 | `theorem` | `DPTheory.Distributed.Blocks.readPoint` |
| L2046 | `def` | `DPTheory.Distributed.Blocks.zeroPoint` |
| L2048 | `def` | `DPTheory.Distributed.Blocks.db` |
| L2052 | `theorem` | `DPTheory.Distributed.Blocks.readDB` |
| L2062 | `theorem` | `DPTheory.Distributed.Blocks.edit` |
| L2080 | `theorem` | `DPTheory.Distributed.Blocks.many_failures` |
| L2187 | `theorem` | `DPTheory.Distributed.central_blocks` |
| L2212 | `theorem` | `DPTheory.Distributed.multi_lower` |
| L2258 | `theorem` | `DPTheory.Distributed.zero_budget_lower` |
| L2322 | `theorem` | `DPTheory.Distributed.capped_lower` |
| L2333 | `theorem` | `DPTheory.Distributed.target_sq` |
| L2345 | `theorem` | `DPTheory.Distributed.single_saturation_upper` |
| L2363 | `theorem` | `DPTheory.Distributed.single_zero_budget` |
| L2375 | `theorem` | `DPTheory.Distributed.blackboard_through_266` |
| L2419 | `theorem` | `DPTheory.Distributed.hellinger_split` |
| L2460 | `theorem` | `DPTheory.Distributed.Regression.isotropic` |
| L2488 | `theorem` | `DPTheory.Distributed.Regression.risk_formula` |
| L2502 | `theorem` | `DPTheory.Distributed.Regression.excess` |
| L2513 | `theorem` | `DPTheory.Distributed.Regression.weight_norm` |
| L2525 | `theorem` | `DPTheory.Distributed.Regression.weight_bound` |
| L2574 | `theorem` | `DPTheory.Distributed.Regression.huber_dual` |
| L2582 | `theorem` | `DPTheory.Distributed.Regression.huber_attained` |
| L2593 | `theorem` | `DPTheory.Distributed.Regression.huber_diff` |
| L2604 | `theorem` | `DPTheory.Distributed.Regression.weighted_geometry` |
| L2646 | `theorem` | `DPTheory.Distributed.Regression.huber_even` |
| L2648 | `theorem` | `DPTheory.Distributed.Regression.sym_nonneg` |
| L2652 | `theorem` | `DPTheory.Distributed.Regression.sym_bound` |
| L2684 | `theorem` | `DPTheory.Distributed.Regression.normal_cos` |
| L2698 | `theorem` | `DPTheory.Distributed.Regression.scalar_square` |
| L2705 | `theorem` | `DPTheory.Distributed.Regression.design_square` |
| L2728 | `theorem` | `DPTheory.Distributed.Regression.instIsProbabilityMeasureProdERealJoint` |
| L2736 | `theorem` | `DPTheory.Distributed.Regression.cost_meas` |
| L2742 | `theorem` | `DPTheory.Distributed.Regression.cost_int` |
| L2766 | `def` | `DPTheory.Distributed.Regression.flip` |
| L2768 | `theorem` | `DPTheory.Distributed.Regression.reflect` |
| L2773 | `def` | `DPTheory.Distributed.Regression.testFn` |
| L2778 | `theorem` | `DPTheory.Distributed.Regression.test_mean` |
| L2797 | `theorem` | `DPTheory.Distributed.Regression.cost_bound` |
| L2848 | `theorem` | `DPTheory.Distributed.Regression.weighted_growth` |
| L2889 | `theorem` | `DPTheory.Distributed.Regression.sparse_growth` |
| L2907 | `theorem` | `DPTheory.Distributed.Regression.transfer` |
| L3016 | `theorem` | `DPTheory.Distributed.central_packing` |
| L3086 | `theorem` | `DPTheory.Distributed.two_vs_three_blackboard` |
| L3175 | `theorem` | `DPTheory.Distributed.Regression.bias_bound` |
| L3184 | `theorem` | `DPTheory.Distributed.Regression.cosine_private` |
| L3207 | `theorem` | `DPTheory.Distributed.Regression.cosine_mean` |
| L3227 | `def` | `DPTheory.Distributed.Regression.residual` |
| L3230 | `def` | `DPTheory.Distributed.Regression.coef` |
| L3233 | `theorem` | `DPTheory.Distributed.Regression.phase_eq` |
| L3263 | `def` | `DPTheory.Distributed.Regression.offset` |
| L3266 | `theorem` | `DPTheory.Distributed.Regression.formula` |
| L3295 | `theorem` | `DPTheory.Distributed.Regression.offset_bound` |
| L3329 | `theorem` | `DPTheory.Distributed.Regression.distinguish` |
| L3388 | `theorem` | `DPTheory.Distributed.Regression.mixed_range` |
| L3415 | `theorem` | `DPTheory.Distributed.Regression.advance` |
| L3426 | `def` | `DPTheory.Distributed.Regression.tail` |
| L3428 | `theorem` | `DPTheory.Distributed.Regression.concentration` |
| L3452 | `theorem` | `DPTheory.Distributed.Regression.batch_miss` |
| L3481 | `theorem` | `DPTheory.Distributed.Regression.run_error` |
| L3505 | `theorem` | `DPTheory.Distributed.Regression.gaussian_upper` |
| L3606 | `theorem` | `DPTheory.Distributed.Regression.report_marginal` |
| L3628 | `theorem` | `DPTheory.Distributed.Regression.joint_upper` |
| L3697 | `theorem` | `DPTheory.Distributed.Amplification.prod_avg` |
| L3702 | `theorem` | `DPTheory.Distributed.Amplification.mgf_sum` |
| L3743 | `theorem` | `DPTheory.Distributed.Amplification.score_mgf` |
| L3789 | `theorem` | `DPTheory.Distributed.Amplification.exchange` |
| L3818 | `theorem` | `DPTheory.Distributed.Amplification.amplify` |
| L3893 | `theorem` | `DPTheory.Distributed.SignTuple.coin_mass` |
| L3897 | `theorem` | `DPTheory.Distributed.SignTuple.base_pos` |
| L3900 | `theorem` | `DPTheory.Distributed.SignTuple.factor` |
| L3910 | `theorem` | `DPTheory.Distributed.SignTuple.moment_coin` |
| L3926 | `theorem` | `DPTheory.Distributed.SignTuple.moment` |
| L3947 | `theorem` | `DPTheory.Distributed.SignTuple.drop_range` |
| L3952 | `theorem` | `DPTheory.Distributed.SignTuple.lost_range` |
| L3956 | `theorem` | `DPTheory.Distributed.SignTuple.tail_bound` |
| L3978 | `theorem` | `DPTheory.Distributed.SignTuple.mass_range` |
| L4001 | `theorem` | `DPTheory.Distributed.SignTuple.positive` |
| L4005 | `theorem` | `DPTheory.Distributed.SignTuple.ratio` |
| L4016 | `def` | `DPTheory.Distributed.SignTuple.observe` |
| L4018 | `theorem` | `DPTheory.Distributed.SignTuple.mapped` |
| L4032 | `theorem` | `DPTheory.Distributed.SignTuple.view_eq` |
| L4041 | `theorem` | `DPTheory.Distributed.SignTuple.observe_swap` |
| L4048 | `theorem` | `DPTheory.Distributed.SignTuple.private_view` |
| L4084 | `theorem` | `DPTheory.Distributed.SignTuple.avg_add` |
| L4088 | `theorem` | `DPTheory.Distributed.SignTuple.squares` |
| L4125 | `theorem` | `DPTheory.Distributed.SignTuple.sgn_mean` |
| L4131 | `theorem` | `DPTheory.Distributed.SignTuple.read_mean` |
| L4142 | `theorem` | `DPTheory.Distributed.SignTuple.read_sq` |
| L4155 | `theorem` | `DPTheory.Distributed.SignTuple.read_bound` |
| L4166 | `theorem` | `DPTheory.Distributed.SignTuple.bias` |
| L4184 | `theorem` | `DPTheory.Distributed.SignTuple.channel_sq` |
| L4206 | `theorem` | `DPTheory.Distributed.SignTuple.error` |
| L4251 | `theorem` | `DPTheory.Distributed.SignTuple.instIsProbabilityMeasureVecAnalyze` |
| L4254 | `theorem` | `DPTheory.Distributed.SignTuple.single_error` |
| L4286 | `def` | `DPTheory.Distributed.SignTuple.bound` |
| L4289 | `theorem` | `DPTheory.Distributed.SignTuple.calibration` |
| L4320 | `theorem` | `DPTheory.Distributed.SignTuple.eventual_size` |
| L4355 | `theorem` | `DPTheory.Distributed.single_upper_all` |
| L4376 | `theorem` | `DPTheory.Distributed.single_upper` |
| L4525 | `theorem` | `DPTheory.Distributed.Environment.report_meas` |
| L4530 | `theorem` | `DPTheory.Distributed.Environment.channel_prob` |
| L4534 | `def` | `DPTheory.Distributed.Environment.broadcast` |
| L4543 | `theorem` | `DPTheory.Distributed.Environment.marginal` |
| L4559 | `theorem` | `DPTheory.Distributed.Environment.channel_private` |
| L4567 | `theorem` | `DPTheory.Distributed.Environment.data_eq` |
| L4581 | `theorem` | `DPTheory.Distributed.Environment.iid_eq` |
| L4590 | `theorem` | `DPTheory.Distributed.Environment.one_round_lower` |
| L4662 | `theorem` | `DPTheory.Distributed.Geometric.instIsProbabilityMeasureRealScalar` |
| L4667 | `theorem` | `DPTheory.Distributed.Geometric.instIsProbabilityMeasureVecProduct` |
| L4671 | `theorem` | `DPTheory.Distributed.Geometric.moment` |
| L4691 | `theorem` | `DPTheory.Distributed.Geometric.instIsProbabilityMeasureRealCoordLaw` |
| L4695 | `theorem` | `DPTheory.Distributed.Geometric.output_pi` |
| L4700 | `theorem` | `DPTheory.Distributed.Geometric.coord_private` |
| L4725 | `theorem` | `DPTheory.Distributed.Geometric.private_output` |
| L4752 | `theorem` | `DPTheory.Distributed.Geometric.variance_bound` |
| L4835 | `theorem` | `DPTheory.Distributed.log_slack` |
| L4849 | `theorem` | `DPTheory.Distributed.group_slack` |
| L4872 | `theorem` | `DPTheory.Distributed.block_sizes` |
| L5060 | `theorem` | `DPTheory.Distributed.Rectangle.atoms` |
| L5072 | `theorem` | `DPTheory.Distributed.Rectangle.mass_one` |
| L5079 | `def` | `DPTheory.Distributed.Rectangle.w` |
| L5083 | `theorem` | `DPTheory.Distributed.Rectangle.rectangle` |
| L5097 | `def` | `DPTheory.Distributed.Rectangle.meanW` |
| L5100 | `theorem` | `DPTheory.Distributed.Rectangle.iid_mass` |
| L5110 | `def` | `DPTheory.Distributed.Rectangle.mix` |
| L5114 | `theorem` | `DPTheory.Distributed.Rectangle.mix_eq` |
| L5133 | `theorem` | `DPTheory.Distributed.Rectangle.mix_mean` |
| L5139 | `def` | `DPTheory.Distributed.Rectangle.density` |
| L5145 | `theorem` | `DPTheory.Distributed.Rectangle.mass_density` |
| L5160 | `theorem` | `DPTheory.Distributed.Rectangle.normalized` |
| L5167 | `def` | `DPTheory.Distributed.Rectangle.ratio` |
| L5170 | `theorem` | `DPTheory.Distributed.Rectangle.total` |
| L5189 | `theorem` | `DPTheory.Distributed.Rectangle.factor` |
| L5203 | `theorem` | `DPTheory.Distributed.Rectangle.test_product` |
| L5224 | `def` | `DPTheory.Distributed.Rectangle.energy` |
| L5227 | `theorem` | `DPTheory.Distributed.Rectangle.change_measure` |
| L5278 | `theorem` | `DPTheory.Distributed.Rectangle.mix_set` |
| L5319 | `def` | `DPTheory.Distributed.Rectangle.clip` |
| L5321 | `theorem` | `DPTheory.Distributed.Rectangle.tails` |
| L5379 | `theorem` | `DPTheory.Distributed.Rectangle.clip_sq` |
| L5400 | `theorem` | `DPTheory.Distributed.Rectangle.spectral` |
| L5436 | `def` | `DPTheory.Distributed.Rectangle.base` |
| L5438 | `theorem` | `DPTheory.Distributed.Rectangle.clipped_error` |
| L5472 | `theorem` | `DPTheory.Distributed.Rectangle.energy_avg` |
| L5523 | `theorem` | `DPTheory.Distributed.Rectangle.approx_avg` |
| L5598 | `theorem` | `DPTheory.Distributed.Rectangle.arbitrary_rounds` |
| L5647 | `theorem` | `DPTheory.Distributed.Scalar.hit_mgf` |
| L5667 | `theorem` | `DPTheory.Distributed.Scalar.condition` |
| L5696 | `theorem` | `DPTheory.Distributed.Scalar.swap_weight` |
| L5730 | `theorem` | `DPTheory.Distributed.Scalar.linear` |
| L5759 | `theorem` | `DPTheory.Distributed.Scalar.blanket` |
| L5829 | `theorem` | `DPTheory.Distributed.Scalar.mix_range` |
| L5836 | `theorem` | `DPTheory.Distributed.Scalar.frac_range` |
| L5868 | `theorem` | `DPTheory.Distributed.Scalar.average` |
| L5872 | `theorem` | `DPTheory.Distributed.Scalar.mean` |
| L5881 | `theorem` | `DPTheory.Distributed.Scalar.centered` |
| L5891 | `theorem` | `DPTheory.Distributed.Scalar.rounded_error` |
| L5908 | `theorem` | `DPTheory.Distributed.Scalar.variance` |
| L5944 | `def` | `DPTheory.Distributed.Scalar.observe` |
| L5946 | `theorem` | `DPTheory.Distributed.Scalar.view_eq` |
| L5955 | `theorem` | `DPTheory.Distributed.Scalar.observe_swap` |
| L5961 | `def` | `DPTheory.Distributed.Scalar.floorMass` |
| L5963 | `theorem` | `DPTheory.Distributed.Scalar.private_view` |
| L5999 | `theorem` | `DPTheory.Distributed.Scalar.error` |
| L6028 | `theorem` | `DPTheory.Distributed.Scalar.instIsProbabilityMeasureVecOfNatNatAnalyze` |
| L6031 | `theorem` | `DPTheory.Distributed.Scalar.single_error` |
| L6061 | `theorem` | `DPTheory.Distributed.Scalar.calibrated` |
| L6116 | `abbrev` | `DPTheory.Distributed.Converse.Symbol` |
| L6119 | `theorem` | `DPTheory.Distributed.Converse.present` |
| L6134 | `theorem` | `DPTheory.Distributed.Converse.miss_range` |
| L6140 | `def` | `DPTheory.Distributed.Converse.absent` |
| L6145 | `theorem` | `DPTheory.Distributed.Converse.absent_prob` |
| L6173 | `def` | `DPTheory.Distributed.Converse.threshold` |
| L6175 | `theorem` | `DPTheory.Distributed.Converse.power_bound` |
| L6208 | `theorem` | `DPTheory.Distributed.Converse.test` |
| L6286 | `def` | `DPTheory.Distributed.Converse.mark` |
| L6290 | `theorem` | `DPTheory.Distributed.Converse.mark_prod` |
| L6305 | `def` | `DPTheory.Distributed.Converse.score` |
| L6308 | `theorem` | `DPTheory.Distributed.Converse.mark_avg` |
| L6325 | `theorem` | `DPTheory.Distributed.Converse.pure_test` |
| L6396 | `def` | `DPTheory.Distributed.Converse.alt` |
| L6398 | `theorem` | `DPTheory.Distributed.Converse.prior_avg` |
| L6404 | `theorem` | `DPTheory.Distributed.Converse.decoder` |
| L6490 | `theorem` | `DPTheory.Distributed.Converse.geometry` |
| L6522 | `theorem` | `DPTheory.Distributed.Converse.low_dimensional` |
| L6571 | `theorem` | `DPTheory.Distributed.Converse.rate` |
| L6607 | `theorem` | `DPTheory.Distributed.scalar_two_sided` |
| L6680 | `theorem` | `DPTheory.Distributed.Information.ratio_log` |
| L6697 | `theorem` | `DPTheory.Distributed.Information.local_ratio` |
| L6717 | `theorem` | `DPTheory.Distributed.Information.factors` |
| L6734 | `theorem` | `DPTheory.Distributed.Information.event` |
| L6798 | `theorem` | `DPTheory.Distributed.Information.packing` |
| L6835 | `theorem` | `DPTheory.Distributed.Regression.coeff_gap` |
| L6899 | `theorem` | `DPTheory.Distributed.Regression.information_lower` |
| L6932 | `theorem` | `DPTheory.Distributed.Regression.scale_range` |
| L6942 | `theorem` | `DPTheory.Distributed.Regression.scale_exponent` |
| L6950 | `theorem` | `DPTheory.Distributed.Regression.sample_size` |
| L7026 | `def` | `DPTheory.Distributed.Lattice.instFintypeElemForallFinIntPoints` |
| L7038 | `theorem` | `DPTheory.Distributed.Lattice.instNonemptyElemForallFinIntPoints` |
| L7043 | `theorem` | `DPTheory.Distributed.Lattice.l1` |
| L7053 | `theorem` | `DPTheory.Distributed.Lattice.cardinality` |
| L7107 | `theorem` | `DPTheory.Distributed.Lattice.scale_sq` |
| L7115 | `theorem` | `DPTheory.Distributed.Lattice.quant_mean` |
| L7121 | `theorem` | `DPTheory.Distributed.Lattice.quant_error` |
| L7145 | `theorem` | `DPTheory.Distributed.Lattice.mean` |
| L7155 | `theorem` | `DPTheory.Distributed.Lattice.approx` |
| L7174 | `theorem` | `DPTheory.Distributed.Lattice.mix_range` |
| L7188 | `theorem` | `DPTheory.Distributed.Lattice.average` |
| L7195 | `theorem` | `DPTheory.Distributed.Lattice.centered` |
| L7205 | `theorem` | `DPTheory.Distributed.Lattice.variance` |
| L7223 | `theorem` | `DPTheory.Distributed.Lattice.total_variance` |
| L7245 | `theorem` | `DPTheory.Distributed.Lattice.error` |
| L7279 | `def` | `DPTheory.Distributed.Lattice.observe` |
| L7281 | `theorem` | `DPTheory.Distributed.Lattice.view_eq` |
| L7290 | `theorem` | `DPTheory.Distributed.Lattice.observe_swap` |
| L7296 | `def` | `DPTheory.Distributed.Lattice.floorMass` |
| L7298 | `theorem` | `DPTheory.Distributed.Lattice.private_view` |
| L7339 | `theorem` | `DPTheory.Distributed.Lattice.instIsProbabilityMeasureVecAnalyze` |
| L7342 | `theorem` | `DPTheory.Distributed.Lattice.single_error` |
| L7372 | `theorem` | `DPTheory.Distributed.Lattice.calibrated` |
| L7400 | `theorem` | `DPTheory.Distributed.common_low_two_sided` |
| L7532 | `theorem` | `DPTheory.Distributed.Lattice.pure_view` |
| L7589 | `theorem` | `DPTheory.Distributed.pure_large_two_sided` |
| L7658 | `theorem` | `DPTheory.Distributed.single_high_lower` |
| L7699 | `theorem` | `DPTheory.Distributed.single_high_two_sided` |
| L7742 | `theorem` | `DPTheory.Distributed.central_saturation` |
