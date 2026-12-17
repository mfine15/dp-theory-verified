# Kernel SpecAudit Ledger: `EuclideanClusteringDP.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/EuclideanClusteringDP.lean` |
| Module | `DPTheory.Papers.EuclideanClusteringDP` |
| SHA-256 | `08af988ba85131374dbb7cd7dadf317e70a37e9f95de7fb1707de513c3264922` |
| Line Count | 2,080 |
| Total Local Kernel Declarations | 199 |
| User-Visible Declarations | 133 (131 public, 2 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 0 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 45 / 45 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 4 |
| Negative-Control / Anti-Gaming Theorems | 3 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (46)

### `DPTheory.EuclideanClustering.Vec` (`abbrev`, L65)

```lean
abbrev DPTheory.EuclideanClustering.Vec :
ℕ → Type
:=
fun d => EuclideanSpace ℝ (Fin d)
```

### `DPTheory.EuclideanClustering.Point` (`abbrev`, L237)

```lean
abbrev DPTheory.EuclideanClustering.Point :
ℕ → Type
:=
fun d => { v // ‖v‖ ≤ 1 }
```

### `DPTheory.EuclideanClustering.Centers` (`abbrev`, L238)

```lean
abbrev DPTheory.EuclideanClustering.Centers :
ℕ → ℕ → Type
:=
fun d k => Fin k → DPTheory.EuclideanClustering.Point d
```

### `DPTheory.EuclideanClustering.origin` (`def`, L242)

```lean
def DPTheory.EuclideanClustering.origin :
(d : ℕ) → DPTheory.EuclideanClustering.Point d
:=
fun d => ⟨0, ⋯⟩
```

### `DPTheory.EuclideanClustering.radius` (`def`, L244)

```lean
def DPTheory.EuclideanClustering.radius :
{d k : ℕ} →
  [NeZero k] → DPTheory.EuclideanClustering.Point d → DPTheory.EuclideanClustering.Centers d k → ℝ
:=
fun {d k} [NeZero k] x C => Finset.univ.inf' ⋯ fun j => dist x (C j)
```

### `DPTheory.EuclideanClustering.assign` (`def`, L256)

```lean
def DPTheory.EuclideanClustering.assign :
{d k : ℕ} →
  [NeZero k] →
    DPTheory.EuclideanClustering.Centers d k → DPTheory.EuclideanClustering.Point d → Fin k
:=
fun {d k} [NeZero k] C x => ⋯.choose
```

### `DPTheory.EuclideanClustering.cost` (`def`, L269)

```lean
def DPTheory.EuclideanClustering.cost :
{d n k : ℕ} →
  [NeZero k] →
    ℕ →
      (Fin n → DPTheory.EuclideanClustering.Point d) → DPTheory.EuclideanClustering.Centers d k → ℝ
:=
fun {d n k} [NeZero k] p X C => ∑ i, DPTheory.EuclideanClustering.radius (X i) C ^ p
```

### `DPTheory.EuclideanClustering.optimum` (`def`, L279)

```lean
def DPTheory.EuclideanClustering.optimum :
{d n : ℕ} → (k : ℕ) → ℕ → [NeZero k] → (Fin n → DPTheory.EuclideanClustering.Point d) → ℝ
:=
fun {d n} k p [NeZero k] X => ⨅ C, DPTheory.EuclideanClustering.cost p X C
```

### `DPTheory.EuclideanClustering.decode` (`def`, L317)

```lean
def DPTheory.EuclideanClustering.decode :
{d k m : ℕ} →
  (Fin m → DPTheory.EuclideanClustering.Point d) →
    (Fin k → Fin m) → DPTheory.EuclideanClustering.Centers d k
:=
fun {d k m} G a => G ∘ a
```

### `DPTheory.EuclideanClustering.score` (`def`, L319)

```lean
def DPTheory.EuclideanClustering.score :
{d n k : ℕ} →
  [NeZero k] →
    {m : ℕ} →
      ℕ →
        (Fin m → DPTheory.EuclideanClustering.Point d) →
          (Fin n → DPTheory.EuclideanClustering.Point d) → (Fin k → Fin m) → ℝ
:=
fun {d n k} [NeZero k] {m} p G X a =>
  -DPTheory.EuclideanClustering.cost p X (DPTheory.EuclideanClustering.decode G a)
```

### `DPTheory.EuclideanClustering.release` (`def`, L322)

```lean
def DPTheory.EuclideanClustering.release :
{d n m : ℕ} →
  [NeZero m] →
    (k : ℕ) →
      ℕ →
        [NeZero k] →
          (Fin m → DPTheory.EuclideanClustering.Point d) →
            ℝ →
              (Fin n → DPTheory.EuclideanClustering.Point d) →
                MeasureTheory.Measure (DPTheory.EuclideanClustering.Centers d k)
:=
fun {d n m} [NeZero m] k p [NeZero k] G ε X =>
  MeasureTheory.Measure.map (DPTheory.EuclideanClustering.decode G)
    (DPTheory.expMechPMF (DPTheory.EuclideanClustering.score p G) (2 ^ p) ε X).toMeasure
```

### `DPTheory.EuclideanClustering.report` (`def`, L344)

```lean
def DPTheory.EuclideanClustering.report :
{d n m : ℕ} →
  [NeZero m] →
    (k : ℕ) →
      ℕ →
        [NeZero k] →
          (Fin m → DPTheory.EuclideanClustering.Point d) →
            ℝ →
              DPTheory.EuclideanClustering.Point d →
                (Fin n → DPTheory.EuclideanClustering.Point d) →
                  MeasureTheory.Measure (DPTheory.EuclideanClustering.Centers d k × Fin k)
:=
fun {d n m} [NeZero m] k p [NeZero k] G ε q X =>
  MeasureTheory.Measure.map
    (fun a =>
      (DPTheory.EuclideanClustering.decode G a,
        DPTheory.EuclideanClustering.assign (DPTheory.EuclideanClustering.decode G a) q))
    (DPTheory.expMechPMF (DPTheory.EuclideanClustering.score p G) (2 ^ p) ε X).toMeasure
```

### `DPTheory.EuclideanClustering.penalty` (`def`, L366)

```lean
def DPTheory.EuclideanClustering.penalty :
ℕ → ℕ → ℝ → ℝ → ℝ → ℝ
:=
fun k p L ε β => 2 * 2 ^ p * (↑k * L - Real.log β) / ε
```

### `DPTheory.EuclideanClustering.additive` (`def`, L448)

```lean
def DPTheory.EuclideanClustering.additive :
ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → ℝ
:=
fun d n k p ε β =>
  4 / ε + DPTheory.EuclideanClustering.penalty k p (↑d * Real.log (1 + 2 * (↑n + 1) * ε)) ε β
```

### `DPTheory.EuclideanClustering.Guarantee` (`def`, L485)

```lean
def DPTheory.EuclideanClustering.Guarantee :
(d n k : ℕ) →
  ℕ →
    [NeZero k] →
      ℝ →
        ℝ →
          ℝ →
            ℝ →
              ((Fin n → DPTheory.EuclideanClustering.Point d) →
                  MeasureTheory.Measure (DPTheory.EuclideanClustering.Centers d k)) →
                Prop
:=
fun d n k p [NeZero k] ε δ β γ M =>
  DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ ∧
    DPTheory.ProbZCDP M DPTheory.HammingAdj ε ∧
      ∀ (X : Fin n → DPTheory.EuclideanClustering.Point d),
        (M X)
            {C |
              γ * DPTheory.EuclideanClustering.optimum k p X +
                  DPTheory.EuclideanClustering.additive d n k p ε β <
                DPTheory.EuclideanClustering.cost p X C} ≤
          ENNReal.ofReal β
```

### `DPTheory.EuclideanClustering.meanVec` (`def`, L515)

```lean
def DPTheory.EuclideanClustering.meanVec :
{d n : ℕ} →
  (Fin n → DPTheory.EuclideanClustering.Point d) →
    Finset (Fin n) → DPTheory.EuclideanClustering.Vec d
:=
fun {d n} X s => (↑s.card)⁻¹ • ∑ i ∈ s, ↑(X i)
```

### `DPTheory.EuclideanClustering.mean` (`def`, L519)

```lean
def DPTheory.EuclideanClustering.mean :
{d n : ℕ} →
  (Fin n → DPTheory.EuclideanClustering.Point d) →
    Finset (Fin n) → DPTheory.EuclideanClustering.Point d
:=
fun {d n} X s => ⟨DPTheory.EuclideanClustering.meanVec X s, ⋯⟩
```

### `DPTheory.EuclideanClustering.scatter` (`def`, L557)

```lean
def DPTheory.EuclideanClustering.scatter :
{d n : ℕ} → (Fin n → DPTheory.EuclideanClustering.Point d) → Finset (Fin n) → ℝ
:=
fun {d n} X s => ∑ i ∈ s, dist (X i) (DPTheory.EuclideanClustering.mean X s) ^ 2
```

### `DPTheory.EuclideanClustering.cell` (`def`, L578)

```lean
def DPTheory.EuclideanClustering.cell :
{n m : ℕ} → (Fin n → Fin m) → Fin m → Finset (Fin n)
:=
fun {n m} a j => {i | a i = j}
```

### `DPTheory.EuclideanClustering.representatives` (`def`, L580)

```lean
def DPTheory.EuclideanClustering.representatives :
{d n m : ℕ} →
  (Fin n → DPTheory.EuclideanClustering.Point d) →
    (Fin n → Fin m) → Fin n → DPTheory.EuclideanClustering.Point d
:=
fun {d n m} X a i => DPTheory.EuclideanClustering.mean X (DPTheory.EuclideanClustering.cell a (a i))
```

### `DPTheory.EuclideanClustering.variance` (`def`, L583)

```lean
def DPTheory.EuclideanClustering.variance :
{d n m : ℕ} → (Fin n → DPTheory.EuclideanClustering.Point d) → (Fin n → Fin m) → ℝ
:=
fun {d n m} X a =>
  ∑ j, DPTheory.EuclideanClustering.scatter X (DPTheory.EuclideanClustering.cell a j)
```

### `DPTheory.EuclideanClustering.labels` (`def`, L615)

```lean
def DPTheory.EuclideanClustering.labels :
{d n m : ℕ} →
  [NeZero m] →
    (Fin n → DPTheory.EuclideanClustering.Point d) →
      DPTheory.EuclideanClustering.Centers d m → Fin n → Fin m
:=
fun {d n m} [NeZero m] X B i => DPTheory.EuclideanClustering.assign B (X i)
```

### `DPTheory.EuclideanClustering.summary` (`def`, L642)

```lean
def DPTheory.EuclideanClustering.summary :
{d n m : ℕ} →
  [NeZero m] →
    ℕ →
      (Fin n → DPTheory.EuclideanClustering.Point d) →
        DPTheory.EuclideanClustering.Centers d m → Fin n → DPTheory.EuclideanClustering.Point d
:=
fun {d n m} [NeZero m] p X B =>
  if p = 1 then B ∘ DPTheory.EuclideanClustering.labels X B
  else DPTheory.EuclideanClustering.representatives X (DPTheory.EuclideanClustering.labels X B)
```

### `DPTheory.EuclideanClustering.line` (`def`, L698)

```lean
def DPTheory.EuclideanClustering.line :
(x : ℝ) → |x| ≤ 1 → DPTheory.EuclideanClustering.Point 1
:=
fun x h => ⟨PiLp.single 2 0 x, ⋯⟩
```

### `DPTheory.EuclideanClustering.tip` (`def`, L705)

```lean
def DPTheory.EuclideanClustering.tip :
Bool → DPTheory.EuclideanClustering.Point 1
:=
fun b =>
  if b = true then DPTheory.EuclideanClustering.line 1 DPTheory.EuclideanClustering.tip._proof_1
  else DPTheory.EuclideanClustering.line (-1) DPTheory.EuclideanClustering.tip._proof_2
```

### `DPTheory.EuclideanClustering.inset` (`def`, L708)

```lean
def DPTheory.EuclideanClustering.inset :
Bool → DPTheory.EuclideanClustering.Point 1
:=
fun b =>
  if b = true then
    DPTheory.EuclideanClustering.line (9 / 10) DPTheory.EuclideanClustering.inset._proof_1
  else DPTheory.EuclideanClustering.line (-9 / 10) DPTheory.EuclideanClustering.inset._proof_2
```

### `DPTheory.EuclideanClustering.sample` (`def`, L711)

```lean
def DPTheory.EuclideanClustering.sample :
Bool → Fin 2 → DPTheory.EuclideanClustering.Point 1
:=
fun b => ![DPTheory.EuclideanClustering.tip b, DPTheory.EuclideanClustering.inset b]
```

### `DPTheory.EuclideanClustering.witnessBound` (`def`, L749)

```lean
def DPTheory.EuclideanClustering.witnessBound :
ℕ → Bool → ℝ
:=
fun p b =>
  (2 * ↑p + 1 + 1 / 8) *
      DPTheory.EuclideanClustering.optimum 1 p (DPTheory.EuclideanClustering.sample b) +
    DPTheory.EuclideanClustering.additive 1 2 1 p 1024 (1 / 4)
```

### `DPTheory.EuclideanClustering.Witness` (`def`, L790)

```lean
def DPTheory.EuclideanClustering.Witness :
ℕ → Prop
:=
fun p =>
  ∃ M,
    DPTheory.EuclideanClustering.Guarantee 1 2 1 p 1024 0 (1 / 4) (2 * ↑p + 1 + 1 / 8) M ∧
      M (DPTheory.EuclideanClustering.sample true) ≠ M (DPTheory.EuclideanClustering.sample false) ∧
        ∀ (b : Bool),
          0 < DPTheory.EuclideanClustering.optimum 1 p (DPTheory.EuclideanClustering.sample b) ∧
            (DPTheory.EuclideanClustering.witnessBound p b <
                DPTheory.EuclideanClustering.cost p (DPTheory.EuclideanClustering.sample b) fun x =>
                  DPTheory.EuclideanClustering.origin 1) ∧
              (M (DPTheory.EuclideanClustering.sample b))
                  {C |
                    DPTheory.EuclideanClustering.witnessBound p b <
                      DPTheory.EuclideanClustering.cost p (DPTheory.EuclideanClustering.sample b)
                        C} ≤
                ENNReal.ofReal (1 / 4)
```

### `DPTheory.EuclideanClustering.groups` (`def`, L835)

```lean
def DPTheory.EuclideanClustering.groups :
Fin 4 → DPTheory.EuclideanClustering.Point 1
:=
![DPTheory.EuclideanClustering.tip true, DPTheory.EuclideanClustering.inset true,
  DPTheory.EuclideanClustering.tip false, DPTheory.EuclideanClustering.inset false]
```

### `DPTheory.EuclideanClustering.bagScore` (`def`, L899)

```lean
def DPTheory.EuclideanClustering.bagScore :
{d k : ℕ} →
  [NeZero k] →
    {m : ℕ} →
      ℕ →
        (Fin m → DPTheory.EuclideanClustering.Point d) →
          Multiset (DPTheory.EuclideanClustering.Point d) → (Fin k → Fin m) → ℝ
:=
fun {d k} [NeZero k] {m} p G X a =>
  -(Multiset.map
        (fun x =>
          DPTheory.EuclideanClustering.radius x (DPTheory.EuclideanClustering.decode G a) ^ p)
        X).sum
```

### `DPTheory.EuclideanClustering.bagRelease` (`def`, L902)

```lean
def DPTheory.EuclideanClustering.bagRelease :
{d m : ℕ} →
  [NeZero m] →
    (k : ℕ) →
      ℕ →
        [NeZero k] →
          (Fin m → DPTheory.EuclideanClustering.Point d) →
            ℝ →
              Multiset (DPTheory.EuclideanClustering.Point d) →
                MeasureTheory.Measure (DPTheory.EuclideanClustering.Centers d k)
:=
fun {d m} [NeZero m] k p [NeZero k] G ε X =>
  MeasureTheory.Measure.map (DPTheory.EuclideanClustering.decode G)
    (DPTheory.expMechPMF (DPTheory.EuclideanClustering.bagScore p G) (2 ^ p) ε X).toMeasure
```

### `DPTheory.EuclideanClustering.bag` (`def`, L928)

```lean
def DPTheory.EuclideanClustering.bag :
{d n : ℕ} →
  (Fin n → DPTheory.EuclideanClustering.Point d) → Multiset (DPTheory.EuclideanClustering.Point d)
:=
fun {d n} X => Multiset.map X Finset.univ.val
```

### `DPTheory.EuclideanClustering.Gaussian.gaussianVecMech` (`def`, L1310)

```lean
def DPTheory.EuclideanClustering.Gaussian.gaussianVecMech :
{α : Type u_1} → {d : ℕ} → (α → Fin d → ℝ) → NNReal → α → MeasureTheory.Measure (Fin d → ℝ)
:=
fun {α} {d} q v x => MeasureTheory.Measure.pi fun i => ProbabilityTheory.gaussianReal (q x i) v
```

### `DPTheory.EuclideanClustering.Gaussian.budget` (`def`, L1351)

```lean
def DPTheory.EuclideanClustering.Gaussian.budget :
ℝ → ℝ → ℝ
:=
fun ε δ => (√(Real.log (1 / δ) + ε) - √(Real.log (1 / δ))) ^ 2
```

### `DPTheory.EuclideanClustering.Gaussian.row` (`def`, L1363)

```lean
def DPTheory.EuclideanClustering.Gaussian.row :
{d m : ℕ} →
  (DPTheory.EuclideanClustering.Point d → Fin m) →
    DPTheory.EuclideanClustering.Point d → Fin m × Fin (d + 1) → ℝ
:=
fun {d m} f x a => if f x = a.1 then Fin.cons 1 (↑x).ofLp a.2 else 0
```

### `DPTheory.EuclideanClustering.Gaussian.flat` (`def`, L1367)

```lean
def DPTheory.EuclideanClustering.Gaussian.flat :
{d m : ℕ} →
  (DPTheory.EuclideanClustering.Point d → Fin m) →
    DPTheory.EuclideanClustering.Point d → Fin (m * (d + 1)) → ℝ
:=
fun {d m} f x i => DPTheory.EuclideanClustering.Gaussian.row f x (finProdFinEquiv.symm i)
```

### `DPTheory.EuclideanClustering.Gaussian.query` (`def`, L1384)

```lean
def DPTheory.EuclideanClustering.Gaussian.query :
{d m : ℕ} →
  (DPTheory.EuclideanClustering.Point d → Fin m) →
    Multiset (DPTheory.EuclideanClustering.Point d) → Fin (m * (d + 1)) → ℝ
:=
fun {d m} f X i => (Multiset.map (fun x => DPTheory.EuclideanClustering.Gaussian.flat f x i) X).sum
```

### `DPTheory.EuclideanClustering.Gaussian.project` (`def`, L1593)

```lean
def DPTheory.EuclideanClustering.Gaussian.project :
{d : ℕ} → DPTheory.EuclideanClustering.Vec d → DPTheory.EuclideanClustering.Point d
:=
fun {d} v => ⟨(max 1 ‖v‖)⁻¹ • v, ⋯⟩
```

### `DPTheory.EuclideanClustering.Gaussian.Readout` (`abbrev`, L1604)

```lean
abbrev DPTheory.EuclideanClustering.Gaussian.Readout :
ℕ → ℕ → Type
:=
fun d m => Fin (m * (d + 1)) → ℝ
```

### `DPTheory.EuclideanClustering.Gaussian.noisyCount` (`def`, L1606)

```lean
def DPTheory.EuclideanClustering.Gaussian.noisyCount :
{d m : ℕ} → DPTheory.EuclideanClustering.Gaussian.Readout d m → Fin m → ℝ
:=
fun {d m} y j => y (finProdFinEquiv (j, 0))
```

### `DPTheory.EuclideanClustering.Gaussian.noisySum` (`def`, L1608)

```lean
def DPTheory.EuclideanClustering.Gaussian.noisySum :
{d m : ℕ} →
  DPTheory.EuclideanClustering.Gaussian.Readout d m → Fin m → DPTheory.EuclideanClustering.Vec d
:=
fun {d m} y j => WithLp.toLp 2 fun i => y (finProdFinEquiv (j, i.succ))
```

### `DPTheory.EuclideanClustering.Gaussian.reconstruct` (`def`, L1611)

```lean
def DPTheory.EuclideanClustering.Gaussian.reconstruct :
{d m : ℕ} →
  ℝ →
    DPTheory.EuclideanClustering.Gaussian.Readout d m → Fin m → DPTheory.EuclideanClustering.Point d
:=
fun {d m} τ y j =>
  if τ ≤ DPTheory.EuclideanClustering.Gaussian.noisyCount y j then
    DPTheory.EuclideanClustering.Gaussian.project
      ((DPTheory.EuclideanClustering.Gaussian.noisyCount y j)⁻¹ •
        DPTheory.EuclideanClustering.Gaussian.noisySum y j)
  else DPTheory.EuclideanClustering.origin d
```

### `DPTheory.EuclideanClustering.Gaussian.noiseVar` (`def`, L1627)

```lean
def DPTheory.EuclideanClustering.Gaussian.noiseVar :
ℝ → ℝ → ℝ → NNReal
:=
fun a ε δ => (a / (2 * DPTheory.EuclideanClustering.Gaussian.budget ε δ)).toNNReal
```

### `DPTheory.EuclideanClustering.Gaussian.lift` (`def`, L1629)

```lean
def DPTheory.EuclideanClustering.Gaussian.lift :
{d m : ℕ} →
  (DPTheory.EuclideanClustering.Point d → Fin m) →
    ℝ →
      ℝ →
        ℝ →
          ℝ →
            Multiset (DPTheory.EuclideanClustering.Point d) →
              MeasureTheory.Measure (DPTheory.EuclideanClustering.Centers d m)
:=
fun {d m} f a ε δ τ X =>
  MeasureTheory.Measure.map (DPTheory.EuclideanClustering.Gaussian.reconstruct τ)
    (DPTheory.EuclideanClustering.Gaussian.gaussianVecMech
      (DPTheory.EuclideanClustering.Gaussian.query f)
      (DPTheory.EuclideanClustering.Gaussian.noiseVar a ε δ) X)
```

### `DPTheory.EuclideanClustering.Gaussian.energy` (`def`, L1723)

```lean
def DPTheory.EuclideanClustering.Gaussian.energy :
{l : ℕ} → (Fin l → ℝ) → (Fin l → ℝ) → ℝ
:=
fun {l} u y => ∑ i, (y i - u i) ^ 2
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (78)

### `DPTheory.EuclideanClustering.exists_euclidean_net` (`theorem`, L68)

```lean
theorem DPTheory.EuclideanClustering.exists_euclidean_net :
∀ {d : ℕ},
  0 < d →
    ∀ {R γ : ℝ},
      0 ≤ R →
        0 < γ →
          ∃ N,
            N.Nonempty ∧
              (∀ c ∈ N, ‖c‖ ≤ R) ∧
                (∀ (w : DPTheory.EuclideanClustering.Vec d), ‖w‖ ≤ R → ∃ w' ∈ N, ‖w - w'‖ ≤ γ) ∧
                  ↑N.card ≤ (1 + 2 * R / γ) ^ d
```

### `DPTheory.EuclideanClustering.hammingAdj_exists_diff` (`theorem`, L181)

```lean
theorem DPTheory.EuclideanClustering.hammingAdj_exists_diff :
∀ {n : ℕ} {X : Type u_1} [inst : DecidableEq X] {S S' : Fin n → X},
  DPTheory.HammingAdj S S' → S = S' ∨ ∃ i₀, ∀ (j : Fin n), j ≠ i₀ → S j = S' j
```

### `DPTheory.EuclideanClustering.zcdp_of_pure` (`theorem`, L201)

```lean
theorem DPTheory.EuclideanClustering.zcdp_of_pure :
∀ {A : Type u_1} {B : Type u_2} [inst : MeasurableSpace B] {M : A → MeasureTheory.Measure B}
  {adj : A → A → Prop} {ε : ℝ}, DPTheory.ProbPureDP M adj ε → DPTheory.ProbZCDP M adj ε
```

### `DPTheory.EuclideanClustering.radius_le` (`theorem`, L247)

```lean
theorem DPTheory.EuclideanClustering.radius_le :
∀ {d k : ℕ} [inst : NeZero k] (x : DPTheory.EuclideanClustering.Point d)
  (C : DPTheory.EuclideanClustering.Centers d k) (j : Fin k),
  DPTheory.EuclideanClustering.radius x C ≤ dist x (C j)
```

### `DPTheory.EuclideanClustering.nearest_exists` (`theorem`, L251)

```lean
theorem DPTheory.EuclideanClustering.nearest_exists :
∀ {d k : ℕ} [inst : NeZero k] (x : DPTheory.EuclideanClustering.Point d)
  (C : DPTheory.EuclideanClustering.Centers d k),
  ∃ j, DPTheory.EuclideanClustering.radius x C = dist x (C j)
```

### `DPTheory.EuclideanClustering.radius_nn` (`theorem`, L258)

```lean
theorem DPTheory.EuclideanClustering.radius_nn :
∀ {d k : ℕ} [inst : NeZero k] (x : DPTheory.EuclideanClustering.Point d)
  (C : DPTheory.EuclideanClustering.Centers d k), 0 ≤ DPTheory.EuclideanClustering.radius x C
```

### `DPTheory.EuclideanClustering.diameter` (`theorem`, L261)

```lean
theorem DPTheory.EuclideanClustering.diameter :
∀ {d : ℕ} (x y : DPTheory.EuclideanClustering.Point d), dist x y ≤ 2
```

### `DPTheory.EuclideanClustering.radius_two` (`theorem`, L266)

```lean
theorem DPTheory.EuclideanClustering.radius_two :
∀ {d k : ℕ} [inst : NeZero k] (x : DPTheory.EuclideanClustering.Point d)
  (C : DPTheory.EuclideanClustering.Centers d k), DPTheory.EuclideanClustering.radius x C ≤ 2
```

### `DPTheory.EuclideanClustering.assignment_cost` (`theorem`, L272)

```lean
theorem DPTheory.EuclideanClustering.assignment_cost :
∀ {d n k : ℕ} [inst : NeZero k] (p : ℕ) (X : Fin n → DPTheory.EuclideanClustering.Point d)
  (C : DPTheory.EuclideanClustering.Centers d k),
  DPTheory.EuclideanClustering.cost p X C =
    ∑ i, dist (X i) (C (DPTheory.EuclideanClustering.assign C (X i))) ^ p
```

### `DPTheory.EuclideanClustering.cost_nn` (`theorem`, L276)

```lean
theorem DPTheory.EuclideanClustering.cost_nn :
∀ {d n k : ℕ} [inst : NeZero k] {p : ℕ} (X : Fin n → DPTheory.EuclideanClustering.Point d)
  (C : DPTheory.EuclideanClustering.Centers d k), 0 ≤ DPTheory.EuclideanClustering.cost p X C
```

### `DPTheory.EuclideanClustering.opt_le` (`theorem`, L282)

```lean
theorem DPTheory.EuclideanClustering.opt_le :
∀ {d n k : ℕ} [inst : NeZero k] {p : ℕ} (X : Fin n → DPTheory.EuclideanClustering.Point d)
  (C : DPTheory.EuclideanClustering.Centers d k),
  DPTheory.EuclideanClustering.optimum k p X ≤ DPTheory.EuclideanClustering.cost p X C
```

### `DPTheory.EuclideanClustering.opt_nn` (`theorem`, L285)

```lean
theorem DPTheory.EuclideanClustering.opt_nn :
∀ {d n k : ℕ} [inst : NeZero k] {p : ℕ} (X : Fin n → DPTheory.EuclideanClustering.Point d),
  0 ≤ DPTheory.EuclideanClustering.optimum k p X
```

### `DPTheory.EuclideanClustering.continuous_cost` (`theorem`, L289)

```lean
theorem DPTheory.EuclideanClustering.continuous_cost :
∀ {d n k : ℕ} [inst : NeZero k] (p : ℕ) (X : Fin n → DPTheory.EuclideanClustering.Point d),
  Continuous (DPTheory.EuclideanClustering.cost p X)
```

### `DPTheory.EuclideanClustering.cost_sensitivity` (`theorem`, L301)

```lean
theorem DPTheory.EuclideanClustering.cost_sensitivity :
∀ {d n k : ℕ} [inst : NeZero k] {p : ℕ} (X Y : Fin n → DPTheory.EuclideanClustering.Point d),
  DPTheory.HammingAdj X Y →
    ∀ (C : DPTheory.EuclideanClustering.Centers d k),
      |DPTheory.EuclideanClustering.cost p X C - DPTheory.EuclideanClustering.cost p Y C| ≤ 2 ^ p
```

### `DPTheory.EuclideanClustering.release_pure` (`theorem`, L327)

```lean
theorem DPTheory.EuclideanClustering.release_pure :
∀ {d m : ℕ} [inst : NeZero m] {ε : ℝ} (k p n : ℕ) [inst_1 : NeZero k]
  (G : Fin m → DPTheory.EuclideanClustering.Point d),
  0 ≤ ε → DPTheory.ProbPureDP (DPTheory.EuclideanClustering.release k p G ε) DPTheory.HammingAdj ε
```

### `DPTheory.EuclideanClustering.release_private` (`theorem`, L338)

```lean
theorem DPTheory.EuclideanClustering.release_private :
∀ {d m : ℕ} [inst : NeZero m] {ε δ : ℝ} (k p n : ℕ) [inst_1 : NeZero k]
  (G : Fin m → DPTheory.EuclideanClustering.Point d),
  0 ≤ ε →
    0 ≤ δ →
      DPTheory.ProbApproxDP (DPTheory.EuclideanClustering.release k p G ε) DPTheory.HammingAdj ε δ ∧
        DPTheory.ProbZCDP (DPTheory.EuclideanClustering.release k p G ε) DPTheory.HammingAdj ε
```

### `DPTheory.EuclideanClustering.report_private` (`theorem`, L350)

```lean
theorem DPTheory.EuclideanClustering.report_private :
∀ {d m : ℕ} [inst : NeZero m] {ε δ : ℝ} (k p n : ℕ) [inst_1 : NeZero k]
  (G : Fin m → DPTheory.EuclideanClustering.Point d) (q : DPTheory.EuclideanClustering.Point d),
  0 ≤ ε →
    0 ≤ δ →
      DPTheory.ProbApproxDP (DPTheory.EuclideanClustering.report k p G ε q) DPTheory.HammingAdj ε
          δ ∧
        DPTheory.ProbZCDP (DPTheory.EuclideanClustering.report k p G ε q) DPTheory.HammingAdj ε
```

### `DPTheory.EuclideanClustering.finite_tail` (`theorem`, L369)

```lean
theorem DPTheory.EuclideanClustering.finite_tail :
∀ {d n k : ℕ} [inst : NeZero k] {m : ℕ} [inst_1 : NeZero m] {ε β : ℝ} (p : ℕ)
  (G : Fin m → DPTheory.EuclideanClustering.Point d),
  0 < ε →
    0 < β →
      ∀ (X : Fin n → DPTheory.EuclideanClustering.Point d) (a : Fin k → Fin m),
        (DPTheory.EuclideanClustering.release k p G ε X)
            {C |
              DPTheory.EuclideanClustering.cost p X (DPTheory.EuclideanClustering.decode G a) +
                  DPTheory.EuclideanClustering.penalty k p (Real.log ↑m) ε β <
                DPTheory.EuclideanClustering.cost p X C} ≤
          ENNReal.ofReal β
```

### `DPTheory.EuclideanClustering.exists_grid` (`theorem`, L398)

```lean
theorem DPTheory.EuclideanClustering.exists_grid :
∀ {d : ℕ},
  0 < d →
    ∀ {r : ℝ},
      0 < r →
        ∃ m G,
          0 < m ∧
            Real.log ↑m ≤ ↑d * Real.log (1 + 2 / r) ∧
              ∀ (x : DPTheory.EuclideanClustering.Point d), ∃ j, dist x (G j) ≤ r
```

### `DPTheory.EuclideanClustering.snap_cost` (`theorem`, L413)

```lean
theorem DPTheory.EuclideanClustering.snap_cost :
∀ {d n k : ℕ} [inst : NeZero k] {p : ℕ},
  p = 1 ∨ p = 2 →
    ∀ {r : ℝ},
      0 ≤ r →
        ∀ (X : Fin n → DPTheory.EuclideanClustering.Point d)
          (C D : DPTheory.EuclideanClustering.Centers d k),
          (∀ (j : Fin k), dist (C j) (D j) ≤ r) →
            DPTheory.EuclideanClustering.cost p X D ≤
              DPTheory.EuclideanClustering.cost p X C + ↑n * (4 * r)
```

### `DPTheory.EuclideanClustering.grid_competitor` (`theorem`, L434)

```lean
theorem DPTheory.EuclideanClustering.grid_competitor :
∀ {d n k : ℕ} [inst : NeZero k] {p m : ℕ} [NeZero m],
  p = 1 ∨ p = 2 →
    ∀ {r : ℝ},
      0 ≤ r →
        ∀ (G : Fin m → DPTheory.EuclideanClustering.Point d),
          (∀ (x : DPTheory.EuclideanClustering.Point d), ∃ j, dist x (G j) ≤ r) →
            ∀ (X : Fin n → DPTheory.EuclideanClustering.Point d),
              ∃ a,
                DPTheory.EuclideanClustering.cost p X (DPTheory.EuclideanClustering.decode G a) ≤
                  DPTheory.EuclideanClustering.optimum k p X + ↑n * (4 * r)
```

### `DPTheory.EuclideanClustering.net_clustering` (`theorem`, L451)

```lean
theorem DPTheory.EuclideanClustering.net_clustering :
∀ {d : ℕ} {ε δ β : ℝ} (k n : ℕ) [inst : NeZero k],
  0 < d →
    0 < ε →
      0 ≤ δ →
        0 < β →
          ∃ m,
            ∃ (x : NeZero m),
              ∃ G,
                ∀ (p : ℕ),
                  p = 1 ∨ p = 2 →
                    DPTheory.ProbApproxDP (DPTheory.EuclideanClustering.release k p G ε)
                        DPTheory.HammingAdj ε δ ∧
                      DPTheory.ProbZCDP (DPTheory.EuclideanClustering.release k p G ε)
                          DPTheory.HammingAdj ε ∧
                        ∀ (X : Fin n → DPTheory.EuclideanClustering.Point d),
                          (DPTheory.EuclideanClustering.release k p G ε X)
                              {C |
                                DPTheory.EuclideanClustering.optimum k p X +
                                    DPTheory.EuclideanClustering.additive d n k p ε β <
                                  DPTheory.EuclideanClustering.cost p X C} ≤
                            ENNReal.ofReal β
```

### `DPTheory.EuclideanClustering.private_clustering` (`theorem`, L492)

```lean
theorem DPTheory.EuclideanClustering.private_clustering :
∀ {d p : ℕ} {ε δ β : ℝ} (k n : ℕ) [inst : NeZero k],
  0 < d →
    p = 1 ∨ p = 2 →
      0 < ε →
        0 ≤ δ →
          0 < β → ∀ {γ : ℝ}, 1 ≤ γ → ∃ M, DPTheory.EuclideanClustering.Guarantee d n k p ε δ β γ M
```

### `DPTheory.EuclideanClustering.private_kmedian` (`theorem`, L501)

```lean
theorem DPTheory.EuclideanClustering.private_kmedian :
∀ {d : ℕ} {ε δ β : ℝ} (k n : ℕ) [inst : NeZero k],
  0 < d →
    0 < ε →
      0 ≤ δ →
        0 < β →
          ∀ {w η : ℝ},
            1 ≤ w →
              0 ≤ η → ∃ M, DPTheory.EuclideanClustering.Guarantee d n k 1 ε δ β (2 * w + 1 + η) M
```

### `DPTheory.EuclideanClustering.private_kmeans` (`theorem`, L507)

```lean
theorem DPTheory.EuclideanClustering.private_kmeans :
∀ {d : ℕ} {ε δ β : ℝ} (k n : ℕ) [inst : NeZero k],
  0 < d →
    0 < ε →
      0 ≤ δ →
        0 < β →
          ∀ {w η : ℝ},
            1 ≤ w →
              0 ≤ η → ∃ M, DPTheory.EuclideanClustering.Guarantee d n k 2 ε δ β (4 * w + 1 + η) M
```

### `DPTheory.EuclideanClustering.centered_sum` (`theorem`, L533)

```lean
theorem DPTheory.EuclideanClustering.centered_sum :
∀ {d n : ℕ} (X : Fin n → DPTheory.EuclideanClustering.Point d) (s : Finset (Fin n)),
  ∑ i ∈ s, (↑(X i) - ↑(DPTheory.EuclideanClustering.mean X s)) = 0
```

### `DPTheory.EuclideanClustering.pythagoras` (`theorem`, L543)

```lean
theorem DPTheory.EuclideanClustering.pythagoras :
∀ {d n : ℕ} (X : Fin n → DPTheory.EuclideanClustering.Point d) (s : Finset (Fin n))
  (c : DPTheory.EuclideanClustering.Point d),
  ∑ i ∈ s, dist (X i) c ^ 2 =
    ∑ i ∈ s, dist (X i) (DPTheory.EuclideanClustering.mean X s) ^ 2 +
      ↑s.card * dist (DPTheory.EuclideanClustering.mean X s) c ^ 2
```

### `DPTheory.EuclideanClustering.cell_bounds` (`theorem`, L560)

```lean
theorem DPTheory.EuclideanClustering.cell_bounds :
∀ {d n k : ℕ} [inst : NeZero k] (X : Fin n → DPTheory.EuclideanClustering.Point d)
  (s : Finset (Fin n)) (C : DPTheory.EuclideanClustering.Centers d k),
  ∑ i ∈ s, DPTheory.EuclideanClustering.radius (X i) C ^ 2 ≤
      DPTheory.EuclideanClustering.scatter X s +
        ↑s.card *
          DPTheory.EuclideanClustering.radius (DPTheory.EuclideanClustering.mean X s) C ^ 2 ∧
    ↑s.card * DPTheory.EuclideanClustering.radius (DPTheory.EuclideanClustering.mean X s) C ^ 2 ≤
      2 * DPTheory.EuclideanClustering.scatter X s +
        2 * ∑ i ∈ s, DPTheory.EuclideanClustering.radius (X i) C ^ 2
```

### `DPTheory.EuclideanClustering.weighted_identity` (`theorem`, L587)

```lean
theorem DPTheory.EuclideanClustering.weighted_identity :
∀ {d n k : ℕ} [inst : NeZero k] {p m : ℕ} (X : Fin n → DPTheory.EuclideanClustering.Point d)
  (a : Fin n → Fin m) (C : DPTheory.EuclideanClustering.Centers d k),
  DPTheory.EuclideanClustering.cost p (DPTheory.EuclideanClustering.representatives X a) C =
    ∑ j,
      ↑(DPTheory.EuclideanClustering.cell a j).card *
        DPTheory.EuclideanClustering.radius
            (DPTheory.EuclideanClustering.mean X (DPTheory.EuclideanClustering.cell a j)) C ^
          p
```

### `DPTheory.EuclideanClustering.snapping` (`theorem`, L601)

```lean
theorem DPTheory.EuclideanClustering.snapping :
∀ {d n k : ℕ} [inst : NeZero k] {m : ℕ} (X : Fin n → DPTheory.EuclideanClustering.Point d)
  (a : Fin n → Fin m) (C : DPTheory.EuclideanClustering.Centers d k),
  DPTheory.EuclideanClustering.cost 2 X C ≤
      DPTheory.EuclideanClustering.variance X a +
        DPTheory.EuclideanClustering.cost 2 (DPTheory.EuclideanClustering.representatives X a) C ∧
    DPTheory.EuclideanClustering.cost 2 (DPTheory.EuclideanClustering.representatives X a) C ≤
      2 * DPTheory.EuclideanClustering.variance X a + 2 * DPTheory.EuclideanClustering.cost 2 X C
```

### `DPTheory.EuclideanClustering.variance_bound` (`theorem`, L617)

```lean
theorem DPTheory.EuclideanClustering.variance_bound :
∀ {d n m : ℕ} [inst : NeZero m] (X : Fin n → DPTheory.EuclideanClustering.Point d)
  (B : DPTheory.EuclideanClustering.Centers d m),
  DPTheory.EuclideanClustering.variance X (DPTheory.EuclideanClustering.labels X B) ≤
    DPTheory.EuclideanClustering.cost 2 X B
```

### `DPTheory.EuclideanClustering.median_transport` (`theorem`, L632)

```lean
theorem DPTheory.EuclideanClustering.median_transport :
∀ {d n k : ℕ} [inst : NeZero k] (X Y : Fin n → DPTheory.EuclideanClustering.Point d)
  (C : DPTheory.EuclideanClustering.Centers d k),
  DPTheory.EuclideanClustering.cost 1 X C ≤
    DPTheory.EuclideanClustering.cost 1 Y C + ∑ i, dist (X i) (Y i)
```

### `DPTheory.EuclideanClustering.summary_bounds` (`theorem`, L645)

```lean
theorem DPTheory.EuclideanClustering.summary_bounds :
∀ {d n k : ℕ} [inst : NeZero k] {p m : ℕ} [inst_1 : NeZero m],
  p = 1 ∨ p = 2 →
    ∀ (X : Fin n → DPTheory.EuclideanClustering.Point d)
      (B : DPTheory.EuclideanClustering.Centers d m) (C : DPTheory.EuclideanClustering.Centers d k),
      DPTheory.EuclideanClustering.cost p X C ≤
          DPTheory.EuclideanClustering.cost p X B +
            DPTheory.EuclideanClustering.cost p (DPTheory.EuclideanClustering.summary p X B) C ∧
        DPTheory.EuclideanClustering.cost p (DPTheory.EuclideanClustering.summary p X B) C ≤
          ↑p * (DPTheory.EuclideanClustering.cost p X B + DPTheory.EuclideanClustering.cost p X C)
```

### `DPTheory.EuclideanClustering.attained` (`theorem`, L664)

```lean
theorem DPTheory.EuclideanClustering.attained :
∀ {d n : ℕ} (k p : ℕ) [inst : NeZero k] (X : Fin n → DPTheory.EuclideanClustering.Point d),
  ∃ C, DPTheory.EuclideanClustering.cost p X C = DPTheory.EuclideanClustering.optimum k p X
```

### `DPTheory.EuclideanClustering.stage_three` (`theorem`, L674)

```lean
theorem DPTheory.EuclideanClustering.stage_three :
∀ {d n p m : ℕ} [inst : NeZero m] (k : ℕ) [inst_1 : NeZero k],
  p = 1 ∨ p = 2 →
    ∀ (X : Fin n → DPTheory.EuclideanClustering.Point d)
      (B : DPTheory.EuclideanClustering.Centers d m),
      ∃ C,
        DPTheory.EuclideanClustering.cost p (DPTheory.EuclideanClustering.summary p X B) C =
            DPTheory.EuclideanClustering.optimum k p (DPTheory.EuclideanClustering.summary p X B) ∧
          ∀ (w : ℝ),
            1 ≤ w →
              DPTheory.EuclideanClustering.cost p X C ≤
                (2 * ↑p * w + 1) * DPTheory.EuclideanClustering.optimum k p X +
                  (↑p * w + 1) *
                    (DPTheory.EuclideanClustering.cost p X B -
                      DPTheory.EuclideanClustering.optimum k p X)
```

### `DPTheory.EuclideanClustering.line_dist` (`theorem`, L701)

```lean
theorem DPTheory.EuclideanClustering.line_dist :
∀ (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1),
  dist (DPTheory.EuclideanClustering.line x hx) (DPTheory.EuclideanClustering.line y hy) = |x - y|
```

### `DPTheory.EuclideanClustering.tip_gap` (`theorem`, L713)

```lean
theorem DPTheory.EuclideanClustering.tip_gap :
∀ (b : Bool),
  dist (DPTheory.EuclideanClustering.tip b) (DPTheory.EuclideanClustering.inset b) = 1 / 10
```

### `DPTheory.EuclideanClustering.tip_opposite` (`theorem`, L716)

```lean
theorem DPTheory.EuclideanClustering.tip_opposite :
dist (DPTheory.EuclideanClustering.tip true) (DPTheory.EuclideanClustering.tip false) = 2
```

### `DPTheory.EuclideanClustering.radius_one` (`theorem`, L718)

```lean
theorem DPTheory.EuclideanClustering.radius_one :
∀ {d : ℕ} (x : DPTheory.EuclideanClustering.Point d) (C : DPTheory.EuclideanClustering.Centers d 1),
  DPTheory.EuclideanClustering.radius x C = dist x (C 0)
```

### `DPTheory.EuclideanClustering.sample_cost` (`theorem`, L722)

```lean
theorem DPTheory.EuclideanClustering.sample_cost :
∀ {p : ℕ} (b : Bool) (C : DPTheory.EuclideanClustering.Centers 1 1),
  DPTheory.EuclideanClustering.cost p (DPTheory.EuclideanClustering.sample b) C =
    dist (DPTheory.EuclideanClustering.tip b) (C 0) ^ p +
      dist (DPTheory.EuclideanClustering.inset b) (C 0) ^ p
```

### `DPTheory.EuclideanClustering.sample_optimum` (`theorem`, L726)

```lean
theorem DPTheory.EuclideanClustering.sample_optimum :
∀ {p : ℕ},
  p = 1 ∨ p = 2 →
    ∀ (b : Bool),
      0 < DPTheory.EuclideanClustering.optimum 1 p (DPTheory.EuclideanClustering.sample b) ∧
        DPTheory.EuclideanClustering.optimum 1 p (DPTheory.EuclideanClustering.sample b) ≤
          (1 / 10) ^ p
```

### `DPTheory.EuclideanClustering.sample_additive` (`theorem`, L740)

```lean
theorem DPTheory.EuclideanClustering.sample_additive :
∀ {p : ℕ}, p = 1 ∨ p = 2 → DPTheory.EuclideanClustering.additive 1 2 1 p 1024 (1 / 4) < 1 / 8
```

### `DPTheory.EuclideanClustering.strict_improvement` (`theorem`, L752)

```lean
theorem DPTheory.EuclideanClustering.strict_improvement :
∀ {p : ℕ},
  p = 1 ∨ p = 2 →
    ∀ (b : Bool),
      DPTheory.EuclideanClustering.witnessBound p b < 1 / 2 ∧
        1 / 2 <
          DPTheory.EuclideanClustering.cost p (DPTheory.EuclideanClustering.sample b) fun x =>
            DPTheory.EuclideanClustering.origin 1
```

### `DPTheory.EuclideanClustering.incompatible` (`theorem`, L767)

```lean
theorem DPTheory.EuclideanClustering.incompatible :
∀ {p : ℕ} (C : DPTheory.EuclideanClustering.Centers 1 1),
  1 / 2 < DPTheory.EuclideanClustering.cost p (DPTheory.EuclideanClustering.sample true) C ∨
    1 / 2 < DPTheory.EuclideanClustering.cost p (DPTheory.EuclideanClustering.sample false) C
```

### `DPTheory.EuclideanClustering.groups_cost` (`theorem`, L838)

```lean
theorem DPTheory.EuclideanClustering.groups_cost :
∀ {p : ℕ} (C : DPTheory.EuclideanClustering.Centers 1 2),
  DPTheory.EuclideanClustering.cost p DPTheory.EuclideanClustering.groups C =
    DPTheory.EuclideanClustering.radius (DPTheory.EuclideanClustering.tip true) C ^ p +
        DPTheory.EuclideanClustering.radius (DPTheory.EuclideanClustering.inset true) C ^ p +
      (DPTheory.EuclideanClustering.radius (DPTheory.EuclideanClustering.tip false) C ^ p +
        DPTheory.EuclideanClustering.radius (DPTheory.EuclideanClustering.inset false) C ^ p)
```

### `DPTheory.EuclideanClustering.groups_opt` (`theorem`, L843)

```lean
theorem DPTheory.EuclideanClustering.groups_opt :
∀ {p : ℕ},
  p = 1 ∨ p = 2 →
    DPTheory.EuclideanClustering.optimum 2 p DPTheory.EuclideanClustering.groups ≤ 2 * (1 / 10) ^ p
```

### `DPTheory.EuclideanClustering.bag_private` (`theorem`, L906)

```lean
theorem DPTheory.EuclideanClustering.bag_private :
∀ {d m : ℕ} [inst : NeZero m] {ε δ : ℝ} (k p : ℕ) [inst_1 : NeZero k]
  (G : Fin m → DPTheory.EuclideanClustering.Point d),
  0 ≤ ε →
    0 ≤ δ →
      DPTheory.ProbApproxDP (DPTheory.EuclideanClustering.bagRelease k p G ε) DPTheory.AddRemoveAdj
          ε δ ∧
        DPTheory.ProbZCDP (DPTheory.EuclideanClustering.bagRelease k p G ε) DPTheory.AddRemoveAdj ε
```

### `DPTheory.EuclideanClustering.bag_agrees` (`theorem`, L930)

```lean
theorem DPTheory.EuclideanClustering.bag_agrees :
∀ {d n m : ℕ} [inst : NeZero m] (k p : ℕ) [inst_1 : NeZero k]
  (G : Fin m → DPTheory.EuclideanClustering.Point d) (ε : ℝ)
  (X : Fin n → DPTheory.EuclideanClustering.Point d),
  DPTheory.EuclideanClustering.bagRelease k p G ε (DPTheory.EuclideanClustering.bag X) =
    DPTheory.EuclideanClustering.release k p G ε X
```

### `DPTheory.EuclideanClustering.capacity_clustering` (`theorem`, L944)

```lean
theorem DPTheory.EuclideanClustering.capacity_clustering :
∀ {d p : ℕ} {ε δ β : ℝ} (k N : ℕ) [inst : NeZero k],
  0 < d →
    p = 1 ∨ p = 2 →
      0 < ε →
        0 ≤ δ →
          0 < β →
            ∃ M,
              DPTheory.ProbApproxDP M DPTheory.AddRemoveAdj ε δ ∧
                DPTheory.ProbZCDP M DPTheory.AddRemoveAdj ε ∧
                  ∀ n ≤ N,
                    ∀ (X : Fin n → DPTheory.EuclideanClustering.Point d),
                      (M (DPTheory.EuclideanClustering.bag X))
                          {C |
                            DPTheory.EuclideanClustering.optimum k p X +
                                DPTheory.EuclideanClustering.additive d N k p ε β <
                              DPTheory.EuclideanClustering.cost p X C} ≤
                        ENNReal.ofReal β
```

### `DPTheory.EuclideanClustering.Gaussian.epsDeltaClose_of_renyiDiv_le` (`theorem`, L985)

```lean
theorem DPTheory.EuclideanClustering.Gaussian.epsDeltaClose_of_renyiDiv_le :
∀ {β : Type u_2} [inst : MeasurableSpace β] {μ ν : MeasureTheory.Measure β}
  [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν] {r c δ : ℝ},
  1 < r →
    0 ≤ c →
      0 < δ →
        DPTheory.renyiDiv r μ ν ≤ ENNReal.ofReal c →
          DPTheory.EpsDeltaClose μ ν (c + Real.log (1 / δ) / (r - 1)) δ
```

### `DPTheory.EuclideanClustering.Gaussian.probZCDP_to_probApproxDP` (`theorem`, L1106)

```lean
theorem DPTheory.EuclideanClustering.Gaussian.probZCDP_to_probApproxDP :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {M : α → MeasureTheory.Measure β}
  {Adj : α → α → Prop} {ρ δ : ℝ},
  0 < ρ →
    0 < δ →
      δ < 1 →
        DPTheory.ProbZCDP M Adj ρ → DPTheory.ProbApproxDP M Adj (ρ + 2 * √(ρ * Real.log (1 / δ))) δ
```

### `DPTheory.EuclideanClustering.Gaussian.renyiDiv_pi_le_sum` (`theorem`, L1198)

```lean
theorem DPTheory.EuclideanClustering.Gaussian.renyiDiv_pi_le_sum :
∀ {d : ℕ} {β : Fin d → Type u_4} [inst : (i : Fin d) → MeasurableSpace (β i)]
  {μ ν : (i : Fin d) → MeasureTheory.Measure (β i)}
  [∀ (i : Fin d), MeasureTheory.IsProbabilityMeasure (μ i)]
  [∀ (i : Fin d), MeasureTheory.IsProbabilityMeasure (ν i)] {r : ℝ},
  1 < r →
    ∀ {c : Fin d → ℝ},
      (∀ (i : Fin d), 0 ≤ c i) →
        (∀ (i : Fin d), DPTheory.renyiDiv r (μ i) (ν i) ≤ ENNReal.ofReal (c i)) →
          DPTheory.renyiDiv r (MeasureTheory.Measure.pi μ) (MeasureTheory.Measure.pi ν) ≤
            ENNReal.ofReal (∑ i, c i)
```

### `DPTheory.EuclideanClustering.Gaussian.instIsProbabilityMeasureGaussianVecMech` (`theorem`, L1317)

```lean
theorem DPTheory.EuclideanClustering.Gaussian.instIsProbabilityMeasureGaussianVecMech :
∀ {α : Type u_1} {d : ℕ} (q : α → Fin d → ℝ) (v : NNReal) (x : α),
  MeasureTheory.IsProbabilityMeasure (DPTheory.EuclideanClustering.Gaussian.gaussianVecMech q v x)
```

### `DPTheory.EuclideanClustering.Gaussian.gaussianVecMech_probZCDP` (`theorem`, L1321)

```lean
theorem DPTheory.EuclideanClustering.Gaussian.gaussianVecMech_probZCDP :
∀ {α : Type u_1} {d : ℕ} {Adj : α → α → Prop} {q : α → Fin d → ℝ} {Δ₂ ρ : ℝ},
  0 ≤ Δ₂ →
    0 < ρ →
      (∀ (x y : α), Adj x y → ∑ i, (q x i - q y i) ^ 2 ≤ Δ₂ ^ 2) →
        ∀ {v : NNReal},
          v ≠ 0 →
            Δ₂ ^ 2 / (2 * ρ) ≤ ↑v →
              DPTheory.ProbZCDP (DPTheory.EuclideanClustering.Gaussian.gaussianVecMech q v) Adj ρ
```

### `DPTheory.EuclideanClustering.Gaussian.calibration` (`theorem`, L1353)

```lean
theorem DPTheory.EuclideanClustering.Gaussian.calibration :
∀ {ε δ : ℝ},
  0 < ε →
    0 < δ →
      δ < 1 →
        0 < DPTheory.EuclideanClustering.Gaussian.budget ε δ ∧
          DPTheory.EuclideanClustering.Gaussian.budget ε δ +
              2 * √(DPTheory.EuclideanClustering.Gaussian.budget ε δ * Real.log (1 / δ)) =
            ε
```

### `DPTheory.EuclideanClustering.Gaussian.row_energy` (`theorem`, L1371)

```lean
theorem DPTheory.EuclideanClustering.Gaussian.row_energy :
∀ {d m : ℕ} (f : DPTheory.EuclideanClustering.Point d → Fin m)
  (x : DPTheory.EuclideanClustering.Point d),
  ∑ i, DPTheory.EuclideanClustering.Gaussian.flat f x i ^ 2 ≤ 2
```

### `DPTheory.EuclideanClustering.Gaussian.insert_sensitivity` (`theorem`, L1388)

```lean
theorem DPTheory.EuclideanClustering.Gaussian.insert_sensitivity :
∀ {d m : ℕ} (f : DPTheory.EuclideanClustering.Point d → Fin m)
  (X Y : Multiset (DPTheory.EuclideanClustering.Point d)),
  DPTheory.AddRemoveAdj X Y →
    ∑ i,
        (DPTheory.EuclideanClustering.Gaussian.query f X i -
            DPTheory.EuclideanClustering.Gaussian.query f Y i) ^
          2 ≤
      2
```

### `DPTheory.EuclideanClustering.Gaussian.replace_sensitivity` (`theorem`, L1398)

```lean
theorem DPTheory.EuclideanClustering.Gaussian.replace_sensitivity :
∀ {d n m : ℕ} (f : DPTheory.EuclideanClustering.Point d → Fin m)
  (X Y : Fin n → DPTheory.EuclideanClustering.Point d),
  DPTheory.HammingAdj X Y →
    ∑ i,
        (DPTheory.EuclideanClustering.Gaussian.query f (DPTheory.EuclideanClustering.bag X) i -
            DPTheory.EuclideanClustering.Gaussian.query f (DPTheory.EuclideanClustering.bag Y) i) ^
          2 ≤
      8
```

### `DPTheory.EuclideanClustering.Gaussian.renyiDiv_map_le` (`theorem`, L1423)

```lean
theorem DPTheory.EuclideanClustering.Gaussian.renyiDiv_map_le :
∀ {β : Type u_2} {γ : Type u_3} [inst : MeasurableSpace β] [inst_1 : MeasurableSpace γ] {r : ℝ},
  1 < r →
    ∀ (μ ν : MeasureTheory.Measure β) [MeasureTheory.IsProbabilityMeasure μ]
      [MeasureTheory.IsProbabilityMeasure ν] {f : β → γ},
      Measurable f →
        DPTheory.renyiDiv r (MeasureTheory.Measure.map f μ) (MeasureTheory.Measure.map f ν) ≤
          DPTheory.renyiDiv r μ ν
```

### `DPTheory.EuclideanClustering.Gaussian.probZCDP_postprocess_map` (`theorem`, L1583)

```lean
theorem DPTheory.EuclideanClustering.Gaussian.probZCDP_postprocess_map :
∀ {α : Type u_1} {β : Type u_2} {γ : Type u_3} [inst : MeasurableSpace β]
  [inst_1 : MeasurableSpace γ] {M : α → MeasureTheory.Measure β} {Adj : α → α → Prop} {ρ : ℝ},
  DPTheory.ProbZCDP M Adj ρ →
    ∀ {f : β → γ},
      Measurable f → DPTheory.ProbZCDP (fun x => MeasureTheory.Measure.map f (M x)) Adj ρ
```

### `DPTheory.EuclideanClustering.Gaussian.project_continuous` (`theorem`, L1599)

```lean
theorem DPTheory.EuclideanClustering.Gaussian.project_continuous :
∀ {d : ℕ}, Continuous DPTheory.EuclideanClustering.Gaussian.project
```

### `DPTheory.EuclideanClustering.Gaussian.reconstruct_measurable` (`theorem`, L1615)

```lean
theorem DPTheory.EuclideanClustering.Gaussian.reconstruct_measurable :
∀ {d m : ℕ} (τ : ℝ), Measurable (DPTheory.EuclideanClustering.Gaussian.reconstruct τ)
```

### `DPTheory.EuclideanClustering.Gaussian.lift_accounting` (`theorem`, L1636)

```lean
theorem DPTheory.EuclideanClustering.Gaussian.lift_accounting :
∀ {d m : ℕ} {ε δ : ℝ} {A : Type u_1} {adj : A → A → Prop}
  (toBag : A → Multiset (DPTheory.EuclideanClustering.Point d))
  (f : DPTheory.EuclideanClustering.Point d → Fin m) (τ : ℝ) {a : ℝ},
  0 < a →
    0 < ε →
      0 < δ →
        δ < 1 →
          (∀ (X Y : A),
              adj X Y →
                ∑ i,
                    (DPTheory.EuclideanClustering.Gaussian.query f (toBag X) i -
                        DPTheory.EuclideanClustering.Gaussian.query f (toBag Y) i) ^
                      2 ≤
                  a) →
            DPTheory.ProbApproxDP (DPTheory.EuclideanClustering.Gaussian.lift f a ε δ τ ∘ toBag) adj
                ε δ ∧
              DPTheory.ProbZCDP (DPTheory.EuclideanClustering.Gaussian.lift f a ε δ τ ∘ toBag) adj
                (DPTheory.EuclideanClustering.Gaussian.budget ε δ)
```

### `DPTheory.EuclideanClustering.Gaussian.lift_insert_private` (`theorem`, L1661)

```lean
theorem DPTheory.EuclideanClustering.Gaussian.lift_insert_private :
∀ {d m : ℕ} {ε δ : ℝ} (f : DPTheory.EuclideanClustering.Point d → Fin m) (τ : ℝ),
  0 < ε →
    0 < δ →
      δ < 1 →
        DPTheory.ProbApproxDP (DPTheory.EuclideanClustering.Gaussian.lift f 2 ε δ τ)
            DPTheory.AddRemoveAdj ε δ ∧
          DPTheory.ProbZCDP (DPTheory.EuclideanClustering.Gaussian.lift f 2 ε δ τ)
            DPTheory.AddRemoveAdj (DPTheory.EuclideanClustering.Gaussian.budget ε δ)
```

### `DPTheory.EuclideanClustering.Gaussian.lift_replace_private` (`theorem`, L1668)

```lean
theorem DPTheory.EuclideanClustering.Gaussian.lift_replace_private :
∀ {d n m : ℕ} {ε δ : ℝ} (f : DPTheory.EuclideanClustering.Point d → Fin m) (τ : ℝ),
  0 < ε →
    0 < δ →
      δ < 1 →
        DPTheory.ProbApproxDP
            (DPTheory.EuclideanClustering.Gaussian.lift f 8 ε δ τ ∘
              DPTheory.EuclideanClustering.bag)
            DPTheory.HammingAdj ε δ ∧
          DPTheory.ProbZCDP
            (DPTheory.EuclideanClustering.Gaussian.lift f 8 ε δ τ ∘
              DPTheory.EuclideanClustering.bag)
            DPTheory.HammingAdj (DPTheory.EuclideanClustering.Gaussian.budget ε δ)
```

### `DPTheory.EuclideanClustering.Gaussian.project_dist` (`theorem`, L1675)

```lean
theorem DPTheory.EuclideanClustering.Gaussian.project_dist :
∀ {d : ℕ} (v : DPTheory.EuclideanClustering.Vec d) (x : DPTheory.EuclideanClustering.Point d),
  dist (DPTheory.EuclideanClustering.Gaussian.project v) x ≤ 2 * ‖v - ↑x‖
```

### `DPTheory.EuclideanClustering.Gaussian.cell_loss` (`theorem`, L1692)

```lean
theorem DPTheory.EuclideanClustering.Gaussian.cell_loss :
∀ {d : ℕ} (x : DPTheory.EuclideanClustering.Point d) {N τ L : ℝ},
  0 ≤ N →
    0 < τ →
      0 < L →
        ∀ (a : ℝ) (s : DPTheory.EuclideanClustering.Vec d),
          have c :=
            if τ ≤ a then DPTheory.EuclideanClustering.Gaussian.project (a⁻¹ • s)
            else DPTheory.EuclideanClustering.origin d;
          L * (N * dist x c ^ 2) ≤ 4 * L * τ + 5 * L ^ 2 + 4 * (‖s - N • ↑x‖ ^ 2 + (a - N) ^ 2)
```

### `DPTheory.EuclideanClustering.Gaussian.gaussian_energy` (`theorem`, L1725)

```lean
theorem DPTheory.EuclideanClustering.Gaussian.gaussian_energy :
∀ {l : ℕ} (u : Fin l → ℝ) (v : NNReal),
  have μ := MeasureTheory.Measure.pi fun i => ProbabilityTheory.gaussianReal (u i) v;
  MeasureTheory.Integrable (DPTheory.EuclideanClustering.Gaussian.energy u) μ ∧
    ∫ (y : Fin l → ℝ), DPTheory.EuclideanClustering.Gaussian.energy u y ∂μ = ↑l * ↑v
```

### `DPTheory.EuclideanClustering.Gaussian.exact_readout` (`theorem`, L1748)

```lean
theorem DPTheory.EuclideanClustering.Gaussian.exact_readout :
∀ {d n m : ℕ} (f : DPTheory.EuclideanClustering.Point d → Fin m)
  (X : Fin n → DPTheory.EuclideanClustering.Point d) (j : Fin m),
  have s := DPTheory.EuclideanClustering.cell (f ∘ X) j;
  have u := DPTheory.EuclideanClustering.Gaussian.query f (DPTheory.EuclideanClustering.bag X);
  DPTheory.EuclideanClustering.Gaussian.noisyCount u j = ↑s.card ∧
    DPTheory.EuclideanClustering.Gaussian.noisySum u j =
      ↑s.card • ↑(DPTheory.EuclideanClustering.mean X s)
```

### `DPTheory.EuclideanClustering.Gaussian.energy_split` (`theorem`, L1774)

```lean
theorem DPTheory.EuclideanClustering.Gaussian.energy_split :
∀ {d m : ℕ} (u y : DPTheory.EuclideanClustering.Gaussian.Readout d m),
  DPTheory.EuclideanClustering.Gaussian.energy u y =
    ∑ j,
      (‖DPTheory.EuclideanClustering.Gaussian.noisySum y j -
              DPTheory.EuclideanClustering.Gaussian.noisySum u j‖ ^
          2 +
        (DPTheory.EuclideanClustering.Gaussian.noisyCount y j -
            DPTheory.EuclideanClustering.Gaussian.noisyCount u j) ^
          2)
```

### `DPTheory.EuclideanClustering.Gaussian.deterministic_lift` (`theorem`, L1784)

```lean
theorem DPTheory.EuclideanClustering.Gaussian.deterministic_lift :
∀ {d n m : ℕ} [inst : NeZero m] (f : DPTheory.EuclideanClustering.Point d → Fin m)
  (X : Fin n → DPTheory.EuclideanClustering.Point d)
  (y : DPTheory.EuclideanClustering.Gaussian.Readout d m) {τ L : ℝ},
  0 < τ →
    0 < L →
      DPTheory.EuclideanClustering.Gaussian.energy
            (DPTheory.EuclideanClustering.Gaussian.query f (DPTheory.EuclideanClustering.bag X)) y ≤
          ↑m * L ^ 2 →
        DPTheory.EuclideanClustering.cost 2 X
            (DPTheory.EuclideanClustering.Gaussian.reconstruct τ y) ≤
          DPTheory.EuclideanClustering.variance X (f ∘ X) + ↑m * (4 * τ + 9 * L)
```

### `DPTheory.EuclideanClustering.Gaussian.lift_accuracy` (`theorem`, L1814)

```lean
theorem DPTheory.EuclideanClustering.Gaussian.lift_accuracy :
∀ {d n m : ℕ} [inst : NeZero m] {ε δ β : ℝ} (f : DPTheory.EuclideanClustering.Point d → Fin m)
  (X : Fin n → DPTheory.EuclideanClustering.Point d) {τ a : ℝ},
  0 < τ →
    0 < a →
      0 < ε →
        0 < δ →
          δ < 1 →
            0 < β →
              have L :=
                √((↑d + 1) * (a / (2 * DPTheory.EuclideanClustering.Gaussian.budget ε δ)) / β);
              (DPTheory.EuclideanClustering.Gaussian.lift f a ε δ τ
                    (DPTheory.EuclideanClustering.bag X))
                  {C |
                    DPTheory.EuclideanClustering.variance X (f ∘ X) + ↑m * (4 * τ + 9 * L) <
                      DPTheory.EuclideanClustering.cost 2 X C} ≤
                ENNReal.ofReal β
```

### `DPTheory.EuclideanClustering.Gaussian.square_moment` (`theorem`, L1851)

```lean
theorem DPTheory.EuclideanClustering.Gaussian.square_moment :
∀ (u : ℝ) {v : NNReal},
  0 < ↑v →
    ∫⁻ (y : ℝ),
        ENNReal.ofReal (Real.exp ((y - u) ^ 2 / (4 * ↑v))) ∂ProbabilityTheory.gaussianReal u v =
      ENNReal.ofReal √2
```

### `DPTheory.EuclideanClustering.Gaussian.energy_moment` (`theorem`, L1877)

```lean
theorem DPTheory.EuclideanClustering.Gaussian.energy_moment :
∀ {l : ℕ} (u : Fin l → ℝ) {v : NNReal},
  0 < ↑v →
    (∫⁻ (y : Fin l → ℝ),
        ENNReal.ofReal
          (Real.exp
            (DPTheory.EuclideanClustering.Gaussian.energy u y /
              (4 *
                ↑v))) ∂MeasureTheory.Measure.pi fun i => ProbabilityTheory.gaussianReal (u i) v) =
      ENNReal.ofReal (√2 ^ l)
```

### `DPTheory.EuclideanClustering.Gaussian.energy_tail` (`theorem`, L1890)

```lean
theorem DPTheory.EuclideanClustering.Gaussian.energy_tail :
∀ {β : ℝ} {l : ℕ} (u : Fin l → ℝ) {v : NNReal},
  0 < ↑v →
    0 < β →
      (MeasureTheory.Measure.pi fun i => ProbabilityTheory.gaussianReal (u i) v)
          {y |
            4 * ↑v * (↑l + Real.log (1 / β)) ≤ DPTheory.EuclideanClustering.Gaussian.energy u y} ≤
        ENNReal.ofReal β
```

### `DPTheory.EuclideanClustering.Gaussian.lift_log_tail` (`theorem`, L1918)

```lean
theorem DPTheory.EuclideanClustering.Gaussian.lift_log_tail :
∀ {d n m : ℕ} [inst : NeZero m] {ε δ β : ℝ} (f : DPTheory.EuclideanClustering.Point d → Fin m)
  (X : Fin n → DPTheory.EuclideanClustering.Point d) {τ a : ℝ},
  0 < τ →
    0 < a →
      0 < ε →
        0 < δ →
          δ < 1 →
            0 < β →
              β < 1 →
                have L :=
                  √(4 * (a / (2 * DPTheory.EuclideanClustering.Gaussian.budget ε δ)) *
                      (↑d + 1 + Real.log (1 / β)));
                (DPTheory.EuclideanClustering.Gaussian.lift f a ε δ τ
                      (DPTheory.EuclideanClustering.bag X))
                    {C |
                      DPTheory.EuclideanClustering.variance X (f ∘ X) + ↑m * (4 * τ + 9 * L) <
                        DPTheory.EuclideanClustering.cost 2 X C} ≤
                  ENNReal.ofReal β
```

### `DPTheory.EuclideanClustering.Gaussian.budget_sandwich` (`theorem`, L1948)

```lean
theorem DPTheory.EuclideanClustering.Gaussian.budget_sandwich :
∀ {ε δ : ℝ},
  0 < ε →
    0 < δ →
      δ < 1 →
        ε ≤ Real.log (1 / δ) →
          ε ^ 2 / ((1 + √2) ^ 2 * Real.log (1 / δ)) ≤
              DPTheory.EuclideanClustering.Gaussian.budget ε δ ∧
            DPTheory.EuclideanClustering.Gaussian.budget ε δ ≤ ε ^ 2 / (4 * Real.log (1 / δ))
```

### `DPTheory.EuclideanClustering.Gaussian.one_mean` (`theorem`, L1977)

```lean
theorem DPTheory.EuclideanClustering.Gaussian.one_mean :
∀ {ε δ β : ℝ} (d n : ℕ),
  0 < ε →
    0 < δ →
      δ < 1 →
        0 < β →
          β < 1 →
            have L :=
              √(4 * (8 / (2 * DPTheory.EuclideanClustering.Gaussian.budget ε δ)) *
                  (↑d + 1 + Real.log (1 / β)));
            have M :=
              DPTheory.EuclideanClustering.Gaussian.lift (fun x => 0) 8 ε δ L ∘
                DPTheory.EuclideanClustering.bag;
            DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ ∧
              DPTheory.ProbZCDP M DPTheory.HammingAdj
                  (DPTheory.EuclideanClustering.Gaussian.budget ε δ) ∧
                ∀ (X : Fin n → DPTheory.EuclideanClustering.Point d),
                  (M X)
                      {C |
                        DPTheory.EuclideanClustering.optimum 1 2 X + 13 * L <
                          DPTheory.EuclideanClustering.cost 2 X C} ≤
                    ENNReal.ofReal β
```

## 3. Compiled Non-Vacuity Witnesses (4)

### `DPTheory.EuclideanClustering.sample_witness` (`theorem`, L797)

```lean
theorem DPTheory.EuclideanClustering.sample_witness :
∀ {p : ℕ}, p = 1 ∨ p = 2 → DPTheory.EuclideanClustering.Witness p
```

### `DPTheory.EuclideanClustering.median_witness` (`theorem`, L811)

```lean
theorem DPTheory.EuclideanClustering.median_witness :
DPTheory.EuclideanClustering.Witness 1
```

### `DPTheory.EuclideanClustering.means_witness` (`theorem`, L812)

```lean
theorem DPTheory.EuclideanClustering.means_witness :
DPTheory.EuclideanClustering.Witness 2
```

### `DPTheory.EuclideanClustering.two_center_witness` (`theorem`, L861)

```lean
theorem DPTheory.EuclideanClustering.two_center_witness :
∀ {p : ℕ},
  p = 1 ∨ p = 2 →
    ∃ M,
      DPTheory.EuclideanClustering.Guarantee 1 4 2 p 1024 0 (1 / 4) (2 * ↑p + 1 + 1 / 8) M ∧
        (M DPTheory.EuclideanClustering.groups)
              {C | 1 < DPTheory.EuclideanClustering.cost p DPTheory.EuclideanClustering.groups C} ≤
            ENNReal.ofReal (1 / 4) ∧
          ∀ (c : DPTheory.EuclideanClustering.Point 1),
            1 < DPTheory.EuclideanClustering.cost p DPTheory.EuclideanClustering.groups fun x => c
```

## 4. Negative-Control / Anti-Gaming Theorems (3)

### `DPTheory.EuclideanClustering.input_independent_fails` (`theorem`, L779)

```lean
theorem DPTheory.EuclideanClustering.input_independent_fails :
∀ {p : ℕ} (μ : MeasureTheory.Measure (DPTheory.EuclideanClustering.Centers 1 1))
  [MeasureTheory.IsProbabilityMeasure μ],
  ¬∀ (b : Bool),
      μ
          {C |
            1 / 2 < DPTheory.EuclideanClustering.cost p (DPTheory.EuclideanClustering.sample b) C} ≤
        ENNReal.ofReal (1 / 4)
```

### `DPTheory.EuclideanClustering.zero_rejected` (`theorem`, L814)

```lean
theorem DPTheory.EuclideanClustering.zero_rejected :
∀ (ε δ : ℝ), ¬DPTheory.ProbApproxDP (fun x => 0) DPTheory.HammingAdj ε δ
```

### `DPTheory.EuclideanClustering.centroid_rejected` (`theorem`, L820)

```lean
theorem DPTheory.EuclideanClustering.centroid_rejected :
∀ {δ : ℝ} (ε : ℝ),
  δ < 1 →
    ¬DPTheory.ProbApproxDP
        (fun X => MeasureTheory.Measure.dirac (DPTheory.EuclideanClustering.mean X Finset.univ))
        DPTheory.HammingAdj ε δ
```

## 5. Index of Remaining Public Declarations (0)

_None._
