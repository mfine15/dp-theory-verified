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
| Headline Transitive Local Defs Included | 29 / 29 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 4 |
| Negative-Control / Anti-Gaming Theorems | 3 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (39)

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

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (20)

### `DPTheory.EuclideanClustering.zcdp_of_pure` (`theorem`, L201)

```lean
theorem DPTheory.EuclideanClustering.zcdp_of_pure :
∀ {A : Type u_1} {B : Type u_2} [inst : MeasurableSpace B] {M : A → MeasureTheory.Measure B}
  {adj : A → A → Prop} {ε : ℝ}, DPTheory.ProbPureDP M adj ε → DPTheory.ProbZCDP M adj ε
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

## 5. Index of Remaining Public Declarations (65)

| Line | Kind | Declaration |
|---:|---|---|
| L68 | `theorem` | `DPTheory.EuclideanClustering.exists_euclidean_net` |
| L181 | `theorem` | `DPTheory.EuclideanClustering.hammingAdj_exists_diff` |
| L247 | `theorem` | `DPTheory.EuclideanClustering.radius_le` |
| L251 | `theorem` | `DPTheory.EuclideanClustering.nearest_exists` |
| L258 | `theorem` | `DPTheory.EuclideanClustering.radius_nn` |
| L261 | `theorem` | `DPTheory.EuclideanClustering.diameter` |
| L266 | `theorem` | `DPTheory.EuclideanClustering.radius_two` |
| L272 | `theorem` | `DPTheory.EuclideanClustering.assignment_cost` |
| L276 | `theorem` | `DPTheory.EuclideanClustering.cost_nn` |
| L282 | `theorem` | `DPTheory.EuclideanClustering.opt_le` |
| L285 | `theorem` | `DPTheory.EuclideanClustering.opt_nn` |
| L289 | `theorem` | `DPTheory.EuclideanClustering.continuous_cost` |
| L369 | `theorem` | `DPTheory.EuclideanClustering.finite_tail` |
| L398 | `theorem` | `DPTheory.EuclideanClustering.exists_grid` |
| L413 | `theorem` | `DPTheory.EuclideanClustering.snap_cost` |
| L434 | `theorem` | `DPTheory.EuclideanClustering.grid_competitor` |
| L492 | `theorem` | `DPTheory.EuclideanClustering.private_clustering` |
| L501 | `theorem` | `DPTheory.EuclideanClustering.private_kmedian` |
| L507 | `theorem` | `DPTheory.EuclideanClustering.private_kmeans` |
| L533 | `theorem` | `DPTheory.EuclideanClustering.centered_sum` |
| L543 | `theorem` | `DPTheory.EuclideanClustering.pythagoras` |
| L557 | `def` | `DPTheory.EuclideanClustering.scatter` |
| L560 | `theorem` | `DPTheory.EuclideanClustering.cell_bounds` |
| L578 | `def` | `DPTheory.EuclideanClustering.cell` |
| L580 | `def` | `DPTheory.EuclideanClustering.representatives` |
| L583 | `def` | `DPTheory.EuclideanClustering.variance` |
| L587 | `theorem` | `DPTheory.EuclideanClustering.weighted_identity` |
| L601 | `theorem` | `DPTheory.EuclideanClustering.snapping` |
| L615 | `def` | `DPTheory.EuclideanClustering.labels` |
| L617 | `theorem` | `DPTheory.EuclideanClustering.variance_bound` |
| L632 | `theorem` | `DPTheory.EuclideanClustering.median_transport` |
| L642 | `def` | `DPTheory.EuclideanClustering.summary` |
| L645 | `theorem` | `DPTheory.EuclideanClustering.summary_bounds` |
| L664 | `theorem` | `DPTheory.EuclideanClustering.attained` |
| L674 | `theorem` | `DPTheory.EuclideanClustering.stage_three` |
| L701 | `theorem` | `DPTheory.EuclideanClustering.line_dist` |
| L713 | `theorem` | `DPTheory.EuclideanClustering.tip_gap` |
| L716 | `theorem` | `DPTheory.EuclideanClustering.tip_opposite` |
| L718 | `theorem` | `DPTheory.EuclideanClustering.radius_one` |
| L722 | `theorem` | `DPTheory.EuclideanClustering.sample_cost` |
| L726 | `theorem` | `DPTheory.EuclideanClustering.sample_optimum` |
| L740 | `theorem` | `DPTheory.EuclideanClustering.sample_additive` |
| L752 | `theorem` | `DPTheory.EuclideanClustering.strict_improvement` |
| L767 | `theorem` | `DPTheory.EuclideanClustering.incompatible` |
| L838 | `theorem` | `DPTheory.EuclideanClustering.groups_cost` |
| L843 | `theorem` | `DPTheory.EuclideanClustering.groups_opt` |
| L930 | `theorem` | `DPTheory.EuclideanClustering.bag_agrees` |
| L1317 | `theorem` | `DPTheory.EuclideanClustering.Gaussian.instIsProbabilityMeasureGaussianVecMech` |
| L1353 | `theorem` | `DPTheory.EuclideanClustering.Gaussian.calibration` |
| L1371 | `theorem` | `DPTheory.EuclideanClustering.Gaussian.row_energy` |
| L1599 | `theorem` | `DPTheory.EuclideanClustering.Gaussian.project_continuous` |
| L1615 | `theorem` | `DPTheory.EuclideanClustering.Gaussian.reconstruct_measurable` |
| L1675 | `theorem` | `DPTheory.EuclideanClustering.Gaussian.project_dist` |
| L1692 | `theorem` | `DPTheory.EuclideanClustering.Gaussian.cell_loss` |
| L1723 | `def` | `DPTheory.EuclideanClustering.Gaussian.energy` |
| L1725 | `theorem` | `DPTheory.EuclideanClustering.Gaussian.gaussian_energy` |
| L1748 | `theorem` | `DPTheory.EuclideanClustering.Gaussian.exact_readout` |
| L1774 | `theorem` | `DPTheory.EuclideanClustering.Gaussian.energy_split` |
| L1784 | `theorem` | `DPTheory.EuclideanClustering.Gaussian.deterministic_lift` |
| L1814 | `theorem` | `DPTheory.EuclideanClustering.Gaussian.lift_accuracy` |
| L1851 | `theorem` | `DPTheory.EuclideanClustering.Gaussian.square_moment` |
| L1877 | `theorem` | `DPTheory.EuclideanClustering.Gaussian.energy_moment` |
| L1890 | `theorem` | `DPTheory.EuclideanClustering.Gaussian.energy_tail` |
| L1918 | `theorem` | `DPTheory.EuclideanClustering.Gaussian.lift_log_tail` |
| L1948 | `theorem` | `DPTheory.EuclideanClustering.Gaussian.budget_sandwich` |
