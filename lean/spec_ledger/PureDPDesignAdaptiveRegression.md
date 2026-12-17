# Kernel SpecAudit Ledger: `PureDPDesignAdaptiveRegression.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/PureDPDesignAdaptiveRegression.lean` |
| Module | `DPTheory.Papers.PureDPDesignAdaptiveRegression` |
| SHA-256 | `1db48bba0cf3a81ce2831fc28675f3c02190f4fd4a7e71fb43f2f547c34fea7d` |
| Line Count | 2,674 |
| Total Local Kernel Declarations | 300 |
| User-Visible Declarations | 183 (174 public, 9 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 0 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 51 / 51 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 8 |
| Negative-Control / Anti-Gaming Theorems | 4 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (54)

### `DPTheory.DesignAdaptive.edits` (`def`, L86)

```lean
def DPTheory.DesignAdaptive.edits :
{n : ℕ} → {X : Type u_1} → [DecidableEq X] → ((Fin n → X) → Prop) → (Fin n → X) → ℕ
:=
fun {n} {X} [DecidableEq X] P s => Nat.find ⋯
```

### `DPTheory.DesignAdaptive.weight` (`def`, L115)

```lean
def DPTheory.DesignAdaptive.weight :
{n : ℕ} →
  {X : Type u_1} →
    {Y : Type u_2} → [DecidableEq X] → (Y → (Fin n → X) → Prop) → ℝ → (Fin n → X) → Y → ENNReal
:=
fun {n} {X} {Y} [DecidableEq X] P ε s θ =>
  ENNReal.ofReal (Real.exp (-(ε / 2) * ↑(DPTheory.DesignAdaptive.edits (P θ) s)))
```

### `DPTheory.DesignAdaptive.raw` (`def`, L118)

```lean
def DPTheory.DesignAdaptive.raw :
{n : ℕ} →
  {X : Type u_1} →
    {Y : Type u_2} →
      [DecidableEq X] →
        [inst : MeasurableSpace Y] →
          MeasureTheory.Measure Y →
            (Y → (Fin n → X) → Prop) → ℝ → (Fin n → X) → MeasureTheory.Measure Y
:=
fun {n} {X} {Y} [DecidableEq X] [MeasurableSpace Y] μ P ε s =>
  μ.withDensity (DPTheory.DesignAdaptive.weight P ε s)
```

### `DPTheory.DesignAdaptive.shell` (`def`, L120)

```lean
def DPTheory.DesignAdaptive.shell :
{n : ℕ} →
  {X : Type u_1} →
    {Y : Type u_2} →
      [DecidableEq X] →
        [inst : MeasurableSpace Y] →
          MeasureTheory.Measure Y →
            (Y → (Fin n → X) → Prop) → ℝ → (Fin n → X) → MeasureTheory.Measure Y
:=
fun {n} {X} {Y} [DecidableEq X] [MeasurableSpace Y] μ P ε s =>
  ((DPTheory.DesignAdaptive.raw μ P ε s) Set.univ)⁻¹ • DPTheory.DesignAdaptive.raw μ P ε s
```

### `DPTheory.DesignAdaptive.V` (`abbrev`, L208)

```lean
abbrev DPTheory.DesignAdaptive.V :
ℕ → Type
:=
fun d => EuclideanSpace ℝ (Fin d)
```

### `DPTheory.DesignAdaptive.Row` (`abbrev`, L209)

```lean
abbrev DPTheory.DesignAdaptive.Row :
ℕ → Type
:=
fun d => DPTheory.DesignAdaptive.V d × ℝ
```

### `DPTheory.DesignAdaptive.energy` (`def`, L212)

```lean
def DPTheory.DesignAdaptive.energy :
{n d : ℕ} →
  (Fin n → DPTheory.DesignAdaptive.Row d) → DPTheory.DesignAdaptive.V d → Finset (Fin n) → ℝ
:=
fun {n d} s v T => (∑ i ∈ T, inner ℝ (s i).1 v ^ 2) / ↑n
```

### `DPTheory.DesignAdaptive.crossTerm` (`def`, L215)

```lean
def DPTheory.DesignAdaptive.crossTerm :
{n d : ℕ} →
  (ℝ → ℝ) →
    (Fin n → DPTheory.DesignAdaptive.Row d) →
      DPTheory.DesignAdaptive.V d → DPTheory.DesignAdaptive.V d → Finset (Fin n) → ℝ
:=
fun {n d} g s θ v T => (∑ i ∈ T, ((s i).2 - g (inner ℝ (s i).1 θ)) * inner ℝ (s i).1 v) / ↑n
```

### `DPTheory.DesignAdaptive.resilient` (`def`, L218)

```lean
def DPTheory.DesignAdaptive.resilient :
{n d : ℕ} → ℝ → (Fin n → DPTheory.DesignAdaptive.Row d) → DPTheory.DesignAdaptive.V d → Prop
:=
fun {n d} η s v =>
  ∀ (T : Finset (Fin n)),
    ↑T.card ≤ η * ↑n →
      DPTheory.DesignAdaptive.energy s v T ≤ DPTheory.DesignAdaptive.energy s v Finset.univ / 4
```

### `DPTheory.DesignAdaptive.goodLevel` (`def`, L221)

```lean
def DPTheory.DesignAdaptive.goodLevel :
{n d : ℕ} →
  (ℝ → ℝ) →
    ℝ →
      ℝ →
        ℝ → ℝ → ℝ → ℕ → DPTheory.DesignAdaptive.V d → (Fin n → DPTheory.DesignAdaptive.Row d) → Prop
:=
fun {n d} g η C σ τ slack m θ s =>
  ∀ (v : DPTheory.DesignAdaptive.V d),
    ‖v‖ ^ 2 / (↑m + 1) ≤ DPTheory.DesignAdaptive.energy s v Finset.univ ∧
      |DPTheory.DesignAdaptive.crossTerm g s θ v Finset.univ| ≤
          τ * √(DPTheory.DesignAdaptive.energy s v Finset.univ) ∧
        DPTheory.DesignAdaptive.resilient η s v ∧
          ∀ (T : Finset (Fin n)),
            0 < T.card →
              ↑T.card ≤ η * ↑n →
                |DPTheory.DesignAdaptive.crossTerm g s θ v T| ≤
                  C * (σ * (↑T.card / ↑n) * Real.log (Real.exp 1 * ↑n / ↑T.card) + slack) *
                    √(DPTheory.DesignAdaptive.energy s v Finset.univ)
```

### `DPTheory.DesignAdaptive.good` (`def`, L231)

```lean
def DPTheory.DesignAdaptive.good :
{n d : ℕ} →
  (ℝ → ℝ) →
    ℝ → ℝ → ℝ → ℝ → ℝ → DPTheory.DesignAdaptive.V d → (Fin n → DPTheory.DesignAdaptive.Row d) → Prop
:=
fun {n d} g η C σ τ slack θ s => ∃ m, DPTheory.DesignAdaptive.goodLevel g η C σ τ slack m θ s
```

### `DPTheory.DesignAdaptive.ballShell` (`def`, L234)

```lean
def DPTheory.DesignAdaptive.ballShell :
{n d : ℕ} →
  ℝ →
    (DPTheory.DesignAdaptive.V d → (Fin n → DPTheory.DesignAdaptive.Row d) → Prop) →
      ℝ →
        (Fin n → DPTheory.DesignAdaptive.Row d) →
          MeasureTheory.Measure (DPTheory.DesignAdaptive.V d)
:=
fun {n d} R P ε =>
  DPTheory.DesignAdaptive.shell (MeasureTheory.volume.restrict (Metric.closedBall 0 R)) P ε
```

### `DPTheory.DesignAdaptive.varianceGood` (`def`, L254)

```lean
def DPTheory.DesignAdaptive.varianceGood :
{n : ℕ} → ℝ → ℝ → (Fin n → ℝ × ℝ) → Prop
:=
fun {n} η s x =>
  have v := (∑ i, (x i).1 ^ 2) / ↑n;
  s / 4 ≤ v ∧
    v ≤ 4 * s ∧ ∀ (T : Finset (Fin n)), ↑T.card ≤ η * ↑n → (∑ i ∈ T, (x i).1 ^ 2) / ↑n ≤ v / 4
```

### `DPTheory.DesignAdaptive.gridScore` (`def`, L259)

```lean
def DPTheory.DesignAdaptive.gridScore :
{n : ℕ} → (J : ℕ) → ℝ → (Fin n → ℝ × ℝ) → Fin (J + 1) → ℝ
:=
fun {n} J η x j =>
  -↑(DPTheory.DesignAdaptive.edits (DPTheory.DesignAdaptive.varianceGood η (2⁻¹ ^ ↑j)) x)
```

### `DPTheory.DesignAdaptive.close` (`def`, L274)

```lean
def DPTheory.DesignAdaptive.close :
{n d : ℕ} →
  ℝ →
    ℝ →
      DPTheory.DesignAdaptive.V d →
        DPTheory.DesignAdaptive.V d → (Fin n → DPTheory.DesignAdaptive.Row d) → Prop
:=
fun {n d} η σ a b s =>
  DPTheory.DesignAdaptive.energy s (b - a) Finset.univ ≤ σ ^ 2 ∧
    DPTheory.DesignAdaptive.resilient η s (b - a)
```

### `DPTheory.DesignAdaptive.interval` (`def`, L280)

```lean
def DPTheory.DesignAdaptive.interval :
ℕ → Set ℝ
:=
fun j => Set.Icc (3 / 4 * 2 ^ j) (5 / 4 * 2 ^ j)
```

### `DPTheory.DesignAdaptive.shear` (`def`, L393)

```lean
def DPTheory.DesignAdaptive.shear :
{d : ℕ} → ℝ → DPTheory.DesignAdaptive.V d → ℝ → DPTheory.DesignAdaptive.V d → ℝ
:=
fun {d} R u a b => (a / R) ^ 2 + ‖b - a • u‖ ^ 2 / 4
```

### `DPTheory.DesignAdaptive.embedScalar` (`def`, L593)

```lean
def DPTheory.DesignAdaptive.embedScalar :
ℝ × ℝ → DPTheory.DesignAdaptive.Row 1
:=
fun r => (WithLp.toLp 2 fun x => r.1, r.2)
```

### `DPTheory.DesignAdaptive.localized` (`def`, L595)

```lean
def DPTheory.DesignAdaptive.localized :
{n : ℕ} →
  (J : ℕ) →
    ℝ →
      ℝ →
        ℝ →
          ℝ →
            ℝ →
              ℝ →
                Fin (J + 1) → (Fin n → ℝ × ℝ) → MeasureTheory.Measure (DPTheory.DesignAdaptive.V 1)
:=
fun {n} J Γ σ η α C ε j s =>
  DPTheory.DesignAdaptive.ballShell (8 * (Γ + 1) * σ / √(2⁻¹ ^ ↑j))
    (DPTheory.DesignAdaptive.good id η C σ (α * σ / 2) (α * σ)) ε fun i =>
    DPTheory.DesignAdaptive.embedScalar (s i)
```

### `DPTheory.DesignAdaptive.blockMass` (`def`, L629)

```lean
def DPTheory.DesignAdaptive.blockMass :
{L : ℕ} → (Fin L → ℕ) → Fin L → ℝ
:=
fun {L} k j => ↑(k j) * 2⁻¹ ^ ↑j
```

### `DPTheory.DesignAdaptive.budget` (`def`, L631)

```lean
def DPTheory.DesignAdaptive.budget :
{L : ℕ} → (Fin L → ℕ) → ℝ → Fin L → ℝ
:=
fun {L} k ε j =>
  ε / 2 * DPTheory.DesignAdaptive.blockMass k j / ∑ i, DPTheory.DesignAdaptive.blockMass k i
```

### `DPTheory.DesignAdaptive.residualRow` (`def`, L646)

```lean
def DPTheory.DesignAdaptive.residualRow :
{d k : ℕ} →
  (Fin d → ℝ) →
    DPTheory.DesignAdaptive.V d →
      (Fin k → Fin d) → DPTheory.DesignAdaptive.Row d → DPTheory.DesignAdaptive.Row k
:=
fun {d k} a θ idx x => (WithLp.toLp 2 fun i => a (idx i) * x.1.ofLp (idx i), x.2 - inner ℝ x.1 θ)
```

### `DPTheory.DesignAdaptive.refinement` (`def`, L650)

```lean
def DPTheory.DesignAdaptive.refinement :
{n d k : ℕ} →
  (Fin d → ℝ) →
    DPTheory.DesignAdaptive.V d →
      (Fin k → Fin d) →
        ℝ →
          ℝ →
            ℝ →
              ℝ →
                ℝ →
                  ℝ →
                    (Fin n → DPTheory.DesignAdaptive.Row d) →
                      MeasureTheory.Measure (DPTheory.DesignAdaptive.V k)
:=
fun {n d k} a θ idx ε η C σ α threshold s =>
  if k = 0 ∨ ↑n < threshold * (↑k + ↑k / ε) ∨ 1 / 8 ≤ α then MeasureTheory.Measure.dirac 0
  else
    DPTheory.DesignAdaptive.ballShell (4 * σ)
      (DPTheory.DesignAdaptive.good id η C σ (α * σ / 2) (α * σ)) ε fun i =>
      DPTheory.DesignAdaptive.residualRow a θ idx (s i)
```

### `DPTheory.DesignAdaptive.excess` (`def`, L690)

```lean
def DPTheory.DesignAdaptive.excess :
(ℝ → ℝ) → ℝ → ℝ → ℝ
:=
fun ψ t s => ψ (t + s) - ψ t - deriv ψ t * s
```

### `DPTheory.DesignAdaptive.lapCDF` (`def`, L786)

```lean
def DPTheory.DesignAdaptive.lapCDF :
ℝ → ℝ
:=
fun x => if x ≤ 0 then Real.exp x / 2 else 1 - Real.exp (-x) / 2
```

### `DPTheory.DesignAdaptive.margin` (`def`, L840)

```lean
def DPTheory.DesignAdaptive.margin :
{n d : ℕ} →
  ℝ →
    ℝ →
      ℝ →
        DPTheory.DesignAdaptive.V d →
          DPTheory.DesignAdaptive.V d → (Fin n → DPTheory.DesignAdaptive.Row d) → ℝ
:=
fun {n d} η σ ε a b s =>
  ε * (η * ↑n / 2 - ↑(DPTheory.DesignAdaptive.edits (DPTheory.DesignAdaptive.close η σ a b) s))
```

### `DPTheory.DesignAdaptive.lapGate` (`def`, L843)

```lean
def DPTheory.DesignAdaptive.lapGate :
{n d : ℕ} →
  ℝ →
    ℝ →
      ℝ →
        DPTheory.DesignAdaptive.V d →
          DPTheory.DesignAdaptive.V d →
            (Fin n → DPTheory.DesignAdaptive.Row d) →
              MeasureTheory.Measure (DPTheory.DesignAdaptive.V d)
:=
fun {n d} η σ ε a b s =>
  ENNReal.ofReal (DPTheory.DesignAdaptive.lapCDF (DPTheory.DesignAdaptive.margin η σ ε a b s)) •
      MeasureTheory.Measure.dirac b +
    ENNReal.ofReal (DPTheory.DesignAdaptive.lapCDF (-DPTheory.DesignAdaptive.margin η σ ε a b s)) •
      MeasureTheory.Measure.dirac a
```

### `DPTheory.DesignAdaptive.gatedEstimator` (`def`, L994)

```lean
def DPTheory.DesignAdaptive.gatedEstimator :
{n d : ℕ} →
  ((Fin n → DPTheory.DesignAdaptive.Row d) → MeasureTheory.Measure (DPTheory.DesignAdaptive.V d)) →
    ((Fin n → DPTheory.DesignAdaptive.Row d) →
        MeasureTheory.Measure (DPTheory.DesignAdaptive.V d)) →
      ℝ →
        ℝ →
          ℝ →
            (Fin (n + n + n) → DPTheory.DesignAdaptive.Row d) →
              MeasureTheory.Measure (DPTheory.DesignAdaptive.V d)
:=
fun {n d} A B η σ ε s =>
  have ab := fun t =>
    (A fun i => t (Fin.castAdd n i)).bind fun a =>
      MeasureTheory.Measure.map (Prod.mk a) (B fun i => t (Fin.natAdd n i));
  (ab fun i => s (Fin.castAdd n i)).bind fun p =>
    DPTheory.DesignAdaptive.lapGate η σ ε p.1 p.2 fun i => s (Fin.natAdd (n + n) i)
```

### `DPTheory.DesignAdaptive.shearLoss` (`def`, L1032)

```lean
def DPTheory.DesignAdaptive.shearLoss :
{d : ℕ} → ℝ → ℝ → DPTheory.DesignAdaptive.V d → ℝ × DPTheory.DesignAdaptive.V d → ℝ
:=
fun {d} R Γ u p => DPTheory.DesignAdaptive.shear R u (p.1 - Γ * R) (p.2 - (Γ * R) • u)
```

### `DPTheory.DesignAdaptive.ols` (`def`, L1144)

```lean
def DPTheory.DesignAdaptive.ols :
{n : ℕ} → (Fin n → ℝ × ℝ) → ℝ
:=
fun {n} s => (∑ i, (s i).1 * (s i).2) / ∑ i, (s i).1 ^ 2
```

### `DPTheory.DesignAdaptive.jointRefinement` (`def`, L1315)

```lean
def DPTheory.DesignAdaptive.jointRefinement :
{n d L : ℕ} →
  (k : Fin L → ℕ) →
    (Fin d → ℝ) →
      ((j : Fin L) → Fin (k j) → Fin d) →
        (Fin L → ℝ) →
          (Fin L → ℝ) →
            (Fin L → ℝ) →
              ℝ →
                ℝ →
                  ℝ →
                    DPTheory.DesignAdaptive.V d →
                      (Fin n → DPTheory.DesignAdaptive.Row d) →
                        MeasureTheory.Measure
                          (DPTheory.DesignAdaptive.V d ×
                            ((i : Fin L) → DPTheory.DesignAdaptive.V (k i)))
:=
fun {n d L} k a idx e α threshold η C σ θ s =>
  (MeasureTheory.Measure.dirac θ).prod
    (MeasureTheory.Measure.pi fun j =>
      DPTheory.DesignAdaptive.refinement a θ (idx j) (e j) η C σ (α j) (threshold j) s)
```

### `DPTheory.DesignAdaptive.whiten` (`def`, L1355)

```lean
def DPTheory.DesignAdaptive.whiten :
{d : ℕ} → (Fin d → ℝ) → DPTheory.DesignAdaptive.Row d → DPTheory.DesignAdaptive.Row d
:=
fun {d} a x => (WithLp.toLp 2 fun i => a i * x.1.ofLp i, x.2)
```

### `DPTheory.DesignAdaptive.projectBack` (`def`, L1358)

```lean
def DPTheory.DesignAdaptive.projectBack :
{d : ℕ} → (Fin d → ℝ) → ℝ → DPTheory.DesignAdaptive.V d → DPTheory.DesignAdaptive.V d
:=
fun {d} a R v => WithLp.toLp 2 fun i => a i * (R / max R ‖v‖) * v.ofLp i
```

### `DPTheory.DesignAdaptive.coarse` (`def`, L1361)

```lean
def DPTheory.DesignAdaptive.coarse :
{n d : ℕ} →
  (Fin d → ℝ) →
    ℝ →
      ℝ →
        ℝ →
          ℝ →
            ℝ →
              (Fin n → DPTheory.DesignAdaptive.Row d) →
                MeasureTheory.Measure (DPTheory.DesignAdaptive.V d)
:=
fun {n d} a Γ σ η C ε s =>
  MeasureTheory.Measure.map (DPTheory.DesignAdaptive.projectBack a (Γ * σ))
    (DPTheory.DesignAdaptive.ballShell (2 * ((Γ + 1) * σ))
      (DPTheory.DesignAdaptive.good id η C σ (σ / 32) (σ / 16)) ε fun i =>
      DPTheory.DesignAdaptive.whiten a (s i))
```

### `DPTheory.DesignAdaptive.removed` (`def`, L1397)

```lean
def DPTheory.DesignAdaptive.removed :
{n d : ℕ} →
  (Fin n → DPTheory.DesignAdaptive.Row d) → (Fin n → DPTheory.DesignAdaptive.Row d) → Finset (Fin n)
:=
fun {n d} s t => {i | s i ≠ t i}
```

### `DPTheory.DesignAdaptive.deletionCost` (`def`, L1437)

```lean
def DPTheory.DesignAdaptive.deletionCost :
ℝ → ℝ → ℝ → ℝ → ℕ → ℕ → ℝ
:=
fun C σ τ slack n k => τ + C * (σ * (↑k / ↑n) * Real.log (Real.exp 1 * ↑n / ↑k) + slack)
```

### `DPTheory.DesignAdaptive.variance` (`def`, L1514)

```lean
def DPTheory.DesignAdaptive.variance :
{n : ℕ} → (Fin n → ℝ × ℝ) → Finset (Fin n) → ℝ
:=
fun {n} x T => (∑ i ∈ T, (x i).1 ^ 2) / ↑n
```

### `DPTheory.DesignAdaptive.cosinePrior` (`def`, L1613)

```lean
def DPTheory.DesignAdaptive.cosinePrior :
ℝ → ℝ → ℝ
:=
fun r x => Real.cos (Real.pi * x / (2 * r)) ^ 2 / r
```

### `DPTheory.DesignAdaptive.cosineSlope` (`def`, L1614)

```lean
def DPTheory.DesignAdaptive.cosineSlope :
ℝ → ℝ → ℝ
:=
fun r x => -(Real.pi / r ^ 2) * Real.sin (Real.pi * x / (2 * r)) * Real.cos (Real.pi * x / (2 * r))
```

### `DPTheory.DesignAdaptive.softplus` (`def`, L1964)

```lean
def DPTheory.DesignAdaptive.softplus :
ℝ → ℝ
:=
fun t => Real.log (1 + Real.exp t)
```

### `DPTheory.DesignAdaptive.reassemble` (`def`, L2039)

```lean
def DPTheory.DesignAdaptive.reassemble :
{d L : ℕ} →
  (Fin d → ℝ) →
    (k : Fin L → ℕ) →
      ((j : Fin L) → Fin (k j) → Fin d) →
        DPTheory.DesignAdaptive.V d × ((j : Fin L) → DPTheory.DesignAdaptive.V (k j)) →
          DPTheory.DesignAdaptive.V d
:=
fun {d L} a k idx out =>
  out.1 + ∑ j, ∑ i, (a (idx j i) * (out.2 j).ofLp i) • PiLp.single 2 (idx j i) 1
```

### `DPTheory.DesignAdaptive.spectralEstimator` (`def`, L2054)

```lean
def DPTheory.DesignAdaptive.spectralEstimator :
{d L : ℕ} →
  (n m : ℕ) →
    (k : Fin L → ℕ) →
      (Fin d → ℝ) →
        ((j : Fin L) → Fin (k j) → Fin d) →
          (Fin L → ℝ) →
            (Fin L → ℝ) →
              (Fin L → ℝ) →
                ℝ →
                  ℝ →
                    ℝ →
                      ℝ →
                        ℝ →
                          (Fin (n + m) → DPTheory.DesignAdaptive.Row d) →
                            MeasureTheory.Measure (DPTheory.DesignAdaptive.V d)
:=
fun {d L} n m k a idx e α threshold η C Γ σ ε s =>
  MeasureTheory.Measure.map (DPTheory.DesignAdaptive.reassemble a k idx)
    ((DPTheory.DesignAdaptive.coarse a Γ σ η C ε fun i => s (Fin.castAdd m i)).bind fun θ =>
      DPTheory.DesignAdaptive.jointRefinement k a idx e α threshold η C (√2 * σ) θ fun i =>
        s (Fin.natAdd n i))
```

### `DPTheory.DesignAdaptive.bands` (`def`, L2073)

```lean
def DPTheory.DesignAdaptive.bands :
{d : ℕ} → (L : ℕ) → (Fin d → ℝ) → ℝ → Fin (L + 1) → Finset (Fin d)
:=
fun {d} L a A =>
  Fin.cons {i | a i ≤ 2⁻¹ ^ L * A} fun j => {i | 2⁻¹ ^ (↑j + 1) * A < a i ∧ a i ≤ 2⁻¹ ^ ↑j * A}
```

### `DPTheory.DesignAdaptive.bandEstimator` (`def`, L2079)

```lean
def DPTheory.DesignAdaptive.bandEstimator :
{d : ℕ} →
  (n m L : ℕ) →
    (Fin d → ℝ) →
      ℝ →
        (Fin (L + 1) → ℝ) →
          ℝ →
            ℝ →
              ℝ →
                ℝ →
                  ℝ →
                    ℝ →
                      (Fin (n + m) → DPTheory.DesignAdaptive.Row d) →
                        MeasureTheory.Measure (DPTheory.DesignAdaptive.V d)
:=
fun {d} n m L a A α threshold η C Γ σ ε =>
  let B := DPTheory.DesignAdaptive.bands L a A;
  let k := fun j => (B j).card;
  DPTheory.DesignAdaptive.spectralEstimator n m k a (fun j => ⇑((B j).orderEmbOfFin ⋯))
    (Fin.cons (ε / 2) (DPTheory.DesignAdaptive.budget (fun j => k j.succ) ε)) α
    (Fin.cons 0 fun x => threshold) η C Γ σ ε
```

### `DPTheory.DesignAdaptive.designSamples` (`def`, L2138)

```lean
def DPTheory.DesignAdaptive.designSamples :
ℕ → ℝ → ℝ → ℝ → ℝ → ℕ
:=
fun d K σ τ β =>
  ⌈max 1
      (max (16384 * K ^ 4 * DPTheory.HG06.pubV d β) ((16 * σ / τ) ^ 2 * DPTheory.HG06.pubV d β))⌉₊
```

### `DPTheory.DesignAdaptive.IsotropicRegression` (`structure`, L2264)

```lean
structure DPTheory.DesignAdaptive.IsotropicRegression : {d : ℕ} →
  {Ω : Type} →
    [inst : MeasurableSpace Ω] →
      MeasureTheory.Measure Ω →
        (Ω → DPTheory.DesignAdaptive.Row d) → DPTheory.DesignAdaptive.V d → ℝ → ℝ → Prop where
  .iso : ∀ {d : ℕ} {Ω : Type} [inst : MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω}
  {row : Ω → DPTheory.DesignAdaptive.Row d} {θ : DPTheory.DesignAdaptive.V d} {K σ : ℝ},
  DPTheory.DesignAdaptive.IsotropicRegression ν row θ K σ →
    ∀ (u v : DPTheory.DesignAdaptive.V d),
      ∫ (w : Ω), inner ℝ (row w).1 u * inner ℝ (row w).1 v ∂ν = inner ℝ v u
  .centered : ∀ {d : ℕ} {Ω : Type} [inst : MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω}
  {row : Ω → DPTheory.DesignAdaptive.Row d} {θ : DPTheory.DesignAdaptive.V d} {K σ : ℝ},
  DPTheory.DesignAdaptive.IsotropicRegression ν row θ K σ →
    ∀ (v : DPTheory.DesignAdaptive.V d),
      ∫ (w : Ω), ((row w).2 - inner ℝ (row w).1 θ) * inner ℝ (row w).1 v ∂ν = 0
  .bounded : ∀ {d : ℕ} {Ω : Type} [inst : MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω}
  {row : Ω → DPTheory.DesignAdaptive.Row d} {θ : DPTheory.DesignAdaptive.V d} {K σ : ℝ},
  DPTheory.DesignAdaptive.IsotropicRegression ν row θ K σ → ∀ (w : Ω), ‖(row w).1‖ ≤ K
  .noise : ∀ {d : ℕ} {Ω : Type} [inst : MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω}
  {row : Ω → DPTheory.DesignAdaptive.Row d} {θ : DPTheory.DesignAdaptive.V d} {K σ : ℝ},
  DPTheory.DesignAdaptive.IsotropicRegression ν row θ K σ →
    ∀ (w : Ω), |(row w).2 - inner ℝ (row w).1 θ| ≤ σ
```

### `DPTheory.DesignAdaptive.covarianceControl` (`def`, L2273)

```lean
def DPTheory.DesignAdaptive.covarianceControl :
{n d : ℕ} → (Fin n → DPTheory.DesignAdaptive.Row d) → Prop
:=
fun {n d} s =>
  ∀ (v : DPTheory.DesignAdaptive.V d),
    ‖v‖ ^ 2 / 2 ≤ DPTheory.DesignAdaptive.energy s v Finset.univ ∧
      DPTheory.DesignAdaptive.energy s v Finset.univ ≤ 2 * ‖v‖ ^ 2
```

### `DPTheory.DesignAdaptive.designEvent` (`def`, L2333)

```lean
def DPTheory.DesignAdaptive.designEvent :
{d : ℕ} →
  {Ω : Type} →
    (n : ℕ) →
      (Ω → DPTheory.DesignAdaptive.Row d) →
        DPTheory.DesignAdaptive.V d → ℝ → ℝ → ℝ → Set (Fin n → Ω)
:=
fun {d} {Ω} n row θ K σ τ =>
  {w |
    DPTheory.DesignAdaptive.good id (1 / (8 * K ^ 2)) 1 (2 * K * σ) (τ / 2) τ θ (row ∘ w) ∧
      DPTheory.DesignAdaptive.covarianceControl (row ∘ w)}
```

### `DPTheory.DesignAdaptive.shellEdits` (`def`, L2403)

```lean
def DPTheory.DesignAdaptive.shellEdits :
ℕ → ℝ → ℝ → ℝ → ℝ → ℕ
:=
fun d R τ ε β => ⌈Real.log ((R / (τ / 4)) ^ d / (β / 4)) / (ε / 2)⌉₊
```

### `DPTheory.DesignAdaptive.regressionSamples` (`def`, L2407)

```lean
def DPTheory.DesignAdaptive.regressionSamples :
ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ
:=
fun d R K σ ε α β =>
  have τ := α / 32;
  max (DPTheory.DesignAdaptive.designSamples d K σ τ β)
    ⌈↑(DPTheory.DesignAdaptive.shellEdits d R τ ε β) * max (4 * K) (4 * K * σ / τ) ^ 2⌉₊
```

### `DPTheory.DesignAdaptive.predictionRisk` (`def`, L2457)

```lean
def DPTheory.DesignAdaptive.predictionRisk :
{d : ℕ} →
  {Ω : Type} →
    [inst : MeasurableSpace Ω] →
      MeasureTheory.Measure Ω →
        (Ω → DPTheory.DesignAdaptive.Row d) →
          DPTheory.DesignAdaptive.V d → DPTheory.DesignAdaptive.V d → ℝ
:=
fun {d} {Ω} [MeasurableSpace Ω] ν row θ φ => ∫ (w : Ω), inner ℝ (row w).1 (θ - φ) ^ 2 ∂ν
```

### `DPTheory.DesignAdaptive.regressionShell` (`def`, L2466)

```lean
def DPTheory.DesignAdaptive.regressionShell :
{n d : ℕ} →
  ℝ →
    ℝ →
      ℝ →
        ℝ →
          ℝ →
            (Fin n → DPTheory.DesignAdaptive.Row d) →
              MeasureTheory.Measure (DPTheory.DesignAdaptive.V d)
:=
fun {n d} R K σ ε α =>
  DPTheory.DesignAdaptive.ballShell R
    (DPTheory.DesignAdaptive.good id (1 / (8 * K ^ 2)) 1 (2 * K * σ) (α / 32) (2 * (α / 32))) ε
```

### `DPTheory.DesignAdaptive.signNoiseRow` (`def`, L2521)

```lean
def DPTheory.DesignAdaptive.signNoiseRow :
Bool × Bool → DPTheory.DesignAdaptive.Row 1
:=
fun w =>
  (WithLp.toLp 2 fun x => DPTheory.HG06.designSign w.1,
    DPTheory.HG06.designSign w.1 + DPTheory.HG06.designSign w.2)
```

### `DPTheory.DesignAdaptive.unitSlope` (`def`, L2525)

```lean
def DPTheory.DesignAdaptive.unitSlope :
DPTheory.DesignAdaptive.V 1
:=
WithLp.toLp 2 fun x => 1
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (107)

### `DPTheory.DesignAdaptive.edits_le` (`theorem`, L89)

```lean
theorem DPTheory.DesignAdaptive.edits_le :
∀ {n : ℕ} {X : Type u_1} [inst : DecidableEq X] (P : (Fin n → X) → Prop) (s : Fin n → X),
  DPTheory.DesignAdaptive.edits P s ≤ n
```

### `DPTheory.DesignAdaptive.edits_le_dist` (`theorem`, L92)

```lean
theorem DPTheory.DesignAdaptive.edits_le_dist :
∀ {n : ℕ} {X : Type u_1} [inst : DecidableEq X] {P : (Fin n → X) → Prop} {s t : Fin n → X},
  P t → DPTheory.DesignAdaptive.edits P s ≤ DPTheory.HammingDist s t
```

### `DPTheory.DesignAdaptive.edits_spec` (`theorem`, L96)

```lean
theorem DPTheory.DesignAdaptive.edits_spec :
∀ {n : ℕ} {X : Type u_1} [inst : DecidableEq X] (P : (Fin n → X) → Prop) (s : Fin n → X),
  DPTheory.DesignAdaptive.edits P s = n ∨
    ∃ t, P t ∧ DPTheory.HammingDist s t = DPTheory.DesignAdaptive.edits P s
```

### `DPTheory.DesignAdaptive.edits_zero` (`theorem`, L100)

```lean
theorem DPTheory.DesignAdaptive.edits_zero :
∀ {n : ℕ} {X : Type u_1} [inst : DecidableEq X] {P : (Fin n → X) → Prop} {s : Fin n → X},
  P s → DPTheory.DesignAdaptive.edits P s = 0
```

### `DPTheory.DesignAdaptive.edits_lipschitz` (`theorem`, L103)

```lean
theorem DPTheory.DesignAdaptive.edits_lipschitz :
∀ {n : ℕ} {X : Type u_1} [inst : DecidableEq X] (P : (Fin n → X) → Prop) {s t : Fin n → X},
  DPTheory.HammingAdj s t →
    DPTheory.DesignAdaptive.edits P s ≤ DPTheory.DesignAdaptive.edits P t + 1
```

### `DPTheory.DesignAdaptive.raw_sandwich` (`theorem`, L123)

```lean
theorem DPTheory.DesignAdaptive.raw_sandwich :
∀ {n : ℕ} {X : Type u_1} {Y : Type u_2} [inst : DecidableEq X] {ε : ℝ} [inst_1 : MeasurableSpace Y]
  (μ : MeasureTheory.Measure Y) (P : Y → (Fin n → X) → Prop),
  0 ≤ ε →
    ∀ (s : Fin n → X),
      ENNReal.ofReal (Real.exp (-(ε / 2) * ↑n)) • μ ≤ DPTheory.DesignAdaptive.raw μ P ε s ∧
        DPTheory.DesignAdaptive.raw μ P ε s ≤ μ
```

### `DPTheory.DesignAdaptive.partition_valid` (`theorem`, L139)

```lean
theorem DPTheory.DesignAdaptive.partition_valid :
∀ {n : ℕ} {X : Type u_1} {Y : Type u_2} [inst : DecidableEq X] {ε : ℝ} [inst_1 : MeasurableSpace Y]
  (μ : MeasureTheory.Measure Y) (P : Y → (Fin n → X) → Prop),
  0 < μ Set.univ →
    μ Set.univ < ⊤ →
      0 ≤ ε →
        ∀ (s : Fin n → X),
          (DPTheory.DesignAdaptive.raw μ P ε s) Set.univ ≠ 0 ∧
            (DPTheory.DesignAdaptive.raw μ P ε s) Set.univ ≠ ⊤
```

### `DPTheory.DesignAdaptive.raw_change` (`theorem`, L146)

```lean
theorem DPTheory.DesignAdaptive.raw_change :
∀ {n : ℕ} {X : Type u_1} {Y : Type u_2} [inst : DecidableEq X] {ε : ℝ} [inst_1 : MeasurableSpace Y]
  (μ : MeasureTheory.Measure Y) (P : Y → (Fin n → X) → Prop),
  0 ≤ ε →
    ∀ {s t : Fin n → X},
      DPTheory.HammingAdj s t →
        DPTheory.DesignAdaptive.raw μ P ε s ≤
          ENNReal.ofReal (Real.exp (ε / 2)) • DPTheory.DesignAdaptive.raw μ P ε t
```

### `DPTheory.DesignAdaptive.shell_private` (`theorem`, L159)

```lean
theorem DPTheory.DesignAdaptive.shell_private :
∀ {n : ℕ} {X : Type u_1} {Y : Type u_2} [inst : DecidableEq X] {ε : ℝ} [inst_1 : MeasurableSpace Y]
  (μ : MeasureTheory.Measure Y) (P : Y → (Fin n → X) → Prop),
  0 < μ Set.univ →
    μ Set.univ < ⊤ →
      0 ≤ ε → DPTheory.ProbPureDP (DPTheory.DesignAdaptive.shell μ P ε) DPTheory.HammingAdj ε
```

### `DPTheory.DesignAdaptive.shell_tail` (`theorem`, L185)

```lean
theorem DPTheory.DesignAdaptive.shell_tail :
∀ {n : ℕ} {X : Type u_1} {Y : Type u_2} [inst : DecidableEq X] {ε : ℝ} [inst_1 : MeasurableSpace Y]
  (μ : MeasureTheory.Measure Y) (P : Y → (Fin n → X) → Prop),
  0 ≤ ε →
    ∀ (s : Fin n → X) {G B : Set Y},
      MeasurableSet G →
        MeasurableSet B →
          (∀ θ ∈ G, P θ s) →
            ∀ {k : ℕ},
              (∀ θ ∈ B, k ≤ DPTheory.DesignAdaptive.edits (P θ) s) →
                (DPTheory.DesignAdaptive.shell μ P ε s) B ≤
                  (μ G)⁻¹ * (ENNReal.ofReal (Real.exp (-(ε / 2) * ↑k)) * μ B)
```

### `DPTheory.DesignAdaptive.ballShell_private` (`theorem`, L237)

```lean
theorem DPTheory.DesignAdaptive.ballShell_private :
∀ {n d : ℕ} {ε R : ℝ},
  0 < R →
    ∀ (P : DPTheory.DesignAdaptive.V d → (Fin n → DPTheory.DesignAdaptive.Row d) → Prop),
      0 ≤ ε → DPTheory.ProbPureDP (DPTheory.DesignAdaptive.ballShell R P ε) DPTheory.HammingAdj ε
```

### `DPTheory.DesignAdaptive.regression_private` (`theorem`, L242)

```lean
theorem DPTheory.DesignAdaptive.regression_private :
∀ {n d : ℕ} {ε Γ κ σ : ℝ},
  1 ≤ Γ →
    1 ≤ κ →
      0 < σ →
        ∀ (α η C : ℝ),
          0 ≤ ε →
            DPTheory.ProbPureDP
              (DPTheory.DesignAdaptive.ballShell (2 * ((Γ + 1) * √κ * σ))
                (DPTheory.DesignAdaptive.good id η C σ (α * σ / 2) (α * σ)) ε)
              DPTheory.HammingAdj ε
```

### `DPTheory.DesignAdaptive.glm_private` (`theorem`, L248)

```lean
theorem DPTheory.DesignAdaptive.glm_private :
∀ {n d : ℕ} {ε Γ κ : ℝ},
  1 ≤ Γ →
    1 ≤ κ →
      ∀ (ψ : ℝ → ℝ) (η C σ τ : ℝ),
        0 ≤ ε →
          DPTheory.ProbPureDP
            (DPTheory.DesignAdaptive.ballShell (2 * ((Γ + 1) * √κ))
              (DPTheory.DesignAdaptive.good (deriv ψ) η C σ τ τ) ε)
            DPTheory.HammingAdj ε
```

### `DPTheory.DesignAdaptive.localization_private` (`theorem`, L262)

```lean
theorem DPTheory.DesignAdaptive.localization_private :
∀ {n : ℕ} {ε : ℝ} (J : ℕ) (η : ℝ),
  0 ≤ ε →
    DPTheory.ProbPureDP
      (fun x => (DPTheory.expMechPMF (DPTheory.DesignAdaptive.gridScore J η) 1 ε x).toMeasure)
      DPTheory.HammingAdj ε
```

### `DPTheory.DesignAdaptive.separated` (`theorem`, L283)

```lean
theorem DPTheory.DesignAdaptive.separated :
∀ {i j : ℕ},
  i < j → Disjoint (DPTheory.DesignAdaptive.interval i) (DPTheory.DesignAdaptive.interval j)
```

### `DPTheory.DesignAdaptive.scale_packing` (`theorem`, L290)

```lean
theorem DPTheory.DesignAdaptive.scale_packing :
∀ {n : ℕ} {X : Type u_1} [inst : DecidableEq X] {ε : ℝ} [inst_1 : MeasurableSpace X] {δ : ℝ}
  {M : (Fin n → X) → MeasureTheory.Measure ℝ},
  DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
    ∀ (x₀ : Fin n → X) (J : ℕ) (ρ : Fin J → MeasureTheory.Measure (Fin n → X))
      [∀ (j : Fin J), MeasureTheory.IsProbabilityMeasure (ρ j)],
      (∀ (j : Fin J),
          ENNReal.ofReal (3 / 4) ≤
            ∫⁻ (s : Fin n → X), (M s) (DPTheory.DesignAdaptive.interval ↑j) ∂ρ j) →
        ↑J * (3 / 4 - (∑ i ∈ Finset.range n, Real.exp (↑i * ε)) * δ) ≤ Real.exp (↑n * ε)
```

### `DPTheory.DesignAdaptive.scalar_lower` (`theorem`, L319)

```lean
theorem DPTheory.DesignAdaptive.scalar_lower :
∀ {n : ℕ} {X : Type u_1} [inst : DecidableEq X] {ε : ℝ} [inst_1 : MeasurableSpace X]
  {M : (Fin n → X) → MeasureTheory.Measure ℝ},
  DPTheory.ProbPureDP M DPTheory.HammingAdj ε →
    0 < ε →
      ∀ (x₀ : Fin n → X) (J : ℕ) (ρ : Fin (J + 1) → MeasureTheory.Measure (Fin n → X))
        [∀ (j : Fin (J + 1)), MeasureTheory.IsProbabilityMeasure (ρ j)],
        (∀ (j : Fin (J + 1)),
            ENNReal.ofReal (3 / 4) ≤
              ∫⁻ (s : Fin n → X), (M s) (DPTheory.DesignAdaptive.interval ↑j) ∂ρ j) →
          Real.log ((↑J + 1) * (3 / 4)) / ε ≤ ↑n
```

### `DPTheory.DesignAdaptive.unbounded_scale_lower` (`theorem`, L327)

```lean
theorem DPTheory.DesignAdaptive.unbounded_scale_lower :
∀ {n : ℕ} {X : Type u_1} [inst : DecidableEq X] {ε : ℝ} [inst_1 : MeasurableSpace X] {δ : ℝ}
  {M : (Fin n → X) → MeasureTheory.Measure ℝ},
  DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
    0 < ε →
      0 < δ →
        ∀ (x₀ : Fin n → X) (ρ : ℕ → MeasureTheory.Measure (Fin n → X))
          [∀ (j : ℕ), MeasureTheory.IsProbabilityMeasure (ρ j)],
          (∀ (j : ℕ),
              ENNReal.ofReal (3 / 4) ≤
                ∫⁻ (s : Fin n → X), (M s) (DPTheory.DesignAdaptive.interval j) ∂ρ j) →
            Real.log (1 + 3 * ε / (4 * δ)) / ε ≤ ↑n
```

### `DPTheory.DesignAdaptive.volume_lower` (`theorem`, L348)

```lean
theorem DPTheory.DesignAdaptive.volume_lower :
∀ {n d : ℕ} {X : Type u_1} {Y : Type u_2} [inst : DecidableEq X] {ε : ℝ}
  [inst_1 : MeasurableSpace X] [inst_2 : MeasurableSpace Y]
  {M : (Fin n → X) → MeasureTheory.Measure Y},
  DPTheory.ProbPureDP M DPTheory.HammingAdj ε →
    ∀ (x₀ : Fin n → X) (f : Y → DPTheory.DesignAdaptive.V d),
      Measurable f →
        ∀ {r : ℝ},
          0 < r →
            ∀ (ρ : DPTheory.DesignAdaptive.V d → MeasureTheory.Measure (Fin n → X))
              [∀ (u : DPTheory.DesignAdaptive.V d), MeasureTheory.IsProbabilityMeasure (ρ u)],
              (∀ u ∈ Metric.closedBall 0 1,
                  ENNReal.ofReal (3 / 4) ≤
                    ∫⁻ (s : Fin n → X), (M s) (f ⁻¹' Metric.closedBall u r) ∂ρ u) →
                3 / 4 ≤ Real.exp (↑n * ε) * r ^ d
```

### `DPTheory.DesignAdaptive.shear_bounds` (`theorem`, L396)

```lean
theorem DPTheory.DesignAdaptive.shear_bounds :
∀ {d : ℕ} {R : ℝ},
  2 ≤ R →
    ∀ {u : DPTheory.DesignAdaptive.V d},
      ‖u‖ ≤ 1 →
        ∀ (a : ℝ) (b : DPTheory.DesignAdaptive.V d),
          (a ^ 2 + ‖b‖ ^ 2) / (4 * R ^ 2) ≤ DPTheory.DesignAdaptive.shear R u a b ∧
            DPTheory.DesignAdaptive.shear R u a b ≤ a ^ 2 + ‖b‖ ^ 2
```

### `DPTheory.DesignAdaptive.shear_snr` (`theorem`, L416)

```lean
theorem DPTheory.DesignAdaptive.shear_snr :
∀ {d : ℕ} (Γ : ℝ) {R : ℝ},
  0 < R →
    ∀ (u : DPTheory.DesignAdaptive.V d),
      DPTheory.DesignAdaptive.shear R u (Γ * R) ((Γ * R) • u) = Γ ^ 2
```

### `DPTheory.DesignAdaptive.angular_error` (`theorem`, L420)

```lean
theorem DPTheory.DesignAdaptive.angular_error :
∀ {d : ℕ} {Γ R α : ℝ},
  0 < Γ →
    0 < R →
      0 < α →
        α ≤ Γ / 4 →
          ∀ {u : DPTheory.DesignAdaptive.V d} {a : ℝ} {b : DPTheory.DesignAdaptive.V d},
            DPTheory.DesignAdaptive.shear R u (a - Γ * R) (b - (Γ * R) • u) ≤ α ^ 2 →
              dist (a⁻¹ • b) u ≤ 4 * α / (Γ * R)
```

### `DPTheory.DesignAdaptive.multidimensional_lower` (`theorem`, L436)

```lean
theorem DPTheory.DesignAdaptive.multidimensional_lower :
∀ {n d : ℕ} {X : Type u_1} [inst : DecidableEq X] {ε : ℝ} [inst_1 : MeasurableSpace X]
  {M : (Fin n → X) → MeasureTheory.Measure (ℝ × DPTheory.DesignAdaptive.V d)},
  DPTheory.ProbPureDP M DPTheory.HammingAdj ε →
    ∀ (x₀ : Fin n → X) {Γ R α : ℝ},
      0 < Γ →
        0 < R →
          0 < α →
            α ≤ Γ / 4 →
              ∀ (ρ : DPTheory.DesignAdaptive.V d → MeasureTheory.Measure (Fin n → X))
                [∀ (u : DPTheory.DesignAdaptive.V d), MeasureTheory.IsProbabilityMeasure (ρ u)],
                (∀ u ∈ Metric.closedBall 0 1,
                    ENNReal.ofReal (3 / 4) ≤
                      ∫⁻ (s : Fin n → X),
                        (M s)
                          {p |
                            DPTheory.DesignAdaptive.shear R u (p.1 - Γ * R) (p.2 - (Γ * R) • u) ≤
                              α ^ 2} ∂ρ u) →
                  Real.log (3 / 4) + ↑d * Real.log (Γ * R / (4 * α)) ≤ ↑n * ε
```

### `DPTheory.DesignAdaptive.global_coercivity` (`theorem`, L456)

```lean
theorem DPTheory.DesignAdaptive.global_coercivity :
∀ {g : ℝ → ℝ},
  Monotone g →
    Differentiable ℝ g →
      ∀ {B μ t : ℝ},
        |t| ≤ B →
          0 ≤ μ →
            (∀ (x : ℝ), |x| ≤ B + 1 → μ ≤ deriv g x) →
              ∀ (s : ℝ), μ * min (s ^ 2) |s| ≤ (g (t + s) - g t) * s
```

### `DPTheory.DesignAdaptive.exp_moment_envelope` (`theorem`, L488)

```lean
theorem DPTheory.DesignAdaptive.exp_moment_envelope :
∀ {K : ℝ},
  0 < K →
    ∀ (z : ℝ),
      z ^ 2 ≤ 1 / 2 + 1 / 8 * Real.exp (z ^ 2 / K ^ 2) + if 1 / 2 ≤ z ^ 2 then 16 * K ^ 4 else 0
```

### `DPTheory.DesignAdaptive.anti_concentration` (`theorem`, L503)

```lean
theorem DPTheory.DesignAdaptive.anti_concentration :
∀ {Y : Type u_2} [inst : MeasurableSpace Y] (ν : MeasureTheory.Measure Y)
  [MeasureTheory.IsProbabilityMeasure ν] {K : ℝ},
  0 < K →
    ∀ (z : Y → ℝ),
      Measurable z →
        ∫ (y : Y), z y ^ 2 ∂ν = 1 →
          MeasureTheory.Integrable (fun y => Real.exp (z y ^ 2 / K ^ 2)) ν →
            ∫ (y : Y), Real.exp (z y ^ 2 / K ^ 2) ∂ν ≤ 2 →
              ∀ (bad : Set Y),
                ν.real bad ≤ 1 / (256 * K ^ 4) →
                  3 / (256 * K ^ 4) ≤ ν.real ({y | 1 / 2 ≤ z y ^ 2} \ bad)
```

### `DPTheory.DesignAdaptive.one_edit` (`theorem`, L540)

```lean
theorem DPTheory.DesignAdaptive.one_edit :
∀ {n : ℕ} {X : Type u_1} [inst : DecidableEq X] {s t : Fin n → X},
  DPTheory.HammingAdj s t ↔ ∀ (i j : Fin n), s i ≠ t i → s j ≠ t j → i = j
```

### `DPTheory.DesignAdaptive.split_private` (`theorem`, L545)

```lean
theorem DPTheory.DesignAdaptive.split_private :
∀ {n : ℕ} {X : Type u_1} {Y : Type u_2} [inst : DecidableEq X] {ε : ℝ} {m : ℕ} {Z : Type u_3}
  [inst_1 : MeasurableSpace Y] [inst_2 : MeasurableSpace Z]
  (A : (Fin n → X) → MeasureTheory.Measure Y) (B : Y → (Fin m → X) → MeasureTheory.Measure Z),
  DPTheory.ProbPureDP A DPTheory.HammingAdj ε →
    (∀ (y : Y), DPTheory.ProbPureDP (B y) DPTheory.HammingAdj ε) →
      (∀ (s : Fin m → X), Measurable fun y => B y s) →
        DPTheory.ProbPureDP
          (fun s => (A fun i => s (Fin.castAdd m i)).bind fun y => B y fun i => s (Fin.natAdd n i))
          DPTheory.HammingAdj ε
```

### `DPTheory.DesignAdaptive.rowwise_private` (`theorem`, L586)

```lean
theorem DPTheory.DesignAdaptive.rowwise_private :
∀ {n : ℕ} {X : Type u_1} {Y : Type u_2} [inst : DecidableEq X] {ε : ℝ} [inst_1 : MeasurableSpace Y]
  {W : Type u_4} [inst_2 : DecidableEq W] (f : X → W) {A : (Fin n → W) → MeasureTheory.Measure Y},
  DPTheory.ProbPureDP A DPTheory.HammingAdj ε →
    DPTheory.ProbPureDP (fun s => A fun i => f (s i)) DPTheory.HammingAdj ε
```

### `DPTheory.DesignAdaptive.two_stage_private` (`theorem`, L599)

```lean
theorem DPTheory.DesignAdaptive.two_stage_private :
∀ {n : ℕ} {ε : ℝ} {m : ℕ} (J : ℕ) {Γ σ : ℝ},
  1 ≤ Γ →
    0 < σ →
      ∀ (η α C : ℝ),
        0 ≤ ε →
          DPTheory.ProbPureDP
            (fun s =>
              (DPTheory.expMechPMF (DPTheory.DesignAdaptive.gridScore J η) 1 ε fun i =>
                      s (Fin.castAdd m i)).toMeasure.bind
                fun j =>
                DPTheory.DesignAdaptive.localized J Γ σ η α C ε j fun i => s (Fin.natAdd n i))
            DPTheory.HammingAdj ε
```

### `DPTheory.DesignAdaptive.spectral_trace` (`theorem`, L614)

```lean
theorem DPTheory.DesignAdaptive.spectral_trace :
∀ {d : ℕ} (a : ℕ → ℝ) {M : ℝ},
  0 ≤ M → (∀ i < d, (↑i + 1) * a i ≤ M) → ∑ i ∈ Finset.range d, a i ≤ M * (1 + Real.log ↑d)
```

### `DPTheory.DesignAdaptive.budget_nonneg` (`theorem`, L634)

```lean
theorem DPTheory.DesignAdaptive.budget_nonneg :
∀ {ε : ℝ} {L : ℕ} (k : Fin L → ℕ), 0 ≤ ε → ∀ (j : Fin L), 0 ≤ DPTheory.DesignAdaptive.budget k ε j
```

### `DPTheory.DesignAdaptive.budget_sum` (`theorem`, L638)

```lean
theorem DPTheory.DesignAdaptive.budget_sum :
∀ {ε : ℝ} {L : ℕ} (k : Fin L → ℕ), 0 ≤ ε → ∑ j, DPTheory.DesignAdaptive.budget k ε j ≤ ε / 2
```

### `DPTheory.DesignAdaptive.refinement_private` (`theorem`, L656)

```lean
theorem DPTheory.DesignAdaptive.refinement_private :
∀ {n d : ℕ} {ε : ℝ} {k : ℕ} (a : Fin d → ℝ) (θ : DPTheory.DesignAdaptive.V d) (idx : Fin k → Fin d),
  0 ≤ ε →
    ∀ (η C : ℝ) {σ : ℝ},
      0 < σ →
        ∀ (α threshold : ℝ),
          DPTheory.ProbPureDP (DPTheory.DesignAdaptive.refinement a θ idx ε η C σ α threshold)
            DPTheory.HammingAdj ε
```

### `DPTheory.DesignAdaptive.dyadic_private` (`theorem`, L665)

```lean
theorem DPTheory.DesignAdaptive.dyadic_private :
∀ {n d : ℕ} {ε : ℝ} {L : ℕ} (k : Fin L → ℕ) (a : Fin d → ℝ) (θ : DPTheory.DesignAdaptive.V d)
  (idx : (j : Fin L) → Fin (k j) → Fin d),
  0 ≤ ε →
    ∀ (η C : ℝ) {σ : ℝ},
      0 < σ →
        ∀ (α : Fin L → ℝ) (threshold : ℝ),
          DPTheory.ProbPureDP
            (fun s =>
              MeasureTheory.Measure.pi fun j =>
                DPTheory.DesignAdaptive.refinement a θ (idx j)
                  (DPTheory.DesignAdaptive.budget k ε j) η C σ (α j) threshold s)
            DPTheory.HammingAdj (ε / 2)
```

### `DPTheory.DesignAdaptive.dyadic_cost` (`theorem`, L678)

```lean
theorem DPTheory.DesignAdaptive.dyadic_cost :
∀ {ε : ℝ} {L : ℕ} (k : Fin L → ℕ),
  0 < ε →
    ∀ (j : Fin L),
      0 < k j →
        DPTheory.DesignAdaptive.blockMass k j / DPTheory.DesignAdaptive.budget k ε j =
          (2 * ∑ i, DPTheory.DesignAdaptive.blockMass k i) / ε
```

### `DPTheory.DesignAdaptive.excess_lower` (`theorem`, L692)

```lean
theorem DPTheory.DesignAdaptive.excess_lower :
∀ {ψ : ℝ → ℝ},
  Differentiable ℝ ψ →
    Monotone (deriv ψ) →
      Differentiable ℝ (deriv ψ) →
        ∀ {B μ t : ℝ},
          |t| ≤ B →
            0 ≤ μ →
              (∀ (x : ℝ), |x| ≤ B + 1 → μ ≤ deriv (deriv ψ) x) →
                ∀ (s : ℝ), μ / 2 * min (s ^ 2) |s| ≤ DPTheory.DesignAdaptive.excess ψ t s
```

### `DPTheory.DesignAdaptive.logistic_coercivity` (`theorem`, L728)

```lean
theorem DPTheory.DesignAdaptive.logistic_coercivity :
∀ {B t : ℝ},
  |t| ≤ B → ∀ (s : ℝ), (-(B + 1)).sigmoid ^ 2 * min (s ^ 2) |s| ≤ ((t + s).sigmoid - t.sigmoid) * s
```

### `DPTheory.DesignAdaptive.population_excess` (`theorem`, L739)

```lean
theorem DPTheory.DesignAdaptive.population_excess :
∀ {Y : Type u_2} [inst : MeasurableSpace Y] (ν : MeasureTheory.Measure Y)
  [MeasureTheory.IsProbabilityMeasure ν] {ψ : ℝ → ℝ},
  Differentiable ℝ ψ →
    Monotone (deriv ψ) →
      Differentiable ℝ (deriv ψ) →
        ∀ {B μ K r : ℝ},
          0 ≤ μ →
            0 ≤ r →
              (∀ (x : ℝ), |x| ≤ B + 1 → μ ≤ deriv (deriv ψ) x) →
                ∀ (z t : Y → ℝ),
                  Measurable z →
                    Measurable t →
                      0 < K →
                        ∫ (y : Y), z y ^ 2 ∂ν = 1 →
                          MeasureTheory.Integrable (fun y => Real.exp (z y ^ 2 / K ^ 2)) ν →
                            ∫ (y : Y), Real.exp (z y ^ 2 / K ^ 2) ∂ν ≤ 2 →
                              ν.real {y | B < |t y|} ≤ 1 / (256 * K ^ 4) →
                                MeasureTheory.Integrable
                                    (fun y => DPTheory.DesignAdaptive.excess ψ (t y) (r * z y)) ν →
                                  μ / (512 * K ^ 4) * min (r ^ 2) r ≤
                                    ∫ (y : Y), DPTheory.DesignAdaptive.excess ψ (t y) (r * z y) ∂ν
```

### `DPTheory.DesignAdaptive.lapCDF_pos` (`theorem`, L789)

```lean
theorem DPTheory.DesignAdaptive.lapCDF_pos :
∀ (x : ℝ), 0 < DPTheory.DesignAdaptive.lapCDF x
```

### `DPTheory.DesignAdaptive.lapCDF_symm` (`theorem`, L795)

```lean
theorem DPTheory.DesignAdaptive.lapCDF_symm :
∀ (x : ℝ), DPTheory.DesignAdaptive.lapCDF x + DPTheory.DesignAdaptive.lapCDF (-x) = 1
```

### `DPTheory.DesignAdaptive.lapCDF_mono` (`theorem`, L805)

```lean
theorem DPTheory.DesignAdaptive.lapCDF_mono :
Monotone DPTheory.DesignAdaptive.lapCDF
```

### `DPTheory.DesignAdaptive.lapCDF_shift` (`theorem`, L814)

```lean
theorem DPTheory.DesignAdaptive.lapCDF_shift :
∀ {ε x y : ℝ},
  0 ≤ ε →
    x - y ≤ ε → DPTheory.DesignAdaptive.lapCDF x ≤ Real.exp ε * DPTheory.DesignAdaptive.lapCDF y
```

### `DPTheory.DesignAdaptive.lapGate_private` (`theorem`, L847)

```lean
theorem DPTheory.DesignAdaptive.lapGate_private :
∀ {n d : ℕ} {ε : ℝ} (η σ : ℝ) (a b : DPTheory.DesignAdaptive.V d),
  0 ≤ ε → DPTheory.ProbPureDP (DPTheory.DesignAdaptive.lapGate η σ ε a b) DPTheory.HammingAdj ε
```

### `DPTheory.DesignAdaptive.lapGate_errors` (`theorem`, L867)

```lean
theorem DPTheory.DesignAdaptive.lapGate_errors :
∀ {n d : ℕ} {ε : ℝ} (η σ : ℝ) (a b : DPTheory.DesignAdaptive.V d),
  0 ≤ ε →
    ∀ (s : Fin n → DPTheory.DesignAdaptive.Row d),
      (DPTheory.DesignAdaptive.close η σ a b s →
          DPTheory.DesignAdaptive.lapCDF (-DPTheory.DesignAdaptive.margin η σ ε a b s) ≤
            Real.exp (-ε * (η * ↑n / 2)) / 2) ∧
        (η * ↑n ≤ ↑(DPTheory.DesignAdaptive.edits (DPTheory.DesignAdaptive.close η σ a b) s) →
          DPTheory.DesignAdaptive.lapCDF (DPTheory.DesignAdaptive.margin η σ ε a b s) ≤
            Real.exp (-ε * (η * ↑n / 2)) / 2)
```

### `DPTheory.DesignAdaptive.closed_forall` (`theorem`, L889)

```lean
theorem DPTheory.DesignAdaptive.closed_forall :
∀ {ι : Type u_3} {U : Type u_4} [inst : TopologicalSpace U] {P : U → ι → Prop},
  (∀ (i : ι), IsClosed {u | P u i}) → IsClosed {u | ∀ (i : ι), P u i}
```

### `DPTheory.DesignAdaptive.projected_closed` (`theorem`, L894)

```lean
theorem DPTheory.DesignAdaptive.projected_closed :
∀ {U : Type u_3} {W : Type u_4} [inst : NormedAddCommGroup U] [inst_1 : NormedAddCommGroup W]
  [ProperSpace U] [ProperSpace W] [inst_4 : MeasurableSpace U] [BorelSpace U] {S : Set (U × W)},
  IsClosed S → MeasurableSet (Prod.fst '' S)
```

### `DPTheory.DesignAdaptive.distance_measurable` (`theorem`, L903)

```lean
theorem DPTheory.DesignAdaptive.distance_measurable :
∀ {n : ℕ} {U : Type u_3} {W : Type u_4} [inst : NormedAddCommGroup U]
  [inst_1 : NormedAddCommGroup W] [ProperSpace U] [ProperSpace W] [inst_4 : MeasurableSpace U]
  [BorelSpace U] [inst_6 : DecidableEq W] (P : U → (Fin n → W) → Prop),
  IsClosed {p | P p.1 p.2} →
    ∀ (s : U → Fin n → W),
      Continuous s → Measurable fun u => DPTheory.DesignAdaptive.edits (P u) (s u)
```

### `DPTheory.DesignAdaptive.close_closed` (`theorem`, L947)

```lean
theorem DPTheory.DesignAdaptive.close_closed :
∀ {n d : ℕ} (η σ : ℝ), IsClosed {p | DPTheory.DesignAdaptive.close η σ p.1.1 p.1.2 p.2}
```

### `DPTheory.DesignAdaptive.gate_measurable` (`theorem`, L961)

```lean
theorem DPTheory.DesignAdaptive.gate_measurable :
∀ {n d : ℕ} (η σ ε : ℝ) (s : Fin n → DPTheory.DesignAdaptive.Row d),
  Measurable fun p => DPTheory.DesignAdaptive.lapGate η σ ε p.1 p.2 s
```

### `DPTheory.DesignAdaptive.pair_private` (`theorem`, L977)

```lean
theorem DPTheory.DesignAdaptive.pair_private :
∀ {n : ℕ} {X : Type u_1} {Y : Type u_2} [inst : DecidableEq X] {ε : ℝ} {m : ℕ}
  [inst_1 : MeasurableSpace Y] (A : (Fin n → X) → MeasureTheory.Measure Y)
  (B : (Fin m → X) → MeasureTheory.Measure Y),
  DPTheory.ProbPureDP A DPTheory.HammingAdj ε →
    DPTheory.ProbPureDP B DPTheory.HammingAdj ε →
      DPTheory.ProbPureDP
        (fun s =>
          (A fun i => s (Fin.castAdd m i)).bind fun a =>
            MeasureTheory.Measure.map (Prod.mk a) (B fun i => s (Fin.natAdd n i)))
        DPTheory.HammingAdj ε
```

### `DPTheory.DesignAdaptive.gated_private` (`theorem`, L1001)

```lean
theorem DPTheory.DesignAdaptive.gated_private :
∀ {n d : ℕ} {ε : ℝ}
  (A B :
    (Fin n → DPTheory.DesignAdaptive.Row d) → MeasureTheory.Measure (DPTheory.DesignAdaptive.V d))
  (η σ : ℝ),
  DPTheory.ProbPureDP A DPTheory.HammingAdj ε →
    DPTheory.ProbPureDP B DPTheory.HammingAdj ε →
      DPTheory.ProbPureDP (DPTheory.DesignAdaptive.gatedEstimator A B η σ ε) DPTheory.HammingAdj ε
```

### `DPTheory.DesignAdaptive.success_of_mean` (`theorem`, L1012)

```lean
theorem DPTheory.DesignAdaptive.success_of_mean :
∀ {Y : Type u_2} [inst : MeasurableSpace Y] (ν : MeasureTheory.Measure Y)
  [MeasureTheory.IsProbabilityMeasure ν] {f : Y → ℝ},
  Measurable f →
    (∀ (y : Y), 0 ≤ f y) →
      MeasureTheory.Integrable f ν →
        ∀ {r : ℝ}, 0 < r → ∫ (y : Y), f y ∂ν ≤ r / 4 → ENNReal.ofReal (3 / 4) ≤ ν {y | f y ≤ r}
```

### `DPTheory.DesignAdaptive.risk_lower` (`theorem`, L1035)

```lean
theorem DPTheory.DesignAdaptive.risk_lower :
∀ {n d : ℕ} {X : Type u_1} [inst : DecidableEq X] {ε : ℝ} [inst_1 : MeasurableSpace X]
  {M : (Fin n → X) → MeasureTheory.Measure (ℝ × DPTheory.DesignAdaptive.V d)},
  Measurable M →
    DPTheory.ProbPureDP M DPTheory.HammingAdj ε →
      ∀ (x₀ : Fin n → X) {Γ R : ℝ},
        0 < Γ →
          0 < R →
            1 ≤ d →
              ∀ (ρ : DPTheory.DesignAdaptive.V d → MeasureTheory.Measure (Fin n → X))
                [∀ (u : DPTheory.DesignAdaptive.V d), MeasureTheory.IsProbabilityMeasure (ρ u)],
                (∀ (u : DPTheory.DesignAdaptive.V d),
                    MeasureTheory.Integrable (DPTheory.DesignAdaptive.shearLoss R Γ u)
                      ((ρ u).bind M)) →
                  ∃ u ∈ Metric.closedBall 0 1,
                    min (Γ / 4) (Γ * R / 8 * Real.exp (-(↑n * ε / ↑d))) ^ 2 / 4 <
                      ∫ (p : ℝ × DPTheory.DesignAdaptive.V d),
                        DPTheory.DesignAdaptive.shearLoss R Γ u p ∂(ρ u).bind M
```

### `DPTheory.DesignAdaptive.gate_conversion` (`theorem`, L1074)

```lean
theorem DPTheory.DesignAdaptive.gate_conversion :
∀ {Y : Type u_2} [inst : MeasurableSpace Y] (ν : MeasureTheory.Measure Y)
  [MeasureTheory.IsProbabilityMeasure ν] (a b gap : Y → ℝ) (accept : Set Y) (α D : ℝ),
  (∀ (y : Y), 0 ≤ a y ∧ a y ≤ D) →
    (∀ (y : Y), 0 ≤ b y ∧ b y ≤ D) →
      (∀ (y : Y), gap y ≤ a y + b y ∧ b y ≤ a y + gap y) →
        α ≤ 1 / 8 →
          Measurable a →
            Measurable b →
              Measurable gap →
                MeasurableSet accept →
                  MeasureTheory.Integrable (fun y => (if y ∈ accept then b y else a y) ^ 2) ν →
                    ∫ (y : Y), (if y ∈ accept then b y else a y) ^ 2 ∂ν ≤
                      α ^ 2 + D ^ 2 * ν.real {y | 1 / 16 < a y} + 9 * ν.real {y | α < b y} +
                        D ^ 2 * ν.real ({y | gap y ≤ 1 / 2} ∩ acceptᶜ ∪ {y | 2 < gap y} ∩ accept)
```

### `DPTheory.DesignAdaptive.level_closed` (`theorem`, L1199)

```lean
theorem DPTheory.DesignAdaptive.level_closed :
∀ {n d : ℕ} {g : ℝ → ℝ},
  Continuous g →
    ∀ (η C σ τ slack : ℝ) (m : ℕ),
      IsClosed {p | DPTheory.DesignAdaptive.goodLevel g η C σ τ slack m p.1 p.2}
```

### `DPTheory.DesignAdaptive.edits_exists_measurable` (`theorem`, L1231)

```lean
theorem DPTheory.DesignAdaptive.edits_exists_measurable :
∀ {n : ℕ} {X : Type u_1} {Y : Type u_2} [inst : DecidableEq X] [inst_1 : MeasurableSpace Y]
  (P : ℕ → Y → (Fin n → X) → Prop) (s : Y → Fin n → X),
  (∀ (i : ℕ), Measurable fun y => DPTheory.DesignAdaptive.edits (P i y) (s y)) →
    Measurable fun y => DPTheory.DesignAdaptive.edits (fun t => ∃ i, P i y t) (s y)
```

### `DPTheory.DesignAdaptive.score_measurable` (`theorem`, L1253)

```lean
theorem DPTheory.DesignAdaptive.score_measurable :
∀ {n d : ℕ} {g : ℝ → ℝ},
  Continuous g →
    ∀ (η C σ τ slack ε : ℝ),
      Measurable
        (Function.uncurry
          (DPTheory.DesignAdaptive.weight (DPTheory.DesignAdaptive.good g η C σ τ slack) ε))
```

### `DPTheory.DesignAdaptive.shell_measurable` (`theorem`, L1262)

```lean
theorem DPTheory.DesignAdaptive.shell_measurable :
∀ {n d : ℕ} {g : ℝ → ℝ},
  Continuous g →
    ∀ (η C σ τ slack ε R : ℝ),
      Measurable
        (DPTheory.DesignAdaptive.ballShell R (DPTheory.DesignAdaptive.good g η C σ τ slack) ε)
```

### `DPTheory.DesignAdaptive.measurable_independent` (`theorem`, L1282)

```lean
theorem DPTheory.DesignAdaptive.measurable_independent :
∀ {Y : Type u_2} {L : ℕ} {W : Fin L → Type u_3} [inst : (j : Fin L) → MeasurableSpace (W j)]
  [inst_1 : MeasurableSpace Y] (M : (j : Fin L) → Y → MeasureTheory.Measure (W j)),
  (∀ (j : Fin L), Measurable (M j)) →
    (∀ (j : Fin L) (y : Y), MeasureTheory.IsProbabilityMeasure (M j y)) →
      Measurable fun y => MeasureTheory.Measure.pi fun j => M j y
```

### `DPTheory.DesignAdaptive.refinement_measurable` (`theorem`, L1301)

```lean
theorem DPTheory.DesignAdaptive.refinement_measurable :
∀ {n d k : ℕ} (a : Fin d → ℝ) (idx : Fin k → Fin d) (ε η C σ α threshold : ℝ)
  (s : Fin n → DPTheory.DesignAdaptive.Row d),
  Measurable fun θ => DPTheory.DesignAdaptive.refinement a θ idx ε η C σ α threshold s
```

### `DPTheory.DesignAdaptive.jointRefinement_private` (`theorem`, L1320)

```lean
theorem DPTheory.DesignAdaptive.jointRefinement_private :
∀ {n d : ℕ} {ε : ℝ} {L : ℕ} (k : Fin L → ℕ) (a : Fin d → ℝ) (idx : (j : Fin L) → Fin (k j) → Fin d)
  (e α threshold : Fin L → ℝ) (η C : ℝ) {σ : ℝ},
  0 < σ →
    (∀ (j : Fin L), 0 ≤ e j) →
      ∑ j, e j ≤ ε →
        ∀ (θ : DPTheory.DesignAdaptive.V d),
          DPTheory.ProbPureDP
            (DPTheory.DesignAdaptive.jointRefinement k a idx e α threshold η C σ θ)
            DPTheory.HammingAdj ε
```

### `DPTheory.DesignAdaptive.jointRefinement_measurable` (`theorem`, L1336)

```lean
theorem DPTheory.DesignAdaptive.jointRefinement_measurable :
∀ {n d L : ℕ} (k : Fin L → ℕ) (a : Fin d → ℝ) (idx : (j : Fin L) → Fin (k j) → Fin d)
  (e α threshold : Fin L → ℝ) (η C : ℝ) {σ : ℝ},
  0 < σ →
    (∀ (j : Fin L), 0 ≤ e j) →
      ∀ (s : Fin n → DPTheory.DesignAdaptive.Row d),
        Measurable fun θ => DPTheory.DesignAdaptive.jointRefinement k a idx e α threshold η C σ θ s
```

### `DPTheory.DesignAdaptive.coarse_private` (`theorem`, L1365)

```lean
theorem DPTheory.DesignAdaptive.coarse_private :
∀ {n d : ℕ} {ε : ℝ} (a : Fin d → ℝ) {Γ σ : ℝ},
  1 ≤ Γ →
    0 < σ →
      ∀ (η C : ℝ),
        0 ≤ ε →
          DPTheory.ProbPureDP (DPTheory.DesignAdaptive.coarse a Γ σ η C ε) DPTheory.HammingAdj ε
```

### `DPTheory.DesignAdaptive.spectral_split_private` (`theorem`, L1375)

```lean
theorem DPTheory.DesignAdaptive.spectral_split_private :
∀ {n d : ℕ} {ε : ℝ} {L m : ℕ} (k : Fin L → ℕ) (a : Fin d → ℝ)
  (idx : (j : Fin L) → Fin (k j) → Fin d) (e α threshold : Fin L → ℝ) (η C : ℝ) {Γ σ : ℝ},
  1 ≤ Γ →
    0 < σ →
      (∀ (j : Fin L), 0 ≤ e j) →
        ∑ j, e j ≤ ε →
          DPTheory.ProbPureDP
            (fun s =>
              (DPTheory.DesignAdaptive.coarse a Γ σ η C ε fun i => s (Fin.castAdd m i)).bind
                fun θ =>
                DPTheory.DesignAdaptive.jointRefinement k a idx e α threshold η C (√2 * σ) θ
                  fun i => s (Fin.natAdd n i))
            DPTheory.HammingAdj ε
```

### `DPTheory.DesignAdaptive.tail_budget` (`theorem`, L1388)

```lean
theorem DPTheory.DesignAdaptive.tail_budget :
∀ {ε : ℝ} {L : ℕ} (k : Fin L → ℕ),
  0 ≤ ε → ∑ j, Fin.cons (ε / 2) (DPTheory.DesignAdaptive.budget k ε) j ≤ ε
```

### `DPTheory.DesignAdaptive.agree_kept` (`theorem`, L1399)

```lean
theorem DPTheory.DesignAdaptive.agree_kept :
∀ {n d : ℕ} (s t : Fin n → DPTheory.DesignAdaptive.Row d),
  ∀ i ∈ (DPTheory.DesignAdaptive.removed s t)ᶜ, s i = t i
```

### `DPTheory.DesignAdaptive.energy_kept` (`theorem`, L1402)

```lean
theorem DPTheory.DesignAdaptive.energy_kept :
∀ {n d : ℕ} {s t : Fin n → DPTheory.DesignAdaptive.Row d} (v : DPTheory.DesignAdaptive.V d),
  DPTheory.DesignAdaptive.energy s v (DPTheory.DesignAdaptive.removed s t)ᶜ =
    DPTheory.DesignAdaptive.energy t v (DPTheory.DesignAdaptive.removed s t)ᶜ
```

### `DPTheory.DesignAdaptive.energy_nonneg` (`theorem`, L1408)

```lean
theorem DPTheory.DesignAdaptive.energy_nonneg :
∀ {n d : ℕ} (s : Fin n → DPTheory.DesignAdaptive.Row d) (v : DPTheory.DesignAdaptive.V d)
  (T : Finset (Fin n)), 0 ≤ DPTheory.DesignAdaptive.energy s v T
```

### `DPTheory.DesignAdaptive.retained` (`theorem`, L1411)

```lean
theorem DPTheory.DesignAdaptive.retained :
∀ {n d : ℕ} {s : Fin n → DPTheory.DesignAdaptive.Row d} {v : DPTheory.DesignAdaptive.V d}
  {T : Finset (Fin n)} {η : ℝ},
  DPTheory.DesignAdaptive.resilient η s v →
    ↑T.card ≤ η * ↑n →
      3 / 4 * DPTheory.DesignAdaptive.energy s v Finset.univ ≤
          DPTheory.DesignAdaptive.energy s v Tᶜ ∧
        DPTheory.DesignAdaptive.energy s v Tᶜ ≤ DPTheory.DesignAdaptive.energy s v Finset.univ
```

### `DPTheory.DesignAdaptive.covariance_stability` (`theorem`, L1419)

```lean
theorem DPTheory.DesignAdaptive.covariance_stability :
∀ {n d : ℕ} {s t : Fin n → DPTheory.DesignAdaptive.Row d} {v : DPTheory.DesignAdaptive.V d} {η : ℝ},
  DPTheory.DesignAdaptive.resilient η s v →
    DPTheory.DesignAdaptive.resilient η t v →
      ↑(DPTheory.HammingDist s t) ≤ η * ↑n →
        3 / 4 * DPTheory.DesignAdaptive.energy s v Finset.univ ≤
            DPTheory.DesignAdaptive.energy t v Finset.univ ∧
          DPTheory.DesignAdaptive.energy t v Finset.univ ≤
            4 / 3 * DPTheory.DesignAdaptive.energy s v Finset.univ
```

### `DPTheory.DesignAdaptive.far_gate` (`theorem`, L1427)

```lean
theorem DPTheory.DesignAdaptive.far_gate :
∀ {n d : ℕ} {s : Fin n → DPTheory.DesignAdaptive.Row d} {a b : DPTheory.DesignAdaptive.V d}
  {η σ : ℝ},
  η ≤ 1 →
    DPTheory.DesignAdaptive.resilient η s (b - a) →
      4 / 3 * σ ^ 2 < DPTheory.DesignAdaptive.energy s (b - a) Finset.univ →
        η * ↑n ≤ ↑(DPTheory.DesignAdaptive.edits (DPTheory.DesignAdaptive.close η σ a b) s)
```

### `DPTheory.DesignAdaptive.cross_kept` (`theorem`, L1440)

```lean
theorem DPTheory.DesignAdaptive.cross_kept :
∀ {n d : ℕ} {s : Fin n → DPTheory.DesignAdaptive.Row d} {θ : DPTheory.DesignAdaptive.V d}
  {η C σ τ slack : ℝ} {g : ℝ → ℝ},
  DPTheory.DesignAdaptive.good g η C σ τ slack θ s →
    0 ≤ C →
      0 ≤ slack →
        ∀ (v : DPTheory.DesignAdaptive.V d) {T : Finset (Fin n)},
          ↑T.card ≤ η * ↑n →
            |DPTheory.DesignAdaptive.crossTerm g s θ v Tᶜ| ≤
              DPTheory.DesignAdaptive.deletionCost C σ τ slack n T.card *
                √(DPTheory.DesignAdaptive.energy s v Finset.univ)
```

### `DPTheory.DesignAdaptive.cross_identity` (`theorem`, L1457)

```lean
theorem DPTheory.DesignAdaptive.cross_identity :
∀ {n d : ℕ} (s t : Fin n → DPTheory.DesignAdaptive.Row d) (θ φ : DPTheory.DesignAdaptive.V d),
  DPTheory.DesignAdaptive.crossTerm id t φ (θ - φ) (DPTheory.DesignAdaptive.removed s t)ᶜ =
    DPTheory.DesignAdaptive.crossTerm id s θ (θ - φ) (DPTheory.DesignAdaptive.removed s t)ᶜ +
      DPTheory.DesignAdaptive.energy s (θ - φ) (DPTheory.DesignAdaptive.removed s t)ᶜ
```

### `DPTheory.DesignAdaptive.linear_soundness` (`theorem`, L1469)

```lean
theorem DPTheory.DesignAdaptive.linear_soundness :
∀ {n d : ℕ} {s t : Fin n → DPTheory.DesignAdaptive.Row d} {θ φ : DPTheory.DesignAdaptive.V d}
  {η C σ τ slack : ℝ},
  DPTheory.DesignAdaptive.good id η C σ τ slack θ s →
    DPTheory.DesignAdaptive.good id η C σ τ slack φ t →
      0 ≤ C →
        0 ≤ slack →
          0 ≤ τ →
            0 ≤ σ →
              η ≤ 1 →
                ↑(DPTheory.HammingDist s t) ≤ η * ↑n →
                  √(DPTheory.DesignAdaptive.energy s (θ - φ) Finset.univ) ≤
                    4 *
                      DPTheory.DesignAdaptive.deletionCost C σ τ slack n (DPTheory.HammingDist s t)
```

### `DPTheory.DesignAdaptive.variance_lower` (`theorem`, L1516)

```lean
theorem DPTheory.DesignAdaptive.variance_lower :
∀ {n : ℕ} {s t : Fin n → ℝ × ℝ} {η : ℝ},
  (∀ (T : Finset (Fin n)),
      ↑T.card ≤ η * ↑n →
        DPTheory.DesignAdaptive.variance s T ≤ DPTheory.DesignAdaptive.variance s Finset.univ / 4) →
    ↑(DPTheory.HammingDist s t) ≤ η * ↑n →
      3 / 4 * DPTheory.DesignAdaptive.variance s Finset.univ ≤
        DPTheory.DesignAdaptive.variance t Finset.univ
```

### `DPTheory.DesignAdaptive.grid_exists` (`theorem`, L1533)

```lean
theorem DPTheory.DesignAdaptive.grid_exists :
∀ {J : ℕ} {v : ℝ}, 2⁻¹ ^ J ≤ v → v ≤ 1 → ∃ j, v ≤ 2⁻¹ ^ ↑j ∧ 2⁻¹ ^ ↑j ≤ 2 * v
```

### `DPTheory.DesignAdaptive.localization_tail` (`theorem`, L1547)

```lean
theorem DPTheory.DesignAdaptive.localization_tail :
∀ {n : ℕ} {ε : ℝ} {J : ℕ} {v η : ℝ},
  0 ≤ ε →
    η ≤ 1 →
      2⁻¹ ^ J ≤ v →
        v ≤ 1 →
          ∀ (s : Fin n → ℝ × ℝ),
            v / 2 ≤ DPTheory.DesignAdaptive.variance s Finset.univ ∧
                DPTheory.DesignAdaptive.variance s Finset.univ ≤ 3 * v / 2 →
              (∀ (T : Finset (Fin n)),
                  ↑T.card ≤ η * ↑n →
                    DPTheory.DesignAdaptive.variance s T ≤
                      DPTheory.DesignAdaptive.variance s Finset.univ / 4) →
                (DPTheory.expMechPMF (DPTheory.DesignAdaptive.gridScore J η) 1 ε s).toMeasure
                    {j | 2⁻¹ ^ ↑j ∉ Set.Icc (v / 16) (8 * v)} ≤
                  ENNReal.ofReal ((↑J + 1) * Real.exp (-(ε * (η * ↑n) / 2)))
```

### `DPTheory.DesignAdaptive.cosine_derivative` (`theorem`, L1616)

```lean
theorem DPTheory.DesignAdaptive.cosine_derivative :
∀ {r : ℝ},
  0 < r →
    ∀ (x : ℝ),
      HasDerivAt (DPTheory.DesignAdaptive.cosinePrior r) (DPTheory.DesignAdaptive.cosineSlope r x) x
```

### `DPTheory.DesignAdaptive.cosine_normalized` (`theorem`, L1625)

```lean
theorem DPTheory.DesignAdaptive.cosine_normalized :
∀ {r : ℝ}, 0 < r → ∫ (x : ℝ) in -r..r, DPTheory.DesignAdaptive.cosinePrior r x = 1
```

### `DPTheory.DesignAdaptive.cosine_endpoints` (`theorem`, L1643)

```lean
theorem DPTheory.DesignAdaptive.cosine_endpoints :
∀ {r : ℝ},
  0 < r →
    DPTheory.DesignAdaptive.cosinePrior r r = 0 ∧ DPTheory.DesignAdaptive.cosinePrior r (-r) = 0
```

### `DPTheory.DesignAdaptive.cosine_stein` (`theorem`, L1649)

```lean
theorem DPTheory.DesignAdaptive.cosine_stein :
∀ {r : ℝ},
  0 < r →
    ∀ {g : ℝ → ℝ},
      ContDiff ℝ 1 g →
        ∫ (x : ℝ) in -r..r, DPTheory.DesignAdaptive.cosinePrior r x * (1 + deriv g x) =
          1 - ∫ (x : ℝ) in -r..r, DPTheory.DesignAdaptive.cosineSlope r x * g x
```

### `DPTheory.DesignAdaptive.cosine_score_bound` (`theorem`, L1665)

```lean
theorem DPTheory.DesignAdaptive.cosine_score_bound :
∀ {r c : ℝ},
  0 < r →
    0 < c →
      ∀ (x b : ℝ),
        DPTheory.DesignAdaptive.cosineSlope r x * b ≤
          c * (DPTheory.DesignAdaptive.cosinePrior r x * b ^ 2) +
            Real.pi ^ 2 / (4 * c * r ^ 2) * (1 / r - DPTheory.DesignAdaptive.cosinePrior r x)
```

### `DPTheory.DesignAdaptive.cosine_stein_lower` (`theorem`, L1674)

```lean
theorem DPTheory.DesignAdaptive.cosine_stein_lower :
∀ {r c : ℝ},
  0 < r →
    0 < c →
      ∀ {g : ℝ → ℝ},
        ContDiff ℝ 1 g →
          (1 - c * ∫ (x : ℝ) in -r..r, DPTheory.DesignAdaptive.cosinePrior r x * g x ^ 2) -
              Real.pi ^ 2 / (4 * c * r ^ 2) ≤
            ∫ (x : ℝ) in -r..r, DPTheory.DesignAdaptive.cosinePrior r x * (1 + deriv g x)
```

### `DPTheory.DesignAdaptive.bounded_transfer` (`theorem`, L1699)

```lean
theorem DPTheory.DesignAdaptive.bounded_transfer :
∀ {n : ℕ} {X : Type u_1} {Y : Type u_2} [inst : DecidableEq X] {ε : ℝ} [inst_1 : MeasurableSpace Y]
  {δ : ℝ} {M : (Fin n → X) → MeasureTheory.Measure Y},
  DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
    ∀ {s t : Fin n → X},
      DPTheory.HammingAdj s t →
        ∀ {T : ℝ},
          0 < T →
            ∀ (f : Y → ℝ),
              Measurable f →
                (∀ (y : Y), 0 ≤ f y) →
                  (∀ (y : Y), f y ≤ T) →
                    ∫ (y : Y), f y ∂M s ≤ Real.exp ε * ∫ (y : Y), f y ∂M t + δ * T
```

### `DPTheory.DesignAdaptive.signed_transfer` (`theorem`, L1711)

```lean
theorem DPTheory.DesignAdaptive.signed_transfer :
∀ {n : ℕ} {X : Type u_1} {Y : Type u_2} [inst : DecidableEq X] {ε : ℝ} [inst_1 : MeasurableSpace Y]
  {δ : ℝ} {M : (Fin n → X) → MeasureTheory.Measure Y},
  DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
    ∀ {s t : Fin n → X},
      DPTheory.HammingAdj s t →
        ∀ {T : ℝ},
          0 < T →
            ∀ (f : Y → ℝ),
              Measurable f →
                (∀ (y : Y), |f y| ≤ T) →
                  ∫ (y : Y), f y ∂M s ≤
                    ∫ (y : Y), f y ∂M t + (Real.exp ε - 1) * ∫ (y : Y), |f y| ∂M t + 2 * δ * T
```

### `DPTheory.DesignAdaptive.score_second_moment_bound` (`theorem`, L1757)

```lean
theorem DPTheory.DesignAdaptive.score_second_moment_bound :
∀ {d : ℕ} (a eigen : Fin d → ℝ) {upper : ℝ},
  (∀ (j : Fin d), eigen j ≤ upper) → ∑ j, eigen j * a j ^ 2 ≤ upper * ∑ j, a j ^ 2
```

### `DPTheory.DesignAdaptive.energy_subset` (`theorem`, L1766)

```lean
theorem DPTheory.DesignAdaptive.energy_subset :
∀ {n d : ℕ} (s : Fin n → DPTheory.DesignAdaptive.Row d) (v : DPTheory.DesignAdaptive.V d)
  (T : Finset (Fin n)),
  DPTheory.DesignAdaptive.energy s v T ≤ DPTheory.DesignAdaptive.energy s v Finset.univ
```

### `DPTheory.DesignAdaptive.cross_change` (`theorem`, L1771)

```lean
theorem DPTheory.DesignAdaptive.cross_change :
∀ {n d : ℕ} (s : Fin n → DPTheory.DesignAdaptive.Row d) (θ φ v : DPTheory.DesignAdaptive.V d)
  (T : Finset (Fin n)),
  |DPTheory.DesignAdaptive.crossTerm id s φ v T - DPTheory.DesignAdaptive.crossTerm id s θ v T| ≤
    √(DPTheory.DesignAdaptive.energy s (θ - φ) Finset.univ) *
      √(DPTheory.DesignAdaptive.energy s v Finset.univ)
```

### `DPTheory.DesignAdaptive.linear_complete` (`theorem`, L1793)

```lean
theorem DPTheory.DesignAdaptive.linear_complete :
∀ {n d : ℕ} {s : Fin n → DPTheory.DesignAdaptive.Row d} {θ φ : DPTheory.DesignAdaptive.V d}
  {η C σ τ : ℝ},
  1 ≤ C →
    0 ≤ τ →
      DPTheory.DesignAdaptive.good id η C σ (τ / 2) τ θ s →
        √(DPTheory.DesignAdaptive.energy s (θ - φ) Finset.univ) ≤ τ / 2 →
          DPTheory.DesignAdaptive.good id η C σ τ (2 * τ) φ s
```

### `DPTheory.DesignAdaptive.cost_mono` (`theorem`, L1812)

```lean
theorem DPTheory.DesignAdaptive.cost_mono :
∀ {j k n : ℕ},
  j ≤ k →
    k ≤ n →
      ∀ {C σ : ℝ},
        0 ≤ C →
          0 ≤ σ →
            ∀ (τ slack : ℝ),
              DPTheory.DesignAdaptive.deletionCost C σ τ slack n j ≤
                DPTheory.DesignAdaptive.deletionCost C σ τ slack n k
```

### `DPTheory.DesignAdaptive.empirical_shell_accuracy` (`theorem`, L1844)

```lean
theorem DPTheory.DesignAdaptive.empirical_shell_accuracy :
∀ {n d : ℕ} {ε : ℝ} {s : Fin n → DPTheory.DesignAdaptive.Row d} {θ : DPTheory.DesignAdaptive.V d}
  {η C σ τ R r : ℝ},
  1 ≤ C →
    0 ≤ σ →
      0 ≤ τ →
        η ≤ 1 →
          0 ≤ ε →
            DPTheory.DesignAdaptive.good id η C σ (τ / 2) τ θ s →
              ∀ {k : ℕ},
                ↑k ≤ η * ↑n →
                  0 < r →
                    ‖θ‖ + r ≤ R →
                      (∀ φ ∈ Metric.closedBall θ r,
                          √(DPTheory.DesignAdaptive.energy s (θ - φ) Finset.univ) ≤ τ / 2) →
                        (DPTheory.DesignAdaptive.ballShell R
                              (DPTheory.DesignAdaptive.good id η C σ τ (2 * τ)) ε s)
                            {φ |
                              4 * DPTheory.DesignAdaptive.deletionCost C σ τ (2 * τ) n k <
                                √(DPTheory.DesignAdaptive.energy s (θ - φ) Finset.univ)} ≤
                          ENNReal.ofReal ((R / r) ^ d * Real.exp (-(ε / 2) * ↑k))
```

### `DPTheory.DesignAdaptive.scalar_energy` (`theorem`, L1898)

```lean
theorem DPTheory.DesignAdaptive.scalar_energy :
∀ {n : ℕ} (s : Fin n → DPTheory.DesignAdaptive.Row 1),
  (∀ (i : Fin n), (s i).1.ofLp 0 ^ 2 = 1) →
    ∀ (v : DPTheory.DesignAdaptive.V 1) (T : Finset (Fin n)),
      DPTheory.DesignAdaptive.energy s v T = ↑T.card * ‖v‖ ^ 2 / ↑n
```

### `DPTheory.DesignAdaptive.exact_fit_good` (`theorem`, L1906)

```lean
theorem DPTheory.DesignAdaptive.exact_fit_good :
∀ {n : ℕ} {s : Fin n → DPTheory.DesignAdaptive.Row 1},
  0 < n →
    (∀ (i : Fin n), (s i).1.ofLp 0 ^ 2 = 1) →
      ∀ (θ : DPTheory.DesignAdaptive.V 1),
        (∀ (i : Fin n), (s i).2 = inner ℝ (s i).1 θ) →
          DPTheory.DesignAdaptive.good id (1 / 100) 1 1 (1 / 512 / 2) (1 / 512) θ s
```

### `DPTheory.DesignAdaptive.sign_design_accuracy` (`theorem`, L1928)

```lean
theorem DPTheory.DesignAdaptive.sign_design_accuracy :
∀ {s : Fin 65536 → DPTheory.DesignAdaptive.Row 1},
  (∀ (i : Fin 65536), (s i).1.ofLp 0 ^ 2 = 1) →
    ∀ (θ : DPTheory.DesignAdaptive.V 1),
      ‖θ‖ ≤ 1 →
        (∀ (i : Fin 65536), (s i).2 = inner ℝ (s i).1 θ) →
          (DPTheory.DesignAdaptive.ballShell 4
                (DPTheory.DesignAdaptive.good id (1 / 100) 1 1 (1 / 512) (2 * (1 / 512))) 1 s)
              {φ | 1 / 16 < ‖θ - φ‖} ≤
            ENNReal.ofReal (1 / 16)
```

### `DPTheory.DesignAdaptive.softplus_derivative` (`theorem`, L1966)

```lean
theorem DPTheory.DesignAdaptive.softplus_derivative :
∀ (t : ℝ), HasDerivAt DPTheory.DesignAdaptive.softplus t.sigmoid t
```

### `DPTheory.DesignAdaptive.softplus_gradient` (`theorem`, L1975)

```lean
theorem DPTheory.DesignAdaptive.softplus_gradient :
deriv DPTheory.DesignAdaptive.softplus = Real.sigmoid
```

### `DPTheory.DesignAdaptive.logistic_curvature` (`theorem`, L1978)

```lean
theorem DPTheory.DesignAdaptive.logistic_curvature :
∀ {x B : ℝ}, |x| ≤ B + 1 → (-(B + 1)).sigmoid ^ 2 ≤ deriv (deriv DPTheory.DesignAdaptive.softplus) x
```

### `DPTheory.DesignAdaptive.logistic_design_lower` (`theorem`, L1989)

```lean
theorem DPTheory.DesignAdaptive.logistic_design_lower :
∀ {n d : ℕ} {X : Type u_1} {Y : Type u_2} [inst : DecidableEq X] {ε : ℝ}
  [inst_1 : MeasurableSpace X] [inst_2 : MeasurableSpace Y]
  {M : (Fin n → X) → MeasureTheory.Measure (ℝ × DPTheory.DesignAdaptive.V d)},
  DPTheory.ProbPureDP M DPTheory.HammingAdj ε →
    ∀ (x₀ : Fin n → X) {R α K B : ℝ},
      0 < R →
        0 < α →
          α ≤ 1 / 4 →
            0 < K →
              ∀ (ρ : DPTheory.DesignAdaptive.V d → MeasureTheory.Measure (Fin n → X))
                [∀ (u : DPTheory.DesignAdaptive.V d), MeasureTheory.IsProbabilityMeasure (ρ u)]
                (ν : DPTheory.DesignAdaptive.V d → MeasureTheory.Measure Y)
                [∀ (u : DPTheory.DesignAdaptive.V d), MeasureTheory.IsProbabilityMeasure (ν u)]
                (t : DPTheory.DesignAdaptive.V d → Y → ℝ)
                (z : DPTheory.DesignAdaptive.V d → ℝ × DPTheory.DesignAdaptive.V d → Y → ℝ),
                (∀ (u : DPTheory.DesignAdaptive.V d), Measurable (t u)) →
                  (∀ (u : DPTheory.DesignAdaptive.V d) (p : ℝ × DPTheory.DesignAdaptive.V d),
                      Measurable (z u p)) →
                    (∀ u ∈ Metric.closedBall 0 1,
                        (ν u).real {y | B < |t u y|} ≤ 1 / (256 * K ^ 4)) →
                      (∀ u ∈ Metric.closedBall 0 1,
                          ∀ (p : ℝ × DPTheory.DesignAdaptive.V d),
                            0 < DPTheory.DesignAdaptive.shearLoss R 1 u p →
                              ∫ (y : Y), z u p y ^ 2 ∂ν u = 1 ∧
                                MeasureTheory.Integrable (fun y => Real.exp (z u p y ^ 2 / K ^ 2))
                                    (ν u) ∧
                                  ∫ (y : Y), Real.exp (z u p y ^ 2 / K ^ 2) ∂ν u ≤ 2 ∧
                                    MeasureTheory.Integrable
                                      (fun y =>
                                        DPTheory.DesignAdaptive.excess
                                          DPTheory.DesignAdaptive.softplus (t u y)
                                          (√(DPTheory.DesignAdaptive.shearLoss R 1 u p) * z u p y))
                                      (ν u)) →
                        (∀ u ∈ Metric.closedBall 0 1,
                            ENNReal.ofReal (3 / 4) ≤
                              ∫⁻ (s : Fin n → X),
                                (M s)
                                  {p |
                                    ∫ (y : Y),
                                        DPTheory.DesignAdaptive.excess
                                          DPTheory.DesignAdaptive.softplus (t u y)
                                          (√(DPTheory.DesignAdaptive.shearLoss R 1 u p) *
                                            z u p y) ∂ν u ≤
                                      (-(B + 1)).sigmoid ^ 2 / (512 * K ^ 4) * α ^ 2} ∂ρ u) →
                          Real.log (3 / 4) + ↑d * Real.log (1 * R / (4 * α)) ≤ ↑n * ε
```

### `DPTheory.DesignAdaptive.reassemble_measurable` (`theorem`, L2044)

```lean
theorem DPTheory.DesignAdaptive.reassemble_measurable :
∀ {d L : ℕ} (a : Fin d → ℝ) (k : Fin L → ℕ) (idx : (j : Fin L) → Fin (k j) → Fin d),
  Measurable (DPTheory.DesignAdaptive.reassemble a k idx)
```

### `DPTheory.DesignAdaptive.spectralEstimator_private` (`theorem`, L2061)

```lean
theorem DPTheory.DesignAdaptive.spectralEstimator_private :
∀ {d : ℕ} {ε : ℝ} {L : ℕ} (n m : ℕ) (k : Fin L → ℕ) (a : Fin d → ℝ)
  (idx : (j : Fin L) → Fin (k j) → Fin d) (e α threshold : Fin L → ℝ) (η C : ℝ) {Γ σ : ℝ},
  1 ≤ Γ →
    0 < σ →
      (∀ (j : Fin L), 0 ≤ e j) →
        ∑ j, e j ≤ ε →
          DPTheory.ProbPureDP
            (DPTheory.DesignAdaptive.spectralEstimator n m k a idx e α threshold η C Γ σ ε)
            DPTheory.HammingAdj ε
```

### `DPTheory.DesignAdaptive.bandEstimator_private` (`theorem`, L2087)

```lean
theorem DPTheory.DesignAdaptive.bandEstimator_private :
∀ {d : ℕ} {ε : ℝ} (n m L : ℕ) (a : Fin d → ℝ) (A : ℝ) (α : Fin (L + 1) → ℝ) (threshold η C : ℝ)
  {Γ σ : ℝ},
  1 ≤ Γ →
    0 < σ →
      0 ≤ ε →
        DPTheory.ProbPureDP (DPTheory.DesignAdaptive.bandEstimator n m L a A α threshold η C Γ σ ε)
          DPTheory.HammingAdj ε
```

### `DPTheory.DesignAdaptive.unbounded_signal_lower` (`theorem`, L2106)

```lean
theorem DPTheory.DesignAdaptive.unbounded_signal_lower :
∀ {n : ℕ} {X : Type u_1} [inst : DecidableEq X] {ε δ : ℝ} [inst_1 : MeasurableSpace X]
  {M : (Fin n → X) → MeasureTheory.Measure ℝ},
  DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
    0 < ε →
      0 < δ →
        ∀ (x₀ : Fin n → X) (ρ : ℕ → MeasureTheory.Measure (Fin n → X))
          [∀ (j : ℕ), MeasureTheory.IsProbabilityMeasure (ρ j)],
          (∀ (j : ℕ),
              ENNReal.ofReal (3 / 4) ≤ ∫⁻ (s : Fin n → X), (M s) {w | |w - 2 ^ j| ≤ 1 / 4} ∂ρ j) →
            Real.log (1 + 3 * ε / (4 * δ)) / ε ≤ ↑n
```

### `DPTheory.DesignAdaptive.gated_regression_private` (`theorem`, L2122)

```lean
theorem DPTheory.DesignAdaptive.gated_regression_private :
∀ {n d : ℕ} {ε Γ κ σ : ℝ},
  1 ≤ Γ →
    1 ≤ κ →
      0 < σ →
        ∀ (η C α : ℝ),
          0 ≤ ε →
            DPTheory.ProbPureDP
              (DPTheory.DesignAdaptive.gatedEstimator
                (DPTheory.DesignAdaptive.ballShell (2 * ((Γ + 1) * √κ * σ))
                  (DPTheory.DesignAdaptive.good id η C σ (1 / 16 * σ / 2) (1 / 16 * σ)) ε)
                (DPTheory.DesignAdaptive.ballShell (2 * ((Γ + 1) * √κ * σ))
                  (DPTheory.DesignAdaptive.good id η C σ (α * σ / 2) (α * σ)) ε)
                η σ ε)
              DPTheory.HammingAdj ε
```

### `DPTheory.DesignAdaptive.iid_design_good_high_prob` (`theorem`, L2337)

```lean
theorem DPTheory.DesignAdaptive.iid_design_good_high_prob :
∀ {n d : ℕ} {Ω : Type} [Finite Ω] [inst : MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {ν : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ν] {K σ τ β : ℝ}
  {row : Ω → DPTheory.DesignAdaptive.Row d} {θ : DPTheory.DesignAdaptive.V d},
  DPTheory.DesignAdaptive.IsotropicRegression ν row θ K σ →
    1 ≤ K →
      0 < σ →
        0 < τ →
          0 < β →
            β ≤ 1 →
              DPTheory.DesignAdaptive.designSamples d K σ τ β ≤ n →
                (DPTheory.HG06.iidRows ν n) (DPTheory.DesignAdaptive.designEvent n row θ K σ τ)ᶜ ≤
                    ENNReal.ofReal (β / 2) ∧
                  1 - ENNReal.ofReal (β / 2) ≤
                    (DPTheory.HG06.iidRows ν n) (DPTheory.DesignAdaptive.designEvent n row θ K σ τ)
```

### `DPTheory.DesignAdaptive.predictionRisk_eq` (`theorem`, L2462)

```lean
theorem DPTheory.DesignAdaptive.predictionRisk_eq :
∀ {d : ℕ} {Ω : Type} [inst : MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω} {K σ : ℝ}
  {row : Ω → DPTheory.DesignAdaptive.Row d} {θ : DPTheory.DesignAdaptive.V d},
  DPTheory.DesignAdaptive.IsotropicRegression ν row θ K σ →
    ∀ (φ : DPTheory.DesignAdaptive.V d),
      DPTheory.DesignAdaptive.predictionRisk ν row θ φ = ‖θ - φ‖ ^ 2
```

### `DPTheory.DesignAdaptive.pure_dp_regression_end_to_end` (`theorem`, L2471)

```lean
theorem DPTheory.DesignAdaptive.pure_dp_regression_end_to_end :
∀ {n d : ℕ} {ε : ℝ} {Ω : Type} [Finite Ω] [inst : MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {ν : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ν] {K σ α β R : ℝ}
  {row : Ω → DPTheory.DesignAdaptive.Row d} {θ : DPTheory.DesignAdaptive.V d},
  DPTheory.DesignAdaptive.IsotropicRegression ν row θ K σ →
    1 ≤ K →
      0 < σ →
        0 < ε →
          0 < α →
            0 < β →
              β ≤ 1 →
                ‖θ‖ + α / 32 / 4 ≤ R →
                  DPTheory.DesignAdaptive.regressionSamples d R K σ ε α β ≤ n →
                    have M := DPTheory.DesignAdaptive.regressionShell R K σ ε α;
                    have law := (DPTheory.HG06.iidRows ν n).bind fun w => M (row ∘ w);
                    DPTheory.ProbPureDP M DPTheory.HammingAdj ε ∧
                      Measurable M ∧
                        MeasureTheory.IsProbabilityMeasure law ∧
                          law {φ | α ^ 2 < DPTheory.DesignAdaptive.predictionRisk ν row θ φ} ≤
                              ENNReal.ofReal β ∧
                            1 - ENNReal.ofReal β ≤
                              law {φ | DPTheory.DesignAdaptive.predictionRisk ν row θ φ ≤ α ^ 2}
```

## 3. Compiled Non-Vacuity Witnesses (8)

### `DPTheory.DesignAdaptive.regression_gate_witness` (`theorem`, L1160)

```lean
theorem DPTheory.DesignAdaptive.regression_gate_witness :
DPTheory.ProbPureDP
  (DPTheory.DesignAdaptive.gatedEstimator
    (DPTheory.DesignAdaptive.ballShell 16
      (DPTheory.DesignAdaptive.good id (1 / 100) 4 1 (1 / 32) (1 / 16)) 1)
    (DPTheory.DesignAdaptive.ballShell 16
      (DPTheory.DesignAdaptive.good id (1 / 100) 4 1 (1 / 64) (1 / 32)) 1)
    (1 / 100) 1 1)
  DPTheory.HammingAdj 1
```

### `DPTheory.DesignAdaptive.logistic_witness` (`theorem`, L1167)

```lean
theorem DPTheory.DesignAdaptive.logistic_witness :
DPTheory.ProbPureDP
    (DPTheory.DesignAdaptive.ballShell 16
      (DPTheory.DesignAdaptive.good (deriv fun t => Real.log (1 + Real.exp t)) (1 / 1024) 4 2
        (1 / 128) (1 / 128))
      (1 / 2))
    DPTheory.HammingAdj (1 / 2) ∧
  0 < (-5).sigmoid ^ 2 * min ((1 / 8) ^ 2) |1 / 8| ∧
    (-5).sigmoid ^ 2 * min ((1 / 8) ^ 2) |1 / 8| ≤ ((1 + 1 / 8).sigmoid - Real.sigmoid 1) * (1 / 8)
```

### `DPTheory.DesignAdaptive.spectrum_witness` (`theorem`, L1180)

```lean
theorem DPTheory.DesignAdaptive.spectrum_witness :
DPTheory.ProbPureDP
    (fun s =>
      MeasureTheory.Measure.pi fun j =>
        DPTheory.DesignAdaptive.refinement ![1, 1 / 2] 0 (fun x => j)
          (DPTheory.DesignAdaptive.budget (fun x => 1) 1 j) (1 / 100) 4 1 (1 / 16) 4 s)
    DPTheory.HammingAdj (1 / 2) ∧
  DPTheory.DesignAdaptive.budget (fun x => 1) 1 0 = 1 / 3 ∧
    DPTheory.DesignAdaptive.budget (fun x => 1) 1 1 = 1 / 6
```

### `DPTheory.DesignAdaptive.scalar_witness` (`theorem`, L1189)

```lean
theorem DPTheory.DesignAdaptive.scalar_witness :
DPTheory.ProbPureDP
  (fun s =>
    (DPTheory.expMechPMF (DPTheory.DesignAdaptive.gridScore 12 (1 / 100)) 1 1 fun i =>
            s (Fin.castAdd 64 i)).toMeasure.bind
      fun j =>
      DPTheory.DesignAdaptive.localized 12 1 1 (1 / 100) (1 / 16) 4 1 j fun i =>
        s (Fin.natAdd 64 i))
  DPTheory.HammingAdj 1
```

### `DPTheory.DesignAdaptive.scalar_scale_witness` (`theorem`, L1582)

```lean
theorem DPTheory.DesignAdaptive.scalar_scale_witness :
∀ {X : Type u_1} [inst : DecidableEq X] [inst_1 : MeasurableSpace X]
  {M : (Fin 1 → X) → MeasureTheory.Measure ℝ},
  DPTheory.ProbPureDP M DPTheory.HammingAdj 1 →
    ∀ (x₀ : Fin 1 → X) (ρ : Fin 7 → MeasureTheory.Measure (Fin 1 → X))
      [∀ (j : Fin 7), MeasureTheory.IsProbabilityMeasure (ρ j)],
      ∃ j,
        ∫⁻ (s : Fin 1 → X), (M s) (DPTheory.DesignAdaptive.interval ↑j) ∂ρ j <
          ENNReal.ofReal (3 / 4)
```

### `DPTheory.DesignAdaptive.plane_scale_witness` (`theorem`, L1593)

```lean
theorem DPTheory.DesignAdaptive.plane_scale_witness :
∀ {X : Type u_1} [inst : DecidableEq X] [inst_1 : MeasurableSpace X]
  {M : (Fin 4 → X) → MeasureTheory.Measure (ℝ × DPTheory.DesignAdaptive.V 1)},
  DPTheory.ProbPureDP M DPTheory.HammingAdj 1 →
    ∀ (x₀ : Fin 4 → X) (ρ : DPTheory.DesignAdaptive.V 1 → MeasureTheory.Measure (Fin 4 → X))
      [∀ (u : DPTheory.DesignAdaptive.V 1), MeasureTheory.IsProbabilityMeasure (ρ u)],
      ∃ u ∈ Metric.closedBall 0 1,
        ∫⁻ (s : Fin 4 → X),
            (M s)
              {p |
                DPTheory.DesignAdaptive.shear 32 u (p.1 - 1 * 32) (p.2 - (1 * 32) • u) ≤
                  (1 / 16) ^ 2} ∂ρ u <
          ENNReal.ofReal (3 / 4)
```

### `DPTheory.DesignAdaptive.split_spectrum_witness` (`theorem`, L2100)

```lean
theorem DPTheory.DesignAdaptive.split_spectrum_witness :
DPTheory.ProbPureDP
  (DPTheory.DesignAdaptive.bandEstimator 512 512 3 ![1, 1 / 2, 1 / 16] 1 (fun x => 1 / 16) 4
    (1 / 100) 4 1 1 1)
  DPTheory.HammingAdj 1
```

### `DPTheory.DesignAdaptive.witness_pure_dp_regression` (`theorem`, L2575)

```lean
theorem DPTheory.DesignAdaptive.witness_pure_dp_regression :
have ν := DPTheory.HG06.signLaw.prod DPTheory.HG06.signLaw;
have M := DPTheory.DesignAdaptive.regressionShell 2 1 1 1 (1 / 2);
have law :=
  (DPTheory.HG06.iidRows ν 16777216).bind fun w => M (DPTheory.DesignAdaptive.signNoiseRow ∘ w);
DPTheory.ProbPureDP M DPTheory.HammingAdj 1 ∧
  MeasureTheory.IsProbabilityMeasure law ∧
    DPTheory.DesignAdaptive.predictionRisk ν DPTheory.DesignAdaptive.signNoiseRow
          DPTheory.DesignAdaptive.unitSlope 0 =
        1 ∧
      1 - ENNReal.ofReal (1 / 4) ≤
        law
          {φ |
            DPTheory.DesignAdaptive.predictionRisk ν DPTheory.DesignAdaptive.signNoiseRow
                  DPTheory.DesignAdaptive.unitSlope φ ≤
                1 / 4 ∧
              DPTheory.DesignAdaptive.predictionRisk ν DPTheory.DesignAdaptive.signNoiseRow
                  DPTheory.DesignAdaptive.unitSlope φ <
                DPTheory.DesignAdaptive.predictionRisk ν DPTheory.DesignAdaptive.signNoiseRow
                  DPTheory.DesignAdaptive.unitSlope 0}
```

## 4. Negative-Control / Anti-Gaming Theorems (4)

### `DPTheory.DesignAdaptive.logistic_scale_counterexample` (`theorem`, L532)

```lean
theorem DPTheory.DesignAdaptive.logistic_scale_counterexample :
∀ (y : ℝ), y = 0 ∨ y = 1 → 2 < Real.exp ((y - 1 / 2) ^ 2 / (1 / 2) ^ 2)
```

### `DPTheory.DesignAdaptive.zero_rejected` (`theorem`, L1138)

```lean
theorem DPTheory.DesignAdaptive.zero_rejected :
∀ (ε δ : ℝ), ¬DPTheory.ProbApproxDP (fun x => 0) DPTheory.HammingAdj ε δ
```

### `DPTheory.DesignAdaptive.ols_rejected` (`theorem`, L1146)

```lean
theorem DPTheory.DesignAdaptive.ols_rejected :
∀ (ε : ℝ) {δ : ℝ},
  δ < 1 →
    ¬DPTheory.ProbApproxDP (fun s => MeasureTheory.Measure.dirac (DPTheory.DesignAdaptive.ols s))
        DPTheory.HammingAdj ε δ
```

### `DPTheory.DesignAdaptive.independent_rejected` (`theorem`, L1153)

```lean
theorem DPTheory.DesignAdaptive.independent_rejected :
∀ (ν : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure ν],
  ¬(3 / 4 ≤ ν.real (DPTheory.DesignAdaptive.interval 0) ∧
      3 / 4 ≤ ν.real (DPTheory.DesignAdaptive.interval 1))
```

## 5. Index of Remaining Public Declarations (1)

| Line | Kind | Declaration |
|---:|---|---|
| L1754 | `def` | `DPTheory.DesignAdaptive.diagonalScore` |
