# Kernel SpecAudit Ledger: `PureDPDesignAdaptiveRegression.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/PureDPDesignAdaptiveRegression.lean` |
| Module | `DPTheory.Papers.PureDPDesignAdaptiveRegression` |
| SHA-256 | `1c1ffa65de0c5e0d19868571d570495b5e03bdd22c5d29d2ffba188247f0ba9f` |
| Line Count | 2,190 |
| Total Local Kernel Declarations | 241 |
| User-Visible Declarations | 160 (160 public, 0 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 0 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 36 / 36 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 7 |
| Negative-Control / Anti-Gaming Theorems | 4 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (39)

### `DPTheory.DesignAdaptive.edits` (`def`, L77)

```lean
def DPTheory.DesignAdaptive.edits :
{n : ℕ} → {X : Type u_1} → [DecidableEq X] → ((Fin n → X) → Prop) → (Fin n → X) → ℕ
:=
fun {n} {X} [DecidableEq X] P s => Nat.find ⋯
```

### `DPTheory.DesignAdaptive.weight` (`def`, L106)

```lean
def DPTheory.DesignAdaptive.weight :
{n : ℕ} →
  {X : Type u_1} →
    {Y : Type u_2} → [DecidableEq X] → (Y → (Fin n → X) → Prop) → ℝ → (Fin n → X) → Y → ENNReal
:=
fun {n} {X} {Y} [DecidableEq X] P ε s θ =>
  ENNReal.ofReal (Real.exp (-(ε / 2) * ↑(DPTheory.DesignAdaptive.edits (P θ) s)))
```

### `DPTheory.DesignAdaptive.raw` (`def`, L109)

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

### `DPTheory.DesignAdaptive.shell` (`def`, L111)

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

### `DPTheory.DesignAdaptive.V` (`abbrev`, L199)

```lean
abbrev DPTheory.DesignAdaptive.V :
ℕ → Type
:=
fun d => EuclideanSpace ℝ (Fin d)
```

### `DPTheory.DesignAdaptive.Row` (`abbrev`, L200)

```lean
abbrev DPTheory.DesignAdaptive.Row :
ℕ → Type
:=
fun d => DPTheory.DesignAdaptive.V d × ℝ
```

### `DPTheory.DesignAdaptive.energy` (`def`, L203)

```lean
def DPTheory.DesignAdaptive.energy :
{n d : ℕ} →
  (Fin n → DPTheory.DesignAdaptive.Row d) → DPTheory.DesignAdaptive.V d → Finset (Fin n) → ℝ
:=
fun {n d} s v T => (∑ i ∈ T, inner ℝ (s i).1 v ^ 2) / ↑n
```

### `DPTheory.DesignAdaptive.crossTerm` (`def`, L206)

```lean
def DPTheory.DesignAdaptive.crossTerm :
{n d : ℕ} →
  (ℝ → ℝ) →
    (Fin n → DPTheory.DesignAdaptive.Row d) →
      DPTheory.DesignAdaptive.V d → DPTheory.DesignAdaptive.V d → Finset (Fin n) → ℝ
:=
fun {n d} g s θ v T => (∑ i ∈ T, ((s i).2 - g (inner ℝ (s i).1 θ)) * inner ℝ (s i).1 v) / ↑n
```

### `DPTheory.DesignAdaptive.resilient` (`def`, L209)

```lean
def DPTheory.DesignAdaptive.resilient :
{n d : ℕ} → ℝ → (Fin n → DPTheory.DesignAdaptive.Row d) → DPTheory.DesignAdaptive.V d → Prop
:=
fun {n d} η s v =>
  ∀ (T : Finset (Fin n)),
    ↑T.card ≤ η * ↑n →
      DPTheory.DesignAdaptive.energy s v T ≤ DPTheory.DesignAdaptive.energy s v Finset.univ / 4
```

### `DPTheory.DesignAdaptive.goodLevel` (`def`, L212)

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

### `DPTheory.DesignAdaptive.good` (`def`, L222)

```lean
def DPTheory.DesignAdaptive.good :
{n d : ℕ} →
  (ℝ → ℝ) →
    ℝ → ℝ → ℝ → ℝ → ℝ → DPTheory.DesignAdaptive.V d → (Fin n → DPTheory.DesignAdaptive.Row d) → Prop
:=
fun {n d} g η C σ τ slack θ s => ∃ m, DPTheory.DesignAdaptive.goodLevel g η C σ τ slack m θ s
```

### `DPTheory.DesignAdaptive.ballShell` (`def`, L225)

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

### `DPTheory.DesignAdaptive.varianceGood` (`def`, L245)

```lean
def DPTheory.DesignAdaptive.varianceGood :
{n : ℕ} → ℝ → ℝ → (Fin n → ℝ × ℝ) → Prop
:=
fun {n} η s x =>
  have v := (∑ i, (x i).1 ^ 2) / ↑n;
  s / 4 ≤ v ∧
    v ≤ 4 * s ∧ ∀ (T : Finset (Fin n)), ↑T.card ≤ η * ↑n → (∑ i ∈ T, (x i).1 ^ 2) / ↑n ≤ v / 4
```

### `DPTheory.DesignAdaptive.gridScore` (`def`, L250)

```lean
def DPTheory.DesignAdaptive.gridScore :
{n : ℕ} → (J : ℕ) → ℝ → (Fin n → ℝ × ℝ) → Fin (J + 1) → ℝ
:=
fun {n} J η x j =>
  -↑(DPTheory.DesignAdaptive.edits (DPTheory.DesignAdaptive.varianceGood η (2⁻¹ ^ ↑j)) x)
```

### `DPTheory.DesignAdaptive.close` (`def`, L265)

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

### `DPTheory.DesignAdaptive.interval` (`def`, L271)

```lean
def DPTheory.DesignAdaptive.interval :
ℕ → Set ℝ
:=
fun j => Set.Icc (3 / 4 * 2 ^ j) (5 / 4 * 2 ^ j)
```

### `DPTheory.DesignAdaptive.shear` (`def`, L384)

```lean
def DPTheory.DesignAdaptive.shear :
{d : ℕ} → ℝ → DPTheory.DesignAdaptive.V d → ℝ → DPTheory.DesignAdaptive.V d → ℝ
:=
fun {d} R u a b => (a / R) ^ 2 + ‖b - a • u‖ ^ 2 / 4
```

### `DPTheory.DesignAdaptive.embedScalar` (`def`, L584)

```lean
def DPTheory.DesignAdaptive.embedScalar :
ℝ × ℝ → DPTheory.DesignAdaptive.Row 1
:=
fun r => (WithLp.toLp 2 fun x => r.1, r.2)
```

### `DPTheory.DesignAdaptive.localized` (`def`, L586)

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

### `DPTheory.DesignAdaptive.blockMass` (`def`, L620)

```lean
def DPTheory.DesignAdaptive.blockMass :
{L : ℕ} → (Fin L → ℕ) → Fin L → ℝ
:=
fun {L} k j => ↑(k j) * 2⁻¹ ^ ↑j
```

### `DPTheory.DesignAdaptive.budget` (`def`, L622)

```lean
def DPTheory.DesignAdaptive.budget :
{L : ℕ} → (Fin L → ℕ) → ℝ → Fin L → ℝ
:=
fun {L} k ε j =>
  ε / 2 * DPTheory.DesignAdaptive.blockMass k j / ∑ i, DPTheory.DesignAdaptive.blockMass k i
```

### `DPTheory.DesignAdaptive.residualRow` (`def`, L637)

```lean
def DPTheory.DesignAdaptive.residualRow :
{d k : ℕ} →
  (Fin d → ℝ) →
    DPTheory.DesignAdaptive.V d →
      (Fin k → Fin d) → DPTheory.DesignAdaptive.Row d → DPTheory.DesignAdaptive.Row k
:=
fun {d k} a θ idx x => (WithLp.toLp 2 fun i => a (idx i) * x.1.ofLp (idx i), x.2 - inner ℝ x.1 θ)
```

### `DPTheory.DesignAdaptive.refinement` (`def`, L641)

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

### `DPTheory.DesignAdaptive.excess` (`def`, L681)

```lean
def DPTheory.DesignAdaptive.excess :
(ℝ → ℝ) → ℝ → ℝ → ℝ
:=
fun ψ t s => ψ (t + s) - ψ t - deriv ψ t * s
```

### `DPTheory.DesignAdaptive.lapCDF` (`def`, L777)

```lean
def DPTheory.DesignAdaptive.lapCDF :
ℝ → ℝ
:=
fun x => if x ≤ 0 then Real.exp x / 2 else 1 - Real.exp (-x) / 2
```

### `DPTheory.DesignAdaptive.margin` (`def`, L831)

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

### `DPTheory.DesignAdaptive.lapGate` (`def`, L834)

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

### `DPTheory.DesignAdaptive.gatedEstimator` (`def`, L985)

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

### `DPTheory.DesignAdaptive.shearLoss` (`def`, L1023)

```lean
def DPTheory.DesignAdaptive.shearLoss :
{d : ℕ} → ℝ → ℝ → DPTheory.DesignAdaptive.V d → ℝ × DPTheory.DesignAdaptive.V d → ℝ
:=
fun {d} R Γ u p => DPTheory.DesignAdaptive.shear R u (p.1 - Γ * R) (p.2 - (Γ * R) • u)
```

### `DPTheory.DesignAdaptive.ols` (`def`, L1135)

```lean
def DPTheory.DesignAdaptive.ols :
{n : ℕ} → (Fin n → ℝ × ℝ) → ℝ
:=
fun {n} s => (∑ i, (s i).1 * (s i).2) / ∑ i, (s i).1 ^ 2
```

### `DPTheory.DesignAdaptive.jointRefinement` (`def`, L1306)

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

### `DPTheory.DesignAdaptive.whiten` (`def`, L1346)

```lean
def DPTheory.DesignAdaptive.whiten :
{d : ℕ} → (Fin d → ℝ) → DPTheory.DesignAdaptive.Row d → DPTheory.DesignAdaptive.Row d
:=
fun {d} a x => (WithLp.toLp 2 fun i => a i * x.1.ofLp i, x.2)
```

### `DPTheory.DesignAdaptive.projectBack` (`def`, L1349)

```lean
def DPTheory.DesignAdaptive.projectBack :
{d : ℕ} → (Fin d → ℝ) → ℝ → DPTheory.DesignAdaptive.V d → DPTheory.DesignAdaptive.V d
:=
fun {d} a R v => WithLp.toLp 2 fun i => a i * (R / max R ‖v‖) * v.ofLp i
```

### `DPTheory.DesignAdaptive.coarse` (`def`, L1352)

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

### `DPTheory.DesignAdaptive.softplus` (`def`, L1955)

```lean
def DPTheory.DesignAdaptive.softplus :
ℝ → ℝ
:=
fun t => Real.log (1 + Real.exp t)
```

### `DPTheory.DesignAdaptive.reassemble` (`def`, L2030)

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

### `DPTheory.DesignAdaptive.spectralEstimator` (`def`, L2045)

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

### `DPTheory.DesignAdaptive.bands` (`def`, L2064)

```lean
def DPTheory.DesignAdaptive.bands :
{d : ℕ} → (L : ℕ) → (Fin d → ℝ) → ℝ → Fin (L + 1) → Finset (Fin d)
:=
fun {d} L a A =>
  Fin.cons {i | a i ≤ 2⁻¹ ^ L * A} fun j => {i | 2⁻¹ ^ (↑j + 1) * A < a i ∧ a i ≤ 2⁻¹ ^ ↑j * A}
```

### `DPTheory.DesignAdaptive.bandEstimator` (`def`, L2070)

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

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (20)

### `DPTheory.DesignAdaptive.raw_change` (`theorem`, L137)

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

### `DPTheory.DesignAdaptive.scale_packing` (`theorem`, L281)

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

### `DPTheory.DesignAdaptive.scalar_lower` (`theorem`, L310)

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

### `DPTheory.DesignAdaptive.unbounded_scale_lower` (`theorem`, L318)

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

### `DPTheory.DesignAdaptive.volume_lower` (`theorem`, L339)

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

### `DPTheory.DesignAdaptive.multidimensional_lower` (`theorem`, L427)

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

### `DPTheory.DesignAdaptive.split_private` (`theorem`, L536)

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

### `DPTheory.DesignAdaptive.two_stage_private` (`theorem`, L590)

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

### `DPTheory.DesignAdaptive.dyadic_private` (`theorem`, L656)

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

### `DPTheory.DesignAdaptive.pair_private` (`theorem`, L968)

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

### `DPTheory.DesignAdaptive.gated_private` (`theorem`, L992)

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

### `DPTheory.DesignAdaptive.risk_lower` (`theorem`, L1026)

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

### `DPTheory.DesignAdaptive.jointRefinement_private` (`theorem`, L1311)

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

### `DPTheory.DesignAdaptive.spectral_split_private` (`theorem`, L1366)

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

### `DPTheory.DesignAdaptive.bounded_transfer` (`theorem`, L1690)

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

### `DPTheory.DesignAdaptive.signed_transfer` (`theorem`, L1702)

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

### `DPTheory.DesignAdaptive.logistic_design_lower` (`theorem`, L1980)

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

### `DPTheory.DesignAdaptive.spectralEstimator_private` (`theorem`, L2052)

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

### `DPTheory.DesignAdaptive.unbounded_signal_lower` (`theorem`, L2097)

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

### `DPTheory.DesignAdaptive.gated_regression_private` (`theorem`, L2113)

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

## 3. Compiled Non-Vacuity Witnesses (7)

### `DPTheory.DesignAdaptive.regression_gate_witness` (`theorem`, L1151)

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

### `DPTheory.DesignAdaptive.logistic_witness` (`theorem`, L1158)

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

### `DPTheory.DesignAdaptive.spectrum_witness` (`theorem`, L1171)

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

### `DPTheory.DesignAdaptive.scalar_witness` (`theorem`, L1180)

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

### `DPTheory.DesignAdaptive.scalar_scale_witness` (`theorem`, L1573)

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

### `DPTheory.DesignAdaptive.plane_scale_witness` (`theorem`, L1584)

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

### `DPTheory.DesignAdaptive.split_spectrum_witness` (`theorem`, L2091)

```lean
theorem DPTheory.DesignAdaptive.split_spectrum_witness :
DPTheory.ProbPureDP
  (DPTheory.DesignAdaptive.bandEstimator 512 512 3 ![1, 1 / 2, 1 / 16] 1 (fun x => 1 / 16) 4
    (1 / 100) 4 1 1 1)
  DPTheory.HammingAdj 1
```

## 4. Negative-Control / Anti-Gaming Theorems (4)

### `DPTheory.DesignAdaptive.logistic_scale_counterexample` (`theorem`, L523)

```lean
theorem DPTheory.DesignAdaptive.logistic_scale_counterexample :
∀ (y : ℝ), y = 0 ∨ y = 1 → 2 < Real.exp ((y - 1 / 2) ^ 2 / (1 / 2) ^ 2)
```

### `DPTheory.DesignAdaptive.zero_rejected` (`theorem`, L1129)

```lean
theorem DPTheory.DesignAdaptive.zero_rejected :
∀ (ε δ : ℝ), ¬DPTheory.ProbApproxDP (fun x => 0) DPTheory.HammingAdj ε δ
```

### `DPTheory.DesignAdaptive.ols_rejected` (`theorem`, L1137)

```lean
theorem DPTheory.DesignAdaptive.ols_rejected :
∀ (ε : ℝ) {δ : ℝ},
  δ < 1 →
    ¬DPTheory.ProbApproxDP (fun s => MeasureTheory.Measure.dirac (DPTheory.DesignAdaptive.ols s))
        DPTheory.HammingAdj ε δ
```

### `DPTheory.DesignAdaptive.independent_rejected` (`theorem`, L1144)

```lean
theorem DPTheory.DesignAdaptive.independent_rejected :
∀ (ν : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure ν],
  ¬(3 / 4 ≤ ν.real (DPTheory.DesignAdaptive.interval 0) ∧
      3 / 4 ≤ ν.real (DPTheory.DesignAdaptive.interval 1))
```

## 5. Index of Remaining Public Declarations (90)

| Line | Kind | Declaration |
|---:|---|---|
| L80 | `theorem` | `DPTheory.DesignAdaptive.edits_le` |
| L83 | `theorem` | `DPTheory.DesignAdaptive.edits_le_dist` |
| L87 | `theorem` | `DPTheory.DesignAdaptive.edits_spec` |
| L91 | `theorem` | `DPTheory.DesignAdaptive.edits_zero` |
| L94 | `theorem` | `DPTheory.DesignAdaptive.edits_lipschitz` |
| L114 | `theorem` | `DPTheory.DesignAdaptive.raw_sandwich` |
| L130 | `theorem` | `DPTheory.DesignAdaptive.partition_valid` |
| L150 | `theorem` | `DPTheory.DesignAdaptive.shell_private` |
| L176 | `theorem` | `DPTheory.DesignAdaptive.shell_tail` |
| L228 | `theorem` | `DPTheory.DesignAdaptive.ballShell_private` |
| L233 | `theorem` | `DPTheory.DesignAdaptive.regression_private` |
| L239 | `theorem` | `DPTheory.DesignAdaptive.glm_private` |
| L253 | `theorem` | `DPTheory.DesignAdaptive.localization_private` |
| L274 | `theorem` | `DPTheory.DesignAdaptive.separated` |
| L387 | `theorem` | `DPTheory.DesignAdaptive.shear_bounds` |
| L407 | `theorem` | `DPTheory.DesignAdaptive.shear_snr` |
| L411 | `theorem` | `DPTheory.DesignAdaptive.angular_error` |
| L447 | `theorem` | `DPTheory.DesignAdaptive.global_coercivity` |
| L479 | `theorem` | `DPTheory.DesignAdaptive.exp_moment_envelope` |
| L494 | `theorem` | `DPTheory.DesignAdaptive.anti_concentration` |
| L531 | `theorem` | `DPTheory.DesignAdaptive.one_edit` |
| L577 | `theorem` | `DPTheory.DesignAdaptive.rowwise_private` |
| L605 | `theorem` | `DPTheory.DesignAdaptive.spectral_trace` |
| L625 | `theorem` | `DPTheory.DesignAdaptive.budget_nonneg` |
| L629 | `theorem` | `DPTheory.DesignAdaptive.budget_sum` |
| L647 | `theorem` | `DPTheory.DesignAdaptive.refinement_private` |
| L669 | `theorem` | `DPTheory.DesignAdaptive.dyadic_cost` |
| L683 | `theorem` | `DPTheory.DesignAdaptive.excess_lower` |
| L719 | `theorem` | `DPTheory.DesignAdaptive.logistic_coercivity` |
| L730 | `theorem` | `DPTheory.DesignAdaptive.population_excess` |
| L780 | `theorem` | `DPTheory.DesignAdaptive.lapCDF_pos` |
| L786 | `theorem` | `DPTheory.DesignAdaptive.lapCDF_symm` |
| L796 | `theorem` | `DPTheory.DesignAdaptive.lapCDF_mono` |
| L805 | `theorem` | `DPTheory.DesignAdaptive.lapCDF_shift` |
| L838 | `theorem` | `DPTheory.DesignAdaptive.lapGate_private` |
| L858 | `theorem` | `DPTheory.DesignAdaptive.lapGate_errors` |
| L880 | `theorem` | `DPTheory.DesignAdaptive.closed_forall` |
| L885 | `theorem` | `DPTheory.DesignAdaptive.projected_closed` |
| L894 | `theorem` | `DPTheory.DesignAdaptive.distance_measurable` |
| L938 | `theorem` | `DPTheory.DesignAdaptive.close_closed` |
| L952 | `theorem` | `DPTheory.DesignAdaptive.gate_measurable` |
| L1003 | `theorem` | `DPTheory.DesignAdaptive.success_of_mean` |
| L1065 | `theorem` | `DPTheory.DesignAdaptive.gate_conversion` |
| L1190 | `theorem` | `DPTheory.DesignAdaptive.level_closed` |
| L1222 | `theorem` | `DPTheory.DesignAdaptive.edits_exists_measurable` |
| L1244 | `theorem` | `DPTheory.DesignAdaptive.score_measurable` |
| L1253 | `theorem` | `DPTheory.DesignAdaptive.shell_measurable` |
| L1273 | `theorem` | `DPTheory.DesignAdaptive.measurable_independent` |
| L1292 | `theorem` | `DPTheory.DesignAdaptive.refinement_measurable` |
| L1327 | `theorem` | `DPTheory.DesignAdaptive.jointRefinement_measurable` |
| L1356 | `theorem` | `DPTheory.DesignAdaptive.coarse_private` |
| L1379 | `theorem` | `DPTheory.DesignAdaptive.tail_budget` |
| L1388 | `def` | `DPTheory.DesignAdaptive.removed` |
| L1390 | `theorem` | `DPTheory.DesignAdaptive.agree_kept` |
| L1393 | `theorem` | `DPTheory.DesignAdaptive.energy_kept` |
| L1399 | `theorem` | `DPTheory.DesignAdaptive.energy_nonneg` |
| L1402 | `theorem` | `DPTheory.DesignAdaptive.retained` |
| L1410 | `theorem` | `DPTheory.DesignAdaptive.covariance_stability` |
| L1418 | `theorem` | `DPTheory.DesignAdaptive.far_gate` |
| L1428 | `def` | `DPTheory.DesignAdaptive.deletionCost` |
| L1431 | `theorem` | `DPTheory.DesignAdaptive.cross_kept` |
| L1448 | `theorem` | `DPTheory.DesignAdaptive.cross_identity` |
| L1460 | `theorem` | `DPTheory.DesignAdaptive.linear_soundness` |
| L1505 | `def` | `DPTheory.DesignAdaptive.variance` |
| L1507 | `theorem` | `DPTheory.DesignAdaptive.variance_lower` |
| L1524 | `theorem` | `DPTheory.DesignAdaptive.grid_exists` |
| L1538 | `theorem` | `DPTheory.DesignAdaptive.localization_tail` |
| L1604 | `def` | `DPTheory.DesignAdaptive.cosinePrior` |
| L1605 | `def` | `DPTheory.DesignAdaptive.cosineSlope` |
| L1607 | `theorem` | `DPTheory.DesignAdaptive.cosine_derivative` |
| L1616 | `theorem` | `DPTheory.DesignAdaptive.cosine_normalized` |
| L1634 | `theorem` | `DPTheory.DesignAdaptive.cosine_endpoints` |
| L1640 | `theorem` | `DPTheory.DesignAdaptive.cosine_stein` |
| L1656 | `theorem` | `DPTheory.DesignAdaptive.cosine_score_bound` |
| L1665 | `theorem` | `DPTheory.DesignAdaptive.cosine_stein_lower` |
| L1745 | `def` | `DPTheory.DesignAdaptive.diagonalScore` |
| L1748 | `theorem` | `DPTheory.DesignAdaptive.score_second_moment_bound` |
| L1757 | `theorem` | `DPTheory.DesignAdaptive.energy_subset` |
| L1762 | `theorem` | `DPTheory.DesignAdaptive.cross_change` |
| L1784 | `theorem` | `DPTheory.DesignAdaptive.linear_complete` |
| L1803 | `theorem` | `DPTheory.DesignAdaptive.cost_mono` |
| L1835 | `theorem` | `DPTheory.DesignAdaptive.empirical_shell_accuracy` |
| L1889 | `theorem` | `DPTheory.DesignAdaptive.scalar_energy` |
| L1897 | `theorem` | `DPTheory.DesignAdaptive.exact_fit_good` |
| L1919 | `theorem` | `DPTheory.DesignAdaptive.sign_design_accuracy` |
| L1957 | `theorem` | `DPTheory.DesignAdaptive.softplus_derivative` |
| L1966 | `theorem` | `DPTheory.DesignAdaptive.softplus_gradient` |
| L1969 | `theorem` | `DPTheory.DesignAdaptive.logistic_curvature` |
| L2035 | `theorem` | `DPTheory.DesignAdaptive.reassemble_measurable` |
| L2078 | `theorem` | `DPTheory.DesignAdaptive.bandEstimator_private` |
