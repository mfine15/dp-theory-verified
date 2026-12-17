# Kernel SpecAudit Ledger: `HeavyTailedMeanDP.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/HeavyTailedMeanDP.lean` |
| Module | `DPTheory.Papers.HeavyTailedMeanDP` |
| SHA-256 | `b51882132217e32e3c3ebb3f4d623680b5079d98bc62a4a9d356c5349a924a0f` |
| Line Count | 1,798 |
| Total Local Kernel Declarations | 201 |
| User-Visible Declarations | 137 (137 public, 0 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 0 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 46 / 46 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 6 |
| Negative-Control / Anti-Gaming Theorems | 3 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (47)

### `DPTheory.HeavyTailedMeanDP.V` (`abbrev`, L77)

```lean
abbrev DPTheory.HeavyTailedMeanDP.V :
ℕ → Type
:=
fun d => EuclideanSpace ℝ (Fin d)
```

### `DPTheory.HeavyTailedMeanDP.mahal` (`def`, L79)

```lean
def DPTheory.HeavyTailedMeanDP.mahal :
{d : ℕ} →
  (DPTheory.HeavyTailedMeanDP.V d ≃ₗ[ℝ] DPTheory.HeavyTailedMeanDP.V d) →
    DPTheory.HeavyTailedMeanDP.V d → DPTheory.HeavyTailedMeanDP.V d → ℝ
:=
fun {d} W x μ => ‖W (x - μ)‖
```

### `DPTheory.HeavyTailedMeanDP.directional` (`def`, L86)

```lean
def DPTheory.HeavyTailedMeanDP.directional :
{d : ℕ} →
  MeasureTheory.Measure (DPTheory.HeavyTailedMeanDP.V d) →
    (DPTheory.HeavyTailedMeanDP.V d → DPTheory.HeavyTailedMeanDP.V d) → ℝ → ℝ → Prop
:=
fun {d} P Z k C =>
  ∀ (v : DPTheory.HeavyTailedMeanDP.V d),
    ‖v‖ = 1 →
      MeasureTheory.Integrable (fun x => |inner ℝ (Z x) v| ^ k) P ∧
        ∫ (x : DPTheory.HeavyTailedMeanDP.V d), |inner ℝ (Z x) v| ^ k ∂P ≤ C ^ k
```

### `DPTheory.HeavyTailedMeanDP.knownScale` (`def`, L91)

```lean
def DPTheory.HeavyTailedMeanDP.knownScale :
{d : ℕ} →
  MeasureTheory.Measure (DPTheory.HeavyTailedMeanDP.V d) →
    DPTheory.HeavyTailedMeanDP.V d → ℝ → ℝ → Prop
:=
fun {d} P μ k σ =>
  MeasureTheory.IsProbabilityMeasure P ∧
    2 ≤ k ∧
      0 < σ ∧
        MeasureTheory.Integrable id P ∧
          ∫ (x : DPTheory.HeavyTailedMeanDP.V d), x ∂P = μ ∧
            DPTheory.HeavyTailedMeanDP.directional P (fun x => x - μ) k σ
```

### `DPTheory.HeavyTailedMeanDP.hypercontractive` (`def`, L95)

```lean
def DPTheory.HeavyTailedMeanDP.hypercontractive :
{d : ℕ} →
  MeasureTheory.Measure (DPTheory.HeavyTailedMeanDP.V d) →
    DPTheory.HeavyTailedMeanDP.V d →
      (DPTheory.HeavyTailedMeanDP.V d ≃ₗ[ℝ] DPTheory.HeavyTailedMeanDP.V d) → ℝ → ℝ → Prop
:=
fun {d} P μ W k C =>
  MeasureTheory.IsProbabilityMeasure P ∧
    2 ≤ k ∧
      1 ≤ C ∧
        MeasureTheory.Integrable id P ∧
          ∫ (x : DPTheory.HeavyTailedMeanDP.V d), x ∂P = μ ∧
            (∀ (v : DPTheory.HeavyTailedMeanDP.V d),
                MeasureTheory.Integrable (fun x => inner ℝ (W (x - μ)) v ^ 2) P ∧
                  ∫ (x : DPTheory.HeavyTailedMeanDP.V d), inner ℝ (W (x - μ)) v ^ 2 ∂P = ‖v‖ ^ 2) ∧
              DPTheory.HeavyTailedMeanDP.directional P (fun x => W (x - μ)) k C
```

### `DPTheory.HeavyTailedMeanDP.Atom` (`abbrev`, L104)

```lean
abbrev DPTheory.HeavyTailedMeanDP.Atom :
ℕ → Type
:=
fun d => Option (Fin d × Bool)
```

### `DPTheory.HeavyTailedMeanDP.mass` (`def`, L106)

```lean
def DPTheory.HeavyTailedMeanDP.mass :
{d : ℕ} → ℝ → DPTheory.HeavyTailedMeanDP.Atom d → ℝ
:=
fun {d} p x =>
  match x with
  | none => 1 - p
  | some val => p / (2 * ↑d)
```

### `DPTheory.HeavyTailedMeanDP.spike` (`def`, L110)

```lean
def DPTheory.HeavyTailedMeanDP.spike :
{d : ℕ} → ℝ → DPTheory.HeavyTailedMeanDP.Atom d → Fin d → ℝ
:=
fun {d} a x =>
  match (motive := DPTheory.HeavyTailedMeanDP.Atom d → Fin d → ℝ) x with
  | none => 0
  | some (i, b) => fun j => if i = j then if b = true then a else -a else 0
```

### `DPTheory.HeavyTailedMeanDP.proj` (`def`, L114)

```lean
def DPTheory.HeavyTailedMeanDP.proj :
{d : ℕ} → (Fin d → ℝ) → (Fin d → ℝ) → ℝ
:=
fun {d} v x => ∑ i, v i * x i
```

### `DPTheory.HeavyTailedMeanDP.iidMass` (`def`, L151)

```lean
def DPTheory.HeavyTailedMeanDP.iidMass :
{n d : ℕ} → ℝ → (Fin n → DPTheory.HeavyTailedMeanDP.Atom d) → ℝ
:=
fun {n d} p u => ∏ i, DPTheory.HeavyTailedMeanDP.mass p (u i)
```

### `DPTheory.HeavyTailedMeanDP.scatterFailure` (`def`, L160)

```lean
def DPTheory.HeavyTailedMeanDP.scatterFailure :
{n d : ℕ} → ((Fin n → Fin d → ℝ) → MeasureTheory.Measure ℝ) → ℝ → ℝ → ℝ → ℝ
:=
fun {n d} M p a L =>
  have s := p / (2 * ↑d) * 2 * a ^ 2;
  ∑ u,
    DPTheory.HeavyTailedMeanDP.iidMass p u *
      (1 - (M (DPTheory.HeavyTailedMeanDP.spike a ∘ u)).real (Set.Icc (s / L) (L * s)))
```

### `DPTheory.HeavyTailedMeanDP.pairSpike` (`def`, L228)

```lean
def DPTheory.HeavyTailedMeanDP.pairSpike :
ℝ → ℝ
:=
fun p => 2 * p * (1 - p) + p ^ 2 / 2
```

### `DPTheory.HeavyTailedMeanDP.clip` (`def`, L309)

```lean
def DPTheory.HeavyTailedMeanDP.clip :
{H : Type} → [inst : NormedAddCommGroup H] → [InnerProductSpace ℝ H] → ℝ → H → H
:=
fun {H} [NormedAddCommGroup H] [InnerProductSpace ℝ H] B x => if ‖x‖ ≤ B then x else (B / ‖x‖) • x
```

### `DPTheory.HeavyTailedMeanDP.score` (`def`, L411)

```lean
def DPTheory.HeavyTailedMeanDP.score :
{n : ℕ} →
  {H : Type} → [inst : NormedAddCommGroup H] → [InnerProductSpace ℝ H] → ℝ → (Fin n → H) → H → H
:=
fun {n} {H} [NormedAddCommGroup H] [InnerProductSpace ℝ H] B D x =>
  ∑ i, DPTheory.HeavyTailedMeanDP.clip B (x - D i)
```

### `DPTheory.HeavyTailedMeanDP.inliers` (`def`, L413)

```lean
def DPTheory.HeavyTailedMeanDP.inliers :
{n : ℕ} → {H : Type} → [NormedAddCommGroup H] → ℝ → (Fin n → H) → H → Finset (Fin n)
:=
fun {n} {H} [NormedAddCommGroup H] B D x => {i | ‖x - D i‖ ≤ B / 2}
```

### `DPTheory.HeavyTailedMeanDP.block` (`def`, L492)

```lean
def DPTheory.HeavyTailedMeanDP.block :
{b m : ℕ} → {X : Type} → (Fin (b * m) → X) → Fin b → Fin m → X
:=
fun {b m} {X} D j i => D (finProdFinEquiv (j, i))
```

### `DPTheory.HeavyTailedMeanDP.chooseBlock` (`def`, L495)

```lean
def DPTheory.HeavyTailedMeanDP.chooseBlock :
{b m : ℕ} →
  {X Y : Type} →
    [inst : MeasurableSpace Y] → ((Fin m → X) → Y) → (Fin (b * m) → X) → MeasureTheory.Measure Y
:=
fun {b m} {X Y} [MeasurableSpace Y] q D =>
  (↑b)⁻¹ • ∑ j, MeasureTheory.Measure.dirac (q (DPTheory.HeavyTailedMeanDP.block D j))
```

### `DPTheory.HeavyTailedMeanDP.avg` (`def`, L544)

```lean
def DPTheory.HeavyTailedMeanDP.avg :
{m : ℕ} → {H : Type} → [inst : NormedAddCommGroup H] → [NormedSpace ℝ H] → (Fin m → H) → H
:=
fun {m} {H} [NormedAddCommGroup H] [NormedSpace ℝ H] D => (↑m)⁻¹ • ∑ i, D i
```

### `DPTheory.HeavyTailedMeanDP.samples` (`def`, L560)

```lean
def DPTheory.HeavyTailedMeanDP.samples :
{d : ℕ} →
  MeasureTheory.Measure (DPTheory.HeavyTailedMeanDP.V d) →
    (n : ℕ) → MeasureTheory.Measure (Fin n → DPTheory.HeavyTailedMeanDP.V d)
:=
fun {d} P n => MeasureTheory.Measure.pi fun x => P
```

### `DPTheory.HeavyTailedMeanDP.weight` (`def`, L670)

```lean
def DPTheory.HeavyTailedMeanDP.weight :
ℝ → ℝ → ℝ
:=
fun B r => min 1 (max 0 ((B / 2 - r) / (B / 4)))
```

### `DPTheory.HeavyTailedMeanDP.pin` (`def`, L672)

```lean
def DPTheory.HeavyTailedMeanDP.pin :
{n : ℕ} → (Fin n → ℝ) → ℝ → ℝ → ℝ
:=
fun {n} D B x => (∑ i, DPTheory.HeavyTailedMeanDP.weight B ‖x - D i‖) / ↑n
```

### `DPTheory.HeavyTailedMeanDP.margin` (`def`, L674)

```lean
def DPTheory.HeavyTailedMeanDP.margin :
{n : ℕ} → (Fin n → ℝ) → ℝ → ℝ → ℝ
:=
fun {n} D B x =>
  if
      n < 64 ∨
        B / 200 < ‖DPTheory.HeavyTailedMeanDP.score B D x‖ ∨
          DPTheory.HeavyTailedMeanDP.pin D B x ≤ 1 / 2 then
    0
  else ↑n / 34 * (DPTheory.HeavyTailedMeanDP.pin D B x - 1 / 2)
```

### `DPTheory.HeavyTailedMeanDP.huberGD` (`def`, L708)

```lean
def DPTheory.HeavyTailedMeanDP.huberGD :
{n : ℕ} → (Fin n → ℝ) → ℝ → ℝ
:=
fun {n} D B =>
  have median := ((List.ofFn D).mergeSort fun a b => decide (a ≤ b))[n / 2]?.getD 0;
  have T := ⌈16 / 3 + 5 * Real.log (200 * ↑n)⌉₊;
  (fun x => x - DPTheory.HeavyTailedMeanDP.score B D x / (2 * ↑n))^[T] median
```

### `DPTheory.HeavyTailedMeanDP.pass` (`def`, L713)

```lean
def DPTheory.HeavyTailedMeanDP.pass :
ℝ → ℝ → ℝ → ℝ
:=
fun ε δ γ =>
  have z := ε / 2 * (2 - γ) + Real.log (4 / δ);
  if γ = 0 then 0 else if 0 ≤ z then Real.exp (-z) / 2 else 1 - Real.exp z / 2
```

### `DPTheory.HeavyTailedMeanDP.Output` (`abbrev`, L744)

```lean
abbrev DPTheory.HeavyTailedMeanDP.Output :
Type
:=
Unit ⊕ ℝ
```

### `DPTheory.HeavyTailedMeanDP.testRelease` (`def`, L746)

```lean
def DPTheory.HeavyTailedMeanDP.testRelease :
ℝ → MeasureTheory.Measure ℝ → MeasureTheory.Measure DPTheory.HeavyTailedMeanDP.Output
:=
fun p ν =>
  ENNReal.ofReal (1 - p) • MeasureTheory.Measure.dirac (Sum.inl ()) +
    ENNReal.ofReal p • MeasureTheory.Measure.map Sum.inr ν
```

### `DPTheory.HeavyTailedMeanDP.huberPTR` (`def`, L776)

```lean
def DPTheory.HeavyTailedMeanDP.huberPTR :
{n : ℕ} → ℝ → ℝ → ℝ → (Fin n → ℝ) → MeasureTheory.Measure DPTheory.HeavyTailedMeanDP.Output
:=
fun {n} B ε δ D =>
  have x := DPTheory.HeavyTailedMeanDP.huberGD D B;
  have τ := 8.1 * B / ↑n / min (ε / 2 / (5 * √(Real.log (4 / δ)))) (√(ε / 2) / 2);
  DPTheory.HeavyTailedMeanDP.testRelease
    (DPTheory.HeavyTailedMeanDP.pass ε δ (DPTheory.HeavyTailedMeanDP.margin D B x))
    (ProbabilityTheory.gaussianReal x (τ ^ 2).toNNReal)
```

### `DPTheory.HeavyTailedMeanDP.step` (`def`, L806)

```lean
def DPTheory.HeavyTailedMeanDP.step :
{n : ℕ} → ℝ → ℝ → (Fin n → ℝ) → ℝ
:=
fun {n} B c D => c - DPTheory.HeavyTailedMeanDP.score B D c / (2 * ↑n)
```

### `DPTheory.HeavyTailedMeanDP.normalizedMoment` (`def`, L918)

```lean
def DPTheory.HeavyTailedMeanDP.normalizedMoment :
ℝ → ℝ → ℝ → ℝ
:=
fun p a k =>
  ∑ i,
    DPTheory.HeavyTailedMeanDP.mass p i *
      |DPTheory.HeavyTailedMeanDP.spike a i 0 / a * p ^ (-1 / 2)| ^ k
```

### `DPTheory.HeavyTailedMeanDP.hardMass` (`def`, L932)

```lean
def DPTheory.HeavyTailedMeanDP.hardMass :
ℝ → ℝ → ℝ
:=
fun C k => (C / 2) ^ (-(2 * k / (k - 2)))
```

### `DPTheory.HeavyTailedMeanDP.coreRows` (`def`, L975)

```lean
def DPTheory.HeavyTailedMeanDP.coreRows :
{n : ℕ} → ℝ → (Fin n → ℝ) → ℝ → Finset (Fin n)
:=
fun {n} B D a => {i | ‖a - D i‖ ≤ B / 8}
```

### `DPTheory.HeavyTailedMeanDP.scanCenter` (`def`, L978)

```lean
def DPTheory.HeavyTailedMeanDP.scanCenter :
{n : ℕ} → ℝ → (Fin n → ℝ) → List (Fin n) → ℝ
:=
fun {n} B D l =>
  List.foldr
    (fun i a =>
      if
          (DPTheory.HeavyTailedMeanDP.coreRows B D a).card ≤
            (DPTheory.HeavyTailedMeanDP.coreRows B D (D i + B / 8)).card then
        D i + B / 8
      else a)
    0 l
```

### `DPTheory.HeavyTailedMeanDP.seedCenter` (`def`, L983)

```lean
def DPTheory.HeavyTailedMeanDP.seedCenter :
{n : ℕ} → ℝ → (Fin n → ℝ) → ℝ
:=
fun {n} B D => DPTheory.HeavyTailedMeanDP.scanCenter B D (List.finRange n)
```

### `DPTheory.HeavyTailedMeanDP.occupancy` (`def`, L1017)

```lean
def DPTheory.HeavyTailedMeanDP.occupancy :
{n : ℕ} → ℝ → (Fin n → ℝ) → ℝ
:=
fun {n} B D =>
  ↑(DPTheory.HeavyTailedMeanDP.coreRows B D (DPTheory.HeavyTailedMeanDP.seedCenter B D)).card
```

### `DPTheory.HeavyTailedMeanDP.ptrMargin` (`def`, L1038)

```lean
def DPTheory.HeavyTailedMeanDP.ptrMargin :
{n : ℕ} → ℝ → (Fin n → ℝ) → ℝ
:=
fun {n} B D => if n < 64 then 0 else max (DPTheory.HeavyTailedMeanDP.occupancy B D - 7 * ↑n / 8) 0
```

### `DPTheory.HeavyTailedMeanDP.fullStep` (`def`, L1074)

```lean
def DPTheory.HeavyTailedMeanDP.fullStep :
{n : ℕ} → ℝ → (Fin n → ℝ) → ℝ → ℝ
:=
fun {n} B D x => x - DPTheory.HeavyTailedMeanDP.score B D x / ↑n
```

### `DPTheory.HeavyTailedMeanDP.finiteHuber` (`def`, L1077)

```lean
def DPTheory.HeavyTailedMeanDP.finiteHuber :
{n : ℕ} → ℝ → (Fin n → ℝ) → ℝ
:=
fun {n} B D =>
  (DPTheory.HeavyTailedMeanDP.fullStep B D)^[Nat.clog 2 (200 * n)]
    (DPTheory.HeavyTailedMeanDP.seedCenter B D)
```

### `DPTheory.HeavyTailedMeanDP.ptrOdds` (`def`, L1182)

```lean
def DPTheory.HeavyTailedMeanDP.ptrOdds :
ℝ → ℝ → ℝ → ℝ
:=
fun t δ g => δ * Real.exp (t * (g - 1))
```

### `DPTheory.HeavyTailedMeanDP.ptrPass` (`def`, L1185)

```lean
def DPTheory.HeavyTailedMeanDP.ptrPass :
ℝ → ℝ → ℝ → ℝ
:=
fun t δ g =>
  if 0 < g then
    DPTheory.HeavyTailedMeanDP.ptrOdds t δ g / (1 + DPTheory.HeavyTailedMeanDP.ptrOdds t δ g)
  else 0
```

### `DPTheory.HeavyTailedMeanDP.ptrVar` (`def`, L1250)

```lean
def DPTheory.HeavyTailedMeanDP.ptrVar :
ℕ → ℝ → ℝ → NNReal
:=
fun n B ρ => ((8.02 * B / ↑n) ^ 2 / (2 * ρ)).toNNReal
```

### `DPTheory.HeavyTailedMeanDP.huberPTR_all_n` (`def`, L1253)

```lean
def DPTheory.HeavyTailedMeanDP.huberPTR_all_n :
{n : ℕ} → ℝ → ℝ → ℝ → ℝ → (Fin n → ℝ) → MeasureTheory.Measure DPTheory.HeavyTailedMeanDP.Output
:=
fun {n} B t ρ δ D =>
  DPTheory.HeavyTailedMeanDP.testRelease
    (DPTheory.HeavyTailedMeanDP.ptrPass t δ (DPTheory.HeavyTailedMeanDP.ptrMargin B D))
    (ProbabilityTheory.gaussianReal (DPTheory.HeavyTailedMeanDP.finiteHuber B D)
      (DPTheory.HeavyTailedMeanDP.ptrVar n B ρ))
```

### `DPTheory.HeavyTailedMeanDP.ptrEpsilon` (`def`, L1256)

```lean
def DPTheory.HeavyTailedMeanDP.ptrEpsilon :
ℝ → ℝ → ℝ → ℝ
:=
fun t ρ δ => t + (ρ + 2 * √(ρ * Real.log (1 / δ)))
```

### `DPTheory.HeavyTailedMeanDP.ptrRho` (`def`, L1319)

```lean
def DPTheory.HeavyTailedMeanDP.ptrRho :
ℝ → ℝ → ℝ
:=
fun ε δ => min (ε / 4) ((ε / 8) ^ 2 / Real.log (1 / δ))
```

### `DPTheory.HeavyTailedMeanDP.sampleEnergy` (`def`, L1336)

```lean
def DPTheory.HeavyTailedMeanDP.sampleEnergy :
{n : ℕ} → ℝ → (Fin n → ℝ) → ℝ
:=
fun {n} μ D => (∑ i, (μ - D i)) ^ 2 + ∑ i, (μ - D i) ^ 2
```

### `DPTheory.HeavyTailedMeanDP.iidReal` (`def`, L1339)

```lean
def DPTheory.HeavyTailedMeanDP.iidReal :
MeasureTheory.Measure ℝ → (n : ℕ) → MeasureTheory.Measure (Fin n → ℝ)
:=
fun P n => MeasureTheory.Measure.pi fun x => P
```

### `DPTheory.HeavyTailedMeanDP.accurateValues` (`def`, L1466)

```lean
def DPTheory.HeavyTailedMeanDP.accurateValues :
ℝ → ℝ → Set DPTheory.HeavyTailedMeanDP.Output
:=
fun μ r => Sum.inr '' {x | ‖x - μ‖ ≤ 2 * r}
```

### `DPTheory.HeavyTailedMeanDP.iidOutput` (`def`, L1507)

```lean
def DPTheory.HeavyTailedMeanDP.iidOutput :
{n : ℕ} →
  MeasureTheory.Measure ℝ →
    ((Fin n → ℝ) → MeasureTheory.Measure DPTheory.HeavyTailedMeanDP.Output) →
      Set DPTheory.HeavyTailedMeanDP.Output → ENNReal
:=
fun {n} P M s => ∫⁻ (D : Fin n → ℝ), (M D) s ∂DPTheory.HeavyTailedMeanDP.iidReal P n
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (81)

### `DPTheory.HeavyTailedMeanDP.mahal_affine` (`theorem`, L82)

```lean
theorem DPTheory.HeavyTailedMeanDP.mahal_affine :
∀ {d : ℕ} (W A : DPTheory.HeavyTailedMeanDP.V d ≃ₗ[ℝ] DPTheory.HeavyTailedMeanDP.V d)
  (b x μ : DPTheory.HeavyTailedMeanDP.V d),
  DPTheory.HeavyTailedMeanDP.mahal (A.symm ≪≫ₗ W) (A x + b) (A μ + b) =
    DPTheory.HeavyTailedMeanDP.mahal W x μ
```

### `DPTheory.HeavyTailedMeanDP.mass_probability` (`theorem`, L116)

```lean
theorem DPTheory.HeavyTailedMeanDP.mass_probability :
∀ {d : ℕ} [NeZero d] {p : ℝ},
  0 ≤ p →
    p ≤ 1 →
      (∀ (i : DPTheory.HeavyTailedMeanDP.Atom d), 0 ≤ DPTheory.HeavyTailedMeanDP.mass p i) ∧
        ∑ i, DPTheory.HeavyTailedMeanDP.mass p i = 1
```

### `DPTheory.HeavyTailedMeanDP.spike_centered` (`theorem`, L128)

```lean
theorem DPTheory.HeavyTailedMeanDP.spike_centered :
∀ {d : ℕ} (p a : ℝ) (v : Fin d → ℝ),
  ∑ i,
      DPTheory.HeavyTailedMeanDP.mass p i *
        DPTheory.HeavyTailedMeanDP.proj v (DPTheory.HeavyTailedMeanDP.spike a i) =
    0
```

### `DPTheory.HeavyTailedMeanDP.spike_covariance` (`theorem`, L132)

```lean
theorem DPTheory.HeavyTailedMeanDP.spike_covariance :
∀ {d : ℕ} (p a : ℝ) (v : Fin d → ℝ),
  ∑ i,
      DPTheory.HeavyTailedMeanDP.mass p i *
        DPTheory.HeavyTailedMeanDP.proj v (DPTheory.HeavyTailedMeanDP.spike a i) ^ 2 =
    p / (2 * ↑d) * 2 * a ^ 2 * ∑ j, v j ^ 2
```

### `DPTheory.HeavyTailedMeanDP.spike_posDef` (`theorem`, L141)

```lean
theorem DPTheory.HeavyTailedMeanDP.spike_posDef :
∀ {d : ℕ} [NeZero d] {p a : ℝ},
  0 < p →
    0 < a →
      ∀ {v : Fin d → ℝ},
        v ≠ 0 →
          0 <
            ∑ i,
              DPTheory.HeavyTailedMeanDP.mass p i *
                DPTheory.HeavyTailedMeanDP.proj v (DPTheory.HeavyTailedMeanDP.spike a i) ^ 2
```

### `DPTheory.HeavyTailedMeanDP.iid_probability` (`theorem`, L154)

```lean
theorem DPTheory.HeavyTailedMeanDP.iid_probability :
∀ {n d : ℕ} [NeZero d] {p : ℝ}, 0 ≤ p → p ≤ 1 → ∑ u, DPTheory.HeavyTailedMeanDP.iidMass p u = 1
```

### `DPTheory.HeavyTailedMeanDP.common_atom` (`theorem`, L166)

```lean
theorem DPTheory.HeavyTailedMeanDP.common_atom :
∀ {n d : ℕ} (M : (Fin n → Fin d → ℝ) → MeasureTheory.Measure ℝ),
  (∀ (x : Fin n → Fin d → ℝ), MeasureTheory.IsProbabilityMeasure (M x)) →
    ∀ {p : ℝ},
      0 ≤ p →
        p ≤ 1 →
          ∀ (a L : ℝ),
            have s := p / (2 * ↑d) * 2 * a ^ 2;
            (1 - p) ^ n * (1 - (M 0).real (Set.Icc (s / L) (L * s))) ≤
              DPTheory.HeavyTailedMeanDP.scatterFailure M p a L
```

### `DPTheory.HeavyTailedMeanDP.scatter_two_point` (`theorem`, L184)

```lean
theorem DPTheory.HeavyTailedMeanDP.scatter_two_point :
∀ {n d : ℕ} [NeZero d] (M : (Fin n → Fin d → ℝ) → MeasureTheory.Measure ℝ),
  (∀ (x : Fin n → Fin d → ℝ), MeasureTheory.IsProbabilityMeasure (M x)) →
    ∀ {p L : ℝ},
      0 < p →
        p ≤ 1 →
          ↑n * p ≤ 1 / 10 →
            1 ≤ L →
              9 / 20 ≤ DPTheory.HeavyTailedMeanDP.scatterFailure M p 1 L ∨
                9 / 20 ≤ DPTheory.HeavyTailedMeanDP.scatterFailure M p (2 * L) L
```

### `DPTheory.HeavyTailedMeanDP.scatter_k2` (`theorem`, L214)

```lean
theorem DPTheory.HeavyTailedMeanDP.scatter_k2 :
∀ {n d : ℕ} [NeZero d] (M : (Fin n → Fin d → ℝ) → MeasureTheory.Measure ℝ),
  (∀ (x : Fin n → Fin d → ℝ), MeasureTheory.IsProbabilityMeasure (M x)) →
    ∀ {L : ℝ},
      1 ≤ L →
        ∃ p a, 0 < p ∧ p ≤ 1 ∧ 0 < a ∧ 1 / 4 < DPTheory.HeavyTailedMeanDP.scatterFailure M p a L
```

### `DPTheory.HeavyTailedMeanDP.collapse_bound` (`theorem`, L230)

```lean
theorem DPTheory.HeavyTailedMeanDP.collapse_bound :
∀ {r p η s : ℝ},
  2 < r →
    0 < p →
      p * r ≤ 1 / 2 →
        s ≤ (1 - p) ^ 2 * η ^ 2 + DPTheory.HeavyTailedMeanDP.pairSpike p * r * s →
          0 < 1 - DPTheory.HeavyTailedMeanDP.pairSpike p * r ∧
            s ≤ (1 - p) ^ 2 * η ^ 2 / (1 - DPTheory.HeavyTailedMeanDP.pairSpike p * r)
```

### `DPTheory.HeavyTailedMeanDP.score_edge` (`theorem`, L238)

```lean
theorem DPTheory.HeavyTailedMeanDP.score_edge :
have r := 201 / 100;
have p := 45 / 100 / r;
2 < r ∧ p ≤ 1 / (2 * r) ∧ 1 / 4 < 1 - DPTheory.HeavyTailedMeanDP.pairSpike p * r
```

### `DPTheory.HeavyTailedMeanDP.finite_packing` (`theorem`, L250)

```lean
theorem DPTheory.HeavyTailedMeanDP.finite_packing :
∀ {n : ℕ} {X Y : Type} [inst : DecidableEq X] [inst_1 : MeasurableSpace Y]
  {M : (Fin n → X) → MeasureTheory.Measure Y} {ε : ℝ} {ι : Type} [inst_2 : Fintype ι],
  DPTheory.ProbApproxDP M DPTheory.HammingAdj ε 0 →
    ∀ (D : Fin n → X) (E : ι → Set Y),
      (∀ (i : ι), MeasurableSet (E i)) →
        (Pairwise fun i j => Disjoint (E i) (E j)) →
          (∀ (i : ι), ∃ x, ENNReal.ofReal (3 / 4) ≤ (M x) (E i)) →
            ↑(Fintype.card ι) * (3 / 4) ≤ Real.exp (↑n * ε)
```

### `DPTheory.HeavyTailedMeanDP.no_infinite_packing` (`theorem`, L266)

```lean
theorem DPTheory.HeavyTailedMeanDP.no_infinite_packing :
∀ {n : ℕ} {X Y : Type} [inst : DecidableEq X] [inst_1 : MeasurableSpace Y]
  {M : (Fin n → X) → MeasureTheory.Measure Y} {ε : ℝ},
  DPTheory.ProbApproxDP M DPTheory.HammingAdj ε 0 →
    ∀ (D : Fin n → X) (E : ℕ → Set Y),
      (∀ (i : ℕ), MeasurableSet (E i)) →
        (Pairwise fun i j => Disjoint (E i) (E j)) →
          ∃ i, ∀ (x : Fin n → X), (M x) (E i) < ENNReal.ofReal (3 / 4)
```

### `DPTheory.HeavyTailedMeanDP.pure_range_barrier` (`theorem`, L279)

```lean
theorem DPTheory.HeavyTailedMeanDP.pure_range_barrier :
∀ {n : ℕ} {M : (Fin n → ℝ) → MeasureTheory.Measure ℝ} {ε α : ℝ},
  DPTheory.ProbApproxDP M DPTheory.HammingAdj ε 0 →
    0 < α → ∃ μ, ∀ (x : Fin n → ℝ), (M x) (Set.Icc (μ - α) (μ + α)) < ENNReal.ofReal (3 / 4)
```

### `DPTheory.HeavyTailedMeanDP.pure_scale_barrier` (`theorem`, L292)

```lean
theorem DPTheory.HeavyTailedMeanDP.pure_scale_barrier :
∀ {n : ℕ} {M : (Fin n → ℝ) → MeasureTheory.Measure ℝ} {ε : ℝ},
  DPTheory.ProbApproxDP M DPTheory.HammingAdj ε 0 →
    ∃ σ, 0 < σ ∧ ∀ (x : Fin n → ℝ), (M x) (Set.Icc (2 * σ - σ) (2 * σ + σ)) < ENNReal.ofReal (3 / 4)
```

### `DPTheory.HeavyTailedMeanDP.clip_norm` (`theorem`, L311)

```lean
theorem DPTheory.HeavyTailedMeanDP.clip_norm :
∀ {H : Type} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H] {B : ℝ},
  0 ≤ B → ∀ (x : H), ‖DPTheory.HeavyTailedMeanDP.clip B x‖ ≤ B
```

### `DPTheory.HeavyTailedMeanDP.clipping_residual` (`theorem`, L319)

```lean
theorem DPTheory.HeavyTailedMeanDP.clipping_residual :
∀ {H : Type} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H] {B : ℝ},
  0 < B →
    ∀ {k : ℝ}, 1 ≤ k → ∀ (x : H), ‖x - DPTheory.HeavyTailedMeanDP.clip B x‖ ≤ ‖x‖ ^ k / B ^ (k - 1)
```

### `DPTheory.HeavyTailedMeanDP.clip_support` (`theorem`, L338)

```lean
theorem DPTheory.HeavyTailedMeanDP.clip_support :
∀ {H : Type} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H] {B : ℝ},
  0 ≤ B →
    ∀ (x z : H),
      ‖z‖ ≤ B →
        0 ≤
          inner ℝ (x - DPTheory.HeavyTailedMeanDP.clip B x)
            (DPTheory.HeavyTailedMeanDP.clip B x - z)
```

### `DPTheory.HeavyTailedMeanDP.clip_firm` (`theorem`, L351)

```lean
theorem DPTheory.HeavyTailedMeanDP.clip_firm :
∀ {H : Type} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H] {B : ℝ},
  0 ≤ B →
    ∀ (x y : H),
      ‖DPTheory.HeavyTailedMeanDP.clip B x - DPTheory.HeavyTailedMeanDP.clip B y‖ ^ 2 ≤
        inner ℝ (DPTheory.HeavyTailedMeanDP.clip B x - DPTheory.HeavyTailedMeanDP.clip B y) (x - y)
```

### `DPTheory.HeavyTailedMeanDP.clip_lipschitz` (`theorem`, L360)

```lean
theorem DPTheory.HeavyTailedMeanDP.clip_lipschitz :
∀ {H : Type} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H] {B : ℝ},
  0 ≤ B →
    ∀ (x y : H),
      ‖DPTheory.HeavyTailedMeanDP.clip B x - DPTheory.HeavyTailedMeanDP.clip B y‖ ≤ ‖x - y‖
```

### `DPTheory.HeavyTailedMeanDP.clipping_bias` (`theorem`, L365)

```lean
theorem DPTheory.HeavyTailedMeanDP.clipping_bias :
∀ {d : ℕ} {B : ℝ} (P : MeasureTheory.Measure (DPTheory.HeavyTailedMeanDP.V d))
  [MeasureTheory.IsProbabilityMeasure P],
  0 < B →
    ∀ {k : ℝ},
      1 ≤ k →
        MeasureTheory.Integrable id P →
          MeasureTheory.Integrable (fun x => ‖x‖ ^ k) P →
            ‖∫ (x : DPTheory.HeavyTailedMeanDP.V d), x ∂P -
                  ∫ (x : DPTheory.HeavyTailedMeanDP.V d), DPTheory.HeavyTailedMeanDP.clip B x ∂P‖ ≤
              (∫ (x : DPTheory.HeavyTailedMeanDP.V d), ‖x‖ ^ k ∂P) / B ^ (k - 1)
```

### `DPTheory.HeavyTailedMeanDP.clip_inlier` (`theorem`, L381)

```lean
theorem DPTheory.HeavyTailedMeanDP.clip_inlier :
∀ {H : Type} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H] {B : ℝ},
  0 < B →
    ∀ (x y : H),
      ‖x‖ ≤ B / 2 →
        min ‖y - x‖ (B / 2) * ‖y - x‖ ≤
          inner ℝ (DPTheory.HeavyTailedMeanDP.clip B y - DPTheory.HeavyTailedMeanDP.clip B x)
            (y - x)
```

### `DPTheory.HeavyTailedMeanDP.score_growth` (`theorem`, L415)

```lean
theorem DPTheory.HeavyTailedMeanDP.score_growth :
∀ {n : ℕ} {H : Type} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H] {B : ℝ},
  0 < B →
    ∀ (D : Fin n → H) (x y : H),
      ↑(DPTheory.HeavyTailedMeanDP.inliers B D x).card * min ‖y - x‖ (B / 2) ≤
        ‖DPTheory.HeavyTailedMeanDP.score B D y - DPTheory.HeavyTailedMeanDP.score B D x‖
```

### `DPTheory.HeavyTailedMeanDP.replace_sum` (`theorem`, L433)

```lean
theorem DPTheory.HeavyTailedMeanDP.replace_sum :
∀ {n : ℕ} {H : Type} [inst : NormedAddCommGroup H] [inst_1 : DecidableEq H] {D D' : Fin n → H},
  DPTheory.HammingAdj D D' →
    ∀ (f : H → H) {r : ℝ},
      0 ≤ r → (∀ (a b : H), ‖f a - f b‖ ≤ r) → ‖∑ i, f (D i) - ∑ i, f (D' i)‖ ≤ r
```

### `DPTheory.HeavyTailedMeanDP.certified_stability` (`theorem`, L447)

```lean
theorem DPTheory.HeavyTailedMeanDP.certified_stability :
∀ {n : ℕ} {H : Type} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H] {B : ℝ}
  [inst_2 : DecidableEq H] {D D' : Fin n → H},
  DPTheory.HammingAdj D D' →
    0 < B →
      64 ≤ n →
        ∀ {x y : H},
          n ≤ 2 * (DPTheory.HeavyTailedMeanDP.inliers B D x).card →
            ‖DPTheory.HeavyTailedMeanDP.score B D x‖ ≤ B / 200 →
              ‖DPTheory.HeavyTailedMeanDP.score B D' y‖ ≤ B / 200 → ‖y - x‖ ≤ 8.02 * B / ↑n
```

### `DPTheory.HeavyTailedMeanDP.root_error` (`theorem`, L471)

```lean
theorem DPTheory.HeavyTailedMeanDP.root_error :
∀ {n : ℕ} {H : Type} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H] {B : ℝ},
  0 < B →
    0 < n →
      ∀ (D : Fin n → H) (x y : H),
        n ≤ 2 * (DPTheory.HeavyTailedMeanDP.inliers B D x).card →
          ‖DPTheory.HeavyTailedMeanDP.score B D x‖ ≤ B / 200 →
            DPTheory.HeavyTailedMeanDP.score B D y = 0 → ‖y - x‖ ≤ B / (100 * ↑n)
```

### `DPTheory.HeavyTailedMeanDP.chooseBlock_apply` (`theorem`, L498)

```lean
theorem DPTheory.HeavyTailedMeanDP.chooseBlock_apply :
∀ {b m : ℕ} {X Y : Type} [inst : MeasurableSpace Y] (q : (Fin m → X) → Y) (D : Fin (b * m) → X)
  {s : Set Y},
  MeasurableSet s →
    (DPTheory.HeavyTailedMeanDP.chooseBlock q D) s =
      (↑b)⁻¹ * ∑ j, s.indicator 1 (q (DPTheory.HeavyTailedMeanDP.block D j))
```

### `DPTheory.HeavyTailedMeanDP.block_adj` (`theorem`, L503)

```lean
theorem DPTheory.HeavyTailedMeanDP.block_adj :
∀ {b m : ℕ} {X : Type} [inst : DecidableEq X] {D D' : Fin (b * m) → X},
  DPTheory.HammingAdj D D' →
    DPTheory.HammingAdj (DPTheory.HeavyTailedMeanDP.block D) (DPTheory.HeavyTailedMeanDP.block D')
```

### `DPTheory.HeavyTailedMeanDP.chooseBlock_private` (`theorem`, L515)

```lean
theorem DPTheory.HeavyTailedMeanDP.chooseBlock_private :
∀ {b m : ℕ} {X Y : Type} [inst : MeasurableSpace Y] [inst_1 : DecidableEq X] (q : (Fin m → X) → Y),
  0 < b →
    DPTheory.ProbApproxDP (DPTheory.HeavyTailedMeanDP.chooseBlock q) DPTheory.HammingAdj 0 (↑b)⁻¹
```

### `DPTheory.HeavyTailedMeanDP.avg_affine` (`theorem`, L546)

```lean
theorem DPTheory.HeavyTailedMeanDP.avg_affine :
∀ {m : ℕ} {H : Type} [inst : NormedAddCommGroup H] [inst_1 : NormedSpace ℝ H],
  0 < m →
    ∀ (A : H ≃ₗ[ℝ] H) (t : H) (D : Fin m → H),
      (DPTheory.HeavyTailedMeanDP.avg fun i => A (D i) + t) =
        A (DPTheory.HeavyTailedMeanDP.avg D) + t
```

### `DPTheory.HeavyTailedMeanDP.block_affine` (`theorem`, L550)

```lean
theorem DPTheory.HeavyTailedMeanDP.block_affine :
∀ {b m : ℕ} {H : Type} [inst : NormedAddCommGroup H] [inst_1 : NormedSpace ℝ H],
  0 < m →
    ∀ (A : H ≃ₗ[ℝ] H) (t : H) (D : Fin (b * m) → H) (j : Fin b),
      DPTheory.HeavyTailedMeanDP.avg (DPTheory.HeavyTailedMeanDP.block (fun i => A (D i) + t) j) =
        A (DPTheory.HeavyTailedMeanDP.avg (DPTheory.HeavyTailedMeanDP.block D j)) + t
```

### `DPTheory.HeavyTailedMeanDP.instIsProbabilityMeasureForallFinVSamples` (`theorem`, L562)

```lean
theorem DPTheory.HeavyTailedMeanDP.instIsProbabilityMeasureForallFinVSamples :
∀ {d : ℕ} {P : MeasureTheory.Measure (DPTheory.HeavyTailedMeanDP.V d)}
  [MeasureTheory.IsProbabilityMeasure P] (n : ℕ),
  MeasureTheory.IsProbabilityMeasure (DPTheory.HeavyTailedMeanDP.samples P n)
```

### `DPTheory.HeavyTailedMeanDP.block_moment` (`theorem`, L566)

```lean
theorem DPTheory.HeavyTailedMeanDP.block_moment :
∀ {d b m : ℕ} {P : MeasureTheory.Measure (DPTheory.HeavyTailedMeanDP.V d)}
  [MeasureTheory.IsProbabilityMeasure P] (j : Fin b) (f : DPTheory.HeavyTailedMeanDP.V d → ℝ),
  MeasureTheory.MemLp f 2 P →
    ∫ (x : DPTheory.HeavyTailedMeanDP.V d), f x ∂P = 0 →
      have S := fun D => ∑ i, f (DPTheory.HeavyTailedMeanDP.block D j i);
      MeasureTheory.Integrable (fun D => S D ^ 2) (DPTheory.HeavyTailedMeanDP.samples P (b * m)) ∧
        ∫ (D : Fin (b * m) → DPTheory.HeavyTailedMeanDP.V d),
            S D ^ 2 ∂DPTheory.HeavyTailedMeanDP.samples P (b * m) =
          ↑m * ∫ (x : DPTheory.HeavyTailedMeanDP.V d), f x ^ 2 ∂P
```

### `DPTheory.HeavyTailedMeanDP.block_mahal_tail` (`theorem`, L604)

```lean
theorem DPTheory.HeavyTailedMeanDP.block_mahal_tail :
∀ {d b m : ℕ} {P : MeasureTheory.Measure (DPTheory.HeavyTailedMeanDP.V d)}
  [MeasureTheory.IsProbabilityMeasure P] {μ : DPTheory.HeavyTailedMeanDP.V d}
  {W : DPTheory.HeavyTailedMeanDP.V d ≃ₗ[ℝ] DPTheory.HeavyTailedMeanDP.V d} {k C α : ℝ},
  DPTheory.HeavyTailedMeanDP.hypercontractive P μ W k C →
    0 < m →
      0 < α →
        ∀ (j : Fin b),
          (DPTheory.HeavyTailedMeanDP.samples P (b * m)).real
              {D |
                α ≤
                  DPTheory.HeavyTailedMeanDP.mahal W
                    (DPTheory.HeavyTailedMeanDP.avg (DPTheory.HeavyTailedMeanDP.block D j)) μ} ≤
            ↑d / (↑m * α ^ 2)
```

### `DPTheory.HeavyTailedMeanDP.block_estimation` (`theorem`, L656)

```lean
theorem DPTheory.HeavyTailedMeanDP.block_estimation :
∀ {d b m : ℕ} {P : MeasureTheory.Measure (DPTheory.HeavyTailedMeanDP.V d)}
  {μ : DPTheory.HeavyTailedMeanDP.V d}
  {W : DPTheory.HeavyTailedMeanDP.V d ≃ₗ[ℝ] DPTheory.HeavyTailedMeanDP.V d} {k C α : ℝ},
  DPTheory.HeavyTailedMeanDP.hypercontractive P μ W k C →
    0 < b →
      0 < m →
        0 < α →
          DPTheory.ProbApproxDP
              (DPTheory.HeavyTailedMeanDP.chooseBlock DPTheory.HeavyTailedMeanDP.avg)
              DPTheory.HammingAdj 0 (↑b)⁻¹ ∧
            (↑b)⁻¹ *
                ∑ j,
                  (DPTheory.HeavyTailedMeanDP.samples P (b * m)).real
                    {D |
                      α ≤
                        DPTheory.HeavyTailedMeanDP.mahal W
                          (DPTheory.HeavyTailedMeanDP.avg (DPTheory.HeavyTailedMeanDP.block D j))
                          μ} ≤
              ↑d / (↑m * α ^ 2)
```

### `DPTheory.HeavyTailedMeanDP.pin_inliers` (`theorem`, L678)

```lean
theorem DPTheory.HeavyTailedMeanDP.pin_inliers :
∀ {n : ℕ} (D : Fin n → ℝ) {B : ℝ},
  0 < B →
    ∀ (x : ℝ),
      1 / 2 < DPTheory.HeavyTailedMeanDP.pin D B x →
        n ≤ 2 * (DPTheory.HeavyTailedMeanDP.inliers B D x).card
```

### `DPTheory.HeavyTailedMeanDP.margin_small` (`theorem`, L694)

```lean
theorem DPTheory.HeavyTailedMeanDP.margin_small :
∀ {n : ℕ} (D : Fin n → ℝ) (B x : ℝ), n ≤ 68 → DPTheory.HeavyTailedMeanDP.margin D B x ≤ 1
```

### `DPTheory.HeavyTailedMeanDP.pass_bounds` (`theorem`, L718)

```lean
theorem DPTheory.HeavyTailedMeanDP.pass_bounds :
∀ (ε δ γ : ℝ), 0 ≤ DPTheory.HeavyTailedMeanDP.pass ε δ γ ∧ DPTheory.HeavyTailedMeanDP.pass ε δ γ ≤ 1
```

### `DPTheory.HeavyTailedMeanDP.pass_rare` (`theorem`, L731)

```lean
theorem DPTheory.HeavyTailedMeanDP.pass_rare :
∀ {ε δ γ : ℝ}, 0 < ε → 0 < δ → δ ≤ 1 → γ ≤ 1 → DPTheory.HeavyTailedMeanDP.pass ε δ γ ≤ δ / 8
```

### `DPTheory.HeavyTailedMeanDP.release_prob` (`theorem`, L750)

```lean
theorem DPTheory.HeavyTailedMeanDP.release_prob :
∀ {p : ℝ},
  0 ≤ p ∧ p ≤ 1 →
    ∀ (ν : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure ν],
      MeasureTheory.IsProbabilityMeasure (DPTheory.HeavyTailedMeanDP.testRelease p ν)
```

### `DPTheory.HeavyTailedMeanDP.rare_close` (`theorem`, L755)

```lean
theorem DPTheory.HeavyTailedMeanDP.rare_close :
∀ {p q δ ε : ℝ},
  0 ≤ ε →
    0 ≤ p ∧ p ≤ 1 →
      0 ≤ q ∧ q ≤ 1 →
        p ≤ δ →
          q ≤ δ →
            ∀ (ν ξ : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure ν]
              [MeasureTheory.IsProbabilityMeasure ξ],
              DPTheory.EpsDeltaClose (DPTheory.HeavyTailedMeanDP.testRelease p ν)
                (DPTheory.HeavyTailedMeanDP.testRelease q ξ) ε δ
```

### `DPTheory.HeavyTailedMeanDP.huberPTR_small_private` (`theorem`, L781)

```lean
theorem DPTheory.HeavyTailedMeanDP.huberPTR_small_private :
∀ {n : ℕ} {ε δ : ℝ} (B : ℝ),
  0 < ε →
    0 < δ →
      δ ≤ 1 →
        n ≤ 68 →
          DPTheory.ProbApproxDP (DPTheory.HeavyTailedMeanDP.huberPTR B ε δ) DPTheory.HammingAdj ε δ
```

### `DPTheory.HeavyTailedMeanDP.certified_gaussian` (`theorem`, L788)

```lean
theorem DPTheory.HeavyTailedMeanDP.certified_gaussian :
∀ {n : ℕ} {B ρ : ℝ},
  0 < B →
    64 ≤ n →
      0 < ρ →
        ∀ {v : NNReal},
          v ≠ 0 →
            (8.02 * B / ↑n) ^ 2 / (2 * ρ) ≤ ↑v →
              DPTheory.ProbZCDP
                (DPTheory.gaussianMech (fun D => DPTheory.HeavyTailedMeanDP.huberGD D B) v)
                (fun D E =>
                  DPTheory.HammingAdj D E ∧
                    0 <
                        DPTheory.HeavyTailedMeanDP.margin D B
                          (DPTheory.HeavyTailedMeanDP.huberGD D B) ∧
                      0 <
                        DPTheory.HeavyTailedMeanDP.margin E B
                          (DPTheory.HeavyTailedMeanDP.huberGD E B))
                ρ
```

### `DPTheory.HeavyTailedMeanDP.step_gaussian` (`theorem`, L809)

```lean
theorem DPTheory.HeavyTailedMeanDP.step_gaussian :
∀ {n : ℕ} {B ρ : ℝ} (c : ℝ),
  0 < B →
    0 < n →
      0 < ρ →
        ∀ {v : NNReal},
          v ≠ 0 →
            (B / ↑n) ^ 2 / (2 * ρ) ≤ ↑v →
              DPTheory.ProbZCDP (DPTheory.gaussianMech (DPTheory.HeavyTailedMeanDP.step B c) v)
                DPTheory.HammingAdj ρ
```

### `DPTheory.HeavyTailedMeanDP.no_zcdp_support_gap` (`theorem`, L822)

```lean
theorem DPTheory.HeavyTailedMeanDP.no_zcdp_support_gap :
∀ {X Y : Type} [inst : MeasurableSpace Y] {M : X → MeasureTheory.Measure Y} {R : X → X → Prop}
  {x y : X}, R x y → ∀ {s : Set Y}, (M x) s ≠ 0 → (M y) s = 0 → ∀ (ρ : ℝ), ¬DPTheory.ProbZCDP M R ρ
```

### `DPTheory.HeavyTailedMeanDP.affine_score` (`theorem`, L830)

```lean
theorem DPTheory.HeavyTailedMeanDP.affine_score :
∀ {n d : ℕ} (A W : DPTheory.HeavyTailedMeanDP.V d ≃ₗ[ℝ] DPTheory.HeavyTailedMeanDP.V d)
  (t x : DPTheory.HeavyTailedMeanDP.V d) (D : Fin n → DPTheory.HeavyTailedMeanDP.V d) (B : ℝ),
  DPTheory.HeavyTailedMeanDP.score B (fun i => (A.symm ≪≫ₗ W) (A (D i) + t))
      ((A.symm ≪≫ₗ W) (A x + t)) =
    DPTheory.HeavyTailedMeanDP.score B (fun i => W (D i)) (W x)
```

### `DPTheory.HeavyTailedMeanDP.huberGD_constant` (`theorem`, L838)

```lean
theorem DPTheory.HeavyTailedMeanDP.huberGD_constant :
∀ {n : ℕ} {B : ℝ} (a : ℝ), 0 ≤ B → 0 < n → DPTheory.HeavyTailedMeanDP.huberGD (fun x => a) B = a
```

### `DPTheory.HeavyTailedMeanDP.normalized_eq` (`theorem`, L922)

```lean
theorem DPTheory.HeavyTailedMeanDP.normalized_eq :
∀ {p a k : ℝ},
  0 < p → 0 < a → 0 < k → DPTheory.HeavyTailedMeanDP.normalizedMoment p a k = p ^ (1 - k / 2)
```

### `DPTheory.HeavyTailedMeanDP.hardMass_identity` (`theorem`, L934)

```lean
theorem DPTheory.HeavyTailedMeanDP.hardMass_identity :
∀ {C k : ℝ}, 2 ≤ C → 2 < k → DPTheory.HeavyTailedMeanDP.hardMass C k ^ (1 - k / 2) = (C / 2) ^ k
```

### `DPTheory.HeavyTailedMeanDP.background_edge` (`theorem`, L942)

```lean
theorem DPTheory.HeavyTailedMeanDP.background_edge :
∀ {C k t : ℝ},
  2 ≤ C → 2 < k → 0 < t → (C / 2) ^ k < DPTheory.HeavyTailedMeanDP.hardMass C k ^ (1 - k / 2) + t
```

### `DPTheory.HeavyTailedMeanDP.scatter_higher` (`theorem`, L947)

```lean
theorem DPTheory.HeavyTailedMeanDP.scatter_higher :
∀ {n : ℕ} (M : (Fin n → Fin 1 → ℝ) → MeasureTheory.Measure ℝ),
  (∀ (D : Fin n → Fin 1 → ℝ), MeasureTheory.IsProbabilityMeasure (M D)) →
    ∀ {C k L : ℝ},
      2 ≤ C →
        2 < k →
          1 ≤ L →
            ↑n ≤ (C / 2) ^ (2 * k / (k - 2)) / 10 →
              have p := DPTheory.HeavyTailedMeanDP.hardMass C k;
              0 < p ∧
                p ≤ 1 ∧
                  ∃ a,
                    0 < a ∧
                      DPTheory.HeavyTailedMeanDP.normalizedMoment p a 2 = 1 ∧
                        DPTheory.HeavyTailedMeanDP.normalizedMoment p a k = (C / 2) ^ k ∧
                          9 / 20 ≤ DPTheory.HeavyTailedMeanDP.scatterFailure M p a L
```

### `DPTheory.HeavyTailedMeanDP.scanCenter_max` (`theorem`, L985)

```lean
theorem DPTheory.HeavyTailedMeanDP.scanCenter_max :
∀ {n : ℕ} (B : ℝ) (D : Fin n → ℝ) (j : Fin n) (l : List (Fin n)),
  j ∈ l →
    (DPTheory.HeavyTailedMeanDP.coreRows B D (D j + B / 8)).card ≤
      (DPTheory.HeavyTailedMeanDP.coreRows B D (DPTheory.HeavyTailedMeanDP.scanCenter B D l)).card
```

### `DPTheory.HeavyTailedMeanDP.coreRows_measurable` (`theorem`, L1000)

```lean
theorem DPTheory.HeavyTailedMeanDP.coreRows_measurable :
∀ {n : ℕ} (B : ℝ) {a : (Fin n → ℝ) → ℝ},
  Measurable a → Measurable fun D => (DPTheory.HeavyTailedMeanDP.coreRows B D (a D)).card
```

### `DPTheory.HeavyTailedMeanDP.scanCenter_measurable` (`theorem`, L1008)

```lean
theorem DPTheory.HeavyTailedMeanDP.scanCenter_measurable :
∀ {n : ℕ} (B : ℝ) (l : List (Fin n)),
  Measurable fun D => DPTheory.HeavyTailedMeanDP.scanCenter B D l
```

### `DPTheory.HeavyTailedMeanDP.occupancy_max` (`theorem`, L1019)

```lean
theorem DPTheory.HeavyTailedMeanDP.occupancy_max :
∀ {n : ℕ} (B : ℝ) (D : Fin n → ℝ) (a : ℝ),
  ↑(DPTheory.HeavyTailedMeanDP.coreRows B D a).card ≤ DPTheory.HeavyTailedMeanDP.occupancy B D
```

### `DPTheory.HeavyTailedMeanDP.occupancy_change` (`theorem`, L1041)

```lean
theorem DPTheory.HeavyTailedMeanDP.occupancy_change :
∀ {n : ℕ} (B : ℝ) {D E : Fin n → ℝ},
  DPTheory.HammingAdj D E →
    DPTheory.HeavyTailedMeanDP.occupancy B D ≤ DPTheory.HeavyTailedMeanDP.occupancy B E + 1
```

### `DPTheory.HeavyTailedMeanDP.ptrMargin_lipschitz` (`theorem`, L1055)

```lean
theorem DPTheory.HeavyTailedMeanDP.ptrMargin_lipschitz :
∀ {n : ℕ} (B : ℝ) {D E : Fin n → ℝ},
  DPTheory.HammingAdj D E →
    |DPTheory.HeavyTailedMeanDP.ptrMargin B D - DPTheory.HeavyTailedMeanDP.ptrMargin B E| ≤ 1
```

### `DPTheory.HeavyTailedMeanDP.ptr_cert` (`theorem`, L1066)

```lean
theorem DPTheory.HeavyTailedMeanDP.ptr_cert :
∀ {n : ℕ} {B : ℝ} {D : Fin n → ℝ},
  0 < DPTheory.HeavyTailedMeanDP.ptrMargin B D →
    64 ≤ n ∧ 7 * ↑n / 8 ≤ DPTheory.HeavyTailedMeanDP.occupancy B D
```

### `DPTheory.HeavyTailedMeanDP.core_sum_bound` (`theorem`, L1080)

```lean
theorem DPTheory.HeavyTailedMeanDP.core_sum_bound :
∀ {n : ℕ} {B : ℝ} {D : Fin n → ℝ},
  0 < DPTheory.HeavyTailedMeanDP.ptrMargin B D →
    ∀ (f : Fin n → ℝ) {r s : ℝ},
      r ≤ s →
        (∀ i ∈ DPTheory.HeavyTailedMeanDP.coreRows B D (DPTheory.HeavyTailedMeanDP.seedCenter B D),
            ‖f i‖ ≤ r) →
          (∀ (i : Fin n), ‖f i‖ ≤ s) → ‖∑ i, f i‖ ≤ ↑n * (7 * r + s) / 8
```

### `DPTheory.HeavyTailedMeanDP.fullStep_contract` (`theorem`, L1095)

```lean
theorem DPTheory.HeavyTailedMeanDP.fullStep_contract :
∀ {n : ℕ} {B : ℝ} {D : Fin n → ℝ},
  0 < B →
    0 < DPTheory.HeavyTailedMeanDP.ptrMargin B D →
      ∀ {x y : ℝ},
        ‖x - DPTheory.HeavyTailedMeanDP.seedCenter B D‖ ≤ 3 * B / 8 →
          ‖y - DPTheory.HeavyTailedMeanDP.seedCenter B D‖ ≤ 3 * B / 8 →
            ‖DPTheory.HeavyTailedMeanDP.fullStep B D x -
                  DPTheory.HeavyTailedMeanDP.fullStep B D y‖ ≤
              ‖x - y‖ / 8
```

### `DPTheory.HeavyTailedMeanDP.fullStep_residual` (`theorem`, L1121)

```lean
theorem DPTheory.HeavyTailedMeanDP.fullStep_residual :
∀ {n : ℕ} (B x : ℝ) (D : Fin n → ℝ),
  ‖DPTheory.HeavyTailedMeanDP.fullStep B D x - x‖ = ‖DPTheory.HeavyTailedMeanDP.score B D x‖ / ↑n
```

### `DPTheory.HeavyTailedMeanDP.finiteHuber_certified` (`theorem`, L1125)

```lean
theorem DPTheory.HeavyTailedMeanDP.finiteHuber_certified :
∀ {n : ℕ} {B : ℝ} {D : Fin n → ℝ},
  0 < B →
    0 < DPTheory.HeavyTailedMeanDP.ptrMargin B D →
      n ≤
          2 *
            (DPTheory.HeavyTailedMeanDP.inliers B D
                (DPTheory.HeavyTailedMeanDP.finiteHuber B D)).card ∧
        ‖DPTheory.HeavyTailedMeanDP.score B D (DPTheory.HeavyTailedMeanDP.finiteHuber B D)‖ ≤
          B / 200
```

### `DPTheory.HeavyTailedMeanDP.finiteHuber_stable` (`theorem`, L1175)

```lean
theorem DPTheory.HeavyTailedMeanDP.finiteHuber_stable :
∀ {n : ℕ} {B : ℝ} {D E : Fin n → ℝ},
  0 < B →
    DPTheory.HammingAdj D E →
      0 < DPTheory.HeavyTailedMeanDP.ptrMargin B D →
        0 < DPTheory.HeavyTailedMeanDP.ptrMargin B E →
          |DPTheory.HeavyTailedMeanDP.finiteHuber B D -
                DPTheory.HeavyTailedMeanDP.finiteHuber B E| ≤
            8.02 * B / ↑n
```

### `DPTheory.HeavyTailedMeanDP.ptrPass_bounds` (`theorem`, L1190)

```lean
theorem DPTheory.HeavyTailedMeanDP.ptrPass_bounds :
∀ {δ : ℝ},
  0 < δ →
    ∀ (t g : ℝ),
      0 ≤ DPTheory.HeavyTailedMeanDP.ptrPass t δ g ∧ DPTheory.HeavyTailedMeanDP.ptrPass t δ g ≤ 1
```

### `DPTheory.HeavyTailedMeanDP.ptrPass_rare` (`theorem`, L1197)

```lean
theorem DPTheory.HeavyTailedMeanDP.ptrPass_rare :
∀ {t δ : ℝ}, 0 < t → 0 < δ → ∀ {g : ℝ}, g ≤ 1 → DPTheory.HeavyTailedMeanDP.ptrPass t δ g ≤ δ
```

### `DPTheory.HeavyTailedMeanDP.ptrOdds_change` (`theorem`, L1205)

```lean
theorem DPTheory.HeavyTailedMeanDP.ptrOdds_change :
∀ {t δ : ℝ},
  0 < t →
    0 < δ →
      ∀ {a b : ℝ},
        a - b ≤ 1 →
          DPTheory.HeavyTailedMeanDP.ptrOdds t δ a ≤
            Real.exp t * DPTheory.HeavyTailedMeanDP.ptrOdds t δ b
```

### `DPTheory.HeavyTailedMeanDP.ptrPass_ratios` (`theorem`, L1211)

```lean
theorem DPTheory.HeavyTailedMeanDP.ptrPass_ratios :
∀ {t δ : ℝ},
  0 < t →
    0 < δ →
      ∀ {a b : ℝ},
        0 < a →
          0 < b →
            |a - b| ≤ 1 →
              DPTheory.HeavyTailedMeanDP.ptrPass t δ a ≤
                  Real.exp t * DPTheory.HeavyTailedMeanDP.ptrPass t δ b ∧
                1 - DPTheory.HeavyTailedMeanDP.ptrPass t δ a ≤
                  Real.exp t * (1 - DPTheory.HeavyTailedMeanDP.ptrPass t δ b)
```

### `DPTheory.HeavyTailedMeanDP.ptr_mix` (`theorem`, L1227)

```lean
theorem DPTheory.HeavyTailedMeanDP.ptr_mix :
∀ {t δ p q g : ℝ},
  0 ≤ p ∧ p ≤ 1 →
    0 ≤ g →
      p ≤ Real.exp t * q ∧ 1 - p ≤ Real.exp t * (1 - q) →
        ∀ {ν ξ : MeasureTheory.Measure ℝ},
          DPTheory.EpsDeltaClose ν ξ g δ →
            DPTheory.EpsDeltaClose (DPTheory.HeavyTailedMeanDP.testRelease p ν)
              (DPTheory.HeavyTailedMeanDP.testRelease q ξ) (t + g) δ
```

### `DPTheory.HeavyTailedMeanDP.huberPTR_all_n_private` (`theorem`, L1258)

```lean
theorem DPTheory.HeavyTailedMeanDP.huberPTR_all_n_private :
∀ {n : ℕ} {B t δ ρ : ℝ},
  0 < n →
    0 < B →
      0 < t →
        0 < ρ →
          0 < δ →
            δ < 1 →
              DPTheory.ProbApproxDP (DPTheory.HeavyTailedMeanDP.huberPTR_all_n B t ρ δ)
                DPTheory.HammingAdj (DPTheory.HeavyTailedMeanDP.ptrEpsilon t ρ δ) δ
```

### `DPTheory.HeavyTailedMeanDP.finiteHuber_measurable` (`theorem`, L1282)

```lean
theorem DPTheory.HeavyTailedMeanDP.finiteHuber_measurable :
∀ {n : ℕ} (B : ℝ), Measurable (DPTheory.HeavyTailedMeanDP.finiteHuber B)
```

### `DPTheory.HeavyTailedMeanDP.huberPTR_measurable` (`theorem`, L1298)

```lean
theorem DPTheory.HeavyTailedMeanDP.huberPTR_measurable :
∀ {n : ℕ} (B t ρ δ : ℝ), Measurable (DPTheory.HeavyTailedMeanDP.huberPTR_all_n B t ρ δ)
```

### `DPTheory.HeavyTailedMeanDP.huberPTR_calibrated_private` (`theorem`, L1322)

```lean
theorem DPTheory.HeavyTailedMeanDP.huberPTR_calibrated_private :
∀ {n : ℕ} {B δ ε : ℝ},
  0 < n →
    0 < B →
      0 < ε →
        0 < δ →
          δ < 1 →
            DPTheory.ProbApproxDP
              (DPTheory.HeavyTailedMeanDP.huberPTR_all_n B (ε / 2)
                (DPTheory.HeavyTailedMeanDP.ptrRho ε δ) δ)
              DPTheory.HammingAdj ε δ
```

### `DPTheory.HeavyTailedMeanDP.energy_moment` (`theorem`, L1341)

```lean
theorem DPTheory.HeavyTailedMeanDP.energy_moment :
∀ {n : ℕ} {P : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure P] {μ : ℝ},
  MeasureTheory.MemLp (fun x => μ - x) 2 P →
    ∫ (x : ℝ), μ - x ∂P = 0 →
      MeasureTheory.Integrable (DPTheory.HeavyTailedMeanDP.sampleEnergy μ)
          (DPTheory.HeavyTailedMeanDP.iidReal P n) ∧
        ∫ (D : Fin n → ℝ),
            DPTheory.HeavyTailedMeanDP.sampleEnergy μ D ∂DPTheory.HeavyTailedMeanDP.iidReal P n =
          2 * ↑n * ∫ (x : ℝ), (μ - x) ^ 2 ∂P
```

### `DPTheory.HeavyTailedMeanDP.energy_good` (`theorem`, L1386)

```lean
theorem DPTheory.HeavyTailedMeanDP.energy_good :
∀ {n : ℕ} {P : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure P] {μ σ : ℝ},
  0 < n →
    0 < σ →
      MeasureTheory.MemLp (fun x => μ - x) 2 P →
        ∫ (x : ℝ), μ - x ∂P = 0 →
          ∫ (x : ℝ), (μ - x) ^ 2 ∂P ≤ σ ^ 2 →
            7 / 8 ≤
              (DPTheory.HeavyTailedMeanDP.iidReal P n).real
                {D | DPTheory.HeavyTailedMeanDP.sampleEnergy μ D < 16 * ↑n * σ ^ 2}
```

### `DPTheory.HeavyTailedMeanDP.energy_core` (`theorem`, L1405)

```lean
theorem DPTheory.HeavyTailedMeanDP.energy_core :
∀ {n : ℕ} {B : ℝ} {D : Fin n → ℝ} {μ L : ℝ},
  0 < B →
    DPTheory.HeavyTailedMeanDP.sampleEnergy μ D ≤ L ^ 2 →
      L ^ 2 ≤ ↑n / 16 * (B / 8) ^ 2 →
        15 * ↑n / 16 ≤ ↑(DPTheory.HeavyTailedMeanDP.coreRows B D μ).card
```

### `DPTheory.HeavyTailedMeanDP.energy_score` (`theorem`, L1422)

```lean
theorem DPTheory.HeavyTailedMeanDP.energy_score :
∀ {n : ℕ} {B : ℝ} {D : Fin n → ℝ} {μ L : ℝ},
  0 < B →
    0 < L →
      DPTheory.HeavyTailedMeanDP.sampleEnergy μ D ≤ L ^ 2 →
        ‖DPTheory.HeavyTailedMeanDP.score B D μ‖ ≤ L + L ^ 2 / B
```

### `DPTheory.HeavyTailedMeanDP.finiteHuber_error` (`theorem`, L1441)

```lean
theorem DPTheory.HeavyTailedMeanDP.finiteHuber_error :
∀ {n : ℕ} {B : ℝ} {D : Fin n → ℝ} {μ L r : ℝ},
  64 ≤ n →
    0 < B →
      0 < L →
        DPTheory.HeavyTailedMeanDP.sampleEnergy μ D ≤ L ^ 2 →
          L ^ 2 ≤ ↑n / 16 * (B / 8) ^ 2 →
            r < B / 2 →
              L + L ^ 2 / B + B / 200 ≤ ↑n * r / 2 →
                ↑n / 16 ≤ DPTheory.HeavyTailedMeanDP.ptrMargin B D ∧
                  ‖DPTheory.HeavyTailedMeanDP.finiteHuber B D - μ‖ ≤ r
```

### `DPTheory.HeavyTailedMeanDP.ptrPass_high` (`theorem`, L1469)

```lean
theorem DPTheory.HeavyTailedMeanDP.ptrPass_high :
∀ {n : ℕ} {t δ : ℝ},
  0 < t →
    0 < δ →
      ∀ {g : ℝ},
        ↑n / 16 ≤ g →
          64 ≤ n →
            15 ≤ DPTheory.HeavyTailedMeanDP.ptrOdds t δ (↑n / 16) →
              15 / 16 ≤ DPTheory.HeavyTailedMeanDP.ptrPass t δ g
```

### `DPTheory.HeavyTailedMeanDP.ptr_release_accurate` (`theorem`, L1477)

```lean
theorem DPTheory.HeavyTailedMeanDP.ptr_release_accurate :
∀ {x μ r p : ℝ} {v : NNReal},
  0 < r →
    ‖x - μ‖ ≤ r →
      ↑v ≤ r ^ 2 / 16 →
        15 / 16 ≤ p →
          ENNReal.ofReal (7 / 8) ≤
            (DPTheory.HeavyTailedMeanDP.testRelease p (ProbabilityTheory.gaussianReal x v))
              (DPTheory.HeavyTailedMeanDP.accurateValues μ r)
```

### `DPTheory.HeavyTailedMeanDP.huberPTR_1d_accuracy` (`theorem`, L1511)

```lean
theorem DPTheory.HeavyTailedMeanDP.huberPTR_1d_accuracy :
∀ {n : ℕ} {B t δ ρ : ℝ} {P : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure P]
  {μ σ L r : ℝ},
  64 ≤ n →
    0 < B →
      0 < t →
        0 < ρ →
          0 < δ →
            0 < σ →
              MeasureTheory.MemLp (fun x => μ - x) 2 P →
                ∫ (x : ℝ), μ - x ∂P = 0 →
                  ∫ (x : ℝ), (μ - x) ^ 2 ∂P ≤ σ ^ 2 →
                    0 < L →
                      16 * ↑n * σ ^ 2 ≤ L ^ 2 →
                        L ^ 2 ≤ ↑n / 16 * (B / 8) ^ 2 →
                          0 < r →
                            r < B / 2 →
                              L + L ^ 2 / B + B / 200 ≤ ↑n * r / 2 →
                                (8.02 * B / ↑n) ^ 2 / (2 * ρ) ≤ r ^ 2 / 16 →
                                  15 ≤ DPTheory.HeavyTailedMeanDP.ptrOdds t δ (↑n / 16) →
                                    ENNReal.ofReal (49 / 64) ≤
                                        DPTheory.HeavyTailedMeanDP.iidOutput P
                                          (DPTheory.HeavyTailedMeanDP.huberPTR_all_n B t ρ δ)
                                          (DPTheory.HeavyTailedMeanDP.accurateValues μ r) ∧
                                      ENNReal.ofReal (49 / 64) ≤
                                        DPTheory.HeavyTailedMeanDP.iidOutput P
                                          (DPTheory.HeavyTailedMeanDP.huberPTR_all_n B t ρ δ)
                                          (Set.range Sum.inr)
```

### `DPTheory.HeavyTailedMeanDP.huberPTR_1d_rate` (`theorem`, L1554)

```lean
theorem DPTheory.HeavyTailedMeanDP.huberPTR_1d_rate :
∀ {n : ℕ} {P : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure P] {μ σ : ℝ},
  4000000 ≤ n →
    0 < σ →
      MeasureTheory.MemLp (fun x => μ - x) 2 P →
        ∫ (x : ℝ), μ - x ∂P = 0 →
          ∫ (x : ℝ), (μ - x) ^ 2 ∂P ≤ σ ^ 2 →
            have M :=
              DPTheory.HeavyTailedMeanDP.huberPTR_all_n (√↑n * σ / 4) (1 / 2) (1 / 512)
                (1 / 1000000);
            have r := 200 * σ / √↑n;
            DPTheory.ProbApproxDP M DPTheory.HammingAdj 1 (1 / 1000000) ∧
              2 * r ≤ σ / 5 ∧
                ENNReal.ofReal (49 / 64) ≤
                    DPTheory.HeavyTailedMeanDP.iidOutput P M
                      (DPTheory.HeavyTailedMeanDP.accurateValues μ r) ∧
                  ENNReal.ofReal (49 / 64) ≤
                    DPTheory.HeavyTailedMeanDP.iidOutput P M (Set.range Sum.inr)
```

## 3. Compiled Non-Vacuity Witnesses (6)

### `DPTheory.HeavyTailedMeanDP.scatter_witness` (`theorem`, L869)

```lean
theorem DPTheory.HeavyTailedMeanDP.scatter_witness :
∀ (M : (Fin 100 → Fin 2 → ℝ) → MeasureTheory.Measure ℝ),
  (∀ (D : Fin 100 → Fin 2 → ℝ), MeasureTheory.IsProbabilityMeasure (M D)) →
    9 / 20 ≤ DPTheory.HeavyTailedMeanDP.scatterFailure M (1 / 1000) 1 3 ∨
      9 / 20 ≤ DPTheory.HeavyTailedMeanDP.scatterFailure M (1 / 1000) 6 3
```

### `DPTheory.HeavyTailedMeanDP.block_witness` (`theorem`, L876)

```lean
theorem DPTheory.HeavyTailedMeanDP.block_witness :
DPTheory.ProbApproxDP (DPTheory.HeavyTailedMeanDP.chooseBlock DPTheory.HeavyTailedMeanDP.avg)
    DPTheory.HammingAdj 0 (1 / 16) ∧
  ¬DPTheory.ProbApproxDP (DPTheory.HeavyTailedMeanDP.chooseBlock DPTheory.HeavyTailedMeanDP.avg)
      DPTheory.HammingAdj 0 0
```

### `DPTheory.HeavyTailedMeanDP.step_witness` (`theorem`, L894)

```lean
theorem DPTheory.HeavyTailedMeanDP.step_witness :
DPTheory.ProbZCDP (DPTheory.gaussianMech (DPTheory.HeavyTailedMeanDP.step 8 3) 1)
  DPTheory.HammingAdj (1 / 128)
```

### `DPTheory.HeavyTailedMeanDP.ptr_witness` (`theorem`, L898)

```lean
theorem DPTheory.HeavyTailedMeanDP.ptr_witness :
DPTheory.ProbApproxDP (DPTheory.HeavyTailedMeanDP.huberPTR 64 1 (1 / 10)) DPTheory.HammingAdj 1
    (1 / 10) ∧
  0 <
    DPTheory.HeavyTailedMeanDP.pass 1 (1 / 10)
      (DPTheory.HeavyTailedMeanDP.margin 0 64 (DPTheory.HeavyTailedMeanDP.huberGD 0 64))
```

### `DPTheory.HeavyTailedMeanDP.affine_witness` (`theorem`, L912)

```lean
theorem DPTheory.HeavyTailedMeanDP.affine_witness :
∀ (D : Fin 3 → ℝ),
  (DPTheory.HeavyTailedMeanDP.avg fun i => -D i + 7) = -DPTheory.HeavyTailedMeanDP.avg D + 7
```

### `DPTheory.HeavyTailedMeanDP.witness_huberPTR_large_n` (`theorem`, L1613)

```lean
theorem DPTheory.HeavyTailedMeanDP.witness_huberPTR_large_n :
have M := DPTheory.HeavyTailedMeanDP.huberPTR_all_n 500 (1 / 2) (1 / 512) (1 / 1000000);
have P := ProbabilityTheory.gaussianReal 2 1;
DPTheory.ProbApproxDP M DPTheory.HammingAdj 1 (1 / 1000000) ∧
  ENNReal.ofReal (3 / 4) ≤ DPTheory.HeavyTailedMeanDP.iidOutput P M (Set.range Sum.inr) ∧
    ENNReal.ofReal (3 / 4) ≤
        DPTheory.HeavyTailedMeanDP.iidOutput P M
          (DPTheory.HeavyTailedMeanDP.accurateValues 2 (1 / 10)) ∧
      2 * (1 / 10) < 1 ∧ ‖0 - 2‖ > 2 * (1 / 10)
```

## 4. Negative-Control / Anti-Gaming Theorems (3)

### `DPTheory.HeavyTailedMeanDP.zero_rejected` (`theorem`, L849)

```lean
theorem DPTheory.HeavyTailedMeanDP.zero_rejected :
∀ (ε δ : ℝ), ¬DPTheory.ProbApproxDP (fun x => 0) DPTheory.HammingAdj ε δ
```

### `DPTheory.HeavyTailedMeanDP.deterministic_rejected` (`theorem`, L854)

```lean
theorem DPTheory.HeavyTailedMeanDP.deterministic_rejected :
∀ {n : ℕ},
  0 < n →
    ∀ (ε : ℝ) {δ : ℝ},
      δ < 1 →
        ¬DPTheory.ProbApproxDP
            (fun D => MeasureTheory.Measure.dirac (DPTheory.HeavyTailedMeanDP.avg D))
            DPTheory.HammingAdj ε δ
```

### `DPTheory.HeavyTailedMeanDP.pure_rejected` (`theorem`, L862)

```lean
theorem DPTheory.HeavyTailedMeanDP.pure_rejected :
∀ (M : (Fin 64 → ℝ) → MeasureTheory.Measure ℝ),
  (∀ (μ : ℝ), ENNReal.ofReal (3 / 4) ≤ (M fun x => μ) (Set.Icc (μ - 1) (μ + 1))) →
    ¬DPTheory.ProbApproxDP M DPTheory.HammingAdj 1 0
```

## 5. Index of Remaining Public Declarations (0)

_None._
