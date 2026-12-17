# Kernel SpecAudit Ledger: `Paper15_SparsePCA.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/Paper15_SparsePCA.lean` |
| Module | `DPTheory.Papers.Paper15_SparsePCA` |
| SHA-256 | `b9fc1f0f18ecf25fd0aa4c3139e3d2d1b4376c5e678aa4040201ce7685c094b4` |
| Line Count | 20,396 |
| Total Local Kernel Declarations | 1,333 |
| User-Visible Declarations | 532 (518 public, 14 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 1 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 131 / 131 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 23 |
| Negative-Control / Anti-Gaming Theorems | 6 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (131)

### `DPTheory.Paper15.dot` (`def`, L330)

```lean
def DPTheory.Paper15.dot :
{d : ℕ} → (Fin d → ℝ) → (Fin d → ℝ) → ℝ
:=
fun {d} u v => ∑ j, u j * v j
```

### `DPTheory.Paper15.normSq` (`def`, L334)

```lean
def DPTheory.Paper15.normSq :
{d : ℕ} → (Fin d → ℝ) → ℝ
:=
fun {d} u => ∑ j, u j ^ 2
```

### `DPTheory.Paper15.l2Norm` (`def`, L338)

```lean
def DPTheory.Paper15.l2Norm :
{d : ℕ} → (Fin d → ℝ) → ℝ
:=
fun {d} u => √(DPTheory.Paper15.normSq u)
```

### `DPTheory.Paper15.l1Norm` (`def`, L342)

```lean
def DPTheory.Paper15.l1Norm :
{d : ℕ} → (Fin d → ℝ) → ℝ
:=
fun {d} u => ∑ j, |u j|
```

### `DPTheory.Paper15.supportCard` (`def`, L346)

```lean
def DPTheory.Paper15.supportCard :
{d : ℕ} → (Fin d → ℝ) → ℕ
:=
fun {d} u => {j | u j ≠ 0}.card
```

### `DPTheory.Paper15.IsUnitVec` (`def`, L351)

```lean
def DPTheory.Paper15.IsUnitVec :
{d : ℕ} → (Fin d → ℝ) → Prop
:=
fun {d} u => DPTheory.Paper15.normSq u = 1
```

### `DPTheory.Paper15.IsSparseUnit` (`def`, L355)

```lean
def DPTheory.Paper15.IsSparseUnit :
{d : ℕ} → ℕ → (Fin d → ℝ) → Prop
:=
fun {d} s v => DPTheory.Paper15.IsUnitVec v ∧ DPTheory.Paper15.supportCard v ≤ s
```

### `DPTheory.Paper15.outerProd` (`def`, L482)

```lean
def DPTheory.Paper15.outerProd :
{d : ℕ} → (Fin d → ℝ) → (Fin d → ℝ) → Fin d → Fin d → ℝ
:=
fun {d} u v j k => u j * v k
```

### `DPTheory.Paper15.matTrace` (`def`, L486)

```lean
def DPTheory.Paper15.matTrace :
{d : ℕ} → (Fin d → Fin d → ℝ) → ℝ
:=
fun {d} M => ∑ j, M j j
```

### `DPTheory.Paper15.frobInner` (`def`, L489)

```lean
def DPTheory.Paper15.frobInner :
{d : ℕ} → (Fin d → Fin d → ℝ) → (Fin d → Fin d → ℝ) → ℝ
:=
fun {d} A M => ∑ j, ∑ k, A j k * M j k
```

### `DPTheory.Paper15.frobNormSq` (`def`, L492)

```lean
def DPTheory.Paper15.frobNormSq :
{d : ℕ} → (Fin d → Fin d → ℝ) → ℝ
:=
fun {d} M => ∑ j, ∑ k, M j k ^ 2
```

### `DPTheory.Paper15.frobNorm` (`def`, L495)

```lean
def DPTheory.Paper15.frobNorm :
{d : ℕ} → (Fin d → Fin d → ℝ) → ℝ
:=
fun {d} M => √(DPTheory.Paper15.frobNormSq M)
```

### `DPTheory.Paper15.matL1Norm` (`def`, L498)

```lean
def DPTheory.Paper15.matL1Norm :
{d : ℕ} → (Fin d → Fin d → ℝ) → ℝ
:=
fun {d} M => ∑ j, ∑ k, |M j k|
```

### `DPTheory.Paper15.quadForm` (`def`, L501)

```lean
def DPTheory.Paper15.quadForm :
{d : ℕ} → (Fin d → ℝ) → (Fin d → Fin d → ℝ) → ℝ
:=
fun {d} x M => DPTheory.Paper15.frobInner (DPTheory.Paper15.outerProd x x) M
```

### `DPTheory.Paper15.IsSymmMat` (`def`, L504)

```lean
def DPTheory.Paper15.IsSymmMat :
{d : ℕ} → (Fin d → Fin d → ℝ) → Prop
:=
fun {d} M => ∀ (j k : Fin d), M j k = M k j
```

### `DPTheory.Paper15.IsPSDMat` (`def`, L507)

```lean
def DPTheory.Paper15.IsPSDMat :
{d : ℕ} → (Fin d → Fin d → ℝ) → Prop
:=
fun {d} M => ∀ (x : Fin d → ℝ), 0 ≤ DPTheory.Paper15.quadForm x M
```

### `DPTheory.Paper15.InKs` (`def`, L510)

```lean
def DPTheory.Paper15.InKs :
(d : ℕ) → ℕ → (Fin d → Fin d → ℝ) → Prop
:=
fun d s M =>
  DPTheory.Paper15.IsSymmMat M ∧
    DPTheory.Paper15.IsPSDMat M ∧
      DPTheory.Paper15.matTrace M = 1 ∧ DPTheory.Paper15.matL1Norm M ≤ ↑s
```

### `DPTheory.Paper15.sinSqAngle` (`def`, L592)

```lean
def DPTheory.Paper15.sinSqAngle :
{d : ℕ} → (Fin d → ℝ) → (Fin d → ℝ) → ℝ
:=
fun {d} u v => 1 - DPTheory.Paper15.dot u v ^ 2
```

### `DPTheory.Paper15.sinAngle` (`def`, L596)

```lean
def DPTheory.Paper15.sinAngle :
{d : ℕ} → (Fin d → ℝ) → (Fin d → ℝ) → ℝ
:=
fun {d} u v => √(DPTheory.Paper15.sinSqAngle u v)
```

### `DPTheory.Paper15.clipScalar` (`def`, L700)

```lean
def DPTheory.Paper15.clipScalar :
ℝ → ℝ → ℝ
:=
fun B z => max (-B) (min z B)
```

### `DPTheory.Paper15.clipL2` (`def`, L716)

```lean
def DPTheory.Paper15.clipL2 :
{d : ℕ} → ℝ → (Fin d → ℝ) → Fin d → ℝ
:=
fun {d} R x =>
  if DPTheory.Paper15.l2Norm x = 0 then 0 else min 1 (R / DPTheory.Paper15.l2Norm x) • x
```

### `DPTheory.Paper15.laplacePDFReal` (`def`, L795)

```lean
def DPTheory.Paper15.laplacePDFReal :
ℝ → ℝ → ℝ → ℝ
:=
fun μ b x => (2 * b)⁻¹ * Real.exp (-|x - μ| / b)
```

### `DPTheory.Paper15.laplaceMeasure` (`def`, L880)

```lean
def DPTheory.Paper15.laplaceMeasure :
ℝ → ℝ → MeasureTheory.Measure ℝ
:=
fun μ b =>
  MeasureTheory.volume.withDensity fun x => ENNReal.ofReal (DPTheory.Paper15.laplacePDFReal μ b x)
```

### `DPTheory.Paper15.laplaceMech` (`def`, L907)

```lean
def DPTheory.Paper15.laplaceMech :
{α : Type u_1} → (α → ℝ) → ℝ → α → MeasureTheory.Measure ℝ
:=
fun {α} q b x => DPTheory.Paper15.laplaceMeasure (q x) b
```

### `DPTheory.Paper15.l2LaplaceWeight` (`def`, L1061)

```lean
def DPTheory.Paper15.l2LaplaceWeight :
{k : ℕ} → (Fin k → ℝ) → ℝ → (Fin k → ℝ) → ℝ
:=
fun {k} μ b z => Real.exp (-DPTheory.Paper15.l2Norm (z - μ) / b)
```

### `DPTheory.Paper15.l2LaplaceNormConst` (`def`, L1079)

```lean
def DPTheory.Paper15.l2LaplaceNormConst :
ℕ → ℝ → ℝ
:=
fun k b => ∫ (z : Fin k → ℝ), DPTheory.Paper15.l2LaplaceWeight 0 b z
```

### `DPTheory.Paper15.l2BallLaplaceMeasure` (`def`, L1189)

```lean
def DPTheory.Paper15.l2BallLaplaceMeasure :
{k : ℕ} → (Fin k → ℝ) → ℝ → MeasureTheory.Measure (Fin k → ℝ)
:=
fun {k} μ b =>
  MeasureTheory.volume.withDensity fun z =>
    ENNReal.ofReal
      ((DPTheory.Paper15.l2LaplaceNormConst k b)⁻¹ * DPTheory.Paper15.l2LaplaceWeight μ b z)
```

### `DPTheory.Paper15.l2BallLaplaceMech` (`def`, L1212)

```lean
def DPTheory.Paper15.l2BallLaplaceMech :
{α : Type u_1} → {k : ℕ} → (α → Fin k → ℝ) → ℝ → α → MeasureTheory.Measure (Fin k → ℝ)
:=
fun {α} {k} q b x => DPTheory.Paper15.l2BallLaplaceMeasure (q x) b
```

### `DPTheory.Paper15.gaussianVecMech` (`def`, L1474)

```lean
def DPTheory.Paper15.gaussianVecMech :
{α : Type u_1} → {k : ℕ} → (α → Fin k → ℝ) → NNReal → α → MeasureTheory.Measure (Fin k → ℝ)
:=
fun {α} {k} q v x => MeasureTheory.Measure.pi fun j => ProbabilityTheory.gaussianReal (q x j) v
```

### `DPTheory.Paper15.adaptivePMFPi` (`def`, L2166)

```lean
def DPTheory.Paper15.adaptivePMFPi :
{α : Type u_1} →
  {β : Type u_2} → ((j : ℕ) → α → (Fin j → β) → PMF β) → (k : ℕ) → α → PMF (Fin k → β)
:=
fun {α} {β} P x x_1 =>
  Nat.brecOn (motive := fun x => α → PMF (Fin x → β)) x (DPTheory.Paper15.adaptivePMFPi._f P) x_1
```

### `DPTheory.Paper15.stdGaussPDF` (`def`, L2693)

```lean
def DPTheory.Paper15.stdGaussPDF :
ℝ → ℝ
:=
fun u => (√(2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2)
```

### `DPTheory.Paper15.stdGaussTail` (`def`, L2697)

```lean
def DPTheory.Paper15.stdGaussTail :
ℝ → ℝ
:=
fun a => ∫ (u : ℝ) in Set.Ioi a, DPTheory.Paper15.stdGaussPDF u
```

### `DPTheory.Paper15.truncB` (`def`, L3041)

```lean
def DPTheory.Paper15.truncB :
ℝ → ℝ
:=
fun θ => 2 * (1 + θ) * Real.log (16 * (1 + θ) / θ)
```

### `DPTheory.Paper15.truncObj` (`def`, L3403)

```lean
def DPTheory.Paper15.truncObj :
{d n : ℕ} → ℝ → ℝ → (Fin n → Fin d → ℝ) → (Fin d → Fin d → ℝ) → ℝ
:=
fun {d n} B R0 X M =>
  (↑n)⁻¹ * ∑ i, min (DPTheory.Paper15.quadForm (DPTheory.Paper15.clipL2 R0 (X i)) M) B
```

### `DPTheory.Paper15.DetectSet` (`def`, L3517)

```lean
def DPTheory.Paper15.DetectSet :
(d : ℕ) → ℕ → Set (Fin d → Fin d → ℝ)
:=
fun d s =>
  if s = 1 then {M | ∃ j, M = DPTheory.Paper15.outerProd (Pi.single j 1) (Pi.single j 1)}
  else {M | DPTheory.Paper15.InKs d s M}
```

### `DPTheory.Paper15.truncDetectStat` (`def`, L3551)

```lean
def DPTheory.Paper15.truncDetectStat :
{d n : ℕ} → ℕ → ℝ → ℝ → (Fin n → Fin d → ℝ) → ℝ
:=
fun {d n} s B R0 X =>
  sSup {r | ∃ M ∈ DPTheory.Paper15.DetectSet d s, r = DPTheory.Paper15.truncObj B R0 X M}
```

### `DPTheory.Paper15.truncSDPNoisyScore` (`def`, L3674)

```lean
def DPTheory.Paper15.truncSDPNoisyScore :
{d n : ℕ} → ((Fin n → Fin d → ℝ) → ℝ) → ℝ → ℝ → (Fin n → Fin d → ℝ) → MeasureTheory.Measure ℝ
:=
fun {d n} T_hat B ε X => DPTheory.Paper15.laplaceMech T_hat (6 / 5 * B / (↑n * ε)) X
```

### `DPTheory.Paper15.truncSDPDetectMech` (`def`, L3679)

```lean
def DPTheory.Paper15.truncSDPDetectMech :
{d n : ℕ} → ((Fin n → Fin d → ℝ) → ℝ) → ℝ → ℝ → ℝ → (Fin n → Fin d → ℝ) → MeasureTheory.Measure Bool
:=
fun {d n} T_hat B θ ε X =>
  MeasureTheory.Measure.map (fun t => decide (1 + θ / 2 ≤ t))
    (DPTheory.Paper15.truncSDPNoisyScore T_hat B ε X)
```

### `DPTheory.Paper15.restrictVec` (`def`, L4035)

```lean
def DPTheory.Paper15.restrictVec :
{d : ℕ} → Finset (Fin d) → (Fin d → ℝ) → Fin d → ℝ
:=
fun {d} S v j => if j ∈ S then v j else 0
```

### `DPTheory.Paper15.IsTopK` (`def`, L4046)

```lean
def DPTheory.Paper15.IsTopK :
{d : ℕ} → Finset (Fin d) → ℕ → (Fin d → ℝ) → Prop
:=
fun {d} S k f => S.card = k ∧ ∀ j ∈ S, ∀ j' ∉ S, f j' ≤ f j
```

### `DPTheory.Paper15.powerIterate` (`def`, L4369)

```lean
def DPTheory.Paper15.powerIterate :
{d m : ℕ} → ℝ → (Fin d → ℝ) → (Fin m → Fin d → ℝ) → Fin d → ℝ
:=
fun {d m} B w D j =>
  (↑m)⁻¹ * ∑ i, DPTheory.Paper15.clipScalar B (D i j * DPTheory.Paper15.dot (D i) w) - w j
```

### `DPTheory.Paper15.expPartitionSubset` (`def`, L4446)

```lean
def DPTheory.Paper15.expPartitionSubset :
{α : Type u_1} → {Ω : Type u_2} → [DecidableEq Ω] → Finset Ω → ℝ → (α → Ω → ℝ) → α → ℝ
:=
fun {α} {Ω} [DecidableEq Ω] S c u x => ∑ ω ∈ S, Real.exp (c * u x ω)
```

### `DPTheory.Paper15.expMechSubsetPMF` (`def`, L4456)

```lean
def DPTheory.Paper15.expMechSubsetPMF :
{α : Type u_1} →
  {Ω : Type u_2} →
    [Fintype Ω] → [DecidableEq Ω] → (S : Finset Ω) → S.Nonempty → (α → Ω → ℝ) → ℝ → ℝ → α → PMF Ω
:=
fun {α} {Ω} [Fintype Ω] [DecidableEq Ω] S hS u Δ ε x =>
  PMF.ofFintype
    (fun ω =>
      if ω ∈ S then
        ENNReal.ofReal
          (Real.exp (ε / (2 * Δ) * u x ω) / DPTheory.Paper15.expPartitionSubset S (ε / (2 * Δ)) u x)
      else 0)
    ⋯
```

### `DPTheory.Paper15.remainingIndices` (`def`, L4558)

```lean
def DPTheory.Paper15.remainingIndices :
{d j : ℕ} → (Fin j → Fin d) → Finset (Fin d)
:=
fun {d j} h => Finset.univ \ Finset.image h Finset.univ
```

### `DPTheory.Paper15.peelStepPMF` (`def`, L4574)

```lean
def DPTheory.Paper15.peelStepPMF :
{α : Type u_1} →
  {d : ℕ} → [NeZero d] → (α → Fin d → ℝ) → ℝ → ℝ → (j : ℕ) → α → (Fin j → Fin d) → PMF (Fin d)
:=
fun {α} {d} [NeZero d] score Δ ε0 j x h =>
  if hj : j < d then
    DPTheory.Paper15.expMechSubsetPMF (DPTheory.Paper15.remainingIndices h) ⋯ score Δ ε0 x
  else PMF.pure ⟨0, ⋯⟩
```

### `DPTheory.Paper15.peelNoReplPMF` (`def`, L4583)

```lean
def DPTheory.Paper15.peelNoReplPMF :
{α : Type u_1} → {d : ℕ} → [NeZero d] → (α → Fin d → ℝ) → ℝ → ℝ → (k : ℕ) → α → PMF (Fin k → Fin d)
:=
fun {α} {d} [NeZero d] score Δ ε0 k x =>
  DPTheory.Paper15.adaptivePMFPi (DPTheory.Paper15.peelStepPMF score Δ ε0) k x
```

### `DPTheory.Paper15.plackettLuceWeight` (`def`, L4687)

```lean
def DPTheory.Paper15.plackettLuceWeight :
{d k : ℕ} → Finset (Fin d) → (Fin d → ℝ) → (Fin k → Fin d) → ℝ
:=
fun {d k} S w sel => ∏ r, w (sel r) / ∑ i ∈ S \ Finset.image sel {s | s < r}, w i
```

### `DPTheory.Paper15.expProbMeasure` (`def`, L4805)

```lean
def DPTheory.Paper15.expProbMeasure :
ℝ → MeasureTheory.Measure ℝ
:=
fun w =>
  MeasureTheory.volume.withDensity fun t =>
    if 0 < t then ENNReal.ofReal (w * Real.exp (-(w * t))) else 0
```

### `DPTheory.Paper15.orderedTopKExpEvent` (`def`, L4903)

```lean
def DPTheory.Paper15.orderedTopKExpEvent :
{d k : ℕ} → Finset (Fin d) → ℝ → (Fin k → Fin d) → Set (Fin d → ℝ)
:=
fun {d k} S a sel =>
  {u |
    (∀ i ∈ S, a < u i) ∧
      (∀ (r₁ r₂ : Fin k), r₁ < r₂ → u (sel r₁) < u (sel r₂)) ∧
        ∀ (r : Fin k), ∀ i ∈ S, i ∉ Finset.image sel Finset.univ → u (sel r) < u i}
```

### `DPTheory.Paper15.embedSelected` (`def`, L6118)

```lean
def DPTheory.Paper15.embedSelected :
{d k : ℕ} → (Fin k → Fin d) → (Fin k → ℝ) → Fin d → ℝ
:=
fun {d k} sel z j => ∑ r, if sel r = j then z r else 0
```

### `DPTheory.Paper15.normalizeOrE0` (`def`, L6134)

```lean
def DPTheory.Paper15.normalizeOrE0 :
{d : ℕ} → [NeZero d] → (Fin d → ℝ) → Fin d → ℝ
:=
fun {d} [NeZero d] u =>
  if DPTheory.Paper15.l2Norm u = 0 then Pi.single 0 1 else (DPTheory.Paper15.l2Norm u)⁻¹ • u
```

### `DPTheory.Paper15.extractLastVec` (`def`, L6161)

```lean
def DPTheory.Paper15.extractLastVec :
{d : ℕ} → [NeZero d] → {j : ℕ} → (Fin j → Fin d → ℝ) → Fin d → ℝ
:=
fun {d} [NeZero d] x x_1 =>
  match (motive := (x : ℕ) → (Fin x → Fin d → ℝ) → Fin d → ℝ) x, x_1 with
  | 0, x => Pi.single ⟨0, ⋯⟩ 1
  | n.succ, h => h (Fin.last n)
```

### `DPTheory.Paper15.gsppmInitScore` (`def`, L6203)

```lean
def DPTheory.Paper15.gsppmInitScore :
{d m : ℕ} → ℝ → (Fin m → Fin d → ℝ) → Fin d → ℝ
:=
fun {d m} B0 D j => (↑m)⁻¹ * ∑ i, min (D i j ^ 2) B0
```

### `DPTheory.Paper15.gsppmInitMeasure` (`def`, L6239)

```lean
def DPTheory.Paper15.gsppmInitMeasure :
{d m : ℕ} → [NeZero d] → ℝ → ℝ → (Fin m → Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ)
:=
fun {d m} [NeZero d] B0 ε D =>
  MeasureTheory.Measure.map (fun j => Pi.single j 1)
    (DPTheory.expMechPMF (DPTheory.Paper15.gsppmInitScore B0) (B0 / ↑m) ε D).toMeasure
```

### `DPTheory.Paper15.gsppmApproxStepMeasure` (`def`, L6296)

```lean
def DPTheory.Paper15.gsppmApproxStepMeasure :
{d m : ℕ} →
  [NeZero d] → ℕ → ℝ → ℝ → ℝ → (Fin m → Fin d → ℝ) → (Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ)
:=
fun {d m} [NeZero d] k B ε δ D w =>
  let Δinf := 2 * B / ↑m;
  have εpeel := ε / (4 * √(↑k * Real.log (1 / δ)));
  have peelPMF :=
    DPTheory.Paper15.peelNoReplPMF (fun X idx => |DPTheory.Paper15.powerIterate B w X idx|) Δinf
      εpeel k D;
  let σ := 4 * Δinf * √(↑k * Real.log (1 / δ)) / ε;
  have v := Nonneg.mk (σ ^ 2) ⋯;
  have gaussStage := fun sel =>
    DPTheory.Paper15.gaussianVecMech (fun X r => DPTheory.Paper15.powerIterate B w X (sel r)) v D;
  MeasureTheory.Measure.map
    (fun p => DPTheory.Paper15.normalizeOrE0 (DPTheory.Paper15.embedSelected p.1 p.2))
    (peelPMF.toMeasure.compProd (ProbabilityTheory.Kernel.ofFunOfCountable gaussStage))
```

### `DPTheory.Paper15.gsppmPureStepMeasure` (`def`, L6361)

```lean
def DPTheory.Paper15.gsppmPureStepMeasure :
{d m : ℕ} →
  [NeZero d] → ℕ → ℝ → ℝ → (Fin m → Fin d → ℝ) → (Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ)
:=
fun {d m} [NeZero d] k B ε D w =>
  have Δinf := 2 * B / ↑m;
  have εpeel := ε / (2 * ↑k);
  have peelPMF :=
    DPTheory.Paper15.peelNoReplPMF (fun X idx => |DPTheory.Paper15.powerIterate B w X idx|) Δinf
      εpeel k D;
  have bLap := 2 * (√↑k * Δinf) / ε;
  have lapStage := fun sel =>
    DPTheory.Paper15.l2BallLaplaceMech (fun X r => DPTheory.Paper15.powerIterate B w X (sel r)) bLap
      D;
  MeasureTheory.Measure.map
    (fun p => DPTheory.Paper15.normalizeOrE0 (DPTheory.Paper15.embedSelected p.1 p.2))
    (peelPMF.toMeasure.compProd (ProbabilityTheory.Kernel.ofFunOfCountable lapStage))
```

### `DPTheory.Paper15.gsppmScheduleK` (`def`, L6424)

```lean
def DPTheory.Paper15.gsppmScheduleK :
ℕ → ℕ → ℕ → ℕ
:=
fun s T r => if r = 0 then 1 else if r ≤ T then min s (8 * 4 ^ (r - 1)) else s
```

### `DPTheory.Paper15.gsppmStageKernel` (`def`, L6442)

```lean
def DPTheory.Paper15.gsppmStageKernel :
{d : ℕ} →
  [NeZero d] →
    (s : ℕ) →
      ℕ →
        1 ≤ s →
          s ≤ d →
            (sz : ℕ → ℕ) →
              (ℕ → ℝ) →
                ℝ →
                  ℝ →
                    (r : ℕ) →
                      (Fin (sz r) → Fin d → ℝ) →
                        ProbabilityTheory.Kernel (Fin r → Fin d → ℝ) (Fin d → ℝ)
:=
fun {d} [NeZero d] s T hs1 hsd sz B ε δ r D =>
  if r = 0 then
    ProbabilityTheory.Kernel.const (Fin r → Fin d → ℝ) (DPTheory.Paper15.gsppmInitMeasure (B r) ε D)
  else
    {
      toFun := fun h =>
        DPTheory.Paper15.gsppmApproxStepMeasure (DPTheory.Paper15.gsppmScheduleK s T r) (B r) ε δ D
          (DPTheory.Paper15.extractLastVec h),
      measurable' := ⋯ }
```

### `DPTheory.Paper15.gsppmEstimator` (`def`, L6464)

```lean
def DPTheory.Paper15.gsppmEstimator :
{n d : ℕ} →
  [NeZero d] →
    (s T : ℕ) →
      1 ≤ s →
        s ≤ d →
          (sz : ℕ → ℕ) →
            ((r : Fin (T + 2)) × Fin (sz ↑r) ↪ Fin n) →
              (ℕ → ℝ) → ℝ → ℝ → (Fin n → Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ)
:=
fun {n d} [NeZero d] s T hs1 hsd sz slot B ε δ X =>
  MeasureTheory.Measure.map (fun hist => hist (Fin.last (T + 1)))
    (DPTheory.adaptivePi
      (fun j D =>
        DPTheory.Paper15.gsppmStageKernel s T hs1 hsd sz B ε δ j
          (if hj : j < T + 2 then fun i => D (slot ⟨⟨j, hj⟩, i⟩) else fun x x_1 => 0))
      (T + 2) X)
```

### `DPTheory.Paper15.pureGsppmStageKernel` (`def`, L6513)

```lean
def DPTheory.Paper15.pureGsppmStageKernel :
{d : ℕ} →
  [NeZero d] →
    (s : ℕ) →
      ℕ →
        1 ≤ s →
          s ≤ d →
            (sz : ℕ → ℕ) →
              (∀ (r : ℕ), 0 < sz r) →
                (B : ℕ → ℝ) →
                  (∀ (r : ℕ), 0 < B r) →
                    {ε : ℝ} →
                      0 < ε →
                        (r : ℕ) →
                          (Fin (sz r) → Fin d → ℝ) →
                            ProbabilityTheory.Kernel (Fin r → Fin d → ℝ) (Fin d → ℝ)
:=
fun {d} [NeZero d] s T hs1 hsd sz hsz B hB {ε} hε r D =>
  if r = 0 then
    ProbabilityTheory.Kernel.const (Fin r → Fin d → ℝ) (DPTheory.Paper15.gsppmInitMeasure (B r) ε D)
  else
    {
      toFun := fun h =>
        DPTheory.Paper15.gsppmPureStepMeasure (DPTheory.Paper15.gsppmScheduleK s T r) (B r) ε D
          (DPTheory.Paper15.extractLastVec h),
      measurable' := ⋯ }
```

### `DPTheory.Paper15.pureGsppmEstimator` (`def`, L6538)

```lean
def DPTheory.Paper15.pureGsppmEstimator :
{n d : ℕ} →
  [NeZero d] →
    (s T : ℕ) →
      1 ≤ s →
        s ≤ d →
          (sz : ℕ → ℕ) →
            (∀ (r : ℕ), 0 < sz r) →
              ((r : Fin (T + 2)) × Fin (sz ↑r) ↪ Fin n) →
                (B : ℕ → ℝ) →
                  (∀ (r : ℕ), 0 < B r) →
                    {ε : ℝ} → 0 < ε → (Fin n → Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ)
:=
fun {n d} [NeZero d] s T hs1 hsd sz hsz slot B hB {ε} hε X =>
  MeasureTheory.Measure.map (fun hist => hist (Fin.last (T + 1)))
    (DPTheory.adaptivePi
      (fun j D =>
        DPTheory.Paper15.pureGsppmStageKernel s T hs1 hsd sz hsz B hB hε j
          (if hj : j < T + 2 then fun i => D (slot ⟨⟨j, hj⟩, i⟩) else fun x x_1 => 0))
      (T + 2) X)
```

### `DPTheory.Paper15.densePowerIterate` (`def`, L6582)

```lean
def DPTheory.Paper15.densePowerIterate :
{d m : ℕ} → ℝ → ℝ → (Fin d → ℝ) → (Fin m → Fin d → ℝ) → Fin d → ℝ
:=
fun {d m} Rrow Bsc w D j =>
  (↑m)⁻¹ *
      ∑ i,
        DPTheory.Paper15.clipScalar Bsc (DPTheory.Paper15.dot (D i) w) *
          DPTheory.Paper15.clipL2 Rrow (D i) j -
    w j
```

### `DPTheory.Paper15.denseWarmStartStepMeasure` (`def`, L6655)

```lean
def DPTheory.Paper15.denseWarmStartStepMeasure :
{d m : ℕ} →
  [NeZero d] → ℝ → ℝ → ℝ → ℝ → (Fin m → Fin d → ℝ) → (Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ)
:=
fun {d m} [NeZero d] Rrow Bsc ε δ D w =>
  let Δ₂ := 2 * Rrow * Bsc / ↑m;
  let σ := 2 * Δ₂ * √(Real.log (1 / δ)) / ε;
  have v := Nonneg.mk (σ ^ 2) ⋯;
  MeasureTheory.Measure.map DPTheory.Paper15.normalizeOrE0
    (DPTheory.Paper15.gaussianVecMech (DPTheory.Paper15.densePowerIterate Rrow Bsc w) v D)
```

### `DPTheory.Paper15.hybridSelScore` (`def`, L6706)

```lean
def DPTheory.Paper15.hybridSelScore :
{d m : ℕ} → ℝ → (Fin 2 → Fin d → ℝ) → (Fin m → Fin d → ℝ) → Fin 2 → ℝ
:=
fun {d m} Bsel cand D r => (↑m)⁻¹ * ∑ i, min (DPTheory.Paper15.dot (cand r) (D i) ^ 2) Bsel
```

### `DPTheory.Paper15.hybridSelMeasure` (`def`, L6744)

```lean
def DPTheory.Paper15.hybridSelMeasure :
{d m : ℕ} → ℝ → ℝ → (Fin 2 → Fin d → ℝ) → (Fin m → Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ)
:=
fun {d m} Bsel ε cand D =>
  MeasureTheory.Measure.map cand
    (DPTheory.expMechPMF (DPTheory.Paper15.hybridSelScore Bsel cand) (Bsel / ↑m) ε D).toMeasure
```

### `DPTheory.Paper15.hybridGsppmStageKernel` (`def`, L6838)

```lean
def DPTheory.Paper15.hybridGsppmStageKernel :
{d : ℕ} →
  [NeZero d] →
    (s : ℕ) →
      ℕ →
        (R : ℕ) →
          1 ≤ s →
            s ≤ d →
              1 ≤ R →
                (sz : ℕ → ℕ) →
                  (ℕ → ℝ) →
                    ℝ →
                      ℝ →
                        ℝ →
                          ℝ →
                            ℝ →
                              (Fin d → ℝ) →
                                (r : ℕ) →
                                  (Fin (sz r) → Fin d → ℝ) →
                                    ProbabilityTheory.Kernel (Fin r → Fin d → ℝ) (Fin d → ℝ)
:=
fun {d} [NeZero d] s T R hs1 hsd hR sz B Rrow Bsc Bsel ε δ w0_dense r D =>
  if r ≤ T then DPTheory.Paper15.gsppmStageKernel s T hs1 hsd sz B ε δ r D
  else
    if r = T + 1 then
      ProbabilityTheory.Kernel.const (Fin r → Fin d → ℝ)
        (DPTheory.Paper15.denseWarmStartStepMeasure Rrow Bsc ε δ D w0_dense)
    else
      if r ≤ T + R then
        {
          toFun := fun h =>
            DPTheory.Paper15.denseWarmStartStepMeasure Rrow Bsc ε δ D
              (DPTheory.Paper15.extractLastVec h),
          measurable' := ⋯ }
      else
        if hr : r = T + R + 1 then
          {
            toFun := fun h =>
              DPTheory.Paper15.hybridSelMeasure Bsel ε
                (fun a => if a = 0 then h ⟨T, ⋯⟩ else h ⟨T + R, ⋯⟩) D,
            measurable' := ⋯ }
        else
          {
            toFun := fun h =>
              DPTheory.Paper15.gsppmApproxStepMeasure s (B r) ε δ D
                (DPTheory.Paper15.extractLastVec h),
            measurable' := ⋯ }
```

### `DPTheory.Paper15.hybridGsppmEstimator` (`def`, L6901)

```lean
def DPTheory.Paper15.hybridGsppmEstimator :
{n d : ℕ} →
  [NeZero d] →
    (s T R : ℕ) →
      1 ≤ s →
        s ≤ d →
          1 ≤ R →
            (sz : ℕ → ℕ) →
              ((r : Fin (T + R + 3)) × Fin (sz ↑r) ↪ Fin n) →
                (ℕ → ℝ) →
                  ℝ →
                    ℝ →
                      ℝ →
                        ℝ →
                          ℝ → (Fin d → ℝ) → (Fin n → Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ)
:=
fun {n d} [NeZero d] s T R hs1 hsd hR sz slot B Rrow Bsc Bsel ε δ w0_dense X =>
  MeasureTheory.Measure.map (fun hist => hist (Fin.last (T + R + 2)))
    (DPTheory.adaptivePi
      (fun j D =>
        DPTheory.Paper15.hybridGsppmStageKernel s T R hs1 hsd hR sz B Rrow Bsc Bsel ε δ w0_dense j
          (if hj : j < T + R + 3 then fun i => D (slot ⟨⟨j, hj⟩, i⟩) else fun x x_1 => 0))
      (T + R + 3) X)
```

### `DPTheory.Paper15.unifSphereInitMeasure` (`def`, L6962)

```lean
def DPTheory.Paper15.unifSphereInitMeasure :
(d : ℕ) → [NeZero d] → MeasureTheory.Measure (Fin d → ℝ)
:=
fun d [NeZero d] =>
  MeasureTheory.Measure.map DPTheory.Paper15.normalizeOrE0
    (MeasureTheory.Measure.pi fun x => ProbabilityTheory.gaussianReal 0 1)
```

### `DPTheory.Paper15.hybridGsppmRandInitEstimator` (`def`, L7076)

```lean
def DPTheory.Paper15.hybridGsppmRandInitEstimator :
{n d : ℕ} →
  [NeZero d] →
    (s T R : ℕ) →
      1 ≤ s →
        s ≤ d →
          1 ≤ R →
            (sz : ℕ → ℕ) →
              ((r : Fin (T + R + 3)) × Fin (sz ↑r) ↪ Fin n) →
                (ℕ → ℝ) →
                  ℝ →
                    ℝ →
                      ℝ →
                        ℝ →
                          ℝ →
                            MeasureTheory.Measure (Fin d → ℝ) →
                              (Fin n → Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ)
:=
fun {n d} [NeZero d] s T R hs1 hsd hR sz slot B Rrow Bsc Bsel ε δ μ_init X =>
  μ_init.bind fun w0_dense =>
    DPTheory.Paper15.hybridGsppmEstimator s T R hs1 hsd hR sz slot B Rrow Bsc Bsel ε δ w0_dense X
```

### `DPTheory.Paper15.gsppmFloorBatchSizes` (`def`, L9659)

```lean
def DPTheory.Paper15.gsppmFloorBatchSizes :
ℕ → ℕ → ℕ → ℕ
:=
fun n T r =>
  if r = 0 then n / 4
  else if r ≤ T then ⌊↑n / 2 * (3 / 8 * 4⁻¹ ^ (r - 1) + 1 / (2 * ↑T))⌋₊ else n / 4
```

### `DPTheory.Paper15.majorityBallSelectAux` (`def`, L10404)

```lean
def DPTheory.Paper15.majorityBallSelectAux :
{d M : ℕ} → [NeZero d] → ℝ → (k : ℕ) → k ≤ M → (Fin M → Fin d → ℝ) → Fin d → ℝ
:=
fun {d M} [NeZero d] α x x_1 x_2 =>
  Nat.brecOn (motive := fun x => x ≤ M → (Fin M → Fin d → ℝ) → Fin d → ℝ) x
    (DPTheory.Paper15.majorityBallSelectAux._f α) x_1 x_2
```

### `DPTheory.Paper15.majorityBallSelect` (`def`, L10415)

```lean
def DPTheory.Paper15.majorityBallSelect :
{d M : ℕ} → [NeZero d] → ℝ → (Fin M → Fin d → ℝ) → Fin d → ℝ
:=
fun {d M} [NeZero d] α vhat => DPTheory.Paper15.majorityBallSelectAux α M ⋯ vhat
```

### `DPTheory.Paper15.boostedMajorityEstimator` (`def`, L10512)

```lean
def DPTheory.Paper15.boostedMajorityEstimator :
{n d M : ℕ} →
  [NeZero d] →
    (m : ℕ) →
      (Fin M × Fin m ↪ Fin n) →
        ((Fin m → Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ)) →
          ℝ → (Fin n → Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ)
:=
fun {n d M} [NeZero d] m slot base α X =>
  MeasureTheory.Measure.map (DPTheory.Paper15.majorityBallSelect α)
    (MeasureTheory.Measure.pi fun r => base fun i => X (slot (r, i)))
```

### `DPTheory.Paper15.riemannianSpike` (`def`, L10964)

```lean
def DPTheory.Paper15.riemannianSpike :
{d s : ℕ} → s ≤ d → (Fin (s - 1) → ℝ) → Fin d → ℝ
:=
fun {d s} _hs_le u j =>
  if _h0 : ↑j = 0 then √(1 - DPTheory.Paper15.normSq u)
  else if _hlt : ↑j < s then u ⟨↑j - 1, ⋯⟩ else 0
```

### `DPTheory.Paper15.cosineSqPrior` (`def`, L11258)

```lean
def DPTheory.Paper15.cosineSqPrior :
ℝ → ℝ → ℝ
:=
fun γ t => 1 / γ * Real.cos (Real.pi * t / (2 * γ)) ^ 2
```

### `DPTheory.Paper15.cosineSqPriorDeriv` (`def`, L11262)

```lean
def DPTheory.Paper15.cosineSqPriorDeriv :
ℝ → ℝ → ℝ
:=
fun γ t => -(Real.pi / γ ^ 2) * Real.cos (Real.pi * t / (2 * γ)) * Real.sin (Real.pi * t / (2 * γ))
```

### `DPTheory.Paper15.riemannianTangentVec` (`def`, L11388)

```lean
def DPTheory.Paper15.riemannianTangentVec :
{d s : ℕ} → s ≤ d → (Fin (s - 1) → ℝ) → (Fin (s - 1) → ℝ) → Fin d → ℝ
:=
fun {d s} _hs_le u uhat j =>
  if _h0 : ↑j = 0 then -DPTheory.Paper15.dot u (uhat - u) / √(1 - DPTheory.Paper15.normSq u)
  else if hlt : ↑j < s then (uhat - u) ⟨↑j - 1, ⋯⟩ else 0
```

### `DPTheory.Paper15.riemannianUHat` (`def`, L12057)

```lean
def DPTheory.Paper15.riemannianUHat :
{d s : ℕ} → 2 ≤ s → s ≤ d → (Fin d → ℝ) → Fin (s - 1) → ℝ
:=
fun {d s} hs2 hsd vhat =>
  have sgn := if 0 ≤ vhat ⟨0, ⋯⟩ then 1 else -1;
  DPTheory.Paper15.clipL2 (1 / 2) fun k => sgn * vhat ⟨↑k + 1, ⋯⟩
```

### `DPTheory.Paper15.scoreAttackVal` (`def`, L12119)

```lean
def DPTheory.Paper15.scoreAttackVal :
{d s : ℕ} → 2 ≤ s → s ≤ d → ℝ → (Fin (s - 1) → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → ℝ
:=
fun {d s} hs2 hsd θ u x vhat =>
  θ / (1 + θ) * DPTheory.Paper15.dot x (DPTheory.Paper15.riemannianSpike hsd u) *
    DPTheory.Paper15.dot x
      (DPTheory.Paper15.riemannianTangentVec hsd u (DPTheory.Paper15.riemannianUHat hs2 hsd vhat))
```

### `DPTheory.Paper15.cosineSqPrior1D` (`def`, L12167)

```lean
def DPTheory.Paper15.cosineSqPrior1D :
ℝ → MeasureTheory.Measure ℝ
:=
fun γ =>
  MeasureTheory.volume.withDensity fun t =>
    if t ∈ Set.Icc (-γ) γ then ENNReal.ofReal (DPTheory.Paper15.cosineSqPrior γ t) else 0
```

### `DPTheory.Paper15.cosineSqPriorPi` (`def`, L12199)

```lean
def DPTheory.Paper15.cosineSqPriorPi :
(s : ℕ) → ℝ → MeasureTheory.Measure (Fin (s - 1) → ℝ)
:=
fun s γ => MeasureTheory.Measure.pi fun x => DPTheory.Paper15.cosineSqPrior1D γ
```

### `DPTheory.Paper15.scoreLawOrig` (`def`, L12349)

```lean
def DPTheory.Paper15.scoreLawOrig :
{n d s : ℕ} →
  2 ≤ s →
    s ≤ d →
      ℝ →
        MeasureTheory.Measure (Fin (s - 1) → ℝ) →
          ((Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ)) →
            ((Fin n → Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ)) →
              Fin n → MeasureTheory.Measure ℝ
:=
fun {n d s} hs2 hsd θ π_u P_sample M i =>
  π_u.bind fun u =>
    (MeasureTheory.Measure.pi fun x => P_sample (DPTheory.Paper15.riemannianSpike hsd u)).bind
      fun X =>
      MeasureTheory.Measure.map (fun vhat => DPTheory.Paper15.scoreAttackVal hs2 hsd θ u (X i) vhat)
        (M X)
```

### `DPTheory.Paper15.scoreLawResamp` (`def`, L12359)

```lean
def DPTheory.Paper15.scoreLawResamp :
{n d s : ℕ} →
  2 ≤ s →
    s ≤ d →
      ℝ →
        MeasureTheory.Measure (Fin (s - 1) → ℝ) →
          ((Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ)) →
            ((Fin n → Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ)) → MeasureTheory.Measure ℝ
:=
fun {n d s} hs2 hsd θ π_u P_sample M =>
  π_u.bind fun u =>
    ((MeasureTheory.Measure.pi fun x => P_sample (DPTheory.Paper15.riemannianSpike hsd u)).prod
          (P_sample (DPTheory.Paper15.riemannianSpike hsd u))).bind
      fun p =>
      MeasureTheory.Measure.map (fun vhat => DPTheory.Paper15.scoreAttackVal hs2 hsd θ u p.2 vhat)
        (M p.1)
```

### `DPTheory.Paper15.spikedCovMat` (`def`, L12903)

```lean
def DPTheory.Paper15.spikedCovMat :
{d : ℕ} → ℝ → (Fin d → ℝ) → Fin d → Fin d → ℝ
:=
fun {d} θ v i j => (if i = j then 1 else 0) + θ * v i * v j
```

### `DPTheory.Paper15.spikedCovInvMat` (`def`, L12907)

```lean
def DPTheory.Paper15.spikedCovInvMat :
{d : ℕ} → ℝ → (Fin d → ℝ) → Fin d → Fin d → ℝ
:=
fun {d} θ v i j => (if i = j then 1 else 0) - θ / (1 + θ) * v i * v j
```

### `DPTheory.Paper15.liftedPackingVec` (`def`, L13005)

```lean
def DPTheory.Paper15.liftedPackingVec :
{d : ℕ} → 1 ≤ d → ℝ → (Fin (d - 1) → ℝ) → Fin d → ℝ
:=
fun {d} hd α u j => if h0 : ↑j = 0 then √(1 - 64 * α ^ 2) else 8 * α * u ⟨↑j - 1, ⋯⟩
```

### `DPTheory.Paper15.quarterNetDetectStat` (`def`, L13912)

```lean
def DPTheory.Paper15.quarterNetDetectStat :
{n d N : ℕ} → [NeZero N] → (Fin N → Fin d → ℝ) → ℝ → (Fin n → Fin d → ℝ) → ℝ
:=
fun {n d N} [NeZero N] net B X =>
  Finset.univ.sup' ⋯ fun a => (↑n)⁻¹ * ∑ i, min (DPTheory.Paper15.dot (net a) (X i) ^ 2) B
```

### `DPTheory.Paper15.quarterNetDetectMech` (`def`, L13969)

```lean
def DPTheory.Paper15.quarterNetDetectMech :
{n d N : ℕ} →
  [NeZero N] → (Fin N → Fin d → ℝ) → ℝ → ℝ → ℝ → (Fin n → Fin d → ℝ) → MeasureTheory.Measure Bool
:=
fun {n d N} [NeZero N] net B θ ε X =>
  MeasureTheory.Measure.map (fun t => decide (1 + 7 / 16 * θ ≤ t))
    (DPTheory.Paper15.laplaceMech (DPTheory.Paper15.quarterNetDetectStat net B) (B / (↑n * ε)) X)
```

### `DPTheory.Paper15.tournamentOrthoA` (`def`, L14954)

```lean
def DPTheory.Paper15.tournamentOrthoA :
{d : ℕ} → (Fin d → ℝ) → (Fin d → ℝ) → Fin d → ℝ
:=
fun {d} u w => (DPTheory.Paper15.l2Norm (u - w))⁻¹ • (u - w)
```

### `DPTheory.Paper15.tournamentOrthoB` (`def`, L14958)

```lean
def DPTheory.Paper15.tournamentOrthoB :
{d : ℕ} → (Fin d → ℝ) → (Fin d → ℝ) → Fin d → ℝ
:=
fun {d} u w => (DPTheory.Paper15.l2Norm (u + w))⁻¹ • (u + w)
```

### `DPTheory.Paper15.tournamentStat` (`def`, L14962)

```lean
def DPTheory.Paper15.tournamentStat :
{d : ℕ} → (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → ℝ
:=
fun {d} u w x =>
  (DPTheory.Paper15.dot u x ^ 2 - DPTheory.Paper15.dot w x ^ 2) /
    (2 * DPTheory.Paper15.sinAngle u w)
```

### `DPTheory.Paper15.tournamentPairAvg` (`def`, L15121)

```lean
def DPTheory.Paper15.tournamentPairAvg :
{n d : ℕ} → ℝ → (Fin d → ℝ) → (Fin d → ℝ) → (Fin n → Fin d → ℝ) → ℝ
:=
fun {n d} B u w X =>
  1 / ↑n * ∑ i, DPTheory.Paper15.clipScalar B (DPTheory.Paper15.tournamentStat u w (X i))
```

### `DPTheory.Paper15.tournamentScore` (`def`, L15126)

```lean
def DPTheory.Paper15.tournamentScore :
{n d N : ℕ} →
  ℝ →
    (Fin N → Fin d → ℝ) →
      (elig : Fin N → Finset (Fin N)) →
        (∀ (a : Fin N), (elig a).Nonempty) → (Fin n → Fin d → ℝ) → Fin N → ℝ
:=
fun {n d N} B net elig helig X a =>
  (elig a).inf' ⋯ fun b => DPTheory.Paper15.tournamentPairAvg B (net a) (net b) X
```

### `DPTheory.Paper15.risingFact` (`def`, L15633)

```lean
def DPTheory.Paper15.risingFact :
ℝ → ℕ → ℝ
:=
fun a m => ∏ i ∈ Finset.range m, (a + ↑i)
```

### `DPTheory.Paper15.fallingFact` (`def`, L15637)

```lean
def DPTheory.Paper15.fallingFact :
ℕ → ℕ → ℕ
:=
fun n j => ∏ i ∈ Finset.range j, (n - i)
```

### `DPTheory.Paper15.rfCoeff` (`def`, L15921)

```lean
def DPTheory.Paper15.rfCoeff :
ℝ → ℕ → ℝ
:=
fun a k => DPTheory.Paper15.risingFact a k / ↑k.factorial
```

### `DPTheory.Paper15.tensorCoeffSum` (`def`, L15982)

```lean
def DPTheory.Paper15.tensorCoeffSum :
ℕ → ℕ → ℝ
:=
fun n m =>
  ∑ r ∈ Fintype.piFinset fun x => Finset.range (m + 1) with ∑ i, r i = m,
    ∏ i, DPTheory.Paper15.rfCoeff (1 / 2) (r i)
```

### `DPTheory.Paper15.stirling2` (`def`, L16073)

```lean
def DPTheory.Paper15.stirling2 :
ℕ → ℕ → ℕ
:=
fun x x_1 => Nat.brecOn (motive := fun x => ℕ → ℕ) x DPTheory.Paper15.stirling2._f x_1
```

### `DPTheory.Paper15.rademacherSign` (`def`, L16388)

```lean
def DPTheory.Paper15.rademacherSign :
Bool → ℝ
:=
fun b => if b = true then 1 else -1
```

### `DPTheory.Paper15.oddDoubleFact` (`def`, L16391)

```lean
def DPTheory.Paper15.oddDoubleFact :
ℕ → ℕ
:=
fun m => ∏ i ∈ Finset.range m, (2 * i + 1)
```

### `DPTheory.Paper15.sparseRademacherVec` (`def`, L16625)

```lean
def DPTheory.Paper15.sparseRademacherVec :
{d : ℕ} → ℕ → Finset (Fin d) → (Fin d → Bool) → Fin d → ℝ
:=
fun {d} s S τ j => if j ∈ S then DPTheory.Paper15.rademacherSign (τ j) / √↑s else 0
```

### `DPTheory.Paper15.sparseRademacherOverlapMoment` (`def`, L16629)

```lean
def DPTheory.Paper15.sparseRademacherOverlapMoment :
ℕ → ℕ → ℕ → ℝ
:=
fun d s m =>
  have Supp := Finset.powersetCard s Finset.univ;
  (↑(d.choose s) ^ 2)⁻¹ * (2 ^ d)⁻¹ * (2 ^ d)⁻¹ *
    ∑ S ∈ Supp,
      ∑ S' ∈ Supp,
        ∑ τ,
          ∑ τ',
            DPTheory.Paper15.dot (DPTheory.Paper15.sparseRademacherVec s S τ)
                (DPTheory.Paper15.sparseRademacherVec s S' τ') ^
              (2 * m)
```

### `DPTheory.Paper15.sparseRademacherMixtureMeasure` (`def`, L16812)

```lean
def DPTheory.Paper15.sparseRademacherMixtureMeasure :
{Ω : Type u_1} →
  [inst : MeasurableSpace Ω] →
    {d : ℕ} → ℕ → ((Fin d → ℝ) → MeasureTheory.Measure Ω) → MeasureTheory.Measure Ω
:=
fun {Ω} [MeasurableSpace Ω] {d} s P_v =>
  have Supp := Finset.powersetCard s Finset.univ;
  (↑(d.choose s) * 2 ^ d)⁻¹ • ∑ S ∈ Supp, ∑ τ, P_v (DPTheory.Paper15.sparseRademacherVec s S τ)
```

### `DPTheory.Paper15.IsDegLeDTest` (`def`, L16937)

```lean
def DPTheory.Paper15.IsDegLeDTest :
{Ω : Type u_1} → {ι : Type u_2} → [Fintype ι] → (ι → ℕ) → ℕ → (ι → Ω → ℝ) → (Ω → ℝ) → Prop
:=
fun {Ω} {ι} [Fintype ι] deg D φ f => ∃ c, ∀ (ω : Ω), f ω = ∑ α with deg α ≤ D, c α * φ α ω
```

### `DPTheory.Paper15.lowDegProj` (`def`, L16946)

```lean
def DPTheory.Paper15.lowDegProj :
{Ω : Type u_1} →
  {ι : Type u_2} →
    [inst : MeasurableSpace Ω] →
      [Fintype ι] → (ι → ℕ) → ℕ → (ι → Ω → ℝ) → MeasureTheory.Measure Ω → Ω → ℝ
:=
fun {Ω} {ι} [MeasurableSpace Ω] [Fintype ι] deg D φ P₁ ω =>
  ∑ α with deg α ≤ D, (∫ (ω' : Ω), φ α ω' ∂P₁) * φ α ω
```

### `DPTheory.Paper15.GaussianHermite.γ` (`abbrev`, L17491)

```lean
abbrev DPTheory.Paper15.GaussianHermite.γ :
MeasureTheory.Measure ℝ
:=
ProbabilityTheory.gaussianReal 0 1
```

### `DPTheory.Paper15.GaussianHermite.He` (`def`, L17493)

```lean
def DPTheory.Paper15.GaussianHermite.He :
ℕ → ℝ → ℝ
:=
fun m x => (Polynomial.aeval x) (Polynomial.hermite m)
```

### `DPTheory.Paper15.GaussianHermite.h` (`def`, L17495)

```lean
def DPTheory.Paper15.GaussianHermite.h :
ℕ → ℝ → ℝ
:=
fun m x => DPTheory.Paper15.GaussianHermite.He m x / √↑m.factorial
```

### `DPTheory.Paper15.GaussianHermite.Moments` (`def`, L17519)

```lean
def DPTheory.Paper15.GaussianHermite.Moments :
{Ω : Type} → [inst : MeasurableSpace Ω] → MeasureTheory.Measure Ω → (Ω → ℝ) → Prop
:=
fun {Ω} [MeasurableSpace Ω] μ f => ∀ (p : ENNReal), p ≠ ⊤ → MeasureTheory.MemLp f p μ
```

### `DPTheory.Paper15.GaussianHermite.moment` (`def`, L17637)

```lean
def DPTheory.Paper15.GaussianHermite.moment :
ℕ → ℝ
:=
fun k => ∫ (x : ℝ), x ^ k ∂DPTheory.Paper15.GaussianHermite.γ
```

### `DPTheory.Paper15.GaussianHermite.Row` (`abbrev`, L17702)

```lean
abbrev DPTheory.Paper15.GaussianHermite.Row :
ℕ → ℕ → Type
:=
fun D d => Fin d → Fin (D + 1)
```

### `DPTheory.Paper15.GaussianHermite.Index` (`abbrev`, L17703)

```lean
abbrev DPTheory.Paper15.GaussianHermite.Index :
ℕ → ℕ → ℕ → Type
:=
fun D n d => Fin n → DPTheory.Paper15.GaussianHermite.Row D d
```

### `DPTheory.Paper15.GaussianHermite.wt` (`def`, L17705)

```lean
def DPTheory.Paper15.GaussianHermite.wt :
{d D : ℕ} → DPTheory.Paper15.GaussianHermite.Row D d → ℕ
:=
fun {d D} a => ∑ j, ↑(a j)
```

### `DPTheory.Paper15.GaussianHermite.grade` (`def`, L17706)

```lean
def DPTheory.Paper15.GaussianHermite.grade :
{n d D : ℕ} → DPTheory.Paper15.GaussianHermite.Index D n d → ℕ
:=
fun {n d D} a => ∑ i, DPTheory.Paper15.GaussianHermite.wt (a i)
```

### `DPTheory.Paper15.GaussianHermite.row` (`def`, L17707)

```lean
def DPTheory.Paper15.GaussianHermite.row :
{d D : ℕ} → DPTheory.Paper15.GaussianHermite.Row D d → (Fin d → ℝ) → ℝ
:=
fun {d D} a x => ∏ j, DPTheory.Paper15.GaussianHermite.h (↑(a j)) (x j)
```

### `DPTheory.Paper15.GaussianHermite.basis` (`def`, L17708)

```lean
def DPTheory.Paper15.GaussianHermite.basis :
{n d D : ℕ} → DPTheory.Paper15.GaussianHermite.Index D n d → (Fin n → Fin d → ℝ) → ℝ
:=
fun {n d D} a x => ∏ i, DPTheory.Paper15.GaussianHermite.row (a i) (x i)
```

### `DPTheory.Paper15.GaussianHermite.coords` (`def`, L17709)

```lean
def DPTheory.Paper15.GaussianHermite.coords :
{n d : ℕ} → (Fin n → Fin d → ℝ) → Fin n × Fin d → ℝ
:=
fun {n d} x i => x i.1 i.2
```

### `DPTheory.Paper15.GaussianHermite.nullLaw` (`def`, L17725)

```lean
def DPTheory.Paper15.GaussianHermite.nullLaw :
(n d : ℕ) → MeasureTheory.Measure (Fin n → Fin d → ℝ)
:=
fun n d =>
  MeasureTheory.Measure.pi fun x =>
    MeasureTheory.Measure.pi fun x => DPTheory.Paper15.GaussianHermite.γ
```

### `DPTheory.Paper15.GaussianHermite.sample` (`def`, L17814)

```lean
def DPTheory.Paper15.GaussianHermite.sample :
{d : ℕ} → ℝ → (Fin d → ℝ) → ℝ × (Fin d → ℝ) → Fin d → ℝ
:=
fun {d} θ v z j => z.2 j + z.1 * (√θ * v j)
```

### `DPTheory.Paper15.GaussianHermite.latent` (`def`, L17819)

```lean
def DPTheory.Paper15.GaussianHermite.latent :
(d : ℕ) → MeasureTheory.Measure (ℝ × (Fin d → ℝ))
:=
fun d =>
  DPTheory.Paper15.GaussianHermite.γ.prod
    (MeasureTheory.Measure.pi fun x => DPTheory.Paper15.GaussianHermite.γ)
```

### `DPTheory.Paper15.GaussianHermite.spike` (`def`, L17826)

```lean
def DPTheory.Paper15.GaussianHermite.spike :
{d : ℕ} → ℝ → (Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ)
:=
fun {d} θ v =>
  MeasureTheory.Measure.map (DPTheory.Paper15.GaussianHermite.sample θ v)
    (DPTheory.Paper15.GaussianHermite.latent d)
```

### `DPTheory.Paper15.GaussianHermite.alternative` (`def`, L17831)

```lean
def DPTheory.Paper15.GaussianHermite.alternative :
{d : ℕ} → (n : ℕ) → ℝ → (Fin d → ℝ) → MeasureTheory.Measure (Fin n → Fin d → ℝ)
:=
fun {d} n θ v => MeasureTheory.Measure.pi fun x => DPTheory.Paper15.GaussianHermite.spike θ v
```

### `DPTheory.Paper15.GaussianHermite.pair` (`def`, L17929)

```lean
def DPTheory.Paper15.GaussianHermite.pair :
{d D : ℕ} → ℝ → (Fin d → ℝ) → (Fin d → ℝ) → DPTheory.Paper15.GaussianHermite.Row D d → ℝ
:=
fun {d D} θ v w a =>
  (∫ (x : Fin d → ℝ),
      DPTheory.Paper15.GaussianHermite.row a x ∂DPTheory.Paper15.GaussianHermite.spike θ v) *
    ∫ (x : Fin d → ℝ),
      DPTheory.Paper15.GaussianHermite.row a x ∂DPTheory.Paper15.GaussianHermite.spike θ w
```

### `DPTheory.Paper15.gaussianSparseMixture` (`def`, L18051)

```lean
def DPTheory.Paper15.gaussianSparseMixture :
(n d : ℕ) → ℕ → ℝ → MeasureTheory.Measure (Fin n → Fin d → ℝ)
:=
fun n d s θ =>
  DPTheory.Paper15.sparseRademacherMixtureMeasure s
    (DPTheory.Paper15.GaussianHermite.alternative n θ)
```

### `DPTheory.Paper15.gaussianLowDegProj` (`def`, L18055)

```lean
def DPTheory.Paper15.gaussianLowDegProj :
(n d : ℕ) → ℕ → ℕ → ℝ → (Fin n → Fin d → ℝ) → ℝ
:=
fun n d s D θ =>
  DPTheory.Paper15.lowDegProj DPTheory.Paper15.GaussianHermite.grade D
    DPTheory.Paper15.GaussianHermite.basis (DPTheory.Paper15.gaussianSparseMixture n d s θ)
```

### `DPTheory.Paper15.basisE0` (`def`, L18229)

```lean
def DPTheory.Paper15.basisE0 :
Fin 2 → ℝ
:=
fun j => if ↑j = 0 then 1 else 0
```

### `DPTheory.Paper15.basisE1` (`def`, L18232)

```lean
def DPTheory.Paper15.basisE1 :
Fin 2 → ℝ
:=
fun j => if ↑j = 1 then 1 else 0
```

### `DPTheory.Paper15.SpikeTail.q` (`def`, L19733)

```lean
def DPTheory.Paper15.SpikeTail.q :
{d : ℕ} → ℝ → (Fin d → ℝ) → (Fin d → ℝ) → ℝ
:=
fun {d} θ v u => DPTheory.Paper15.normSq u + θ * DPTheory.Paper15.dot v u ^ 2
```

### `DPTheory.Paper15.SpikeTail.rate` (`def`, L19848)

```lean
def DPTheory.Paper15.SpikeTail.rate :
ℕ → ℝ → ℝ
:=
fun m L => √(L / ↑m) + L / ↑m
```

### `DPTheory.Paper15.SpikeTail.regular` (`def`, L19936)

```lean
def DPTheory.Paper15.SpikeTail.regular :
{d m : ℕ} → ℝ → (Fin d → ℝ) → (Fin d → ℝ) → ℝ → ℝ → (Fin m → Fin d → ℝ) → Prop
:=
fun {d m} θ v u B L D =>
  |(↑m)⁻¹ * ∑ i, DPTheory.Paper15.dot (D i) u ^ 2 - DPTheory.Paper15.SpikeTail.q θ v u| ≤
      80 * DPTheory.Paper15.SpikeTail.rate m L ∧
    ∀ (i : Fin m), DPTheory.Paper15.dot (D i) u ^ 2 ≤ 4 * B
```

### `DPTheory.Paper15.SpikeTail.coord` (`def`, L19964)

```lean
def DPTheory.Paper15.SpikeTail.coord :
{d : ℕ} → Fin d → Fin d → ℝ
:=
fun {d} j i => if i = j then 1 else 0
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (358)

### `DPTheory.Paper15.dot_comm` (`theorem`, L359)

```lean
theorem DPTheory.Paper15.dot_comm :
∀ {d : ℕ} (u v : Fin d → ℝ), DPTheory.Paper15.dot u v = DPTheory.Paper15.dot v u
```

### `DPTheory.Paper15.dot_self` (`theorem`, L363)

```lean
theorem DPTheory.Paper15.dot_self :
∀ {d : ℕ} (u : Fin d → ℝ), DPTheory.Paper15.dot u u = DPTheory.Paper15.normSq u
```

### `DPTheory.Paper15.normSq_nonneg` (`theorem`, L367)

```lean
theorem DPTheory.Paper15.normSq_nonneg :
∀ {d : ℕ} (u : Fin d → ℝ), 0 ≤ DPTheory.Paper15.normSq u
```

### `DPTheory.Paper15.l2Norm_nonneg` (`theorem`, L370)

```lean
theorem DPTheory.Paper15.l2Norm_nonneg :
∀ {d : ℕ} (u : Fin d → ℝ), 0 ≤ DPTheory.Paper15.l2Norm u
```

### `DPTheory.Paper15.l2Norm_sq` (`theorem`, L373)

```lean
theorem DPTheory.Paper15.l2Norm_sq :
∀ {d : ℕ} (u : Fin d → ℝ), DPTheory.Paper15.l2Norm u ^ 2 = DPTheory.Paper15.normSq u
```

### `DPTheory.Paper15.IsUnitVec.l2Norm_eq_one` (`theorem`, L376)

```lean
theorem DPTheory.Paper15.IsUnitVec.l2Norm_eq_one :
∀ {d : ℕ} {u : Fin d → ℝ}, DPTheory.Paper15.IsUnitVec u → DPTheory.Paper15.l2Norm u = 1
```

### `DPTheory.Paper15.normSq_neg` (`theorem`, L380)

```lean
theorem DPTheory.Paper15.normSq_neg :
∀ {d : ℕ} (u : Fin d → ℝ), DPTheory.Paper15.normSq (-u) = DPTheory.Paper15.normSq u
```

### `DPTheory.Paper15.dot_neg_left` (`theorem`, L384)

```lean
theorem DPTheory.Paper15.dot_neg_left :
∀ {d : ℕ} (u v : Fin d → ℝ), DPTheory.Paper15.dot (-u) v = -DPTheory.Paper15.dot u v
```

### `DPTheory.Paper15.dot_neg_right` (`theorem`, L388)

```lean
theorem DPTheory.Paper15.dot_neg_right :
∀ {d : ℕ} (u v : Fin d → ℝ), DPTheory.Paper15.dot u (-v) = -DPTheory.Paper15.dot u v
```

### `DPTheory.Paper15.dot_smul_left` (`theorem`, L391)

```lean
theorem DPTheory.Paper15.dot_smul_left :
∀ {d : ℕ} (c : ℝ) (u v : Fin d → ℝ), DPTheory.Paper15.dot (c • u) v = c * DPTheory.Paper15.dot u v
```

### `DPTheory.Paper15.dot_add_left` (`theorem`, L396)

```lean
theorem DPTheory.Paper15.dot_add_left :
∀ {d : ℕ} (u₁ u₂ v : Fin d → ℝ),
  DPTheory.Paper15.dot (u₁ + u₂) v = DPTheory.Paper15.dot u₁ v + DPTheory.Paper15.dot u₂ v
```

### `DPTheory.Paper15.dot_sub_left` (`theorem`, L401)

```lean
theorem DPTheory.Paper15.dot_sub_left :
∀ {d : ℕ} (u₁ u₂ v : Fin d → ℝ),
  DPTheory.Paper15.dot (u₁ - u₂) v = DPTheory.Paper15.dot u₁ v - DPTheory.Paper15.dot u₂ v
```

### `DPTheory.Paper15.normSq_smul` (`theorem`, L406)

```lean
theorem DPTheory.Paper15.normSq_smul :
∀ {d : ℕ} (c : ℝ) (u : Fin d → ℝ),
  DPTheory.Paper15.normSq (c • u) = c ^ 2 * DPTheory.Paper15.normSq u
```

### `DPTheory.Paper15.normSq_add` (`theorem`, L411)

```lean
theorem DPTheory.Paper15.normSq_add :
∀ {d : ℕ} (u v : Fin d → ℝ),
  DPTheory.Paper15.normSq (u + v) =
    DPTheory.Paper15.normSq u + 2 * DPTheory.Paper15.dot u v + DPTheory.Paper15.normSq v
```

### `DPTheory.Paper15.normSq_sub` (`theorem`, L417)

```lean
theorem DPTheory.Paper15.normSq_sub :
∀ {d : ℕ} (u v : Fin d → ℝ),
  DPTheory.Paper15.normSq (u - v) =
    DPTheory.Paper15.normSq u - 2 * DPTheory.Paper15.dot u v + DPTheory.Paper15.normSq v
```

### `DPTheory.Paper15.dot_sq_le_normSq_mul` (`theorem`, L423)

```lean
theorem DPTheory.Paper15.dot_sq_le_normSq_mul :
∀ {d : ℕ} (u v : Fin d → ℝ),
  DPTheory.Paper15.dot u v ^ 2 ≤ DPTheory.Paper15.normSq u * DPTheory.Paper15.normSq v
```

### `DPTheory.Paper15.abs_dot_le_l2Norm_mul` (`theorem`, L429)

```lean
theorem DPTheory.Paper15.abs_dot_le_l2Norm_mul :
∀ {d : ℕ} (u v : Fin d → ℝ),
  |DPTheory.Paper15.dot u v| ≤ DPTheory.Paper15.l2Norm u * DPTheory.Paper15.l2Norm v
```

### `DPTheory.Paper15.l2Norm_add_le` (`theorem`, L437)

```lean
theorem DPTheory.Paper15.l2Norm_add_le :
∀ {d : ℕ} (u v : Fin d → ℝ),
  DPTheory.Paper15.l2Norm (u + v) ≤ DPTheory.Paper15.l2Norm u + DPTheory.Paper15.l2Norm v
```

### `DPTheory.Paper15.l2Norm_sub_le` (`theorem`, L445)

```lean
theorem DPTheory.Paper15.l2Norm_sub_le :
∀ {d : ℕ} (u v : Fin d → ℝ),
  DPTheory.Paper15.l2Norm (u - v) ≤ DPTheory.Paper15.l2Norm u + DPTheory.Paper15.l2Norm v
```

### `DPTheory.Paper15.l1Norm_le_sqrt_mul_l2Norm` (`theorem`, L452)

```lean
theorem DPTheory.Paper15.l1Norm_le_sqrt_mul_l2Norm :
∀ {d s : ℕ} {v : Fin d → ℝ},
  DPTheory.Paper15.supportCard v ≤ s → DPTheory.Paper15.l1Norm v ≤ √↑s * DPTheory.Paper15.l2Norm v
```

### `DPTheory.Paper15.quadForm_outerProd` (`theorem`, L514)

```lean
theorem DPTheory.Paper15.quadForm_outerProd :
∀ {d : ℕ} (x v : Fin d → ℝ),
  DPTheory.Paper15.quadForm x (DPTheory.Paper15.outerProd v v) = DPTheory.Paper15.dot x v ^ 2
```

### `DPTheory.Paper15.frobNormSq_nonneg` (`theorem`, L522)

```lean
theorem DPTheory.Paper15.frobNormSq_nonneg :
∀ {d : ℕ} (M : Fin d → Fin d → ℝ), 0 ≤ DPTheory.Paper15.frobNormSq M
```

### `DPTheory.Paper15.frobNorm_nonneg` (`theorem`, L525)

```lean
theorem DPTheory.Paper15.frobNorm_nonneg :
∀ {d : ℕ} (M : Fin d → Fin d → ℝ), 0 ≤ DPTheory.Paper15.frobNorm M
```

### `DPTheory.Paper15.frobNorm_sq` (`theorem`, L528)

```lean
theorem DPTheory.Paper15.frobNorm_sq :
∀ {d : ℕ} (M : Fin d → Fin d → ℝ), DPTheory.Paper15.frobNorm M ^ 2 = DPTheory.Paper15.frobNormSq M
```

### `DPTheory.Paper15.abs_frobInner_le_frobNorm_mul` (`theorem`, L531)

```lean
theorem DPTheory.Paper15.abs_frobInner_le_frobNorm_mul :
∀ {d : ℕ} (A M : Fin d → Fin d → ℝ),
  |DPTheory.Paper15.frobInner A M| ≤ DPTheory.Paper15.frobNorm A * DPTheory.Paper15.frobNorm M
```

### `DPTheory.Paper15.frobNorm_add_le` (`theorem`, L549)

```lean
theorem DPTheory.Paper15.frobNorm_add_le :
∀ {d : ℕ} (A B : Fin d → Fin d → ℝ),
  (DPTheory.Paper15.frobNorm fun j k => A j k + B j k) ≤
    DPTheory.Paper15.frobNorm A + DPTheory.Paper15.frobNorm B
```

### `DPTheory.Paper15.outerProd_mem_Ks` (`theorem`, L567)

```lean
theorem DPTheory.Paper15.outerProd_mem_Ks :
∀ {d s : ℕ} {v : Fin d → ℝ},
  DPTheory.Paper15.IsSparseUnit s v → DPTheory.Paper15.InKs d s (DPTheory.Paper15.outerProd v v)
```

### `DPTheory.Paper15.sinSqAngle_nonneg` (`theorem`, L600)

```lean
theorem DPTheory.Paper15.sinSqAngle_nonneg :
∀ {d : ℕ} {u v : Fin d → ℝ},
  DPTheory.Paper15.IsUnitVec u → DPTheory.Paper15.IsUnitVec v → 0 ≤ DPTheory.Paper15.sinSqAngle u v
```

### `DPTheory.Paper15.sinSqAngle_comm` (`theorem`, L607)

```lean
theorem DPTheory.Paper15.sinSqAngle_comm :
∀ {d : ℕ} (u v : Fin d → ℝ), DPTheory.Paper15.sinSqAngle u v = DPTheory.Paper15.sinSqAngle v u
```

### `DPTheory.Paper15.sinAngle_comm` (`theorem`, L610)

```lean
theorem DPTheory.Paper15.sinAngle_comm :
∀ {d : ℕ} (u v : Fin d → ℝ), DPTheory.Paper15.sinAngle u v = DPTheory.Paper15.sinAngle v u
```

### `DPTheory.Paper15.sinAngle_nonneg` (`theorem`, L613)

```lean
theorem DPTheory.Paper15.sinAngle_nonneg :
∀ {d : ℕ} (u v : Fin d → ℝ), 0 ≤ DPTheory.Paper15.sinAngle u v
```

### `DPTheory.Paper15.sinAngle_sq` (`theorem`, L616)

```lean
theorem DPTheory.Paper15.sinAngle_sq :
∀ {d : ℕ} {u v : Fin d → ℝ},
  DPTheory.Paper15.IsUnitVec u →
    DPTheory.Paper15.IsUnitVec v →
      DPTheory.Paper15.sinAngle u v ^ 2 = DPTheory.Paper15.sinSqAngle u v
```

### `DPTheory.Paper15.sinAngle_neg_left` (`theorem`, L620)

```lean
theorem DPTheory.Paper15.sinAngle_neg_left :
∀ {d : ℕ} (u v : Fin d → ℝ), DPTheory.Paper15.sinAngle (-u) v = DPTheory.Paper15.sinAngle u v
```

### `DPTheory.Paper15.frobNormSq_outerProd_sub` (`theorem`, L623)

```lean
theorem DPTheory.Paper15.frobNormSq_outerProd_sub :
∀ {d : ℕ} {u v : Fin d → ℝ},
  DPTheory.Paper15.IsUnitVec u →
    DPTheory.Paper15.IsUnitVec v →
      (DPTheory.Paper15.frobNormSq fun j k =>
          DPTheory.Paper15.outerProd u u j k - DPTheory.Paper15.outerProd v v j k) =
        2 * DPTheory.Paper15.sinSqAngle u v
```

### `DPTheory.Paper15.sinAngle_triangle` (`theorem`, L649)

```lean
theorem DPTheory.Paper15.sinAngle_triangle :
∀ {d : ℕ} {u v w : Fin d → ℝ},
  DPTheory.Paper15.IsUnitVec u →
    DPTheory.Paper15.IsUnitVec v →
      DPTheory.Paper15.IsUnitVec w →
        DPTheory.Paper15.sinAngle u w ≤
          DPTheory.Paper15.sinAngle u v + DPTheory.Paper15.sinAngle v w
```

### `DPTheory.Paper15.normSq_sub_eq_radial_add_sinSqAngle` (`theorem`, L671)

```lean
theorem DPTheory.Paper15.normSq_sub_eq_radial_add_sinSqAngle :
∀ {d : ℕ} {y v : Fin d → ℝ},
  DPTheory.Paper15.l2Norm y ≠ 0 →
    DPTheory.Paper15.IsUnitVec v →
      have vhat := (DPTheory.Paper15.l2Norm y)⁻¹ • y;
      DPTheory.Paper15.normSq (y - v) =
        (DPTheory.Paper15.l2Norm y - DPTheory.Paper15.dot vhat v) ^ 2 +
          DPTheory.Paper15.sinSqAngle vhat v
```

### `DPTheory.Paper15.sinAngle_normalize_le_l2Norm_sub` (`theorem`, L687)

```lean
theorem DPTheory.Paper15.sinAngle_normalize_le_l2Norm_sub :
∀ {d : ℕ} {y v : Fin d → ℝ},
  DPTheory.Paper15.l2Norm y ≠ 0 →
    DPTheory.Paper15.IsUnitVec v →
      DPTheory.Paper15.sinAngle ((DPTheory.Paper15.l2Norm y)⁻¹ • y) v ≤
        DPTheory.Paper15.l2Norm (y - v)
```

### `DPTheory.Paper15.abs_clipScalar_le` (`theorem`, L704)

```lean
theorem DPTheory.Paper15.abs_clipScalar_le :
∀ {B : ℝ}, 0 ≤ B → ∀ (z : ℝ), |DPTheory.Paper15.clipScalar B z| ≤ B
```

### `DPTheory.Paper15.clipScalar_eq_self` (`theorem`, L711)

```lean
theorem DPTheory.Paper15.clipScalar_eq_self :
∀ {B z : ℝ}, |z| ≤ B → DPTheory.Paper15.clipScalar B z = z
```

### `DPTheory.Paper15.l2Norm_clipL2_le` (`theorem`, L720)

```lean
theorem DPTheory.Paper15.l2Norm_clipL2_le :
∀ {d : ℕ} {R : ℝ},
  0 ≤ R → ∀ (x : Fin d → ℝ), DPTheory.Paper15.l2Norm (DPTheory.Paper15.clipL2 R x) ≤ R
```

### `DPTheory.Paper15.clipL2_eq_self` (`theorem`, L735)

```lean
theorem DPTheory.Paper15.clipL2_eq_self :
∀ {d : ℕ} {R : ℝ} {x : Fin d → ℝ}, DPTheory.Paper15.l2Norm x ≤ R → DPTheory.Paper15.clipL2 R x = x
```

### `DPTheory.Paper15.quadForm_clipL2_le` (`theorem`, L750)

```lean
theorem DPTheory.Paper15.quadForm_clipL2_le :
∀ {d : ℕ} {R : ℝ},
  0 ≤ R →
    ∀ (x : Fin d → ℝ) {M : Fin d → Fin d → ℝ},
      DPTheory.Paper15.IsPSDMat M →
        0 ≤ DPTheory.Paper15.quadForm (DPTheory.Paper15.clipL2 R x) M ∧
          DPTheory.Paper15.quadForm (DPTheory.Paper15.clipL2 R x) M ≤ DPTheory.Paper15.quadForm x M
```

### `DPTheory.Paper15.laplacePDFReal_pos` (`theorem`, L799)

```lean
theorem DPTheory.Paper15.laplacePDFReal_pos :
∀ {b : ℝ}, 0 < b → ∀ (μ x : ℝ), 0 < DPTheory.Paper15.laplacePDFReal μ b x
```

### `DPTheory.Paper15.measurable_laplacePDFReal` (`theorem`, L803)

```lean
theorem DPTheory.Paper15.measurable_laplacePDFReal :
∀ (μ b : ℝ), Measurable (DPTheory.Paper15.laplacePDFReal μ b)
```

### `DPTheory.Paper15.integral_Ioi_exp_neg_mul` (`theorem`, L808)

```lean
theorem DPTheory.Paper15.integral_Ioi_exp_neg_mul :
∀ {a : ℝ}, 0 < a → ∀ (c : ℝ), ∫ (x : ℝ) in Set.Ioi c, Real.exp (-(a * x)) = Real.exp (-(a * c)) / a
```

### `DPTheory.Paper15.integral_laplacePDFReal` (`theorem`, L841)

```lean
theorem DPTheory.Paper15.integral_laplacePDFReal :
∀ {b : ℝ}, 0 < b → ∀ (μ : ℝ), ∫ (x : ℝ), DPTheory.Paper15.laplacePDFReal μ b x = 1
```

### `DPTheory.Paper15.isProbabilityMeasure_laplaceMeasure` (`theorem`, L884)

```lean
theorem DPTheory.Paper15.isProbabilityMeasure_laplaceMeasure :
∀ (μ : ℝ) {b : ℝ}, 0 < b → MeasureTheory.IsProbabilityMeasure (DPTheory.Paper15.laplaceMeasure μ b)
```

### `DPTheory.Paper15.laplaceMech_probPureDP` (`theorem`, L911)

```lean
theorem DPTheory.Paper15.laplaceMech_probPureDP :
∀ {α : Type u_1} {Adj : α → α → Prop} {q : α → ℝ} {Δ ε b : ℝ},
  0 < ε →
    0 < b →
      Δ / ε ≤ b →
        (∀ (x y : α), Adj x y → |q x - q y| ≤ Δ) →
          DPTheory.ProbPureDP (DPTheory.Paper15.laplaceMech q b) Adj ε
```

### `DPTheory.Paper15.laplaceMeasure_abs_tail_eq` (`theorem`, L947)

```lean
theorem DPTheory.Paper15.laplaceMeasure_abs_tail_eq :
∀ {b t : ℝ},
  0 < b →
    0 ≤ t → (DPTheory.Paper15.laplaceMeasure 0 b) {x | t < |x|} = ENNReal.ofReal (Real.exp (-t / b))
```

### `DPTheory.Paper15.laplaceMeasure_eq_map_add` (`theorem`, L1009)

```lean
theorem DPTheory.Paper15.laplaceMeasure_eq_map_add :
∀ (μ b : ℝ),
  DPTheory.Paper15.laplaceMeasure μ b =
    MeasureTheory.Measure.map (fun x => x + μ) (DPTheory.Paper15.laplaceMeasure 0 b)
```

### `DPTheory.Paper15.laplaceMeasure_translated_abs_tail_eq` (`theorem`, L1028)

```lean
theorem DPTheory.Paper15.laplaceMeasure_translated_abs_tail_eq :
∀ (μ : ℝ) {b t : ℝ},
  0 < b →
    0 ≤ t →
      (DPTheory.Paper15.laplaceMeasure μ b) {x | t < |x - μ|} = ENNReal.ofReal (Real.exp (-t / b))
```

### `DPTheory.Paper15.measurable_laplaceMech` (`theorem`, L1040)

```lean
theorem DPTheory.Paper15.measurable_laplaceMech :
∀ {α : Type u_1} [inst : MeasurableSpace α] {q : α → ℝ},
  Measurable q → ∀ (b : ℝ), Measurable (DPTheory.Paper15.laplaceMech q b)
```

### `DPTheory.Paper15.measurable_l2Norm` (`theorem`, L1065)

```lean
theorem DPTheory.Paper15.measurable_l2Norm :
∀ {k : ℕ}, Measurable DPTheory.Paper15.l2Norm
```

### `DPTheory.Paper15.measurable_l2LaplaceWeight` (`theorem`, L1070)

```lean
theorem DPTheory.Paper15.measurable_l2LaplaceWeight :
∀ {k : ℕ} (μ : Fin k → ℝ) (b : ℝ), Measurable (DPTheory.Paper15.l2LaplaceWeight μ b)
```

### `DPTheory.Paper15.l2LaplaceWeight_pos` (`theorem`, L1075)

```lean
theorem DPTheory.Paper15.l2LaplaceWeight_pos :
∀ {k : ℕ} (μ : Fin k → ℝ) (b : ℝ) (z : Fin k → ℝ), 0 < DPTheory.Paper15.l2LaplaceWeight μ b z
```

### `DPTheory.Paper15.integrable_l2LaplaceWeight` (`theorem`, L1084)

```lean
theorem DPTheory.Paper15.integrable_l2LaplaceWeight :
∀ {k : ℕ},
  1 ≤ k →
    ∀ (μ : Fin k → ℝ) {b : ℝ},
      0 < b → MeasureTheory.Integrable (DPTheory.Paper15.l2LaplaceWeight μ b) MeasureTheory.volume
```

### `DPTheory.Paper15.l2LaplaceNormConst_pos` (`theorem`, L1150)

```lean
theorem DPTheory.Paper15.l2LaplaceNormConst_pos :
∀ {k : ℕ}, 1 ≤ k → ∀ {b : ℝ}, 0 < b → 0 < DPTheory.Paper15.l2LaplaceNormConst k b
```

### `DPTheory.Paper15.isProbabilityMeasure_l2BallLaplaceMeasure` (`theorem`, L1194)

```lean
theorem DPTheory.Paper15.isProbabilityMeasure_l2BallLaplaceMeasure :
∀ {k : ℕ},
  1 ≤ k →
    ∀ (μ : Fin k → ℝ) {b : ℝ},
      0 < b → MeasureTheory.IsProbabilityMeasure (DPTheory.Paper15.l2BallLaplaceMeasure μ b)
```

### `DPTheory.Paper15.measurable_l2BallLaplaceMech` (`theorem`, L1218)

```lean
theorem DPTheory.Paper15.measurable_l2BallLaplaceMech :
∀ {α : Type u_1} [inst : MeasurableSpace α] {k : ℕ} {q : α → Fin k → ℝ},
  Measurable q → ∀ (b : ℝ), Measurable (DPTheory.Paper15.l2BallLaplaceMech q b)
```

### `DPTheory.Paper15.l2BallLaplaceMech_probPureDP` (`theorem`, L1238)

```lean
theorem DPTheory.Paper15.l2BallLaplaceMech_probPureDP :
∀ {α : Type u_1} {k : ℕ},
  1 ≤ k →
    ∀ {Adj : α → α → Prop} {q : α → Fin k → ℝ} {Δ₂ ε b : ℝ},
      0 < ε →
        0 < b →
          Δ₂ / ε ≤ b →
            (∀ (x y : α), Adj x y → DPTheory.Paper15.l2Norm (q x - q y) ≤ Δ₂) →
              DPTheory.ProbPureDP (DPTheory.Paper15.l2BallLaplaceMech q b) Adj ε
```

### `DPTheory.Paper15.renyiDiv_prod_le_add` (`theorem`, L1309)

```lean
theorem DPTheory.Paper15.renyiDiv_prod_le_add :
∀ {β : Type u_1} {γ : Type u_2} [inst : MeasurableSpace β] [inst_1 : MeasurableSpace γ] {r : ℝ},
  1 < r →
    ∀ (P₁ Q₁ : MeasureTheory.Measure β) (P₂ Q₂ : MeasureTheory.Measure γ)
      [MeasureTheory.IsProbabilityMeasure P₁] [MeasureTheory.IsProbabilityMeasure Q₁]
      [MeasureTheory.IsProbabilityMeasure P₂] [MeasureTheory.IsProbabilityMeasure Q₂] {a₁ a₂ : ℝ},
      0 ≤ a₁ →
        0 ≤ a₂ →
          DPTheory.renyiDiv r P₁ Q₁ ≤ ENNReal.ofReal a₁ →
            DPTheory.renyiDiv r P₂ Q₂ ≤ ENNReal.ofReal a₂ →
              DPTheory.renyiDiv r (P₁.prod P₂) (Q₁.prod Q₂) ≤ ENNReal.ofReal (a₁ + a₂)
```

### `DPTheory.Paper15.renyiDiv_map_equiv` (`theorem`, L1393)

```lean
theorem DPTheory.Paper15.renyiDiv_map_equiv :
∀ {β : Type u_1} {γ : Type u_2} [inst : MeasurableSpace β] [inst_1 : MeasurableSpace γ] (r : ℝ)
  (P Q : MeasureTheory.Measure β) [MeasureTheory.IsProbabilityMeasure P]
  [MeasureTheory.IsProbabilityMeasure Q] (e : β ≃ᵐ γ),
  DPTheory.renyiDiv r (MeasureTheory.Measure.map (⇑e) P) (MeasureTheory.Measure.map (⇑e) Q) =
    DPTheory.renyiDiv r P Q
```

### `DPTheory.Paper15.renyiDiv_pi_le_sum` (`theorem`, L1442)

```lean
theorem DPTheory.Paper15.renyiDiv_pi_le_sum :
∀ {k : ℕ} {β : Fin k → Type u_1} [inst : (j : Fin k) → MeasurableSpace (β j)] {r : ℝ},
  1 < r →
    ∀ (P Q : (j : Fin k) → MeasureTheory.Measure (β j))
      [∀ (j : Fin k), MeasureTheory.IsProbabilityMeasure (P j)]
      [∀ (j : Fin k), MeasureTheory.IsProbabilityMeasure (Q j)] (a : Fin k → ℝ),
      (∀ (j : Fin k), 0 ≤ a j) →
        (∀ (j : Fin k), DPTheory.renyiDiv r (P j) (Q j) ≤ ENNReal.ofReal (a j)) →
          DPTheory.renyiDiv r (MeasureTheory.Measure.pi P) (MeasureTheory.Measure.pi Q) ≤
            ENNReal.ofReal (∑ j, a j)
```

### `DPTheory.Paper15.instIsProbabilityMeasureGaussianVecMech` (`theorem`, L1479)

```lean
theorem DPTheory.Paper15.instIsProbabilityMeasureGaussianVecMech :
∀ {α : Type u_1} {k : ℕ} (q : α → Fin k → ℝ) (v : NNReal) (x : α),
  MeasureTheory.IsProbabilityMeasure (DPTheory.Paper15.gaussianVecMech q v x)
```

### `DPTheory.Paper15.gaussianVecMech_probZCDP` (`theorem`, L1484)

```lean
theorem DPTheory.Paper15.gaussianVecMech_probZCDP :
∀ {α : Type u_1} {k : ℕ} {Adj : α → α → Prop} {q : α → Fin k → ℝ} {Δ₂ ρ : ℝ},
  0 ≤ Δ₂ →
    0 < ρ →
      (∀ (x y : α), Adj x y → DPTheory.Paper15.normSq (q x - q y) ≤ Δ₂ ^ 2) →
        ∀ {v : NNReal},
          v ≠ 0 →
            Δ₂ ^ 2 / (2 * ρ) ≤ ↑v → DPTheory.ProbZCDP (DPTheory.Paper15.gaussianVecMech q v) Adj ρ
```

### `DPTheory.Paper15.gaussianVecMech_eq_map_add` (`theorem`, L1514)

```lean
theorem DPTheory.Paper15.gaussianVecMech_eq_map_add :
∀ {α : Type u_1} {k : ℕ} (q : α → Fin k → ℝ) (v : NNReal) (x : α),
  DPTheory.Paper15.gaussianVecMech q v x =
    MeasureTheory.Measure.map (fun z j => z j + q x j)
      (MeasureTheory.Measure.pi fun x => ProbabilityTheory.gaussianReal 0 v)
```

### `DPTheory.Paper15.measurable_gaussianVecMech` (`theorem`, L1534)

```lean
theorem DPTheory.Paper15.measurable_gaussianVecMech :
∀ {α : Type u_1} [inst : MeasurableSpace α] {k : ℕ} {q : α → Fin k → ℝ},
  Measurable q → ∀ (v : NNReal), Measurable (DPTheory.Paper15.gaussianVecMech q v)
```

### `DPTheory.Paper15.hasDerivAt_cosh_real` (`theorem`, L1565)

```lean
theorem DPTheory.Paper15.hasDerivAt_cosh_real :
∀ (x : ℝ), HasDerivAt Real.cosh (Real.sinh x) x
```

### `DPTheory.Paper15.hasDerivAt_sinh_real` (`theorem`, L1575)

```lean
theorem DPTheory.Paper15.hasDerivAt_sinh_real :
∀ (x : ℝ), HasDerivAt Real.sinh (Real.cosh x) x
```

### `DPTheory.Paper15.log_cosh_sub_le_half_sq_sub` (`theorem`, L1585)

```lean
theorem DPTheory.Paper15.log_cosh_sub_le_half_sq_sub :
∀ {a b : ℝ}, 0 ≤ a → a ≤ b → Real.log (Real.cosh b) - Real.log (Real.cosh a) ≤ (b ^ 2 - a ^ 2) / 2
```

### `DPTheory.Paper15.ProbPureDP.toProbZCDP` (`theorem`, L1636)

```lean
theorem DPTheory.Paper15.ProbPureDP.toProbZCDP :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {M : α → MeasureTheory.Measure β}
  {Adj : α → α → Prop},
  (∀ (x y : α), Adj x y → Adj y x) →
    ∀ {ε : ℝ}, DPTheory.ProbPureDP M Adj ε → DPTheory.ProbZCDP M Adj (ε ^ 2 / 2)
```

### `DPTheory.Paper15.ProbZCDP.toProbApproxDP` (`theorem`, L1800)

```lean
theorem DPTheory.Paper15.ProbZCDP.toProbApproxDP :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {M : α → MeasureTheory.Measure β}
  {Adj : α → α → Prop} {ρ δ : ℝ},
  0 < ρ →
    0 < δ →
      δ < 1 →
        DPTheory.ProbZCDP M Adj ρ → DPTheory.ProbApproxDP M Adj (ρ + 2 * √(ρ * Real.log (1 / δ))) δ
```

### `DPTheory.Paper15.ProbZCDP.toProbPureDP_zero` (`theorem`, L1974)

```lean
theorem DPTheory.Paper15.ProbZCDP.toProbPureDP_zero :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {M : α → MeasureTheory.Measure β}
  {Adj : α → α → Prop}, DPTheory.ProbZCDP M Adj 0 → DPTheory.ProbPureDP M Adj 0
```

### `DPTheory.Paper15.ProbZCDP.toProbApproxDP_nonneg` (`theorem`, L1983)

```lean
theorem DPTheory.Paper15.ProbZCDP.toProbApproxDP_nonneg :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {M : α → MeasureTheory.Measure β}
  {Adj : α → α → Prop} {ρ δ : ℝ},
  0 ≤ ρ →
    0 < δ →
      δ < 1 →
        DPTheory.ProbZCDP M Adj ρ → DPTheory.ProbApproxDP M Adj (ρ + 2 * √(ρ * Real.log (1 / δ))) δ
```

### `DPTheory.Paper15.ProbZCDP.prod_comp` (`theorem`, L1997)

```lean
theorem DPTheory.Paper15.ProbZCDP.prod_comp :
∀ {α : Type u_1} {β : Type u_2} {γ : Type u_3} [inst : MeasurableSpace β]
  [inst_1 : MeasurableSpace γ] {Adj : α → α → Prop} {M₁ : α → MeasureTheory.Measure β}
  {M₂ : α → MeasureTheory.Measure γ} {ρ₁ ρ₂ : ℝ},
  DPTheory.ProbZCDP M₁ Adj ρ₁ →
    DPTheory.ProbZCDP M₂ Adj ρ₂ → DPTheory.ProbZCDP (fun x => (M₁ x).prod (M₂ x)) Adj (ρ₁ + ρ₂)
```

### `DPTheory.Paper15.ProbZCDP.adaptive_pmf_compProd` (`theorem`, L2013)

```lean
theorem DPTheory.Paper15.ProbZCDP.adaptive_pmf_compProd :
∀ {α : Type u_1} {β : Type u_2} {γ : Type u_3} [inst : Countable β] [inst_1 : MeasurableSpace β]
  [inst_2 : DiscreteMeasurableSpace β] [inst_3 : MeasurableSpace γ] {Adj : α → α → Prop}
  {P₁ : α → PMF β} {M₂ : α → β → MeasureTheory.Measure γ} {ρ₁ ρ₂ : ℝ},
  0 ≤ ρ₂ →
    DPTheory.ProbZCDP (fun x => (P₁ x).toMeasure) Adj ρ₁ →
      (∀ (b : β), DPTheory.ProbZCDP (fun x => M₂ x b) Adj ρ₂) →
        have κ := fun x => ProbabilityTheory.Kernel.ofFunOfCountable (M₂ x);
        DPTheory.ProbZCDP (fun x => (P₁ x).toMeasure.compProd (κ x)) Adj (ρ₁ + ρ₂)
```

### `DPTheory.Paper15.ProbZCDP.adaptive_pmf_pi` (`theorem`, L2173)

```lean
theorem DPTheory.Paper15.ProbZCDP.adaptive_pmf_pi :
∀ {α : Type u_1} {β : Type u_2} [Countable β] [inst : MeasurableSpace β] [DiscreteMeasurableSpace β]
  {Adj : α → α → Prop} (P : (j : ℕ) → α → (Fin j → β) → PMF β) {ρ : ℕ → ℝ},
  (∀ (j : ℕ), 0 ≤ ρ j) →
    (∀ (j : ℕ) (h : Fin j → β), DPTheory.ProbZCDP (fun x => (P j x h).toMeasure) Adj (ρ j)) →
      ∀ (k : ℕ),
        DPTheory.ProbZCDP (fun x => (DPTheory.Paper15.adaptivePMFPi P k x).toMeasure) Adj
          (∑ j, ρ ↑j)
```

### `DPTheory.Paper15.ProbZCDP.adaptive_pmf_pi_lt` (`theorem`, L2281)

```lean
theorem DPTheory.Paper15.ProbZCDP.adaptive_pmf_pi_lt :
∀ {α : Type u_1} {β : Type u_2} [Countable β] [inst : MeasurableSpace β] [DiscreteMeasurableSpace β]
  {Adj : α → α → Prop} (P : (j : ℕ) → α → (Fin j → β) → PMF β) {ρ : ℕ → ℝ} (k : ℕ),
  (∀ j < k, 0 ≤ ρ j) →
    (∀ j < k, ∀ (h : Fin j → β), DPTheory.ProbZCDP (fun x => (P j x h).toMeasure) Adj (ρ j)) →
      DPTheory.ProbZCDP (fun x => (DPTheory.Paper15.adaptivePMFPi P k x).toMeasure) Adj (∑ j, ρ ↑j)
```

### `DPTheory.Paper15.ProbPureDP.adaptive_pmf_compProd` (`theorem`, L2332)

```lean
theorem DPTheory.Paper15.ProbPureDP.adaptive_pmf_compProd :
∀ {α : Type u_1} {β : Type u_2} {γ : Type u_3} [inst : Countable β] [inst_1 : MeasurableSpace β]
  [inst_2 : DiscreteMeasurableSpace β] [inst_3 : MeasurableSpace γ] {Adj : α → α → Prop}
  {P₁ : α → PMF β} {M₂ : α → β → MeasureTheory.Measure γ} {ε₁ ε₂ : ℝ},
  0 ≤ ε₂ →
    DPTheory.ProbPureDP (fun x => (P₁ x).toMeasure) Adj ε₁ →
      (∀ (b : β), DPTheory.ProbPureDP (fun x => M₂ x b) Adj ε₂) →
        have κ := fun x => ProbabilityTheory.Kernel.ofFunOfCountable (M₂ x);
        DPTheory.ProbPureDP (fun x => (P₁ x).toMeasure.compProd (κ x)) Adj (ε₁ + ε₂)
```

### `DPTheory.Paper15.ProbPureDP.adaptive_pmf_pi_lt` (`theorem`, L2365)

```lean
theorem DPTheory.Paper15.ProbPureDP.adaptive_pmf_pi_lt :
∀ {α : Type u_1} {β : Type u_2} [Countable β] [inst : MeasurableSpace β] [DiscreteMeasurableSpace β]
  {Adj : α → α → Prop} (P : (j : ℕ) → α → (Fin j → β) → PMF β) {ε : ℕ → ℝ} (k : ℕ),
  (∀ j < k, 0 ≤ ε j) →
    (∀ j < k, ∀ (h : Fin j → β), DPTheory.ProbPureDP (fun x => (P j x h).toMeasure) Adj (ε j)) →
      DPTheory.ProbPureDP (fun x => (DPTheory.Paper15.adaptivePMFPi P k x).toMeasure) Adj
        (∑ j, ε ↑j)
```

### `DPTheory.Paper15.ProbPureDP.adaptive_parallel_pi` (`theorem`, L2478)

```lean
theorem DPTheory.Paper15.ProbPureDP.adaptive_parallel_pi :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {Adj : α → α → Prop} {B : ℕ → Type u_3}
  {AdjB : (j : ℕ) → B j → B j → Prop} (block : (j : ℕ) → α → B j) (m : ℕ),
  (∀ (x y : α),
      Adj x y →
        (∀ (j : Fin m), block (↑j) x = block (↑j) y) ∨
          ∃ j₀,
            AdjB (↑j₀) (block (↑j₀) x) (block (↑j₀) y) ∧
              ∀ (j : Fin m), j ≠ j₀ → block (↑j) x = block (↑j) y) →
    ∀ (κ : (j : ℕ) → B j → ProbabilityTheory.Kernel (Fin j → β) β)
      [∀ (j : ℕ) (b : B j), ProbabilityTheory.IsMarkovKernel (κ j b)] {ε : ℝ},
      0 ≤ ε →
        (∀ (j : Fin m) (h : Fin ↑j → β), DPTheory.PureDP (fun b => (κ (↑j) b) h) (AdjB ↑j) ε) →
          DPTheory.ProbPureDP (DPTheory.adaptivePi (fun j x => κ j (block j x)) m) Adj ε
```

### `DPTheory.Paper15.ProbApproxDP.adaptive_parallel_pi` (`theorem`, L2570)

```lean
theorem DPTheory.Paper15.ProbApproxDP.adaptive_parallel_pi :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {Adj : α → α → Prop} {B : ℕ → Type u_3}
  {AdjB : (j : ℕ) → B j → B j → Prop} (block : (j : ℕ) → α → B j) (m : ℕ),
  (∀ (x y : α),
      Adj x y →
        (∀ (j : Fin m), block (↑j) x = block (↑j) y) ∨
          ∃ j₀,
            AdjB (↑j₀) (block (↑j₀) x) (block (↑j₀) y) ∧
              ∀ (j : Fin m), j ≠ j₀ → block (↑j) x = block (↑j) y) →
    ∀ (κ : (j : ℕ) → B j → ProbabilityTheory.Kernel (Fin j → β) β)
      [∀ (j : ℕ) (b : B j), ProbabilityTheory.IsMarkovKernel (κ j b)] {ε δ : ℝ},
      0 ≤ ε →
        0 ≤ δ →
          (∀ (j : Fin m) (h : Fin ↑j → β),
              DPTheory.ApproxDP (fun b => (κ (↑j) b) h) (AdjB ↑j) ε δ) →
            DPTheory.ProbApproxDP (DPTheory.adaptivePi (fun j x => κ j (block j x)) m) Adj ε δ
```

### `DPTheory.Paper15.stdGaussPDF_pos` (`theorem`, L2701)

```lean
theorem DPTheory.Paper15.stdGaussPDF_pos :
∀ (u : ℝ), 0 < DPTheory.Paper15.stdGaussPDF u
```

### `DPTheory.Paper15.stdGaussPDF_eq_gaussianPDFReal` (`theorem`, L2706)

```lean
theorem DPTheory.Paper15.stdGaussPDF_eq_gaussianPDFReal :
∀ (u : ℝ), DPTheory.Paper15.stdGaussPDF u = ProbabilityTheory.gaussianPDFReal 0 1 u
```

### `DPTheory.Paper15.hasDerivAt_stdGaussPDF` (`theorem`, L2711)

```lean
theorem DPTheory.Paper15.hasDerivAt_stdGaussPDF :
∀ (u : ℝ), HasDerivAt DPTheory.Paper15.stdGaussPDF (-u * DPTheory.Paper15.stdGaussPDF u) u
```

### `DPTheory.Paper15.integrable_stdGaussPDF` (`theorem`, L2720)

```lean
theorem DPTheory.Paper15.integrable_stdGaussPDF :
MeasureTheory.Integrable DPTheory.Paper15.stdGaussPDF MeasureTheory.volume
```

### `DPTheory.Paper15.integrable_sq_mul_stdGaussPDF` (`theorem`, L2725)

```lean
theorem DPTheory.Paper15.integrable_sq_mul_stdGaussPDF :
MeasureTheory.Integrable (fun u => u ^ 2 * DPTheory.Paper15.stdGaussPDF u) MeasureTheory.volume
```

### `DPTheory.Paper15.tendsto_mul_stdGaussPDF_atTop` (`theorem`, L2751)

```lean
theorem DPTheory.Paper15.tendsto_mul_stdGaussPDF_atTop :
Filter.Tendsto (fun u => u * DPTheory.Paper15.stdGaussPDF u) Filter.atTop (nhds 0)
```

### `DPTheory.Paper15.integral_Ioi_sq_mul_stdGaussPDF` (`theorem`, L2784)

```lean
theorem DPTheory.Paper15.integral_Ioi_sq_mul_stdGaussPDF :
∀ (a : ℝ),
  ∫ (u : ℝ) in Set.Ioi a, u ^ 2 * DPTheory.Paper15.stdGaussPDF u =
    a * DPTheory.Paper15.stdGaussPDF a + DPTheory.Paper15.stdGaussTail a
```

### `DPTheory.Paper15.mills_ratio_lower_bound` (`theorem`, L2813)

```lean
theorem DPTheory.Paper15.mills_ratio_lower_bound :
∀ {a : ℝ},
  0 ≤ a → a / (a ^ 2 + 1) * DPTheory.Paper15.stdGaussPDF a ≤ DPTheory.Paper15.stdGaussTail a
```

### `DPTheory.Paper15.lemma_3_1_gauss_trunc` (`theorem`, L2876)

```lean
theorem DPTheory.Paper15.lemma_3_1_gauss_trunc :
∀ {σ B : ℝ},
  0 < σ →
    σ ^ 2 ≤ B →
      ∫ (z : ℝ), z ^ 2 - min (z ^ 2) B ∂ProbabilityTheory.gaussianReal 0 (Nonneg.mk (σ ^ 2) ⋯) ≤
        √(2 / Real.pi) * σ ^ 2 * Real.exp (-B / (2 * σ ^ 2))
```

### `DPTheory.Paper15.truncB_bounds` (`theorem`, L3045)

```lean
theorem DPTheory.Paper15.truncB_bounds :
∀ {θ : ℝ},
  0 < θ →
    θ ≤ 1 →
      2 * Real.log (16 / θ) < DPTheory.Paper15.truncB θ ∧
        DPTheory.Paper15.truncB θ ≤ 4 * Real.log (32 / θ) ∧
          1 + θ ≤ DPTheory.Paper15.truncB θ ∧ θ * DPTheory.Paper15.truncB θ ≤ 4 * Real.log 32
```

### `DPTheory.Paper15.truncB_H1_bias_lt` (`theorem`, L3122)

```lean
theorem DPTheory.Paper15.truncB_H1_bias_lt :
∀ {θ : ℝ} (hθ0 : 0 < θ),
  θ ≤ 1 →
    ∫ (z : ℝ),
        z ^ 2 -
          min (z ^ 2)
            (DPTheory.Paper15.truncB θ) ∂ProbabilityTheory.gaussianReal 0 (Nonneg.mk (1 + θ) ⋯) <
      θ / 20
```

### `DPTheory.Paper15.psd_entry_sq_le_diag_mul` (`theorem`, L3205)

```lean
theorem DPTheory.Paper15.psd_entry_sq_le_diag_mul :
∀ {d : ℕ} {M : Fin d → Fin d → ℝ},
  DPTheory.Paper15.IsSymmMat M →
    DPTheory.Paper15.IsPSDMat M → ∀ (j k : Fin d), M j k ^ 2 ≤ M j j * M k k
```

### `DPTheory.Paper15.inKs_outer_radius` (`theorem`, L3267)

```lean
theorem DPTheory.Paper15.inKs_outer_radius :
∀ {d s : ℕ},
  0 < d →
    ∀ {M : Fin d → Fin d → ℝ},
      DPTheory.Paper15.InKs d s M →
        DPTheory.Paper15.frobNorm M ≤ 1 ∧
          (DPTheory.Paper15.frobNorm fun j k => M j k - if j = k then (↑d)⁻¹ else 0) ≤ 2
```

### `DPTheory.Paper15.inKs_inner_ball` (`theorem`, L3309)

```lean
theorem DPTheory.Paper15.inKs_inner_ball :
∀ {d s : ℕ},
  0 < d →
    2 ≤ s →
      ∀ {Δ : Fin d → Fin d → ℝ},
        DPTheory.Paper15.IsSymmMat Δ →
          DPTheory.Paper15.matTrace Δ = 0 →
            DPTheory.Paper15.frobNorm Δ ≤ 1 / (2 * ↑d) →
              DPTheory.Paper15.InKs d s fun j k => (if j = k then (↑d)⁻¹ else 0) + Δ j k
```

### `DPTheory.Paper15.truncObj_concave_and_lipschitz` (`theorem`, L3408)

```lean
theorem DPTheory.Paper15.truncObj_concave_and_lipschitz :
∀ {d n : ℕ},
  0 < n →
    ∀ {B R0 : ℝ},
      0 ≤ R0 →
        ∀ (X : Fin n → Fin d → ℝ) (M₁ M₂ : Fin d → Fin d → ℝ),
          (∀ (t : ℝ),
              0 ≤ t →
                t ≤ 1 →
                  t * DPTheory.Paper15.truncObj B R0 X M₁ +
                      (1 - t) * DPTheory.Paper15.truncObj B R0 X M₂ ≤
                    DPTheory.Paper15.truncObj B R0 X fun j k => t * M₁ j k + (1 - t) * M₂ j k) ∧
            |DPTheory.Paper15.truncObj B R0 X M₁ - DPTheory.Paper15.truncObj B R0 X M₂| ≤
              R0 ^ 2 * DPTheory.Paper15.frobNorm fun j k => M₁ j k - M₂ j k
```

### `DPTheory.Paper15.detectSet_nonempty` (`theorem`, L3522)

```lean
theorem DPTheory.Paper15.detectSet_nonempty :
∀ {d s : ℕ}, 0 < d → 1 ≤ s → (DPTheory.Paper15.DetectSet d s).Nonempty
```

### `DPTheory.Paper15.detectSet_isPSD` (`theorem`, L3543)

```lean
theorem DPTheory.Paper15.detectSet_isPSD :
∀ {d s : ℕ} {M : Fin d → Fin d → ℝ},
  M ∈ DPTheory.Paper15.DetectSet d s → DPTheory.Paper15.IsPSDMat M
```

### `DPTheory.Paper15.truncDetectStat_sensitivity` (`theorem`, L3555)

```lean
theorem DPTheory.Paper15.truncDetectStat_sensitivity :
∀ {d n s : ℕ},
  0 < d →
    0 < n →
      1 ≤ s →
        ∀ {B R0 : ℝ},
          0 ≤ B →
            ∀ {X X' : Fin n → Fin d → ℝ},
              DPTheory.HammingAdj X X' →
                |DPTheory.Paper15.truncDetectStat s B R0 X -
                      DPTheory.Paper15.truncDetectStat s B R0 X'| ≤
                  B / ↑n
```

### `DPTheory.Paper15.approxSolver_sensitivity` (`theorem`, L3638)

```lean
theorem DPTheory.Paper15.approxSolver_sensitivity :
∀ {d n s : ℕ},
  0 < d →
    0 < n →
      1 ≤ s →
        ∀ {B R0 : ℝ},
          0 ≤ B →
            ∀ (T_hat : (Fin n → Fin d → ℝ) → ℝ),
              (∀ (X : Fin n → Fin d → ℝ),
                  |T_hat X - DPTheory.Paper15.truncDetectStat s B R0 X| ≤ B / (10 * ↑n)) →
                ∀ {X X' : Fin n → Fin d → ℝ},
                  DPTheory.HammingAdj X X' → |T_hat X - T_hat X'| ≤ 6 / 5 * B / ↑n
```

### `DPTheory.Paper15.thm_1_truncSDP_detect_probPureDP` (`theorem`, L3685)

```lean
theorem DPTheory.Paper15.thm_1_truncSDP_detect_probPureDP :
∀ {d n s : ℕ},
  0 < d →
    0 < n →
      1 ≤ s →
        ∀ {B R0 θ ε : ℝ},
          0 < B →
            0 < ε →
              ∀ (T_hat : (Fin n → Fin d → ℝ) → ℝ),
                (∀ (X : Fin n → Fin d → ℝ),
                    |T_hat X - DPTheory.Paper15.truncDetectStat s B R0 X| ≤ B / (10 * ↑n)) →
                  DPTheory.ProbPureDP (DPTheory.Paper15.truncSDPDetectMech T_hat B θ ε)
                    DPTheory.HammingAdj ε
```

### `DPTheory.Paper15.bousquet_rescaling_amgm` (`theorem`, L3717)

```lean
theorem DPTheory.Paper15.bousquet_rescaling_amgm :
∀ {EZ nv0 B t : ℝ},
  0 ≤ EZ →
    0 ≤ nv0 →
      0 ≤ B →
        0 ≤ t →
          EZ + √(2 * (nv0 + 2 * B * EZ) * t) + B * t / 3 ≤
            3 / 2 * EZ + √(2 * nv0 * t) + 7 / 3 * B * t
```

### `DPTheory.Paper15.thm_1_detection_margin_separation` (`theorem`, L3748)

```lean
theorem DPTheory.Paper15.thm_1_detection_margin_separation :
∀ {θ T_H0 T_H1 T_hat_H0 T_hat_H1 ξ0 ξ1 B : ℝ} {n : ℕ},
  0 < θ →
    0 < n →
      T_H0 ≤ 1 + 3 / 2 * (3 * θ / 40) + 3 * (θ / 16) →
        |T_hat_H0 - T_H0| ≤ θ / 16 →
          |ξ0| ≤ θ / 16 →
            1 + 19 / 20 * θ - 2 * (θ / 10) ≤ T_H1 →
              |T_hat_H1 - T_H1| ≤ θ / 10 →
                |ξ1| ≤ θ / 10 → B / ↑n ≥ 0 → T_hat_H0 + ξ0 < 1 + θ / 2 ∧ 1 + θ / 2 < T_hat_H1 + ξ1
```

### `DPTheory.Paper15.thm_1_laplace_tail_bound` (`theorem`, L3774)

```lean
theorem DPTheory.Paper15.thm_1_laplace_tail_bound :
∀ {n : ℕ},
  0 < n →
    ∀ {θ ε β : ℝ},
      0 < θ →
        θ ≤ 1 →
          0 < ε →
            0 < β →
              β < 1 →
                20 * DPTheory.Paper15.truncB θ * Real.log (4 / β) / (θ * ε) ≤ ↑n →
                  (DPTheory.Paper15.laplaceMeasure 0 (6 / 5 * DPTheory.Paper15.truncB θ / (↑n * ε)))
                      {x | θ / 16 < |x|} ≤
                    ENNReal.ofReal (β / 4)
```

### `DPTheory.Paper15.truncDetectStat_corruption_robustness` (`theorem`, L3811)

```lean
theorem DPTheory.Paper15.truncDetectStat_corruption_robustness :
∀ {d n s k : ℕ},
  0 < d →
    0 < n →
      1 ≤ s →
        ∀ {B R0 : ℝ},
          0 ≤ B →
            ∀ {X X' : Fin n → Fin d → ℝ},
              DPTheory.HammingDist X X' ≤ k →
                |DPTheory.Paper15.truncDetectStat s B R0 X -
                      DPTheory.Paper15.truncDetectStat s B R0 X'| ≤
                  ↑k * B / ↑n
```

### `DPTheory.Paper15.thm_1_truncSDP_detect_accuracy` (`theorem`, L3839)

```lean
theorem DPTheory.Paper15.thm_1_truncSDP_detect_accuracy :
∀ {d n s : ℕ},
  0 < n →
    ∀ {R0 θ ε β : ℝ},
      0 < θ →
        θ ≤ 1 →
          0 < ε →
            0 < β →
              β < 1 / 3 →
                ∀ (T_hat : (Fin n → Fin d → ℝ) → ℝ),
                  Measurable T_hat →
                    (∀ (X : Fin n → Fin d → ℝ),
                        |T_hat X -
                              DPTheory.Paper15.truncDetectStat s (DPTheory.Paper15.truncB θ) R0 X| ≤
                          DPTheory.Paper15.truncB θ / (10 * ↑n)) →
                      100 * (4 * Real.log 32) / θ ^ 2 ≤ ↑n →
                        20 * DPTheory.Paper15.truncB θ * Real.log (4 / β) / (θ * ε) ≤ ↑n →
                          ∀ (P0_data P1_data : MeasureTheory.Measure (Fin n → Fin d → ℝ))
                            [MeasureTheory.IsProbabilityMeasure P0_data]
                            [MeasureTheory.IsProbabilityMeasure P1_data],
                            P0_data
                                  {X |
                                    ¬DPTheory.Paper15.truncDetectStat s (DPTheory.Paper15.truncB θ)
                                          R0 X ≤
                                        1 + 3 / 2 * (3 * θ / 40) + 3 * (θ / 16)} ≤
                                ENNReal.ofReal (β / 3) →
                              P1_data
                                    {X |
                                      ¬1 + 19 / 20 * θ - 2 * (θ / 10) ≤
                                          DPTheory.Paper15.truncDetectStat s
                                            (DPTheory.Paper15.truncB θ) R0 X} ≤
                                  ENNReal.ofReal (3 * β / 8) →
                                (P0_data.bind
                                        (DPTheory.Paper15.truncSDPDetectMech T_hat
                                          (DPTheory.Paper15.truncB θ) θ ε))
                                      {true} ≤
                                    ENNReal.ofReal β ∧
                                  (P1_data.bind
                                        (DPTheory.Paper15.truncSDPDetectMech T_hat
                                          (DPTheory.Paper15.truncB θ) θ ε))
                                      {false} ≤
                                    ENNReal.ofReal β
```

### `DPTheory.Paper15.normSq_restrictVec` (`theorem`, L4039)

```lean
theorem DPTheory.Paper15.normSq_restrictVec :
∀ {d : ℕ} (S : Finset (Fin d)) (v : Fin d → ℝ),
  DPTheory.Paper15.normSq (DPTheory.Paper15.restrictVec S v) = ∑ j ∈ S, v j ^ 2
```

### `DPTheory.Paper15.topK_normSq_ge_ratio` (`theorem`, L4051)

```lean
theorem DPTheory.Paper15.topK_normSq_ge_ratio :
∀ {d s k : ℕ} {v : Fin d → ℝ},
  DPTheory.Paper15.IsSparseUnit s v →
    1 ≤ k →
      k ≤ s →
        ∀ {Sstar : Finset (Fin d)},
          (DPTheory.Paper15.IsTopK Sstar k fun j => |v j|) →
            ↑k / ↑s ≤ DPTheory.Paper15.normSq (DPTheory.Paper15.restrictVec Sstar v)
```

### `DPTheory.Paper15.lemma_4_1_minkowski_tail` (`theorem`, L4158)

```lean
theorem DPTheory.Paper15.lemma_4_1_minkowski_tail :
∀ {d s : ℕ} {v u G : Fin d → ℝ} {lam τ : ℝ},
  DPTheory.Paper15.IsSparseUnit s v →
    0 < lam →
      0 ≤ τ →
        ∀ {Shat : Finset (Fin d)},
          (DPTheory.Paper15.IsTopK Shat s fun j => |u j| + G j) →
            (∀ (j : Fin d), |u j - lam * v j| + |G j| ≤ τ) →
              DPTheory.Paper15.l2Norm (DPTheory.Paper15.restrictVec Shatᶜ v) ≤ 2 * √↑s * τ / lam
```

### `DPTheory.Paper15.lemma_4_1_minkowski_swapping` (`theorem`, L4214)

```lean
theorem DPTheory.Paper15.lemma_4_1_minkowski_swapping :
∀ {d s k : ℕ} {v u G : Fin d → ℝ} {lam τ : ℝ},
  DPTheory.Paper15.IsSparseUnit s v →
    0 < lam →
      0 ≤ τ →
        1 ≤ k →
          k ≤ s →
            ∀ {Sstar Shat : Finset (Fin d)},
              (DPTheory.Paper15.IsTopK Sstar k fun j => |v j|) →
                (DPTheory.Paper15.IsTopK Shat k fun j => |u j| + G j) →
                  (∀ (j : Fin d), |u j - lam * v j| + |G j| ≤ τ) →
                    (DPTheory.Paper15.l2Norm (DPTheory.Paper15.restrictVec Sstar v) -
                            2 * √↑k * τ / lam ≤
                          DPTheory.Paper15.l2Norm (DPTheory.Paper15.restrictVec Shat v) ∧
                        √(↑k / ↑s) - 2 * √↑k * τ / lam ≤
                          DPTheory.Paper15.l2Norm (DPTheory.Paper15.restrictVec Shat v)) ∧
                      (k = s →
                        DPTheory.Paper15.l2Norm (DPTheory.Paper15.restrictVec Shatᶜ v) ≤
                          2 * √↑s * τ / lam)
```

### `DPTheory.Paper15.gsppm_batch_weights_sum_lt_one` (`theorem`, L4348)

```lean
theorem DPTheory.Paper15.gsppm_batch_weights_sum_lt_one :
∀ {T : ℕ},
  1 ≤ T →
    ∑ t ∈ Finset.range T, (3 / 8 * 4⁻¹ ^ t + 1 / (2 * ↑T)) = 1 / 2 * (1 - 4⁻¹ ^ T) + 1 / 2 ∧
      ∑ t ∈ Finset.range T, (3 / 8 * 4⁻¹ ^ t + 1 / (2 * ↑T)) < 1
```

### `DPTheory.Paper15.gsppm_powerIterate_sensitivity` (`theorem`, L4373)

```lean
theorem DPTheory.Paper15.gsppm_powerIterate_sensitivity :
∀ {d m : ℕ},
  0 < m →
    ∀ {B : ℝ},
      0 ≤ B →
        ∀ (w : Fin d → ℝ) {D D' : Fin m → Fin d → ℝ},
          DPTheory.HammingAdj D D' →
            ∀ (j : Fin d),
              |DPTheory.Paper15.powerIterate B w D j - DPTheory.Paper15.powerIterate B w D' j| ≤
                2 * B / ↑m
```

### `DPTheory.Paper15.gsppm_zcdp_budget_lt_eps` (`theorem`, L4418)

```lean
theorem DPTheory.Paper15.gsppm_zcdp_budget_lt_eps :
∀ {ε δ : ℝ},
  0 < ε →
    ε ≤ 1 →
      0 < δ →
        δ < 1 / 2 →
          have ρ := ε ^ 2 / (16 * Real.log (1 / δ));
          ρ + 2 * √(ρ * Real.log (1 / δ)) < ε
```

### `DPTheory.Paper15.expPartitionSubset_pos` (`theorem`, L4451)

```lean
theorem DPTheory.Paper15.expPartitionSubset_pos :
∀ {α : Type u_1} {Ω : Type u_2} [inst : DecidableEq Ω] {S : Finset Ω},
  S.Nonempty → ∀ (c : ℝ) (u : α → Ω → ℝ) (x : α), 0 < DPTheory.Paper15.expPartitionSubset S c u x
```

### `DPTheory.Paper15.expMechSubsetPMF_apply_mem` (`theorem`, L4482)

```lean
theorem DPTheory.Paper15.expMechSubsetPMF_apply_mem :
∀ {α : Type u_1} {Ω : Type u_2} [inst : Fintype Ω] [inst_1 : DecidableEq Ω] {S : Finset Ω}
  (hS : S.Nonempty) (u : α → Ω → ℝ) (Δ ε : ℝ) (x : α) {ω : Ω},
  ω ∈ S →
    (DPTheory.Paper15.expMechSubsetPMF S hS u Δ ε x) ω =
      ENNReal.ofReal
        (Real.exp (ε / (2 * Δ) * u x ω) / DPTheory.Paper15.expPartitionSubset S (ε / (2 * Δ)) u x)
```

### `DPTheory.Paper15.expMechSubsetPMF_apply_notMem` (`theorem`, L4488)

```lean
theorem DPTheory.Paper15.expMechSubsetPMF_apply_notMem :
∀ {α : Type u_1} {Ω : Type u_2} [inst : Fintype Ω] [inst_1 : DecidableEq Ω] {S : Finset Ω}
  (hS : S.Nonempty) (u : α → Ω → ℝ) (Δ ε : ℝ) (x : α) {ω : Ω},
  ω ∉ S → (DPTheory.Paper15.expMechSubsetPMF S hS u Δ ε x) ω = 0
```

### `DPTheory.Paper15.expMechSubsetPMF_mem_support_iff` (`theorem`, L4493)

```lean
theorem DPTheory.Paper15.expMechSubsetPMF_mem_support_iff :
∀ {α : Type u_1} {Ω : Type u_2} [inst : Fintype Ω] [inst_1 : DecidableEq Ω] {S : Finset Ω}
  (hS : S.Nonempty) (u : α → Ω → ℝ) (Δ ε : ℝ) (x : α) (ω : Ω),
  ω ∈ (DPTheory.Paper15.expMechSubsetPMF S hS u Δ ε x).support ↔ ω ∈ S
```

### `DPTheory.Paper15.expMechSubsetPMF_probPureDP` (`theorem`, L4505)

```lean
theorem DPTheory.Paper15.expMechSubsetPMF_probPureDP :
∀ {α : Type u_1} {Ω : Type u_2} [inst : Fintype Ω] [inst_1 : DecidableEq Ω]
  [inst_2 : MeasurableSpace Ω] [MeasurableSingletonClass Ω] {Adj : α → α → Prop} {S : Finset Ω}
  (hS : S.Nonempty) {u : α → Ω → ℝ} {Δ ε : ℝ},
  0 < Δ →
    0 ≤ ε →
      (∀ (x y : α), Adj x y → ∀ ω ∈ S, |u x ω - u y ω| ≤ Δ) →
        DPTheory.ProbPureDP (fun x => (DPTheory.Paper15.expMechSubsetPMF S hS u Δ ε x).toMeasure)
          Adj ε
```

### `DPTheory.Paper15.remainingIndices_nonempty` (`theorem`, L4562)

```lean
theorem DPTheory.Paper15.remainingIndices_nonempty :
∀ {d j : ℕ}, j < d → ∀ (h : Fin j → Fin d), (DPTheory.Paper15.remainingIndices h).Nonempty
```

### `DPTheory.Paper15.peelNoReplPMF_support_injective` (`theorem`, L4590)

```lean
theorem DPTheory.Paper15.peelNoReplPMF_support_injective :
∀ {α : Type u_1} {d : ℕ} [inst : NeZero d] (score : α → Fin d → ℝ) (Δ ε0 : ℝ) {k : ℕ},
  k ≤ d →
    ∀ (x : α) {sel : Fin k → Fin d},
      sel ∈ (DPTheory.Paper15.peelNoReplPMF score Δ ε0 k x).support → Function.Injective sel
```

### `DPTheory.Paper15.peelNoReplPMF_support_card_eq` (`theorem`, L4634)

```lean
theorem DPTheory.Paper15.peelNoReplPMF_support_card_eq :
∀ {α : Type u_1} {d : ℕ} [inst : NeZero d] (score : α → Fin d → ℝ) (Δ ε0 : ℝ) {k : ℕ},
  k ≤ d →
    ∀ (x : α) {sel : Fin k → Fin d},
      sel ∈ (DPTheory.Paper15.peelNoReplPMF score Δ ε0 k x).support →
        (Finset.image sel Finset.univ).card = k
```

### `DPTheory.Paper15.peelNoReplPMF_no_repeats_d2_k2` (`theorem`, L4643)

```lean
theorem DPTheory.Paper15.peelNoReplPMF_no_repeats_d2_k2 :
∀ {α : Type u_1} (score : α → Fin 2 → ℝ) (Δ ε0 : ℝ) (x : α),
  ¬∃ sel ∈ (DPTheory.Paper15.peelNoReplPMF score Δ ε0 2 x).support, sel 0 = sel 1
```

### `DPTheory.Paper15.peelNoReplPMF_probPureDP` (`theorem`, L4653)

```lean
theorem DPTheory.Paper15.peelNoReplPMF_probPureDP :
∀ {α : Type u_1} {d : ℕ} [inst : NeZero d] {Adj : α → α → Prop} {score : α → Fin d → ℝ} {Δ ε0 : ℝ}
  {k : ℕ},
  k ≤ d →
    0 < Δ →
      0 ≤ ε0 →
        (∀ (x y : α), Adj x y → ∀ (idx : Fin d), |score x idx - score y idx| ≤ Δ) →
          DPTheory.ProbPureDP (fun x => (DPTheory.Paper15.peelNoReplPMF score Δ ε0 k x).toMeasure)
            Adj (↑k * ε0)
```

### `DPTheory.Paper15.peelNoReplPMF_probZCDP` (`theorem`, L4669)

```lean
theorem DPTheory.Paper15.peelNoReplPMF_probZCDP :
∀ {α : Type u_1} {d : ℕ} [inst : NeZero d] {Adj : α → α → Prop},
  (∀ (x y : α), Adj x y → Adj y x) →
    ∀ {score : α → Fin d → ℝ} {Δ ε0 : ℝ} {k : ℕ},
      k ≤ d →
        0 < Δ →
          0 ≤ ε0 →
            (∀ (x y : α), Adj x y → ∀ (idx : Fin d), |score x idx - score y idx| ≤ Δ) →
              DPTheory.ProbZCDP (fun x => (DPTheory.Paper15.peelNoReplPMF score Δ ε0 k x).toMeasure)
                Adj (↑k * (ε0 ^ 2 / 2))
```

### `DPTheory.Paper15.peelNoReplPMF_apply_eq_plackettLuce` (`theorem`, L4694)

```lean
theorem DPTheory.Paper15.peelNoReplPMF_apply_eq_plackettLuce :
∀ {α : Type u_1} {d : ℕ} [inst : NeZero d] (score : α → Fin d → ℝ) (Δ ε0 : ℝ) {k : ℕ},
  k ≤ d →
    ∀ (x : α) (sel : Fin k → Fin d),
      (DPTheory.Paper15.peelNoReplPMF score Δ ε0 k x) sel =
        if Function.Injective sel then
          ENNReal.ofReal
            (DPTheory.Paper15.plackettLuceWeight Finset.univ
              (fun i => Real.exp (ε0 / (2 * Δ) * score x i)) sel)
        else 0
```

### `DPTheory.Paper15.measurable_expProbDensity` (`theorem`, L4809)

```lean
theorem DPTheory.Paper15.measurable_expProbDensity :
∀ (w : ℝ), Measurable fun t => if 0 < t then ENNReal.ofReal (w * Real.exp (-(w * t))) else 0
```

### `DPTheory.Paper15.expProbMeasure_Ioi` (`theorem`, L4815)

```lean
theorem DPTheory.Paper15.expProbMeasure_Ioi :
∀ {w : ℝ},
  0 < w →
    ∀ {a : ℝ},
      0 ≤ a → (DPTheory.Paper15.expProbMeasure w) (Set.Ioi a) = ENNReal.ofReal (Real.exp (-(w * a)))
```

### `DPTheory.Paper15.isProbabilityMeasure_expProbMeasure` (`theorem`, L4833)

```lean
theorem DPTheory.Paper15.isProbabilityMeasure_expProbMeasure :
∀ {w : ℝ}, 0 < w → MeasureTheory.IsProbabilityMeasure (DPTheory.Paper15.expProbMeasure w)
```

### `DPTheory.Paper15.lintegral_pi_update_coord` (`theorem`, L4850)

```lean
theorem DPTheory.Paper15.lintegral_pi_update_coord :
∀ {d : ℕ} (μ : Fin d → MeasureTheory.Measure ℝ)
  [∀ (i : Fin d), MeasureTheory.IsProbabilityMeasure (μ i)] (j₀ : Fin d)
  {F : (Fin d → ℝ) → ENNReal},
  Measurable F →
    ∫⁻ (u : Fin d → ℝ), F u ∂MeasureTheory.Measure.pi μ =
      ∫⁻ (t : ℝ), ∫⁻ (u : Fin d → ℝ), F (Function.update u j₀ t) ∂MeasureTheory.Measure.pi μ ∂μ j₀
```

### `DPTheory.Paper15.measurableSet_orderedTopKExpEvent` (`theorem`, L4912)

```lean
theorem DPTheory.Paper15.measurableSet_orderedTopKExpEvent :
∀ {d k : ℕ} (S : Finset (Fin d)) (a : ℝ) (sel : Fin k → Fin d),
  MeasurableSet (DPTheory.Paper15.orderedTopKExpEvent S a sel)
```

### `DPTheory.Paper15.competingExp_orderedTopK_measure` (`theorem`, L4935)

```lean
theorem DPTheory.Paper15.competingExp_orderedTopK_measure :
∀ {d : ℕ} {w : Fin d → ℝ},
  (∀ (i : Fin d), 0 < w i) →
    ∀ (k : ℕ) (S : Finset (Fin d)) (sel : Fin k → Fin d),
      Function.Injective sel →
        (∀ (r : Fin k), sel r ∈ S) →
          ∀ (a : ℝ),
            0 ≤ a →
              (MeasureTheory.Measure.pi fun i => DPTheory.Paper15.expProbMeasure (w i))
                  (DPTheory.Paper15.orderedTopKExpEvent S a sel) =
                ENNReal.ofReal
                  (DPTheory.Paper15.plackettLuceWeight S w sel * Real.exp ((-∑ i ∈ S, w i) * a))
```

### `DPTheory.Paper15.gumbel_topK_order_law_eq_peelNoReplPMF` (`theorem`, L5169)

```lean
theorem DPTheory.Paper15.gumbel_topK_order_law_eq_peelNoReplPMF :
∀ {α : Type u_1} {d : ℕ} [inst : NeZero d] (score : α → Fin d → ℝ) {Δ ε0 : ℝ},
  0 < Δ →
    0 < ε0 →
      ∀ {k : ℕ},
        k ≤ d →
          ∀ (x : α) {sel : Fin k → Fin d},
            Function.Injective sel →
              have c := ε0 / (2 * Δ);
              have w := fun i => Real.exp (c * score x i);
              have gumbelScore := fun u i => -(1 / c) * Real.log (u i);
              have topKOrderEvent :=
                {u |
                  (∀ (i : Fin d), 0 < u i) ∧
                    (∀ (r₁ r₂ : Fin k), r₁ < r₂ → gumbelScore u (sel r₂) < gumbelScore u (sel r₁)) ∧
                      ∀ (r : Fin k),
                        ∀ i ∉ Finset.image sel Finset.univ,
                          gumbelScore u i < gumbelScore u (sel r)};
              (MeasureTheory.Measure.pi fun i => DPTheory.Paper15.expProbMeasure (w i))
                    topKOrderEvent =
                  (DPTheory.Paper15.peelNoReplPMF score Δ ε0 k x) sel ∧
                ∀ u ∈ topKOrderEvent,
                  DPTheory.Paper15.IsTopK (Finset.image sel Finset.univ) k (gumbelScore u)
```

### `DPTheory.Paper15.gsppm_batch_probZCDP_and_probApproxDP` (`theorem`, L5231)

```lean
theorem DPTheory.Paper15.gsppm_batch_probZCDP_and_probApproxDP :
∀ {d m k : ℕ} [inst : NeZero d],
  0 < m →
    1 ≤ k →
      k ≤ d →
        ∀ {B ε δ : ℝ},
          0 < B →
            0 < ε →
              ε ≤ 1 →
                0 < δ →
                  δ < 1 / 2 →
                    ∀ (w : Fin d → ℝ),
                      have Δinf := 2 * B / ↑m;
                      have εpeel := ε / (4 * √(↑k * Real.log (1 / δ)));
                      have peelPMF :=
                        DPTheory.Paper15.peelNoReplPMF
                          (fun X idx => |DPTheory.Paper15.powerIterate B w X idx|) Δinf εpeel k;
                      have σ := 4 * Δinf * √(↑k * Real.log (1 / δ)) / ε;
                      have v := Nonneg.mk (σ ^ 2) ⋯;
                      have gaussStage := fun D sel =>
                        DPTheory.Paper15.gaussianVecMech
                          (fun X r => DPTheory.Paper15.powerIterate B w X (sel r)) v D;
                      have batchMech := fun D =>
                        (peelPMF D).toMeasure.compProd
                          (ProbabilityTheory.Kernel.ofFunOfCountable (gaussStage D));
                      (∀ (D : Fin m → Fin d → ℝ),
                          ∀ sel ∈ (peelPMF D).support,
                            Function.Injective sel ∧ (Finset.image sel Finset.univ).card = k) ∧
                        DPTheory.ProbZCDP batchMech DPTheory.HammingAdj
                            (ε ^ 2 / (16 * Real.log (1 / δ))) ∧
                          DPTheory.ProbApproxDP batchMech DPTheory.HammingAdj ε δ
```

### `DPTheory.Paper15.gsppm_pure_batch_probPureDP` (`theorem`, L5338)

```lean
theorem DPTheory.Paper15.gsppm_pure_batch_probPureDP :
∀ {d m k : ℕ} [inst : NeZero d],
  0 < m →
    1 ≤ k →
      k ≤ d →
        ∀ {B ε : ℝ},
          0 < B →
            0 < ε →
              ∀ (w : Fin d → ℝ),
                have Δinf := 2 * B / ↑m;
                have εpeel := ε / (2 * ↑k);
                have peelPMF :=
                  DPTheory.Paper15.peelNoReplPMF
                    (fun X idx => |DPTheory.Paper15.powerIterate B w X idx|) Δinf εpeel k;
                have Δ₂ := √↑k * Δinf;
                have bLap := 2 * Δ₂ / ε;
                have lapStage := fun D sel =>
                  DPTheory.Paper15.l2BallLaplaceMech
                    (fun X r => DPTheory.Paper15.powerIterate B w X (sel r)) bLap D;
                have batchMech := fun D =>
                  (peelPMF D).toMeasure.compProd
                    (ProbabilityTheory.Kernel.ofFunOfCountable (lapStage D));
                (∀ (D : Fin m → Fin d → ℝ),
                    ∀ sel ∈ (peelPMF D).support,
                      Function.Injective sel ∧ (Finset.image sel Finset.univ).card = k) ∧
                  DPTheory.ProbPureDP batchMech DPTheory.HammingAdj ε
```

### `DPTheory.Paper15.gsppm_ratio_cancel` (`theorem`, L5404)

```lean
theorem DPTheory.Paper15.gsppm_ratio_cancel :
∀ {s t : ℕ},
  1 ≤ s → ∀ {γ : ℝ}, min (1 / 2) (2 ^ t / √(2 * ↑s)) ≤ γ → √↑(min s (8 * 4 ^ t)) / γ ≤ 4 * √↑s
```

### `DPTheory.Paper15.gsppm_doubling_step` (`theorem`, L5449)

```lean
theorem DPTheory.Paper15.gsppm_doubling_step :
∀ {d s t : ℕ},
  1 ≤ s →
    ∀ {v e : Fin d → ℝ} {Shat : Finset (Fin d)} {θ γ : ℝ},
      0 < θ →
        0 < γ →
          (∀ j ∉ Shat, e j = 0) →
            3 / 4 * √(↑(min s (8 * 4 ^ t)) / ↑s) ≤
                DPTheory.Paper15.l2Norm (DPTheory.Paper15.restrictVec Shat v) →
              DPTheory.Paper15.l2Norm e ≤
                  1 / 6 * (θ * γ * DPTheory.Paper15.l2Norm (DPTheory.Paper15.restrictVec Shat v)) →
                have uhat := (θ * γ) • DPTheory.Paper15.restrictVec Shat v + e;
                DPTheory.Paper15.l2Norm uhat ≠ 0 ∧
                  min (1 / 2) (2 ^ (t + 1) / √(2 * ↑s)) ≤
                    |DPTheory.Paper15.dot ((DPTheory.Paper15.l2Norm uhat)⁻¹ • uhat) v|
```

### `DPTheory.Paper15.thm_2_gsppm_final_refinement` (`theorem`, L5551)

```lean
theorem DPTheory.Paper15.thm_2_gsppm_final_refinement :
∀ {d s : ℕ},
  1 ≤ s →
    ∀ {v u G etilde : Fin d → ℝ} {Shat : Finset (Fin d)} {θ γ_T τ α : ℝ},
      DPTheory.Paper15.IsSparseUnit s v →
        0 < θ →
          1 / 2 ≤ γ_T →
            0 ≤ τ →
              α < 1 →
                (DPTheory.Paper15.IsTopK Shat s fun j => |u j| + G j) →
                  (∀ (j : Fin d), |u j - θ * γ_T * v j| + |G j| ≤ τ) →
                    (∀ j ∉ Shat, etilde j = 0) →
                      4 * √↑s * τ / θ + DPTheory.Paper15.l2Norm etilde ≤ α →
                        have y := DPTheory.Paper15.restrictVec Shat v + etilde;
                        DPTheory.Paper15.l2Norm y ≠ 0 ∧
                          DPTheory.Paper15.sinAngle ((DPTheory.Paper15.l2Norm y)⁻¹ • y) v ≤ α
```

### `DPTheory.Paper15.dual_geom_batch_weights_sum_lt_one` (`theorem`, L5598)

```lean
theorem DPTheory.Paper15.dual_geom_batch_weights_sum_lt_one :
∀ {T : ℕ},
  1 ≤ T →
    ∑ t ∈ Finset.range T, (3 / 8 * 4⁻¹ ^ t + 1 / 4 * 2⁻¹ ^ (T - 1 - t)) =
        1 / 2 * (1 - 4⁻¹ ^ T) + 1 / 2 * (1 - 2⁻¹ ^ T) ∧
      ∑ t ∈ Finset.range T, (3 / 8 * 4⁻¹ ^ t + 1 / 4 * 2⁻¹ ^ (T - 1 - t)) < 1
```

### `DPTheory.Paper15.dual_geom_reverse_weight_lower` (`theorem`, L5623)

```lean
theorem DPTheory.Paper15.dual_geom_reverse_weight_lower :
∀ {s T t : ℕ},
  1 ≤ s →
    1 ≤ T →
      t < T →
        s ≤ 2 ∧ T = 1 ∨ 2 < s ∧ 2 ^ (T - 1) ≤ √(↑s / 2) →
          1 / 2 * √(↑(min s (8 * 4 ^ t)) / ↑s) ≤ 2⁻¹ ^ (T - 1 - t)
```

### `DPTheory.Paper15.dense_step_zcdp_budget_lt_eps` (`theorem`, L5678)

```lean
theorem DPTheory.Paper15.dense_step_zcdp_budget_lt_eps :
∀ {ε δ : ℝ},
  0 < ε →
    ε ≤ 1 →
      0 < δ →
        δ < 1 / 2 →
          have ρ := ε ^ 2 / (8 * Real.log (1 / δ));
          ρ + 2 * √(ρ * Real.log (1 / δ)) < ε
```

### `DPTheory.Paper15.dense_power_iteration_recurrence` (`theorem`, L5711)

```lean
theorem DPTheory.Paper15.dense_power_iteration_recurrence :
∀ {d : ℕ} {v e : Fin d → ℝ} {θ γ : ℝ},
  DPTheory.Paper15.IsUnitVec v →
    0 < θ →
      0 < γ →
        |DPTheory.Paper15.dot e v| ≤ θ * γ / 8 →
          DPTheory.Paper15.l2Norm e ≤ θ / 4 →
            have z := (θ * γ) • v + e;
            DPTheory.Paper15.l2Norm z ≠ 0 ∧
              7 / 8 * γ / (γ + 1 / 4) ≤
                  |DPTheory.Paper15.dot ((DPTheory.Paper15.l2Norm z)⁻¹ • z) v| ∧
                (γ ≤ 1 / 3 →
                    3 / 2 * γ ≤ |DPTheory.Paper15.dot ((DPTheory.Paper15.l2Norm z)⁻¹ • z) v|) ∧
                  (1 / 3 ≤ γ → 1 / 2 ≤ |DPTheory.Paper15.dot ((DPTheory.Paper15.l2Norm z)⁻¹ • z) v|)
```

### `DPTheory.Paper15.majority_ball_consensus_boosting` (`theorem`, L5765)

```lean
theorem DPTheory.Paper15.majority_ball_consensus_boosting :
∀ {d M : ℕ} {v : Fin d → ℝ},
  DPTheory.Paper15.IsUnitVec v →
    ∀ (vhat : Fin M → Fin d → ℝ),
      (∀ (j : Fin M), DPTheory.Paper15.IsUnitVec (vhat j)) →
        ∀ {α : ℝ},
          M < 2 * {j | DPTheory.Paper15.sinAngle (vhat j) v ≤ α / 3}.card →
            (∃ r, M < 2 * {j | DPTheory.Paper15.sinAngle (vhat j) (vhat r) ≤ 2 * α / 3}.card) ∧
              ∀ (r : Fin M),
                M < 2 * {j | DPTheory.Paper15.sinAngle (vhat j) (vhat r) ≤ 2 * α / 3}.card →
                  DPTheory.Paper15.sinAngle (vhat r) v ≤ α
```

### `DPTheory.Paper15.open_window_exact_thresholds` (`theorem`, L5814)

```lean
theorem DPTheory.Paper15.open_window_exact_thresholds :
∀ {d s θ ε : ℝ},
  1 < d →
    √d < s →
      s < d →
        0 < θ →
          0 < ε →
            have L := max (d / θ ^ 2) (s / (θ * ε));
            (L < s ^ 2 / θ ^ 2 ↔ 1 / s < ε / θ) ∧
              (d / θ ^ 2 < d / (θ * ε) ↔ ε / θ < 1) ∧
                s / (θ * ε) < d / (θ * ε) ∧
                  have s0 := d ^ (2 / 3);
                  have ε0 := d ^ (-(1 / 3));
                  s0 ^ 2 = d ^ (4 / 3) ∧
                    d + d / ε0 = d + d ^ (4 / 3) ∧ max d (s0 / ε0) = d ∧ s0 ^ 2 / d = d ^ (1 / 3)
```

### `DPTheory.Paper15.open_window_sum_ratio_peak` (`theorem`, L5876)

```lean
theorem DPTheory.Paper15.open_window_sum_ratio_peak :
∀ {d s θ ε : ℝ},
  1 < d →
    0 < s →
      0 < θ →
        0 < ε →
          have L_sum := d / θ ^ 2 + s / (θ * ε);
          have U_sum := min (s ^ 2 / θ ^ 2) (d / θ ^ 2 + d / (θ * ε)) + s / (θ * ε);
          U_sum / L_sum ≤ 1 + min (s ^ 2 / d) (s * ε / θ) ∧
            U_sum / L_sum ≤ 1 + min (θ / ε) (d / s) ∧
              U_sum / L_sum ≤ 1 + d ^ (1 / 3) ∧
                have s0 := d ^ (2 / 3);
                have ε0 := d ^ (-(1 / 3));
                have L0 := d / 1 ^ 2 + s0 / (1 * ε0);
                have U0 := min (s0 ^ 2 / 1 ^ 2) (d / 1 ^ 2 + d / (1 * ε0)) + s0 / (1 * ε0);
                U0 / L0 = (1 + d ^ (1 / 3)) / 2 ∧ 1 / 2 * d ^ (1 / 3) ≤ U0 / L0
```

### `DPTheory.Paper15.disjoint_batch_hamming_split` (`theorem`, L5999)

```lean
theorem DPTheory.Paper15.disjoint_batch_hamming_split :
∀ {n R : ℕ} {α : Type u_1} [inst : DecidableEq α] (sz : ℕ → ℕ)
  (slot : (r : Fin R) × Fin (sz ↑r) ↪ Fin n) (D D' : Fin n → α),
  DPTheory.HammingAdj D D' →
    (∀ (r : Fin R), (fun i => D (slot ⟨r, i⟩)) = fun i => D' (slot ⟨r, i⟩)) ∨
      ∃ r₀,
        (DPTheory.HammingAdj (fun i => D (slot ⟨r₀, i⟩)) fun i => D' (slot ⟨r₀, i⟩)) ∧
          ∀ (r : Fin R), r ≠ r₀ → (fun i => D (slot ⟨r, i⟩)) = fun i => D' (slot ⟨r, i⟩)
```

### `DPTheory.Paper15.thm_2_gsppm_multi_batch_probApproxDP` (`theorem`, L6053)

```lean
theorem DPTheory.Paper15.thm_2_gsppm_multi_batch_probApproxDP :
∀ {n d R : ℕ} {β : Type u_1} [inst : MeasurableSpace β] (sz : ℕ → ℕ)
  (slot : (r : Fin R) × Fin (sz ↑r) ↪ Fin n)
  (κ : (j : ℕ) → (Fin (sz j) → Fin d → ℝ) → ProbabilityTheory.Kernel (Fin j → β) β)
  [∀ (j : ℕ) (b : Fin (sz j) → Fin d → ℝ), ProbabilityTheory.IsMarkovKernel (κ j b)] {ε δ : ℝ},
  0 ≤ ε →
    0 ≤ δ →
      (∀ (r : Fin R) (h : Fin ↑r → β),
          DPTheory.ApproxDP (fun b => (κ (↑r) b) h) DPTheory.HammingAdj ε δ) →
        DPTheory.ProbApproxDP
          (DPTheory.adaptivePi
            (fun j D => κ j (if hj : j < R then fun i => D (slot ⟨⟨j, hj⟩, i⟩) else fun x x_1 => 0))
            R)
          DPTheory.HammingAdj ε δ
```

### `DPTheory.Paper15.cor_2_1_pure_gsppm_multi_batch_probPureDP` (`theorem`, L6086)

```lean
theorem DPTheory.Paper15.cor_2_1_pure_gsppm_multi_batch_probPureDP :
∀ {n d R : ℕ} {β : Type u_1} [inst : MeasurableSpace β] (sz : ℕ → ℕ)
  (slot : (r : Fin R) × Fin (sz ↑r) ↪ Fin n)
  (κ : (j : ℕ) → (Fin (sz j) → Fin d → ℝ) → ProbabilityTheory.Kernel (Fin j → β) β)
  [∀ (j : ℕ) (b : Fin (sz j) → Fin d → ℝ), ProbabilityTheory.IsMarkovKernel (κ j b)] {ε : ℝ},
  0 ≤ ε →
    (∀ (r : Fin R) (h : Fin ↑r → β),
        DPTheory.PureDP (fun b => (κ (↑r) b) h) DPTheory.HammingAdj ε) →
      DPTheory.ProbPureDP
        (DPTheory.adaptivePi
          (fun j D => κ j (if hj : j < R then fun i => D (slot ⟨⟨j, hj⟩, i⟩) else fun x x_1 => 0))
          R)
        DPTheory.HammingAdj ε
```

### `DPTheory.Paper15.measurable_embedSelected` (`theorem`, L6124)

```lean
theorem DPTheory.Paper15.measurable_embedSelected :
∀ {d k : ℕ} (sel : Fin k → Fin d), Measurable (DPTheory.Paper15.embedSelected sel)
```

### `DPTheory.Paper15.normalizeOrE0_isUnitVec` (`theorem`, L6139)

```lean
theorem DPTheory.Paper15.normalizeOrE0_isUnitVec :
∀ {d : ℕ} [inst : NeZero d] (u : Fin d → ℝ),
  DPTheory.Paper15.IsUnitVec (DPTheory.Paper15.normalizeOrE0 u)
```

### `DPTheory.Paper15.measurable_normalizeOrE0` (`theorem`, L6152)

```lean
theorem DPTheory.Paper15.measurable_normalizeOrE0 :
∀ {d : ℕ} [inst : NeZero d], Measurable DPTheory.Paper15.normalizeOrE0
```

### `DPTheory.Paper15.measurable_extractLastVec` (`theorem`, L6167)

```lean
theorem DPTheory.Paper15.measurable_extractLastVec :
∀ {d : ℕ} [inst : NeZero d] (j : ℕ), Measurable DPTheory.Paper15.extractLastVec
```

### `DPTheory.Paper15.exists_disjoint_slot_of_sum_le` (`theorem`, L6173)

```lean
theorem DPTheory.Paper15.exists_disjoint_slot_of_sum_le :
∀ {R n : ℕ} (sz : ℕ → ℕ), ∑ r, sz ↑r ≤ n → Nonempty ((r : Fin R) × Fin (sz ↑r) ↪ Fin n)
```

### `DPTheory.Paper15.gsppmInitScore_sensitivity` (`theorem`, L6208)

```lean
theorem DPTheory.Paper15.gsppmInitScore_sensitivity :
∀ {d m : ℕ},
  0 < m →
    ∀ {B0 : ℝ},
      0 ≤ B0 →
        ∀ {D D' : Fin m → Fin d → ℝ},
          DPTheory.HammingAdj D D' →
            ∀ (j : Fin d),
              |DPTheory.Paper15.gsppmInitScore B0 D j - DPTheory.Paper15.gsppmInitScore B0 D' j| ≤
                B0 / ↑m
```

### `DPTheory.Paper15.isProbabilityMeasure_gsppmInitMeasure` (`theorem`, L6245)

```lean
theorem DPTheory.Paper15.isProbabilityMeasure_gsppmInitMeasure :
∀ {d m : ℕ} [inst : NeZero d] (B0 ε : ℝ) (D : Fin m → Fin d → ℝ),
  MeasureTheory.IsProbabilityMeasure (DPTheory.Paper15.gsppmInitMeasure B0 ε D)
```

### `DPTheory.Paper15.gsppmInitMeasure_probPureDP` (`theorem`, L6251)

```lean
theorem DPTheory.Paper15.gsppmInitMeasure_probPureDP :
∀ {d m : ℕ} [inst : NeZero d],
  0 < m →
    ∀ {B0 ε : ℝ},
      0 < B0 →
        0 ≤ ε → DPTheory.ProbPureDP (DPTheory.Paper15.gsppmInitMeasure B0 ε) DPTheory.HammingAdj ε
```

### `DPTheory.Paper15.measurable_powerIterate_vec` (`theorem`, L6262)

```lean
theorem DPTheory.Paper15.measurable_powerIterate_vec :
∀ {d m : ℕ} (B : ℝ) (D : Fin m → Fin d → ℝ) (idx : Fin d),
  Measurable fun w => DPTheory.Paper15.powerIterate B w D idx
```

### `DPTheory.Paper15.measurable_peelNoRepl_powerIterate` (`theorem`, L6273)

```lean
theorem DPTheory.Paper15.measurable_peelNoRepl_powerIterate :
∀ {d m k : ℕ} [inst : NeZero d],
  k ≤ d →
    ∀ (B Δ εpeel : ℝ) (D : Fin m → Fin d → ℝ) (sel : Fin k → Fin d),
      Measurable fun w =>
        (DPTheory.Paper15.peelNoReplPMF (fun X idx => |DPTheory.Paper15.powerIterate B w X idx|) Δ
            εpeel k D)
          sel
```

### `DPTheory.Paper15.measurable_embedNorm` (`theorem`, L6311)

```lean
theorem DPTheory.Paper15.measurable_embedNorm :
∀ {d k : ℕ} [inst : NeZero d],
  Measurable fun p => DPTheory.Paper15.normalizeOrE0 (DPTheory.Paper15.embedSelected p.1 p.2)
```

### `DPTheory.Paper15.isProbabilityMeasure_gsppmApproxStepMeasure` (`theorem`, L6315)

```lean
theorem DPTheory.Paper15.isProbabilityMeasure_gsppmApproxStepMeasure :
∀ {d m : ℕ} [inst : NeZero d] (k : ℕ) (B ε δ : ℝ) (D : Fin m → Fin d → ℝ) (w : Fin d → ℝ),
  MeasureTheory.IsProbabilityMeasure (DPTheory.Paper15.gsppmApproxStepMeasure k B ε δ D w)
```

### `DPTheory.Paper15.measurable_gsppmApproxStepMeasure` (`theorem`, L6329)

```lean
theorem DPTheory.Paper15.measurable_gsppmApproxStepMeasure :
∀ {d m : ℕ} [inst : NeZero d] {k : ℕ},
  k ≤ d →
    ∀ (B ε δ : ℝ) (D : Fin m → Fin d → ℝ),
      Measurable (DPTheory.Paper15.gsppmApproxStepMeasure k B ε δ D)
```

### `DPTheory.Paper15.isProbabilityMeasure_gsppmPureStepMeasure` (`theorem`, L6375)

```lean
theorem DPTheory.Paper15.isProbabilityMeasure_gsppmPureStepMeasure :
∀ {d m : ℕ} [inst : NeZero d] {k : ℕ},
  1 ≤ k →
    0 < m →
      ∀ {B ε : ℝ},
        0 < B →
          0 < ε →
            ∀ (D : Fin m → Fin d → ℝ) (w : Fin d → ℝ),
              MeasureTheory.IsProbabilityMeasure (DPTheory.Paper15.gsppmPureStepMeasure k B ε D w)
```

### `DPTheory.Paper15.measurable_gsppmPureStepMeasure` (`theorem`, L6390)

```lean
theorem DPTheory.Paper15.measurable_gsppmPureStepMeasure :
∀ {d m : ℕ} [inst : NeZero d] {k : ℕ},
  1 ≤ k →
    k ≤ d →
      0 < m →
        ∀ {B ε : ℝ},
          0 < B →
            0 < ε →
              ∀ (D : Fin m → Fin d → ℝ), Measurable (DPTheory.Paper15.gsppmPureStepMeasure k B ε D)
```

### `DPTheory.Paper15.gsppmScheduleK_bounds` (`theorem`, L6432)

```lean
theorem DPTheory.Paper15.gsppmScheduleK_bounds :
∀ {s d T r : ℕ},
  1 ≤ s →
    s ≤ d → 1 ≤ DPTheory.Paper15.gsppmScheduleK s T r ∧ DPTheory.Paper15.gsppmScheduleK s T r ≤ d
```

### `DPTheory.Paper15.instIsMarkovKernelGsppmStage` (`theorem`, L6456)

```lean
theorem DPTheory.Paper15.instIsMarkovKernelGsppmStage :
∀ {d : ℕ} [inst : NeZero d] (s T : ℕ) (hs1 : 1 ≤ s) (hsd : s ≤ d) (sz : ℕ → ℕ) (B : ℕ → ℝ) (ε δ : ℝ)
  (r : ℕ) (D : Fin (sz r) → Fin d → ℝ),
  ProbabilityTheory.IsMarkovKernel (DPTheory.Paper15.gsppmStageKernel s T hs1 hsd sz B ε δ r D)
```

### `DPTheory.Paper15.thm_2_gsppm_end_to_end_probApproxDP` (`theorem`, L6477)

```lean
theorem DPTheory.Paper15.thm_2_gsppm_end_to_end_probApproxDP :
∀ {n d : ℕ} [inst : NeZero d] (s T : ℕ) (hs1 : 1 ≤ s) (hsd : s ≤ d) (sz : ℕ → ℕ),
  (∀ (r : Fin (T + 2)), 0 < sz ↑r) →
    ∀ (slot : (r : Fin (T + 2)) × Fin (sz ↑r) ↪ Fin n) (B : ℕ → ℝ),
      (∀ (r : Fin (T + 2)), 0 < B ↑r) →
        ∀ {ε δ : ℝ},
          0 < ε →
            ε ≤ 1 →
              0 < δ →
                δ < 1 / 2 →
                  DPTheory.ProbApproxDP (DPTheory.Paper15.gsppmEstimator s T hs1 hsd sz slot B ε δ)
                    DPTheory.HammingAdj ε δ
```

### `DPTheory.Paper15.instIsMarkovKernelPureGsppmStage` (`theorem`, L6528)

```lean
theorem DPTheory.Paper15.instIsMarkovKernelPureGsppmStage :
∀ {d : ℕ} [inst : NeZero d] (s T : ℕ) (hs1 : 1 ≤ s) (hsd : s ≤ d) (sz : ℕ → ℕ)
  (hsz : ∀ (r : ℕ), 0 < sz r) (B : ℕ → ℝ) (hB : ∀ (r : ℕ), 0 < B r) {ε : ℝ} (hε : 0 < ε) (r : ℕ)
  (D : Fin (sz r) → Fin d → ℝ),
  ProbabilityTheory.IsMarkovKernel
    (DPTheory.Paper15.pureGsppmStageKernel s T hs1 hsd sz hsz B hB hε r D)
```

### `DPTheory.Paper15.cor_2_1_pure_gsppm_end_to_end_probPureDP` (`theorem`, L6549)

```lean
theorem DPTheory.Paper15.cor_2_1_pure_gsppm_end_to_end_probPureDP :
∀ {n d : ℕ} [inst : NeZero d] (s T : ℕ) (hs1 : 1 ≤ s) (hsd : s ≤ d) (sz : ℕ → ℕ)
  (hsz : ∀ (r : ℕ), 0 < sz r) (slot : (r : Fin (T + 2)) × Fin (sz ↑r) ↪ Fin n) (B : ℕ → ℝ)
  (hB : ∀ (r : ℕ), 0 < B r) {ε : ℝ} (hε : 0 < ε),
  DPTheory.ProbPureDP (DPTheory.Paper15.pureGsppmEstimator s T hs1 hsd sz hsz slot B hB hε)
    DPTheory.HammingAdj ε
```

### `DPTheory.Paper15.densePowerIterate_sensitivity` (`theorem`, L6588)

```lean
theorem DPTheory.Paper15.densePowerIterate_sensitivity :
∀ {d m : ℕ},
  0 < m →
    ∀ {Rrow Bsc : ℝ},
      0 ≤ Rrow →
        0 ≤ Bsc →
          ∀ (w : Fin d → ℝ) {D D' : Fin m → Fin d → ℝ},
            DPTheory.HammingAdj D D' →
              DPTheory.Paper15.l2Norm
                  (DPTheory.Paper15.densePowerIterate Rrow Bsc w D -
                    DPTheory.Paper15.densePowerIterate Rrow Bsc w D') ≤
                2 * Rrow * Bsc / ↑m
```

### `DPTheory.Paper15.denseWarmStartStep_probApproxDP` (`theorem`, L6664)

```lean
theorem DPTheory.Paper15.denseWarmStartStep_probApproxDP :
∀ {d m : ℕ} [inst : NeZero d],
  0 < m →
    ∀ {Rrow Bsc ε δ : ℝ},
      0 < Rrow →
        0 < Bsc →
          0 < ε →
            ε ≤ 1 →
              0 < δ →
                δ < 1 / 2 →
                  ∀ (w : Fin d → ℝ),
                    DPTheory.ProbApproxDP
                      (fun D => DPTheory.Paper15.denseWarmStartStepMeasure Rrow Bsc ε δ D w)
                      DPTheory.HammingAdj ε δ
```

### `DPTheory.Paper15.hybridSelScore_sensitivity` (`theorem`, L6712)

```lean
theorem DPTheory.Paper15.hybridSelScore_sensitivity :
∀ {d m : ℕ},
  0 < m →
    ∀ {Bsel : ℝ},
      0 ≤ Bsel →
        ∀ (cand : Fin 2 → Fin d → ℝ) {D D' : Fin m → Fin d → ℝ},
          DPTheory.HammingAdj D D' →
            ∀ (r : Fin 2),
              |DPTheory.Paper15.hybridSelScore Bsel cand D r -
                    DPTheory.Paper15.hybridSelScore Bsel cand D' r| ≤
                Bsel / ↑m
```

### `DPTheory.Paper15.hybridSelMeasure_probPureDP` (`theorem`, L6749)

```lean
theorem DPTheory.Paper15.hybridSelMeasure_probPureDP :
∀ {d m : ℕ},
  0 < m →
    ∀ {Bsel ε : ℝ},
      0 < Bsel →
        0 ≤ ε →
          ∀ (cand : Fin 2 → Fin d → ℝ),
            DPTheory.ProbPureDP (DPTheory.Paper15.hybridSelMeasure Bsel ε cand) DPTheory.HammingAdj
              ε
```

### `DPTheory.Paper15.measurable_denseWarmStartStepMeasure` (`theorem`, L6761)

```lean
theorem DPTheory.Paper15.measurable_denseWarmStartStepMeasure :
∀ {d m : ℕ} [inst : NeZero d] (Rrow Bsc ε δ : ℝ) (D : Fin m → Fin d → ℝ),
  Measurable (DPTheory.Paper15.denseWarmStartStepMeasure Rrow Bsc ε δ D)
```

### `DPTheory.Paper15.measurable_hybridSelMeasure` (`theorem`, L6785)

```lean
theorem DPTheory.Paper15.measurable_hybridSelMeasure :
∀ {d m : ℕ} (Bsel ε : ℝ) (D : Fin m → Fin d → ℝ),
  Measurable fun p =>
    DPTheory.Paper15.hybridSelMeasure Bsel ε (fun r => if r = 0 then p.1 else p.2) D
```

### `DPTheory.Paper15.isProbabilityMeasure_denseWarmStartStepMeasure` (`theorem`, L6872)

```lean
theorem DPTheory.Paper15.isProbabilityMeasure_denseWarmStartStepMeasure :
∀ {d m : ℕ} [inst : NeZero d] (Rrow Bsc ε δ : ℝ) (D : Fin m → Fin d → ℝ) (w : Fin d → ℝ),
  MeasureTheory.IsProbabilityMeasure (DPTheory.Paper15.denseWarmStartStepMeasure Rrow Bsc ε δ D w)
```

### `DPTheory.Paper15.isProbabilityMeasure_hybridSelMeasure` (`theorem`, L6882)

```lean
theorem DPTheory.Paper15.isProbabilityMeasure_hybridSelMeasure :
∀ {d m : ℕ} (Bsel ε : ℝ) (cand : Fin 2 → Fin d → ℝ) (D : Fin m → Fin d → ℝ),
  MeasureTheory.IsProbabilityMeasure (DPTheory.Paper15.hybridSelMeasure Bsel ε cand D)
```

### `DPTheory.Paper15.instIsMarkovKernelHybridGsppmStage` (`theorem`, L6888)

```lean
theorem DPTheory.Paper15.instIsMarkovKernelHybridGsppmStage :
∀ {d : ℕ} [inst : NeZero d] (s T R : ℕ) (hs1 : 1 ≤ s) (hsd : s ≤ d) (hR : 1 ≤ R) (sz : ℕ → ℕ)
  (B : ℕ → ℝ) (Rrow Bsc Bsel ε δ : ℝ) (w0_dense : Fin d → ℝ) (r : ℕ) (D : Fin (sz r) → Fin d → ℝ),
  ProbabilityTheory.IsMarkovKernel
    (DPTheory.Paper15.hybridGsppmStageKernel s T R hs1 hsd hR sz B Rrow Bsc Bsel ε δ w0_dense r D)
```

### `DPTheory.Paper15.cor_2_2_hybrid_gsppm_end_to_end_probApproxDP` (`theorem`, L6913)

```lean
theorem DPTheory.Paper15.cor_2_2_hybrid_gsppm_end_to_end_probApproxDP :
∀ {n d : ℕ} [inst : NeZero d] (s T R : ℕ) (hs1 : 1 ≤ s) (hsd : s ≤ d) (hR : 1 ≤ R) (sz : ℕ → ℕ),
  (∀ (r : Fin (T + R + 3)), 0 < sz ↑r) →
    ∀ (slot : (r : Fin (T + R + 3)) × Fin (sz ↑r) ↪ Fin n) (B : ℕ → ℝ),
      (∀ (r : Fin (T + R + 3)), 0 < B ↑r) →
        ∀ {Rrow Bsc Bsel ε δ : ℝ},
          0 < Rrow →
            0 < Bsc →
              0 < Bsel →
                0 < ε →
                  ε ≤ 1 →
                    0 < δ →
                      δ < 1 / 2 →
                        ∀ (w0_dense : Fin d → ℝ),
                          DPTheory.ProbApproxDP
                            (DPTheory.Paper15.hybridGsppmEstimator s T R hs1 hsd hR sz slot B Rrow
                              Bsc Bsel ε δ w0_dense)
                            DPTheory.HammingAdj ε δ
```

### `DPTheory.Paper15.isProbabilityMeasure_unifSphereInitMeasure` (`theorem`, L6966)

```lean
theorem DPTheory.Paper15.isProbabilityMeasure_unifSphereInitMeasure :
∀ (d : ℕ) [inst : NeZero d],
  MeasureTheory.IsProbabilityMeasure (DPTheory.Paper15.unifSphereInitMeasure d)
```

### `DPTheory.Paper15.measurable_hybridGsppmEstimator_init` (`theorem`, L7050)

```lean
theorem DPTheory.Paper15.measurable_hybridGsppmEstimator_init :
∀ {n d : ℕ} [inst : NeZero d] (s T R : ℕ) (hs1 : 1 ≤ s) (hsd : s ≤ d) (hR : 1 ≤ R) (sz : ℕ → ℕ)
  (slot : (r : Fin (T + R + 3)) × Fin (sz ↑r) ↪ Fin n) (B : ℕ → ℝ) (Rrow Bsc Bsel ε δ : ℝ)
  (X : Fin n → Fin d → ℝ),
  Measurable fun w0_dense =>
    DPTheory.Paper15.hybridGsppmEstimator s T R hs1 hsd hR sz slot B Rrow Bsc Bsel ε δ w0_dense X
```

### `DPTheory.Paper15.cor_2_2_hybrid_gsppm_randInit_probApproxDP` (`theorem`, L7087)

```lean
theorem DPTheory.Paper15.cor_2_2_hybrid_gsppm_randInit_probApproxDP :
∀ {n d : ℕ} [inst : NeZero d] (s T R : ℕ) (hs1 : 1 ≤ s) (hsd : s ≤ d) (hR : 1 ≤ R) (sz : ℕ → ℕ),
  (∀ (r : Fin (T + R + 3)), 0 < sz ↑r) →
    ∀ (slot : (r : Fin (T + R + 3)) × Fin (sz ↑r) ↪ Fin n) (B : ℕ → ℝ),
      (∀ (r : Fin (T + R + 3)), 0 < B ↑r) →
        ∀ {Rrow Bsc Bsel ε δ : ℝ},
          0 < Rrow →
            0 < Bsc →
              0 < Bsel →
                0 < ε →
                  ε ≤ 1 →
                    0 < δ →
                      δ < 1 / 2 →
                        ∀ (μ_init : MeasureTheory.Measure (Fin d → ℝ))
                          [MeasureTheory.IsProbabilityMeasure μ_init],
                          DPTheory.ProbApproxDP
                            (DPTheory.Paper15.hybridGsppmRandInitEstimator s T R hs1 hsd hR sz slot
                              B Rrow Bsc Bsel ε δ μ_init)
                            DPTheory.HammingAdj ε δ
```

### `DPTheory.Paper15.gsppm_step0_anchor_correlation` (`theorem`, L7134)

```lean
theorem DPTheory.Paper15.gsppm_step0_anchor_correlation :
∀ {d s : ℕ},
  1 ≤ s →
    ∀ {v q0 G : Fin d → ℝ} {θ : ℝ},
      DPTheory.Paper15.IsSparseUnit s v →
        0 < θ →
          ∀ (jStar : Fin d),
            (∀ (j : Fin d), q0 j + G j ≤ q0 jStar + G jStar) →
              (∀ (j : Fin d), |q0 j + G j - (1 + θ * v j ^ 2)| ≤ θ / (8 * ↑s)) →
                1 / √(2 * ↑s) ≤ |DPTheory.Paper15.dot (Pi.single jStar 1) v|
```

### `DPTheory.Paper15.thm_2_gsppm_joint_good_event_trajectory` (`theorem`, L7193)

```lean
theorem DPTheory.Paper15.thm_2_gsppm_joint_good_event_trajectory :
∀ {d s T : ℕ},
  1 ≤ s →
    s ≤ 2 * 4 ^ T →
      ∀ {v : Fin d → ℝ},
        DPTheory.Paper15.IsSparseUnit s v →
          ∀ {θ α : ℝ},
            0 < θ →
              α < 1 →
                ∀ (w : Fin (T + 1) → Fin d → ℝ),
                  1 / √(2 * ↑s) ≤ |DPTheory.Paper15.dot (w 0) v| →
                    ∀ (Shat : Fin T → Finset (Fin d)) (u G e : Fin T → Fin d → ℝ) (τ : Fin T → ℝ),
                      (∀ (t : Fin T), 0 ≤ τ t) →
                        (∀ (t : Fin T),
                            DPTheory.Paper15.IsTopK (Shat t) (min s (8 * 4 ^ ↑t)) fun j =>
                              |u t j| + G t j) →
                          (∀ (t : Fin T) (j : Fin d),
                              |u t j - θ * |DPTheory.Paper15.dot (w t.castSucc) v| * v j| +
                                  |G t j| ≤
                                τ t) →
                            (∀ (t : Fin T),
                                τ t ≤ θ * |DPTheory.Paper15.dot (w t.castSucc) v| / (8 * √↑s)) →
                              (∀ (t : Fin T), ∀ j ∉ Shat t, e t j = 0) →
                                (∀ (t : Fin T),
                                    DPTheory.Paper15.l2Norm (e t) ≤
                                      1 / 8 *
                                        (θ * |DPTheory.Paper15.dot (w t.castSucc) v| *
                                          √(↑(min s (8 * 4 ^ ↑t)) / ↑s))) →
                                  (∀ (t : Fin T),
                                      have uhat :=
                                        (θ * |DPTheory.Paper15.dot (w t.castSucc) v|) •
                                            DPTheory.Paper15.restrictVec (Shat t) v +
                                          e t;
                                      w t.succ = (DPTheory.Paper15.l2Norm uhat)⁻¹ • uhat) →
                                    ∀ (Sfinal : Finset (Fin d)) (uF GF eF : Fin d → ℝ) (τF : ℝ),
                                      0 ≤ τF →
                                        (DPTheory.Paper15.IsTopK Sfinal s fun j => |uF j| + GF j) →
                                          (∀ (j : Fin d),
                                              |uF j -
                                                      θ *
                                                          |DPTheory.Paper15.dot (w (Fin.last T))
                                                              v| *
                                                        v j| +
                                                  |GF j| ≤
                                                τF) →
                                            (∀ j ∉ Sfinal, eF j = 0) →
                                              4 * √↑s * τF / θ + DPTheory.Paper15.l2Norm eF ≤ α →
                                                have yF :=
                                                  DPTheory.Paper15.restrictVec Sfinal v + eF;
                                                (∀ (t : Fin (T + 1)),
                                                    min (1 / 2) (2 ^ ↑t / √(2 * ↑s)) ≤
                                                      |DPTheory.Paper15.dot (w t) v|) ∧
                                                  1 / 2 ≤
                                                      |DPTheory.Paper15.dot (w (Fin.last T)) v| ∧
                                                    DPTheory.Paper15.l2Norm yF ≠ 0 ∧
                                                      DPTheory.Paper15.sinAngle
                                                          ((DPTheory.Paper15.l2Norm yF)⁻¹ • yF) v ≤
                                                        α
```

### `DPTheory.Paper15.thm_2_gsppm_prob_error_union_bound` (`theorem`, L7336)

```lean
theorem DPTheory.Paper15.thm_2_gsppm_prob_error_union_bound :
∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] {d T : ℕ} (P : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure P] (v : Fin d → ℝ) (vhat : Ω → Fin d → ℝ) {α β : ℝ},
  0 ≤ β →
    ∀ (Bad0 : Set Ω) (BadRound : Fin (T + 1) → Set Ω),
      P Bad0 ≤ ENNReal.ofReal (3 * β / 20) →
        (∀ (r : Fin (T + 1)), P (BadRound r) ≤ ENNReal.ofReal (2 * β / (5 * ↑(T + 2)))) →
          (∀ ω ∉ Bad0,
              (∀ (r : Fin (T + 1)), ω ∉ BadRound r) → DPTheory.Paper15.sinAngle (vhat ω) v ≤ α) →
            P {ω | α < DPTheory.Paper15.sinAngle (vhat ω) v} ≤ ENNReal.ofReal β
```

### `DPTheory.Paper15.majority_ball_consensus_chernoff_tail` (`theorem`, L7378)

```lean
theorem DPTheory.Paper15.majority_ball_consensus_chernoff_tail :
∀ {d M : ℕ} (μ : MeasureTheory.Measure (Fin d → ℝ)) [MeasureTheory.IsProbabilityMeasure μ]
  {v : Fin d → ℝ} {α β₀ : ℝ},
  0 < β₀ →
    β₀ < 1 / 2 →
      μ {w | α / 3 < DPTheory.Paper15.sinAngle w v} ≤ ENNReal.ofReal β₀ →
        have Bad := {vhat | ¬M < 2 * {j | DPTheory.Paper15.sinAngle (vhat j) v ≤ α / 3}.card};
        (MeasureTheory.Measure.pi fun x => μ) Bad ≤ ENNReal.ofReal ((2 * √(β₀ * (1 - β₀))) ^ M)
```

### `DPTheory.Paper15.rem_risk_conversion_and_s1` (`theorem`, L7594)

```lean
theorem DPTheory.Paper15.rem_risk_conversion_and_s1 :
∀ {d : ℕ} {v : Fin d → ℝ},
  DPTheory.Paper15.IsUnitVec v →
    (∀ (μ : MeasureTheory.Measure (Fin d → ℝ)) [MeasureTheory.IsProbabilityMeasure μ] {α : ℝ},
        0 < α →
          α ≤ 1 →
            (∀ᵐ (w : Fin d → ℝ) ∂μ, DPTheory.Paper15.IsUnitVec w) →
              μ {w | α / √2 < DPTheory.Paper15.sinAngle w v} ≤ ENNReal.ofReal (α ^ 2 / 2) →
                ∫ (w : Fin d → ℝ), DPTheory.Paper15.sinSqAngle w v ∂μ ≤ α ^ 2) ∧
      (DPTheory.Paper15.IsSparseUnit 1 v →
        ∀ (jStar : Fin d), v jStar ≠ 0 → DPTheory.Paper15.sinAngle (Pi.single jStar 1) v = 0)
```

### `DPTheory.Paper15.sign_reorient_props` (`theorem`, L7684)

```lean
theorem DPTheory.Paper15.sign_reorient_props :
∀ {d s : ℕ} {v w : Fin d → ℝ},
  DPTheory.Paper15.IsSparseUnit s v →
    have sgn := if 0 ≤ DPTheory.Paper15.dot w v then 1 else -1;
    have vs := sgn • v;
    sgn ^ 2 = 1 ∧
      DPTheory.Paper15.IsSparseUnit s vs ∧
        DPTheory.Paper15.dot w vs = |DPTheory.Paper15.dot w v| ∧
          (∀ (u : Fin d → ℝ), |DPTheory.Paper15.dot u vs| = |DPTheory.Paper15.dot u v|) ∧
            (∀ (u : Fin d → ℝ), DPTheory.Paper15.sinAngle u vs = DPTheory.Paper15.sinAngle u v) ∧
              ∀ (θ : ℝ), (θ * |DPTheory.Paper15.dot w v|) • vs = (θ * DPTheory.Paper15.dot w v) • v
```

### `DPTheory.Paper15.embedSelected_injective_identities` (`theorem`, L7740)

```lean
theorem DPTheory.Paper15.embedSelected_injective_identities :
∀ {d k : ℕ} {sel : Fin k → Fin d},
  Function.Injective sel →
    ∀ (u : Fin d → ℝ) (ξ : Fin k → ℝ),
      (∀ (j : Fin d),
          DPTheory.Paper15.embedSelected sel (fun r => u (sel r) + ξ r) j =
            DPTheory.Paper15.restrictVec (Finset.image sel Finset.univ) u j +
              DPTheory.Paper15.embedSelected sel ξ j) ∧
        (∀ j ∉ Finset.image sel Finset.univ, DPTheory.Paper15.embedSelected sel ξ j = 0) ∧
          DPTheory.Paper15.l2Norm (DPTheory.Paper15.embedSelected sel ξ) = DPTheory.Paper15.l2Norm ξ
```

### `DPTheory.Paper15.gsppm_sign_adjusted_doubling_step` (`theorem`, L7797)

```lean
theorem DPTheory.Paper15.gsppm_sign_adjusted_doubling_step :
∀ {d m s t : ℕ} [inst : NeZero d],
  1 ≤ s →
    ∀ {v w : Fin d → ℝ},
      DPTheory.Paper15.IsSparseUnit s v →
        min (1 / 2) (2 ^ t / √(2 * ↑s)) ≤ |DPTheory.Paper15.dot w v| →
          ∀ {B θ η_stat η_peel : ℝ},
            0 < θ →
              0 ≤ η_stat →
                0 ≤ η_peel →
                  ∀ (D : Fin m → Fin d → ℝ),
                    (∀ (j : Fin d),
                        |DPTheory.Paper15.powerIterate B w D j -
                              θ * DPTheory.Paper15.dot w v * v j| ≤
                          η_stat) →
                      ∀ (sel : Fin (min s (8 * 4 ^ t)) → Fin d),
                        Function.Injective sel →
                          ∀ (G : Fin d → ℝ),
                            (DPTheory.Paper15.IsTopK (Finset.image sel Finset.univ)
                                (min s (8 * 4 ^ t)) fun j =>
                                |DPTheory.Paper15.powerIterate B w D j| + G j) →
                              (∀ (j : Fin d), |G j| ≤ η_peel) →
                                η_stat + η_peel ≤ θ * |DPTheory.Paper15.dot w v| / (8 * √↑s) →
                                  ∀ (ξ : Fin (min s (8 * 4 ^ t)) → ℝ),
                                    √↑(min s (8 * 4 ^ t)) * η_stat + DPTheory.Paper15.l2Norm ξ ≤
                                        1 / 8 *
                                          (θ * |DPTheory.Paper15.dot w v| *
                                            √(↑(min s (8 * 4 ^ t)) / ↑s)) →
                                      have uhat :=
                                        DPTheory.Paper15.embedSelected sel fun r =>
                                          DPTheory.Paper15.powerIterate B w D (sel r) + ξ r;
                                      DPTheory.Paper15.l2Norm uhat ≠ 0 ∧
                                        DPTheory.Paper15.normalizeOrE0 uhat =
                                            (DPTheory.Paper15.l2Norm uhat)⁻¹ • uhat ∧
                                          min (1 / 2) (2 ^ (t + 1) / √(2 * ↑s)) ≤
                                            |DPTheory.Paper15.dot
                                                (DPTheory.Paper15.normalizeOrE0 uhat) v|
```

### `DPTheory.Paper15.gsppm_sign_adjusted_final_step` (`theorem`, L7937)

```lean
theorem DPTheory.Paper15.gsppm_sign_adjusted_final_step :
∀ {d m s : ℕ} [inst : NeZero d],
  1 ≤ s →
    ∀ {v w : Fin d → ℝ},
      DPTheory.Paper15.IsSparseUnit s v →
        1 / 2 ≤ |DPTheory.Paper15.dot w v| →
          ∀ {B θ α η_stat η_peel : ℝ},
            0 < θ →
              α < 1 →
                0 ≤ η_stat →
                  0 ≤ η_peel →
                    ∀ (D : Fin m → Fin d → ℝ),
                      (∀ (j : Fin d),
                          |DPTheory.Paper15.powerIterate B w D j -
                                θ * DPTheory.Paper15.dot w v * v j| ≤
                            η_stat) →
                        ∀ (sel : Fin s → Fin d),
                          Function.Injective sel →
                            ∀ (G : Fin d → ℝ),
                              (DPTheory.Paper15.IsTopK (Finset.image sel Finset.univ) s fun j =>
                                  |DPTheory.Paper15.powerIterate B w D j| + G j) →
                                (∀ (j : Fin d), |G j| ≤ η_peel) →
                                  ∀ (ξ : Fin s → ℝ),
                                    4 * √↑s * (η_stat + η_peel) / θ +
                                          2 * (√↑s * η_stat + DPTheory.Paper15.l2Norm ξ) / θ ≤
                                        α →
                                      have uhat :=
                                        DPTheory.Paper15.embedSelected sel fun r =>
                                          DPTheory.Paper15.powerIterate B w D (sel r) + ξ r;
                                      have yF := (θ * |DPTheory.Paper15.dot w v|)⁻¹ • uhat;
                                      DPTheory.Paper15.l2Norm uhat ≠ 0 ∧
                                        DPTheory.Paper15.l2Norm yF ≠ 0 ∧
                                          DPTheory.Paper15.normalizeOrE0 uhat =
                                              (DPTheory.Paper15.l2Norm yF)⁻¹ • yF ∧
                                            DPTheory.Paper15.sinAngle
                                                (DPTheory.Paper15.normalizeOrE0 uhat) v ≤
                                              α
```

### `DPTheory.Paper15.gsppmInitMeasure_anchor_failure_le` (`theorem`, L8056)

```lean
theorem DPTheory.Paper15.gsppmInitMeasure_anchor_failure_le :
∀ {d m s : ℕ} [inst : NeZero d],
  0 < m →
    1 ≤ s →
      ∀ {B0 ε θ : ℝ},
        0 < B0 →
          0 < ε →
            0 < θ →
              ∀ {v : Fin d → ℝ},
                DPTheory.Paper15.IsSparseUnit s v →
                  ∀ (D : Fin m → Fin d → ℝ),
                    (∀ (j : Fin d),
                        |DPTheory.Paper15.gsppmInitScore B0 D j - (1 + θ * v j ^ 2)| ≤
                          θ / (8 * ↑s)) →
                      (DPTheory.Paper15.gsppmInitMeasure B0 ε D)
                          {w | |DPTheory.Paper15.dot w v| < 1 / √(2 * ↑s)} ≤
                        ENNReal.ofReal (↑d * Real.exp (-(ε * θ * ↑m / (8 * B0 * ↑s))))
```

### `DPTheory.Paper15.peelNoReplPMF_bad_support_le` (`theorem`, L8149)

```lean
theorem DPTheory.Paper15.peelNoReplPMF_bad_support_le :
∀ {α : Type u_1} {d k : ℕ} [inst : NeZero d] (score : α → Fin d → ℝ) {Δ ε0 M : ℝ},
  0 < Δ →
    0 < ε0 →
      0 < M →
        k ≤ d →
          ∀ (x : α) (GoodSel : (Fin k → Fin d) → Prop),
            (∀ (sel : Fin k → Fin d) (G : Fin d → ℝ),
                Function.Injective sel →
                  (DPTheory.Paper15.IsTopK (Finset.image sel Finset.univ) k fun j =>
                      score x j + G j) →
                    (∀ (j : Fin d), |G j| ≤ M / (ε0 / (2 * Δ))) → GoodSel sel) →
              (DPTheory.Paper15.peelNoReplPMF score Δ ε0 k x).toMeasure {sel | ¬GoodSel sel} ≤
                ENNReal.ofReal (2 * ↑d * Real.exp (-M))
```

### `DPTheory.Paper15.gsppmApproxStepMeasure_doubling_failure_le` (`theorem`, L8364)

```lean
theorem DPTheory.Paper15.gsppmApproxStepMeasure_doubling_failure_le :
∀ {d m s t : ℕ} [inst : NeZero d],
  0 < m →
    1 ≤ s →
      s ≤ d →
        ∀ {B ε δ θ η_stat M η_gauss p_gauss : ℝ},
          0 < B →
            0 < ε →
              0 < δ →
                δ < 1 / 2 →
                  0 < θ →
                    0 ≤ η_stat →
                      0 < M →
                        0 ≤ p_gauss →
                          ∀ {v w : Fin d → ℝ},
                            DPTheory.Paper15.IsSparseUnit s v →
                              min (1 / 2) (2 ^ t / √(2 * ↑s)) ≤ |DPTheory.Paper15.dot w v| →
                                ∀ (D : Fin m → Fin d → ℝ),
                                  (∀ (j : Fin d),
                                      |DPTheory.Paper15.powerIterate B w D j -
                                            θ * DPTheory.Paper15.dot w v * v j| ≤
                                        η_stat) →
                                    (have k := min s (8 * 4 ^ t);
                                      have η_peel :=
                                        16 * B * √(↑k * Real.log (1 / δ)) * M / (↑m * ε);
                                      η_stat + η_peel ≤
                                        θ * |DPTheory.Paper15.dot w v| / (8 * √↑s)) →
                                      (have k := min s (8 * 4 ^ t);
                                        √↑k * η_stat + η_gauss ≤
                                          1 / 8 * (θ * |DPTheory.Paper15.dot w v| * √(↑k / ↑s))) →
                                        (have k := min s (8 * 4 ^ t);
                                          have σ := 4 * (2 * B / ↑m) * √(↑k * Real.log (1 / δ)) / ε;
                                          (MeasureTheory.Measure.pi fun x =>
                                                ProbabilityTheory.gaussianReal 0
                                                  (Nonneg.mk (σ ^ 2) ⋯))
                                              {ξ | η_gauss < DPTheory.Paper15.l2Norm ξ} ≤
                                            ENNReal.ofReal p_gauss) →
                                          (DPTheory.Paper15.gsppmApproxStepMeasure
                                                (min s (8 * 4 ^ t)) B ε δ D w)
                                              {w' |
                                                |DPTheory.Paper15.dot w' v| <
                                                  min (1 / 2) (2 ^ (t + 1) / √(2 * ↑s))} ≤
                                            ENNReal.ofReal (2 * ↑d * Real.exp (-M) + p_gauss)
```

### `DPTheory.Paper15.gsppmApproxStepMeasure_final_failure_le` (`theorem`, L8483)

```lean
theorem DPTheory.Paper15.gsppmApproxStepMeasure_final_failure_le :
∀ {d m s : ℕ} [inst : NeZero d],
  0 < m →
    1 ≤ s →
      s ≤ d →
        ∀ {B ε δ θ α η_stat M η_gauss p_gauss : ℝ},
          0 < B →
            0 < ε →
              0 < δ →
                δ < 1 / 2 →
                  0 < θ →
                    α < 1 →
                      0 ≤ η_stat →
                        0 < M →
                          0 ≤ p_gauss →
                            ∀ {v w : Fin d → ℝ},
                              DPTheory.Paper15.IsSparseUnit s v →
                                1 / 2 ≤ |DPTheory.Paper15.dot w v| →
                                  ∀ (D : Fin m → Fin d → ℝ),
                                    (∀ (j : Fin d),
                                        |DPTheory.Paper15.powerIterate B w D j -
                                              θ * DPTheory.Paper15.dot w v * v j| ≤
                                          η_stat) →
                                      (have η_peel :=
                                          16 * B * √(↑s * Real.log (1 / δ)) * M / (↑m * ε);
                                        4 * √↑s * (η_stat + η_peel) / θ +
                                            2 * (√↑s * η_stat + η_gauss) / θ ≤
                                          α) →
                                        (have σ := 4 * (2 * B / ↑m) * √(↑s * Real.log (1 / δ)) / ε;
                                          (MeasureTheory.Measure.pi fun x =>
                                                ProbabilityTheory.gaussianReal 0
                                                  (Nonneg.mk (σ ^ 2) ⋯))
                                              {ξ | η_gauss < DPTheory.Paper15.l2Norm ξ} ≤
                                            ENNReal.ofReal p_gauss) →
                                          (DPTheory.Paper15.gsppmApproxStepMeasure s B ε δ D w)
                                              {w' | α < DPTheory.Paper15.sinAngle w' v} ≤
                                            ENNReal.ofReal (2 * ↑d * Real.exp (-M) + p_gauss)
```

### `DPTheory.Paper15.pi_map_disjoint_slot_eq` (`theorem`, L8597)

```lean
theorem DPTheory.Paper15.pi_map_disjoint_slot_eq :
∀ {n R : ℕ} {α : Type u_1} [inst : MeasurableSpace α] (P : MeasureTheory.Measure α)
  [MeasureTheory.IsProbabilityMeasure P] (sz : ℕ → ℕ) (slot : (r : Fin R) × Fin (sz ↑r) ↪ Fin n),
  MeasureTheory.Measure.map (fun X r i => X (slot ⟨r, i⟩)) (MeasureTheory.Measure.pi fun x => P) =
    MeasureTheory.Measure.pi fun r => MeasureTheory.Measure.pi fun x => P
```

### `DPTheory.Paper15.measurable_powerIterate_joint` (`theorem`, L8671)

```lean
theorem DPTheory.Paper15.measurable_powerIterate_joint :
∀ {d m : ℕ} (B : ℝ) (idx : Fin d), Measurable fun p => DPTheory.Paper15.powerIterate B p.2 p.1 idx
```

### `DPTheory.Paper15.measurable_gsppmInitMeasure_data` (`theorem`, L8687)

```lean
theorem DPTheory.Paper15.measurable_gsppmInitMeasure_data :
∀ {d m : ℕ} [inst : NeZero d] (B0 ε : ℝ), Measurable (DPTheory.Paper15.gsppmInitMeasure B0 ε)
```

### `DPTheory.Paper15.measurable_gsppmApproxStepMeasure_joint` (`theorem`, L8717)

```lean
theorem DPTheory.Paper15.measurable_gsppmApproxStepMeasure_joint :
∀ {d m k : ℕ} [inst : NeZero d],
  k ≤ d → ∀ (B ε δ : ℝ), Measurable fun p => DPTheory.Paper15.gsppmApproxStepMeasure k B ε δ p.1 p.2
```

### `DPTheory.Paper15.thm_2_gsppm_estimator_accuracy` (`theorem`, L8810)

```lean
theorem DPTheory.Paper15.thm_2_gsppm_estimator_accuracy :
∀ {n d s T : ℕ} [inst : NeZero d] (hs1 : 1 ≤ s) (hsd : s ≤ d),
  s ≤ 2 * 4 ^ T →
    ∀ (sz : ℕ → ℕ),
      (∀ (r : Fin (T + 2)), 0 < sz ↑r) →
        ∀ (slot : (r : Fin (T + 2)) × Fin (sz ↑r) ↪ Fin n) (B : ℕ → ℝ),
          (∀ (r : Fin (T + 2)), 0 < B ↑r) →
            ∀ {ε δ θ α β : ℝ},
              0 < ε →
                0 < δ →
                  δ < 1 / 2 →
                    0 < θ →
                      α < 1 →
                        0 < β →
                          ∀ (P_v : MeasureTheory.Measure (Fin d → ℝ))
                            [MeasureTheory.IsProbabilityMeasure P_v] {v : Fin d → ℝ},
                            DPTheory.Paper15.IsSparseUnit s v →
                              ∀ (η_stat : Fin (T + 1) → ℝ),
                                (∀ (r : Fin (T + 1)), 0 ≤ η_stat r) →
                                  ∀ (M_gumbel : Fin (T + 1) → ℝ),
                                    (∀ (r : Fin (T + 1)), 0 < M_gumbel r) →
                                      ∀ (η_gauss : Fin (T + 1) → ℝ),
                                        ↑d * Real.exp (-(ε * θ * ↑(sz 0) / (8 * B 0 * ↑s))) ≤
                                            β / 20 →
                                          (MeasureTheory.Measure.pi fun x => P_v)
                                                {D |
                                                  ¬∀ (j : Fin d),
                                                      |DPTheory.Paper15.gsppmInitScore (B 0) D j -
                                                            (1 + θ * v j ^ 2)| ≤
                                                        θ / (8 * ↑s)} ≤
                                              ENNReal.ofReal (β / 10) →
                                            (∀ (r : Fin (T + 1)),
                                                2 * ↑d * Real.exp (-M_gumbel r) ≤
                                                  β / (10 * ↑(T + 2))) →
                                              (∀ (t : Fin T) (w : Fin d → ℝ),
                                                  min (1 / 2) (2 ^ ↑t / √(2 * ↑s)) ≤
                                                      |DPTheory.Paper15.dot w v| →
                                                    have k := min s (8 * 4 ^ ↑t);
                                                    have η_peel :=
                                                      16 * B (↑t + 1) * √(↑k * Real.log (1 / δ)) *
                                                          M_gumbel t.castSucc /
                                                        (↑(sz (↑t + 1)) * ε);
                                                    η_stat t.castSucc + η_peel ≤
                                                      θ * |DPTheory.Paper15.dot w v| / (8 * √↑s)) →
                                                (∀ (t : Fin T) (w : Fin d → ℝ),
                                                    min (1 / 2) (2 ^ ↑t / √(2 * ↑s)) ≤
                                                        |DPTheory.Paper15.dot w v| →
                                                      have k := min s (8 * 4 ^ ↑t);
                                                      √↑k * η_stat t.castSucc + η_gauss t.castSucc ≤
                                                        1 / 8 *
                                                          (θ * |DPTheory.Paper15.dot w v| *
                                                            √(↑k / ↑s))) →
                                                  (have η_peel :=
                                                      16 * B (T + 1) * √(↑s * Real.log (1 / δ)) *
                                                          M_gumbel (Fin.last T) /
                                                        (↑(sz (T + 1)) * ε);
                                                    4 * √↑s * (η_stat (Fin.last T) + η_peel) / θ +
                                                        2 *
                                                            (√↑s * η_stat (Fin.last T) +
                                                              η_gauss (Fin.last T)) /
                                                          θ ≤
                                                      α) →
                                                    (∀ (r : Fin (T + 1)) (w : Fin d → ℝ),
                                                        DPTheory.Paper15.IsUnitVec w →
                                                          (MeasureTheory.Measure.pi fun x => P_v)
                                                              {D |
                                                                ¬∀ (j : Fin d),
                                                                    |DPTheory.Paper15.powerIterate
                                                                            (B (↑r + 1)) w D j -
                                                                          θ *
                                                                              DPTheory.Paper15.dot w
                                                                                v *
                                                                            v j| ≤
                                                                      η_stat r} ≤
                                                            ENNReal.ofReal (β / (5 * ↑(T + 2)))) →
                                                      (∀ (r : Fin (T + 1)),
                                                          have k :=
                                                            DPTheory.Paper15.gsppmScheduleK s T
                                                              (↑r + 1);
                                                          have σ :=
                                                            4 * (2 * B (↑r + 1) / ↑(sz (↑r + 1))) *
                                                                √(↑k * Real.log (1 / δ)) /
                                                              ε;
                                                          (MeasureTheory.Measure.pi fun x =>
                                                                ProbabilityTheory.gaussianReal 0
                                                                  (Nonneg.mk (σ ^ 2) ⋯))
                                                              {ξ |
                                                                η_gauss r <
                                                                  DPTheory.Paper15.l2Norm ξ} ≤
                                                            ENNReal.ofReal (β / (10 * ↑(T + 2)))) →
                                                        have P_data :=
                                                          MeasureTheory.Measure.pi fun x => P_v;
                                                        (∀ᵐ (vhat :
                                                            Fin d →
                                                              ℝ) ∂P_data.bind
                                                              (DPTheory.Paper15.gsppmEstimator s T
                                                                hs1 hsd sz slot B ε δ),
                                                            DPTheory.Paper15.IsUnitVec vhat) ∧
                                                          (P_data.bind
                                                                (DPTheory.Paper15.gsppmEstimator s T
                                                                  hs1 hsd sz slot B ε δ))
                                                              {vhat |
                                                                α <
                                                                  DPTheory.Paper15.sinAngle vhat
                                                                    v} ≤
                                                            ENNReal.ofReal β
```

### `DPTheory.Paper15.gsppm_rate_budget_from_sample_bound` (`theorem`, L9550)

```lean
theorem DPTheory.Paper15.gsppm_rate_budget_from_sample_bound :
∀ {s T t : ℕ},
  1 ≤ s →
    1 ≤ T →
      ∀ {n m_t θ ε L B_t M_t Lδ γ_t : ℝ},
        0 < θ →
          0 < ε →
            0 < L →
              0 < B_t →
                0 < M_t →
                  0 < Lδ →
                    0 < m_t →
                      min (1 / 2) (2 ^ t / √(2 * ↑s)) ≤ γ_t →
                        n / 8 * 4⁻¹ ^ t ≤ m_t →
                          n / (8 * ↑T) ≤ m_t →
                            4096 * ↑s ^ 2 * L / θ ^ 2 ≤ n →
                              8192 * ↑s * ↑T * L / θ ^ 2 ≤ n →
                                8192 * ↑s * ↑T * B_t * √Lδ * M_t / (θ * ε) ≤ n →
                                  have k := min s (8 * 4 ^ t);
                                  have η_stat := √(L / m_t);
                                  have η_peel := 16 * B_t * √(↑k * Lδ) * M_t / (m_t * ε);
                                  η_stat ≤ θ * γ_t / (16 * √↑s) ∧
                                    η_peel ≤ θ * γ_t / (16 * √↑s) ∧
                                      η_stat + η_peel ≤ θ * γ_t / (8 * √↑s)
```

### `DPTheory.Paper15.gsppm_floor_batch_partition_valid` (`theorem`, L9667)

```lean
theorem DPTheory.Paper15.gsppm_floor_batch_partition_valid :
∀ {n T : ℕ},
  1 ≤ T →
    8 * T ≤ n →
      have sz := DPTheory.Paper15.gsppmFloorBatchSizes n T;
      ∑ r, sz ↑r ≤ n ∧
        (∀ (r : Fin (T + 2)), 0 < sz ↑r) ∧
          ↑n / 8 ≤ ↑(sz 0) ∧
            ↑n / 8 ≤ ↑(sz (T + 1)) ∧
              ∀ (t : Fin T),
                3 / 32 * ↑n * 4⁻¹ ^ ↑t ≤ ↑(sz (↑t + 1)) ∧ ↑n / (8 * ↑T) ≤ ↑(sz (↑t + 1))
```

### `DPTheory.Paper15.thm_2_gsppm_full_rate_estimator_accuracy` (`theorem`, L9780)

```lean
theorem DPTheory.Paper15.thm_2_gsppm_full_rate_estimator_accuracy :
∀ {n d s T : ℕ} [inst : NeZero d] (hs1 : 1 ≤ s) (hsd : s ≤ d),
  1 ≤ T →
    s ≤ 2 * 4 ^ T →
      8 * T ≤ n →
        ∀ (slot : (r : Fin (T + 2)) × Fin (DPTheory.Paper15.gsppmFloorBatchSizes n T ↑r) ↪ Fin n)
          (B : ℕ → ℝ) (B_max : ℝ),
          (∀ (r : Fin (T + 2)), 0 < B ↑r) →
            (∀ (r : Fin (T + 2)), B ↑r ≤ B_max) →
              ∀ {ε δ θ α β C₁ : ℝ},
                0 < ε →
                  0 < δ →
                    δ < 1 / 2 →
                      0 < θ →
                        θ ≤ 1 →
                          0 < α →
                            α < 1 →
                              0 < β →
                                β < 1 / 3 →
                                  1 ≤ C₁ →
                                    ∀ (P_v : MeasureTheory.Measure (Fin d → ℝ))
                                      [MeasureTheory.IsProbabilityMeasure P_v] {v : Fin d → ℝ},
                                      DPTheory.Paper15.IsSparseUnit s v →
                                        49152 * C₁ ^ 2 * ↑s ^ 2 * Real.log (↑(T + 2) * ↑d / β) /
                                              θ ^ 2 ≤
                                            ↑n →
                                          73728 * C₁ ^ 2 * ↑s * ↑T * Real.log (↑(T + 2) * ↑d / β) /
                                                θ ^ 2 ≤
                                              ↑n →
                                            64 * ↑s * B_max * Real.log (20 * ↑d * ↑(T + 2) / β) /
                                                  (θ * ε) ≤
                                                ↑n →
                                              6144 * ↑s * ↑T * B_max * √(Real.log (1 / δ)) *
                                                      Real.log (20 * ↑d * ↑(T + 2) / β) /
                                                    (θ * ε) ≤
                                                  ↑n →
                                                768 * ↑s * ↑T * B_max * √(Real.log (1 / δ)) *
                                                        (4 +
                                                          2 * √(2 * Real.log (10 * ↑(T + 2) / β))) /
                                                      (θ * ε) ≤
                                                    ↑n →
                                                  10368 * C₁ ^ 2 * ↑s *
                                                          Real.log (↑(T + 2) * ↑d / β) /
                                                        (θ ^ 2 * α ^ 2) ≤
                                                      ↑n →
                                                    1536 * ↑s * B_max * √(Real.log (1 / δ)) *
                                                            Real.log (20 * ↑d * ↑(T + 2) / β) /
                                                          (θ * α * ε) ≤
                                                        ↑n →
                                                      384 * B_max * √(↑s * Real.log (1 / δ)) *
                                                              (√↑s +
                                                                √(2 *
                                                                    Real.log (10 * ↑(T + 2) / β))) /
                                                            (θ * α * ε) ≤
                                                          ↑n →
                                                        (MeasureTheory.Measure.pi fun x => P_v)
                                                              {D |
                                                                ¬∀ (j : Fin d),
                                                                    |DPTheory.Paper15.gsppmInitScore
                                                                            (B 0) D j -
                                                                          (1 + θ * v j ^ 2)| ≤
                                                                      θ / (8 * ↑s)} ≤
                                                            ENNReal.ofReal (β / 10) →
                                                          (∀ (r : Fin (T + 1)) (w : Fin d → ℝ),
                                                              DPTheory.Paper15.IsUnitVec w →
                                                                have m :=
                                                                  DPTheory.Paper15.gsppmFloorBatchSizes
                                                                    n T (↑r + 1);
                                                                have L_s :=
                                                                  Real.log (↑(T + 2) * ↑d / β);
                                                                have η_s :=
                                                                  C₁ * (√(L_s / ↑m) + L_s / ↑m);
                                                                (MeasureTheory.Measure.pi fun x =>
                                                                      P_v)
                                                                    {D |
                                                                      ¬∀ (j : Fin d), |⋯| ≤ η_s} ≤
                                                                  ENNReal.ofReal
                                                                    (β / (5 * ↑(T + 2)))) →
                                                            (∀ (r : Fin (T + 1)),
                                                                have m :=
                                                                  DPTheory.Paper15.gsppmFloorBatchSizes
                                                                    n T (↑r + 1);
                                                                have k :=
                                                                  DPTheory.Paper15.gsppmScheduleK s
                                                                    T (↑r + 1);
                                                                have σ :=
                                                                  4 * (2 * B (↑r + 1) / ↑m) *
                                                                      √(↑k * Real.log (1 / δ)) /
                                                                    ε;
                                                                have η_g :=
                                                                  σ *
                                                                    (√↑k +
                                                                      √(2 *
                                                                          Real.log
                                                                            (10 * ↑(T + 2) / β)));
                                                                (MeasureTheory.Measure.pi fun x =>
                                                                      ProbabilityTheory.gaussianReal
                                                                        0 (Nonneg.mk (σ ^ 2) ⋯))
                                                                    {ξ |
                                                                      η_g <
                                                                        DPTheory.Paper15.l2Norm ξ} ≤
                                                                  ENNReal.ofReal
                                                                    (β / (10 * ↑(T + 2)))) →
                                                              let sz :=
                                                                DPTheory.Paper15.gsppmFloorBatchSizes
                                                                  n T;
                                                              have P_data :=
                                                                MeasureTheory.Measure.pi fun x =>
                                                                  P_v;
                                                              (∀ᵐ (vhat :
                                                                  Fin d →
                                                                    ℝ) ∂P_data.bind
                                                                    (DPTheory.Paper15.gsppmEstimator
                                                                      s T hs1 hsd sz slot B ε δ),
                                                                  DPTheory.Paper15.IsUnitVec vhat) ∧
                                                                (P_data.bind
                                                                      (DPTheory.Paper15.gsppmEstimator
                                                                        s T hs1 hsd sz slot B ε δ))
                                                                    {vhat |
                                                                      α <
                                                                        DPTheory.Paper15.sinAngle
                                                                          vhat v} ≤
                                                                  ENNReal.ofReal β
```

### `DPTheory.Paper15.measurable_gsppmEstimator` (`theorem`, L10241)

```lean
theorem DPTheory.Paper15.measurable_gsppmEstimator :
∀ {n d : ℕ} [inst : NeZero d] (s T : ℕ) (hs1 : 1 ≤ s) (hsd : s ≤ d) (sz : ℕ → ℕ)
  (slot : (r : Fin (T + 2)) × Fin (sz ↑r) ↪ Fin n) (B : ℕ → ℝ) (ε δ : ℝ),
  Measurable (DPTheory.Paper15.gsppmEstimator s T hs1 hsd sz slot B ε δ)
```

### `DPTheory.Paper15.gsppmEstimator_ae_isUnitVec` (`theorem`, L10346)

```lean
theorem DPTheory.Paper15.gsppmEstimator_ae_isUnitVec :
∀ {n d : ℕ} [inst : NeZero d] (s T : ℕ) (hs1 : 1 ≤ s) (hsd : s ≤ d) (sz : ℕ → ℕ)
  (slot : (r : Fin (T + 2)) × Fin (sz ↑r) ↪ Fin n) (B : ℕ → ℝ) (ε δ : ℝ) (X : Fin n → Fin d → ℝ),
  ∀ᵐ (vhat : Fin d → ℝ) ∂DPTheory.Paper15.gsppmEstimator s T hs1 hsd sz slot B ε δ X,
    DPTheory.Paper15.IsUnitVec vhat
```

### `DPTheory.Paper15.majorityBallSelectAux_spec` (`theorem`, L10422)

```lean
theorem DPTheory.Paper15.majorityBallSelectAux_spec :
∀ {d M : ℕ} [inst : NeZero d] (α : ℝ) (vhat : Fin M → Fin d → ℝ) (k : ℕ) (hk : k ≤ M),
  ((∃ r, M - k ≤ ↑r ∧ M < 2 * {j | DPTheory.Paper15.sinAngle (vhat j) (vhat r) ≤ 2 * α}.card) →
      ∃ r₀,
        M < 2 * {j | DPTheory.Paper15.sinAngle (vhat j) (vhat r₀) ≤ 2 * α}.card ∧
          DPTheory.Paper15.majorityBallSelectAux α k hk vhat = vhat r₀) ∧
    ((∀ (j : Fin M), DPTheory.Paper15.IsUnitVec (vhat j)) →
      DPTheory.Paper15.IsUnitVec (DPTheory.Paper15.majorityBallSelectAux α k hk vhat))
```

### `DPTheory.Paper15.measurable_majorityBallSelect` (`theorem`, L10461)

```lean
theorem DPTheory.Paper15.measurable_majorityBallSelect :
∀ {d M : ℕ} [inst : NeZero d] (α : ℝ), Measurable (DPTheory.Paper15.majorityBallSelect α)
```

### `DPTheory.Paper15.rem_risk_conversion_boosted_10_alpha_sq` (`theorem`, L10521)

```lean
theorem DPTheory.Paper15.rem_risk_conversion_boosted_10_alpha_sq :
∀ {n d M m : ℕ} [inst : NeZero d] (slot : Fin M × Fin m ↪ Fin n)
  (base : (Fin m → Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ)),
  Measurable base →
    ∀ {ε δ α β₀ : ℝ},
      0 < α →
        α ≤ 1 →
          0 < β₀ →
            β₀ < 1 / 2 →
              DPTheory.ProbApproxDP base DPTheory.HammingAdj ε δ →
                ∀ (P_v : MeasureTheory.Measure (Fin d → ℝ)) [MeasureTheory.IsProbabilityMeasure P_v]
                  {v : Fin d → ℝ},
                  DPTheory.Paper15.IsUnitVec v →
                    (∀ (D : Fin m → Fin d → ℝ),
                        ∀ᵐ (w : Fin d → ℝ) ∂base D, DPTheory.Paper15.IsUnitVec w) →
                      ((MeasureTheory.Measure.pi fun x => P_v).bind base)
                            {w | α < DPTheory.Paper15.sinAngle w v} ≤
                          ENNReal.ofReal β₀ →
                        (2 * √(β₀ * (1 - β₀))) ^ M ≤ α ^ 2 →
                          have P_data := MeasureTheory.Measure.pi fun x => P_v;
                          have M_boost := DPTheory.Paper15.boostedMajorityEstimator m slot base α;
                          DPTheory.ProbApproxDP M_boost DPTheory.HammingAdj ε δ ∧
                            (P_data.bind M_boost) {w | 3 * α < DPTheory.Paper15.sinAngle w v} ≤
                                ENNReal.ofReal ((2 * √(β₀ * (1 - β₀))) ^ M) ∧
                              ∫ (w : Fin d → ℝ),
                                  DPTheory.Paper15.sinSqAngle w v ∂P_data.bind M_boost ≤
                                10 * α ^ 2
```

### `DPTheory.Paper15.thm_2_boosted_gsppm_privacy_and_risk` (`theorem`, L10879)

```lean
theorem DPTheory.Paper15.thm_2_boosted_gsppm_privacy_and_risk :
∀ {n m d s T M : ℕ} [inst : NeZero d] (hs1 : 1 ≤ s) (hsd : s ≤ d),
  s ≤ 2 * 4 ^ T →
    ∀ (slot_M : Fin M × Fin m ↪ Fin n) (sz : ℕ → ℕ),
      (∀ (r : Fin (T + 2)), 0 < sz ↑r) →
        ∀ (slot_inner : (r : Fin (T + 2)) × Fin (sz ↑r) ↪ Fin m) (B : ℕ → ℝ),
          (∀ (r : Fin (T + 2)), 0 < B ↑r) →
            ∀ {ε δ θ α β₀ : ℝ},
              0 < ε →
                ε ≤ 1 →
                  0 < δ →
                    δ < 1 / 2 →
                      0 < θ →
                        0 < α →
                          α < 1 →
                            0 < β₀ →
                              β₀ < 1 / 2 →
                                ∀ (P_v : MeasureTheory.Measure (Fin d → ℝ))
                                  [MeasureTheory.IsProbabilityMeasure P_v] {v : Fin d → ℝ},
                                  DPTheory.Paper15.IsSparseUnit s v →
                                    ∀ (η_stat : Fin (T + 1) → ℝ),
                                      (∀ (r : Fin (T + 1)), 0 ≤ η_stat r) →
                                        ∀ (M_gumbel : Fin (T + 1) → ℝ),
                                          (∀ (r : Fin (T + 1)), 0 < M_gumbel r) →
                                            ∀ (η_gauss : Fin (T + 1) → ℝ),
                                              ↑d * Real.exp (-(ε * θ * ↑(sz 0) / (8 * B 0 * ↑s))) ≤
                                                  β₀ / 20 →
                                                (MeasureTheory.Measure.pi fun x => P_v)
                                                      {D |
                                                        ¬∀ (j : Fin d),
                                                            |DPTheory.Paper15.gsppmInitScore (B 0) D
                                                                    j -
                                                                  (1 + θ * v j ^ 2)| ≤
                                                              θ / (8 * ↑s)} ≤
                                                    ENNReal.ofReal (β₀ / 10) →
                                                  (∀ (r : Fin (T + 1)),
                                                      2 * ↑d * Real.exp (-M_gumbel r) ≤
                                                        β₀ / (10 * ↑(T + 2))) →
                                                    (∀ (t : Fin T) (w : Fin d → ℝ),
                                                        min (1 / 2) (2 ^ ↑t / √(2 * ↑s)) ≤
                                                            |DPTheory.Paper15.dot w v| →
                                                          have k := min s (8 * 4 ^ ↑t);
                                                          have η_peel :=
                                                            16 * B (↑t + 1) *
                                                                  √(↑k * Real.log (1 / δ)) *
                                                                M_gumbel t.castSucc /
                                                              (↑(sz (↑t + 1)) * ε);
                                                          η_stat t.castSucc + η_peel ≤
                                                            θ * |DPTheory.Paper15.dot w v| /
                                                              (8 * √↑s)) →
                                                      (∀ (t : Fin T) (w : Fin d → ℝ),
                                                          min (1 / 2) (2 ^ ↑t / √(2 * ↑s)) ≤
                                                              |DPTheory.Paper15.dot w v| →
                                                            have k := min s (8 * 4 ^ ↑t);
                                                            √↑k * η_stat t.castSucc +
                                                                η_gauss t.castSucc ≤
                                                              1 / 8 *
                                                                (θ * |DPTheory.Paper15.dot w v| *
                                                                  √(↑k / ↑s))) →
                                                        (have η_peel :=
                                                            16 * B (T + 1) *
                                                                  √(↑s * Real.log (1 / δ)) *
                                                                M_gumbel (Fin.last T) /
                                                              (↑(sz (T + 1)) * ε);
                                                          4 * √↑s * (η_stat (Fin.last T) + η_peel) /
                                                                θ +
                                                              2 *
                                                                  (√↑s * η_stat (Fin.last T) +
                                                                    η_gauss (Fin.last T)) /
                                                                θ ≤
                                                            α) →
                                                          (∀ (r : Fin (T + 1)) (w : Fin d → ℝ),
                                                              DPTheory.Paper15.IsUnitVec w →
                                                                (MeasureTheory.Measure.pi fun x =>
                                                                      P_v)
                                                                    {D |
                                                                      ¬∀ (j : Fin d),
                                                                          |DPTheory.Paper15.powerIterate
                                                                                  (B (↑r + 1)) w D
                                                                                  j -
                                                                                θ *
                                                                                    DPTheory.Paper15.dot
                                                                                      w v *
                                                                                  v j| ≤
                                                                            η_stat r} ≤
                                                                  ENNReal.ofReal
                                                                    (β₀ / (5 * ↑(T + 2)))) →
                                                            (∀ (r : Fin (T + 1)),
                                                                have k :=
                                                                  DPTheory.Paper15.gsppmScheduleK s
                                                                    T (↑r + 1);
                                                                have σ :=
                                                                  4 *
                                                                        (2 * B (↑r + 1) /
                                                                          ↑(sz (↑r + 1))) *
                                                                      √(↑k * Real.log (1 / δ)) /
                                                                    ε;
                                                                (MeasureTheory.Measure.pi fun x =>
                                                                      ProbabilityTheory.gaussianReal
                                                                        0 (Nonneg.mk (σ ^ 2) ⋯))
                                                                    {ξ |
                                                                      η_gauss r <
                                                                        DPTheory.Paper15.l2Norm ξ} ≤
                                                                  ENNReal.ofReal
                                                                    (β₀ / (10 * ↑(T + 2)))) →
                                                              (2 * √(β₀ * (1 - β₀))) ^ M ≤ α ^ 2 →
                                                                have base :=
                                                                  DPTheory.Paper15.gsppmEstimator s
                                                                    T hs1 hsd sz slot_inner B ε δ;
                                                                have P_data :=
                                                                  MeasureTheory.Measure.pi fun x =>
                                                                    P_v;
                                                                have M_boost :=
                                                                  DPTheory.Paper15.boostedMajorityEstimator
                                                                    m slot_M base α;
                                                                DPTheory.ProbApproxDP M_boost
                                                                    DPTheory.HammingAdj ε δ ∧
                                                                  (P_data.bind M_boost)
                                                                        {w |
                                                                          3 * α <
                                                                            DPTheory.Paper15.sinAngle
                                                                              w v} ≤
                                                                      ENNReal.ofReal
                                                                        ((2 * √(β₀ * (1 - β₀))) ^
                                                                          M) ∧
                                                                    ∫ (w : Fin d → ℝ),
                                                                        DPTheory.Paper15.sinSqAngle
                                                                          w v ∂P_data.bind M_boost ≤
                                                                      10 * α ^ 2
```

### `DPTheory.Paper15.riemannianSpike_mem_sparseUnit` (`theorem`, L10973)

```lean
theorem DPTheory.Paper15.riemannianSpike_mem_sparseUnit :
∀ {d s : ℕ},
  1 ≤ s →
    ∀ (hs_le : s ≤ d) {u : Fin (s - 1) → ℝ},
      DPTheory.Paper15.normSq u ≤ 1 →
        DPTheory.Paper15.IsSparseUnit s (DPTheory.Paper15.riemannianSpike hs_le u)
```

### `DPTheory.Paper15.clipL2_dist_le_of_mem` (`theorem`, L11046)

```lean
theorem DPTheory.Paper15.clipL2_dist_le_of_mem :
∀ {k : ℕ} {R : ℝ},
  0 < R →
    ∀ (x u : Fin k → ℝ),
      DPTheory.Paper15.l2Norm u ≤ R →
        DPTheory.Paper15.l2Norm (DPTheory.Paper15.clipL2 R x - u) ≤ DPTheory.Paper15.l2Norm (x - u)
```

### `DPTheory.Paper15.riemannian_proj_sinAngle_bound` (`theorem`, L11097)

```lean
theorem DPTheory.Paper15.riemannian_proj_sinAngle_bound :
∀ {d s : ℕ} (hs2 : 2 ≤ s) (hs_le : s ≤ d) {u : Fin (s - 1) → ℝ},
  DPTheory.Paper15.l2Norm u ≤ 1 / 2 →
    ∀ {vhat : Fin d → ℝ},
      DPTheory.Paper15.IsUnitVec vhat →
        0 ≤ vhat ⟨0, ⋯⟩ →
          have vSub := fun k => vhat ⟨↑k + 1, ⋯⟩;
          have uhat := DPTheory.Paper15.clipL2 (1 / 2) vSub;
          DPTheory.Paper15.l2Norm (uhat - u) ≤ 1 ∧
            DPTheory.Paper15.l2Norm (uhat - u) ≤
              √2 * DPTheory.Paper15.sinAngle vhat (DPTheory.Paper15.riemannianSpike hs_le u)
```

### `DPTheory.Paper15.cosineSqPrior_boundary_zero` (`theorem`, L11267)

```lean
theorem DPTheory.Paper15.cosineSqPrior_boundary_zero :
∀ {γ : ℝ},
  0 < γ → DPTheory.Paper15.cosineSqPrior γ (-γ) = 0 ∧ DPTheory.Paper15.cosineSqPrior γ γ = 0
```

### `DPTheory.Paper15.hasDerivAt_cosineSqPrior` (`theorem`, L11275)

```lean
theorem DPTheory.Paper15.hasDerivAt_cosineSqPrior :
∀ {γ : ℝ},
  0 < γ →
    ∀ (t : ℝ),
      HasDerivAt (DPTheory.Paper15.cosineSqPrior γ) (DPTheory.Paper15.cosineSqPriorDeriv γ t) t
```

### `DPTheory.Paper15.cosineSqPrior_integral_eq_one` (`theorem`, L11290)

```lean
theorem DPTheory.Paper15.cosineSqPrior_integral_eq_one :
∀ {γ : ℝ}, 0 < γ → ∫ (t : ℝ) in -γ..γ, DPTheory.Paper15.cosineSqPrior γ t = 1
```

### `DPTheory.Paper15.cosineSqPrior_fisher_info` (`theorem`, L11320)

```lean
theorem DPTheory.Paper15.cosineSqPrior_fisher_info :
∀ {γ : ℝ},
  0 < γ →
    ∫ (t : ℝ) in -γ..γ,
        DPTheory.Paper15.cosineSqPriorDeriv γ t ^ 2 / DPTheory.Paper15.cosineSqPrior γ t =
      Real.pi ^ 2 / γ ^ 2
```

### `DPTheory.Paper15.riemannianTangentVec_ortho_and_normSq` (`theorem`, L11395)

```lean
theorem DPTheory.Paper15.riemannianTangentVec_ortho_and_normSq :
∀ {d s : ℕ},
  2 ≤ s →
    ∀ (hs_le : s ≤ d) {u uhat : Fin (s - 1) → ℝ},
      DPTheory.Paper15.l2Norm u ≤ 1 / 2 →
        DPTheory.Paper15.l2Norm (uhat - u) ≤ 1 →
          DPTheory.Paper15.dot (DPTheory.Paper15.riemannianTangentVec hs_le u uhat)
                (DPTheory.Paper15.riemannianSpike hs_le u) =
              0 ∧
            DPTheory.Paper15.normSq (DPTheory.Paper15.riemannianTangentVec hs_le u uhat) ≤
                4 / 3 * DPTheory.Paper15.normSq (uhat - u) ∧
              DPTheory.Paper15.normSq (DPTheory.Paper15.riemannianTangentVec hs_le u uhat) ≤ 2
```

### `DPTheory.Paper15.approxDP_clipped_expectation_bound` (`theorem`, L11507)

```lean
theorem DPTheory.Paper15.approxDP_clipped_expectation_bound :
∀ {μ ν : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure μ]
  [MeasureTheory.IsProbabilityMeasure ν] {ε δ T : ℝ},
  0 ≤ ε →
    0 ≤ δ →
      0 < T →
        (∀ (s : Set ℝ),
            MeasurableSet s → μ s ≤ ENNReal.ofReal (Real.exp ε) * ν s + ENNReal.ofReal δ) →
          (∀ (s : Set ℝ),
              MeasurableSet s → ν s ≤ ENNReal.ofReal (Real.exp ε) * μ s + ENNReal.ofReal δ) →
            MeasureTheory.Integrable (fun z => z) μ →
              MeasureTheory.Integrable (fun z => z) ν →
                ∫ (z : ℝ), z ∂ν = 0 →
                  ∫ (z : ℝ), z ∂μ ≤
                    (Real.exp ε - 1) * ∫ (z : ℝ), |z| ∂ν + 2 * δ * T +
                        ∫ (z : ℝ) in {z | T < |z|}, |z| ∂ν +
                      ∫ (z : ℝ) in {z | T < |z|}, |z| ∂μ
```

### `DPTheory.Paper15.thm_3a_score_attack_sample_lower_bound` (`theorem`, L11668)

```lean
theorem DPTheory.Paper15.thm_3a_score_attack_sample_lower_bound :
∀ {n s : ℕ} {θ ε α : ℝ},
  2 ≤ s →
    0 < θ →
      0 < ε →
        ε ≤ 1 →
          0 < α →
            α ≤ 1 / (16 * Real.pi) →
              ∀ (E_A : Fin n → ℝ),
                (1 - √2 / 8) * (↑s - 1) ≤ ∑ i, E_A i →
                  (∀ (i : Fin n),
                      have b := θ / √(1 + θ);
                      have δ₀ := 1 / 100 * ε ^ 2 * α ^ 2 / ↑s;
                      E_A i ≤
                        (Real.exp ε - 1) * (2 * b * α) + 4 * √2 * b * (δ₀ * Real.log (1 / δ₀)) +
                            2 * b * α * δ₀ +
                          √10 * b * √(↑s * δ₀)) →
                    have δ₀ := 1 / 100 * ε ^ 2 * α ^ 2 / ↑s;
                    δ₀ < 2e-6 ∧
                      δ₀ * Real.log (1 / δ₀) < 1 / 100 * (ε * α) ∧
                        3 * √(1 + θ) * (↑s - 1) / (17.6 * θ * α * ε) ≤ ↑n
```

### `DPTheory.Paper15.thm_3a_score_attack_estimator_lb` (`theorem`, L11839)

```lean
theorem DPTheory.Paper15.thm_3a_score_attack_estimator_lb :
∀ {n d s : ℕ} {θ ε δ α : ℝ},
  2 ≤ s →
    0 < θ →
      0 < ε →
        ε ≤ 1 →
          0 < α →
            α ≤ 1 / (16 * Real.pi) →
              0 ≤ δ →
                δ ≤ 1 / 100 * ε ^ 2 * α ^ 2 / ↑s →
                  ∀ {M : (Fin n → Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ)},
                    DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
                      ∀ (μ ν : Fin n → MeasureTheory.Measure ℝ)
                        [∀ (i : Fin n), MeasureTheory.IsProbabilityMeasure (μ i)]
                        [∀ (i : Fin n), MeasureTheory.IsProbabilityMeasure (ν i)],
                        (∀ (i : Fin n) (S : Set ℝ),
                            MeasurableSet S →
                              (μ i) S ≤ ENNReal.ofReal (Real.exp ε) * (ν i) S + ENNReal.ofReal δ) →
                          (∀ (i : Fin n) (S : Set ℝ),
                              MeasurableSet S →
                                (ν i) S ≤
                                  ENNReal.ofReal (Real.exp ε) * (μ i) S + ENNReal.ofReal δ) →
                            (∀ (i : Fin n), MeasureTheory.Integrable (fun z => z) (μ i)) →
                              (∀ (i : Fin n), MeasureTheory.Integrable (fun z => z) (ν i)) →
                                (∀ (i : Fin n), MeasureTheory.Integrable (fun z => z ^ 2) (μ i)) →
                                  (∀ (i : Fin n), MeasureTheory.Integrable (fun z => z ^ 2) (ν i)) →
                                    (∀ (i : Fin n), ∫ (z : ℝ), z ∂ν i = 0) →
                                      (have γ := 8 * Real.pi * α / √(↑s - 1);
                                        have I_pi :=
                                          ∫ (t : ℝ) in -γ..γ,
                                            DPTheory.Paper15.cosineSqPriorDeriv γ t ^ 2 /
                                              DPTheory.Paper15.cosineSqPrior γ t;
                                        ↑s - 1 - √(2 * α ^ 2) * √((↑s - 1) * I_pi) ≤
                                          ∑ i, ∫ (z : ℝ), z ∂μ i) →
                                        (∀ (i : Fin n),
                                            ∫ (z : ℝ), z ^ 2 ∂ν i ≤
                                              4 * (θ / √(1 + θ)) ^ 2 * α ^ 2) →
                                          (∀ (i : Fin n),
                                              ∫ (z : ℝ), z ^ 2 ∂μ i ≤ 2 * (θ / √(1 + θ)) ^ 2 * ↑s) →
                                            (∀ (i : Fin n),
                                                have b := θ / √(1 + θ);
                                                have δ₀ := 1 / 100 * ε ^ 2 * α ^ 2 / ↑s;
                                                have T := 2 * √2 * b * Real.log (1 / δ₀);
                                                (ν i) {z | T < |z|} ≤ ENNReal.ofReal (δ₀ ^ 2)) →
                                              DPTheory.ProbApproxDP M DPTheory.HammingAdj ε
                                                  (1 / 100 * ε ^ 2 * α ^ 2 / ↑s) ∧
                                                3 * √(1 + θ) * (↑s - 1) / (17.6 * θ * α * ε) ≤ ↑n
```

### `DPTheory.Paper15.measurable_riemannianUHat` (`theorem`, L12064)

```lean
theorem DPTheory.Paper15.measurable_riemannianUHat :
∀ {d s : ℕ} (hs2 : 2 ≤ s) (hsd : s ≤ d), Measurable (DPTheory.Paper15.riemannianUHat hs2 hsd)
```

### `DPTheory.Paper15.riemannianUHat_dist_le` (`theorem`, L12081)

```lean
theorem DPTheory.Paper15.riemannianUHat_dist_le :
∀ {d s : ℕ} (hs2 : 2 ≤ s) (hsd : s ≤ d) {u : Fin (s - 1) → ℝ},
  DPTheory.Paper15.l2Norm u ≤ 1 / 2 →
    ∀ {vhat : Fin d → ℝ},
      DPTheory.Paper15.IsUnitVec vhat →
        DPTheory.Paper15.l2Norm (DPTheory.Paper15.riemannianUHat hs2 hsd vhat - u) ≤ 1 ∧
          DPTheory.Paper15.normSq (DPTheory.Paper15.riemannianUHat hs2 hsd vhat - u) ≤
            2 * DPTheory.Paper15.sinSqAngle vhat (DPTheory.Paper15.riemannianSpike hsd u)
```

### `DPTheory.Paper15.measurable_scoreAttackVal_joint` (`theorem`, L12126)

```lean
theorem DPTheory.Paper15.measurable_scoreAttackVal_joint :
∀ {d s : ℕ} (hs2 : 2 ≤ s) (hsd : s ≤ d) (θ : ℝ),
  Measurable fun p => DPTheory.Paper15.scoreAttackVal hs2 hsd θ p.1 p.2.1 p.2.2
```

### `DPTheory.Paper15.isProbabilityMeasure_cosineSqPrior1D` (`theorem`, L12171)

```lean
theorem DPTheory.Paper15.isProbabilityMeasure_cosineSqPrior1D :
∀ {γ : ℝ}, 0 < γ → MeasureTheory.IsProbabilityMeasure (DPTheory.Paper15.cosineSqPrior1D γ)
```

### `DPTheory.Paper15.cosineSqPriorPi_ae_l2Norm_le` (`theorem`, L12203)

```lean
theorem DPTheory.Paper15.cosineSqPriorPi_ae_l2Norm_le :
∀ {s : ℕ},
  2 ≤ s →
    ∀ {α : ℝ},
      0 < α →
        α ≤ 1 / (16 * Real.pi) →
          have γ := 8 * Real.pi * α / √(↑s - 1);
          ∀ᵐ (u : Fin (s - 1) → ℝ) ∂DPTheory.Paper15.cosineSqPriorPi s γ,
            DPTheory.Paper15.l2Norm u ≤ 1 / 2
```

### `DPTheory.Paper15.measurePreserving_resampSwap` (`theorem`, L12262)

```lean
theorem DPTheory.Paper15.measurePreserving_resampSwap :
∀ {n : ℕ} {α : Type u_1} [inst : MeasurableSpace α] (P : MeasureTheory.Measure α)
  [MeasureTheory.IsProbabilityMeasure P] (i : Fin n),
  MeasureTheory.MeasurePreserving (fun p => (Function.update p.1 i p.2, p.1 i))
    ((MeasureTheory.Measure.pi fun x => P).prod P) ((MeasureTheory.Measure.pi fun x => P).prod P)
```

### `DPTheory.Paper15.measurable_scoreMap` (`theorem`, L12370)

```lean
theorem DPTheory.Paper15.measurable_scoreMap :
∀ {n d s : ℕ} (hs2 : 2 ≤ s) (hsd : s ≤ d) (θ : ℝ)
  {M : (Fin n → Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ)},
  Measurable M →
    (∀ (X : Fin n → Fin d → ℝ), MeasureTheory.IsProbabilityMeasure (M X)) →
      ∀ (u : Fin (s - 1) → ℝ),
        Measurable fun p =>
          MeasureTheory.Measure.map
            (fun vhat => DPTheory.Paper15.scoreAttackVal hs2 hsd θ u p.2 vhat) (M p.1)
```

### `DPTheory.Paper15.scoreLawOrig_approxDP_pair` (`theorem`, L12393)

```lean
theorem DPTheory.Paper15.scoreLawOrig_approxDP_pair :
∀ {n d s : ℕ} (hs2 : 2 ≤ s) (hsd : s ≤ d) (θ : ℝ) {ε δ : ℝ},
  0 ≤ ε →
    0 ≤ δ →
      ∀ (π_u : MeasureTheory.Measure (Fin (s - 1) → ℝ)) [MeasureTheory.IsProbabilityMeasure π_u]
        (P_sample : (Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ))
        [∀ (v : Fin d → ℝ), MeasureTheory.IsProbabilityMeasure (P_sample v)],
        (Measurable fun u =>
            (MeasureTheory.Measure.pi fun x =>
                  P_sample (DPTheory.Paper15.riemannianSpike hsd u)).prod
              (P_sample (DPTheory.Paper15.riemannianSpike hsd u))) →
          (Measurable fun u =>
              MeasureTheory.Measure.pi fun x => P_sample (DPTheory.Paper15.riemannianSpike hsd u)) →
            ∀ {M : (Fin n → Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ)},
              DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
                Measurable M →
                  ∀ (i : Fin n),
                    MeasureTheory.IsProbabilityMeasure
                        (DPTheory.Paper15.scoreLawOrig hs2 hsd θ π_u P_sample M i) ∧
                      MeasureTheory.IsProbabilityMeasure
                          (DPTheory.Paper15.scoreLawResamp hs2 hsd θ π_u P_sample M) ∧
                        (∀ (S : Set ℝ),
                            MeasurableSet S →
                              (DPTheory.Paper15.scoreLawOrig hs2 hsd θ π_u P_sample M i) S ≤
                                ENNReal.ofReal (Real.exp ε) *
                                    (DPTheory.Paper15.scoreLawResamp hs2 hsd θ π_u P_sample M) S +
                                  ENNReal.ofReal δ) ∧
                          ∀ (S : Set ℝ),
                            MeasurableSet S →
                              (DPTheory.Paper15.scoreLawResamp hs2 hsd θ π_u P_sample M) S ≤
                                ENNReal.ofReal (Real.exp ε) *
                                    (DPTheory.Paper15.scoreLawOrig hs2 hsd θ π_u P_sample M i) S +
                                  ENNReal.ofReal δ
```

### `DPTheory.Paper15.thm_3a_score_attack_coupled_estimator_lb` (`theorem`, L12687)

```lean
theorem DPTheory.Paper15.thm_3a_score_attack_coupled_estimator_lb :
∀ {n d s : ℕ} {θ ε δ α : ℝ} (hs2 : 2 ≤ s) (hsd : s ≤ d),
  0 < θ →
    0 < ε →
      ε ≤ 1 →
        0 < α →
          α ≤ 1 / (16 * Real.pi) →
            0 ≤ δ →
              δ ≤ 1 / 100 * ε ^ 2 * α ^ 2 / ↑s →
                ∀ {M : (Fin n → Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ)},
                  DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
                    Measurable M →
                      (∀ (X : Fin n → Fin d → ℝ),
                          ∀ᵐ (vhat : Fin d → ℝ) ∂M X, DPTheory.Paper15.IsUnitVec vhat) →
                        ∀ (P_sample : (Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ))
                          [∀ (v : Fin d → ℝ), MeasureTheory.IsProbabilityMeasure (P_sample v)],
                          (Measurable fun u =>
                              (MeasureTheory.Measure.pi fun x =>
                                    P_sample (DPTheory.Paper15.riemannianSpike hsd u)).prod
                                (P_sample (DPTheory.Paper15.riemannianSpike hsd u))) →
                            (Measurable fun u =>
                                MeasureTheory.Measure.pi fun x =>
                                  P_sample (DPTheory.Paper15.riemannianSpike hsd u)) →
                              (∀ (v : Fin d → ℝ),
                                  DPTheory.Paper15.IsSparseUnit s v →
                                    ∫ (vhat : Fin d → ℝ),
                                        DPTheory.Paper15.sinSqAngle vhat
                                          v ∂(MeasureTheory.Measure.pi fun x => P_sample v).bind M ≤
                                      α ^ 2) →
                                (have γ := 8 * Real.pi * α / √(↑s - 1);
                                  have π_u := DPTheory.Paper15.cosineSqPriorPi s γ;
                                  MeasureTheory.Integrable
                                    (fun u =>
                                      ∫ (vhat : Fin d → ℝ),
                                        DPTheory.Paper15.normSq
                                          (DPTheory.Paper15.riemannianUHat hs2 hsd vhat -
                                            u) ∂(MeasureTheory.Measure.pi fun x =>
                                              P_sample
                                                (DPTheory.Paper15.riemannianSpike hsd u)).bind
                                          M)
                                    π_u) →
                                  (have γ := 8 * Real.pi * α / √(↑s - 1);
                                    ∀ (i : Fin n),
                                      MeasureTheory.Integrable (fun z => z)
                                        (DPTheory.Paper15.scoreLawOrig hs2 hsd θ
                                          (DPTheory.Paper15.cosineSqPriorPi s γ) P_sample M i)) →
                                    (have γ := 8 * Real.pi * α / √(↑s - 1);
                                      MeasureTheory.Integrable (fun z => z)
                                        (DPTheory.Paper15.scoreLawResamp hs2 hsd θ
                                          (DPTheory.Paper15.cosineSqPriorPi s γ) P_sample M)) →
                                      (have γ := 8 * Real.pi * α / √(↑s - 1);
                                        ∀ (i : Fin n),
                                          MeasureTheory.Integrable (fun z => z ^ 2)
                                            (DPTheory.Paper15.scoreLawOrig hs2 hsd θ
                                              (DPTheory.Paper15.cosineSqPriorPi s γ) P_sample M
                                              i)) →
                                        (have γ := 8 * Real.pi * α / √(↑s - 1);
                                          MeasureTheory.Integrable (fun z => z ^ 2)
                                            (DPTheory.Paper15.scoreLawResamp hs2 hsd θ
                                              (DPTheory.Paper15.cosineSqPriorPi s γ) P_sample M)) →
                                          (have γ := 8 * Real.pi * α / √(↑s - 1);
                                            ∫ (z : ℝ),
                                                z ∂DPTheory.Paper15.scoreLawResamp hs2 hsd θ
                                                  (DPTheory.Paper15.cosineSqPriorPi s γ) P_sample
                                                  M =
                                              0) →
                                            (have γ := 8 * Real.pi * α / √(↑s - 1);
                                              have π_u := DPTheory.Paper15.cosineSqPriorPi s γ;
                                              have E_err :=
                                                ∫ (u : Fin (s - 1) → ℝ),
                                                  ∫ (vhat : Fin d → ℝ),
                                                    DPTheory.Paper15.normSq
                                                      (DPTheory.Paper15.riemannianUHat hs2 hsd
                                                          vhat -
                                                        u) ∂(MeasureTheory.Measure.pi fun x =>
                                                          P_sample
                                                            (DPTheory.Paper15.riemannianSpike hsd
                                                              u)).bind
                                                      M ∂π_u;
                                              have I_pi :=
                                                ∫ (t : ℝ) in -γ..γ,
                                                  DPTheory.Paper15.cosineSqPriorDeriv γ t ^ 2 /
                                                    DPTheory.Paper15.cosineSqPrior γ t;
                                              ↑s - 1 - √E_err * √((↑s - 1) * I_pi) ≤
                                                ∑ i,
                                                  ∫ (z : ℝ),
                                                    z ∂DPTheory.Paper15.scoreLawOrig hs2 hsd θ π_u
                                                      P_sample M i) →
                                              (have γ := 8 * Real.pi * α / √(↑s - 1);
                                                have π_u := DPTheory.Paper15.cosineSqPriorPi s γ;
                                                have E_err :=
                                                  ∫ (u : Fin (s - 1) → ℝ),
                                                    ∫ (vhat : Fin d → ℝ),
                                                      DPTheory.Paper15.normSq
                                                        (DPTheory.Paper15.riemannianUHat hs2 hsd
                                                            vhat -
                                                          u) ∂(MeasureTheory.Measure.pi fun x =>
                                                            P_sample
                                                              (DPTheory.Paper15.riemannianSpike hsd
                                                                u)).bind
                                                        M ∂π_u;
                                                ∫ (z : ℝ),
                                                    z ^
                                                      2 ∂DPTheory.Paper15.scoreLawResamp hs2 hsd θ
                                                      π_u P_sample M ≤
                                                  2 * (θ / √(1 + θ)) ^ 2 * E_err) →
                                                (have γ := 8 * Real.pi * α / √(↑s - 1);
                                                  ∀ (i : Fin n),
                                                    ∫ (z : ℝ),
                                                        z ^
                                                          2 ∂DPTheory.Paper15.scoreLawOrig hs2 hsd θ
                                                          (DPTheory.Paper15.cosineSqPriorPi s γ)
                                                          P_sample M i ≤
                                                      2 * (θ / √(1 + θ)) ^ 2 * ↑s) →
                                                  (have γ := 8 * Real.pi * α / √(↑s - 1);
                                                    have b := θ / √(1 + θ);
                                                    have δ₀ := 1 / 100 * ε ^ 2 * α ^ 2 / ↑s;
                                                    have T := 2 * √2 * b * Real.log (1 / δ₀);
                                                    (DPTheory.Paper15.scoreLawResamp hs2 hsd θ
                                                          (DPTheory.Paper15.cosineSqPriorPi s γ)
                                                          P_sample M)
                                                        {z | T < |z|} ≤
                                                      ENNReal.ofReal (δ₀ ^ 2)) →
                                                    have γ := 8 * Real.pi * α / √(↑s - 1);
                                                    have π_u :=
                                                      DPTheory.Paper15.cosineSqPriorPi s γ;
                                                    have E_err :=
                                                      ∫ (u : Fin (s - 1) → ℝ),
                                                        ∫ (vhat : Fin d → ℝ),
                                                          DPTheory.Paper15.normSq
                                                            (DPTheory.Paper15.riemannianUHat hs2 hsd
                                                                vhat -
                                                              u) ∂(MeasureTheory.Measure.pi fun x =>
                                                                P_sample
                                                                  (DPTheory.Paper15.riemannianSpike
                                                                    hsd u)).bind
                                                            M ∂π_u;
                                                    (∀ (i : Fin n) (S : Set ℝ),
                                                        MeasurableSet S →
                                                          (DPTheory.Paper15.scoreLawOrig hs2 hsd θ
                                                                  π_u P_sample M i)
                                                                S ≤
                                                              ENNReal.ofReal (Real.exp ε) *
                                                                  (DPTheory.Paper15.scoreLawResamp
                                                                      hs2 hsd θ π_u P_sample M)
                                                                    S +
                                                                ENNReal.ofReal δ ∧
                                                            (DPTheory.Paper15.scoreLawResamp hs2 hsd
                                                                  θ π_u P_sample M)
                                                                S ≤
                                                              ENNReal.ofReal (Real.exp ε) *
                                                                  (DPTheory.Paper15.scoreLawOrig hs2
                                                                      hsd θ π_u P_sample M i)
                                                                    S +
                                                                ENNReal.ofReal δ) ∧
                                                      E_err ≤ 2 * α ^ 2 ∧
                                                        3 * √(1 + θ) * (↑s - 1) /
                                                            (17.6 * θ * α * ε) ≤
                                                          ↑n
```

### `DPTheory.Paper15.spikedCov_sherman_morrison_and_trace` (`theorem`, L12911)

```lean
theorem DPTheory.Paper15.spikedCov_sherman_morrison_and_trace :
∀ {d : ℕ} {θ : ℝ},
  0 < θ →
    ∀ {v v' : Fin d → ℝ},
      DPTheory.Paper15.IsUnitVec v →
        DPTheory.Paper15.IsUnitVec v' →
          (∀ (i k : Fin d),
              ∑ j,
                  DPTheory.Paper15.spikedCovInvMat θ v' i j *
                    DPTheory.Paper15.spikedCovMat θ v' j k =
                if i = k then 1 else 0) ∧
            ∑ i,
                ∑ j,
                  DPTheory.Paper15.spikedCovInvMat θ v' i j *
                    DPTheory.Paper15.spikedCovMat θ v j i =
              ↑d + θ ^ 2 / (1 + θ) * DPTheory.Paper15.sinSqAngle v v'
```

### `DPTheory.Paper15.liftedPackingVec_geometry` (`theorem`, L13012)

```lean
theorem DPTheory.Paper15.liftedPackingVec_geometry :
∀ {d s : ℕ} (hd : 2 ≤ d),
  2 ≤ s →
    ∀ {α : ℝ},
      0 < α →
        α ≤ 1 / (16 * Real.pi) →
          ∀ {u u' : Fin (d - 1) → ℝ},
            DPTheory.Paper15.IsSparseUnit (s - 1) u →
              DPTheory.Paper15.IsSparseUnit (s - 1) u' →
                1 / 2 ≤ DPTheory.Paper15.l2Norm (u - u') →
                  have v := DPTheory.Paper15.liftedPackingVec ⋯ α u;
                  have v' := DPTheory.Paper15.liftedPackingVec ⋯ α u';
                  DPTheory.Paper15.IsSparseUnit s v ∧
                    DPTheory.Paper15.IsSparseUnit s v' ∧
                      3 * α < DPTheory.Paper15.sinAngle v v' ∧
                        DPTheory.Paper15.sinAngle v v' ≤ 16 * α ∧
                          Disjoint
                            {w |
                              DPTheory.Paper15.IsUnitVec w ∧
                                DPTheory.Paper15.sinAngle w v ≤ 1.5 * α}
                            {w |
                              DPTheory.Paper15.IsUnitVec w ∧
                                DPTheory.Paper15.sinAngle w v' ≤ 1.5 * α}
```

### `DPTheory.Paper15.thm_3a_pureDP_packing_bound` (`theorem`, L13182)

```lean
theorem DPTheory.Paper15.thm_3a_pureDP_packing_bound :
∀ {n d M_pack k : ℕ} {M : (Fin n → Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ)} {ε β : ℝ},
  DPTheory.ProbPureDP M DPTheory.HammingAdj ε →
    ∀ (X₀ : Fin n → Fin d → ℝ) (X : Fin M_pack → Fin n → Fin d → ℝ),
      (∀ (a : Fin M_pack), DPTheory.HammingDist (X a) X₀ ≤ k) →
        ∀ (B : Fin M_pack → Set (Fin d → ℝ)),
          (∀ (a : Fin M_pack), MeasurableSet (B a)) →
            (Pairwise fun a b => Disjoint (B a) (B b)) →
              (∀ (a : Fin M_pack), ENNReal.ofReal (1 - β) ≤ (M (X a)) (B a)) →
                ↑M_pack * (1 - β) ≤ Real.exp (↑k * ε)
```

### `DPTheory.Paper15.thm_3b_known_v_kl_and_binary_lb` (`theorem`, L13204)

```lean
theorem DPTheory.Paper15.thm_3b_known_v_kl_and_binary_lb :
(∀ (θ : ℝ), 0 ≤ θ → 1 / 2 * (Real.log (1 + θ) - θ / (1 + θ)) ≤ θ ^ 2 / 4) ∧
  ∀ (β : ℝ),
    0 < β → β < 1 / 3 → 1 / 3 * Real.log (1 / (3 * β)) ≤ (1 - 2 * β) * Real.log ((1 - β) / β)
```

### `DPTheory.Paper15.thm_3b_pureDP_kl_hamming_bound` (`theorem`, L13267)

```lean
theorem DPTheory.Paper15.thm_3b_pureDP_kl_hamming_bound :
∀ {n : ℕ} {X : Type u_1} {β : Type u_2} [inst : DecidableEq X] [inst_1 : MeasurableSpace β]
  {M : (Fin n → X) → MeasureTheory.Measure β} {ε : ℝ},
  DPTheory.ProbPureDP M DPTheory.HammingAdj ε →
    ∀ (D D' : Fin n → X),
      InformationTheory.klDiv (M D) (M D') ≤ ENNReal.ofReal (↑(DPTheory.HammingDist D D') * ε)
```

### `DPTheory.Paper15.rem_3_1_subsampling_probApproxDP` (`theorem`, L13282)

```lean
theorem DPTheory.Paper15.rem_3_1_subsampling_probApproxDP :
∀ {n m : ℕ} {X : Type u_1} [inst : DecidableEq X] [inst_1 : MeasurableSpace (Fin n → Option X)]
  [MeasurableSingletonClass (Fin n → Option X)],
  1 ≤ m →
    ∀ (hmn : m ≤ n),
      let Subsets := { S // S.card = m };
      have hcard_pos := ⋯;
      have unifSub := PMF.ofFintype (fun x => (↑(Fintype.card Subsets))⁻¹) ⋯;
      have subMech := fun D => PMF.map (fun S i => if i ∈ ↑S then some (D i) else none) unifSub;
      DPTheory.ProbApproxDP (fun D => (subMech D).toMeasure) DPTheory.HammingAdj 0 (↑m / ↑n)
```

### `DPTheory.Paper15.markov_sinAngle_decoding` (`theorem`, L13484)

```lean
theorem DPTheory.Paper15.markov_sinAngle_decoding :
∀ {d : ℕ} {v : Fin d → ℝ},
  DPTheory.Paper15.IsUnitVec v →
    ∀ (μ : MeasureTheory.Measure (Fin d → ℝ)) [MeasureTheory.IsProbabilityMeasure μ] {α : ℝ},
      0 < α →
        (∀ᵐ (w : Fin d → ℝ) ∂μ, DPTheory.Paper15.IsUnitVec w) →
          ∫ (w : Fin d → ℝ), DPTheory.Paper15.sinSqAngle w v ∂μ ≤ α ^ 2 →
            ENNReal.ofReal (5 / 9) ≤
              μ {w | DPTheory.Paper15.IsUnitVec w ∧ DPTheory.Paper15.sinAngle w v ≤ 1.5 * α}
```

### `DPTheory.Paper15.thm_3a_truncated_coupling_approxDP_fano` (`theorem`, L13554)

```lean
theorem DPTheory.Paper15.thm_3a_truncated_coupling_approxDP_fano :
∀ {n d M_pack h_max : ℕ} {M : (Fin n → Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ)}
  {ε δ β_err η : ℝ},
  0 < ε →
    0 ≤ δ →
      0 ≤ η →
        DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
          Measurable M →
            ∀ (Q₀ : MeasureTheory.Measure (Fin n → Fin d → ℝ))
              [MeasureTheory.IsProbabilityMeasure Q₀]
              (coup :
                Fin M_pack → MeasureTheory.Measure ((Fin n → Fin d → ℝ) × (Fin n → Fin d → ℝ)))
              [∀ (a : Fin M_pack), MeasureTheory.IsProbabilityMeasure (coup a)],
              (∀ (a : Fin M_pack), MeasureTheory.Measure.map Prod.snd (coup a) = Q₀) →
                (∀ (a : Fin M_pack),
                    (coup a) {p | h_max < DPTheory.HammingDist p.1 p.2} ≤ ENNReal.ofReal η) →
                  ∀ (B : Fin M_pack → Set (Fin d → ℝ)),
                    (∀ (a : Fin M_pack), MeasurableSet (B a)) →
                      (Pairwise fun a b => Disjoint (B a) (B b)) →
                        (∀ (a : Fin M_pack),
                            ENNReal.ofReal (1 - β_err) ≤
                              ((MeasureTheory.Measure.map Prod.fst (coup a)).bind M) (B a)) →
                          ↑M_pack *
                              (1 - β_err - η -
                                δ * ((Real.exp (↑h_max * ε) - 1) / (Real.exp ε - 1))) ≤
                            Real.exp (↑h_max * ε)
```

### `DPTheory.Paper15.thm_3a_packing_fano_sample_lb` (`theorem`, L13662)

```lean
theorem DPTheory.Paper15.thm_3a_packing_fano_sample_lb :
∀ {n d s M_pack : ℕ} (hs2 : 2 ≤ s) (hsd : s ≤ d),
  5 ≤ M_pack →
    ∀ {θ ε δ α : ℝ},
      0 < θ →
        0 < ε →
          0 ≤ δ →
            0 < α →
              α ≤ 1 / (16 * Real.pi) →
                δ ≤ ε / (12 * ↑M_pack) →
                  ∀ (u_code : Fin M_pack → Fin (d - 1) → ℝ),
                    (∀ (a : Fin M_pack), DPTheory.Paper15.IsSparseUnit (s - 1) (u_code a)) →
                      (∀ (a b : Fin M_pack),
                          a ≠ b → 1 / 2 ≤ DPTheory.Paper15.l2Norm (u_code a - u_code b)) →
                        ∀ {M : (Fin n → Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ)},
                          DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
                            Measurable M →
                              (∀ (X : Fin n → Fin d → ℝ),
                                  ∀ᵐ (w : Fin d → ℝ) ∂M X, DPTheory.Paper15.IsUnitVec w) →
                                ∀ (Q₀ : MeasureTheory.Measure (Fin n → Fin d → ℝ))
                                  [MeasureTheory.IsProbabilityMeasure Q₀]
                                  (coup :
                                    Fin M_pack →
                                      MeasureTheory.Measure
                                        ((Fin n → Fin d → ℝ) × (Fin n → Fin d → ℝ)))
                                  [∀ (a : Fin M_pack), MeasureTheory.IsProbabilityMeasure (coup a)],
                                  (∀ (a : Fin M_pack),
                                      MeasureTheory.Measure.map Prod.snd (coup a) = Q₀) →
                                    (∀ (a : Fin M_pack),
                                        have v_a :=
                                          DPTheory.Paper15.liftedPackingVec ⋯ α (u_code a);
                                        ∫ (w : Fin d → ℝ),
                                            DPTheory.Paper15.sinSqAngle w
                                              v_a ∂(MeasureTheory.Measure.map Prod.fst
                                                  (coup a)).bind
                                              M ≤
                                          α ^ 2) →
                                      (∀ (a : Fin M_pack),
                                          have d_TV := 8 * θ * α / √(1 + θ);
                                          ∫⁻ (p : (Fin n → Fin d → ℝ) × (Fin n → Fin d → ℝ)),
                                              ↑(DPTheory.HammingDist p.1 p.2) ∂coup a ≤
                                            ENNReal.ofReal (↑n * d_TV)) →
                                        have d_TV := 8 * θ * α / √(1 + θ);
                                        have h_max := ⌈4 * ↑n * d_TV⌉₊;
                                        Real.log (2 / 9 * ↑M_pack) ≤ ↑h_max * ε ∧
                                          (Real.log (2 / 9 * ↑M_pack) / ε - 1) * √(1 + θ) /
                                              (32 * θ * α) ≤
                                            ↑n
```

### `DPTheory.Paper15.rem_3_1_asymptotic_separation` (`theorem`, L13876)

```lean
theorem DPTheory.Paper15.rem_3_1_asymptotic_separation :
∀ {m : ℕ} {δ : ℝ},
  1 ≤ m →
    0 < δ →
      δ < 1 / 2 →
        have n := ⌈↑m / δ⌉₊;
        have ε := δ ^ 2;
        m < n ∧ 0 < ↑m / ↑n ∧ ↑m / ↑n ≤ δ ∧ ↑m / ↑n < 1 ∧ ↑n < ↑m / ε
```

### `DPTheory.Paper15.quarterNetDetectStat_sensitivity` (`theorem`, L13920)

```lean
theorem DPTheory.Paper15.quarterNetDetectStat_sensitivity :
∀ {n d N : ℕ} [inst : NeZero N],
  0 < n →
    ∀ {B : ℝ},
      0 ≤ B →
        ∀ (net : Fin N → Fin d → ℝ) {X X' : Fin n → Fin d → ℝ},
          DPTheory.HammingAdj X X' →
            |DPTheory.Paper15.quarterNetDetectStat net B X -
                  DPTheory.Paper15.quarterNetDetectStat net B X'| ≤
              B / ↑n
```

### `DPTheory.Paper15.thm_3b_quarterNet_detect_probPureDP` (`theorem`, L13976)

```lean
theorem DPTheory.Paper15.thm_3b_quarterNet_detect_probPureDP :
∀ {n d N : ℕ} [inst : NeZero N],
  0 < n →
    ∀ {B θ ε : ℝ},
      0 < B →
        0 < ε →
          ∀ (net : Fin N → Fin d → ℝ),
            DPTheory.ProbPureDP (DPTheory.Paper15.quarterNetDetectMech net B θ ε)
              DPTheory.HammingAdj ε
```

### `DPTheory.Paper15.thm_3b_quarterNet_detect_accuracy` (`theorem`, L14002)

```lean
theorem DPTheory.Paper15.thm_3b_quarterNet_detect_accuracy :
∀ {n d N : ℕ} [inst : NeZero N],
  0 < n →
    ∀ {θ ε β : ℝ},
      0 < θ →
        θ ≤ 1 →
          0 < ε →
            0 < β →
              β < 1 / 3 →
                ∀ (net : Fin N → Fin d → ℝ),
                  16 * DPTheory.Paper15.truncB θ * Real.log (4 / β) / (θ * ε) ≤ ↑n →
                    ∀ (P0_data P1_data : MeasureTheory.Measure (Fin n → Fin d → ℝ))
                      [MeasureTheory.IsProbabilityMeasure P0_data]
                      [MeasureTheory.IsProbabilityMeasure P1_data],
                      P0_data
                            {X |
                              ¬DPTheory.Paper15.quarterNetDetectStat net (DPTheory.Paper15.truncB θ)
                                    X ≤
                                  1 + 3 / 8 * θ} ≤
                          ENNReal.ofReal (β / 2) →
                        P1_data
                              {X |
                                ¬1 + 1 / 2 * θ ≤
                                    DPTheory.Paper15.quarterNetDetectStat net
                                      (DPTheory.Paper15.truncB θ) X} ≤
                            ENNReal.ofReal (β / 2) →
                          (∀ (uStar v : Fin d → ℝ),
                              DPTheory.Paper15.IsUnitVec uStar →
                                DPTheory.Paper15.IsUnitVec v →
                                  DPTheory.Paper15.sinAngle uStar v ≤ 1 / 4 →
                                    15 / 16 ≤ DPTheory.Paper15.dot uStar v ^ 2) ∧
                            (P0_data.bind
                                    (DPTheory.Paper15.quarterNetDetectMech net
                                      (DPTheory.Paper15.truncB θ) θ ε))
                                  {true} ≤
                                ENNReal.ofReal β ∧
                              (P1_data.bind
                                    (DPTheory.Paper15.quarterNetDetectMech net
                                      (DPTheory.Paper15.truncB θ) θ ε))
                                  {false} ≤
                                ENNReal.ofReal β
```

### `DPTheory.Paper15.thm_3b_quarterNet_detect_covered` (`theorem`, L14182)

```lean
theorem DPTheory.Paper15.thm_3b_quarterNet_detect_covered :
∀ {n d s N : ℕ} [inst : NeZero N],
  0 < n →
    ∀ {θ ε β : ℝ},
      0 < θ →
        θ ≤ 1 →
          0 < ε →
            0 < β →
              β < 1 / 3 →
                ∀ (net : Fin N → Fin d → ℝ),
                  (∀ (v : Fin d → ℝ),
                      DPTheory.Paper15.IsSparseUnit s v →
                        ∃ a,
                          DPTheory.Paper15.IsUnitVec (net a) ∧
                            DPTheory.Paper15.sinAngle (net a) v ≤ 1 / 4) →
                    16 * DPTheory.Paper15.truncB θ * Real.log (4 / β) / (θ * ε) ≤ ↑n →
                      ∀ (P0_data P1_data : MeasureTheory.Measure (Fin n → Fin d → ℝ))
                        [MeasureTheory.IsProbabilityMeasure P0_data]
                        [MeasureTheory.IsProbabilityMeasure P1_data] {v : Fin d → ℝ},
                        DPTheory.Paper15.IsSparseUnit s v →
                          P0_data
                                {X |
                                  ¬DPTheory.Paper15.quarterNetDetectStat net
                                        (DPTheory.Paper15.truncB θ) X ≤
                                      1 + 3 / 8 * θ} ≤
                              ENNReal.ofReal (β / 2) →
                            (∀ (u : Fin d → ℝ),
                                DPTheory.Paper15.IsUnitVec u →
                                  15 / 16 ≤ DPTheory.Paper15.dot u v ^ 2 →
                                    P1_data
                                        {X |
                                          ¬1 + 1 / 2 * θ ≤
                                              (↑n)⁻¹ *
                                                ∑ i,
                                                  min (DPTheory.Paper15.dot u (X i) ^ 2)
                                                    (DPTheory.Paper15.truncB θ)} ≤
                                      ENNReal.ofReal (β / 2)) →
                              (∃ aStar, 15 / 16 ≤ DPTheory.Paper15.dot (net aStar) v ^ 2) ∧
                                (P0_data.bind
                                        (DPTheory.Paper15.quarterNetDetectMech net
                                          (DPTheory.Paper15.truncB θ) θ ε))
                                      {true} ≤
                                    ENNReal.ofReal β ∧
                                  (P1_data.bind
                                        (DPTheory.Paper15.quarterNetDetectMech net
                                          (DPTheory.Paper15.truncB θ) θ ε))
                                      {false} ≤
                                    ENNReal.ofReal β
```

### `DPTheory.Paper15.thm_3b_binary_testing_kl_lb` (`theorem`, L14228)

```lean
theorem DPTheory.Paper15.thm_3b_binary_testing_kl_lb :
∀ {n : ℕ} {θ ε β : ℝ},
  0 < θ →
    0 < ε →
      0 < β →
        β < 1 / 3 →
          ∀ (μ₀ μ₁ : MeasureTheory.Measure Bool) [MeasureTheory.IsProbabilityMeasure μ₀]
            [MeasureTheory.IsProbabilityMeasure μ₁],
            μ₀ {true} ≤ ENNReal.ofReal β →
              μ₁ {false} ≤ ENNReal.ofReal β →
                InformationTheory.klDiv μ₀ μ₁ ≤
                    ENNReal.ofReal (min (↑n * θ ^ 2 / 4) (↑n * θ * ε / 2)) →
                  InformationTheory.klDiv μ₁ μ₀ ≤
                      ENNReal.ofReal (min (↑n * θ ^ 2 / 4) (↑n * θ * ε / 2)) →
                    ENNReal.ofReal (2 / 3 * Real.log (1 / (3 * β))) ≤
                        InformationTheory.klDiv μ₀ μ₁ + InformationTheory.klDiv μ₁ μ₀ ∧
                      4 / 3 * Real.log (1 / (3 * β)) / θ ^ 2 ≤ ↑n ∧
                        2 / 3 * Real.log (1 / (3 * β)) / (θ * ε) ≤ ↑n
```

### `DPTheory.Paper15.klFun_perspective_le` (`theorem`, L14457)

```lean
theorem DPTheory.Paper15.klFun_perspective_le :
∀ {a b t : ℝ},
  0 ≤ a → 0 < b → 0 < t → a * Real.log t + b - b * t ≤ b * InformationTheory.klFun (a / b)
```

### `DPTheory.Paper15.bool_forward_kl_uniform_lb` (`theorem`, L14477)

```lean
theorem DPTheory.Paper15.bool_forward_kl_uniform_lb :
∀ {β : ℝ},
  0 < β →
    β < 1 / 3 →
      ∀ (μ₀ μ₁ : MeasureTheory.Measure Bool) [MeasureTheory.IsProbabilityMeasure μ₀]
        [MeasureTheory.IsProbabilityMeasure μ₁],
        μ₀ {true} ≤ ENNReal.ofReal β →
          μ₁ {false} ≤ ENNReal.ofReal β →
            ENNReal.ofReal (1 / 6 * Real.log (1 / β)) ≤ InformationTheory.klDiv μ₀ μ₁
```

### `DPTheory.Paper15.bool_klDiv_bind_le_coupling_pureDP` (`theorem`, L14663)

```lean
theorem DPTheory.Paper15.bool_klDiv_bind_le_coupling_pureDP :
∀ {n d : ℕ} {ε : ℝ},
  0 ≤ ε →
    ∀ {M : (Fin n → Fin d → ℝ) → MeasureTheory.Measure Bool},
      DPTheory.ProbPureDP M DPTheory.HammingAdj ε →
        Measurable M →
          ∀ (coup : MeasureTheory.Measure ((Fin n → Fin d → ℝ) × (Fin n → Fin d → ℝ)))
            [MeasureTheory.IsProbabilityMeasure coup],
            InformationTheory.klDiv ((MeasureTheory.Measure.map Prod.fst coup).bind M)
                ((MeasureTheory.Measure.map Prod.snd coup).bind M) ≤
              ENNReal.ofReal ε *
                ∫⁻ (p : (Fin n → Fin d → ℝ) × (Fin n → Fin d → ℝ)),
                  ↑(DPTheory.HammingDist p.1 p.2) ∂coup
```

### `DPTheory.Paper15.thm_3b_binary_testing_forward_kl_lb` (`theorem`, L14902)

```lean
theorem DPTheory.Paper15.thm_3b_binary_testing_forward_kl_lb :
∀ {n d : ℕ} {θ ε β : ℝ},
  0 < θ →
    0 < ε →
      0 < β →
        β < 1 / 3 →
          ∀ {M : (Fin n → Fin d → ℝ) → MeasureTheory.Measure Bool},
            DPTheory.ProbPureDP M DPTheory.HammingAdj ε →
              Measurable M →
                ∀ (coup : MeasureTheory.Measure ((Fin n → Fin d → ℝ) × (Fin n → Fin d → ℝ)))
                  [MeasureTheory.IsProbabilityMeasure coup],
                  ((MeasureTheory.Measure.map Prod.fst coup).bind M) {true} ≤ ENNReal.ofReal β →
                    ((MeasureTheory.Measure.map Prod.snd coup).bind M) {false} ≤ ENNReal.ofReal β →
                      ∫⁻ (p : (Fin n → Fin d → ℝ) × (Fin n → Fin d → ℝ)),
                            ↑(DPTheory.HammingDist p.1 p.2) ∂coup ≤
                          ENNReal.ofReal (↑n * θ / 2) →
                        InformationTheory.klDiv ((MeasureTheory.Measure.map Prod.fst coup).bind M)
                              ((MeasureTheory.Measure.map Prod.snd coup).bind M) ≤
                            ENNReal.ofReal (↑n * θ ^ 2 / 4) →
                          ENNReal.ofReal (1 / 6 * Real.log (1 / β)) ≤
                              InformationTheory.klDiv
                                ((MeasureTheory.Measure.map Prod.fst coup).bind M)
                                ((MeasureTheory.Measure.map Prod.snd coup).bind M) ∧
                            1 / 3 * Real.log (1 / β) / (θ * ε) ≤ ↑n ∧
                              2 / 3 * Real.log (1 / β) / θ ^ 2 ≤ ↑n
```

### `DPTheory.Paper15.tournament_ortho_decomp` (`theorem`, L14966)

```lean
theorem DPTheory.Paper15.tournament_ortho_decomp :
∀ {d : ℕ} {u w : Fin d → ℝ},
  DPTheory.Paper15.IsUnitVec u →
    DPTheory.Paper15.IsUnitVec w →
      0 ≤ DPTheory.Paper15.dot u w →
        0 < DPTheory.Paper15.sinAngle u w →
          DPTheory.Paper15.IsUnitVec (DPTheory.Paper15.tournamentOrthoA u w) ∧
            DPTheory.Paper15.IsUnitVec (DPTheory.Paper15.tournamentOrthoB u w) ∧
              DPTheory.Paper15.dot (DPTheory.Paper15.tournamentOrthoA u w)
                    (DPTheory.Paper15.tournamentOrthoB u w) =
                  0 ∧
                DPTheory.Paper15.l2Norm (u - w) * DPTheory.Paper15.l2Norm (u + w) =
                    2 * DPTheory.Paper15.sinAngle u w ∧
                  (∀ (x : Fin d → ℝ),
                      DPTheory.Paper15.tournamentStat u w x =
                        DPTheory.Paper15.dot (DPTheory.Paper15.tournamentOrthoA u w) x *
                          DPTheory.Paper15.dot (DPTheory.Paper15.tournamentOrthoB u w) x) ∧
                    ∀ (v : Fin d → ℝ) (θ : ℝ),
                      (1 + θ * DPTheory.Paper15.dot u v ^ 2 -
                            (1 + θ * DPTheory.Paper15.dot w v ^ 2)) /
                          (2 * DPTheory.Paper15.sinAngle u w) =
                        θ * (DPTheory.Paper15.sinSqAngle w v - DPTheory.Paper15.sinSqAngle u v) /
                          (2 * DPTheory.Paper15.sinAngle u w)
```

### `DPTheory.Paper15.tournament_eligible_nonempty` (`theorem`, L15055)

```lean
theorem DPTheory.Paper15.tournament_eligible_nonempty :
∀ {d : ℕ},
  2 ≤ d →
    ∀ {α : ℝ},
      0 < α →
        α < 1 / 4 →
          ∀ {u w0 w1 : Fin d → ℝ},
            DPTheory.Paper15.IsUnitVec u →
              DPTheory.Paper15.IsUnitVec w0 →
                DPTheory.Paper15.IsUnitVec w1 →
                  (DPTheory.Paper15.sinAngle w0 fun j => if ↑j = 0 then 1 else 0) ≤ α / 8 →
                    (DPTheory.Paper15.sinAngle w1 fun j => if ↑j = 1 then 1 else 0) ≤ α / 8 →
                      α / 2 ≤ DPTheory.Paper15.sinAngle u w0 ∨
                        α / 2 ≤ DPTheory.Paper15.sinAngle u w1
```

### `DPTheory.Paper15.tournamentScore_sensitivity` (`theorem`, L15133)

```lean
theorem DPTheory.Paper15.tournamentScore_sensitivity :
∀ {n d N : ℕ},
  0 < n →
    ∀ {B : ℝ},
      0 ≤ B →
        ∀ (net : Fin N → Fin d → ℝ) (elig : Fin N → Finset (Fin N))
          (helig : ∀ (a : Fin N), (elig a).Nonempty) {X X' : Fin n → Fin d → ℝ},
          DPTheory.HammingAdj X X' →
            ∀ (a : Fin N),
              |DPTheory.Paper15.tournamentScore B net elig helig X a -
                    DPTheory.Paper15.tournamentScore B net elig helig X' a| ≤
                2 * B / ↑n
```

### `DPTheory.Paper15.thm_3b_tournament_probPureDP` (`theorem`, L15195)

```lean
theorem DPTheory.Paper15.thm_3b_tournament_probPureDP :
∀ {n d N : ℕ} [inst : NeZero N],
  0 < n →
    ∀ {B ε : ℝ},
      0 < B →
        0 ≤ ε →
          ∀ (net : Fin N → Fin d → ℝ) (elig : Fin N → Finset (Fin N))
            (helig : ∀ (a : Fin N), (elig a).Nonempty),
            DPTheory.ProbPureDP
              (fun X =>
                (DPTheory.expMechPMF (DPTheory.Paper15.tournamentScore B net elig helig)
                    (2 * B / ↑n) ε X).toMeasure)
              DPTheory.HammingAdj ε
```

### `DPTheory.Paper15.thm_3b_tournament_separation_and_utility` (`theorem`, L15209)

```lean
theorem DPTheory.Paper15.thm_3b_tournament_separation_and_utility :
∀ {n d N : ℕ} [inst : NeZero N],
  0 < n →
    ∀ {B ε θ α : ℝ},
      0 < B →
        0 ≤ ε →
          0 < θ →
            0 < α →
              ∀ {v : Fin d → ℝ},
                DPTheory.Paper15.IsUnitVec v →
                  ∀ (net : Fin N → Fin d → ℝ),
                    (∀ (a : Fin N), DPTheory.Paper15.IsUnitVec (net a)) →
                      ∀ (elig : Fin N → Finset (Fin N)) (helig : ∀ (a : Fin N), (elig a).Nonempty),
                        (∀ (a b : Fin N),
                            b ∈ elig a ↔ α / 2 ≤ DPTheory.Paper15.sinAngle (net a) (net b)) →
                          ∀ (X : Fin n → Fin d → ℝ) (aStar : Fin N),
                            DPTheory.Paper15.sinAngle (net aStar) v ≤ α / 8 →
                              (∀ (a b : Fin N),
                                  b ∈ elig a →
                                    |DPTheory.Paper15.tournamentPairAvg B (net a) (net b) X -
                                          θ *
                                              (DPTheory.Paper15.sinSqAngle (net b) v -
                                                DPTheory.Paper15.sinSqAngle (net a) v) /
                                            (2 * DPTheory.Paper15.sinAngle (net a) (net b))| ≤
                                      θ * α / 16) →
                                1 / 16 * θ * α ≤
                                    DPTheory.Paper15.tournamentScore B net elig helig X aStar ∧
                                  (∀ (a : Fin N),
                                      α < DPTheory.Paper15.sinAngle (net a) v →
                                        DPTheory.Paper15.tournamentScore B net elig helig X a ≤
                                          -(3 / 8) * θ * α) ∧
                                    (DPTheory.expMechPMF
                                            (DPTheory.Paper15.tournamentScore B net elig helig)
                                            (2 * B / ↑n) ε X).toMeasure
                                        {a | α < DPTheory.Paper15.sinAngle (net a) v} ≤
                                      ENNReal.ofReal
                                        (↑N *
                                          Real.exp (-(ε * (7 / 16 * θ * α) / (2 * (2 * B / ↑n)))))
```

### `DPTheory.Paper15.thm_3b_tournament_clipping_bias_integral` (`theorem`, L15331)

```lean
theorem DPTheory.Paper15.thm_3b_tournament_clipping_bias_integral :
∀ {θ α : ℝ},
  0 < θ →
    0 < α →
      have B := 2 * (1 + θ) * Real.log (256 * (1 + θ) / (θ * α));
      ∫ (t : ℝ) in Set.Ioi B, 4 * Real.exp (-t / (2 * (1 + θ))) = θ * α / 32
```

### `DPTheory.Paper15.thm_3b_tournament_utility_prob_bound` (`theorem`, L15353)

```lean
theorem DPTheory.Paper15.thm_3b_tournament_utility_prob_bound :
∀ {n d N : ℕ} [inst : NeZero N],
  0 < n →
    ∀ {B ε θ α β : ℝ},
      0 < B →
        0 < ε →
          0 < θ →
            0 < α →
              0 < β →
                ∀ {v : Fin d → ℝ},
                  DPTheory.Paper15.IsUnitVec v →
                    ∀ (net : Fin N → Fin d → ℝ),
                      (∀ (a : Fin N), DPTheory.Paper15.IsUnitVec (net a)) →
                        ∀ (elig : Fin N → Finset (Fin N))
                          (helig : ∀ (a : Fin N), (elig a).Nonempty),
                          (∀ (a b : Fin N),
                              b ∈ elig a ↔ α / 2 ≤ DPTheory.Paper15.sinAngle (net a) (net b)) →
                            ∀ (aStar : Fin N),
                              DPTheory.Paper15.sinAngle (net aStar) v ≤ α / 8 →
                                64 * B / (7 * θ * α * ε) * Real.log (2 * ↑N / β) ≤ ↑n →
                                  ∀ (P_data : MeasureTheory.Measure (Fin n → Fin d → ℝ))
                                    [MeasureTheory.IsProbabilityMeasure P_data],
                                    P_data
                                          {X |
                                            ¬∀ (a b : Fin N),
                                                b ∈ elig a →
                                                  |DPTheory.Paper15.tournamentPairAvg B (net a)
                                                          (net b) X -
                                                        θ *
                                                            (DPTheory.Paper15.sinSqAngle (net b) v -
                                                              DPTheory.Paper15.sinSqAngle (net a)
                                                                v) /
                                                          (2 *
                                                            DPTheory.Paper15.sinAngle (net a)
                                                              (net b))| ≤
                                                    θ * α / 16} ≤
                                        ENNReal.ofReal (β / 2) →
                                      have mech := fun X =>
                                        (DPTheory.expMechPMF
                                            (DPTheory.Paper15.tournamentScore B net elig helig)
                                            (2 * B / ↑n) ε X).toMeasure;
                                      (P_data.bind mech)
                                          {a | α < DPTheory.Paper15.sinAngle (net a) v} ≤
                                        ENNReal.ofReal β
```

### `DPTheory.Paper15.hypergeom_falling_factorial_le_poisson` (`theorem`, L15641)

```lean
theorem DPTheory.Paper15.hypergeom_falling_factorial_le_poisson :
∀ {d s j : ℕ},
  1 ≤ d →
    s ≤ d →
      j ≤ s →
        ↑(DPTheory.Paper15.fallingFact s j) ^ 2 / ↑(DPTheory.Paper15.fallingFact d j) ≤
          (↑s ^ 2 / ↑d) ^ j
```

### `DPTheory.Paper15.stirling_binomial_moment_bound` (`theorem`, L15682)

```lean
theorem DPTheory.Paper15.stirling_binomial_moment_bound :
∀ (m : ℕ) (lam : ℝ),
  ∑ j ∈ Finset.range (m + 1), ↑(m.choose j) * ↑m ^ (m - j) * lam ^ j = (lam + ↑m) ^ m
```

### `DPTheory.Paper15.factorial_ge_div_exp_pow` (`theorem`, L15690)

```lean
theorem DPTheory.Paper15.factorial_ge_div_exp_pow :
∀ (m : ℕ), ↑m ^ m / Real.exp ↑m ≤ ↑m.factorial
```

### `DPTheory.Paper15.risingFact_le_add_pow` (`theorem`, L15698)

```lean
theorem DPTheory.Paper15.risingFact_le_add_pow :
∀ {a : ℝ}, 0 ≤ a → ∀ (m : ℕ), DPTheory.Paper15.risingFact a m ≤ (a + ↑m) ^ m
```

### `DPTheory.Paper15.thm_3c_low_degree_term_and_sum_bound` (`theorem`, L15716)

```lean
theorem DPTheory.Paper15.thm_3c_low_degree_term_and_sum_bound :
∀ {n s d D : ℕ} {θ : ℝ},
  1 ≤ n →
    1 ≤ s →
      1 ≤ d →
        2 ≤ D →
          0 < θ →
            have r := 2 * Real.exp 1 * ↑n * θ ^ 2 * ↑D ^ 2 / min (↑s ^ 2) ↑d;
            have term := fun m =>
              DPTheory.Paper15.risingFact (↑n / 2) m / ↑m.factorial * (2 * ↑m) ^ m * θ ^ (2 * m) *
                  (↑s ^ 2)⁻¹ ^ m *
                (↑s ^ 2 / ↑d + ↑m) ^ m;
            (∀ (m : ℕ), 1 ≤ m → m ≤ D / 2 → term m ≤ r ^ m) ∧
              (r < 1 → ∑ m ∈ Finset.Icc 1 (D / 2), term m ≤ r / (1 - r))
```

### `DPTheory.Paper15.thm_3c_low_degree_cauchy_schwarz_test` (`theorem`, L15836)

```lean
theorem DPTheory.Paper15.thm_3c_low_degree_cauchy_schwarz_test :
∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] (P₀ : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure P₀] (f L : Ω → ℝ) (E1_f : ℝ),
  MeasureTheory.Integrable f P₀ →
    MeasureTheory.Integrable L P₀ →
      MeasureTheory.Integrable (fun ω => f ω ^ 2) P₀ →
        MeasureTheory.Integrable (fun ω => L ω ^ 2) P₀ →
          MeasureTheory.Integrable (fun ω => f ω * L ω) P₀ →
            ∫ (ω : Ω), L ω - 1 ∂P₀ = 0 →
              E1_f - ∫ (ω : Ω), f ω ∂P₀ = ∫ (ω : Ω), f ω * (L ω - 1) ∂P₀ →
                |E1_f - ∫ (ω : Ω), f ω ∂P₀| ≤
                  √(∫ (ω : Ω), (f ω - ∫ (ω' : Ω), f ω' ∂P₀) ^ 2 ∂P₀) *
                    √(∫ (ω : Ω), (L ω - 1) ^ 2 ∂P₀)
```

### `DPTheory.Paper15.rfCoeff_zero` (`theorem`, L15925)

```lean
theorem DPTheory.Paper15.rfCoeff_zero :
∀ (a : ℝ), DPTheory.Paper15.rfCoeff a 0 = 1
```

### `DPTheory.Paper15.rfCoeff_succ_mul` (`theorem`, L15928)

```lean
theorem DPTheory.Paper15.rfCoeff_succ_mul :
∀ (a : ℝ) (k : ℕ),
  ↑(k + 1) * DPTheory.Paper15.rfCoeff a (k + 1) = (a + ↑k) * DPTheory.Paper15.rfCoeff a k
```

### `DPTheory.Paper15.risingFact_chu_vandermonde` (`theorem`, L15936)

```lean
theorem DPTheory.Paper15.risingFact_chu_vandermonde :
∀ (a b : ℝ) (m : ℕ),
  ∑ k ∈ Finset.range (m + 1), DPTheory.Paper15.rfCoeff a k * DPTheory.Paper15.rfCoeff b (m - k) =
    DPTheory.Paper15.rfCoeff (a + b) m
```

### `DPTheory.Paper15.tensorCoeffSum_eq` (`theorem`, L15989)

```lean
theorem DPTheory.Paper15.tensorCoeffSum_eq :
∀ (n m : ℕ),
  DPTheory.Paper15.tensorCoeffSum n m = DPTheory.Paper15.risingFact (↑n / 2) m / ↑m.factorial
```

### `DPTheory.Paper15.stirling2_eq_zero_of_lt` (`theorem`, L16080)

```lean
theorem DPTheory.Paper15.stirling2_eq_zero_of_lt :
∀ {m j : ℕ}, m < j → DPTheory.Paper15.stirling2 m j = 0
```

### `DPTheory.Paper15.fallingFact_succ` (`theorem`, L16092)

```lean
theorem DPTheory.Paper15.fallingFact_succ :
∀ (x j : ℕ), DPTheory.Paper15.fallingFact x (j + 1) = DPTheory.Paper15.fallingFact x j * (x - j)
```

### `DPTheory.Paper15.fallingFact_eq_zero_of_lt` (`theorem`, L16095)

```lean
theorem DPTheory.Paper15.fallingFact_eq_zero_of_lt :
∀ {x j : ℕ}, x < j → DPTheory.Paper15.fallingFact x j = 0
```

### `DPTheory.Paper15.fallingFact_mul_x` (`theorem`, L16099)

```lean
theorem DPTheory.Paper15.fallingFact_mul_x :
∀ (x j : ℕ),
  DPTheory.Paper15.fallingFact x j * x =
    DPTheory.Paper15.fallingFact x (j + 1) + j * DPTheory.Paper15.fallingFact x j
```

### `DPTheory.Paper15.stirling2_fallingFact_expansion` (`theorem`, L16109)

```lean
theorem DPTheory.Paper15.stirling2_fallingFact_expansion :
∀ (x m : ℕ),
  x ^ m =
    ∑ j ∈ Finset.range (m + 1), DPTheory.Paper15.stirling2 m j * DPTheory.Paper15.fallingFact x j
```

### `DPTheory.Paper15.stirling2_le_choose_mul_pow` (`theorem`, L16139)

```lean
theorem DPTheory.Paper15.stirling2_le_choose_mul_pow :
∀ (m j : ℕ), DPTheory.Paper15.stirling2 m j ≤ m.choose j * j ^ (m - j)
```

### `DPTheory.Paper15.stirling2_le_choose_mul_m_pow` (`theorem`, L16183)

```lean
theorem DPTheory.Paper15.stirling2_le_choose_mul_m_pow :
∀ (m j : ℕ), DPTheory.Paper15.stirling2 m j ≤ m.choose j * m ^ (m - j)
```

### `DPTheory.Paper15.fallingFact_eq_descFactorial` (`theorem`, L16190)

```lean
theorem DPTheory.Paper15.fallingFact_eq_descFactorial :
∀ (n j : ℕ), DPTheory.Paper15.fallingFact n j = n.descFactorial j
```

### `DPTheory.Paper15.hypergeom_overlap_fallingFact_moment` (`theorem`, L16196)

```lean
theorem DPTheory.Paper15.hypergeom_overlap_fallingFact_moment :
∀ {d s j : ℕ},
  1 ≤ d →
    s ≤ d →
      have Supp := Finset.powersetCard s Finset.univ;
      (↑(d.choose s) ^ 2)⁻¹ *
          ∑ S ∈ Supp, ∑ S' ∈ Supp, ↑(DPTheory.Paper15.fallingFact (S ∩ S').card j) =
        if j ≤ s then ↑(DPTheory.Paper15.fallingFact s j) ^ 2 / ↑(DPTheory.Paper15.fallingFact d j)
        else 0
```

### `DPTheory.Paper15.hypergeom_overlap_moment_le` (`theorem`, L16338)

```lean
theorem DPTheory.Paper15.hypergeom_overlap_moment_le :
∀ {d s m : ℕ},
  1 ≤ d →
    s ≤ d →
      have Supp := Finset.powersetCard s Finset.univ;
      (↑(d.choose s) ^ 2)⁻¹ * ∑ S ∈ Supp, ∑ S' ∈ Supp, ↑(S ∩ S').card ^ m ≤ (↑s ^ 2 / ↑d + ↑m) ^ m
```

### `DPTheory.Paper15.oddDoubleFact_le_pow` (`theorem`, L16394)

```lean
theorem DPTheory.Paper15.oddDoubleFact_le_pow :
∀ (m : ℕ), DPTheory.Paper15.oddDoubleFact m ≤ (2 * m) ^ m
```

### `DPTheory.Paper15.rademacher_subset_even_moment_le` (`theorem`, L16401)

```lean
theorem DPTheory.Paper15.rademacher_subset_even_moment_le :
∀ {d : ℕ} (U : Finset (Fin d)) (m : ℕ),
  (2 ^ d)⁻¹ * ∑ τ, (∑ j ∈ U, DPTheory.Paper15.rademacherSign (τ j)) ^ (2 * m) ≤
    ↑(DPTheory.Paper15.oddDoubleFact m) * ↑U.card ^ m
```

### `DPTheory.Paper15.sparseRademacherOverlapMoment_le` (`theorem`, L16637)

```lean
theorem DPTheory.Paper15.sparseRademacherOverlapMoment_le :
∀ {d s m : ℕ},
  1 ≤ s →
    s ≤ d →
      DPTheory.Paper15.sparseRademacherOverlapMoment d s m ≤
        (2 * ↑m) ^ m * (↑s ^ 2)⁻¹ ^ m * (↑s ^ 2 / ↑d + ↑m) ^ m
```

### `DPTheory.Paper15.thm_3c_low_degree_connected_test` (`theorem`, L16733)

```lean
theorem DPTheory.Paper15.thm_3c_low_degree_connected_test :
∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] {n s d D : ℕ} {θ : ℝ},
  1 ≤ n →
    1 ≤ s →
      s ≤ d →
        2 ≤ D →
          0 < θ →
            ∀ (P₀ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P₀] (L_D : Ω → ℝ),
              MeasureTheory.Integrable L_D P₀ →
                MeasureTheory.Integrable (fun ω => L_D ω ^ 2) P₀ →
                  ∫ (ω : Ω), L_D ω - 1 ∂P₀ = 0 →
                    ∫ (ω : Ω), (L_D ω - 1) ^ 2 ∂P₀ =
                        ∑ m ∈ Finset.Icc 1 (D / 2),
                          DPTheory.Paper15.tensorCoeffSum n m * θ ^ (2 * m) *
                            DPTheory.Paper15.sparseRademacherOverlapMoment d s m →
                      2 * Real.exp 1 * ↑n * θ ^ 2 * ↑D ^ 2 / min (↑s ^ 2) ↑d < 1 →
                        have r := 2 * Real.exp 1 * ↑n * θ ^ 2 * ↑D ^ 2 / min (↑s ^ 2) ↑d;
                        ∫ (ω : Ω), (L_D ω - 1) ^ 2 ∂P₀ ≤ r / (1 - r) ∧
                          ∀ (f : Ω → ℝ) (E1_f : ℝ),
                            MeasureTheory.Integrable f P₀ →
                              MeasureTheory.Integrable (fun ω => f ω ^ 2) P₀ →
                                MeasureTheory.Integrable (fun ω => f ω * L_D ω) P₀ →
                                  E1_f - ∫ (ω : Ω), f ω ∂P₀ = ∫ (ω : Ω), f ω * (L_D ω - 1) ∂P₀ →
                                    |E1_f - ∫ (ω : Ω), f ω ∂P₀| ≤
                                      √(∫ (ω : Ω), (f ω - ∫ (ω' : Ω), f ω' ∂P₀) ^ 2 ∂P₀) *
                                        √(r / (1 - r))
```

### `DPTheory.Paper15.thm_3c_low_degree_asymptotic_vanishing` (`theorem`, L16787)

```lean
theorem DPTheory.Paper15.thm_3c_low_degree_asymptotic_vanishing :
∀ (r : ℕ → ℝ),
  Filter.Tendsto r Filter.atTop (nhds 0) →
    (∀ᶠ (k : ℕ) in Filter.atTop, r k < 1) ∧
      Filter.Tendsto (fun k => √(r k / (1 - r k))) Filter.atTop (nhds 0)
```

### `DPTheory.Paper15.isProbabilityMeasure_sparseRademacherMixtureMeasure` (`theorem`, L16876)

```lean
theorem DPTheory.Paper15.isProbabilityMeasure_sparseRademacherMixtureMeasure :
∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] {d s : ℕ},
  s ≤ d →
    ∀ (P_v : (Fin d → ℝ) → MeasureTheory.Measure Ω)
      [∀ (v : Fin d → ℝ), MeasureTheory.IsProbabilityMeasure (P_v v)],
      MeasureTheory.IsProbabilityMeasure (DPTheory.Paper15.sparseRademacherMixtureMeasure s P_v)
```

### `DPTheory.Paper15.integral_sparseRademacherMixtureMeasure` (`theorem`, L16900)

```lean
theorem DPTheory.Paper15.integral_sparseRademacherMixtureMeasure :
∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] {d s : ℕ},
  s ≤ d →
    ∀ (P_v : (Fin d → ℝ) → MeasureTheory.Measure Ω) (f : Ω → ℝ),
      (∀ S ∈ Finset.powersetCard s Finset.univ,
          ∀ (τ : Fin d → Bool),
            MeasureTheory.Integrable f (P_v (DPTheory.Paper15.sparseRademacherVec s S τ))) →
        MeasureTheory.Integrable f (DPTheory.Paper15.sparseRademacherMixtureMeasure s P_v) ∧
          ∫ (ω : Ω), f ω ∂DPTheory.Paper15.sparseRademacherMixtureMeasure s P_v =
            (↑(d.choose s) * 2 ^ d)⁻¹ *
              ∑ S ∈ Finset.powersetCard s Finset.univ,
                ∑ τ, ∫ (ω : Ω), f ω ∂P_v (DPTheory.Paper15.sparseRademacherVec s S τ)
```

### `DPTheory.Paper15.low_degree_projection_exact` (`theorem`, L16952)

```lean
theorem DPTheory.Paper15.low_degree_projection_exact :
∀ {Ω : Type u_1} {ι : Type u_2} [inst : MeasurableSpace Ω] [inst_1 : Fintype ι]
  [inst_2 : DecidableEq ι] {n s d D : ℕ} {θ : ℝ},
  s ≤ d →
    ∀ (P₀ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P₀]
      (P_v : (Fin d → ℝ) → MeasureTheory.Measure Ω)
      [∀ (v : Fin d → ℝ), MeasureTheory.IsProbabilityMeasure (P_v v)] (deg : ι → ℕ) (zeroIdx : ι)
      (φ : ι → Ω → ℝ),
      (∀ (α : ι), deg α = 0 ↔ α = zeroIdx) →
        (∀ (ω : Ω), φ zeroIdx ω = 1) →
          (∀ (α : ι), deg α ≤ D → MeasureTheory.Integrable (φ α) P₀) →
            (∀ (α β : ι),
                deg α ≤ D → deg β ≤ D → MeasureTheory.Integrable (fun ω => φ α ω * φ β ω) P₀) →
              (∀ (α β : ι),
                  deg α ≤ D → deg β ≤ D → ∫ (ω : Ω), φ α ω * φ β ω ∂P₀ = if α = β then 1 else 0) →
                (∀ (α : ι),
                    deg α ≤ D →
                      ∀ S ∈ Finset.powersetCard s Finset.univ,
                        ∀ (τ : Fin d → Bool),
                          MeasureTheory.Integrable (φ α)
                            (P_v (DPTheory.Paper15.sparseRademacherVec s S τ))) →
                  (∀ (α : ι),
                      deg α ≤ D →
                        Odd (deg α) →
                          ∀ S ∈ Finset.powersetCard s Finset.univ,
                            ∀ (τ : Fin d → Bool),
                              ∫ (ω : Ω), φ α ω ∂P_v (DPTheory.Paper15.sparseRademacherVec s S τ) =
                                0) →
                    (∀ (m : ℕ),
                        1 ≤ m →
                          m ≤ D / 2 →
                            ∀ S ∈ Finset.powersetCard s Finset.univ,
                              ∀ S' ∈ Finset.powersetCard s Finset.univ,
                                ∀ (τ τ' : Fin d → Bool),
                                  ∑ α with deg α = 2 * m,
                                      (∫ (ω : Ω),
                                          φ α ω ∂P_v (DPTheory.Paper15.sparseRademacherVec s S τ)) *
                                        ∫ (ω : Ω),
                                          φ α
                                            ω ∂P_v (DPTheory.Paper15.sparseRademacherVec s S' τ') =
                                    DPTheory.Paper15.tensorCoeffSum n m * θ ^ (2 * m) *
                                      DPTheory.Paper15.dot
                                          (DPTheory.Paper15.sparseRademacherVec s S τ)
                                          (DPTheory.Paper15.sparseRademacherVec s S' τ') ^
                                        (2 * m)) →
                      have P₁ := DPTheory.Paper15.sparseRademacherMixtureMeasure s P_v;
                      have L_D := DPTheory.Paper15.lowDegProj deg D φ P₁;
                      MeasureTheory.Integrable L_D P₀ ∧
                        MeasureTheory.Integrable (fun ω => L_D ω ^ 2) P₀ ∧
                          ∫ (ω : Ω), L_D ω - 1 ∂P₀ = 0 ∧
                            ∫ (ω : Ω), (L_D ω - 1) ^ 2 ∂P₀ =
                                ∑ m ∈ Finset.Icc 1 (D / 2),
                                  DPTheory.Paper15.tensorCoeffSum n m * θ ^ (2 * m) *
                                    DPTheory.Paper15.sparseRademacherOverlapMoment d s m ∧
                              ∀ (f : Ω → ℝ),
                                DPTheory.Paper15.IsDegLeDTest deg D φ f →
                                  MeasureTheory.Integrable f P₀ ∧
                                    MeasureTheory.Integrable (fun ω => f ω ^ 2) P₀ ∧
                                      MeasureTheory.Integrable (fun ω => f ω * L_D ω) P₀ ∧
                                        ∫ (ω : Ω), f ω ∂P₁ - ∫ (ω : Ω), f ω ∂P₀ =
                                          ∫ (ω : Ω), f ω * (L_D ω - 1) ∂P₀
```

### `DPTheory.Paper15.thm_3c_low_degree_polynomial_test_bound` (`theorem`, L17285)

```lean
theorem DPTheory.Paper15.thm_3c_low_degree_polynomial_test_bound :
∀ {Ω : Type u_1} {ι : Type u_2} [inst : MeasurableSpace Ω] [inst_1 : Fintype ι]
  [inst_2 : DecidableEq ι] {n s d D : ℕ} {θ : ℝ},
  1 ≤ n →
    1 ≤ s →
      s ≤ d →
        2 ≤ D →
          0 < θ →
            ∀ (P₀ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P₀]
              (P_v : (Fin d → ℝ) → MeasureTheory.Measure Ω)
              [∀ (v : Fin d → ℝ), MeasureTheory.IsProbabilityMeasure (P_v v)] (deg : ι → ℕ)
              (zeroIdx : ι) (φ : ι → Ω → ℝ),
              (∀ (α : ι), deg α = 0 ↔ α = zeroIdx) →
                (∀ (ω : Ω), φ zeroIdx ω = 1) →
                  (∀ (α : ι), deg α ≤ D → MeasureTheory.Integrable (φ α) P₀) →
                    (∀ (α β : ι),
                        deg α ≤ D →
                          deg β ≤ D → MeasureTheory.Integrable (fun ω => φ α ω * φ β ω) P₀) →
                      (∀ (α β : ι),
                          deg α ≤ D →
                            deg β ≤ D → ∫ (ω : Ω), φ α ω * φ β ω ∂P₀ = if α = β then 1 else 0) →
                        (∀ (α : ι),
                            deg α ≤ D →
                              ∀ S ∈ Finset.powersetCard s Finset.univ,
                                ∀ (τ : Fin d → Bool),
                                  MeasureTheory.Integrable (φ α)
                                    (P_v (DPTheory.Paper15.sparseRademacherVec s S τ))) →
                          (∀ (α : ι),
                              deg α ≤ D →
                                Odd (deg α) →
                                  ∀ S ∈ Finset.powersetCard s Finset.univ,
                                    ∀ (τ : Fin d → Bool),
                                      ∫ (ω : Ω),
                                          φ α ω ∂P_v (DPTheory.Paper15.sparseRademacherVec s S τ) =
                                        0) →
                            (∀ (m : ℕ),
                                1 ≤ m →
                                  m ≤ D / 2 →
                                    ∀ S ∈ Finset.powersetCard s Finset.univ,
                                      ∀ S' ∈ Finset.powersetCard s Finset.univ,
                                        ∀ (τ τ' : Fin d → Bool),
                                          ∑ α with deg α = 2 * m,
                                              (∫ (ω : Ω),
                                                  φ α
                                                    ω ∂P_v
                                                    (DPTheory.Paper15.sparseRademacherVec s S τ)) *
                                                ∫ (ω : Ω),
                                                  φ α
                                                    ω ∂P_v
                                                    (DPTheory.Paper15.sparseRademacherVec s S' τ') =
                                            DPTheory.Paper15.tensorCoeffSum n m * θ ^ (2 * m) *
                                              DPTheory.Paper15.dot
                                                  (DPTheory.Paper15.sparseRademacherVec s S τ)
                                                  (DPTheory.Paper15.sparseRademacherVec s S' τ') ^
                                                (2 * m)) →
                              2 * Real.exp 1 * ↑n * θ ^ 2 * ↑D ^ 2 / min (↑s ^ 2) ↑d < 1 →
                                have P₁ := DPTheory.Paper15.sparseRademacherMixtureMeasure s P_v;
                                have L_D := DPTheory.Paper15.lowDegProj deg D φ P₁;
                                have r := 2 * Real.exp 1 * ↑n * θ ^ 2 * ↑D ^ 2 / min (↑s ^ 2) ↑d;
                                ∫ (ω : Ω), L_D ω - 1 ∂P₀ = 0 ∧
                                  ∫ (ω : Ω), (L_D ω - 1) ^ 2 ∂P₀ =
                                      ∑ m ∈ Finset.Icc 1 (D / 2),
                                        DPTheory.Paper15.tensorCoeffSum n m * θ ^ (2 * m) *
                                          DPTheory.Paper15.sparseRademacherOverlapMoment d s m ∧
                                    ∫ (ω : Ω), (L_D ω - 1) ^ 2 ∂P₀ ≤ r / (1 - r) ∧
                                      ∀ (f : Ω → ℝ),
                                        DPTheory.Paper15.IsDegLeDTest deg D φ f →
                                          ∫ (ω : Ω), f ω ∂P₁ - ∫ (ω : Ω), f ω ∂P₀ =
                                              ∫ (ω : Ω), f ω * (L_D ω - 1) ∂P₀ ∧
                                            |∫ (ω : Ω), f ω ∂P₁ - ∫ (ω : Ω), f ω ∂P₀| ≤
                                                √(∫ (ω : Ω), (f ω - ∫ (ω' : Ω), f ω' ∂P₀) ^ 2 ∂P₀) *
                                                  √(r / (1 - r)) ∧
                                              (0 < ∫ (ω : Ω), (f ω - ∫ (ω' : Ω), f ω' ∂P₀) ^ 2 ∂P₀ →
                                                |∫ (ω : Ω), f ω ∂P₁ - ∫ (ω : Ω), f ω ∂P₀| /
                                                    √(∫ (ω : Ω),
                                                        (f ω - ∫ (ω' : Ω), f ω' ∂P₀) ^ 2 ∂P₀) ≤
                                                  √(r / (1 - r)))
```

### `DPTheory.Paper15.thm_3c_low_degree_polynomial_test_vanishing` (`theorem`, L17366)

```lean
theorem DPTheory.Paper15.thm_3c_low_degree_polynomial_test_vanishing :
∀ (Ω : ℕ → Type u_1) [inst : (k : ℕ) → MeasurableSpace (Ω k)] (ι : ℕ → Type u_2)
  [inst_1 : (k : ℕ) → Fintype (ι k)] [inst_2 : (k : ℕ) → DecidableEq (ι k)] (n s d D : ℕ → ℕ)
  (θ : ℕ → ℝ),
  (∀ (k : ℕ), 1 ≤ n k) →
    (∀ (k : ℕ), 1 ≤ s k) →
      (∀ (k : ℕ), s k ≤ d k) →
        (∀ (k : ℕ), 2 ≤ D k) →
          (∀ (k : ℕ), 0 < θ k) →
            ∀ (P₀ : (k : ℕ) → MeasureTheory.Measure (Ω k))
              [∀ (k : ℕ), MeasureTheory.IsProbabilityMeasure (P₀ k)]
              (P_v : (k : ℕ) → (Fin (d k) → ℝ) → MeasureTheory.Measure (Ω k))
              [∀ (k : ℕ) (v : Fin (d k) → ℝ), MeasureTheory.IsProbabilityMeasure (P_v k v)]
              (deg : (k : ℕ) → ι k → ℕ) (zeroIdx : (k : ℕ) → ι k) (φ : (k : ℕ) → ι k → Ω k → ℝ),
              (∀ (k : ℕ) (α : ι k), deg k α = 0 ↔ α = zeroIdx k) →
                (∀ (k : ℕ) (ω : Ω k), φ k (zeroIdx k) ω = 1) →
                  (∀ (k : ℕ) (α : ι k), deg k α ≤ D k → MeasureTheory.Integrable (φ k α) (P₀ k)) →
                    (∀ (k : ℕ) (α β : ι k),
                        deg k α ≤ D k →
                          deg k β ≤ D k →
                            MeasureTheory.Integrable (fun ω => φ k α ω * φ k β ω) (P₀ k)) →
                      (∀ (k : ℕ) (α β : ι k),
                          deg k α ≤ D k →
                            deg k β ≤ D k →
                              ∫ (ω : Ω k), φ k α ω * φ k β ω ∂P₀ k = if α = β then 1 else 0) →
                        (∀ (k : ℕ) (α : ι k),
                            deg k α ≤ D k →
                              ∀ S ∈ Finset.powersetCard (s k) Finset.univ,
                                ∀ (τ : Fin (d k) → Bool),
                                  MeasureTheory.Integrable (φ k α)
                                    (P_v k (DPTheory.Paper15.sparseRademacherVec (s k) S τ))) →
                          (∀ (k : ℕ) (α : ι k),
                              deg k α ≤ D k →
                                Odd (deg k α) →
                                  ∀ S ∈ Finset.powersetCard (s k) Finset.univ,
                                    ∀ (τ : Fin (d k) → Bool),
                                      ∫ (ω : Ω k),
                                          φ k α
                                            ω ∂P_v k
                                            (DPTheory.Paper15.sparseRademacherVec (s k) S τ) =
                                        0) →
                            (∀ (k m : ℕ),
                                1 ≤ m →
                                  m ≤ D k / 2 →
                                    ∀ S ∈ Finset.powersetCard (s k) Finset.univ,
                                      ∀ S' ∈ Finset.powersetCard (s k) Finset.univ,
                                        ∀ (τ τ' : Fin (d k) → Bool),
                                          ∑ α with deg k α = 2 * m,
                                              (∫ (ω : Ω k),
                                                  φ k α
                                                    ω ∂P_v k
                                                    (DPTheory.Paper15.sparseRademacherVec (s k) S
                                                      τ)) *
                                                ∫ (ω : Ω k),
                                                  φ k α
                                                    ω ∂P_v k
                                                    (DPTheory.Paper15.sparseRademacherVec (s k) S'
                                                      τ') =
                                            DPTheory.Paper15.tensorCoeffSum (n k) m *
                                                θ k ^ (2 * m) *
                                              DPTheory.Paper15.dot
                                                  (DPTheory.Paper15.sparseRademacherVec (s k) S τ)
                                                  (DPTheory.Paper15.sparseRademacherVec (s k) S'
                                                    τ') ^
                                                (2 * m)) →
                              Filter.Tendsto
                                  (fun k =>
                                    2 * Real.exp 1 * ↑(n k) * θ k ^ 2 * ↑(D k) ^ 2 /
                                      min (↑(s k) ^ 2) ↑(d k))
                                  Filter.atTop (nhds 0) →
                                ∀ (f : (k : ℕ) → Ω k → ℝ),
                                  (∀ (k : ℕ),
                                      DPTheory.Paper15.IsDegLeDTest (deg k) (D k) (φ k) (f k)) →
                                    (∀ (k : ℕ),
                                        0 <
                                          ∫ (ω : Ω k),
                                            (f k ω - ∫ (ω' : Ω k), f k ω' ∂P₀ k) ^ 2 ∂P₀ k) →
                                      Filter.Tendsto
                                        (fun k =>
                                          |∫ (ω : Ω k),
                                                  f k
                                                    ω ∂DPTheory.Paper15.sparseRademacherMixtureMeasure
                                                    (s k) (P_v k) -
                                                ∫ (ω : Ω k), f k ω ∂P₀ k| /
                                            √(∫ (ω : Ω k),
                                                (f k ω - ∫ (ω' : Ω k), f k ω' ∂P₀ k) ^ 2 ∂P₀ k))
                                        Filter.atTop (nhds 0)
```

### `DPTheory.Paper15.thm_3c_low_degree_mvPolynomial_bound` (`theorem`, L17425)

```lean
theorem DPTheory.Paper15.thm_3c_low_degree_mvPolynomial_bound :
∀ {Ω : Type u_1} {ι : Type u_2} {σ : Type u_3} [inst : MeasurableSpace Ω] [inst_1 : Fintype ι]
  [inst_2 : DecidableEq ι] {n s d D : ℕ} {θ : ℝ},
  1 ≤ n →
    1 ≤ s →
      s ≤ d →
        2 ≤ D →
          0 < θ →
            ∀ (P₀ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P₀]
              (P_v : (Fin d → ℝ) → MeasureTheory.Measure Ω)
              [∀ (v : Fin d → ℝ), MeasureTheory.IsProbabilityMeasure (P_v v)] (deg : ι → ℕ)
              (zeroIdx : ι) (φ : ι → Ω → ℝ),
              (∀ (α : ι), deg α = 0 ↔ α = zeroIdx) →
                (∀ (ω : Ω), φ zeroIdx ω = 1) →
                  (∀ (α : ι), deg α ≤ D → MeasureTheory.Integrable (φ α) P₀) →
                    (∀ (α β : ι),
                        deg α ≤ D →
                          deg β ≤ D → MeasureTheory.Integrable (fun ω => φ α ω * φ β ω) P₀) →
                      (∀ (α β : ι),
                          deg α ≤ D →
                            deg β ≤ D → ∫ (ω : Ω), φ α ω * φ β ω ∂P₀ = if α = β then 1 else 0) →
                        (∀ (α : ι),
                            deg α ≤ D →
                              ∀ S ∈ Finset.powersetCard s Finset.univ,
                                ∀ (τ : Fin d → Bool),
                                  MeasureTheory.Integrable (φ α)
                                    (P_v (DPTheory.Paper15.sparseRademacherVec s S τ))) →
                          (∀ (α : ι),
                              deg α ≤ D →
                                Odd (deg α) →
                                  ∀ S ∈ Finset.powersetCard s Finset.univ,
                                    ∀ (τ : Fin d → Bool),
                                      ∫ (ω : Ω),
                                          φ α ω ∂P_v (DPTheory.Paper15.sparseRademacherVec s S τ) =
                                        0) →
                            (∀ (m : ℕ),
                                1 ≤ m →
                                  m ≤ D / 2 →
                                    ∀ S ∈ Finset.powersetCard s Finset.univ,
                                      ∀ S' ∈ Finset.powersetCard s Finset.univ,
                                        ∀ (τ τ' : Fin d → Bool),
                                          ∑ α with deg α = 2 * m,
                                              (∫ (ω : Ω),
                                                  φ α
                                                    ω ∂P_v
                                                    (DPTheory.Paper15.sparseRademacherVec s S τ)) *
                                                ∫ (ω : Ω),
                                                  φ α
                                                    ω ∂P_v
                                                    (DPTheory.Paper15.sparseRademacherVec s S' τ') =
                                            DPTheory.Paper15.tensorCoeffSum n m * θ ^ (2 * m) *
                                              DPTheory.Paper15.dot
                                                  (DPTheory.Paper15.sparseRademacherVec s S τ)
                                                  (DPTheory.Paper15.sparseRademacherVec s S' τ') ^
                                                (2 * m)) →
                              2 * Real.exp 1 * ↑n * θ ^ 2 * ↑D ^ 2 / min (↑s ^ 2) ↑d < 1 →
                                ∀ (coords : Ω → σ → ℝ),
                                  (∀ (p : MvPolynomial σ ℝ),
                                      p.totalDegree ≤ D →
                                        DPTheory.Paper15.IsDegLeDTest deg D φ fun ω =>
                                          (MvPolynomial.eval (coords ω)) p) →
                                    have P₁ :=
                                      DPTheory.Paper15.sparseRademacherMixtureMeasure s P_v;
                                    have L_D := DPTheory.Paper15.lowDegProj deg D φ P₁;
                                    have r :=
                                      2 * Real.exp 1 * ↑n * θ ^ 2 * ↑D ^ 2 / min (↑s ^ 2) ↑d;
                                    ∫ (ω : Ω), (L_D ω - 1) ^ 2 ∂P₀ ≤ r / (1 - r) ∧
                                      ∀ (p : MvPolynomial σ ℝ),
                                        p.totalDegree ≤ D →
                                          have f := fun ω => (MvPolynomial.eval (coords ω)) p;
                                          ∫ (ω : Ω), f ω ∂P₁ - ∫ (ω : Ω), f ω ∂P₀ =
                                              ∫ (ω : Ω), f ω * (L_D ω - 1) ∂P₀ ∧
                                            |∫ (ω : Ω), f ω ∂P₁ - ∫ (ω : Ω), f ω ∂P₀| ≤
                                                √(∫ (ω : Ω), (f ω - ∫ (ω' : Ω), f ω' ∂P₀) ^ 2 ∂P₀) *
                                                  √(r / (1 - r)) ∧
                                              (0 < ∫ (ω : Ω), (f ω - ∫ (ω' : Ω), f ω' ∂P₀) ^ 2 ∂P₀ →
                                                |∫ (ω : Ω), f ω ∂P₁ - ∫ (ω : Ω), f ω ∂P₀| /
                                                    √(∫ (ω : Ω),
                                                        (f ω - ∫ (ω' : Ω), f ω' ∂P₀) ^ 2 ∂P₀) ≤
                                                  √(r / (1 - r)))
```

### `DPTheory.Paper15.GaussianHermite.He_zero` (`theorem`, L17498)

```lean
theorem DPTheory.Paper15.GaussianHermite.He_zero :
∀ (x : ℝ), DPTheory.Paper15.GaussianHermite.He 0 x = 1
```

### `DPTheory.Paper15.GaussianHermite.He_succ` (`theorem`, L17501)

```lean
theorem DPTheory.Paper15.GaussianHermite.He_succ :
∀ (m : ℕ) (x : ℝ),
  DPTheory.Paper15.GaussianHermite.He (m + 1) x =
    x * DPTheory.Paper15.GaussianHermite.He m x - ↑m * DPTheory.Paper15.GaussianHermite.He (m - 1) x
```

### `DPTheory.Paper15.GaussianHermite.He_deriv` (`theorem`, L17505)

```lean
theorem DPTheory.Paper15.GaussianHermite.He_deriv :
∀ (m : ℕ) (x : ℝ),
  HasDerivAt (DPTheory.Paper15.GaussianHermite.He m)
    (↑m * DPTheory.Paper15.GaussianHermite.He (m - 1) x) x
```

### `DPTheory.Paper15.GaussianHermite.He_cont` (`theorem`, L17511)

```lean
theorem DPTheory.Paper15.GaussianHermite.He_cont :
∀ (m : ℕ), Continuous (DPTheory.Paper15.GaussianHermite.He m)
```

### `DPTheory.Paper15.GaussianHermite.h_cont` (`theorem`, L17514)

```lean
theorem DPTheory.Paper15.GaussianHermite.h_cont :
∀ (m : ℕ), Continuous (DPTheory.Paper15.GaussianHermite.h m)
```

### `DPTheory.Paper15.GaussianHermite.Moments.int` (`theorem`, L17522)

```lean
theorem DPTheory.Paper15.GaussianHermite.Moments.int :
∀ {Ω : Type} [inst : MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} {f : Ω → ℝ},
  DPTheory.Paper15.GaussianHermite.Moments μ f → MeasureTheory.Integrable f μ
```

### `DPTheory.Paper15.GaussianHermite.Moments.mul` (`theorem`, L17526)

```lean
theorem DPTheory.Paper15.GaussianHermite.Moments.mul :
∀ {Ω : Type} [inst : MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} {f g : Ω → ℝ},
  DPTheory.Paper15.GaussianHermite.Moments μ f →
    DPTheory.Paper15.GaussianHermite.Moments μ g →
      DPTheory.Paper15.GaussianHermite.Moments μ fun x => f x * g x
```

### `DPTheory.Paper15.GaussianHermite.Moments.const` (`theorem`, L17536)

```lean
theorem DPTheory.Paper15.GaussianHermite.Moments.const :
∀ {Ω : Type} [inst : MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure μ] (a : ℝ),
  DPTheory.Paper15.GaussianHermite.Moments μ fun x => a
```

### `DPTheory.Paper15.GaussianHermite.Moments.he` (`theorem`, L17538)

```lean
theorem DPTheory.Paper15.GaussianHermite.Moments.he :
∀ {Ω : Type} [inst : MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure μ] {f : Ω → ℝ},
  DPTheory.Paper15.GaussianHermite.Moments μ f →
    ∀ (m : ℕ),
      DPTheory.Paper15.GaussianHermite.Moments μ fun x =>
        DPTheory.Paper15.GaussianHermite.He m (f x)
```

### `DPTheory.Paper15.GaussianHermite.Moments.hermite` (`theorem`, L17549)

```lean
theorem DPTheory.Paper15.GaussianHermite.Moments.hermite :
∀ {Ω : Type} [inst : MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure μ] {f : Ω → ℝ},
  DPTheory.Paper15.GaussianHermite.Moments μ f →
    ∀ (m : ℕ),
      DPTheory.Paper15.GaussianHermite.Moments μ fun x => DPTheory.Paper15.GaussianHermite.h m (f x)
```

### `DPTheory.Paper15.GaussianHermite.normal` (`theorem`, L17553)

```lean
theorem DPTheory.Paper15.GaussianHermite.normal :
DPTheory.Paper15.GaussianHermite.Moments DPTheory.Paper15.GaussianHermite.γ fun x => x
```

### `DPTheory.Paper15.GaussianHermite.weighted` (`theorem`, L17555)

```lean
theorem DPTheory.Paper15.GaussianHermite.weighted :
∀ {u : ℝ → ℝ},
  MeasureTheory.Integrable u DPTheory.Paper15.GaussianHermite.γ →
    MeasureTheory.Integrable (fun x => ProbabilityTheory.gaussianPDFReal 0 1 x * u x)
      MeasureTheory.volume
```

### `DPTheory.Paper15.GaussianHermite.stein` (`theorem`, L17562)

```lean
theorem DPTheory.Paper15.GaussianHermite.stein :
∀ {u v : ℝ → ℝ},
  DPTheory.Paper15.GaussianHermite.Moments DPTheory.Paper15.GaussianHermite.γ u →
    MeasureTheory.Integrable v DPTheory.Paper15.GaussianHermite.γ →
      (∀ (x : ℝ), HasDerivAt u (v x) x) →
        ∫ (x : ℝ), x * u x ∂DPTheory.Paper15.GaussianHermite.γ =
          ∫ (x : ℝ), v x ∂DPTheory.Paper15.GaussianHermite.γ
```

### `DPTheory.Paper15.GaussianHermite.shifted` (`theorem`, L17582)

```lean
theorem DPTheory.Paper15.GaussianHermite.shifted :
∀ (m : ℕ) (a : ℝ),
  ∫ (x : ℝ), DPTheory.Paper15.GaussianHermite.He m (x + a) ∂DPTheory.Paper15.GaussianHermite.γ =
    a ^ m
```

### `DPTheory.Paper15.GaussianHermite.raw_ortho` (`theorem`, L17598)

```lean
theorem DPTheory.Paper15.GaussianHermite.raw_ortho :
∀ (m k : ℕ),
  ∫ (x : ℝ),
      DPTheory.Paper15.GaussianHermite.He m x *
        DPTheory.Paper15.GaussianHermite.He k x ∂DPTheory.Paper15.GaussianHermite.γ =
    if m = k then ↑m.factorial else 0
```

### `DPTheory.Paper15.GaussianHermite.orthonormal` (`theorem`, L17623)

```lean
theorem DPTheory.Paper15.GaussianHermite.orthonormal :
∀ (m k : ℕ),
  ∫ (x : ℝ),
      DPTheory.Paper15.GaussianHermite.h m x *
        DPTheory.Paper15.GaussianHermite.h k x ∂DPTheory.Paper15.GaussianHermite.γ =
    if m = k then 1 else 0
```

### `DPTheory.Paper15.GaussianHermite.Moments.pow` (`theorem`, L17632)

```lean
theorem DPTheory.Paper15.GaussianHermite.Moments.pow :
∀ {Ω : Type} [inst : MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure μ] {f : Ω → ℝ},
  DPTheory.Paper15.GaussianHermite.Moments μ f →
    ∀ (k : ℕ), DPTheory.Paper15.GaussianHermite.Moments μ fun x => f x ^ k
```

### `DPTheory.Paper15.GaussianHermite.moment_step` (`theorem`, L17639)

```lean
theorem DPTheory.Paper15.GaussianHermite.moment_step :
∀ (k : ℕ),
  DPTheory.Paper15.GaussianHermite.moment (k + 2) =
    (↑k + 1) * DPTheory.Paper15.GaussianHermite.moment k
```

### `DPTheory.Paper15.GaussianHermite.moment_odd` (`theorem`, L17644)

```lean
theorem DPTheory.Paper15.GaussianHermite.moment_odd :
∀ (k : ℕ), DPTheory.Paper15.GaussianHermite.moment (2 * k + 1) = 0
```

### `DPTheory.Paper15.GaussianHermite.moment_even` (`theorem`, L17649)

```lean
theorem DPTheory.Paper15.GaussianHermite.moment_even :
∀ (m : ℕ),
  DPTheory.Paper15.GaussianHermite.moment (2 * m) ^ 2 =
    DPTheory.Paper15.rfCoeff (1 / 2) m * ↑(2 * m).factorial
```

### `DPTheory.Paper15.GaussianHermite.polynomial_span` (`theorem`, L17665)

```lean
theorem DPTheory.Paper15.GaussianHermite.polynomial_span :
∀ {D : ℕ} (p : Polynomial ℝ) {k : ℕ},
  p.natDegree ≤ k →
    k ≤ D →
      ∃ c,
        (∀ (i : Fin (D + 1)), k < ↑i → c i = 0) ∧
          ∀ (x : ℝ), Polynomial.eval x p = ∑ i, c i * DPTheory.Paper15.GaussianHermite.h (↑i) x
```

### `DPTheory.Paper15.GaussianHermite.grade_zero` (`theorem`, L17711)

```lean
theorem DPTheory.Paper15.GaussianHermite.grade_zero :
∀ {n d D : ℕ} (a : DPTheory.Paper15.GaussianHermite.Index D n d),
  DPTheory.Paper15.GaussianHermite.grade a = 0 ↔ a = 0
```

### `DPTheory.Paper15.GaussianHermite.basis_zero` (`theorem`, L17722)

```lean
theorem DPTheory.Paper15.GaussianHermite.basis_zero :
∀ {n d D : ℕ} (x : Fin n → Fin d → ℝ), DPTheory.Paper15.GaussianHermite.basis 0 x = 1
```

### `DPTheory.Paper15.GaussianHermite.instIsProbabilityMeasureForallFinForallRealNullLaw` (`theorem`, L17728)

```lean
theorem DPTheory.Paper15.GaussianHermite.instIsProbabilityMeasureForallFinForallRealNullLaw :
∀ {n d : ℕ}, MeasureTheory.IsProbabilityMeasure (DPTheory.Paper15.GaussianHermite.nullLaw n d)
```

### `DPTheory.Paper15.GaussianHermite.basis_int` (`theorem`, L17730)

```lean
theorem DPTheory.Paper15.GaussianHermite.basis_int :
∀ {n d D : ℕ} (a : DPTheory.Paper15.GaussianHermite.Index D n d),
  MeasureTheory.Integrable (DPTheory.Paper15.GaussianHermite.basis a)
    (DPTheory.Paper15.GaussianHermite.nullLaw n d)
```

### `DPTheory.Paper15.GaussianHermite.tensor_mul` (`theorem`, L17734)

```lean
theorem DPTheory.Paper15.GaussianHermite.tensor_mul :
∀ {n : ℕ} {A B : Type} [inst : DecidableEq A] [inst_1 : MeasurableSpace B]
  (ν : MeasureTheory.Measure B) [MeasureTheory.IsProbabilityMeasure ν] (F : A → B → ℝ),
  (∀ (a b : A), MeasureTheory.Integrable (fun x => F a x * F b x) ν) →
    (∀ (a b : A), ∫ (x : B), F a x * F b x ∂ν = if a = b then 1 else 0) →
      ∀ (a b : Fin n → A),
        MeasureTheory.Integrable (fun x => (∏ i, F (a i) (x i)) * ∏ i, F (b i) (x i))
            (MeasureTheory.Measure.pi fun x => ν) ∧
          (∫ (x : Fin n → B),
              (∏ i, F (a i) (x i)) * ∏ i, F (b i) (x i) ∂MeasureTheory.Measure.pi fun x => ν) =
            if a = b then 1 else 0
```

### `DPTheory.Paper15.GaussianHermite.row_mul` (`theorem`, L17749)

```lean
theorem DPTheory.Paper15.GaussianHermite.row_mul :
∀ {d D : ℕ} (a b : DPTheory.Paper15.GaussianHermite.Row D d),
  MeasureTheory.Integrable
      (fun x => DPTheory.Paper15.GaussianHermite.row a x * DPTheory.Paper15.GaussianHermite.row b x)
      (MeasureTheory.Measure.pi fun x => DPTheory.Paper15.GaussianHermite.γ) ∧
    (∫ (x : Fin d → ℝ),
        DPTheory.Paper15.GaussianHermite.row a x *
          DPTheory.Paper15.GaussianHermite.row b
            x ∂MeasureTheory.Measure.pi fun x => DPTheory.Paper15.GaussianHermite.γ) =
      if a = b then 1 else 0
```

### `DPTheory.Paper15.GaussianHermite.basis_mul` (`theorem`, L17756)

```lean
theorem DPTheory.Paper15.GaussianHermite.basis_mul :
∀ {n d D : ℕ} (a b : DPTheory.Paper15.GaussianHermite.Index D n d),
  MeasureTheory.Integrable
      (fun x =>
        DPTheory.Paper15.GaussianHermite.basis a x * DPTheory.Paper15.GaussianHermite.basis b x)
      (DPTheory.Paper15.GaussianHermite.nullLaw n d) ∧
    ∫ (x : Fin n → Fin d → ℝ),
        DPTheory.Paper15.GaussianHermite.basis a x *
          DPTheory.Paper15.GaussianHermite.basis b x ∂DPTheory.Paper15.GaussianHermite.nullLaw n d =
      if a = b then 1 else 0
```

### `DPTheory.Paper15.GaussianHermite.product_orthonormal` (`theorem`, L17762)

```lean
theorem DPTheory.Paper15.GaussianHermite.product_orthonormal :
∀ {n d D : ℕ} (a b : DPTheory.Paper15.GaussianHermite.Index D n d),
  ∫ (x : Fin n → Fin d → ℝ),
      DPTheory.Paper15.GaussianHermite.basis a x *
        DPTheory.Paper15.GaussianHermite.basis b x ∂DPTheory.Paper15.GaussianHermite.nullLaw n d =
    if a = b then 1 else 0
```

### `DPTheory.Paper15.GaussianHermite.mvPolynomial_span` (`theorem`, L17766)

```lean
theorem DPTheory.Paper15.GaussianHermite.mvPolynomial_span :
∀ {n d D : ℕ} (p : MvPolynomial (Fin n × Fin d) ℝ),
  p.totalDegree ≤ D →
    DPTheory.Paper15.IsDegLeDTest DPTheory.Paper15.GaussianHermite.grade D
      DPTheory.Paper15.GaussianHermite.basis fun x =>
      (MvPolynomial.eval (DPTheory.Paper15.GaussianHermite.coords x)) p
```

### `DPTheory.Paper15.GaussianHermite.instIsProbabilityMeasureProdRealForallFinLatent` (`theorem`, L17821)

```lean
theorem DPTheory.Paper15.GaussianHermite.instIsProbabilityMeasureProdRealForallFinLatent :
∀ {d : ℕ}, MeasureTheory.IsProbabilityMeasure (DPTheory.Paper15.GaussianHermite.latent d)
```

### `DPTheory.Paper15.GaussianHermite.sample_cont` (`theorem`, L17823)

```lean
theorem DPTheory.Paper15.GaussianHermite.sample_cont :
∀ {d : ℕ} (θ : ℝ) (v : Fin d → ℝ), Continuous (DPTheory.Paper15.GaussianHermite.sample θ v)
```

### `DPTheory.Paper15.GaussianHermite.instIsProbabilityMeasureForallFinRealSpike` (`theorem`, L17828)

```lean
theorem DPTheory.Paper15.GaussianHermite.instIsProbabilityMeasureForallFinRealSpike :
∀ {d : ℕ} {θ : ℝ} {v : Fin d → ℝ},
  MeasureTheory.IsProbabilityMeasure (DPTheory.Paper15.GaussianHermite.spike θ v)
```

### `DPTheory.Paper15.GaussianHermite.instIsProbabilityMeasureForallFinForallRealAlternative` (`theorem`, L17834)

```lean
theorem DPTheory.Paper15.GaussianHermite.instIsProbabilityMeasureForallFinForallRealAlternative :
∀ {n d : ℕ} {θ : ℝ} {v : Fin d → ℝ},
  MeasureTheory.IsProbabilityMeasure (DPTheory.Paper15.GaussianHermite.alternative n θ v)
```

### `DPTheory.Paper15.GaussianHermite.sample_moments` (`theorem`, L17839)

```lean
theorem DPTheory.Paper15.GaussianHermite.sample_moments :
∀ {d : ℕ} (θ : ℝ) (v : Fin d → ℝ) (j : Fin d),
  DPTheory.Paper15.GaussianHermite.Moments (DPTheory.Paper15.GaussianHermite.latent d) fun z =>
    DPTheory.Paper15.GaussianHermite.sample θ v z j
```

### `DPTheory.Paper15.GaussianHermite.row_comp_int` (`theorem`, L17848)

```lean
theorem DPTheory.Paper15.GaussianHermite.row_comp_int :
∀ {d D : ℕ} (θ : ℝ) (v : Fin d → ℝ) (a : DPTheory.Paper15.GaussianHermite.Row D d),
  MeasureTheory.Integrable
    (DPTheory.Paper15.GaussianHermite.row a ∘ DPTheory.Paper15.GaussianHermite.sample θ v)
    (DPTheory.Paper15.GaussianHermite.latent d)
```

### `DPTheory.Paper15.GaussianHermite.row_cont` (`theorem`, L17859)

```lean
theorem DPTheory.Paper15.GaussianHermite.row_cont :
∀ {d D : ℕ} (a : DPTheory.Paper15.GaussianHermite.Row D d),
  Continuous (DPTheory.Paper15.GaussianHermite.row a)
```

### `DPTheory.Paper15.GaussianHermite.spike_int` (`theorem`, L17862)

```lean
theorem DPTheory.Paper15.GaussianHermite.spike_int :
∀ {n d D : ℕ} (θ : ℝ) (v : Fin d → ℝ) (a : DPTheory.Paper15.GaussianHermite.Index D n d),
  MeasureTheory.Integrable (DPTheory.Paper15.GaussianHermite.basis a)
    (DPTheory.Paper15.GaussianHermite.alternative n θ v)
```

### `DPTheory.Paper15.GaussianHermite.row_moment` (`theorem`, L17868)

```lean
theorem DPTheory.Paper15.GaussianHermite.row_moment :
∀ {d D : ℕ} (θ : ℝ) (v : Fin d → ℝ) (a : DPTheory.Paper15.GaussianHermite.Row D d),
  ∫ (x : Fin d → ℝ),
      DPTheory.Paper15.GaussianHermite.row a x ∂DPTheory.Paper15.GaussianHermite.spike θ v =
    DPTheory.Paper15.GaussianHermite.moment (DPTheory.Paper15.GaussianHermite.wt a) *
      ∏ j, (√θ * v j) ^ ↑(a j) / √↑(↑(a j)).factorial
```

### `DPTheory.Paper15.GaussianHermite.scalar_moment` (`theorem`, L17882)

```lean
theorem DPTheory.Paper15.GaussianHermite.scalar_moment :
∀ (θ : ℝ) (k : ℕ),
  (∫ (x : Fin 1 → ℝ),
      DPTheory.Paper15.GaussianHermite.h k
        (x 0) ∂DPTheory.Paper15.GaussianHermite.spike θ fun x => 1) =
    DPTheory.Paper15.GaussianHermite.moment k * (√θ ^ k / √↑k.factorial)
```

### `DPTheory.Paper15.GaussianHermite.scalar_even` (`theorem`, L17890)

```lean
theorem DPTheory.Paper15.GaussianHermite.scalar_even :
∀ {θ : ℝ},
  0 ≤ θ →
    ∀ (m : ℕ),
      (∫ (x : Fin 1 → ℝ),
          DPTheory.Paper15.GaussianHermite.h (2 * m)
            (x 0) ∂DPTheory.Paper15.GaussianHermite.spike θ fun x => 1) =
        √(DPTheory.Paper15.rfCoeff (1 / 2) m) * θ ^ m
```

### `DPTheory.Paper15.GaussianHermite.scalar_odd` (`theorem`, L17905)

```lean
theorem DPTheory.Paper15.GaussianHermite.scalar_odd :
∀ (θ : ℝ) (m : ℕ),
  (∫ (x : Fin 1 → ℝ),
      DPTheory.Paper15.GaussianHermite.h (2 * m + 1)
        (x 0) ∂DPTheory.Paper15.GaussianHermite.spike θ fun x => 1) =
    0
```

### `DPTheory.Paper15.GaussianHermite.basis_moment` (`theorem`, L17909)

```lean
theorem DPTheory.Paper15.GaussianHermite.basis_moment :
∀ {n d D : ℕ} (θ : ℝ) (v : Fin d → ℝ) (a : DPTheory.Paper15.GaussianHermite.Index D n d),
  ∫ (x : Fin n → Fin d → ℝ),
      DPTheory.Paper15.GaussianHermite.basis a
        x ∂DPTheory.Paper15.GaussianHermite.alternative n θ v =
    ∏ i,
      ∫ (y : Fin d → ℝ),
        DPTheory.Paper15.GaussianHermite.row (a i) y ∂DPTheory.Paper15.GaussianHermite.spike θ v
```

### `DPTheory.Paper15.GaussianHermite.even_sum` (`theorem`, L17913)

```lean
theorem DPTheory.Paper15.GaussianHermite.even_sum :
∀ {n : ℕ} {t : Fin n → ℕ}, (∀ (i : Fin n), Even (t i)) → ∑ i, t i = 2 * ∑ i, t i / 2
```

### `DPTheory.Paper15.GaussianHermite.odd_cancellation` (`theorem`, L17918)

```lean
theorem DPTheory.Paper15.GaussianHermite.odd_cancellation :
∀ {n d D : ℕ} (θ : ℝ) (v : Fin d → ℝ) (a : DPTheory.Paper15.GaussianHermite.Index D n d),
  Odd (DPTheory.Paper15.GaussianHermite.grade a) →
    ∫ (x : Fin n → Fin d → ℝ),
        DPTheory.Paper15.GaussianHermite.basis a
          x ∂DPTheory.Paper15.GaussianHermite.alternative n θ v =
      0
```

### `DPTheory.Paper15.GaussianHermite.pair_formula` (`theorem`, L17932)

```lean
theorem DPTheory.Paper15.GaussianHermite.pair_formula :
∀ {d D : ℕ} {θ : ℝ},
  0 ≤ θ →
    ∀ (v w : Fin d → ℝ) (a : DPTheory.Paper15.GaussianHermite.Row D d),
      DPTheory.Paper15.GaussianHermite.pair θ v w a =
        DPTheory.Paper15.GaussianHermite.moment (DPTheory.Paper15.GaussianHermite.wt a) ^ 2 *
            θ ^ DPTheory.Paper15.GaussianHermite.wt a *
          ((∏ j, (v j * w j) ^ ↑(a j)) / ∏ j, ↑(↑(a j)).factorial)
```

### `DPTheory.Paper15.GaussianHermite.row_sum` (`theorem`, L17945)

```lean
theorem DPTheory.Paper15.GaussianHermite.row_sum :
∀ {d D : ℕ} {θ : ℝ},
  0 ≤ θ →
    ∀ (v w : Fin d → ℝ),
      ∀ k ≤ D,
        ∑ a with DPTheory.Paper15.GaussianHermite.wt a = k,
            DPTheory.Paper15.GaussianHermite.pair θ v w a =
          DPTheory.Paper15.GaussianHermite.moment k ^ 2 / ↑k.factorial * θ ^ k *
            DPTheory.Paper15.dot v w ^ k
```

### `DPTheory.Paper15.GaussianHermite.by_rows` (`theorem`, L17974)

```lean
theorem DPTheory.Paper15.GaussianHermite.by_rows :
∀ {n d D : ℕ} {θ : ℝ},
  0 ≤ θ →
    ∀ (v w : Fin d → ℝ),
      ∀ k ≤ D,
        ∑ a with DPTheory.Paper15.GaussianHermite.grade a = k,
            ∏ i, DPTheory.Paper15.GaussianHermite.pair θ v w (a i) =
          ∑ t ∈ Finset.univ.piAntidiag k,
            ∏ i,
              DPTheory.Paper15.GaussianHermite.moment (t i) ^ 2 / ↑(t i).factorial * θ ^ t i *
                DPTheory.Paper15.dot v w ^ t i
```

### `DPTheory.Paper15.GaussianHermite.even_tensor` (`theorem`, L18001)

```lean
theorem DPTheory.Paper15.GaussianHermite.even_tensor :
∀ {n d D : ℕ} {θ : ℝ},
  0 ≤ θ →
    ∀ (v w : Fin d → ℝ) (m : ℕ),
      2 * m ≤ D →
        ∑ a with DPTheory.Paper15.GaussianHermite.grade a = 2 * m,
            (∫ (x : Fin n → Fin d → ℝ),
                DPTheory.Paper15.GaussianHermite.basis a
                  x ∂DPTheory.Paper15.GaussianHermite.alternative n θ v) *
              ∫ (x : Fin n → Fin d → ℝ),
                DPTheory.Paper15.GaussianHermite.basis a
                  x ∂DPTheory.Paper15.GaussianHermite.alternative n θ w =
          DPTheory.Paper15.tensorCoeffSum n m * θ ^ (2 * m) * DPTheory.Paper15.dot v w ^ (2 * m)
```

### `DPTheory.Paper15.thm_3c_gaussian_projection` (`theorem`, L18058)

```lean
theorem DPTheory.Paper15.thm_3c_gaussian_projection :
∀ {n s d D : ℕ} {θ : ℝ},
  s ≤ d →
    0 ≤ θ →
      have P₀ := DPTheory.Paper15.GaussianHermite.nullLaw n d;
      have P₁ := DPTheory.Paper15.gaussianSparseMixture n d s θ;
      have L := DPTheory.Paper15.gaussianLowDegProj n d s D θ;
      MeasureTheory.Integrable L P₀ ∧
        MeasureTheory.Integrable (fun x => L x ^ 2) P₀ ∧
          ∫ (x : Fin n → Fin d → ℝ), L x - 1 ∂P₀ = 0 ∧
            ∫ (x : Fin n → Fin d → ℝ), (L x - 1) ^ 2 ∂P₀ =
                ∑ m ∈ Finset.Icc 1 (D / 2),
                  DPTheory.Paper15.tensorCoeffSum n m * θ ^ (2 * m) *
                    DPTheory.Paper15.sparseRademacherOverlapMoment d s m ∧
              ∀ (p : MvPolynomial (Fin n × Fin d) ℝ),
                p.totalDegree ≤ D →
                  have f := fun x =>
                    (MvPolynomial.eval (DPTheory.Paper15.GaussianHermite.coords x)) p;
                  MeasureTheory.Integrable f P₀ ∧
                    MeasureTheory.Integrable (fun x => f x ^ 2) P₀ ∧
                      MeasureTheory.Integrable (fun x => f x * L x) P₀ ∧
                        ∫ (x : Fin n → Fin d → ℝ), f x ∂P₁ - ∫ (x : Fin n → Fin d → ℝ), f x ∂P₀ =
                          ∫ (x : Fin n → Fin d → ℝ), f x * (L x - 1) ∂P₀
```

### `DPTheory.Paper15.thm_3c_gaussian_low_degree_bound` (`theorem`, L18081)

```lean
theorem DPTheory.Paper15.thm_3c_gaussian_low_degree_bound :
∀ {n s d D : ℕ} {θ : ℝ},
  1 ≤ n →
    1 ≤ s →
      s ≤ d →
        2 ≤ D →
          0 < θ →
            2 * Real.exp 1 * ↑n * θ ^ 2 * ↑D ^ 2 / min (↑s ^ 2) ↑d < 1 →
              have P₀ := DPTheory.Paper15.GaussianHermite.nullLaw n d;
              have P₁ := DPTheory.Paper15.gaussianSparseMixture n d s θ;
              have L_D := DPTheory.Paper15.gaussianLowDegProj n d s D θ;
              have r := 2 * Real.exp 1 * ↑n * θ ^ 2 * ↑D ^ 2 / min (↑s ^ 2) ↑d;
              ∫ (ω : Fin n → Fin d → ℝ), (L_D ω - 1) ^ 2 ∂P₀ ≤ r / (1 - r) ∧
                ∀ (p : MvPolynomial (Fin n × Fin d) ℝ),
                  p.totalDegree ≤ D →
                    have f := fun ω =>
                      (MvPolynomial.eval (DPTheory.Paper15.GaussianHermite.coords ω)) p;
                    ∫ (ω : Fin n → Fin d → ℝ), f ω ∂P₁ - ∫ (ω : Fin n → Fin d → ℝ), f ω ∂P₀ =
                        ∫ (ω : Fin n → Fin d → ℝ), f ω * (L_D ω - 1) ∂P₀ ∧
                      |∫ (ω : Fin n → Fin d → ℝ), f ω ∂P₁ - ∫ (ω : Fin n → Fin d → ℝ), f ω ∂P₀| ≤
                          √(∫ (ω : Fin n → Fin d → ℝ),
                                (f ω - ∫ (ω' : Fin n → Fin d → ℝ), f ω' ∂P₀) ^ 2 ∂P₀) *
                            √(r / (1 - r)) ∧
                        (0 <
                            ∫ (ω : Fin n → Fin d → ℝ),
                              (f ω - ∫ (ω' : Fin n → Fin d → ℝ), f ω' ∂P₀) ^ 2 ∂P₀ →
                          |∫ (ω : Fin n → Fin d → ℝ), f ω ∂P₁ -
                                  ∫ (ω : Fin n → Fin d → ℝ), f ω ∂P₀| /
                              √(∫ (ω : Fin n → Fin d → ℝ),
                                  (f ω - ∫ (ω' : Fin n → Fin d → ℝ), f ω' ∂P₀) ^ 2 ∂P₀) ≤
                            √(r / (1 - r)))
```

### `DPTheory.Paper15.thm_3c_gaussian_vanishing` (`theorem`, L18111)

```lean
theorem DPTheory.Paper15.thm_3c_gaussian_vanishing :
∀ (n s d D : ℕ → ℕ) (θ : ℕ → ℝ),
  (∀ (k : ℕ), 1 ≤ n k) →
    (∀ (k : ℕ), 1 ≤ s k) →
      (∀ (k : ℕ), s k ≤ d k) →
        (∀ (k : ℕ), 2 ≤ D k) →
          (∀ (k : ℕ), 0 < θ k) →
            Filter.Tendsto (fun k => ↑(n k) * θ k ^ 2 * ↑(D k) ^ 2 / min (↑(s k) ^ 2) ↑(d k))
                Filter.atTop (nhds 0) →
              ∀ (p : (k : ℕ) → MvPolynomial (Fin (n k) × Fin (d k)) ℝ),
                (∀ (k : ℕ), (p k).totalDegree ≤ D k) →
                  have P₀ := fun k => DPTheory.Paper15.GaussianHermite.nullLaw (n k) (d k);
                  have P₁ := fun k =>
                    DPTheory.Paper15.gaussianSparseMixture (n k) (d k) (s k) (θ k);
                  have L := fun k =>
                    DPTheory.Paper15.gaussianLowDegProj (n k) (d k) (s k) (D k) (θ k);
                  have f := fun k x =>
                    (MvPolynomial.eval (DPTheory.Paper15.GaussianHermite.coords x)) (p k);
                  have V := fun k =>
                    ∫ (x : Fin (n k) → Fin (d k) → ℝ),
                      (f k x - ∫ (y : Fin (n k) → Fin (d k) → ℝ), f k y ∂P₀ k) ^ 2 ∂P₀ k;
                  Filter.Tendsto (fun k => ∫ (x : Fin (n k) → Fin (d k) → ℝ), (L k x - 1) ^ 2 ∂P₀ k)
                      Filter.atTop (nhds 0) ∧
                    ((∀ (k : ℕ), 0 < V k) →
                      Filter.Tendsto
                        (fun k =>
                          |∫ (x : Fin (n k) → Fin (d k) → ℝ), f k x ∂P₁ k -
                                ∫ (x : Fin (n k) → Fin (d k) → ℝ), f k x ∂P₀ k| /
                            √(V k))
                        Filter.atTop (nhds 0))
```

### `DPTheory.Paper15.basisE0_isSparseUnit` (`theorem`, L18235)

```lean
theorem DPTheory.Paper15.basisE0_isSparseUnit :
DPTheory.Paper15.IsSparseUnit 1 DPTheory.Paper15.basisE0
```

### `DPTheory.Paper15.basisE1_isUnit` (`theorem`, L18248)

```lean
theorem DPTheory.Paper15.basisE1_isUnit :
DPTheory.Paper15.IsUnitVec DPTheory.Paper15.basisE1
```

### `DPTheory.Paper15.SpikeTail.projection` (`theorem`, L19735)

```lean
theorem DPTheory.Paper15.SpikeTail.projection :
∀ {d : ℕ} {θ : ℝ} {v : Fin d → ℝ} (ht : 0 ≤ θ) (u : Fin d → ℝ),
  MeasureTheory.Measure.map (fun x => DPTheory.Paper15.dot x u)
      (DPTheory.Paper15.GaussianHermite.spike θ v) =
    ProbabilityTheory.gaussianReal 0 (Nonneg.mk (DPTheory.Paper15.SpikeTail.q θ v u) ⋯)
```

### `DPTheory.Paper15.SpikeTail.tilt` (`theorem`, L19774)

```lean
theorem DPTheory.Paper15.SpikeTail.tilt :
∀ {b : NNReal},
  0 < ↑b →
    ∀ {a : ℝ},
      0 < a →
        ∫ (x : ℝ),
            Real.exp ((a ^ 2 - 1) / (2 * ↑b * a ^ 2) * x ^ 2) ∂ProbabilityTheory.gaussianReal 0 b =
          a
```

### `DPTheory.Paper15.SpikeTail.markov` (`theorem`, L19796)

```lean
theorem DPTheory.Paper15.SpikeTail.markov :
∀ {Ω : Type} [inst : MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure P] {L : ℝ} {f : Ω → ℝ} {c : ℝ},
  ∫ (x : Ω), Real.exp (f x) ∂P = Real.exp c →
    ∀ {E : Set Ω}, (∀ x ∈ E, L + c ≤ f x) → P.real E ≤ Real.exp (-L)
```

### `DPTheory.Paper15.SpikeTail.chi` (`theorem`, L19809)

```lean
theorem DPTheory.Paper15.SpikeTail.chi :
∀ {m : ℕ} {Ω : Type} [inst : MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure P] {X : Ω → ℝ} {b : NNReal} {L : ℝ},
  Measurable X →
    MeasureTheory.Measure.map X P = ProbabilityTheory.gaussianReal 0 b →
      0 < ↑b →
        ∀ {a : ℝ},
          0 < a →
            2 * L ≤ ↑m * (a - 1) ^ 2 →
              ∀ {E : Set (Fin m → Ω)},
                (∀ D ∈ E, (a ^ 2 - 1) * (↑m * ↑b * a ^ 2) ≤ (a ^ 2 - 1) * ∑ i, X (D i) ^ 2) →
                  (MeasureTheory.Measure.pi fun x => P).real E ≤ Real.exp (-L)
```

### `DPTheory.Paper15.SpikeTail.union` (`theorem`, L19836)

```lean
theorem DPTheory.Paper15.SpikeTail.union :
∀ {Ω : Type} [inst : MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure P] {E F G : Set Ω} {r s : ℝ},
  P.real E ≤ r → P.real F ≤ s → (∀ x ∈ G, x ∈ E ∨ x ∈ F) → P.real G ≤ r + s
```

### `DPTheory.Paper15.SpikeTail.many` (`theorem`, L19841)

```lean
theorem DPTheory.Paper15.SpikeTail.many :
∀ {m : ℕ} {Ω : Type} [inst : MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure P] {E : Fin m → Set Ω} {G : Set Ω} {r : ℝ},
  (∀ (i : Fin m), P.real (E i) ≤ r) → (∀ x ∈ G, ∃ i, x ∈ E i) → P.real G ≤ ↑m * r
```

### `DPTheory.Paper15.SpikeTail.square` (`theorem`, L19850)

```lean
theorem DPTheory.Paper15.SpikeTail.square :
∀ {m : ℕ} {Ω : Type} [inst : MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure P] {X : Ω → ℝ} {b : NNReal} {L : ℝ},
  0 < m →
    0 ≤ L →
      Measurable X →
        MeasureTheory.Measure.map X P = ProbabilityTheory.gaussianReal 0 b →
          0 < ↑b →
            ↑b ≤ 8 →
              (MeasureTheory.Measure.pi fun x => P).real
                  {D |
                    ¬|(↑m)⁻¹ * ∑ i, X (D i) ^ 2 - ↑b| ≤ 80 * DPTheory.Paper15.SpikeTail.rate m L} ≤
                Real.exp (-(4 * L)) + Real.exp (-(4 * L))
```

### `DPTheory.Paper15.SpikeTail.maximum` (`theorem`, L19901)

```lean
theorem DPTheory.Paper15.SpikeTail.maximum :
∀ {m : ℕ} {Ω : Type} [inst : MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure P] {X : Ω → ℝ} {b : NNReal} {L B : ℝ},
  0 < m →
    0 ≤ L →
      Measurable X →
        MeasureTheory.Measure.map X P = ProbabilityTheory.gaussianReal 0 b →
          0 < ↑b →
            ↑b ≤ 8 →
              16 * (4 * L + Real.log ↑m) ≤ B →
                (MeasureTheory.Measure.pi fun x => P).real
                    {D | ¬∀ (i : Fin m), X (D i) ^ 2 ≤ 4 * B} ≤
                  2 * Real.exp (-(4 * L))
```

### `DPTheory.Paper15.SpikeTail.regular_tail` (`theorem`, L19940)

```lean
theorem DPTheory.Paper15.SpikeTail.regular_tail :
∀ {d m : ℕ} {θ : ℝ} {v : Fin d → ℝ} {L B : ℝ},
  0 < m →
    0 ≤ L →
      0 ≤ θ →
        16 * (4 * L + Real.log ↑m) ≤ B →
          ∀ {u : Fin d → ℝ},
            DPTheory.Paper15.SpikeTail.q θ v u ≤ 8 →
              (DPTheory.Paper15.GaussianHermite.alternative m θ v).real
                  {D | ¬DPTheory.Paper15.SpikeTail.regular θ v u B L D} ≤
                4 * Real.exp (-(4 * L))
```

### `DPTheory.Paper15.SpikeTail.coord_dot` (`theorem`, L19966)

```lean
theorem DPTheory.Paper15.SpikeTail.coord_dot :
∀ {d : ℕ} (j : Fin d) (x : Fin d → ℝ),
  DPTheory.Paper15.dot (DPTheory.Paper15.SpikeTail.coord j) x = x j
```

### `DPTheory.Paper15.SpikeTail.coord_unit` (`theorem`, L19969)

```lean
theorem DPTheory.Paper15.SpikeTail.coord_unit :
∀ {d : ℕ} (j : Fin d), DPTheory.Paper15.IsUnitVec (DPTheory.Paper15.SpikeTail.coord j)
```

### `DPTheory.Paper15.SpikeTail.q_le` (`theorem`, L19973)

```lean
theorem DPTheory.Paper15.SpikeTail.q_le :
∀ {d : ℕ} {θ : ℝ} {v : Fin d → ℝ},
  θ ≤ 1 →
    DPTheory.Paper15.IsUnitVec v →
      ∀ {u : Fin d → ℝ}, DPTheory.Paper15.normSq u ≤ 4 → DPTheory.Paper15.SpikeTail.q θ v u ≤ 8
```

### `DPTheory.Paper15.SpikeTail.product_tail` (`theorem`, L19980)

```lean
theorem DPTheory.Paper15.SpikeTail.product_tail :
∀ {d m : ℕ} {θ : ℝ} {v : Fin d → ℝ} {L B : ℝ},
  0 < m →
    0 ≤ L →
      0 ≤ θ →
        θ ≤ 1 →
          16 * (4 * L + Real.log ↑m) ≤ B →
            DPTheory.Paper15.IsUnitVec v →
              ∀ (j : Fin d) (w : Fin d → ℝ),
                DPTheory.Paper15.IsUnitVec w →
                  (DPTheory.Paper15.GaussianHermite.alternative m θ v).real
                      {D |
                        ¬|DPTheory.Paper15.powerIterate B w D j -
                                θ * DPTheory.Paper15.dot w v * v j| ≤
                            80 * DPTheory.Paper15.SpikeTail.rate m L} ≤
                    8 * Real.exp (-(4 * L))
```

### `DPTheory.Paper15.SpikeTail.ratio` (`theorem`, L20027)

```lean
theorem DPTheory.Paper15.SpikeTail.ratio :
∀ {R β : ℝ} {d : ℕ} [NeZero d], 3 ≤ R → 0 < β → β < 1 / 3 → 9 ≤ R * ↑d / β
```

### `DPTheory.Paper15.SpikeTail.family` (`theorem`, L20033)

```lean
theorem DPTheory.Paper15.SpikeTail.family :
∀ {d m : ℕ} {θ : ℝ} {v : Fin d → ℝ} {B R β : ℝ} [NeZero d],
  0 < m →
    3 ≤ R →
      0 < β →
        β < 1 / 3 →
          0 ≤ θ →
            θ ≤ 1 →
              DPTheory.Paper15.IsUnitVec v →
                16 * (4 * Real.log (R * ↑d / β) + Real.log ↑m) ≤ B →
                  ∀ (w : Fin d → Fin d → ℝ),
                    (∀ (j : Fin d), DPTheory.Paper15.IsUnitVec (w j)) →
                      (DPTheory.Paper15.GaussianHermite.alternative m θ v).real
                          {D |
                            ¬∀ (j : Fin d),
                                |DPTheory.Paper15.powerIterate B (w j) D j -
                                      θ * DPTheory.Paper15.dot (w j) v * v j| ≤
                                  80 * DPTheory.Paper15.SpikeTail.rate m (Real.log (R * ↑d / β))} ≤
                        β / (5 * R)
```

### `DPTheory.Paper15.spiked_gaussian_round_gauss` (`theorem`, L20064)

```lean
theorem DPTheory.Paper15.spiked_gaussian_round_gauss :
∀ {k : ℕ},
  0 < k →
    ∀ {σ A : ℝ},
      0 < σ →
        1 ≤ A →
          (MeasureTheory.Measure.pi fun x => ProbabilityTheory.gaussianReal 0 (Nonneg.mk (σ ^ 2) ⋯))
              {ξ | σ * (√↑k + √(2 * Real.log A)) < DPTheory.Paper15.l2Norm ξ} ≤
            ENNReal.ofReal (1 / A)
```

### `DPTheory.Paper15.spiked_gaussian_round_stat` (`theorem`, L20100)

```lean
theorem DPTheory.Paper15.spiked_gaussian_round_stat :
∀ {m d : ℕ} [NeZero d] {θ R β B : ℝ} {v : Fin d → ℝ},
  0 < m →
    3 ≤ R →
      0 < β →
        β < 1 / 3 →
          0 ≤ θ →
            θ ≤ 1 →
              DPTheory.Paper15.IsUnitVec v →
                16 * (4 * Real.log (R * ↑d / β) + Real.log ↑m) ≤ B →
                  ∀ (w : Fin d → ℝ),
                    DPTheory.Paper15.IsUnitVec w →
                      (DPTheory.Paper15.GaussianHermite.alternative m θ v)
                          {D |
                            ¬∀ (j : Fin d),
                                |DPTheory.Paper15.powerIterate B w D j -
                                      θ * DPTheory.Paper15.dot w v * v j| ≤
                                  80 *
                                    (√(Real.log (R * ↑d / β) / ↑m) + Real.log (R * ↑d / β) / ↑m)} ≤
                        ENNReal.ofReal (β / (5 * R))
```

### `DPTheory.Paper15.spiked_gaussian_step0_conc` (`theorem`, L20111)

```lean
theorem DPTheory.Paper15.spiked_gaussian_step0_conc :
∀ {m d s : ℕ} [NeZero d] {θ R β B : ℝ} {v : Fin d → ℝ},
  0 < m →
    1 ≤ s →
      3 ≤ R →
        0 < β →
          β < 1 / 3 →
            0 < θ →
              θ ≤ 1 →
                DPTheory.Paper15.IsUnitVec v →
                  16 * (4 * Real.log (R * ↑d / β) + Real.log ↑m) ≤ B →
                    6144 * 80 ^ 2 * ↑s ^ 2 * Real.log (R * ↑d / β) / θ ^ 2 ≤ ↑m →
                      (DPTheory.Paper15.GaussianHermite.alternative m θ v)
                          {D |
                            ¬∀ (j : Fin d),
                                |DPTheory.Paper15.gsppmInitScore B D j - (1 + θ * v j ^ 2)| ≤
                                  θ / (8 * ↑s)} ≤
                        ENNReal.ofReal (β / 10)
```

### `DPTheory.Paper15.theorem_gsppm_spiked_gaussian_unconditional` (`theorem`, L20158)

```lean
theorem DPTheory.Paper15.theorem_gsppm_spiked_gaussian_unconditional :
∀ {n d s T : ℕ} [inst : NeZero d] (hs1 : 1 ≤ s) (hsd : s ≤ d),
  1 ≤ T →
    s ≤ 2 * 4 ^ T →
      8 * T ≤ n →
        ∀ (slot : (r : Fin (T + 2)) × Fin (DPTheory.Paper15.gsppmFloorBatchSizes n T ↑r) ↪ Fin n)
          {B ε δ θ α β : ℝ},
          0 < ε →
            0 < δ →
              δ < 1 / 2 →
                0 < θ →
                  θ ≤ 1 →
                    0 < α →
                      α < 1 →
                        0 < β →
                          β < 1 / 3 →
                            16 * (4 * Real.log (↑(T + 2) * ↑d / β) + Real.log ↑n) ≤ B →
                              ∀ {v : Fin d → ℝ},
                                DPTheory.Paper15.IsSparseUnit s v →
                                  49152 * 80 ^ 2 * ↑s ^ 2 * Real.log (↑(T + 2) * ↑d / β) / θ ^ 2 ≤
                                      ↑n →
                                    73728 * 80 ^ 2 * ↑s * ↑T * Real.log (↑(T + 2) * ↑d / β) /
                                          θ ^ 2 ≤
                                        ↑n →
                                      64 * ↑s * B * Real.log (20 * ↑d * ↑(T + 2) / β) / (θ * ε) ≤
                                          ↑n →
                                        6144 * ↑s * ↑T * B * √(Real.log (1 / δ)) *
                                                Real.log (20 * ↑d * ↑(T + 2) / β) /
                                              (θ * ε) ≤
                                            ↑n →
                                          768 * ↑s * ↑T * B * √(Real.log (1 / δ)) *
                                                  (4 + 2 * √(2 * Real.log (10 * ↑(T + 2) / β))) /
                                                (θ * ε) ≤
                                              ↑n →
                                            10368 * 80 ^ 2 * ↑s * Real.log (↑(T + 2) * ↑d / β) /
                                                  (θ ^ 2 * α ^ 2) ≤
                                                ↑n →
                                              1536 * ↑s * B * √(Real.log (1 / δ)) *
                                                      Real.log (20 * ↑d * ↑(T + 2) / β) /
                                                    (θ * α * ε) ≤
                                                  ↑n →
                                                384 * B * √(↑s * Real.log (1 / δ)) *
                                                        (√↑s +
                                                          √(2 * Real.log (10 * ↑(T + 2) / β))) /
                                                      (θ * α * ε) ≤
                                                    ↑n →
                                                  let sz :=
                                                    DPTheory.Paper15.gsppmFloorBatchSizes n T;
                                                  have P_data :=
                                                    MeasureTheory.Measure.pi fun x =>
                                                      DPTheory.Paper15.GaussianHermite.spike θ v;
                                                  (∀ᵐ (vhat :
                                                      Fin d →
                                                        ℝ) ∂P_data.bind
                                                        (DPTheory.Paper15.gsppmEstimator s T hs1 hsd
                                                          sz slot (fun x => B) ε δ),
                                                      DPTheory.Paper15.IsUnitVec vhat) ∧
                                                    (P_data.bind
                                                          (DPTheory.Paper15.gsppmEstimator s T hs1
                                                            hsd sz slot (fun x => B) ε δ))
                                                        {vhat |
                                                          α < DPTheory.Paper15.sinAngle vhat v} ≤
                                                      ENNReal.ofReal β
```

## 3. Compiled Non-Vacuity Witnesses (23)

### `DPTheory.Paper15.nonvac_thm_3c_gaussian` (`theorem`, L18149)

```lean
theorem DPTheory.Paper15.nonvac_thm_3c_gaussian :
have P₀ := DPTheory.Paper15.GaussianHermite.nullLaw 1 2;
have P₁ := DPTheory.Paper15.gaussianSparseMixture 1 2 1 (1 / 100);
have L := DPTheory.Paper15.gaussianLowDegProj 1 2 1 2 (1 / 100);
have f := fun x => (x 0 0 ^ 2 - 1) / √2;
have r := 2 * Real.exp 1 * (1 / 100) ^ 2 * 2 ^ 2;
∫ (x : Fin 1 → Fin 2 → ℝ), (f x - ∫ (y : Fin 1 → Fin 2 → ℝ), f y ∂P₀) ^ 2 ∂P₀ = 1 ∧
  ∫ (x : Fin 1 → Fin 2 → ℝ), f x ∂P₁ - ∫ (x : Fin 1 → Fin 2 → ℝ), f x ∂P₀ = 1 / (200 * √2) ∧
    0 < ∫ (x : Fin 1 → Fin 2 → ℝ), f x ∂P₁ - ∫ (x : Fin 1 → Fin 2 → ℝ), f x ∂P₀ ∧
      ∫ (x : Fin 1 → Fin 2 → ℝ), f x ∂P₁ - ∫ (x : Fin 1 → Fin 2 → ℝ), f x ∂P₀ =
          ∫ (x : Fin 1 → Fin 2 → ℝ), f x * (L x - 1) ∂P₀ ∧
        |∫ (x : Fin 1 → Fin 2 → ℝ), f x ∂P₁ - ∫ (x : Fin 1 → Fin 2 → ℝ), f x ∂P₀| /
            √(∫ (x : Fin 1 → Fin 2 → ℝ), (f x - ∫ (y : Fin 1 → Fin 2 → ℝ), f y ∂P₀) ^ 2 ∂P₀) ≤
          √(r / (1 - r))
```

### `DPTheory.Paper15.nonvac_thm_1_truncSDP_detect` (`theorem`, L18252)

```lean
theorem DPTheory.Paper15.nonvac_thm_1_truncSDP_detect :
DPTheory.ProbPureDP
  (DPTheory.Paper15.truncSDPDetectMech (DPTheory.Paper15.truncDetectStat 1 8 4) 8 (1 / 2) 1)
  DPTheory.HammingAdj 1
```

### `DPTheory.Paper15.nonvac_thm_1_truncSDP_detect_s2` (`theorem`, L18266)

```lean
theorem DPTheory.Paper15.nonvac_thm_1_truncSDP_detect_s2 :
DPTheory.ProbPureDP
  (DPTheory.Paper15.truncSDPDetectMech (DPTheory.Paper15.truncDetectStat 2 8 4) 8 (1 / 2) 1)
  DPTheory.HammingAdj 1
```

### `DPTheory.Paper15.nonvac_lemma_4_1_minkowski` (`theorem`, L18280)

```lean
theorem DPTheory.Paper15.nonvac_lemma_4_1_minkowski :
DPTheory.Paper15.l2Norm (DPTheory.Paper15.restrictVec {0} DPTheory.Paper15.basisE0) ≥ 1 ∧
  DPTheory.Paper15.l2Norm (DPTheory.Paper15.restrictVec {0}ᶜ DPTheory.Paper15.basisE0) ≤ 0
```

### `DPTheory.Paper15.nonvac_lemma_4_1_minkowski_swap` (`theorem`, L18295)

```lean
theorem DPTheory.Paper15.nonvac_lemma_4_1_minkowski_swap :
have v := fun j => if ↑j = 0 then 4 / 5 else 3 / 5;
{0} ≠ {1} ∧
  DPTheory.Paper15.l2Norm (DPTheory.Paper15.restrictVec {1} v) ≥
    DPTheory.Paper15.l2Norm (DPTheory.Paper15.restrictVec {0} v) - 2 * √↑1 * (2 / 5) / 1
```

### `DPTheory.Paper15.nonvac_thm_2_gsppm_end_to_end` (`theorem`, L18323)

```lean
theorem DPTheory.Paper15.nonvac_thm_2_gsppm_end_to_end :
let sz := fun x => 2;
have slot := { toFun := fun p => ⟨2 * ↑p.fst + ↑p.snd, ⋯⟩, inj' := ⋯ };
DPTheory.ProbApproxDP
  (DPTheory.Paper15.gsppmEstimator 2 1 DPTheory.Paper15.nonvac_thm_2_gsppm_end_to_end._proof_8 ⋯ sz
    slot (fun x => 4) (1 / 2) (1 / 10))
  DPTheory.HammingAdj (1 / 2) (1 / 10)
```

### `DPTheory.Paper15.nonvac_cor_2_1_pure_gsppm_end_to_end` (`theorem`, L18347)

```lean
theorem DPTheory.Paper15.nonvac_cor_2_1_pure_gsppm_end_to_end :
let sz := fun x => 2;
have hsz := ⋯;
have hB := ⋯;
have slot := { toFun := fun p => ⟨2 * ↑p.fst + ↑p.snd, ⋯⟩, inj' := ⋯ };
DPTheory.ProbPureDP
  (DPTheory.Paper15.pureGsppmEstimator 2 1 DPTheory.Paper15.nonvac_thm_2_gsppm_end_to_end._proof_8 ⋯
    sz hsz slot (fun x => 4) hB DPTheory.Paper15.nonvac_cor_2_1_pure_gsppm_end_to_end._proof_4)
  DPTheory.HammingAdj 1
```

### `DPTheory.Paper15.nonvac_cor_2_2_hybrid_gsppm_end_to_end` (`theorem`, L18373)

```lean
theorem DPTheory.Paper15.nonvac_cor_2_2_hybrid_gsppm_end_to_end :
let sz := fun x => 2;
have slot := { toFun := fun p => ⟨2 * ↑p.fst + ↑p.snd, ⋯⟩, inj' := ⋯ };
DPTheory.ProbApproxDP
  (DPTheory.Paper15.hybridGsppmEstimator 2 1 1
    DPTheory.Paper15.nonvac_thm_2_gsppm_end_to_end._proof_8 ⋯ ⋯ sz slot (fun x => 4) 4 4 4 (1 / 2)
    (1 / 10) DPTheory.Paper15.basisE0)
  DPTheory.HammingAdj (1 / 2) (1 / 10)
```

### `DPTheory.Paper15.nonvac_cor_2_2_hybrid_randInit` (`theorem`, L18398)

```lean
theorem DPTheory.Paper15.nonvac_cor_2_2_hybrid_randInit :
let sz := fun x => 2;
have slot := { toFun := fun p => ⟨2 * ↑p.fst + ↑p.snd, ⋯⟩, inj' := ⋯ };
DPTheory.ProbApproxDP
  (DPTheory.Paper15.hybridGsppmRandInitEstimator 2 1 1
    DPTheory.Paper15.nonvac_thm_2_gsppm_end_to_end._proof_8 ⋯ ⋯ sz slot (fun x => 4) 4 4 4 (1 / 2)
    (1 / 10) (DPTheory.Paper15.unifSphereInitMeasure 2))
  DPTheory.HammingAdj (1 / 2) (1 / 10)
```

### `DPTheory.Paper15.nonvac_gsppm_rate_budget` (`theorem`, L18425)

```lean
theorem DPTheory.Paper15.nonvac_gsppm_rate_budget :
1 / 2048 < 1 / 256 ∧
  1 / 256 ≤ 1 * (1 / 2) / (8 * √64) ∧
    have n := 4096 * 64 ^ 2 * 10 / 1 ^ 2;
    have m_t := n / (8 * 10);
    have k := min 64 (8 * 4 ^ 4);
    have η_stat := √(1 / m_t);
    have η_peel := 16 * 1 * √(↑k * 1) * 1 / (m_t * 1);
    η_stat + η_peel ≤ 1 * (1 / 2) / (8 * √64)
```

### `DPTheory.Paper15.nonvac_thm_2_gsppm_batch` (`theorem`, L18451)

```lean
theorem DPTheory.Paper15.nonvac_thm_2_gsppm_batch :
have Δinf := 2 * 4 / ↑8;
have εpeel := 1 / 2 / (4 * √(↑2 * Real.log (1 / (1 / 10))));
have peelPMF :=
  DPTheory.Paper15.peelNoReplPMF
    (fun X idx => |DPTheory.Paper15.powerIterate 4 DPTheory.Paper15.basisE0 X idx|) Δinf εpeel 2;
have σ := 4 * Δinf * √(↑2 * Real.log (1 / (1 / 10))) / (1 / 2);
have v := Nonneg.mk (σ ^ 2) ⋯;
have gaussStage := fun D sel =>
  DPTheory.Paper15.gaussianVecMech
    (fun X r => DPTheory.Paper15.powerIterate 4 DPTheory.Paper15.basisE0 X (sel r)) v D;
have batchMech := fun D =>
  (peelPMF D).toMeasure.compProd (ProbabilityTheory.Kernel.ofFunOfCountable (gaussStage D));
(∀ (D : Fin 8 → Fin 2 → ℝ),
    ∀ sel ∈ (peelPMF D).support, Function.Injective sel ∧ (Finset.image sel Finset.univ).card = 2) ∧
  DPTheory.ProbZCDP batchMech DPTheory.HammingAdj ((1 / 2) ^ 2 / (16 * Real.log (1 / (1 / 10)))) ∧
    DPTheory.ProbApproxDP batchMech DPTheory.HammingAdj (1 / 2) (1 / 10)
```

### `DPTheory.Paper15.nonvac_thm_3a_score_attack` (`theorem`, L18478)

```lean
theorem DPTheory.Paper15.nonvac_thm_3a_score_attack :
1 / 100 * 1 ^ 2 * (1 / 64) ^ 2 / 2 < 2e-6 ∧ 3 * √(1 + 1) * (2 - 1) / (17.6 * 1 * (1 / 64) * 1) ≤ 100
```

### `DPTheory.Paper15.nonvac_thm_3a_score_attack_bridge` (`theorem`, L18521)

```lean
theorem DPTheory.Paper15.nonvac_thm_3a_score_attack_bridge :
have π_u := DPTheory.Paper15.cosineSqPriorPi 2 (1 / 2);
have P_sample := fun v => MeasureTheory.Measure.dirac v;
have M := DPTheory.Paper15.gsppmInitMeasure 4 1;
have μ0 := DPTheory.Paper15.scoreLawOrig ⋯ ⋯ 1 π_u P_sample M 0;
have ν0 := DPTheory.Paper15.scoreLawResamp ⋯ ⋯ 1 π_u P_sample M;
MeasureTheory.IsProbabilityMeasure μ0 ∧
  MeasureTheory.IsProbabilityMeasure ν0 ∧
    (∀ (S : Set ℝ),
        MeasurableSet S → μ0 S ≤ ENNReal.ofReal (Real.exp 1) * ν0 S + ENNReal.ofReal 0) ∧
      ∀ (S : Set ℝ), MeasurableSet S → ν0 S ≤ ENNReal.ofReal (Real.exp 1) * μ0 S + ENNReal.ofReal 0
```

### `DPTheory.Paper15.nonvac_thm_3a_score_attack_bridge_twoAtom` (`theorem`, L18599)

```lean
theorem DPTheory.Paper15.nonvac_thm_3a_score_attack_bridge_twoAtom :
have π_u := DPTheory.Paper15.cosineSqPriorPi 2 (1 / 2);
have P_atom :=
  ENNReal.ofReal (1 / 2) • MeasureTheory.Measure.dirac DPTheory.Paper15.basisE0 +
    ENNReal.ofReal (1 / 2) • MeasureTheory.Measure.dirac DPTheory.Paper15.basisE1;
have P_sample := fun x => P_atom;
have M := DPTheory.Paper15.gsppmInitMeasure 4 1;
have μ0 := DPTheory.Paper15.scoreLawOrig ⋯ ⋯ 1 π_u P_sample M 0;
have ν0 := DPTheory.Paper15.scoreLawResamp ⋯ ⋯ 1 π_u P_sample M;
MeasureTheory.IsProbabilityMeasure μ0 ∧
  MeasureTheory.IsProbabilityMeasure ν0 ∧
    (∀ (S : Set ℝ),
        MeasurableSet S → μ0 S ≤ ENNReal.ofReal (Real.exp 1) * ν0 S + ENNReal.ofReal 0) ∧
      (∀ (S : Set ℝ),
          MeasurableSet S → ν0 S ≤ ENNReal.ofReal (Real.exp 1) * μ0 S + ENNReal.ofReal 0) ∧
        (P_atom.prod P_atom) {p | p.1 ≠ p.2} = ENNReal.ofReal (1 / 2) ∧
          ENNReal.ofReal (1 / 2) <
              (M ![DPTheory.Paper15.basisE0, DPTheory.Paper15.basisE0]) {DPTheory.Paper15.basisE0} ∧
            (M ![DPTheory.Paper15.basisE1, DPTheory.Paper15.basisE0]) {DPTheory.Paper15.basisE0} =
                ENNReal.ofReal (1 / 2) ∧
              DPTheory.Paper15.scoreAttackVal ⋯ ⋯ 1 (fun x => 1 / 4) DPTheory.Paper15.basisE1
                  DPTheory.Paper15.basisE1 =
                1 / 32
```

### `DPTheory.Paper15.nonvac_thm_3b_tournament` (`theorem`, L18751)

```lean
theorem DPTheory.Paper15.nonvac_thm_3b_tournament :
have net := fun a => if ↑a = 0 then DPTheory.Paper15.basisE0 else DPTheory.Paper15.basisE1;
let elig := fun a => if ↑a = 0 then {1} else {0};
have helig := ⋯;
DPTheory.ProbPureDP
  (fun X =>
    (DPTheory.expMechPMF (DPTheory.Paper15.tournamentScore 4 net elig helig) (2 * 4 / 4) 1
        X).toMeasure)
  DPTheory.HammingAdj 1
```

### `DPTheory.Paper15.nonvac_thm_3b_quarterNet_detect` (`theorem`, L18766)

```lean
theorem DPTheory.Paper15.nonvac_thm_3b_quarterNet_detect :
have net := fun a => if ↑a = 0 then DPTheory.Paper15.basisE0 else DPTheory.Paper15.basisE1;
DPTheory.ProbPureDP (DPTheory.Paper15.quarterNetDetectMech net 8 (1 / 2) 1) DPTheory.HammingAdj 1
```

### `DPTheory.Paper15.nonvac_thm_3b_tournament_utility` (`theorem`, L18776)

```lean
theorem DPTheory.Paper15.nonvac_thm_3b_tournament_utility :
have net := fun a => if ↑a = 0 then DPTheory.Paper15.basisE0 else DPTheory.Paper15.basisE1;
let elig := fun a => if ↑a = 0 then {1} else {0};
have helig := ⋯;
have X := fun x => DPTheory.Paper15.basisE0;
have ceil := 2 * Real.exp (-(1 * (7 / 16 * 1 * (1 / 5)) / (2 * (2 * 4 / 400))));
1 / 5 < DPTheory.Paper15.sinAngle (net 1) DPTheory.Paper15.basisE0 ∧
  ceil < 1 / 2 ∧
    1 / 16 * 1 * (1 / 5) ≤ DPTheory.Paper15.tournamentScore 4 net elig helig X 0 ∧
      DPTheory.Paper15.tournamentScore 4 net elig helig X 1 ≤ -(3 / 8) * 1 * (1 / 5) ∧
        (DPTheory.expMechPMF (DPTheory.Paper15.tournamentScore 4 net elig helig) (2 * 4 / 400) 1
                X).toMeasure
            {a | 1 / 5 < DPTheory.Paper15.sinAngle (net a) DPTheory.Paper15.basisE0} ≤
          ENNReal.ofReal ceil
```

### `DPTheory.Paper15.nonvac_bool_forward_kl_uniform` (`theorem`, L18863)

```lean
theorem DPTheory.Paper15.nonvac_bool_forward_kl_uniform :
have μ₀ :=
  ENNReal.ofReal (1 / 4) • MeasureTheory.Measure.dirac true +
    ENNReal.ofReal (3 / 4) • MeasureTheory.Measure.dirac false;
have μ₁ :=
  ENNReal.ofReal (3 / 4) • MeasureTheory.Measure.dirac true +
    ENNReal.ofReal (1 / 4) • MeasureTheory.Measure.dirac false;
ENNReal.ofReal (1 / 6 * Real.log (1 / (1 / 4))) ≤ InformationTheory.klDiv μ₀ μ₁
```

### `DPTheory.Paper15.nonvac_thm_3c_low_degree_poly` (`theorem`, L18894)

```lean
theorem DPTheory.Paper15.nonvac_thm_3c_low_degree_poly :
let Ω := Fin 2 → Bool;
have P₀ :=
  (PMF.ofFintype (fun x => 4⁻¹) DPTheory.Paper15.nonvac_thm_3c_low_degree_poly._proof_1).toMeasure;
let c := √(1 / 2) * (1 / 100);
have P_v := fun v =>
  let w0 := fun b =>
    if b = true then (1 + c * min 1 (v 0 ^ 2)) / 2 else (1 - c * min 1 (v 0 ^ 2)) / 2;
  let w1 := fun b =>
    if b = true then (1 + c * min 1 (v 1 ^ 2)) / 2 else (1 - c * min 1 (v 1 ^ 2)) / 2;
  (PMF.ofFintype (fun ω => ENNReal.ofReal (w0 (ω 0) * w1 (ω 1))) ⋯).toMeasure;
have f := fun ω => DPTheory.Paper15.rademacherSign (ω 0);
have r := 2 * Real.exp 1 * 1 * (1 / 100) ^ 2 * 2 ^ 2 / min (1 ^ 2) 2;
0 < ∫ (ω : Ω), (f ω - ∫ (ω' : Ω), f ω' ∂P₀) ^ 2 ∂P₀ ∧
  |∫ (ω : Ω), f ω ∂DPTheory.Paper15.sparseRademacherMixtureMeasure 1 P_v - ∫ (ω : Ω), f ω ∂P₀| /
      √(∫ (ω : Ω), (f ω - ∫ (ω' : Ω), f ω' ∂P₀) ^ 2 ∂P₀) ≤
    √(r / (1 - r))
```

### `DPTheory.Paper15.nonvac_thm_3c_low_degree_poly_complete_span` (`theorem`, L19178)

```lean
theorem DPTheory.Paper15.nonvac_thm_3c_low_degree_poly_complete_span :
let Ω := Fin 2 → Bool;
have coords := fun ω i => DPTheory.Paper15.rademacherSign (ω i);
have deg := fun α => if ↑α = 0 then 0 else 2;
have φ := fun α ω =>
  if ↑α = 0 then 1
  else
    if ↑α = 1 then DPTheory.Paper15.rademacherSign (ω 0)
    else
      if ↑α = 2 then DPTheory.Paper15.rademacherSign (ω 1)
      else DPTheory.Paper15.rademacherSign (ω 0) * DPTheory.Paper15.rademacherSign (ω 1);
have P₀ :=
  (PMF.ofFintype (fun x => 4⁻¹) DPTheory.Paper15.nonvac_thm_3c_low_degree_poly._proof_1).toMeasure;
let c := √(1 / 2) * (1 / 100);
have P_v := fun v =>
  let w0 := fun b =>
    if b = true then (1 + c * min 1 (v 0 ^ 2)) / 2 else (1 - c * min 1 (v 0 ^ 2)) / 2;
  let w1 := fun b =>
    if b = true then (1 + c * min 1 (v 1 ^ 2)) / 2 else (1 - c * min 1 (v 1 ^ 2)) / 2;
  (PMF.ofFintype (fun ω => ENNReal.ofReal (w0 (ω 0) * w1 (ω 1))) ⋯).toMeasure;
have P₁ := DPTheory.Paper15.sparseRademacherMixtureMeasure 1 P_v;
have f := fun ω => (MvPolynomial.eval (coords ω)) (MvPolynomial.X 0);
have r := 2 * Real.exp 1 * 1 * (1 / 100) ^ 2 * 2 ^ 2 / min (1 ^ 2) 2;
(∀ (p : MvPolynomial (Fin 2) ℝ),
    p.totalDegree ≤ 2 →
      DPTheory.Paper15.IsDegLeDTest deg 2 φ fun ω => (MvPolynomial.eval (coords ω)) p) ∧
  ∫ (ω : Ω), (f ω - ∫ (ω' : Ω), f ω' ∂P₀) ^ 2 ∂P₀ = 1 ∧
    ∫ (ω : Ω), f ω ∂P₁ - ∫ (ω : Ω), f ω ∂P₀ = c / 2 ∧
      c / 2 ≠ 0 ∧
        ∫ (ω : Ω), f ω ∂P₁ - ∫ (ω : Ω), f ω ∂P₀ =
            ∫ (ω : Ω), f ω * (DPTheory.Paper15.lowDegProj deg 2 φ P₁ ω - 1) ∂P₀ ∧
          |∫ (ω : Ω), f ω ∂P₁ - ∫ (ω : Ω), f ω ∂P₀| /
              √(∫ (ω : Ω), (f ω - ∫ (ω' : Ω), f ω' ∂P₀) ^ 2 ∂P₀) ≤
            √(r / (1 - r))
```

### `DPTheory.Paper15.nonvac_thm_3c_low_degree` (`theorem`, L19560)

```lean
theorem DPTheory.Paper15.nonvac_thm_3c_low_degree :
have r := 2 * Real.exp 1 * 1 * (1 / 100) ^ 2 * 4 ^ 2 / min (10 ^ 2) 100;
r < 1 ∧
  ∑ m ∈ Finset.Icc 1 (4 / 2),
      DPTheory.Paper15.risingFact (1 / 2) m / ↑m.factorial * (2 * ↑m) ^ m * (1 / 100) ^ (2 * m) *
          (10 ^ 2)⁻¹ ^ m *
        (10 ^ 2 / 100 + ↑m) ^ m ≤
    r / (1 - r)
```

### `DPTheory.Paper15.nonvac_rem_3_1_subsampling` (`theorem`, L19581)

```lean
theorem DPTheory.Paper15.nonvac_rem_3_1_subsampling :
let Subsets := { S // S.card = 2 };
have hcard_pos := DPTheory.Paper15.nonvac_rem_3_1_subsampling._proof_1;
have unifSub := PMF.ofFintype (fun x => (↑(Fintype.card Subsets))⁻¹) ⋯;
have subMech := fun D => PMF.map (fun S i => if i ∈ ↑S then some (D i) else none) unifSub;
(0 < 2 / 4 ∧ 2 / 4 < 1) ∧
  DPTheory.ProbApproxDP (fun D => (subMech D).toMeasure) DPTheory.HammingAdj 0 (2 / 4)
```

### `DPTheory.Paper15.witness_gsppm_spiked_gaussian` (`theorem`, L20234)

```lean
theorem DPTheory.Paper15.witness_gsppm_spiked_gaussian :
have n := 100000000000000;
let sz := DPTheory.Paper15.gsppmFloorBatchSizes n 1;
∃ slot,
  have M :=
    DPTheory.Paper15.gsppmEstimator 1 1 DPTheory.Paper15.witness_gsppm_spiked_gaussian._proof_1
      DPTheory.Paper15.nonvac_thm_2_gsppm_end_to_end._proof_8 sz slot (fun x => 10000) 1 (1 / 4);
  have Q := (DPTheory.Paper15.GaussianHermite.alternative n 1 DPTheory.Paper15.basisE0).bind M;
  DPTheory.ProbApproxDP M DPTheory.HammingAdj 1 (1 / 4) ∧
    (∀ᵐ (w : Fin 2 → ℝ) ∂Q, DPTheory.Paper15.IsUnitVec w) ∧
      Q {w | 1 / 2 < DPTheory.Paper15.sinAngle w DPTheory.Paper15.basisE0} ≤ ENNReal.ofReal (1 / 4)
```

## 4. Negative-Control / Anti-Gaming Theorems (6)

### `DPTheory.Paper15.truncSDP_s1_interior_counterexample` (`theorem`, L3157)

```lean
theorem DPTheory.Paper15.truncSDP_s1_interior_counterexample :
∀ {B : ℝ},
  0 < B →
    have X := fun i j => if i = j then √(2 * B) else 0;
    have M_int := fun j k => if j = k then 1 / 2 else 0;
    DPTheory.Paper15.InKs 2 1 M_int ∧
      (∀ (j : Fin 2),
          1 / 2 *
              ∑ i,
                min
                  (DPTheory.Paper15.quadForm (X i)
                    (DPTheory.Paper15.outerProd (Pi.single j 1) (Pi.single j 1)))
                  B =
            B / 2) ∧
        1 / 2 * ∑ i, min (DPTheory.Paper15.quadForm (X i) M_int) B = B
```

### `DPTheory.Paper15.poly_regime_necessary_counterexample` (`theorem`, L15480)

```lean
theorem DPTheory.Paper15.poly_regime_necessary_counterexample :
∀ {d : ℕ} {n : ℝ}, Real.exp (2 * ↑d) ≤ n → 2 ^ d ≤ n
```

### `DPTheory.Paper15.poly_regime_necessary_counterexample_full` (`theorem`, L15501)

```lean
theorem DPTheory.Paper15.poly_regime_necessary_counterexample_full :
∀ {d s : ℕ} {C n : ℝ},
  1 ≤ s →
    s ≤ d →
      0 < C →
        Real.exp (2 * ↑d) ≤ n →
          n ≤ C * ↑s * Real.log ↑d / Real.exp (-↑d) ^ 2 + 1 →
            have θ := Real.exp (-↑d);
            ↑(d.choose s) ≤ 2 ^ d ∧
              2 ^ d ≤ n ∧ n * θ ^ 2 / ↑s ^ 2 ≤ C * Real.log ↑d / ↑s + Real.exp (-2 * ↑d) / ↑s ^ 2
```

### `DPTheory.Paper15.poly_regime_necessary_counterexample_vanishing` (`theorem`, L15530)

```lean
theorem DPTheory.Paper15.poly_regime_necessary_counterexample_vanishing :
∀ {C : ℝ},
  1 ≤ C →
    have s := fun d => ⌊↑d ^ (1 / 3)⌋₊;
    have θ := fun d => Real.exp (-↑d);
    have n := fun d => ↑⌈C * ↑(s d) * Real.log ↑d / θ d ^ 2⌉₊;
    (∀ᶠ (d : ℕ) in Filter.atTop, ↑(d.choose (s d)) ≤ 2 ^ d ∧ 2 ^ d ≤ n d) ∧
      Filter.Tendsto (fun d => n d * θ d ^ 2 / ↑(s d) ^ 2) Filter.atTop (nhds 0)
```

### `DPTheory.Paper15.neg_control_unnoised_truncDetect_not_dp` (`theorem`, L19605)

```lean
theorem DPTheory.Paper15.neg_control_unnoised_truncDetect_not_dp :
(∀ (ε : ℝ),
    ¬DPTheory.ProbPureDP
        (fun X => MeasureTheory.Measure.dirac (DPTheory.Paper15.truncDetectStat 1 4 4 X))
        DPTheory.HammingAdj ε) ∧
  ∀ (ε δ : ℝ),
    δ < 1 →
      ¬DPTheory.ProbApproxDP
          (fun X => MeasureTheory.Measure.dirac (DPTheory.Paper15.truncDetectStat 1 4 4 X))
          DPTheory.HammingAdj ε δ
```

### `DPTheory.Paper15.neg_control_unnoised_powerIterate_not_zcdp` (`theorem`, L19691)

```lean
theorem DPTheory.Paper15.neg_control_unnoised_powerIterate_not_zcdp :
(∀ (ρ : ℝ),
    ¬DPTheory.ProbZCDP
        (fun D =>
          MeasureTheory.Measure.dirac
            (DPTheory.Paper15.powerIterate 4 DPTheory.Paper15.basisE0 D 0))
        DPTheory.HammingAdj ρ) ∧
  ∀ (ε : ℝ),
    ¬DPTheory.ProbPureDP
        (fun D =>
          MeasureTheory.Measure.dirac
            (DPTheory.Paper15.powerIterate 4 DPTheory.Paper15.basisE0 D 0))
        DPTheory.HammingAdj ε
```

## 5. Index of Remaining Public Declarations (0)

_None._
