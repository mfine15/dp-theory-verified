# Kernel SpecAudit Ledger: `Paper15_SparsePCA.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/Paper15_SparsePCA.lean` |
| Module | `DPTheory.Papers.Paper15_SparsePCA` |
| SHA-256 | `fc79eabe3c68b6617657282f41c4a8879a2773c670a9b66e028dc2edad96f97f` |
| Line Count | 18,995 |
| Total Local Kernel Declarations | 1,156 |
| User-Visible Declarations | 434 (420 public, 14 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 1 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 80 / 80 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 21 |
| Negative-Control / Anti-Gaming Theorems | 6 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (92)

### `DPTheory.Paper15.dot` (`def`, L298)

```lean
def DPTheory.Paper15.dot :
{d : ℕ} → (Fin d → ℝ) → (Fin d → ℝ) → ℝ
:=
fun {d} u v => ∑ j, u j * v j
```

### `DPTheory.Paper15.normSq` (`def`, L302)

```lean
def DPTheory.Paper15.normSq :
{d : ℕ} → (Fin d → ℝ) → ℝ
:=
fun {d} u => ∑ j, u j ^ 2
```

### `DPTheory.Paper15.l2Norm` (`def`, L306)

```lean
def DPTheory.Paper15.l2Norm :
{d : ℕ} → (Fin d → ℝ) → ℝ
:=
fun {d} u => √(DPTheory.Paper15.normSq u)
```

### `DPTheory.Paper15.supportCard` (`def`, L314)

```lean
def DPTheory.Paper15.supportCard :
{d : ℕ} → (Fin d → ℝ) → ℕ
:=
fun {d} u => #{j | u j ≠ 0}
```

### `DPTheory.Paper15.IsUnitVec` (`def`, L319)

```lean
def DPTheory.Paper15.IsUnitVec :
{d : ℕ} → (Fin d → ℝ) → Prop
:=
fun {d} u => DPTheory.Paper15.normSq u = 1
```

### `DPTheory.Paper15.IsSparseUnit` (`def`, L323)

```lean
def DPTheory.Paper15.IsSparseUnit :
{d : ℕ} → ℕ → (Fin d → ℝ) → Prop
:=
fun {d} s v => DPTheory.Paper15.IsUnitVec v ∧ DPTheory.Paper15.supportCard v ≤ s
```

### `DPTheory.Paper15.outerProd` (`def`, L450)

```lean
def DPTheory.Paper15.outerProd :
{d : ℕ} → (Fin d → ℝ) → (Fin d → ℝ) → Fin d → Fin d → ℝ
:=
fun {d} u v j k => u j * v k
```

### `DPTheory.Paper15.matTrace` (`def`, L454)

```lean
def DPTheory.Paper15.matTrace :
{d : ℕ} → (Fin d → Fin d → ℝ) → ℝ
:=
fun {d} M => ∑ j, M j j
```

### `DPTheory.Paper15.frobInner` (`def`, L457)

```lean
def DPTheory.Paper15.frobInner :
{d : ℕ} → (Fin d → Fin d → ℝ) → (Fin d → Fin d → ℝ) → ℝ
:=
fun {d} A M => ∑ j, ∑ k, A j k * M j k
```

### `DPTheory.Paper15.matL1Norm` (`def`, L466)

```lean
def DPTheory.Paper15.matL1Norm :
{d : ℕ} → (Fin d → Fin d → ℝ) → ℝ
:=
fun {d} M => ∑ j, ∑ k, |M j k|
```

### `DPTheory.Paper15.quadForm` (`def`, L469)

```lean
def DPTheory.Paper15.quadForm :
{d : ℕ} → (Fin d → ℝ) → (Fin d → Fin d → ℝ) → ℝ
:=
fun {d} x M => DPTheory.Paper15.frobInner (DPTheory.Paper15.outerProd x x) M
```

### `DPTheory.Paper15.IsSymmMat` (`def`, L472)

```lean
def DPTheory.Paper15.IsSymmMat :
{d : ℕ} → (Fin d → Fin d → ℝ) → Prop
:=
fun {d} M => ∀ (j k : Fin d), M j k = M k j
```

### `DPTheory.Paper15.IsPSDMat` (`def`, L475)

```lean
def DPTheory.Paper15.IsPSDMat :
{d : ℕ} → (Fin d → Fin d → ℝ) → Prop
:=
fun {d} M => ∀ (x : Fin d → ℝ), 0 ≤ DPTheory.Paper15.quadForm x M
```

### `DPTheory.Paper15.InKs` (`def`, L478)

```lean
def DPTheory.Paper15.InKs :
(d : ℕ) → ℕ → (Fin d → Fin d → ℝ) → Prop
:=
fun d s M =>
  DPTheory.Paper15.IsSymmMat M ∧
    DPTheory.Paper15.IsPSDMat M ∧
      DPTheory.Paper15.matTrace M = 1 ∧ DPTheory.Paper15.matL1Norm M ≤ ↑s
```

### `DPTheory.Paper15.sinSqAngle` (`def`, L560)

```lean
def DPTheory.Paper15.sinSqAngle :
{d : ℕ} → (Fin d → ℝ) → (Fin d → ℝ) → ℝ
:=
fun {d} u v => 1 - DPTheory.Paper15.dot u v ^ 2
```

### `DPTheory.Paper15.sinAngle` (`def`, L564)

```lean
def DPTheory.Paper15.sinAngle :
{d : ℕ} → (Fin d → ℝ) → (Fin d → ℝ) → ℝ
:=
fun {d} u v => √(DPTheory.Paper15.sinSqAngle u v)
```

### `DPTheory.Paper15.clipScalar` (`def`, L668)

```lean
def DPTheory.Paper15.clipScalar :
ℝ → ℝ → ℝ
:=
fun B z => max (-B) (min z B)
```

### `DPTheory.Paper15.clipL2` (`def`, L684)

```lean
def DPTheory.Paper15.clipL2 :
{d : ℕ} → ℝ → (Fin d → ℝ) → Fin d → ℝ
:=
fun {d} R x =>
  if DPTheory.Paper15.l2Norm x = 0 then 0 else min 1 (R / DPTheory.Paper15.l2Norm x) • x
```

### `DPTheory.Paper15.laplacePDFReal` (`def`, L763)

```lean
def DPTheory.Paper15.laplacePDFReal :
ℝ → ℝ → ℝ → ℝ
:=
fun μ b x => (2 * b)⁻¹ * rexp (-|x - μ| / b)
```

### `DPTheory.Paper15.laplaceMeasure` (`def`, L848)

```lean
def DPTheory.Paper15.laplaceMeasure :
ℝ → ℝ → MeasureTheory.Measure ℝ
:=
fun μ b => ℙ.withDensity fun x => ENNReal.ofReal (DPTheory.Paper15.laplacePDFReal μ b x)
```

### `DPTheory.Paper15.laplaceMech` (`def`, L875)

```lean
def DPTheory.Paper15.laplaceMech :
{α : Type u_1} → (α → ℝ) → ℝ → α → MeasureTheory.Measure ℝ
:=
fun {α} q b x => DPTheory.Paper15.laplaceMeasure (q x) b
```

### `DPTheory.Paper15.l2LaplaceWeight` (`def`, L1029)

```lean
def DPTheory.Paper15.l2LaplaceWeight :
{k : ℕ} → (Fin k → ℝ) → ℝ → (Fin k → ℝ) → ℝ
:=
fun {k} μ b z => rexp (-DPTheory.Paper15.l2Norm (z - μ) / b)
```

### `DPTheory.Paper15.l2LaplaceNormConst` (`def`, L1047)

```lean
def DPTheory.Paper15.l2LaplaceNormConst :
ℕ → ℝ → ℝ
:=
fun k b => ∫ (z : Fin k → ℝ), DPTheory.Paper15.l2LaplaceWeight 0 b z
```

### `DPTheory.Paper15.l2BallLaplaceMeasure` (`def`, L1157)

```lean
def DPTheory.Paper15.l2BallLaplaceMeasure :
{k : ℕ} → (Fin k → ℝ) → ℝ → MeasureTheory.Measure (Fin k → ℝ)
:=
fun {k} μ b =>
  ℙ.withDensity fun z =>
    ENNReal.ofReal
      ((DPTheory.Paper15.l2LaplaceNormConst k b)⁻¹ * DPTheory.Paper15.l2LaplaceWeight μ b z)
```

### `DPTheory.Paper15.l2BallLaplaceMech` (`def`, L1180)

```lean
def DPTheory.Paper15.l2BallLaplaceMech :
{α : Type u_1} → {k : ℕ} → (α → Fin k → ℝ) → ℝ → α → MeasureTheory.Measure (Fin k → ℝ)
:=
fun {α} {k} q b x => DPTheory.Paper15.l2BallLaplaceMeasure (q x) b
```

### `DPTheory.Paper15.gaussianVecMech` (`def`, L1442)

```lean
def DPTheory.Paper15.gaussianVecMech :
{α : Type u_1} → {k : ℕ} → (α → Fin k → ℝ) → ℝ≥0 → α → MeasureTheory.Measure (Fin k → ℝ)
:=
fun {α} {k} q v x => MeasureTheory.Measure.pi fun j => ProbabilityTheory.gaussianReal (q x j) v
```

### `DPTheory.Paper15.adaptivePMFPi` (`def`, L2134)

```lean
def DPTheory.Paper15.adaptivePMFPi :
{α : Type u_1} →
  {β : Type u_2} → ((j : ℕ) → α → (Fin j → β) → PMF β) → (k : ℕ) → α → PMF (Fin k → β)
:=
fun {α} {β} P x x_1 =>
  Nat.brecOn (motive := fun x => α → PMF (Fin x → β)) x (DPTheory.Paper15.adaptivePMFPi._f P) x_1
```

### `DPTheory.Paper15.truncB` (`def`, L3009)

```lean
def DPTheory.Paper15.truncB :
ℝ → ℝ
:=
fun θ => 2 * (1 + θ) * Real.log (16 * (1 + θ) / θ)
```

### `DPTheory.Paper15.truncObj` (`def`, L3371)

```lean
def DPTheory.Paper15.truncObj :
{d n : ℕ} → ℝ → ℝ → (Fin n → Fin d → ℝ) → (Fin d → Fin d → ℝ) → ℝ
:=
fun {d n} B R0 X M =>
  (↑n)⁻¹ * ∑ i, min (DPTheory.Paper15.quadForm (DPTheory.Paper15.clipL2 R0 (X i)) M) B
```

### `DPTheory.Paper15.DetectSet` (`def`, L3485)

```lean
def DPTheory.Paper15.DetectSet :
(d : ℕ) → ℕ → Set (Fin d → Fin d → ℝ)
:=
fun d s =>
  if s = 1 then {M | ∃ j, M = DPTheory.Paper15.outerProd (Pi.single j 1) (Pi.single j 1)}
  else {M | DPTheory.Paper15.InKs d s M}
```

### `DPTheory.Paper15.truncDetectStat` (`def`, L3519)

```lean
def DPTheory.Paper15.truncDetectStat :
{d n : ℕ} → ℕ → ℝ → ℝ → (Fin n → Fin d → ℝ) → ℝ
:=
fun {d n} s B R0 X =>
  sSup {r | ∃ M ∈ DPTheory.Paper15.DetectSet d s, r = DPTheory.Paper15.truncObj B R0 X M}
```

### `DPTheory.Paper15.truncSDPNoisyScore` (`def`, L3642)

```lean
def DPTheory.Paper15.truncSDPNoisyScore :
{d n : ℕ} → ((Fin n → Fin d → ℝ) → ℝ) → ℝ → ℝ → (Fin n → Fin d → ℝ) → MeasureTheory.Measure ℝ
:=
fun {d n} T_hat B ε X => DPTheory.Paper15.laplaceMech T_hat (6 / 5 * B / (↑n * ε)) X
```

### `DPTheory.Paper15.truncSDPDetectMech` (`def`, L3647)

```lean
def DPTheory.Paper15.truncSDPDetectMech :
{d n : ℕ} → ((Fin n → Fin d → ℝ) → ℝ) → ℝ → ℝ → ℝ → (Fin n → Fin d → ℝ) → MeasureTheory.Measure Bool
:=
fun {d n} T_hat B θ ε X =>
  MeasureTheory.Measure.map (fun t => decide (1 + θ / 2 ≤ t))
    (DPTheory.Paper15.truncSDPNoisyScore T_hat B ε X)
```

### `DPTheory.Paper15.restrictVec` (`def`, L4003)

```lean
def DPTheory.Paper15.restrictVec :
{d : ℕ} → Finset (Fin d) → (Fin d → ℝ) → Fin d → ℝ
:=
fun {d} S v j => if j ∈ S then v j else 0
```

### `DPTheory.Paper15.IsTopK` (`def`, L4014)

```lean
def DPTheory.Paper15.IsTopK :
{d : ℕ} → Finset (Fin d) → ℕ → (Fin d → ℝ) → Prop
:=
fun {d} S k f => #S = k ∧ ∀ j ∈ S, ∀ j' ∉ S, f j' ≤ f j
```

### `DPTheory.Paper15.powerIterate` (`def`, L4337)

```lean
def DPTheory.Paper15.powerIterate :
{d m : ℕ} → ℝ → (Fin d → ℝ) → (Fin m → Fin d → ℝ) → Fin d → ℝ
:=
fun {d m} B w D j =>
  (↑m)⁻¹ * ∑ i, DPTheory.Paper15.clipScalar B (D i j * DPTheory.Paper15.dot (D i) w) - w j
```

### `DPTheory.Paper15.expPartitionSubset` (`def`, L4414)

```lean
def DPTheory.Paper15.expPartitionSubset :
{α : Type u_1} → {Ω : Type u_2} → [DecidableEq Ω] → Finset Ω → ℝ → (α → Ω → ℝ) → α → ℝ
:=
fun {α} {Ω} [DecidableEq Ω] S c u x => ∑ ω ∈ S, rexp (c * u x ω)
```

### `DPTheory.Paper15.expMechSubsetPMF` (`def`, L4424)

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
          (rexp (ε / (2 * Δ) * u x ω) / DPTheory.Paper15.expPartitionSubset S (ε / (2 * Δ)) u x)
      else 0)
    ⋯
```

### `DPTheory.Paper15.remainingIndices` (`def`, L4526)

```lean
def DPTheory.Paper15.remainingIndices :
{d j : ℕ} → (Fin j → Fin d) → Finset (Fin d)
:=
fun {d j} h => Finset.univ \ Finset.image h Finset.univ
```

### `DPTheory.Paper15.peelStepPMF` (`def`, L4542)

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

### `DPTheory.Paper15.peelNoReplPMF` (`def`, L4551)

```lean
def DPTheory.Paper15.peelNoReplPMF :
{α : Type u_1} → {d : ℕ} → [NeZero d] → (α → Fin d → ℝ) → ℝ → ℝ → (k : ℕ) → α → PMF (Fin k → Fin d)
:=
fun {α} {d} [NeZero d] score Δ ε0 k x =>
  DPTheory.Paper15.adaptivePMFPi (DPTheory.Paper15.peelStepPMF score Δ ε0) k x
```

### `DPTheory.Paper15.expProbMeasure` (`def`, L4773)

```lean
def DPTheory.Paper15.expProbMeasure :
ℝ → MeasureTheory.Measure ℝ
:=
fun w => ℙ.withDensity fun t => if 0 < t then ENNReal.ofReal (w * rexp (-(w * t))) else 0
```

### `DPTheory.Paper15.orderedTopKExpEvent` (`def`, L4871)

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

### `DPTheory.Paper15.embedSelected` (`def`, L6086)

```lean
def DPTheory.Paper15.embedSelected :
{d k : ℕ} → (Fin k → Fin d) → (Fin k → ℝ) → Fin d → ℝ
:=
fun {d k} sel z j => ∑ r, if sel r = j then z r else 0
```

### `DPTheory.Paper15.normalizeOrE0` (`def`, L6102)

```lean
def DPTheory.Paper15.normalizeOrE0 :
{d : ℕ} → [NeZero d] → (Fin d → ℝ) → Fin d → ℝ
:=
fun {d} [NeZero d] u =>
  if DPTheory.Paper15.l2Norm u = 0 then Pi.single 0 1 else (DPTheory.Paper15.l2Norm u)⁻¹ • u
```

### `DPTheory.Paper15.extractLastVec` (`def`, L6129)

```lean
def DPTheory.Paper15.extractLastVec :
{d : ℕ} → [NeZero d] → {j : ℕ} → (Fin j → Fin d → ℝ) → Fin d → ℝ
:=
fun {d} [NeZero d] x x_1 =>
  match (motive := (x : ℕ) → (Fin x → Fin d → ℝ) → Fin d → ℝ) x, x_1 with
  | 0, x => Pi.single ⟨0, ⋯⟩ 1
  | n.succ, h => h (Fin.last n)
```

### `DPTheory.Paper15.gsppmInitScore` (`def`, L6171)

```lean
def DPTheory.Paper15.gsppmInitScore :
{d m : ℕ} → ℝ → (Fin m → Fin d → ℝ) → Fin d → ℝ
:=
fun {d m} B0 D j => (↑m)⁻¹ * ∑ i, min (D i j ^ 2) B0
```

### `DPTheory.Paper15.gsppmInitMeasure` (`def`, L6207)

```lean
def DPTheory.Paper15.gsppmInitMeasure :
{d m : ℕ} → [NeZero d] → ℝ → ℝ → (Fin m → Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ)
:=
fun {d m} [NeZero d] B0 ε D =>
  MeasureTheory.Measure.map (fun j => Pi.single j 1)
    (DPTheory.expMechPMF (DPTheory.Paper15.gsppmInitScore B0) (B0 / ↑m) ε D).toMeasure
```

### `DPTheory.Paper15.gsppmApproxStepMeasure` (`def`, L6264)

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
    (peelPMF.toMeasure ⊗ₘ ProbabilityTheory.Kernel.ofFunOfCountable gaussStage)
```

### `DPTheory.Paper15.gsppmPureStepMeasure` (`def`, L6329)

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
    (peelPMF.toMeasure ⊗ₘ ProbabilityTheory.Kernel.ofFunOfCountable lapStage)
```

### `DPTheory.Paper15.gsppmScheduleK` (`def`, L6392)

```lean
def DPTheory.Paper15.gsppmScheduleK :
ℕ → ℕ → ℕ → ℕ
:=
fun s T r => if r = 0 then 1 else if r ≤ T then min s (8 * 4 ^ (r - 1)) else s
```

### `DPTheory.Paper15.gsppmStageKernel` (`def`, L6410)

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

### `DPTheory.Paper15.gsppmEstimator` (`def`, L6432)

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

### `DPTheory.Paper15.pureGsppmStageKernel` (`def`, L6481)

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

### `DPTheory.Paper15.pureGsppmEstimator` (`def`, L6506)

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

### `DPTheory.Paper15.densePowerIterate` (`def`, L6550)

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

### `DPTheory.Paper15.denseWarmStartStepMeasure` (`def`, L6623)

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

### `DPTheory.Paper15.hybridSelScore` (`def`, L6674)

```lean
def DPTheory.Paper15.hybridSelScore :
{d m : ℕ} → ℝ → (Fin 2 → Fin d → ℝ) → (Fin m → Fin d → ℝ) → Fin 2 → ℝ
:=
fun {d m} Bsel cand D r => (↑m)⁻¹ * ∑ i, min (DPTheory.Paper15.dot (cand r) (D i) ^ 2) Bsel
```

### `DPTheory.Paper15.hybridSelMeasure` (`def`, L6712)

```lean
def DPTheory.Paper15.hybridSelMeasure :
{d m : ℕ} → ℝ → ℝ → (Fin 2 → Fin d → ℝ) → (Fin m → Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ)
:=
fun {d m} Bsel ε cand D =>
  MeasureTheory.Measure.map cand
    (DPTheory.expMechPMF (DPTheory.Paper15.hybridSelScore Bsel cand) (Bsel / ↑m) ε D).toMeasure
```

### `DPTheory.Paper15.hybridGsppmStageKernel` (`def`, L6806)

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

### `DPTheory.Paper15.hybridGsppmEstimator` (`def`, L6869)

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

### `DPTheory.Paper15.unifSphereInitMeasure` (`def`, L6930)

```lean
def DPTheory.Paper15.unifSphereInitMeasure :
(d : ℕ) → [NeZero d] → MeasureTheory.Measure (Fin d → ℝ)
:=
fun d [NeZero d] =>
  MeasureTheory.Measure.map DPTheory.Paper15.normalizeOrE0
    (MeasureTheory.Measure.pi fun x => ProbabilityTheory.gaussianReal 0 1)
```

### `DPTheory.Paper15.hybridGsppmRandInitEstimator` (`def`, L7044)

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
  (fun w0_dense =>
      DPTheory.Paper15.hybridGsppmEstimator s T R hs1 hsd hR sz slot B Rrow Bsc Bsel ε δ w0_dense
        X) ∘ₘ
    μ_init
```

### `DPTheory.Paper15.gsppmFloorBatchSizes` (`def`, L9627)

```lean
def DPTheory.Paper15.gsppmFloorBatchSizes :
ℕ → ℕ → ℕ → ℕ
:=
fun n T r =>
  if r = 0 then n / 4
  else if r ≤ T then ⌊↑n / 2 * (3 / 8 * 4⁻¹ ^ (r - 1) + 1 / (2 * ↑T))⌋₊ else n / 4
```

### `DPTheory.Paper15.majorityBallSelectAux` (`def`, L10372)

```lean
def DPTheory.Paper15.majorityBallSelectAux :
{d M : ℕ} → [NeZero d] → ℝ → (k : ℕ) → k ≤ M → (Fin M → Fin d → ℝ) → Fin d → ℝ
:=
fun {d M} [NeZero d] α x x_1 x_2 =>
  Nat.brecOn (motive := fun x => x ≤ M → (Fin M → Fin d → ℝ) → Fin d → ℝ) x
    (DPTheory.Paper15.majorityBallSelectAux._f α) x_1 x_2
```

### `DPTheory.Paper15.majorityBallSelect` (`def`, L10383)

```lean
def DPTheory.Paper15.majorityBallSelect :
{d M : ℕ} → [NeZero d] → ℝ → (Fin M → Fin d → ℝ) → Fin d → ℝ
:=
fun {d M} [NeZero d] α vhat => DPTheory.Paper15.majorityBallSelectAux α M ⋯ vhat
```

### `DPTheory.Paper15.boostedMajorityEstimator` (`def`, L10480)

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

### `DPTheory.Paper15.riemannianSpike` (`def`, L10932)

```lean
def DPTheory.Paper15.riemannianSpike :
{d s : ℕ} → s ≤ d → (Fin (s - 1) → ℝ) → Fin d → ℝ
:=
fun {d s} _hs_le u j =>
  if _h0 : ↑j = 0 then √(1 - DPTheory.Paper15.normSq u)
  else if _hlt : ↑j < s then u ⟨↑j - 1, ⋯⟩ else 0
```

### `DPTheory.Paper15.cosineSqPrior` (`def`, L11226)

```lean
def DPTheory.Paper15.cosineSqPrior :
ℝ → ℝ → ℝ
:=
fun γ t => 1 / γ * Real.cos (π * t / (2 * γ)) ^ 2
```

### `DPTheory.Paper15.cosineSqPriorDeriv` (`def`, L11230)

```lean
def DPTheory.Paper15.cosineSqPriorDeriv :
ℝ → ℝ → ℝ
:=
fun γ t => -(π / γ ^ 2) * Real.cos (π * t / (2 * γ)) * Real.sin (π * t / (2 * γ))
```

### `DPTheory.Paper15.riemannianTangentVec` (`def`, L11356)

```lean
def DPTheory.Paper15.riemannianTangentVec :
{d s : ℕ} → s ≤ d → (Fin (s - 1) → ℝ) → (Fin (s - 1) → ℝ) → Fin d → ℝ
:=
fun {d s} _hs_le u uhat j =>
  if _h0 : ↑j = 0 then -DPTheory.Paper15.dot u (uhat - u) / √(1 - DPTheory.Paper15.normSq u)
  else if hlt : ↑j < s then (uhat - u) ⟨↑j - 1, ⋯⟩ else 0
```

### `DPTheory.Paper15.riemannianUHat` (`def`, L12025)

```lean
def DPTheory.Paper15.riemannianUHat :
{d s : ℕ} → 2 ≤ s → s ≤ d → (Fin d → ℝ) → Fin (s - 1) → ℝ
:=
fun {d s} hs2 hsd vhat =>
  have sgn := if 0 ≤ vhat ⟨0, ⋯⟩ then 1 else -1;
  DPTheory.Paper15.clipL2 (1 / 2) fun k => sgn * vhat ⟨↑k + 1, ⋯⟩
```

### `DPTheory.Paper15.scoreAttackVal` (`def`, L12087)

```lean
def DPTheory.Paper15.scoreAttackVal :
{d s : ℕ} → 2 ≤ s → s ≤ d → ℝ → (Fin (s - 1) → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → ℝ
:=
fun {d s} hs2 hsd θ u x vhat =>
  θ / (1 + θ) * DPTheory.Paper15.dot x (DPTheory.Paper15.riemannianSpike hsd u) *
    DPTheory.Paper15.dot x
      (DPTheory.Paper15.riemannianTangentVec hsd u (DPTheory.Paper15.riemannianUHat hs2 hsd vhat))
```

### `DPTheory.Paper15.cosineSqPrior1D` (`def`, L12135)

```lean
def DPTheory.Paper15.cosineSqPrior1D :
ℝ → MeasureTheory.Measure ℝ
:=
fun γ =>
  ℙ.withDensity fun t =>
    if t ∈ Set.Icc (-γ) γ then ENNReal.ofReal (DPTheory.Paper15.cosineSqPrior γ t) else 0
```

### `DPTheory.Paper15.cosineSqPriorPi` (`def`, L12167)

```lean
def DPTheory.Paper15.cosineSqPriorPi :
(s : ℕ) → ℝ → MeasureTheory.Measure (Fin (s - 1) → ℝ)
:=
fun s γ => MeasureTheory.Measure.pi fun x => DPTheory.Paper15.cosineSqPrior1D γ
```

### `DPTheory.Paper15.scoreLawOrig` (`def`, L12317)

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
  (fun u =>
      (fun X =>
          MeasureTheory.Measure.map
            (fun vhat => DPTheory.Paper15.scoreAttackVal hs2 hsd θ u (X i) vhat) (M X)) ∘ₘ
        MeasureTheory.Measure.pi fun x => P_sample (DPTheory.Paper15.riemannianSpike hsd u)) ∘ₘ
    π_u
```

### `DPTheory.Paper15.scoreLawResamp` (`def`, L12327)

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
  (fun u =>
      (fun p =>
          MeasureTheory.Measure.map
            (fun vhat => DPTheory.Paper15.scoreAttackVal hs2 hsd θ u p.2 vhat) (M p.1)) ∘ₘ
        (MeasureTheory.Measure.pi fun x => P_sample (DPTheory.Paper15.riemannianSpike hsd u)).prod
          (P_sample (DPTheory.Paper15.riemannianSpike hsd u))) ∘ₘ
    π_u
```

### `DPTheory.Paper15.liftedPackingVec` (`def`, L12973)

```lean
def DPTheory.Paper15.liftedPackingVec :
{d : ℕ} → 1 ≤ d → ℝ → (Fin (d - 1) → ℝ) → Fin d → ℝ
:=
fun {d} hd α u j => if h0 : ↑j = 0 then √(1 - 64 * α ^ 2) else 8 * α * u ⟨↑j - 1, ⋯⟩
```

### `DPTheory.Paper15.quarterNetDetectStat` (`def`, L13880)

```lean
def DPTheory.Paper15.quarterNetDetectStat :
{n d N : ℕ} → [NeZero N] → (Fin N → Fin d → ℝ) → ℝ → (Fin n → Fin d → ℝ) → ℝ
:=
fun {n d N} [NeZero N] net B X =>
  Finset.univ.sup' ⋯ fun a => (↑n)⁻¹ * ∑ i, min (DPTheory.Paper15.dot (net a) (X i) ^ 2) B
```

### `DPTheory.Paper15.quarterNetDetectMech` (`def`, L13937)

```lean
def DPTheory.Paper15.quarterNetDetectMech :
{n d N : ℕ} →
  [NeZero N] → (Fin N → Fin d → ℝ) → ℝ → ℝ → ℝ → (Fin n → Fin d → ℝ) → MeasureTheory.Measure Bool
:=
fun {n d N} [NeZero N] net B θ ε X =>
  MeasureTheory.Measure.map (fun t => decide (1 + 7 / 16 * θ ≤ t))
    (DPTheory.Paper15.laplaceMech (DPTheory.Paper15.quarterNetDetectStat net B) (B / (↑n * ε)) X)
```

### `DPTheory.Paper15.tournamentStat` (`def`, L14930)

```lean
def DPTheory.Paper15.tournamentStat :
{d : ℕ} → (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → ℝ
:=
fun {d} u w x =>
  (DPTheory.Paper15.dot u x ^ 2 - DPTheory.Paper15.dot w x ^ 2) /
    (2 * DPTheory.Paper15.sinAngle u w)
```

### `DPTheory.Paper15.tournamentPairAvg` (`def`, L15089)

```lean
def DPTheory.Paper15.tournamentPairAvg :
{n d : ℕ} → ℝ → (Fin d → ℝ) → (Fin d → ℝ) → (Fin n → Fin d → ℝ) → ℝ
:=
fun {n d} B u w X =>
  1 / ↑n * ∑ i, DPTheory.Paper15.clipScalar B (DPTheory.Paper15.tournamentStat u w (X i))
```

### `DPTheory.Paper15.tournamentScore` (`def`, L15094)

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

### `DPTheory.Paper15.risingFact` (`def`, L15601)

```lean
def DPTheory.Paper15.risingFact :
ℝ → ℕ → ℝ
:=
fun a m => ∏ i ∈ Finset.range m, (a + ↑i)
```

### `DPTheory.Paper15.rademacherSign` (`def`, L16356)

```lean
def DPTheory.Paper15.rademacherSign :
Bool → ℝ
:=
fun b => if b = true then 1 else -1
```

### `DPTheory.Paper15.sparseRademacherVec` (`def`, L16593)

```lean
def DPTheory.Paper15.sparseRademacherVec :
{d : ℕ} → ℕ → Finset (Fin d) → (Fin d → Bool) → Fin d → ℝ
:=
fun {d} s S τ j => if j ∈ S then DPTheory.Paper15.rademacherSign (τ j) / √↑s else 0
```

### `DPTheory.Paper15.sparseRademacherOverlapMoment` (`def`, L16597)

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

### `DPTheory.Paper15.sparseRademacherMixtureMeasure` (`def`, L16780)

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

### `DPTheory.Paper15.IsDegLeDTest` (`def`, L16905)

```lean
def DPTheory.Paper15.IsDegLeDTest :
{Ω : Type u_1} → {ι : Type u_2} → [Fintype ι] → (ι → ℕ) → ℕ → (ι → Ω → ℝ) → (Ω → ℝ) → Prop
:=
fun {Ω} {ι} [Fintype ι] deg D φ f => ∃ c, ∀ (ω : Ω), f ω = ∑ α with deg α ≤ D, c α * φ α ω
```

### `DPTheory.Paper15.lowDegProj` (`def`, L16914)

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

### `DPTheory.Paper15.basisE0` (`def`, L17407)

```lean
def DPTheory.Paper15.basisE0 :
Fin 2 → ℝ
:=
fun j => if ↑j = 0 then 1 else 0
```

### `DPTheory.Paper15.basisE1` (`def`, L17410)

```lean
def DPTheory.Paper15.basisE1 :
Fin 2 → ℝ
:=
fun j => if ↑j = 1 then 1 else 0
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (24)

### `DPTheory.Paper15.thm_1_truncSDP_detect_probPureDP` (`theorem`, L3653)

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

### `DPTheory.Paper15.thm_1_detection_margin_separation` (`theorem`, L3716)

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

### `DPTheory.Paper15.thm_2_gsppm_multi_batch_probApproxDP` (`theorem`, L6021)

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

### `DPTheory.Paper15.cor_2_1_pure_gsppm_multi_batch_probPureDP` (`theorem`, L6054)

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

### `DPTheory.Paper15.thm_2_gsppm_end_to_end_probApproxDP` (`theorem`, L6445)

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

### `DPTheory.Paper15.cor_2_1_pure_gsppm_end_to_end_probPureDP` (`theorem`, L6517)

```lean
theorem DPTheory.Paper15.cor_2_1_pure_gsppm_end_to_end_probPureDP :
∀ {n d : ℕ} [inst : NeZero d] (s T : ℕ) (hs1 : 1 ≤ s) (hsd : s ≤ d) (sz : ℕ → ℕ)
  (hsz : ∀ (r : ℕ), 0 < sz r) (slot : (r : Fin (T + 2)) × Fin (sz ↑r) ↪ Fin n) (B : ℕ → ℝ)
  (hB : ∀ (r : ℕ), 0 < B r) {ε : ℝ} (hε : 0 < ε),
  DPTheory.ProbPureDP (DPTheory.Paper15.pureGsppmEstimator s T hs1 hsd sz hsz slot B hB hε)
    DPTheory.HammingAdj ε
```

### `DPTheory.Paper15.cor_2_2_hybrid_gsppm_end_to_end_probApproxDP` (`theorem`, L6881)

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

### `DPTheory.Paper15.cor_2_2_hybrid_gsppm_randInit_probApproxDP` (`theorem`, L7055)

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

### `DPTheory.Paper15.thm_2_gsppm_joint_good_event_trajectory` (`theorem`, L7161)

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

### `DPTheory.Paper15.thm_2_gsppm_estimator_accuracy` (`theorem`, L8778)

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
                                        ↑d * rexp (-(ε * θ * ↑(sz 0) / (8 * B 0 * ↑s))) ≤ β / 20 →
                                          (MeasureTheory.Measure.pi fun x => P_v)
                                                {D |
                                                  ¬∀ (j : Fin d),
                                                      |DPTheory.Paper15.gsppmInitScore (B 0) D j -
                                                            (1 + θ * v j ^ 2)| ≤
                                                        θ / (8 * ↑s)} ≤
                                              ENNReal.ofReal (β / 10) →
                                            (∀ (r : Fin (T + 1)),
                                                2 * ↑d * rexp (-M_gumbel r) ≤ β / (10 * ↑(T + 2))) →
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
                                                              ℝ) ∂DPTheory.Paper15.gsppmEstimator s
                                                                T hs1 hsd sz slot B ε δ ∘ₘ
                                                              P_data,
                                                            DPTheory.Paper15.IsUnitVec vhat) ∧
                                                          (DPTheory.Paper15.gsppmEstimator s T hs1
                                                                  hsd sz slot B ε δ ∘ₘ
                                                                P_data)
                                                              {vhat |
                                                                α <
                                                                  DPTheory.Paper15.sinAngle vhat
                                                                    v} ≤
                                                            ENNReal.ofReal β
```

### `DPTheory.Paper15.thm_2_gsppm_full_rate_estimator_accuracy` (`theorem`, L9748)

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
                                                                    ℝ) ∂DPTheory.Paper15.gsppmEstimator
                                                                      s T hs1 hsd sz slot B ε δ ∘ₘ
                                                                    P_data,
                                                                  DPTheory.Paper15.IsUnitVec vhat) ∧
                                                                (DPTheory.Paper15.gsppmEstimator s T
                                                                        hs1 hsd sz slot B ε δ ∘ₘ
                                                                      P_data)
                                                                    {vhat |
                                                                      α <
                                                                        DPTheory.Paper15.sinAngle
                                                                          vhat v} ≤
                                                                  ENNReal.ofReal β
```

### `DPTheory.Paper15.thm_2_boosted_gsppm_privacy_and_risk` (`theorem`, L10847)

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
                                              ↑d * rexp (-(ε * θ * ↑(sz 0) / (8 * B 0 * ↑s))) ≤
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
                                                      2 * ↑d * rexp (-M_gumbel r) ≤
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
                                                                  (M_boost ∘ₘ P_data)
                                                                        {w |
                                                                          3 * α <
                                                                            DPTheory.Paper15.sinAngle
                                                                              w v} ≤
                                                                      ENNReal.ofReal
                                                                        ((2 * √(β₀ * (1 - β₀))) ^
                                                                          M) ∧
                                                                    ∫ (w : Fin d → ℝ),
                                                                        DPTheory.Paper15.sinSqAngle
                                                                          w v ∂M_boost ∘ₘ P_data ≤
                                                                      10 * α ^ 2
```

### `DPTheory.Paper15.thm_3a_score_attack_sample_lower_bound` (`theorem`, L11636)

```lean
theorem DPTheory.Paper15.thm_3a_score_attack_sample_lower_bound :
∀ {n s : ℕ} {θ ε α : ℝ},
  2 ≤ s →
    0 < θ →
      0 < ε →
        ε ≤ 1 →
          0 < α →
            α ≤ 1 / (16 * π) →
              ∀ (E_A : Fin n → ℝ),
                (1 - √2 / 8) * (↑s - 1) ≤ ∑ i, E_A i →
                  (∀ (i : Fin n),
                      have b := θ / √(1 + θ);
                      have δ₀ := 1 / 100 * ε ^ 2 * α ^ 2 / ↑s;
                      E_A i ≤
                        (rexp ε - 1) * (2 * b * α) + 4 * √2 * b * (δ₀ * Real.log (1 / δ₀)) +
                            2 * b * α * δ₀ +
                          √10 * b * √(↑s * δ₀)) →
                    have δ₀ := 1 / 100 * ε ^ 2 * α ^ 2 / ↑s;
                    δ₀ < 2e-6 ∧
                      δ₀ * Real.log (1 / δ₀) < 1 / 100 * (ε * α) ∧
                        3 * √(1 + θ) * (↑s - 1) / (17.6 * θ * α * ε) ≤ ↑n
```

### `DPTheory.Paper15.thm_3a_score_attack_estimator_lb` (`theorem`, L11807)

```lean
theorem DPTheory.Paper15.thm_3a_score_attack_estimator_lb :
∀ {n d s : ℕ} {θ ε δ α : ℝ},
  2 ≤ s →
    0 < θ →
      0 < ε →
        ε ≤ 1 →
          0 < α →
            α ≤ 1 / (16 * π) →
              0 ≤ δ →
                δ ≤ 1 / 100 * ε ^ 2 * α ^ 2 / ↑s →
                  ∀ {M : (Fin n → Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ)},
                    DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
                      ∀ (μ ν : Fin n → MeasureTheory.Measure ℝ)
                        [∀ (i : Fin n), MeasureTheory.IsProbabilityMeasure (μ i)]
                        [∀ (i : Fin n), MeasureTheory.IsProbabilityMeasure (ν i)],
                        (∀ (i : Fin n) (S : Set ℝ),
                            MeasurableSet S →
                              (μ i) S ≤ ENNReal.ofReal (rexp ε) * (ν i) S + ENNReal.ofReal δ) →
                          (∀ (i : Fin n) (S : Set ℝ),
                              MeasurableSet S →
                                (ν i) S ≤ ENNReal.ofReal (rexp ε) * (μ i) S + ENNReal.ofReal δ) →
                            (∀ (i : Fin n), MeasureTheory.Integrable (fun z => z) (μ i)) →
                              (∀ (i : Fin n), MeasureTheory.Integrable (fun z => z) (ν i)) →
                                (∀ (i : Fin n), MeasureTheory.Integrable (fun z => z ^ 2) (μ i)) →
                                  (∀ (i : Fin n), MeasureTheory.Integrable (fun z => z ^ 2) (ν i)) →
                                    (∀ (i : Fin n), ∫ (z : ℝ), z ∂ν i = 0) →
                                      (have γ := 8 * π * α / √(↑s - 1);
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

### `DPTheory.Paper15.thm_3a_score_attack_coupled_estimator_lb` (`theorem`, L12655)

```lean
theorem DPTheory.Paper15.thm_3a_score_attack_coupled_estimator_lb :
∀ {n d s : ℕ} {θ ε δ α : ℝ} (hs2 : 2 ≤ s) (hsd : s ≤ d),
  0 < θ →
    0 < ε →
      ε ≤ 1 →
        0 < α →
          α ≤ 1 / (16 * π) →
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
                                    (∫ (vhat : Fin d → ℝ),
                                        DPTheory.Paper15.sinSqAngle vhat
                                          v ∂M ∘ₘ MeasureTheory.Measure.pi fun x => P_sample v) ≤
                                      α ^ 2) →
                                (have γ := 8 * π * α / √(↑s - 1);
                                  have π_u := DPTheory.Paper15.cosineSqPriorPi s γ;
                                  MeasureTheory.Integrable
                                    (fun u =>
                                      ∫ (vhat : Fin d → ℝ),
                                        DPTheory.Paper15.normSq
                                          (DPTheory.Paper15.riemannianUHat hs2 hsd vhat -
                                            u) ∂M ∘ₘ
                                          MeasureTheory.Measure.pi fun x =>
                                            P_sample (DPTheory.Paper15.riemannianSpike hsd u))
                                    π_u) →
                                  (have γ := 8 * π * α / √(↑s - 1);
                                    ∀ (i : Fin n),
                                      MeasureTheory.Integrable (fun z => z)
                                        (DPTheory.Paper15.scoreLawOrig hs2 hsd θ
                                          (DPTheory.Paper15.cosineSqPriorPi s γ) P_sample M i)) →
                                    (have γ := 8 * π * α / √(↑s - 1);
                                      MeasureTheory.Integrable (fun z => z)
                                        (DPTheory.Paper15.scoreLawResamp hs2 hsd θ
                                          (DPTheory.Paper15.cosineSqPriorPi s γ) P_sample M)) →
                                      (have γ := 8 * π * α / √(↑s - 1);
                                        ∀ (i : Fin n),
                                          MeasureTheory.Integrable (fun z => z ^ 2)
                                            (DPTheory.Paper15.scoreLawOrig hs2 hsd θ
                                              (DPTheory.Paper15.cosineSqPriorPi s γ) P_sample M
                                              i)) →
                                        (have γ := 8 * π * α / √(↑s - 1);
                                          MeasureTheory.Integrable (fun z => z ^ 2)
                                            (DPTheory.Paper15.scoreLawResamp hs2 hsd θ
                                              (DPTheory.Paper15.cosineSqPriorPi s γ) P_sample M)) →
                                          (have γ := 8 * π * α / √(↑s - 1);
                                            ∫ (z : ℝ),
                                                z ∂DPTheory.Paper15.scoreLawResamp hs2 hsd θ
                                                  (DPTheory.Paper15.cosineSqPriorPi s γ) P_sample
                                                  M =
                                              0) →
                                            (have γ := 8 * π * α / √(↑s - 1);
                                              have π_u := DPTheory.Paper15.cosineSqPriorPi s γ;
                                              have E_err :=
                                                ∫ (u : Fin (s - 1) → ℝ),
                                                  ∫ (vhat : Fin d → ℝ),
                                                    DPTheory.Paper15.normSq
                                                      (DPTheory.Paper15.riemannianUHat hs2 hsd
                                                          vhat -
                                                        u) ∂M ∘ₘ
                                                      MeasureTheory.Measure.pi fun x =>
                                                        P_sample
                                                          (DPTheory.Paper15.riemannianSpike hsd
                                                            u) ∂π_u;
                                              have I_pi :=
                                                ∫ (t : ℝ) in -γ..γ,
                                                  DPTheory.Paper15.cosineSqPriorDeriv γ t ^ 2 /
                                                    DPTheory.Paper15.cosineSqPrior γ t;
                                              ↑s - 1 - √E_err * √((↑s - 1) * I_pi) ≤
                                                ∑ i,
                                                  ∫ (z : ℝ),
                                                    z ∂DPTheory.Paper15.scoreLawOrig hs2 hsd θ π_u
                                                      P_sample M i) →
                                              (have γ := 8 * π * α / √(↑s - 1);
                                                have π_u := DPTheory.Paper15.cosineSqPriorPi s γ;
                                                have E_err :=
                                                  ∫ (u : Fin (s - 1) → ℝ),
                                                    ∫ (vhat : Fin d → ℝ),
                                                      DPTheory.Paper15.normSq
                                                        (DPTheory.Paper15.riemannianUHat hs2 hsd
                                                            vhat -
                                                          u) ∂M ∘ₘ
                                                        MeasureTheory.Measure.pi fun x =>
                                                          P_sample
                                                            (DPTheory.Paper15.riemannianSpike hsd
                                                              u) ∂π_u;
                                                ∫ (z : ℝ),
                                                    z ^
                                                      2 ∂DPTheory.Paper15.scoreLawResamp hs2 hsd θ
                                                      π_u P_sample M ≤
                                                  2 * (θ / √(1 + θ)) ^ 2 * E_err) →
                                                (have γ := 8 * π * α / √(↑s - 1);
                                                  ∀ (i : Fin n),
                                                    ∫ (z : ℝ),
                                                        z ^
                                                          2 ∂DPTheory.Paper15.scoreLawOrig hs2 hsd θ
                                                          (DPTheory.Paper15.cosineSqPriorPi s γ)
                                                          P_sample M i ≤
                                                      2 * (θ / √(1 + θ)) ^ 2 * ↑s) →
                                                  (have γ := 8 * π * α / √(↑s - 1);
                                                    have b := θ / √(1 + θ);
                                                    have δ₀ := 1 / 100 * ε ^ 2 * α ^ 2 / ↑s;
                                                    have T := 2 * √2 * b * Real.log (1 / δ₀);
                                                    (DPTheory.Paper15.scoreLawResamp hs2 hsd θ
                                                          (DPTheory.Paper15.cosineSqPriorPi s γ)
                                                          P_sample M)
                                                        {z | T < |z|} ≤
                                                      ENNReal.ofReal (δ₀ ^ 2)) →
                                                    have γ := 8 * π * α / √(↑s - 1);
                                                    have π_u :=
                                                      DPTheory.Paper15.cosineSqPriorPi s γ;
                                                    have E_err :=
                                                      ∫ (u : Fin (s - 1) → ℝ),
                                                        ∫ (vhat : Fin d → ℝ),
                                                          DPTheory.Paper15.normSq
                                                            (DPTheory.Paper15.riemannianUHat hs2 hsd
                                                                vhat -
                                                              u) ∂M ∘ₘ
                                                            MeasureTheory.Measure.pi fun x =>
                                                              P_sample
                                                                (DPTheory.Paper15.riemannianSpike
                                                                  hsd u) ∂π_u;
                                                    (∀ (i : Fin n) (S : Set ℝ),
                                                        MeasurableSet S →
                                                          (DPTheory.Paper15.scoreLawOrig hs2 hsd θ
                                                                  π_u P_sample M i)
                                                                S ≤
                                                              ENNReal.ofReal (rexp ε) *
                                                                  (DPTheory.Paper15.scoreLawResamp
                                                                      hs2 hsd θ π_u P_sample M)
                                                                    S +
                                                                ENNReal.ofReal δ ∧
                                                            (DPTheory.Paper15.scoreLawResamp hs2 hsd
                                                                  θ π_u P_sample M)
                                                                S ≤
                                                              ENNReal.ofReal (rexp ε) *
                                                                  (DPTheory.Paper15.scoreLawOrig hs2
                                                                      hsd θ π_u P_sample M i)
                                                                    S +
                                                                ENNReal.ofReal δ) ∧
                                                      E_err ≤ 2 * α ^ 2 ∧
                                                        3 * √(1 + θ) * (↑s - 1) /
                                                            (17.6 * θ * α * ε) ≤
                                                          ↑n
```

### `DPTheory.Paper15.thm_3a_pureDP_packing_bound` (`theorem`, L13150)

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
                ↑M_pack * (1 - β) ≤ rexp (↑k * ε)
```

### `DPTheory.Paper15.thm_3b_pureDP_kl_hamming_bound` (`theorem`, L13235)

```lean
theorem DPTheory.Paper15.thm_3b_pureDP_kl_hamming_bound :
∀ {n : ℕ} {X : Type u_1} {β : Type u_2} [inst : DecidableEq X] [inst_1 : MeasurableSpace β]
  {M : (Fin n → X) → MeasureTheory.Measure β} {ε : ℝ},
  DPTheory.ProbPureDP M DPTheory.HammingAdj ε →
    ∀ (D D' : Fin n → X),
      InformationTheory.klDiv (M D) (M D') ≤ ENNReal.ofReal (↑(DPTheory.HammingDist D D') * ε)
```

### `DPTheory.Paper15.thm_3a_truncated_coupling_approxDP_fano` (`theorem`, L13522)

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
                              (M ∘ₘ MeasureTheory.Measure.map Prod.fst (coup a)) (B a)) →
                          ↑M_pack * (1 - β_err - η - δ * ((rexp (↑h_max * ε) - 1) / (rexp ε - 1))) ≤
                            rexp (↑h_max * ε)
```

### `DPTheory.Paper15.thm_3a_packing_fano_sample_lb` (`theorem`, L13630)

```lean
theorem DPTheory.Paper15.thm_3a_packing_fano_sample_lb :
∀ {n d s M_pack : ℕ} (hs2 : 2 ≤ s) (hsd : s ≤ d),
  5 ≤ M_pack →
    ∀ {θ ε δ α : ℝ},
      0 < θ →
        0 < ε →
          0 ≤ δ →
            0 < α →
              α ≤ 1 / (16 * π) →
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
                                              v_a ∂M ∘ₘ
                                              MeasureTheory.Measure.map Prod.fst (coup a) ≤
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

### `DPTheory.Paper15.thm_3b_quarterNet_detect_probPureDP` (`theorem`, L13944)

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

### `DPTheory.Paper15.thm_3b_quarterNet_detect_covered` (`theorem`, L14150)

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
                                (DPTheory.Paper15.quarterNetDetectMech net
                                          (DPTheory.Paper15.truncB θ) θ ε ∘ₘ
                                        P0_data)
                                      {true} ≤
                                    ENNReal.ofReal β ∧
                                  (DPTheory.Paper15.quarterNetDetectMech net
                                          (DPTheory.Paper15.truncB θ) θ ε ∘ₘ
                                        P1_data)
                                      {false} ≤
                                    ENNReal.ofReal β
```

### `DPTheory.Paper15.thm_3b_binary_testing_forward_kl_lb` (`theorem`, L14870)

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
                  (M ∘ₘ MeasureTheory.Measure.map Prod.fst coup) {true} ≤ ENNReal.ofReal β →
                    (M ∘ₘ MeasureTheory.Measure.map Prod.snd coup) {false} ≤ ENNReal.ofReal β →
                      ∫⁻ (p : (Fin n → Fin d → ℝ) × (Fin n → Fin d → ℝ)),
                            ↑(DPTheory.HammingDist p.1 p.2) ∂coup ≤
                          ENNReal.ofReal (↑n * θ / 2) →
                        InformationTheory.klDiv (M ∘ₘ MeasureTheory.Measure.map Prod.fst coup)
                              (M ∘ₘ MeasureTheory.Measure.map Prod.snd coup) ≤
                            ENNReal.ofReal (↑n * θ ^ 2 / 4) →
                          ENNReal.ofReal (1 / 6 * Real.log (1 / β)) ≤
                              InformationTheory.klDiv (M ∘ₘ MeasureTheory.Measure.map Prod.fst coup)
                                (M ∘ₘ MeasureTheory.Measure.map Prod.snd coup) ∧
                            1 / 3 * Real.log (1 / β) / (θ * ε) ≤ ↑n ∧
                              2 / 3 * Real.log (1 / β) / θ ^ 2 ≤ ↑n
```

### `DPTheory.Paper15.thm_3b_tournament_probPureDP` (`theorem`, L15163)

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

### `DPTheory.Paper15.thm_3b_tournament_separation_and_utility` (`theorem`, L15177)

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
                                        (↑N * rexp (-(ε * (7 / 16 * θ * α) / (2 * (2 * B / ↑n)))))
```

## 3. Compiled Non-Vacuity Witnesses (21)

### `DPTheory.Paper15.nonvac_thm_1_truncSDP_detect` (`theorem`, L17430)

```lean
theorem DPTheory.Paper15.nonvac_thm_1_truncSDP_detect :
DPTheory.ProbPureDP
  (DPTheory.Paper15.truncSDPDetectMech (DPTheory.Paper15.truncDetectStat 1 8 4) 8 (1 / 2) 1)
  DPTheory.HammingAdj 1
```

### `DPTheory.Paper15.nonvac_thm_1_truncSDP_detect_s2` (`theorem`, L17444)

```lean
theorem DPTheory.Paper15.nonvac_thm_1_truncSDP_detect_s2 :
DPTheory.ProbPureDP
  (DPTheory.Paper15.truncSDPDetectMech (DPTheory.Paper15.truncDetectStat 2 8 4) 8 (1 / 2) 1)
  DPTheory.HammingAdj 1
```

### `DPTheory.Paper15.nonvac_lemma_4_1_minkowski` (`theorem`, L17458)

```lean
theorem DPTheory.Paper15.nonvac_lemma_4_1_minkowski :
DPTheory.Paper15.l2Norm (DPTheory.Paper15.restrictVec {0} DPTheory.Paper15.basisE0) ≥ 1 ∧
  DPTheory.Paper15.l2Norm (DPTheory.Paper15.restrictVec {0}ᶜ DPTheory.Paper15.basisE0) ≤ 0
```

### `DPTheory.Paper15.nonvac_lemma_4_1_minkowski_swap` (`theorem`, L17473)

```lean
theorem DPTheory.Paper15.nonvac_lemma_4_1_minkowski_swap :
have v := fun j => if ↑j = 0 then 4 / 5 else 3 / 5;
{0} ≠ {1} ∧
  DPTheory.Paper15.l2Norm (DPTheory.Paper15.restrictVec {1} v) ≥
    DPTheory.Paper15.l2Norm (DPTheory.Paper15.restrictVec {0} v) - 2 * √↑1 * (2 / 5) / 1
```

### `DPTheory.Paper15.nonvac_thm_2_gsppm_end_to_end` (`theorem`, L17501)

```lean
theorem DPTheory.Paper15.nonvac_thm_2_gsppm_end_to_end :
let sz := fun x => 2;
have slot := { toFun := fun p => ⟨2 * ↑p.fst + ↑p.snd, ⋯⟩, inj' := ⋯ };
DPTheory.ProbApproxDP
  (DPTheory.Paper15.gsppmEstimator 2 1 DPTheory.Paper15.nonvac_thm_2_gsppm_end_to_end._proof_8 ⋯ sz
    slot (fun x => 4) (1 / 2) (1 / 10))
  DPTheory.HammingAdj (1 / 2) (1 / 10)
```

### `DPTheory.Paper15.nonvac_cor_2_1_pure_gsppm_end_to_end` (`theorem`, L17525)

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

### `DPTheory.Paper15.nonvac_cor_2_2_hybrid_gsppm_end_to_end` (`theorem`, L17551)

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

### `DPTheory.Paper15.nonvac_cor_2_2_hybrid_randInit` (`theorem`, L17576)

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

### `DPTheory.Paper15.nonvac_gsppm_rate_budget` (`theorem`, L17603)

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

### `DPTheory.Paper15.nonvac_thm_2_gsppm_batch` (`theorem`, L17629)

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
  (peelPMF D).toMeasure ⊗ₘ ProbabilityTheory.Kernel.ofFunOfCountable (gaussStage D);
(∀ (D : Fin 8 → Fin 2 → ℝ),
    ∀ sel ∈ (peelPMF D).support, Function.Injective sel ∧ #(Finset.image sel Finset.univ) = 2) ∧
  DPTheory.ProbZCDP batchMech DPTheory.HammingAdj ((1 / 2) ^ 2 / (16 * Real.log (1 / (1 / 10)))) ∧
    DPTheory.ProbApproxDP batchMech DPTheory.HammingAdj (1 / 2) (1 / 10)
```

### `DPTheory.Paper15.nonvac_thm_3a_score_attack` (`theorem`, L17656)

```lean
theorem DPTheory.Paper15.nonvac_thm_3a_score_attack :
1 / 100 * 1 ^ 2 * (1 / 64) ^ 2 / 2 < 2e-6 ∧ 3 * √(1 + 1) * (2 - 1) / (17.6 * 1 * (1 / 64) * 1) ≤ 100
```

### `DPTheory.Paper15.nonvac_thm_3a_score_attack_bridge` (`theorem`, L17699)

```lean
theorem DPTheory.Paper15.nonvac_thm_3a_score_attack_bridge :
have π_u := DPTheory.Paper15.cosineSqPriorPi 2 (1 / 2);
have P_sample := fun v => MeasureTheory.Measure.dirac v;
have M := DPTheory.Paper15.gsppmInitMeasure 4 1;
have μ0 := DPTheory.Paper15.scoreLawOrig ⋯ ⋯ 1 π_u P_sample M 0;
have ν0 := DPTheory.Paper15.scoreLawResamp ⋯ ⋯ 1 π_u P_sample M;
MeasureTheory.IsProbabilityMeasure μ0 ∧
  MeasureTheory.IsProbabilityMeasure ν0 ∧
    (∀ (S : Set ℝ), MeasurableSet S → μ0 S ≤ ENNReal.ofReal (rexp 1) * ν0 S + ENNReal.ofReal 0) ∧
      ∀ (S : Set ℝ), MeasurableSet S → ν0 S ≤ ENNReal.ofReal (rexp 1) * μ0 S + ENNReal.ofReal 0
```

### `DPTheory.Paper15.nonvac_thm_3a_score_attack_bridge_twoAtom` (`theorem`, L17777)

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
    (∀ (S : Set ℝ), MeasurableSet S → μ0 S ≤ ENNReal.ofReal (rexp 1) * ν0 S + ENNReal.ofReal 0) ∧
      (∀ (S : Set ℝ), MeasurableSet S → ν0 S ≤ ENNReal.ofReal (rexp 1) * μ0 S + ENNReal.ofReal 0) ∧
        (P_atom.prod P_atom) {p | p.1 ≠ p.2} = ENNReal.ofReal (1 / 2) ∧
          ENNReal.ofReal (1 / 2) <
              (M ![DPTheory.Paper15.basisE0, DPTheory.Paper15.basisE0]) {DPTheory.Paper15.basisE0} ∧
            (M ![DPTheory.Paper15.basisE1, DPTheory.Paper15.basisE0]) {DPTheory.Paper15.basisE0} =
                ENNReal.ofReal (1 / 2) ∧
              DPTheory.Paper15.scoreAttackVal ⋯ ⋯ 1 (fun x => 1 / 4) DPTheory.Paper15.basisE1
                  DPTheory.Paper15.basisE1 =
                1 / 32
```

### `DPTheory.Paper15.nonvac_thm_3b_tournament` (`theorem`, L17929)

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

### `DPTheory.Paper15.nonvac_thm_3b_quarterNet_detect` (`theorem`, L17944)

```lean
theorem DPTheory.Paper15.nonvac_thm_3b_quarterNet_detect :
have net := fun a => if ↑a = 0 then DPTheory.Paper15.basisE0 else DPTheory.Paper15.basisE1;
DPTheory.ProbPureDP (DPTheory.Paper15.quarterNetDetectMech net 8 (1 / 2) 1) DPTheory.HammingAdj 1
```

### `DPTheory.Paper15.nonvac_thm_3b_tournament_utility` (`theorem`, L17954)

```lean
theorem DPTheory.Paper15.nonvac_thm_3b_tournament_utility :
have net := fun a => if ↑a = 0 then DPTheory.Paper15.basisE0 else DPTheory.Paper15.basisE1;
let elig := fun a => if ↑a = 0 then {1} else {0};
have helig := ⋯;
have X := fun x => DPTheory.Paper15.basisE0;
have ceil := 2 * rexp (-(1 * (7 / 16 * 1 * (1 / 5)) / (2 * (2 * 4 / 400))));
1 / 5 < DPTheory.Paper15.sinAngle (net 1) DPTheory.Paper15.basisE0 ∧
  ceil < 1 / 2 ∧
    1 / 16 * 1 * (1 / 5) ≤ DPTheory.Paper15.tournamentScore 4 net elig helig X 0 ∧
      DPTheory.Paper15.tournamentScore 4 net elig helig X 1 ≤ -(3 / 8) * 1 * (1 / 5) ∧
        (DPTheory.expMechPMF (DPTheory.Paper15.tournamentScore 4 net elig helig) (2 * 4 / 400) 1
                X).toMeasure
            {a | 1 / 5 < DPTheory.Paper15.sinAngle (net a) DPTheory.Paper15.basisE0} ≤
          ENNReal.ofReal ceil
```

### `DPTheory.Paper15.nonvac_bool_forward_kl_uniform` (`theorem`, L18041)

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

### `DPTheory.Paper15.nonvac_thm_3c_low_degree_poly` (`theorem`, L18072)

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
have r := 2 * rexp 1 * 1 * (1 / 100) ^ 2 * 2 ^ 2 / min (1 ^ 2) 2;
0 < ∫ (ω : Ω), (f ω - ∫ (ω' : Ω), f ω' ∂P₀) ^ 2 ∂P₀ ∧
  |∫ (ω : Ω), f ω ∂DPTheory.Paper15.sparseRademacherMixtureMeasure 1 P_v - ∫ (ω : Ω), f ω ∂P₀| /
      √(∫ (ω : Ω), (f ω - ∫ (ω' : Ω), f ω' ∂P₀) ^ 2 ∂P₀) ≤
    √(r / (1 - r))
```

### `DPTheory.Paper15.nonvac_thm_3c_low_degree_poly_complete_span` (`theorem`, L18356)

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
have r := 2 * rexp 1 * 1 * (1 / 100) ^ 2 * 2 ^ 2 / min (1 ^ 2) 2;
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

### `DPTheory.Paper15.nonvac_thm_3c_low_degree` (`theorem`, L18738)

```lean
theorem DPTheory.Paper15.nonvac_thm_3c_low_degree :
have r := 2 * rexp 1 * 1 * (1 / 100) ^ 2 * 4 ^ 2 / min (10 ^ 2) 100;
r < 1 ∧
  ∑ m ∈ Finset.Icc 1 (4 / 2),
      DPTheory.Paper15.risingFact (1 / 2) m / ↑m.factorial * (2 * ↑m) ^ m * (1 / 100) ^ (2 * m) *
          (10 ^ 2)⁻¹ ^ m *
        (10 ^ 2 / 100 + ↑m) ^ m ≤
    r / (1 - r)
```

### `DPTheory.Paper15.nonvac_rem_3_1_subsampling` (`theorem`, L18759)

```lean
theorem DPTheory.Paper15.nonvac_rem_3_1_subsampling :
let Subsets := { S // #S = 2 };
have hcard_pos := DPTheory.Paper15.nonvac_rem_3_1_subsampling._proof_1;
have unifSub := PMF.ofFintype (fun x => (↑(Fintype.card Subsets))⁻¹) ⋯;
have subMech := fun D => PMF.map (fun S i => if i ∈ ↑S then some (D i) else none) unifSub;
(0 < 2 / 4 ∧ 2 / 4 < 1) ∧
  DPTheory.ProbApproxDP (fun D => (subMech D).toMeasure) DPTheory.HammingAdj 0 (2 / 4)
```

## 4. Negative-Control / Anti-Gaming Theorems (6)

### `DPTheory.Paper15.truncSDP_s1_interior_counterexample` (`theorem`, L3125)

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

### `DPTheory.Paper15.poly_regime_necessary_counterexample` (`theorem`, L15448)

```lean
theorem DPTheory.Paper15.poly_regime_necessary_counterexample :
∀ {d : ℕ} {n : ℝ}, rexp (2 * ↑d) ≤ n → 2 ^ d ≤ n
```

### `DPTheory.Paper15.poly_regime_necessary_counterexample_full` (`theorem`, L15469)

```lean
theorem DPTheory.Paper15.poly_regime_necessary_counterexample_full :
∀ {d s : ℕ} {C n : ℝ},
  1 ≤ s →
    s ≤ d →
      0 < C →
        rexp (2 * ↑d) ≤ n →
          n ≤ C * ↑s * Real.log ↑d / rexp (-↑d) ^ 2 + 1 →
            have θ := rexp (-↑d);
            ↑(d.choose s) ≤ 2 ^ d ∧
              2 ^ d ≤ n ∧ n * θ ^ 2 / ↑s ^ 2 ≤ C * Real.log ↑d / ↑s + rexp (-2 * ↑d) / ↑s ^ 2
```

### `DPTheory.Paper15.poly_regime_necessary_counterexample_vanishing` (`theorem`, L15498)

```lean
theorem DPTheory.Paper15.poly_regime_necessary_counterexample_vanishing :
∀ {C : ℝ},
  1 ≤ C →
    have s := fun d => ⌊↑d ^ (1 / 3)⌋₊;
    have θ := fun d => rexp (-↑d);
    have n := fun d => ↑⌈C * ↑(s d) * Real.log ↑d / θ d ^ 2⌉₊;
    (∀ᶠ (d : ℕ) in Filter.atTop, ↑(d.choose (s d)) ≤ 2 ^ d ∧ 2 ^ d ≤ n d) ∧
      Filter.Tendsto (fun d => n d * θ d ^ 2 / ↑(s d) ^ 2) Filter.atTop (nhds 0)
```

### `DPTheory.Paper15.neg_control_unnoised_truncDetect_not_dp` (`theorem`, L18783)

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

### `DPTheory.Paper15.neg_control_unnoised_powerIterate_not_zcdp` (`theorem`, L18869)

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

## 5. Index of Remaining Public Declarations (277)

| Line | Kind | Declaration |
|---:|---|---|
| L310 | `def` | `DPTheory.Paper15.l1Norm` |
| L327 | `theorem` | `DPTheory.Paper15.dot_comm` |
| L331 | `theorem` | `DPTheory.Paper15.dot_self` |
| L335 | `theorem` | `DPTheory.Paper15.normSq_nonneg` |
| L338 | `theorem` | `DPTheory.Paper15.l2Norm_nonneg` |
| L341 | `theorem` | `DPTheory.Paper15.l2Norm_sq` |
| L344 | `theorem` | `DPTheory.Paper15.IsUnitVec.l2Norm_eq_one` |
| L348 | `theorem` | `DPTheory.Paper15.normSq_neg` |
| L352 | `theorem` | `DPTheory.Paper15.dot_neg_left` |
| L356 | `theorem` | `DPTheory.Paper15.dot_neg_right` |
| L359 | `theorem` | `DPTheory.Paper15.dot_smul_left` |
| L364 | `theorem` | `DPTheory.Paper15.dot_add_left` |
| L369 | `theorem` | `DPTheory.Paper15.dot_sub_left` |
| L374 | `theorem` | `DPTheory.Paper15.normSq_smul` |
| L379 | `theorem` | `DPTheory.Paper15.normSq_add` |
| L385 | `theorem` | `DPTheory.Paper15.normSq_sub` |
| L391 | `theorem` | `DPTheory.Paper15.dot_sq_le_normSq_mul` |
| L397 | `theorem` | `DPTheory.Paper15.abs_dot_le_l2Norm_mul` |
| L405 | `theorem` | `DPTheory.Paper15.l2Norm_add_le` |
| L413 | `theorem` | `DPTheory.Paper15.l2Norm_sub_le` |
| L420 | `theorem` | `DPTheory.Paper15.l1Norm_le_sqrt_mul_l2Norm` |
| L460 | `def` | `DPTheory.Paper15.frobNormSq` |
| L463 | `def` | `DPTheory.Paper15.frobNorm` |
| L482 | `theorem` | `DPTheory.Paper15.quadForm_outerProd` |
| L490 | `theorem` | `DPTheory.Paper15.frobNormSq_nonneg` |
| L493 | `theorem` | `DPTheory.Paper15.frobNorm_nonneg` |
| L496 | `theorem` | `DPTheory.Paper15.frobNorm_sq` |
| L499 | `theorem` | `DPTheory.Paper15.abs_frobInner_le_frobNorm_mul` |
| L517 | `theorem` | `DPTheory.Paper15.frobNorm_add_le` |
| L535 | `theorem` | `DPTheory.Paper15.outerProd_mem_Ks` |
| L568 | `theorem` | `DPTheory.Paper15.sinSqAngle_nonneg` |
| L575 | `theorem` | `DPTheory.Paper15.sinSqAngle_comm` |
| L578 | `theorem` | `DPTheory.Paper15.sinAngle_comm` |
| L581 | `theorem` | `DPTheory.Paper15.sinAngle_nonneg` |
| L584 | `theorem` | `DPTheory.Paper15.sinAngle_sq` |
| L588 | `theorem` | `DPTheory.Paper15.sinAngle_neg_left` |
| L591 | `theorem` | `DPTheory.Paper15.frobNormSq_outerProd_sub` |
| L617 | `theorem` | `DPTheory.Paper15.sinAngle_triangle` |
| L639 | `theorem` | `DPTheory.Paper15.normSq_sub_eq_radial_add_sinSqAngle` |
| L655 | `theorem` | `DPTheory.Paper15.sinAngle_normalize_le_l2Norm_sub` |
| L672 | `theorem` | `DPTheory.Paper15.abs_clipScalar_le` |
| L679 | `theorem` | `DPTheory.Paper15.clipScalar_eq_self` |
| L688 | `theorem` | `DPTheory.Paper15.l2Norm_clipL2_le` |
| L703 | `theorem` | `DPTheory.Paper15.clipL2_eq_self` |
| L718 | `theorem` | `DPTheory.Paper15.quadForm_clipL2_le` |
| L767 | `theorem` | `DPTheory.Paper15.laplacePDFReal_pos` |
| L771 | `theorem` | `DPTheory.Paper15.measurable_laplacePDFReal` |
| L776 | `theorem` | `DPTheory.Paper15.integral_Ioi_exp_neg_mul` |
| L809 | `theorem` | `DPTheory.Paper15.integral_laplacePDFReal` |
| L852 | `theorem` | `DPTheory.Paper15.isProbabilityMeasure_laplaceMeasure` |
| L879 | `theorem` | `DPTheory.Paper15.laplaceMech_probPureDP` |
| L915 | `theorem` | `DPTheory.Paper15.laplaceMeasure_abs_tail_eq` |
| L977 | `theorem` | `DPTheory.Paper15.laplaceMeasure_eq_map_add` |
| L996 | `theorem` | `DPTheory.Paper15.laplaceMeasure_translated_abs_tail_eq` |
| L1008 | `theorem` | `DPTheory.Paper15.measurable_laplaceMech` |
| L1033 | `theorem` | `DPTheory.Paper15.measurable_l2Norm` |
| L1038 | `theorem` | `DPTheory.Paper15.measurable_l2LaplaceWeight` |
| L1043 | `theorem` | `DPTheory.Paper15.l2LaplaceWeight_pos` |
| L1052 | `theorem` | `DPTheory.Paper15.integrable_l2LaplaceWeight` |
| L1118 | `theorem` | `DPTheory.Paper15.l2LaplaceNormConst_pos` |
| L1162 | `theorem` | `DPTheory.Paper15.isProbabilityMeasure_l2BallLaplaceMeasure` |
| L1186 | `theorem` | `DPTheory.Paper15.measurable_l2BallLaplaceMech` |
| L1206 | `theorem` | `DPTheory.Paper15.l2BallLaplaceMech_probPureDP` |
| L1277 | `theorem` | `DPTheory.Paper15.renyiDiv_prod_le_add` |
| L1361 | `theorem` | `DPTheory.Paper15.renyiDiv_map_equiv` |
| L1410 | `theorem` | `DPTheory.Paper15.renyiDiv_pi_le_sum` |
| L1447 | `theorem` | `DPTheory.Paper15.instIsProbabilityMeasureGaussianVecMech` |
| L1452 | `theorem` | `DPTheory.Paper15.gaussianVecMech_probZCDP` |
| L1482 | `theorem` | `DPTheory.Paper15.gaussianVecMech_eq_map_add` |
| L1502 | `theorem` | `DPTheory.Paper15.measurable_gaussianVecMech` |
| L1533 | `theorem` | `DPTheory.Paper15.hasDerivAt_cosh_real` |
| L1543 | `theorem` | `DPTheory.Paper15.hasDerivAt_sinh_real` |
| L1553 | `theorem` | `DPTheory.Paper15.log_cosh_sub_le_half_sq_sub` |
| L1604 | `theorem` | `DPTheory.Paper15.ProbPureDP.toProbZCDP` |
| L1768 | `theorem` | `DPTheory.Paper15.ProbZCDP.toProbApproxDP` |
| L1942 | `theorem` | `DPTheory.Paper15.ProbZCDP.toProbPureDP_zero` |
| L1951 | `theorem` | `DPTheory.Paper15.ProbZCDP.toProbApproxDP_nonneg` |
| L1965 | `theorem` | `DPTheory.Paper15.ProbZCDP.prod_comp` |
| L1981 | `theorem` | `DPTheory.Paper15.ProbZCDP.adaptive_pmf_compProd` |
| L2141 | `theorem` | `DPTheory.Paper15.ProbZCDP.adaptive_pmf_pi` |
| L2249 | `theorem` | `DPTheory.Paper15.ProbZCDP.adaptive_pmf_pi_lt` |
| L2300 | `theorem` | `DPTheory.Paper15.ProbPureDP.adaptive_pmf_compProd` |
| L2333 | `theorem` | `DPTheory.Paper15.ProbPureDP.adaptive_pmf_pi_lt` |
| L2446 | `theorem` | `DPTheory.Paper15.ProbPureDP.adaptive_parallel_pi` |
| L2538 | `theorem` | `DPTheory.Paper15.ProbApproxDP.adaptive_parallel_pi` |
| L2661 | `def` | `DPTheory.Paper15.stdGaussPDF` |
| L2665 | `def` | `DPTheory.Paper15.stdGaussTail` |
| L2669 | `theorem` | `DPTheory.Paper15.stdGaussPDF_pos` |
| L2674 | `theorem` | `DPTheory.Paper15.stdGaussPDF_eq_gaussianPDFReal` |
| L2679 | `theorem` | `DPTheory.Paper15.hasDerivAt_stdGaussPDF` |
| L2688 | `theorem` | `DPTheory.Paper15.integrable_stdGaussPDF` |
| L2693 | `theorem` | `DPTheory.Paper15.integrable_sq_mul_stdGaussPDF` |
| L2719 | `theorem` | `DPTheory.Paper15.tendsto_mul_stdGaussPDF_atTop` |
| L2752 | `theorem` | `DPTheory.Paper15.integral_Ioi_sq_mul_stdGaussPDF` |
| L2781 | `theorem` | `DPTheory.Paper15.mills_ratio_lower_bound` |
| L2844 | `theorem` | `DPTheory.Paper15.lemma_3_1_gauss_trunc` |
| L3013 | `theorem` | `DPTheory.Paper15.truncB_bounds` |
| L3090 | `theorem` | `DPTheory.Paper15.truncB_H1_bias_lt` |
| L3173 | `theorem` | `DPTheory.Paper15.psd_entry_sq_le_diag_mul` |
| L3235 | `theorem` | `DPTheory.Paper15.inKs_outer_radius` |
| L3277 | `theorem` | `DPTheory.Paper15.inKs_inner_ball` |
| L3376 | `theorem` | `DPTheory.Paper15.truncObj_concave_and_lipschitz` |
| L3490 | `theorem` | `DPTheory.Paper15.detectSet_nonempty` |
| L3511 | `theorem` | `DPTheory.Paper15.detectSet_isPSD` |
| L3523 | `theorem` | `DPTheory.Paper15.truncDetectStat_sensitivity` |
| L3606 | `theorem` | `DPTheory.Paper15.approxSolver_sensitivity` |
| L3685 | `theorem` | `DPTheory.Paper15.bousquet_rescaling_amgm` |
| L3742 | `theorem` | `DPTheory.Paper15.thm_1_laplace_tail_bound` |
| L3779 | `theorem` | `DPTheory.Paper15.truncDetectStat_corruption_robustness` |
| L3807 | `theorem` | `DPTheory.Paper15.thm_1_truncSDP_detect_accuracy` |
| L4007 | `theorem` | `DPTheory.Paper15.normSq_restrictVec` |
| L4019 | `theorem` | `DPTheory.Paper15.topK_normSq_ge_ratio` |
| L4126 | `theorem` | `DPTheory.Paper15.lemma_4_1_minkowski_tail` |
| L4182 | `theorem` | `DPTheory.Paper15.lemma_4_1_minkowski_swapping` |
| L4316 | `theorem` | `DPTheory.Paper15.gsppm_batch_weights_sum_lt_one` |
| L4341 | `theorem` | `DPTheory.Paper15.gsppm_powerIterate_sensitivity` |
| L4386 | `theorem` | `DPTheory.Paper15.gsppm_zcdp_budget_lt_eps` |
| L4419 | `theorem` | `DPTheory.Paper15.expPartitionSubset_pos` |
| L4450 | `theorem` | `DPTheory.Paper15.expMechSubsetPMF_apply_mem` |
| L4456 | `theorem` | `DPTheory.Paper15.expMechSubsetPMF_apply_notMem` |
| L4461 | `theorem` | `DPTheory.Paper15.expMechSubsetPMF_mem_support_iff` |
| L4473 | `theorem` | `DPTheory.Paper15.expMechSubsetPMF_probPureDP` |
| L4530 | `theorem` | `DPTheory.Paper15.remainingIndices_nonempty` |
| L4558 | `theorem` | `DPTheory.Paper15.peelNoReplPMF_support_injective` |
| L4602 | `theorem` | `DPTheory.Paper15.peelNoReplPMF_support_card_eq` |
| L4611 | `theorem` | `DPTheory.Paper15.peelNoReplPMF_no_repeats_d2_k2` |
| L4621 | `theorem` | `DPTheory.Paper15.peelNoReplPMF_probPureDP` |
| L4637 | `theorem` | `DPTheory.Paper15.peelNoReplPMF_probZCDP` |
| L4655 | `def` | `DPTheory.Paper15.plackettLuceWeight` |
| L4662 | `theorem` | `DPTheory.Paper15.peelNoReplPMF_apply_eq_plackettLuce` |
| L4777 | `theorem` | `DPTheory.Paper15.measurable_expProbDensity` |
| L4783 | `theorem` | `DPTheory.Paper15.expProbMeasure_Ioi` |
| L4801 | `theorem` | `DPTheory.Paper15.isProbabilityMeasure_expProbMeasure` |
| L4818 | `theorem` | `DPTheory.Paper15.lintegral_pi_update_coord` |
| L4880 | `theorem` | `DPTheory.Paper15.measurableSet_orderedTopKExpEvent` |
| L4903 | `theorem` | `DPTheory.Paper15.competingExp_orderedTopK_measure` |
| L5137 | `theorem` | `DPTheory.Paper15.gumbel_topK_order_law_eq_peelNoReplPMF` |
| L5199 | `theorem` | `DPTheory.Paper15.gsppm_batch_probZCDP_and_probApproxDP` |
| L5306 | `theorem` | `DPTheory.Paper15.gsppm_pure_batch_probPureDP` |
| L5372 | `theorem` | `DPTheory.Paper15.gsppm_ratio_cancel` |
| L5417 | `theorem` | `DPTheory.Paper15.gsppm_doubling_step` |
| L5519 | `theorem` | `DPTheory.Paper15.thm_2_gsppm_final_refinement` |
| L5566 | `theorem` | `DPTheory.Paper15.dual_geom_batch_weights_sum_lt_one` |
| L5591 | `theorem` | `DPTheory.Paper15.dual_geom_reverse_weight_lower` |
| L5646 | `theorem` | `DPTheory.Paper15.dense_step_zcdp_budget_lt_eps` |
| L5679 | `theorem` | `DPTheory.Paper15.dense_power_iteration_recurrence` |
| L5733 | `theorem` | `DPTheory.Paper15.majority_ball_consensus_boosting` |
| L5782 | `theorem` | `DPTheory.Paper15.open_window_exact_thresholds` |
| L5844 | `theorem` | `DPTheory.Paper15.open_window_sum_ratio_peak` |
| L5967 | `theorem` | `DPTheory.Paper15.disjoint_batch_hamming_split` |
| L6092 | `theorem` | `DPTheory.Paper15.measurable_embedSelected` |
| L6107 | `theorem` | `DPTheory.Paper15.normalizeOrE0_isUnitVec` |
| L6120 | `theorem` | `DPTheory.Paper15.measurable_normalizeOrE0` |
| L6135 | `theorem` | `DPTheory.Paper15.measurable_extractLastVec` |
| L6141 | `theorem` | `DPTheory.Paper15.exists_disjoint_slot_of_sum_le` |
| L6176 | `theorem` | `DPTheory.Paper15.gsppmInitScore_sensitivity` |
| L6213 | `theorem` | `DPTheory.Paper15.isProbabilityMeasure_gsppmInitMeasure` |
| L6219 | `theorem` | `DPTheory.Paper15.gsppmInitMeasure_probPureDP` |
| L6230 | `theorem` | `DPTheory.Paper15.measurable_powerIterate_vec` |
| L6241 | `theorem` | `DPTheory.Paper15.measurable_peelNoRepl_powerIterate` |
| L6279 | `theorem` | `DPTheory.Paper15.measurable_embedNorm` |
| L6283 | `theorem` | `DPTheory.Paper15.isProbabilityMeasure_gsppmApproxStepMeasure` |
| L6297 | `theorem` | `DPTheory.Paper15.measurable_gsppmApproxStepMeasure` |
| L6343 | `theorem` | `DPTheory.Paper15.isProbabilityMeasure_gsppmPureStepMeasure` |
| L6358 | `theorem` | `DPTheory.Paper15.measurable_gsppmPureStepMeasure` |
| L6400 | `theorem` | `DPTheory.Paper15.gsppmScheduleK_bounds` |
| L6424 | `theorem` | `DPTheory.Paper15.instIsMarkovKernelGsppmStage` |
| L6496 | `theorem` | `DPTheory.Paper15.instIsMarkovKernelPureGsppmStage` |
| L6556 | `theorem` | `DPTheory.Paper15.densePowerIterate_sensitivity` |
| L6632 | `theorem` | `DPTheory.Paper15.denseWarmStartStep_probApproxDP` |
| L6680 | `theorem` | `DPTheory.Paper15.hybridSelScore_sensitivity` |
| L6717 | `theorem` | `DPTheory.Paper15.hybridSelMeasure_probPureDP` |
| L6729 | `theorem` | `DPTheory.Paper15.measurable_denseWarmStartStepMeasure` |
| L6753 | `theorem` | `DPTheory.Paper15.measurable_hybridSelMeasure` |
| L6840 | `theorem` | `DPTheory.Paper15.isProbabilityMeasure_denseWarmStartStepMeasure` |
| L6850 | `theorem` | `DPTheory.Paper15.isProbabilityMeasure_hybridSelMeasure` |
| L6856 | `theorem` | `DPTheory.Paper15.instIsMarkovKernelHybridGsppmStage` |
| L6934 | `theorem` | `DPTheory.Paper15.isProbabilityMeasure_unifSphereInitMeasure` |
| L7018 | `theorem` | `DPTheory.Paper15.measurable_hybridGsppmEstimator_init` |
| L7102 | `theorem` | `DPTheory.Paper15.gsppm_step0_anchor_correlation` |
| L7304 | `theorem` | `DPTheory.Paper15.thm_2_gsppm_prob_error_union_bound` |
| L7346 | `theorem` | `DPTheory.Paper15.majority_ball_consensus_chernoff_tail` |
| L7562 | `theorem` | `DPTheory.Paper15.rem_risk_conversion_and_s1` |
| L7652 | `theorem` | `DPTheory.Paper15.sign_reorient_props` |
| L7708 | `theorem` | `DPTheory.Paper15.embedSelected_injective_identities` |
| L7765 | `theorem` | `DPTheory.Paper15.gsppm_sign_adjusted_doubling_step` |
| L7905 | `theorem` | `DPTheory.Paper15.gsppm_sign_adjusted_final_step` |
| L8024 | `theorem` | `DPTheory.Paper15.gsppmInitMeasure_anchor_failure_le` |
| L8117 | `theorem` | `DPTheory.Paper15.peelNoReplPMF_bad_support_le` |
| L8332 | `theorem` | `DPTheory.Paper15.gsppmApproxStepMeasure_doubling_failure_le` |
| L8451 | `theorem` | `DPTheory.Paper15.gsppmApproxStepMeasure_final_failure_le` |
| L8565 | `theorem` | `DPTheory.Paper15.pi_map_disjoint_slot_eq` |
| L8639 | `theorem` | `DPTheory.Paper15.measurable_powerIterate_joint` |
| L8655 | `theorem` | `DPTheory.Paper15.measurable_gsppmInitMeasure_data` |
| L8685 | `theorem` | `DPTheory.Paper15.measurable_gsppmApproxStepMeasure_joint` |
| L9518 | `theorem` | `DPTheory.Paper15.gsppm_rate_budget_from_sample_bound` |
| L9635 | `theorem` | `DPTheory.Paper15.gsppm_floor_batch_partition_valid` |
| L10209 | `theorem` | `DPTheory.Paper15.measurable_gsppmEstimator` |
| L10314 | `theorem` | `DPTheory.Paper15.gsppmEstimator_ae_isUnitVec` |
| L10390 | `theorem` | `DPTheory.Paper15.majorityBallSelectAux_spec` |
| L10429 | `theorem` | `DPTheory.Paper15.measurable_majorityBallSelect` |
| L10489 | `theorem` | `DPTheory.Paper15.rem_risk_conversion_boosted_10_alpha_sq` |
| L10941 | `theorem` | `DPTheory.Paper15.riemannianSpike_mem_sparseUnit` |
| L11014 | `theorem` | `DPTheory.Paper15.clipL2_dist_le_of_mem` |
| L11065 | `theorem` | `DPTheory.Paper15.riemannian_proj_sinAngle_bound` |
| L11235 | `theorem` | `DPTheory.Paper15.cosineSqPrior_boundary_zero` |
| L11243 | `theorem` | `DPTheory.Paper15.hasDerivAt_cosineSqPrior` |
| L11258 | `theorem` | `DPTheory.Paper15.cosineSqPrior_integral_eq_one` |
| L11288 | `theorem` | `DPTheory.Paper15.cosineSqPrior_fisher_info` |
| L11363 | `theorem` | `DPTheory.Paper15.riemannianTangentVec_ortho_and_normSq` |
| L11475 | `theorem` | `DPTheory.Paper15.approxDP_clipped_expectation_bound` |
| L12032 | `theorem` | `DPTheory.Paper15.measurable_riemannianUHat` |
| L12049 | `theorem` | `DPTheory.Paper15.riemannianUHat_dist_le` |
| L12094 | `theorem` | `DPTheory.Paper15.measurable_scoreAttackVal_joint` |
| L12139 | `theorem` | `DPTheory.Paper15.isProbabilityMeasure_cosineSqPrior1D` |
| L12171 | `theorem` | `DPTheory.Paper15.cosineSqPriorPi_ae_l2Norm_le` |
| L12230 | `theorem` | `DPTheory.Paper15.measurePreserving_resampSwap` |
| L12338 | `theorem` | `DPTheory.Paper15.measurable_scoreMap` |
| L12361 | `theorem` | `DPTheory.Paper15.scoreLawOrig_approxDP_pair` |
| L12871 | `def` | `DPTheory.Paper15.spikedCovMat` |
| L12875 | `def` | `DPTheory.Paper15.spikedCovInvMat` |
| L12879 | `theorem` | `DPTheory.Paper15.spikedCov_sherman_morrison_and_trace` |
| L12980 | `theorem` | `DPTheory.Paper15.liftedPackingVec_geometry` |
| L13172 | `theorem` | `DPTheory.Paper15.thm_3b_known_v_kl_and_binary_lb` |
| L13250 | `theorem` | `DPTheory.Paper15.rem_3_1_subsampling_probApproxDP` |
| L13452 | `theorem` | `DPTheory.Paper15.markov_sinAngle_decoding` |
| L13844 | `theorem` | `DPTheory.Paper15.rem_3_1_asymptotic_separation` |
| L13888 | `theorem` | `DPTheory.Paper15.quarterNetDetectStat_sensitivity` |
| L13970 | `theorem` | `DPTheory.Paper15.thm_3b_quarterNet_detect_accuracy` |
| L14196 | `theorem` | `DPTheory.Paper15.thm_3b_binary_testing_kl_lb` |
| L14425 | `theorem` | `DPTheory.Paper15.klFun_perspective_le` |
| L14445 | `theorem` | `DPTheory.Paper15.bool_forward_kl_uniform_lb` |
| L14631 | `theorem` | `DPTheory.Paper15.bool_klDiv_bind_le_coupling_pureDP` |
| L14922 | `def` | `DPTheory.Paper15.tournamentOrthoA` |
| L14926 | `def` | `DPTheory.Paper15.tournamentOrthoB` |
| L14934 | `theorem` | `DPTheory.Paper15.tournament_ortho_decomp` |
| L15023 | `theorem` | `DPTheory.Paper15.tournament_eligible_nonempty` |
| L15101 | `theorem` | `DPTheory.Paper15.tournamentScore_sensitivity` |
| L15299 | `theorem` | `DPTheory.Paper15.thm_3b_tournament_clipping_bias_integral` |
| L15321 | `theorem` | `DPTheory.Paper15.thm_3b_tournament_utility_prob_bound` |
| L15605 | `def` | `DPTheory.Paper15.fallingFact` |
| L15609 | `theorem` | `DPTheory.Paper15.hypergeom_falling_factorial_le_poisson` |
| L15650 | `theorem` | `DPTheory.Paper15.stirling_binomial_moment_bound` |
| L15658 | `theorem` | `DPTheory.Paper15.factorial_ge_div_exp_pow` |
| L15666 | `theorem` | `DPTheory.Paper15.risingFact_le_add_pow` |
| L15684 | `theorem` | `DPTheory.Paper15.thm_3c_low_degree_term_and_sum_bound` |
| L15804 | `theorem` | `DPTheory.Paper15.thm_3c_low_degree_cauchy_schwarz_test` |
| L15889 | `def` | `DPTheory.Paper15.rfCoeff` |
| L15893 | `theorem` | `DPTheory.Paper15.rfCoeff_zero` |
| L15896 | `theorem` | `DPTheory.Paper15.rfCoeff_succ_mul` |
| L15904 | `theorem` | `DPTheory.Paper15.risingFact_chu_vandermonde` |
| L15950 | `def` | `DPTheory.Paper15.tensorCoeffSum` |
| L15957 | `theorem` | `DPTheory.Paper15.tensorCoeffSum_eq` |
| L16041 | `def` | `DPTheory.Paper15.stirling2` |
| L16048 | `theorem` | `DPTheory.Paper15.stirling2_eq_zero_of_lt` |
| L16060 | `theorem` | `DPTheory.Paper15.fallingFact_succ` |
| L16063 | `theorem` | `DPTheory.Paper15.fallingFact_eq_zero_of_lt` |
| L16067 | `theorem` | `DPTheory.Paper15.fallingFact_mul_x` |
| L16077 | `theorem` | `DPTheory.Paper15.stirling2_fallingFact_expansion` |
| L16107 | `theorem` | `DPTheory.Paper15.stirling2_le_choose_mul_pow` |
| L16151 | `theorem` | `DPTheory.Paper15.stirling2_le_choose_mul_m_pow` |
| L16158 | `theorem` | `DPTheory.Paper15.fallingFact_eq_descFactorial` |
| L16164 | `theorem` | `DPTheory.Paper15.hypergeom_overlap_fallingFact_moment` |
| L16306 | `theorem` | `DPTheory.Paper15.hypergeom_overlap_moment_le` |
| L16359 | `def` | `DPTheory.Paper15.oddDoubleFact` |
| L16362 | `theorem` | `DPTheory.Paper15.oddDoubleFact_le_pow` |
| L16369 | `theorem` | `DPTheory.Paper15.rademacher_subset_even_moment_le` |
| L16605 | `theorem` | `DPTheory.Paper15.sparseRademacherOverlapMoment_le` |
| L16701 | `theorem` | `DPTheory.Paper15.thm_3c_low_degree_connected_test` |
| L16755 | `theorem` | `DPTheory.Paper15.thm_3c_low_degree_asymptotic_vanishing` |
| L16844 | `theorem` | `DPTheory.Paper15.isProbabilityMeasure_sparseRademacherMixtureMeasure` |
| L16868 | `theorem` | `DPTheory.Paper15.integral_sparseRademacherMixtureMeasure` |
| L16920 | `theorem` | `DPTheory.Paper15.thm_3c_low_degree_polynomial_test_bound` |
| L17283 | `theorem` | `DPTheory.Paper15.thm_3c_low_degree_polynomial_test_vanishing` |
| L17342 | `theorem` | `DPTheory.Paper15.thm_3c_low_degree_mvPolynomial_bound` |
| L17413 | `theorem` | `DPTheory.Paper15.basisE0_isSparseUnit` |
| L17426 | `theorem` | `DPTheory.Paper15.basisE1_isUnit` |
