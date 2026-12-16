# Kernel SpecAudit Ledger: `HG08_LpSchattenSCO.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/HG08_LpSchattenSCO.lean` |
| Module | `DPTheory.Papers.HG08_LpSchattenSCO` |
| SHA-256 | `c2e90215f58e53df8f69a018ed38d040eda585e3072f75b10c64d19b4a1fe17c` |
| Line Count | 40,600 |
| Total Local Kernel Declarations | 2,107 |
| User-Visible Declarations | 886 (813 public, 73 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 1 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 113 / 113 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 10 |
| Negative-Control / Anti-Gaming Theorems | 3 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (146)

### `DPTheory.HG08.dualExp` (`def`, L189)

```lean
def DPTheory.HG08.dualExp :
ℝ → ℝ
:=
fun p => p / (p - 1)
```

### `DPTheory.HG08.vecIP` (`def`, L232)

```lean
def DPTheory.HG08.vecIP :
{d : ℕ} → (Fin d → ℝ) → (Fin d → ℝ) → ℝ
:=
fun {d} x y => ∑ j, x j * y j
```

### `DPTheory.HG08.lpNormPow` (`def`, L271)

```lean
def DPTheory.HG08.lpNormPow :
{d : ℕ} → ℝ → (Fin d → ℝ) → ℝ
:=
fun {d} p x => ∑ j, |x j| ^ p
```

### `DPTheory.HG08.lpNorm` (`def`, L275)

```lean
def DPTheory.HG08.lpNorm :
{d : ℕ} → ℝ → (Fin d → ℝ) → ℝ
:=
fun {d} p x => DPTheory.HG08.lpNormPow p x ^ (1 / p)
```

### `DPTheory.HG08.linfNorm` (`def`, L279)

```lean
def DPTheory.HG08.linfNorm :
{d : ℕ} → (Fin d → ℝ) → ℝ
:=
fun {d} x => Finset.fold max 0 (fun j => |x j|) Finset.univ
```

### `DPTheory.HG08.smoothV` (`def`, L1299)

```lean
def DPTheory.HG08.smoothV :
ℝ → ℕ
:=
fun p => 2 * ⌈p⌉₊
```

### `DPTheory.HG08.auxR` (`def`, L1316)

```lean
def DPTheory.HG08.auxR :
ℝ → ℝ
:=
fun p => DPTheory.HG08.dualExp ↑(DPTheory.HG08.smoothV p)
```

### `DPTheory.HG08.blockThresh` (`def`, L1329)

```lean
def DPTheory.HG08.blockThresh :
ℝ → ℝ → ℝ → ℕ → ℝ
:=
fun h d p i => min d (2 ^ (p * ↑i) * h)
```

### `DPTheory.HG08.numBlockSteps` (`def`, L1365)

```lean
def DPTheory.HG08.numBlockSteps :
ℝ → ℝ → ℝ → ℕ
:=
fun h d p => ⌈Real.log (d / h) / (p * Real.log 2)⌉₊
```

### `DPTheory.HG08.blockRadius` (`def`, L1409)

```lean
def DPTheory.HG08.blockRadius :
ℝ → ℝ → ℝ → ℕ → ℝ
:=
fun h d p i => DPTheory.HG08.blockThresh h d p i ^ (1 / DPTheory.HG08.auxR p - 1 / p)
```

### `DPTheory.HG08.blockWeight` (`def`, L1417)

```lean
def DPTheory.HG08.blockWeight :
ℝ → ℝ → ℝ → ℕ → ℝ
:=
fun h d p i => (DPTheory.HG08.blockThresh h d p i / d) ^ (1 / (4 * p))
```

### `DPTheory.HG08.LiftedVec` (`abbrev`, L1509)

```lean
abbrev DPTheory.HG08.LiftedVec :
ℕ → ℕ → Type
:=
fun d L => Fin (L + 1) → Fin d → ℝ
```

### `DPTheory.HG08.blockSum` (`def`, L1512)

```lean
def DPTheory.HG08.blockSum :
{d L : ℕ} → DPTheory.HG08.LiftedVec d L → Fin d → ℝ
:=
fun {d L} x => ∑ i, x i
```

### `DPTheory.HG08.blockTailSum` (`def`, L1516)

```lean
def DPTheory.HG08.blockTailSum :
{d L : ℕ} → DPTheory.HG08.LiftedVec d L → Fin d → ℝ
:=
fun {d L} u => ∑ i, if 0 < ↑i then u i else 0
```

### `DPTheory.HG08.LiftedFeasibleSet` (`def`, L1528)

```lean
def DPTheory.HG08.LiftedFeasibleSet :
(d : ℕ) → (h p : ℝ) → Set (DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p))
:=
fun d h p =>
  {x |
    DPTheory.HG08.lpNorm p (DPTheory.HG08.blockSum x) ≤ 1 ∧
      (∀ (i : Fin (DPTheory.HG08.numBlockSteps h (↑d) p + 1)),
          DPTheory.HG08.lpNorm (DPTheory.HG08.auxR p) (x i) ≤
            DPTheory.HG08.blockRadius h (↑d) p ↑i) ∧
        DPTheory.HG08.lpNorm 2 (x 0) ≤ h ^ (1 / 2 - 1 / p) ∧
          ∀ (i : Fin (DPTheory.HG08.numBlockSteps h (↑d) p + 1)),
            0 < ↑i →
              DPTheory.HG08.linfNorm (x i) ≤ 2 * DPTheory.HG08.blockThresh h (↑d) p ↑i ^ (-(1 / p))}
```

### `DPTheory.HG08.liftVector` (`def`, L1591)

```lean
def DPTheory.HG08.liftVector :
{d : ℕ} → (h p : ℝ) → (Fin d → ℝ) → DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p)
:=
fun {d} h p x =>
  have σ := Tuple.sort fun j => -|x j|;
  have rank := fun j => ↑((Equiv.symm σ) j);
  have cutoff := fun i => ⌊DPTheory.HG08.blockThresh h (↑d) p i⌋₊;
  fun i j =>
  if ↑i = 0 then if rank j < cutoff 0 then x j else 0
  else if cutoff (↑i - 1) ≤ rank j ∧ rank j < cutoff ↑i then x j else 0
```

### `DPTheory.HG08.blockNormSq` (`def`, L1858)

```lean
def DPTheory.HG08.blockNormSq :
{d : ℕ} → (h p : ℝ) → DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p) → ℝ
:=
fun {d} h p u =>
  ∑ i,
      DPTheory.HG08.blockWeight h (↑d) p ↑i *
          DPTheory.HG08.lpNorm (DPTheory.HG08.auxR p) (u i) ^ 2 /
        DPTheory.HG08.blockRadius h (↑d) p ↑i ^ 2 +
    DPTheory.HG08.lpNorm 2 (u 0) ^ 2 / h ^ (1 - 2 / p)
```

### `DPTheory.HG08.blockNorm` (`def`, L1867)

```lean
def DPTheory.HG08.blockNorm :
{d : ℕ} → (h p : ℝ) → DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p) → ℝ
:=
fun {d} h p u => √(DPTheory.HG08.blockNormSq h p u)
```

### `DPTheory.HG08.clipScalar` (`def`, L2132)

```lean
def DPTheory.HG08.clipScalar :
ℝ → ℝ → ℝ
:=
fun t g => max (-t) (min t g)
```

### `DPTheory.HG08.clipVec` (`def`, L2135)

```lean
def DPTheory.HG08.clipVec :
{d : ℕ} → ℝ → (Fin d → ℝ) → Fin d → ℝ
:=
fun {d} t g j => DPTheory.HG08.clipScalar t (g j)
```

### `DPTheory.HG08.blockClipThresh` (`def`, L2250)

```lean
def DPTheory.HG08.blockClipThresh :
ℝ → ℝ → ℝ → ℕ → ℕ → ℝ
:=
fun h d p j i =>
  min 1 ((2 ^ j * h / DPTheory.HG08.blockThresh h d p i) ^ (2 / DPTheory.HG08.dualExp p))
```

### `DPTheory.HG08.gaussianPi` (`def`, L2568)

```lean
def DPTheory.HG08.gaussianPi :
{k : ℕ} → (Fin k → ℝ) → (Fin k → NNReal) → MeasureTheory.Measure (Fin k → ℝ)
:=
fun {k} μ v => MeasureTheory.Measure.pi fun i => ProbabilityTheory.gaussianReal (μ i) (v i)
```

### `DPTheory.HG08.gaussianPiKernel` (`def`, L2814)

```lean
def DPTheory.HG08.gaussianPiKernel :
{α : Type u_1} →
  [inst : MeasurableSpace α] →
    {k : ℕ} →
      (m : α → Fin k → ℝ) → Measurable m → (Fin k → NNReal) → ProbabilityTheory.Kernel α (Fin k → ℝ)
:=
fun {α} [MeasurableSpace α] {k} m hm v =>
  { toFun := fun a => DPTheory.HG08.gaussianPi (m a) v, measurable' := ⋯ }
```

### `DPTheory.HG08.totalBlockWeight` (`def`, L3088)

```lean
def DPTheory.HG08.totalBlockWeight :
ℝ → ℝ → ℝ → ℝ
:=
fun h d p => ∑ i, DPTheory.HG08.blockWeight h d p ↑i
```

### `DPTheory.HG08.blockNoiseStd` (`def`, L3097)

```lean
def DPTheory.HG08.blockNoiseStd :
ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℕ → ℕ → ℕ → ℝ
:=
fun h d p ε H N T j i =>
  4 * DPTheory.HG08.blockClipThresh h d p j i ^ (1 - DPTheory.HG08.dualExp p / 2) *
      √(↑T * H * DPTheory.HG08.totalBlockWeight h d p / DPTheory.HG08.blockWeight h d p i) /
    (↑N * ε)
```

### `DPTheory.HG08.batchClippedGrad` (`def`, L3115)

```lean
def DPTheory.HG08.batchClippedGrad :
{Z : Type u_1} →
  {d N : ℕ} → ℝ → ℝ → ℕ → ℕ → (Z → (Fin d → ℝ) → Fin d → ℝ) → (Fin N → Z) → (Fin d → ℝ) → Fin d → ℝ
:=
fun {Z} {d N} h p j i subgrad S x c =>
  (∑ k, DPTheory.HG08.clipVec (DPTheory.HG08.blockClipThresh h (↑d) p j i) (subgrad (S k) x) c) / ↑N
```

### `DPTheory.HG08.flatBlockDim` (`abbrev`, L3234)

```lean
abbrev DPTheory.HG08.flatBlockDim :
ℕ → ℝ → ℝ → ℕ
:=
fun d h p => (DPTheory.HG08.numBlockSteps h (↑d) p + 1) * d
```

### `DPTheory.HG08.blockNoiseVarVec` (`def`, L3238)

```lean
def DPTheory.HG08.blockNoiseVarVec :
(d : ℕ) → (h p : ℝ) → ℝ → ℝ → ℕ → ℕ → ℕ → Fin (DPTheory.HG08.flatBlockDim d h p) → NNReal
:=
fun d h p ε H N T j idx =>
  let ic := finProdFinEquiv.symm idx;
  Nonneg.mk (DPTheory.HG08.blockNoiseStd h (↑d) p ε H N T j ↑ic.1 ^ 2) ⋯
```

### `DPTheory.HG08.blockFTRLTranscript` (`def`, L3256)

```lean
def DPTheory.HG08.blockFTRLTranscript :
{Z : Type u_1} →
  {d N : ℕ} →
    (h p : ℝ) →
      ℝ →
        ℝ →
          (T j : ℕ) →
            (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ) →
              (queryRule :
                  (t : ℕ) → (Fin t → Fin (DPTheory.HG08.flatBlockDim d h p) → ℝ) → Fin d → ℝ) →
                (∀ (S : Fin N → Z) (t : ℕ),
                    Measurable fun hist idx =>
                      have ic := finProdFinEquiv.symm idx;
                      DPTheory.HG08.batchClippedGrad h p j (↑ic.1) subgrad S (queryRule t hist)
                        ic.2) →
                  (Fin N → Z) →
                    MeasureTheory.Measure (Fin T → Fin (DPTheory.HG08.flatBlockDim d h p) → ℝ)
:=
fun {Z} {d N} h p ε H T j subgrad queryRule hmeas S =>
  DPTheory.adaptivePi
    (fun t S =>
      DPTheory.HG08.gaussianPiKernel
        (fun hist idx =>
          have ic := finProdFinEquiv.symm idx;
          DPTheory.HG08.batchClippedGrad h p j (↑ic.1) subgrad S (queryRule t hist) ic.2)
        ⋯ (DPTheory.HG08.blockNoiseVarVec d h p ε H N T j))
    T S
```

### `DPTheory.HG08.dyadicBatchSize` (`def`, L3495)

```lean
def DPTheory.HG08.dyadicBatchSize :
ℕ → ℕ → ℕ
:=
fun n j => n / 2 ^ (j + 1)
```

### `DPTheory.HG08.dyadicBatchOffset` (`def`, L3498)

```lean
def DPTheory.HG08.dyadicBatchOffset :
ℕ → ℕ → ℕ
:=
fun n j => ∑ k ∈ Finset.range j, DPTheory.HG08.dyadicBatchSize n k
```

### `DPTheory.HG08.dyadicBatch` (`def`, L3520)

```lean
def DPTheory.HG08.dyadicBatch :
{Z : Type u_1} → {n : ℕ} → (j : ℕ) → (Fin n → Z) → Fin (DPTheory.HG08.dyadicBatchSize n j) → Z
:=
fun {Z} {n} j S r => S ⟨DPTheory.HG08.dyadicBatchOffset n j + ↑r, ⋯⟩
```

### `DPTheory.HG08.liftedIP` (`def`, L3660)

```lean
def DPTheory.HG08.liftedIP :
{d L : ℕ} → DPTheory.HG08.LiftedVec d L → DPTheory.HG08.LiftedVec d L → ℝ
:=
fun {d L} g u => ∑ i, DPTheory.HG08.vecIP (g i) (u i)
```

### `DPTheory.HG08.liftedPenalty` (`def`, L3717)

```lean
def DPTheory.HG08.liftedPenalty :
{d : ℕ} →
  (h p : ℝ) →
    ℝ →
      ℕ →
        DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p) →
          DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p) → ℝ
:=
fun {d} h p a j c x =>
  a * 256 ^ j * DPTheory.HG08.blockNormSq h p (x - c) +
    a * 4 ^ j * (h / ↑d) * 32 ^ (-p) *
      DPTheory.HG08.lpNormPow p (DPTheory.HG08.blockTailSum (x - c))
```

### `DPTheory.HG08.minimaxPrivRate` (`def`, L4304)

```lean
def DPTheory.HG08.minimaxPrivRate :
ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
:=
fun p m b E H =>
  have D := m * b;
  have q := DPTheory.HG08.dualExp p;
  min 1
    (min ((D * H / E ^ 2) ^ (1 / p))
      (min (m ^ (1 / q) * √(b * H) / E) (D ^ (1 / q) * H ^ (1 / p) / E)))
```

### `DPTheory.HG08.statRate` (`def`, L4313)

```lean
def DPTheory.HG08.statRate :
ℝ → ℝ → ℝ → ℝ
:=
fun p m n => min (m ^ (1 / 2 - 1 / p) / √n) (n ^ (-(1 / p)))
```

### `DPTheory.HG08.gibbsPartition` (`def`, L4907)

```lean
def DPTheory.HG08.gibbsPartition :
{β : Type u_1} → [inst : MeasurableSpace β] → MeasureTheory.Measure β → ℝ → (β → ℝ) → ℝ
:=
fun {β} [MeasurableSpace β] ν k V => ∫ (x : β), Real.exp (-k * V x) ∂ν
```

### `DPTheory.HG08.gibbsMeasure` (`def`, L4912)

```lean
def DPTheory.HG08.gibbsMeasure :
{β : Type u_1} →
  [inst : MeasurableSpace β] → MeasureTheory.Measure β → ℝ → (β → ℝ) → MeasureTheory.Measure β
:=
fun {β} [MeasurableSpace β] ν k V =>
  (ENNReal.ofReal (DPTheory.HG08.gibbsPartition ν k V))⁻¹ •
    ν.withDensity fun x => ENNReal.ofReal (Real.exp (-k * V x))
```

### `DPTheory.HG08.signVal` (`def`, L5065)

```lean
def DPTheory.HG08.signVal :
Bool → ℝ
:=
fun b => if b = true then 1 else -1
```

### `DPTheory.HG08.gramMatrix` (`def`, L5962)

```lean
def DPTheory.HG08.gramMatrix :
{m b : ℕ} → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin m) ℝ
:=
fun {m b} X => X * X.transpose
```

### `DPTheory.HG08.gramEigenvectorMat` (`def`, L5988)

```lean
def DPTheory.HG08.gramEigenvectorMat :
{m b : ℕ} → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin m) ℝ
:=
fun {m b} X => ↑⋯.eigenvectorUnitary
```

### `DPTheory.HG08.singularVal` (`def`, L6014)

```lean
def DPTheory.HG08.singularVal :
{m b : ℕ} → Matrix (Fin m) (Fin b) ℝ → Fin m → ℝ
:=
fun {m b} X i => √(⋯.eigenvalues i)
```

### `DPTheory.HG08.schattenNorm` (`def`, L6026)

```lean
def DPTheory.HG08.schattenNorm :
{m b : ℕ} → ℝ → Matrix (Fin m) (Fin b) ℝ → ℝ
:=
fun {m b} p X => DPTheory.HG08.lpNorm p (DPTheory.HG08.singularVal X)
```

### `DPTheory.HG08.schattenInfNorm` (`def`, L6030)

```lean
def DPTheory.HG08.schattenInfNorm :
{m b : ℕ} → Matrix (Fin m) (Fin b) ℝ → ℝ
:=
fun {m b} X => DPTheory.HG08.linfNorm (DPTheory.HG08.singularVal X)
```

### `DPTheory.HG08.frobNormSq` (`def`, L6034)

```lean
def DPTheory.HG08.frobNormSq :
{m b : ℕ} → Matrix (Fin m) (Fin b) ℝ → ℝ
:=
fun {m b} X => ∑ i, ∑ j, X i j ^ 2
```

### `DPTheory.HG08.spectralProj` (`def`, L6113)

```lean
def DPTheory.HG08.spectralProj :
{m b : ℕ} → Matrix (Fin m) (Fin b) ℝ → Finset (Fin m) → Matrix (Fin m) (Fin m) ℝ
:=
fun {m b} X S =>
  (DPTheory.HG08.gramEigenvectorMat X * Matrix.diagonal fun i => if i ∈ S then 1 else 0) *
    (DPTheory.HG08.gramEigenvectorMat X).transpose
```

### `DPTheory.HG08.matrixSpectralLift` (`def`, L6202)

```lean
def DPTheory.HG08.matrixSpectralLift :
{m b : ℕ} →
  (h p : ℝ) →
    Matrix (Fin m) (Fin b) ℝ →
      Fin (DPTheory.HG08.numBlockSteps h (↑m) p + 1) → Matrix (Fin m) (Fin b) ℝ
:=
fun {m b} h p X =>
  have σ := DPTheory.HG08.singularVal X;
  have perm := Tuple.sort fun c => -σ c;
  fun i =>
  have S :=
    {c |
      have r := ↑((Equiv.symm perm) c);
      if ↑i = 0 then r < ⌊DPTheory.HG08.blockThresh h (↑m) p 0⌋₊
      else
        ⌊DPTheory.HG08.blockThresh h (↑m) p (↑i - 1)⌋₊ ≤ r ∧
          (↑i = DPTheory.HG08.numBlockSteps h (↑m) p ∨
            r < ⌊DPTheory.HG08.blockThresh h (↑m) p ↑i⌋₊)};
  DPTheory.HG08.spectralProj X S * X
```

### `DPTheory.HG08.spectralClip` (`def`, L6506)

```lean
def DPTheory.HG08.spectralClip :
{m b : ℕ} → ℝ → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ
:=
fun {m b} t G =>
  have U := DPTheory.HG08.gramEigenvectorMat G;
  have w := fun i =>
    if DPTheory.HG08.singularVal G i ≤ t then 1 else t / DPTheory.HG08.singularVal G i;
  U * Matrix.diagonal w * U.transpose * G
```

### `DPTheory.HG08.lpUnitBall` (`def`, L6789)

```lean
def DPTheory.HG08.lpUnitBall :
(d : ℕ) → ℝ → Set (Fin d → ℝ)
:=
fun d p => {x | DPTheory.HG08.lpNorm p x ≤ 1}
```

### `DPTheory.HG08.lpBallMeasure` (`def`, L6793)

```lean
def DPTheory.HG08.lpBallMeasure :
(d : ℕ) → ℝ → MeasureTheory.Measure (Fin d → ℝ)
:=
fun d p => MeasureTheory.volume.restrict (DPTheory.HG08.lpUnitBall d p)
```

### `DPTheory.HG08.SubWeibullGibbsEq8` (`def`, L7336)

```lean
def DPTheory.HG08.SubWeibullGibbsEq8 :
{d : ℕ} → ℝ → ℝ → ℝ → ℝ → ((Fin d → ℝ) → ℝ) → Prop
:=
fun {d} p k s κ V =>
  have π := DPTheory.HG08.gibbsMeasure (DPTheory.HG08.lpBallMeasure d p) k V;
  ∀ (g : (Fin d → ℝ) → ℝ),
    Measurable g →
      (∀ (x y : Fin d → ℝ),
          DPTheory.HG08.lpNorm p x ≤ 1 →
            DPTheory.HG08.lpNorm p y ≤ 1 → |g x - g y| ≤ DPTheory.HG08.lpNorm s (x - y)) →
        ∀ (t : ℝ),
          Real.log (∫ (x : Fin d → ℝ), Real.exp (t * (g x - ∫ (y : Fin d → ℝ), g y ∂π)) ∂π) ≤
            |t| ^ DPTheory.HG08.dualExp s /
              (DPTheory.HG08.dualExp s * (2 * s * κ) ^ (DPTheory.HG08.dualExp s - 1))
```

### `DPTheory.HG08.gibbsKernel` (`def`, L8300)

```lean
def DPTheory.HG08.gibbsKernel :
{α : Type u_1} →
  {β : Type u_2} →
    [inst : MeasurableSpace α] →
      [inst_1 : MeasurableSpace β] →
        {ν : MeasureTheory.Measure β} →
          [MeasureTheory.IsFiniteMeasure ν] →
            ν Set.univ ≠ 0 →
              ℝ →
                (V : α → β → ℝ) →
                  Measurable (Function.uncurry V) →
                    (∀ (S : α), ∃ B, ∀ (x : β), |V S x| ≤ B) → ProbabilityTheory.Kernel α β
:=
fun {α} {β} [MeasurableSpace α] [MeasurableSpace β] {ν} [MeasureTheory.IsFiniteMeasure ν] _hν_pos k
    V hV_m _hV_bdd =>
  { toFun := fun S => DPTheory.HG08.gibbsMeasure ν k (V S), measurable' := ⋯ }
```

### `DPTheory.HG08.gibbsLinearPotential` (`def`, L8380)

```lean
def DPTheory.HG08.gibbsLinearPotential :
{Z : Type u_1} →
  {d n : ℕ} → ℝ → ℝ → ℝ → ℝ → ℝ → (Z → (Fin d → ℝ) → ℝ) → (Fin n → Z) → (Fin d → ℝ) → ℝ
:=
fun {Z} {d n} p s l Bs Nreg loss S x =>
  if x ∈ DPTheory.HG08.lpUnitBall d p then
    (∑ i, loss (S i) x) / ↑n + Bs * DPTheory.HG08.lpNormPow s x / (↑d ^ (1 / s - 1 / p)) ^ s +
      Nreg * DPTheory.HG08.lpNormPow l x / (↑d ^ (1 / l - 1 / p)) ^ l
  else 0
```

### `DPTheory.HG08.unflattenBlock` (`def`, L8989)

```lean
def DPTheory.HG08.unflattenBlock :
{d : ℕ} →
  (h p : ℝ) →
    (Fin (DPTheory.HG08.flatBlockDim d h p) → ℝ) →
      DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p)
:=
fun {d} h p v i c => v (finProdFinEquiv (i, c))
```

### `DPTheory.HG08.ftrlMinimizer` (`def`, L9211)

```lean
def DPTheory.HG08.ftrlMinimizer :
{d : ℕ} →
  (h p : ℝ) →
    ℝ →
      ℕ →
        DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p) →
          DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p) →
            DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p)
:=
fun {d} h p a j gbar c =>
  if hex :
      ∃ x ∈ DPTheory.HG08.LiftedFeasibleSet d h p,
        ∀ z ∈ DPTheory.HG08.LiftedFeasibleSet d h p,
          DPTheory.HG08.liftedIP gbar x + DPTheory.HG08.liftedPenalty h p a j c x ≤
            DPTheory.HG08.liftedIP gbar z + DPTheory.HG08.liftedPenalty h p a j c z then
    Classical.choose hex
  else 0
```

### `DPTheory.HG08.ftrlWeightedAvgGrad` (`def`, L9342)

```lean
def DPTheory.HG08.ftrlWeightedAvgGrad :
{d : ℕ} →
  (h p : ℝ) →
    (t : ℕ) →
      (Fin t → Fin (DPTheory.HG08.flatBlockDim d h p) → ℝ) →
        DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p)
:=
fun {d} h p t hist =>
  have W_t := ∑ s, ↑(↑s + 1);
  if W_t = 0 then 0 else (1 / W_t) • ∑ s, ↑(↑s + 1) • DPTheory.HG08.unflattenBlock h p (hist s)
```

### `DPTheory.HG08.ftrlIterate` (`def`, L9363)

```lean
def DPTheory.HG08.ftrlIterate :
{d : ℕ} →
  (h p : ℝ) →
    ℝ →
      ℕ →
        DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p) →
          (t : ℕ) →
            (Fin t → Fin (DPTheory.HG08.flatBlockDim d h p) → ℝ) →
              DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p)
:=
fun {d} h p a j c t hist =>
  DPTheory.HG08.ftrlMinimizer h p a j (DPTheory.HG08.ftrlWeightedAvgGrad h p t hist) c
```

### `DPTheory.HG08.ftrlQueryRule` (`def`, L9370)

```lean
def DPTheory.HG08.ftrlQueryRule :
{d : ℕ} →
  (h p : ℝ) →
    ℝ →
      ℕ →
        DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p) →
          (t : ℕ) → (Fin t → Fin (DPTheory.HG08.flatBlockDim d h p) → ℝ) → Fin d → ℝ
:=
fun {d} h p a j c t hist => DPTheory.HG08.blockSum (DPTheory.HG08.ftrlIterate h p a j c t hist)
```

### `DPTheory.HG08.ftrlRelease` (`def`, L9376)

```lean
def DPTheory.HG08.ftrlRelease :
{d : ℕ} →
  (h p : ℝ) →
    ℝ →
      ℕ →
        DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p) →
          (T : ℕ) →
            (Fin T → Fin (DPTheory.HG08.flatBlockDim d h p) → ℝ) →
              DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p)
:=
fun {d} h p a j c T tr =>
  have W_T := ∑ t, ↑(↑t + 1);
  if W_T = 0 then c
  else (1 / W_T) • ∑ t, ↑(↑t + 1) • DPTheory.HG08.ftrlIterate h p a j c ↑t fun s => tr ⟨↑s, ⋯⟩
```

### `DPTheory.HG08.ftrlPhaseTranscript` (`def`, L9913)

```lean
def DPTheory.HG08.ftrlPhaseTranscript :
{Z : Type u_1} →
  {d N : ℕ} →
    {h p a : ℝ} →
      0 < h →
        0 < ↑d →
          2 ≤ p →
            0 < a →
              ℝ →
                ℝ →
                  (T : ℕ) →
                    ℕ →
                      (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ) →
                        (∀ (z : Z), Measurable (subgrad z)) →
                          DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p) →
                            (Fin N → Z) →
                              MeasureTheory.Measure
                                (Fin T → Fin (DPTheory.HG08.flatBlockDim d h p) → ℝ)
:=
fun {Z} {d N} {h p a} hh hd hp ha ε H T j subgrad hsub_m c S =>
  DPTheory.HG08.blockFTRLTranscript h p ε H T j subgrad (DPTheory.HG08.ftrlQueryRule h p a j c) ⋯ S
```

### `DPTheory.HG08.ftrlPhaseMechanism` (`def`, L9925)

```lean
def DPTheory.HG08.ftrlPhaseMechanism :
{Z : Type u_1} →
  {d N : ℕ} →
    {h p a : ℝ} →
      0 < h →
        0 < ↑d →
          2 ≤ p →
            0 < a →
              ℝ →
                ℝ →
                  ℕ →
                    ℕ →
                      (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ) →
                        (∀ (z : Z), Measurable (subgrad z)) →
                          DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p) →
                            (Fin N → Z) →
                              MeasureTheory.Measure
                                (DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p))
:=
fun {Z} {d N} {h p a} hh hd hp ha ε H T j subgrad hsub_m c S =>
  MeasureTheory.Measure.map (DPTheory.HG08.ftrlRelease h p a j c T)
    (DPTheory.HG08.ftrlPhaseTranscript hh hd hp ha ε H T j subgrad hsub_m c S)
```

### `DPTheory.HG08.ftrlERMMechanism` (`def`, L9936)

```lean
def DPTheory.HG08.ftrlERMMechanism :
{Z : Type u_1} →
  {d n : ℕ} →
    {h p a : ℝ} →
      0 < h →
        0 < ↑d →
          2 ≤ p →
            0 < a →
              ℝ →
                ℝ →
                  ℕ →
                    (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ) →
                      (∀ (z : Z), Measurable (subgrad z)) →
                        (Fin n → Z) → MeasureTheory.Measure (Fin d → ℝ)
:=
fun {Z} {d n} {h p a} hh hd hp ha ε δ T subgrad hsub_m S =>
  MeasureTheory.Measure.map DPTheory.HG08.blockSum
    (DPTheory.HG08.ftrlPhaseMechanism hh hd hp ha ε (Real.log (1 / δ)) T 0 subgrad hsub_m 0 S)
```

### `DPTheory.HG08.empLoss` (`def`, L10699)

```lean
def DPTheory.HG08.empLoss :
{Z : Type u_1} → {d N : ℕ} → (Z → (Fin d → ℝ) → ℝ) → (Fin N → Z) → (Fin d → ℝ) → ℝ
:=
fun {Z} {d N} loss S x => (∑ k, loss (S k) x) / ↑N
```

### `DPTheory.HG08.popLoss` (`def`, L10704)

```lean
def DPTheory.HG08.popLoss :
{Z : Type u_1} →
  [inst : MeasurableSpace Z] →
    {d : ℕ} → (Z → (Fin d → ℝ) → ℝ) → MeasureTheory.Measure Z → (Fin d → ℝ) → ℝ
:=
fun {Z} [MeasurableSpace Z] {d} loss D x => ∫ (z : Z), loss z x ∂D
```

### `DPTheory.HG08.zeroVectorMechanism` (`def`, L12003)

```lean
def DPTheory.HG08.zeroVectorMechanism :
{Z : Type u_1} → (d n : ℕ) → (Fin n → Z) → MeasureTheory.Measure (Fin d → ℝ)
:=
fun {Z} d n x => MeasureTheory.Measure.dirac 0
```

### `DPTheory.HG08.blockFTRLStepKernelJoint` (`def`, L12279)

```lean
def DPTheory.HG08.blockFTRLStepKernelJoint :
{Z : Type u_1} →
  {d N : ℕ} →
    {h p a : ℝ} →
      0 < h →
        0 < ↑d →
          2 ≤ p →
            0 < a →
              ℝ →
                ℝ →
                  ℕ →
                    ℕ →
                      (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ) →
                        (∀ (z : Z), Measurable (subgrad z)) →
                          (Fin N → Z) →
                            (t : ℕ) →
                              ProbabilityTheory.Kernel
                                (DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p) ×
                                  (Fin t → Fin (DPTheory.HG08.flatBlockDim d h p) → ℝ))
                                (Fin (DPTheory.HG08.flatBlockDim d h p) → ℝ)
:=
fun {Z} {d N} {h p a} hh hd hp ha ε H T j subgrad hsub_m S t =>
  DPTheory.HG08.gaussianPiKernel
    (fun q idx =>
      have ic := finProdFinEquiv.symm idx;
      DPTheory.HG08.batchClippedGrad h p j (↑ic.1) subgrad S
        (DPTheory.HG08.ftrlQueryRule h p a j q.1 t q.2) ic.2)
    ⋯ (DPTheory.HG08.blockNoiseVarVec d h p ε H N T j)
```

### `DPTheory.HG08.ftrlPhaseTranscriptKernelJoint` (`def`, L12325)

```lean
def DPTheory.HG08.ftrlPhaseTranscriptKernelJoint :
{Z : Type u_1} →
  {d N : ℕ} →
    {h p a : ℝ} →
      0 < h →
        0 < ↑d →
          2 ≤ p →
            0 < a →
              ℝ →
                ℝ →
                  ℕ →
                    ℕ →
                      (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ) →
                        (∀ (z : Z), Measurable (subgrad z)) →
                          (Fin N → Z) →
                            (t : ℕ) →
                              ProbabilityTheory.Kernel
                                (DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p))
                                (Fin t → Fin (DPTheory.HG08.flatBlockDim d h p) → ℝ)
:=
fun {Z} {d N} {h p a} hh hd hp ha ε H T j subgrad hsub_m S x =>
  Nat.brecOn x
    (DPTheory.HG08.ftrlPhaseTranscriptKernelJoint._f hh hd hp ha ε H T j subgrad hsub_m S)
```

### `DPTheory.HG08.ftrlPhaseMechanismKernel` (`def`, L12389)

```lean
def DPTheory.HG08.ftrlPhaseMechanismKernel :
{Z : Type u_1} →
  {d N : ℕ} →
    {h p a : ℝ} →
      0 < h →
        0 < ↑d →
          2 ≤ p →
            0 < a →
              ℝ →
                ℝ →
                  ℕ →
                    ℕ →
                      (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ) →
                        (∀ (z : Z), Measurable (subgrad z)) →
                          (Fin N → Z) →
                            ProbabilityTheory.Kernel
                              (DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p))
                              (DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p))
:=
fun {Z} {d N} {h p a} hh hd hp ha ε H T j subgrad hsub_m S =>
  (ProbabilityTheory.Kernel.id.compProd
        ((DPTheory.HG08.ftrlPhaseTranscriptKernelJoint hh hd hp ha ε H T j subgrad hsub_m S T).comap
          Prod.fst ⋯)).map
    fun q => DPTheory.HG08.ftrlRelease h p a j q.1 T q.2
```

### `DPTheory.HG08.ftrlPhaseKernel` (`def`, L12459)

```lean
def DPTheory.HG08.ftrlPhaseKernel :
{Z : Type u_1} →
  {d n : ℕ} →
    {h p a : ℝ} →
      0 < h →
        0 < ↑d →
          2 ≤ p →
            0 < a →
              ℝ →
                ℝ →
                  ℕ →
                    (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ) →
                      (∀ (z : Z), Measurable (subgrad z)) →
                        (j : ℕ) →
                          (Fin (DPTheory.HG08.dyadicBatchSize n j) → Z) →
                            ProbabilityTheory.Kernel
                              (Fin j →
                                DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p))
                              (DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p))
:=
fun {Z} {d n} {h p a} hh hd hp ha ε H T subgrad hsub_m j batch =>
  let prevCenter := fun hist => if hj : 0 < j then hist ⟨j - 1, ⋯⟩ else 0;
  have hprev_m := ⋯;
  if _hN : 1 ≤ DPTheory.HG08.dyadicBatchSize n j then
    (DPTheory.HG08.ftrlPhaseMechanismKernel hh hd hp ha ε H T j subgrad hsub_m batch).comap
      prevCenter hprev_m
  else ProbabilityTheory.Kernel.deterministic prevCenter hprev_m
```

### `DPTheory.HG08.localizedFTRLTranscript` (`def`, L12515)

```lean
def DPTheory.HG08.localizedFTRLTranscript :
{Z : Type u_1} →
  {d n : ℕ} →
    {h p a : ℝ} →
      0 < h →
        0 < ↑d →
          2 ≤ p →
            0 < a →
              ℝ →
                ℝ →
                  ℕ →
                    (J : ℕ) →
                      (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ) →
                        (∀ (z : Z), Measurable (subgrad z)) →
                          (Fin n → Z) →
                            MeasureTheory.Measure
                              (Fin J →
                                DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p))
:=
fun {Z} {d n} {h p a} hh hd hp ha ε H T J subgrad hsub_m S =>
  DPTheory.adaptivePi
    (fun j S' =>
      DPTheory.HG08.ftrlPhaseKernel hh hd hp ha ε H T subgrad hsub_m j
        (DPTheory.HG08.dyadicBatch j S'))
    J S
```

### `DPTheory.HG08.localizedFTRLMechanism` (`def`, L12529)

```lean
def DPTheory.HG08.localizedFTRLMechanism :
{Z : Type u_1} →
  {d n : ℕ} →
    {h p a : ℝ} →
      0 < h →
        0 < ↑d →
          2 ≤ p →
            0 < a →
              ℝ →
                ℝ →
                  ℕ →
                    ℕ →
                      (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ) →
                        (∀ (z : Z), Measurable (subgrad z)) →
                          (Fin n → Z) → MeasureTheory.Measure (Fin d → ℝ)
:=
fun {Z} {d n} {h p a} hh hd hp ha ε H T J subgrad hsub_m S =>
  MeasureTheory.Measure.map
    (fun hist => DPTheory.HG08.blockSum (if hJ : 0 < J then hist ⟨J - 1, ⋯⟩ else 0))
    (DPTheory.HG08.localizedFTRLTranscript hh hd hp ha ε H T J subgrad hsub_m S)
```

### `DPTheory.HG08.popRisk` (`def`, L13550)

```lean
def DPTheory.HG08.popRisk :
{Z : Type u_1} →
  [inst : MeasurableSpace Z] →
    {d : ℕ} → MeasureTheory.Measure Z → (Z → (Fin d → ℝ) → ℝ) → (Fin d → ℝ) → ℝ
:=
fun {Z} [MeasurableSpace Z] {d} D loss x => ∫ (z : Z), loss z x ∂D
```

### `DPTheory.HG08.ftrlStepKernelS` (`def`, L14369)

```lean
def DPTheory.HG08.ftrlStepKernelS :
{Z : Type u_1} →
  [inst : MeasurableSpace Z] →
    {d N : ℕ} →
      {h p a : ℝ} →
        0 < h →
          0 < ↑d →
            2 ≤ p →
              0 < a →
                ℝ →
                  ℝ →
                    ℕ →
                      ℕ →
                        (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ) →
                          Measurable (Function.uncurry subgrad) →
                            (t : ℕ) →
                              ProbabilityTheory.Kernel
                                (((Fin N → Z) ×
                                    DPTheory.HG08.LiftedVec d
                                      (DPTheory.HG08.numBlockSteps h (↑d) p)) ×
                                  (Fin t → Fin (DPTheory.HG08.flatBlockDim d h p) → ℝ))
                                (Fin (DPTheory.HG08.flatBlockDim d h p) → ℝ)
:=
fun {Z} [MeasurableSpace Z] {d N} {h p a} hh hd hp ha ε H T j subgrad hsub_joint t =>
  let m := fun q idx =>
    have ic := finProdFinEquiv.symm idx;
    DPTheory.HG08.batchClippedGrad h p j (↑ic.1) subgrad q.1.1
      (DPTheory.HG08.ftrlQueryRule h p a j q.1.2 t q.2) ic.2;
  have hm := ⋯;
  DPTheory.HG08.gaussianPiKernel m hm (DPTheory.HG08.blockNoiseVarVec d h p ε H N T j)
```

### `DPTheory.HG08.ftrlPhaseTranscriptKernelS` (`def`, L14417)

```lean
def DPTheory.HG08.ftrlPhaseTranscriptKernelS :
{Z : Type u_1} →
  [inst : MeasurableSpace Z] →
    {d N : ℕ} →
      {h p a : ℝ} →
        0 < h →
          0 < ↑d →
            2 ≤ p →
              0 < a →
                ℝ →
                  ℝ →
                    ℕ →
                      ℕ →
                        (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ) →
                          Measurable (Function.uncurry subgrad) →
                            (t : ℕ) →
                              ProbabilityTheory.Kernel
                                ((Fin N → Z) ×
                                  DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p))
                                (Fin t → Fin (DPTheory.HG08.flatBlockDim d h p) → ℝ)
:=
fun {Z} [MeasurableSpace Z] {d N} {h p a} hh hd hp ha ε H T j subgrad hsub_joint x =>
  Nat.brecOn x (DPTheory.HG08.ftrlPhaseTranscriptKernelS._f hh hd hp ha ε H T j subgrad hsub_joint)
```

### `DPTheory.HG08.ftrlPhaseMechanismKernelS` (`def`, L14485)

```lean
def DPTheory.HG08.ftrlPhaseMechanismKernelS :
{Z : Type u_1} →
  [inst : MeasurableSpace Z] →
    {d N : ℕ} →
      {h p a : ℝ} →
        0 < h →
          0 < ↑d →
            2 ≤ p →
              0 < a →
                ℝ →
                  ℝ →
                    ℕ →
                      ℕ →
                        (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ) →
                          Measurable (Function.uncurry subgrad) →
                            ProbabilityTheory.Kernel
                              ((Fin N → Z) ×
                                DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p))
                              (DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p))
:=
fun {Z} [MeasurableSpace Z] {d N} {h p a} hh hd hp ha ε H T j subgrad hsub_joint =>
  have Ktr := DPTheory.HG08.ftrlPhaseTranscriptKernelS hh hd hp ha ε H T j subgrad hsub_joint T;
  (ProbabilityTheory.Kernel.id.compProd (Ktr.comap Prod.fst ⋯)).map fun q =>
    DPTheory.HG08.ftrlRelease h p a j q.1.2 T q.2
```

### `DPTheory.HG08.splitPreSucc` (`def`, L14714)

```lean
def DPTheory.HG08.splitPreSucc :
{Z : Type u_1} →
  {n : ℕ} →
    (k : ℕ) →
      (Fin (DPTheory.HG08.dyadicBatchOffset n (k + 1)) → Z) →
        Fin (DPTheory.HG08.dyadicBatchOffset n k) → Z
:=
fun {Z} {n} k pre r => pre ⟨↑r, ⋯⟩
```

### `DPTheory.HG08.splitBatchSucc` (`def`, L14718)

```lean
def DPTheory.HG08.splitBatchSucc :
{Z : Type u_1} →
  {n : ℕ} →
    (k : ℕ) →
      (Fin (DPTheory.HG08.dyadicBatchOffset n (k + 1)) → Z) →
        Fin (DPTheory.HG08.dyadicBatchSize n k) → Z
:=
fun {Z} {n} k pre r => pre ⟨DPTheory.HG08.dyadicBatchOffset n k + ↑r, ⋯⟩
```

### `DPTheory.HG08.HMinus` (`def`, L15746)

```lean
def DPTheory.HG08.HMinus :
ℝ → ℝ → ℝ → ℝ
:=
fun D n δ => min D (Real.log (1 / (n * δ)))
```

### `DPTheory.HG08.supportReal` (`def`, L15754)

```lean
def DPTheory.HG08.supportReal :
ℝ → ℝ → ℝ → ℝ → ℝ
:=
fun m b E H₀ => min m (max 1 (max (10 ^ 48 * H₀ / b) (m ^ 2 * b * H₀ / E ^ 2)))
```

### `DPTheory.HG08.supportRaw` (`def`, L15758)

```lean
def DPTheory.HG08.supportRaw :
ℕ → ℕ → ℝ → ℝ → ℕ
:=
fun m b E H₀ => ⌈DPTheory.HG08.supportReal (↑m) (↑b) E H₀⌉₊
```

### `DPTheory.HG08.protoCountRaw` (`def`, L15762)

```lean
def DPTheory.HG08.protoCountRaw :
ℕ → ℕ → ℝ → ℝ → ℕ
:=
fun m b E H₀ =>
  have D := ↑m * ↑b;
  have u := ↑(DPTheory.HG08.supportRaw m b E H₀) * ↑b;
  ⌈10 ^ (-14) * D / √(u * H₀)⌉₊
```

### `DPTheory.HG08.protoCountParam` (`def`, L15772)

```lean
def DPTheory.HG08.protoCountParam :
ℕ → ℕ → ℕ → ℝ → ℝ → ℕ
:=
fun m b n E H₀ =>
  if n < DPTheory.HG08.protoCountRaw m b E H₀ then n else DPTheory.HG08.protoCountRaw m b E H₀
```

### `DPTheory.HG08.linLoss` (`def`, L16480)

```lean
def DPTheory.HG08.linLoss :
{d : ℕ} → (Fin d → ℝ) → (Fin d → ℝ) → ℝ
:=
fun {d} z x => -DPTheory.HG08.vecIP z x
```

### `DPTheory.HG08.unifIcc` (`def`, L16499)

```lean
def DPTheory.HG08.unifIcc :
MeasureTheory.Measure ℝ
:=
ENNReal.ofReal (1 / 2) • MeasureTheory.volume.restrict (Set.Icc (-1) 1)
```

### `DPTheory.HG08.unifCube` (`def`, L16511)

```lean
def DPTheory.HG08.unifCube :
(d : ℕ) → MeasureTheory.Measure (Fin d → ℝ)
:=
fun d => MeasureTheory.Measure.pi fun x => DPTheory.HG08.unifIcc
```

### `DPTheory.HG08.SparseMask` (`abbrev`, L16660)

```lean
abbrev DPTheory.HG08.SparseMask :
ℕ → ℕ → Type
:=
fun d s => { I // I.card = s }
```

### `DPTheory.HG08.protoVec` (`def`, L16714)

```lean
def DPTheory.HG08.protoVec :
{d M s : ℕ} → (Fin M → DPTheory.HG08.SparseMask d s) → (Fin M → Fin d → Bool) → Fin M → Fin d → ℝ
:=
fun {d M s} I b l j => if j ∈ ↑(I l) then DPTheory.HG08.signVal (b l j) else 0
```

### `DPTheory.HG08.protoRec` (`def`, L16719)

```lean
def DPTheory.HG08.protoRec :
{d M : ℕ} →
  (s : ℕ) → ℝ → (Fin M → DPTheory.HG08.SparseMask d s) → (Fin M → Fin d → Bool) → Fin M → Fin d → ℝ
:=
fun {d M} s p I b l => (1 / ↑s ^ (1 / DPTheory.HG08.dualExp p)) • DPTheory.HG08.protoVec I b l
```

### `DPTheory.HG08.scoDist` (`def`, L18892)

```lean
def DPTheory.HG08.scoDist :
{d M s : ℕ} →
  ℝ →
    ℝ →
      (Fin M → DPTheory.HG08.SparseMask d s) →
        (Fin M → Fin d → Bool) → MeasureTheory.Measure (Fin d → ℝ)
:=
fun {d M s} p γ₀ I b =>
  ENNReal.ofReal (1 - γ₀) • MeasureTheory.Measure.dirac 0 +
    ∑ l, ENNReal.ofReal (γ₀ / ↑M) • MeasureTheory.Measure.dirac (DPTheory.HG08.protoRec s p I b l)
```

### `DPTheory.HG08.matIP` (`def`, L21070)

```lean
def DPTheory.HG08.matIP :
{m b : ℕ} → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ → ℝ
:=
fun {m b} A B => ∑ i, ∑ j, A i j * B i j
```

### `DPTheory.HG08.matrixThinSVD_V` (`def`, L21655)

```lean
def DPTheory.HG08.matrixThinSVD_V :
{m b : ℕ} → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ
:=
fun {m b} X =>
  (Matrix.diagonal fun i =>
      if DPTheory.HG08.singularVal X i = 0 then 0 else (DPTheory.HG08.singularVal X i)⁻¹) *
    ((DPTheory.HG08.gramEigenvectorMat X).transpose * X)
```

### `DPTheory.HG08.MatrixLiftedFeasibleSet` (`def`, L22232)

```lean
def DPTheory.HG08.MatrixLiftedFeasibleSet :
(m b : ℕ) →
  (h p : ℝ) → Set (Fin (DPTheory.HG08.numBlockSteps h (↑m) p + 1) → Matrix (Fin m) (Fin b) ℝ)
:=
fun m b h p =>
  {X |
    DPTheory.HG08.schattenNorm p (∑ i, X i) ≤ 1 ∧
      (∀ (i : Fin (DPTheory.HG08.numBlockSteps h (↑m) p + 1)),
          DPTheory.HG08.schattenNorm (DPTheory.HG08.auxR p) (X i) ≤
            DPTheory.HG08.blockRadius h (↑m) p ↑i) ∧
        DPTheory.HG08.schattenNorm 2 (X 0) ≤ h ^ (1 / 2 - 1 / p) ∧
          ∀ (i : Fin (DPTheory.HG08.numBlockSteps h (↑m) p + 1)),
            0 < ↑i →
              DPTheory.HG08.schattenInfNorm (X i) ≤
                2 * DPTheory.HG08.blockThresh h (↑m) p ↑i ^ (-(1 / p))}
```

### `DPTheory.HG08.flatMatBlockDim` (`def`, L22462)

```lean
def DPTheory.HG08.flatMatBlockDim :
ℕ → ℕ → ℝ → ℝ → ℕ
:=
fun m b h p => (DPTheory.HG08.numBlockSteps h (↑m) p + 1) * (m * b)
```

### `DPTheory.HG08.flatMatBlockEquiv` (`def`, L22466)

```lean
def DPTheory.HG08.flatMatBlockEquiv :
(m b : ℕ) →
  (h p : ℝ) →
    Fin (DPTheory.HG08.numBlockSteps h (↑m) p + 1) × Fin m × Fin b ≃
      Fin (DPTheory.HG08.flatMatBlockDim m b h p)
:=
fun m b h p =>
  ((Equiv.refl (Fin (DPTheory.HG08.numBlockSteps h (↑m) p + 1))).prodCongr finProdFinEquiv).trans
    finProdFinEquiv
```

### `DPTheory.HG08.matrixBatchClippedGrad` (`def`, L22471)

```lean
def DPTheory.HG08.matrixBatchClippedGrad :
{Z : Type u_1} →
  {m b N : ℕ} →
    ℝ →
      ℝ →
        ℕ →
          ℕ →
            (Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ) →
              (Fin N → Z) → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ
:=
fun {Z} {m b N} h p j i subgrad S X =>
  (1 / ↑N) •
    ∑ k, DPTheory.HG08.spectralClip (DPTheory.HG08.blockClipThresh h (↑m) p j i) (subgrad (S k) X)
```

### `DPTheory.HG08.matBlockNoiseVarVec` (`def`, L22540)

```lean
def DPTheory.HG08.matBlockNoiseVarVec :
(m b : ℕ) → (h p : ℝ) → ℝ → ℝ → ℕ → ℕ → ℕ → Fin (DPTheory.HG08.flatMatBlockDim m b h p) → NNReal
:=
fun m b h p ε H N T j idx =>
  let blk := ↑((DPTheory.HG08.flatMatBlockEquiv m b h p).symm idx).1;
  Nonneg.mk (DPTheory.HG08.blockNoiseStd h (↑m) p ε H N T j blk ^ 2) ⋯
```

### `DPTheory.HG08.matrixBlockFTRLStepKernel` (`def`, L22548)

```lean
def DPTheory.HG08.matrixBlockFTRLStepKernel :
{Z : Type u_1} →
  {m b N : ℕ} →
    (h p : ℝ) →
      ℝ →
        ℝ →
          ℕ →
            (j : ℕ) →
              (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ) →
                (queryRule :
                    (k : ℕ) →
                      (Fin k → Fin (DPTheory.HG08.flatMatBlockDim m b h p) → ℝ) →
                        Matrix (Fin m) (Fin b) ℝ) →
                  (∀ (S : Fin N → Z) (k : ℕ),
                      Measurable fun hist idx =>
                        have irc := (DPTheory.HG08.flatMatBlockEquiv m b h p).symm idx;
                        DPTheory.HG08.matrixBatchClippedGrad h p j (↑irc.1) subgrad S
                          (queryRule k hist) irc.2.1 irc.2.2) →
                    (k : ℕ) →
                      (Fin N → Z) →
                        ProbabilityTheory.Kernel
                          (Fin k → Fin (DPTheory.HG08.flatMatBlockDim m b h p) → ℝ)
                          (Fin (DPTheory.HG08.flatMatBlockDim m b h p) → ℝ)
:=
fun {Z} {m b N} h p ε H T j subgrad queryRule hmeas k S =>
  DPTheory.HG08.gaussianPiKernel
    (fun hist idx =>
      have irc := (DPTheory.HG08.flatMatBlockEquiv m b h p).symm idx;
      DPTheory.HG08.matrixBatchClippedGrad h p j (↑irc.1) subgrad S (queryRule k hist) irc.2.1
        irc.2.2)
    ⋯ (DPTheory.HG08.matBlockNoiseVarVec m b h p ε H N T j)
```

### `DPTheory.HG08.matrixBlockFTRLTranscript` (`def`, L22578)

```lean
def DPTheory.HG08.matrixBlockFTRLTranscript :
{Z : Type u_1} →
  {m b N : ℕ} →
    (h p : ℝ) →
      ℝ →
        ℝ →
          (T j : ℕ) →
            (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ) →
              (queryRule :
                  (k : ℕ) →
                    (Fin k → Fin (DPTheory.HG08.flatMatBlockDim m b h p) → ℝ) →
                      Matrix (Fin m) (Fin b) ℝ) →
                (∀ (S : Fin N → Z) (k : ℕ),
                    Measurable fun hist idx =>
                      have irc := (DPTheory.HG08.flatMatBlockEquiv m b h p).symm idx;
                      DPTheory.HG08.matrixBatchClippedGrad h p j (↑irc.1) subgrad S
                        (queryRule k hist) irc.2.1 irc.2.2) →
                  (Fin N → Z) →
                    MeasureTheory.Measure (Fin T → Fin (DPTheory.HG08.flatMatBlockDim m b h p) → ℝ)
:=
fun {Z} {m b N} h p ε H T j subgrad queryRule hmeas S =>
  DPTheory.adaptivePi (DPTheory.HG08.matrixBlockFTRLStepKernel h p ε H T j subgrad queryRule hmeas)
    T S
```

### `DPTheory.HG08.vectorERMMechanism` (`def`, L24932)

```lean
def DPTheory.HG08.vectorERMMechanism :
{Z : Type u_1} →
  [DecidableEq Z] →
    {d n : ℕ} →
      {p ε δ : ℝ} →
        1 ≤ d →
          1 ≤ n →
            2 ≤ p →
              0 < ε →
                1 ≤ Real.log (1 / δ) →
                  (Z → (Fin d → ℝ) → ℝ) →
                    (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ) →
                      (∀ (z : Z), Measurable (subgrad z)) →
                        (Fin n → Z) → MeasureTheory.Measure (Fin d → ℝ)
:=
fun {Z} [DecidableEq Z] {d n} {p ε δ} hd1 hn1 hp hε0 hH1 loss subgrad hsub_m =>
  let H := Real.log (1 / δ);
  let E := ↑n * ε;
  have loss0 := fun z x => loss z x - loss z 0;
  if ↑d ≤ H then
    if 4 * ↑d / E < 1 then fun S =>
      DPTheory.HG08.gibbsMeasure (DPTheory.HG08.lpBallMeasure d p) (E / 4) fun x =>
        if x ∈ DPTheory.HG08.lpUnitBall d p then (∑ i, loss0 (S i) x) / ↑n else 0
    else DPTheory.HG08.zeroVectorMechanism d n
  else
    if ↑d ≤ E then
      have Bp := ↑d ^ (1 - 1 / p) * H ^ (1 / p) * ↑d ^ (1 / p - 1 / p) / E;
      if 1001 * Bp < 1 then fun S =>
        DPTheory.HG08.gibbsMeasure (DPTheory.HG08.lpBallMeasure d p) (↑d / (1000 * Bp))
          (DPTheory.HG08.gibbsLinearPotential p p p Bp 0 loss0 S)
      else DPTheory.HG08.zeroVectorMechanism d n
    else
      if p * √H ≤ E ∧ 172800150 * (↑d * H / E ^ 2) ^ (1 / p) ≤ 1 then
        let h := E / (p * √H);
        have hh := ⋯;
        have hd0 := ⋯;
        let a := (↑d / h ^ 2) ^ (1 / p);
        have ha := ⋯;
        have T := max 1 ⌈p * ↑d ^ 2 / a ^ 2⌉₊;
        DPTheory.HG08.ftrlERMMechanism hh hd0 hp ha ε δ T subgrad hsub_m
      else DPTheory.HG08.zeroVectorMechanism d n
```

### `DPTheory.HG08.scoRegExp` (`def`, L25204)

```lean
def DPTheory.HG08.scoRegExp :
ℕ → ℕ → ℝ → ℝ
:=
fun d n p => if d ≤ n then 2 else p
```

### `DPTheory.HG08.vectorSCOMechanism` (`def`, L25207)

```lean
def DPTheory.HG08.vectorSCOMechanism :
{Z : Type u_1} →
  [inst : MeasurableSpace Z] →
    [DecidableEq Z] →
      {d n : ℕ} →
        {p ε δ : ℝ} →
          1 ≤ d →
            1 ≤ n →
              2 ≤ p →
                0 < ε →
                  1 ≤ Real.log (1 / δ) →
                    (Z → (Fin d → ℝ) → ℝ) →
                      (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ) →
                        Measurable (Function.uncurry subgrad) →
                          (Fin n → Z) → MeasureTheory.Measure (Fin d → ℝ)
:=
fun {Z} [MeasurableSpace Z] [DecidableEq Z] {d n} {p ε δ} hd1 hn1 hp hε0 hH1 loss subgrad
    hsub_joint =>
  let H := Real.log (1 / δ);
  let E := ↑n * ε;
  have l := DPTheory.HG08.scoRegExp d n p;
  have Rl := ↑d ^ (1 / l - 1 / p);
  have Nreg := Rl * ↑n ^ (-(1 / l));
  have loss0 := fun z x => loss z x - loss z 0;
  if ↑d ≤ H then
    if 4 * ↑d / E + 5 * Nreg < 1 then fun S =>
      DPTheory.HG08.gibbsMeasure (DPTheory.HG08.lpBallMeasure d p) (E / 4) fun x =>
        if x ∈ DPTheory.HG08.lpUnitBall d p then
          (∑ i, loss0 (S i) x) / ↑n + Nreg * DPTheory.HG08.lpNormPow l x / Rl ^ l
        else 0
    else DPTheory.HG08.zeroVectorMechanism d n
  else
    if ↑d ≤ E then
      have Bp := ↑d ^ (1 - 1 / p) * H ^ (1 / p) * ↑d ^ (1 / p - 1 / p) / E;
      if 1001 * Bp + 5 * Nreg < 1 then fun S =>
        DPTheory.HG08.gibbsMeasure (DPTheory.HG08.lpBallMeasure d p) (↑d / (1000 * Bp))
          (DPTheory.HG08.gibbsLinearPotential p p l Bp Nreg loss0 S)
      else DPTheory.HG08.zeroVectorMechanism d n
    else
      if p * √H ≤ E ∧ 810000000000 * p ^ 2 * (↑d * H / E ^ 2) ^ (1 / p) ≤ 1 then
        let h := E / (p * √H);
        have hh := ⋯;
        have hd0 := ⋯;
        let a := (↑d / h ^ 2) ^ (1 / p);
        have ha := ⋯;
        have T := max 1 ⌈p * ↑d ^ 2 / a ^ 2⌉₊;
        have J := Nat.log 2 n;
        have hsub_m := ⋯;
        DPTheory.HG08.localizedFTRLMechanism hh hd0 hp ha ε H T J subgrad hsub_m
      else DPTheory.HG08.zeroVectorMechanism d n
```

### `DPTheory.HG08.vecToMat` (`def`, L25810)

```lean
def DPTheory.HG08.vecToMat :
{m b : ℕ} → (Fin (m * b) → ℝ) → Matrix (Fin m) (Fin b) ℝ
:=
fun {m b} v r c => v (finProdFinEquiv (r, c))
```

### `DPTheory.HG08.matLinLoss` (`def`, L26829)

```lean
def DPTheory.HG08.matLinLoss :
{m b : ℕ} → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ → ℝ
:=
fun {m b} Z X => -DPTheory.HG08.matIP Z X
```

### `DPTheory.HG08.liftRowMask` (`def`, L27453)

```lean
def DPTheory.HG08.liftRowMask :
{m b s : ℕ} → DPTheory.HG08.SparseMask m s → DPTheory.HG08.SparseMask (m * b) (s * b)
:=
fun {m b s} mask => ⟨{idx | (finProdFinEquiv.symm idx).1 ∈ ↑mask}, ⋯⟩
```

### `DPTheory.HG08.matProto` (`def`, L27465)

```lean
def DPTheory.HG08.matProto :
{m b M s : ℕ} →
  (Fin M → DPTheory.HG08.SparseMask m s) →
    (Fin M → Fin (m * b) → Bool) → Fin M → Matrix (Fin m) (Fin b) ℝ
:=
fun {m b M s} I bm l r c =>
  if r ∈ ↑(I l) then DPTheory.HG08.signVal (bm l (finProdFinEquiv (r, c))) else 0
```

### `DPTheory.HG08.matProtoRec` (`def`, L27470)

```lean
def DPTheory.HG08.matProtoRec :
{m b M : ℕ} →
  (s : ℕ) →
    ℝ →
      (Fin M → DPTheory.HG08.SparseMask m s) →
        (Fin M → Fin (m * b) → Bool) → Fin M → Matrix (Fin m) (Fin b) ℝ
:=
fun {m b M} s p I bm l =>
  (1 / (↑s ^ (1 / DPTheory.HG08.dualExp p) * √↑b)) • DPTheory.HG08.matProto I bm l
```

### `DPTheory.HG08.matScoDist` (`def`, L28850)

```lean
def DPTheory.HG08.matScoDist :
{m b M s : ℕ} →
  ℝ →
    ℝ →
      (Fin M → DPTheory.HG08.SparseMask m s) →
        (Fin M → Fin (m * b) → Bool) → MeasureTheory.Measure (Matrix (Fin m) (Fin b) ℝ)
:=
fun {m b M s} p γ₀ I bm =>
  ENNReal.ofReal (1 - γ₀) • MeasureTheory.Measure.dirac 0 +
    ∑ l,
      ENNReal.ofReal (γ₀ / ↑M) • MeasureTheory.Measure.dirac (DPTheory.HG08.matProtoRec s p I bm l)
```

### `DPTheory.HG08.matWordProd` (`def`, L30400)

```lean
def DPTheory.HG08.matWordProd :
{n : ℕ} →
  Matrix (Fin n) (Fin n) ℝ →
    Matrix (Fin n) (Fin n) ℝ → (v : ℕ) → (Fin v → Bool) → Matrix (Fin n) (Fin n) ℝ
:=
fun {n} Z H x x_1 =>
  Nat.brecOn (motive := fun x => (Fin x → Bool) → Matrix (Fin n) (Fin n) ℝ) x
    (DPTheory.HG08.matWordProd._f Z H) x_1
```

### `DPTheory.HG08.wordCount` (`def`, L30406)

```lean
def DPTheory.HG08.wordCount :
{v : ℕ} → (Fin v → Bool) → ℕ
:=
fun {v} w => {i | w i = true}.card
```

### `DPTheory.HG08.schattenNormPow` (`def`, L31322)

```lean
def DPTheory.HG08.schattenNormPow :
{m b : ℕ} → ℝ → Matrix (Fin m) (Fin b) ℝ → ℝ
:=
fun {m b} p X => DPTheory.HG08.schattenNorm p X ^ p
```

### `DPTheory.HG08.matUnitBall` (`def`, L31398)

```lean
def DPTheory.HG08.matUnitBall :
(m b : ℕ) → ℝ → Set (Matrix (Fin m) (Fin b) ℝ)
:=
fun m b p => {X | DPTheory.HG08.schattenNorm p X ≤ 1}
```

### `DPTheory.HG08.matUnitBallVec` (`def`, L31402)

```lean
def DPTheory.HG08.matUnitBallVec :
(m b : ℕ) → ℝ → Set (Fin (m * b) → ℝ)
:=
fun m b p => {v | DPTheory.HG08.schattenNorm p (DPTheory.HG08.vecToMat v) ≤ 1}
```

### `DPTheory.HG08.matBallMeasure` (`def`, L31406)

```lean
def DPTheory.HG08.matBallMeasure :
(m b : ℕ) → ℝ → MeasureTheory.Measure (Fin (m * b) → ℝ)
:=
fun m b p => MeasureTheory.volume.restrict (DPTheory.HG08.matUnitBallVec m b p)
```

### `DPTheory.HG08.MatSubWeibullGibbsEq8` (`def`, L31726)

```lean
def DPTheory.HG08.MatSubWeibullGibbsEq8 :
(m b : ℕ) → ℝ → ℝ → ℝ → ℝ → ((Fin (m * b) → ℝ) → ℝ) → Prop
:=
fun m b p k s κ V =>
  ∀ (g : (Fin (m * b) → ℝ) → ℝ),
    Measurable g →
      (∀ (x y : Fin (m * b) → ℝ),
          x ∈ DPTheory.HG08.matUnitBallVec m b p →
            y ∈ DPTheory.HG08.matUnitBallVec m b p →
              |g x - g y| ≤ DPTheory.HG08.schattenNorm s (DPTheory.HG08.vecToMat (x - y))) →
        ∀ (t : ℝ),
          have π := DPTheory.HG08.gibbsMeasure (DPTheory.HG08.matBallMeasure m b p) k V;
          Real.log
              (∫ (x : Fin (m * b) → ℝ), Real.exp (t * (g x - ∫ (y : Fin (m * b) → ℝ), g y ∂π)) ∂π) ≤
            |t| ^ DPTheory.HG08.dualExp s /
              (DPTheory.HG08.dualExp s * (2 * s * κ) ^ (DPTheory.HG08.dualExp s - 1))
```

### `DPTheory.HG08.matGibbsLinearPotential` (`def`, L32442)

```lean
def DPTheory.HG08.matGibbsLinearPotential :
{Z : Type u_1} →
  {m b n : ℕ} →
    ℝ → ℝ → ℝ → ℝ → ℝ → (Z → Matrix (Fin m) (Fin b) ℝ → ℝ) → (Fin n → Z) → (Fin (m * b) → ℝ) → ℝ
:=
fun {Z} {m b n} p s l Bs Nreg loss S v =>
  if v ∈ DPTheory.HG08.matUnitBallVec m b p then
    (∑ i, loss (S i) (DPTheory.HG08.vecToMat v)) / ↑n +
        Bs * DPTheory.HG08.schattenNormPow s (DPTheory.HG08.vecToMat v) /
          (↑m ^ (1 / s - 1 / p)) ^ s +
      Nreg * DPTheory.HG08.schattenNormPow l (DPTheory.HG08.vecToMat v) / (↑m ^ (1 / l - 1 / p)) ^ l
  else 0
```

### `DPTheory.HG08.matGibbsMeasure` (`def`, L32452)

```lean
def DPTheory.HG08.matGibbsMeasure :
(m b : ℕ) → ℝ → ℝ → ((Fin (m * b) → ℝ) → ℝ) → MeasureTheory.Measure (Matrix (Fin m) (Fin b) ℝ)
:=
fun m b p k V =>
  MeasureTheory.Measure.map DPTheory.HG08.vecToMat
    (DPTheory.HG08.gibbsMeasure (DPTheory.HG08.matBallMeasure m b p) k V)
```

### `DPTheory.HG08.LiftedMat` (`abbrev`, L33643)

```lean
abbrev DPTheory.HG08.LiftedMat :
ℕ → ℕ → ℕ → Type
:=
fun m b L => Fin (L + 1) → Matrix (Fin m) (Fin b) ℝ
```

### `DPTheory.HG08.matBlockSum` (`def`, L33646)

```lean
def DPTheory.HG08.matBlockSum :
{m b L : ℕ} → DPTheory.HG08.LiftedMat m b L → Matrix (Fin m) (Fin b) ℝ
:=
fun {m b L} X => ∑ i, X i
```

### `DPTheory.HG08.matBlockTailSum` (`def`, L33650)

```lean
def DPTheory.HG08.matBlockTailSum :
{m b L : ℕ} → DPTheory.HG08.LiftedMat m b L → Matrix (Fin m) (Fin b) ℝ
:=
fun {m b L} X => ∑ i, if 0 < ↑i then X i else 0
```

### `DPTheory.HG08.matLiftedIP` (`def`, L33654)

```lean
def DPTheory.HG08.matLiftedIP :
{m b L : ℕ} → DPTheory.HG08.LiftedMat m b L → DPTheory.HG08.LiftedMat m b L → ℝ
:=
fun {m b L} G X => ∑ i, DPTheory.HG08.matIP (G i) (X i)
```

### `DPTheory.HG08.matBlockNormSq` (`def`, L33658)

```lean
def DPTheory.HG08.matBlockNormSq :
{m b : ℕ} → (h p : ℝ) → DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p) → ℝ
:=
fun {m b} h p X =>
  DPTheory.HG08.schattenNorm 2 (X 0) ^ 2 / h ^ (1 - 2 / p) +
    ∑ i,
      DPTheory.HG08.blockWeight h (↑m) p ↑i *
          DPTheory.HG08.schattenNorm (DPTheory.HG08.auxR p) (X i) ^ 2 /
        DPTheory.HG08.blockRadius h (↑m) p ↑i ^ 2
```

### `DPTheory.HG08.matLiftedPenalty` (`def`, L33681)

```lean
def DPTheory.HG08.matLiftedPenalty :
{m b : ℕ} →
  (h p : ℝ) →
    ℝ →
      ℕ →
        DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p) →
          DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p) → ℝ
:=
fun {m b} h p a j C X =>
  a * 256 ^ j * DPTheory.HG08.matBlockNormSq h p (X - C) +
    a * 4 ^ j * (h / ↑m) * 32 ^ (-p) *
      DPTheory.HG08.schattenNormPow p (DPTheory.HG08.matBlockTailSum (X - C))
```

### `DPTheory.HG08.matUnflattenBlock` (`def`, L33688)

```lean
def DPTheory.HG08.matUnflattenBlock :
{m b : ℕ} →
  (h p : ℝ) →
    (Fin (DPTheory.HG08.flatMatBlockDim m b h p) → ℝ) →
      DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p)
:=
fun {m b} h p v i r c => v ((DPTheory.HG08.flatMatBlockEquiv m b h p) (i, r, c))
```

### `DPTheory.HG08.matFTRLObj` (`def`, L34438)

```lean
def DPTheory.HG08.matFTRLObj :
{m b : ℕ} →
  (h p : ℝ) →
    ℝ →
      ℕ →
        DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p) →
          DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p) →
            DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p) → ℝ
:=
fun {m b} h p a j G C X =>
  DPTheory.HG08.matLiftedIP G X + DPTheory.HG08.matLiftedPenalty h p a j C X
```

### `DPTheory.HG08.matFTRLMinimizer` (`def`, L34456)

```lean
def DPTheory.HG08.matFTRLMinimizer :
{m b : ℕ} →
  (h p : ℝ) →
    ℝ →
      ℕ →
        DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p) →
          DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p) →
            DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p)
:=
fun {m b} h p a j G C =>
  if hex :
      ∃ X ∈ DPTheory.HG08.MatrixLiftedFeasibleSet m b h p,
        ∀ Z ∈ DPTheory.HG08.MatrixLiftedFeasibleSet m b h p,
          DPTheory.HG08.matFTRLObj h p a j G C X ≤ DPTheory.HG08.matFTRLObj h p a j G C Z then
    Classical.choose hex
  else 0
```

### `DPTheory.HG08.matFTRLWeightedAvgGrad` (`def`, L34575)

```lean
def DPTheory.HG08.matFTRLWeightedAvgGrad :
{m b : ℕ} →
  (h p : ℝ) →
    (t : ℕ) →
      (Fin t → Fin (DPTheory.HG08.flatMatBlockDim m b h p) → ℝ) →
        DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p)
:=
fun {m b} h p t hist =>
  have W_t := ∑ s, ↑(↑s + 1);
  if W_t = 0 then 0 else (1 / W_t) • ∑ s, ↑(↑s + 1) • DPTheory.HG08.matUnflattenBlock h p (hist s)
```

### `DPTheory.HG08.matFTRLIterate` (`def`, L34600)

```lean
def DPTheory.HG08.matFTRLIterate :
{m b : ℕ} →
  (h p : ℝ) →
    ℝ →
      ℕ →
        DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p) →
          (t : ℕ) →
            (Fin t → Fin (DPTheory.HG08.flatMatBlockDim m b h p) → ℝ) →
              DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p)
:=
fun {m b} h p a j C t hist =>
  DPTheory.HG08.matFTRLMinimizer h p a j (DPTheory.HG08.matFTRLWeightedAvgGrad h p t hist) C
```

### `DPTheory.HG08.matFTRLQueryRule` (`def`, L34635)

```lean
def DPTheory.HG08.matFTRLQueryRule :
{m b : ℕ} →
  (h p : ℝ) →
    ℝ →
      ℕ →
        DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p) →
          (t : ℕ) →
            (Fin t → Fin (DPTheory.HG08.flatMatBlockDim m b h p) → ℝ) → Matrix (Fin m) (Fin b) ℝ
:=
fun {m b} h p a j C t hist =>
  DPTheory.HG08.matBlockSum (DPTheory.HG08.matFTRLIterate h p a j C t hist)
```

### `DPTheory.HG08.matFTRLRelease` (`def`, L34641)

```lean
def DPTheory.HG08.matFTRLRelease :
{m b : ℕ} →
  (h p : ℝ) →
    ℝ →
      ℕ →
        DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p) →
          (T : ℕ) →
            (Fin T → Fin (DPTheory.HG08.flatMatBlockDim m b h p) → ℝ) →
              DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p)
:=
fun {m b} h p a j C T tr =>
  have Wtot := ∑ t, ↑(↑t + 1);
  if Wtot = 0 then C
  else (1 / Wtot) • ∑ t, ↑(↑t + 1) • DPTheory.HG08.matFTRLIterate h p a j C ↑t fun s => tr ⟨↑s, ⋯⟩
```

### `DPTheory.HG08.matFTRLPhaseTranscript` (`def`, L34931)

```lean
def DPTheory.HG08.matFTRLPhaseTranscript :
{Z : Type u_1} →
  {m b N : ℕ} →
    {h p a : ℝ} →
      0 < h →
        0 < ↑m →
          2 ≤ p →
            0 < a →
              ℝ →
                ℝ →
                  (T : ℕ) →
                    ℕ →
                      (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ) →
                        (∀ (z : Z), Measurable (subgrad z)) →
                          DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p) →
                            (Fin N → Z) →
                              MeasureTheory.Measure
                                (Fin T → Fin (DPTheory.HG08.flatMatBlockDim m b h p) → ℝ)
:=
fun {Z} {m b N} {h p a} hh hm hp ha ε H T j subgrad hsub_m C S =>
  DPTheory.HG08.matrixBlockFTRLTranscript h p ε H T j subgrad
    (DPTheory.HG08.matFTRLQueryRule h p a j C) ⋯ S
```

### `DPTheory.HG08.matFTRLPhaseMechanism` (`def`, L34942)

```lean
def DPTheory.HG08.matFTRLPhaseMechanism :
{Z : Type u_1} →
  {m b N : ℕ} →
    {h p a : ℝ} →
      0 < h →
        0 < ↑m →
          2 ≤ p →
            0 < a →
              ℝ →
                ℝ →
                  ℕ →
                    ℕ →
                      (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ) →
                        (∀ (z : Z), Measurable (subgrad z)) →
                          DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p) →
                            (Fin N → Z) →
                              MeasureTheory.Measure
                                (DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p))
:=
fun {Z} {m b N} {h p a} hh hm hp ha ε H T j subgrad hsub_m C S =>
  MeasureTheory.Measure.map (DPTheory.HG08.matFTRLRelease h p a j C T)
    (DPTheory.HG08.matFTRLPhaseTranscript hh hm hp ha ε H T j subgrad hsub_m C S)
```

### `DPTheory.HG08.matEmpLoss` (`def`, L35513)

```lean
def DPTheory.HG08.matEmpLoss :
{Z : Type u_1} →
  {m b N : ℕ} → (Z → Matrix (Fin m) (Fin b) ℝ → ℝ) → (Fin N → Z) → Matrix (Fin m) (Fin b) ℝ → ℝ
:=
fun {Z} {m b N} loss S X => (∑ k, loss (S k) X) / ↑N
```

### `DPTheory.HG08.matPopLoss` (`def`, L35519)

```lean
def DPTheory.HG08.matPopLoss :
{Z : Type u_1} →
  [inst : MeasurableSpace Z] →
    {m b : ℕ} →
      (Z → Matrix (Fin m) (Fin b) ℝ → ℝ) → MeasureTheory.Measure Z → Matrix (Fin m) (Fin b) ℝ → ℝ
:=
fun {Z} [MeasurableSpace Z] {m b} loss D X => ∫ (z : Z), loss z X ∂D
```

### `DPTheory.HG08.matFTRLERMMechanism` (`def`, L36526)

```lean
def DPTheory.HG08.matFTRLERMMechanism :
{Z : Type u_1} →
  {m b n : ℕ} →
    {h p a : ℝ} →
      0 < h →
        0 < ↑m →
          2 ≤ p →
            0 < a →
              ℝ →
                ℝ →
                  ℕ →
                    (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ) →
                      (∀ (z : Z), Measurable (subgrad z)) →
                        (Fin n → Z) → MeasureTheory.Measure (Matrix (Fin m) (Fin b) ℝ)
:=
fun {Z} {m b n} {h p a} hh hm hp ha ε δ T subgrad hsub_m S =>
  MeasureTheory.Measure.map DPTheory.HG08.matBlockSum
    (DPTheory.HG08.matFTRLPhaseMechanism hh hm hp ha ε (Real.log (1 / δ)) T 0 subgrad hsub_m 0 S)
```

### `DPTheory.HG08.matBlockFTRLStepKernelJoint` (`def`, L36770)

```lean
def DPTheory.HG08.matBlockFTRLStepKernelJoint :
{Z : Type u_1} →
  {m b N : ℕ} →
    {h p a : ℝ} →
      0 < h →
        0 < ↑m →
          2 ≤ p →
            0 < a →
              ℝ →
                ℝ →
                  ℕ →
                    ℕ →
                      (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ) →
                        (∀ (z : Z), Measurable (subgrad z)) →
                          (Fin N → Z) →
                            (t : ℕ) →
                              ProbabilityTheory.Kernel
                                (DPTheory.HG08.LiftedMat m b
                                    (DPTheory.HG08.numBlockSteps h (↑m) p) ×
                                  (Fin t → Fin (DPTheory.HG08.flatMatBlockDim m b h p) → ℝ))
                                (Fin (DPTheory.HG08.flatMatBlockDim m b h p) → ℝ)
:=
fun {Z} {m b N} {h p a} hh hm hp ha ε H T j subgrad hsub_m S t =>
  let mu := fun q idx =>
    have irc := (DPTheory.HG08.flatMatBlockEquiv m b h p).symm idx;
    DPTheory.HG08.matrixBatchClippedGrad h p j (↑irc.1) subgrad S
      (DPTheory.HG08.matFTRLQueryRule h p a j q.1 t q.2) irc.2.1 irc.2.2;
  have hmu := ⋯;
  DPTheory.HG08.gaussianPiKernel mu hmu (DPTheory.HG08.matBlockNoiseVarVec m b h p ε H N T j)
```

### `DPTheory.HG08.matFTRLPhaseTranscriptKernelJoint` (`def`, L36828)

```lean
def DPTheory.HG08.matFTRLPhaseTranscriptKernelJoint :
{Z : Type u_1} →
  {m b N : ℕ} →
    {h p a : ℝ} →
      0 < h →
        0 < ↑m →
          2 ≤ p →
            0 < a →
              ℝ →
                ℝ →
                  ℕ →
                    ℕ →
                      (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ) →
                        (∀ (z : Z), Measurable (subgrad z)) →
                          (Fin N → Z) →
                            (t : ℕ) →
                              ProbabilityTheory.Kernel
                                (DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p))
                                (Fin t → Fin (DPTheory.HG08.flatMatBlockDim m b h p) → ℝ)
:=
fun {Z} {m b N} {h p a} hh hm hp ha ε H T j subgrad hsub_m S x =>
  Nat.brecOn x
    (DPTheory.HG08.matFTRLPhaseTranscriptKernelJoint._f hh hm hp ha ε H T j subgrad hsub_m S)
```

### `DPTheory.HG08.matFTRLPhaseMechanismKernel` (`def`, L36892)

```lean
def DPTheory.HG08.matFTRLPhaseMechanismKernel :
{Z : Type u_1} →
  {m b N : ℕ} →
    {h p a : ℝ} →
      0 < h →
        0 < ↑m →
          2 ≤ p →
            0 < a →
              ℝ →
                ℝ →
                  ℕ →
                    ℕ →
                      (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ) →
                        (∀ (z : Z), Measurable (subgrad z)) →
                          (Fin N → Z) →
                            ProbabilityTheory.Kernel
                              (DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p))
                              (DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p))
:=
fun {Z} {m b N} {h p a} hh hm hp ha ε H T j subgrad hsub_m S =>
  (ProbabilityTheory.Kernel.id.compProd
        ((DPTheory.HG08.matFTRLPhaseTranscriptKernelJoint hh hm hp ha ε H T j subgrad hsub_m S
              T).comap
          Prod.fst ⋯)).map
    fun q => DPTheory.HG08.matFTRLRelease h p a j q.1 T q.2
```

### `DPTheory.HG08.matFTRLPhaseKernel` (`def`, L36963)

```lean
def DPTheory.HG08.matFTRLPhaseKernel :
{Z : Type u_1} →
  {m b n : ℕ} →
    {h p a : ℝ} →
      0 < h →
        0 < ↑m →
          2 ≤ p →
            0 < a →
              ℝ →
                ℝ →
                  ℕ →
                    (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ) →
                      (∀ (z : Z), Measurable (subgrad z)) →
                        (j : ℕ) →
                          (Fin (DPTheory.HG08.dyadicBatchSize n j) → Z) →
                            ProbabilityTheory.Kernel
                              (Fin j →
                                DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p))
                              (DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p))
:=
fun {Z} {m b n} {h p a} hh hm hp ha ε H T subgrad hsub_m j batch =>
  let prevCenter := fun hist => if hj : 0 < j then hist ⟨j - 1, ⋯⟩ else 0;
  have hprev_m := ⋯;
  if _hN : 1 ≤ DPTheory.HG08.dyadicBatchSize n j then
    (DPTheory.HG08.matFTRLPhaseMechanismKernel hh hm hp ha ε H T j subgrad hsub_m batch).comap
      prevCenter hprev_m
  else ProbabilityTheory.Kernel.deterministic prevCenter hprev_m
```

### `DPTheory.HG08.matLocalizedFTRLTranscript` (`def`, L37017)

```lean
def DPTheory.HG08.matLocalizedFTRLTranscript :
{Z : Type u_1} →
  {m b n : ℕ} →
    {h p a : ℝ} →
      0 < h →
        0 < ↑m →
          2 ≤ p →
            0 < a →
              ℝ →
                ℝ →
                  ℕ →
                    (J : ℕ) →
                      (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ) →
                        (∀ (z : Z), Measurable (subgrad z)) →
                          (Fin n → Z) →
                            MeasureTheory.Measure
                              (Fin J →
                                DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p))
:=
fun {Z} {m b n} {h p a} hh hm hp ha ε H T J subgrad hsub_m S =>
  DPTheory.adaptivePi
    (fun j S' =>
      DPTheory.HG08.matFTRLPhaseKernel hh hm hp ha ε H T subgrad hsub_m j
        (DPTheory.HG08.dyadicBatch j S'))
    J S
```

### `DPTheory.HG08.matLocalizedFTRLMechanism` (`def`, L37029)

```lean
def DPTheory.HG08.matLocalizedFTRLMechanism :
{Z : Type u_1} →
  {m b n : ℕ} →
    {h p a : ℝ} →
      0 < h →
        0 < ↑m →
          2 ≤ p →
            0 < a →
              ℝ →
                ℝ →
                  ℕ →
                    ℕ →
                      (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ) →
                        (∀ (z : Z), Measurable (subgrad z)) →
                          (Fin n → Z) → MeasureTheory.Measure (Matrix (Fin m) (Fin b) ℝ)
:=
fun {Z} {m b n} {h p a} hh hm hp ha ε H T J subgrad hsub_m S =>
  MeasureTheory.Measure.map
    (fun hist => DPTheory.HG08.matBlockSum (if hJ : 0 < J then hist ⟨J - 1, ⋯⟩ else 0))
    (DPTheory.HG08.matLocalizedFTRLTranscript hh hm hp ha ε H T J subgrad hsub_m S)
```

### `DPTheory.HG08.matFTRLStepKernelS` (`def`, L38475)

```lean
def DPTheory.HG08.matFTRLStepKernelS :
{Z : Type u_1} →
  [inst : MeasurableSpace Z] →
    {m b N : ℕ} →
      {h p a : ℝ} →
        0 < h →
          0 < ↑m →
            2 ≤ p →
              0 < a →
                ℝ →
                  ℝ →
                    ℕ →
                      ℕ →
                        (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ) →
                          Measurable (Function.uncurry subgrad) →
                            (t : ℕ) →
                              ProbabilityTheory.Kernel
                                (((Fin N → Z) ×
                                    DPTheory.HG08.LiftedMat m b
                                      (DPTheory.HG08.numBlockSteps h (↑m) p)) ×
                                  (Fin t → Fin (DPTheory.HG08.flatMatBlockDim m b h p) → ℝ))
                                (Fin (DPTheory.HG08.flatMatBlockDim m b h p) → ℝ)
:=
fun {Z} [MeasurableSpace Z] {m b N} {h p a} hh hm hp ha ε H T j subgrad hsub_joint t =>
  let mu := fun q idx =>
    have irc := (DPTheory.HG08.flatMatBlockEquiv m b h p).symm idx;
    DPTheory.HG08.matrixBatchClippedGrad h p j (↑irc.1) subgrad q.1.1
      (DPTheory.HG08.matFTRLQueryRule h p a j q.1.2 t q.2) irc.2.1 irc.2.2;
  have hmu := ⋯;
  DPTheory.HG08.gaussianPiKernel mu hmu (DPTheory.HG08.matBlockNoiseVarVec m b h p ε H N T j)
```

### `DPTheory.HG08.matFTRLPhaseTranscriptKernelS` (`def`, L38540)

```lean
def DPTheory.HG08.matFTRLPhaseTranscriptKernelS :
{Z : Type u_1} →
  [inst : MeasurableSpace Z] →
    {m b N : ℕ} →
      {h p a : ℝ} →
        0 < h →
          0 < ↑m →
            2 ≤ p →
              0 < a →
                ℝ →
                  ℝ →
                    ℕ →
                      ℕ →
                        (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ) →
                          Measurable (Function.uncurry subgrad) →
                            (t : ℕ) →
                              ProbabilityTheory.Kernel
                                ((Fin N → Z) ×
                                  DPTheory.HG08.LiftedMat m b
                                    (DPTheory.HG08.numBlockSteps h (↑m) p))
                                (Fin t → Fin (DPTheory.HG08.flatMatBlockDim m b h p) → ℝ)
:=
fun {Z} [MeasurableSpace Z] {m b N} {h p a} hh hm hp ha ε H T j subgrad hsub_joint x =>
  Nat.brecOn x
    (DPTheory.HG08.matFTRLPhaseTranscriptKernelS._f hh hm hp ha ε H T j subgrad hsub_joint)
```

### `DPTheory.HG08.matFTRLPhaseMechanismKernelS` (`def`, L38596)

```lean
def DPTheory.HG08.matFTRLPhaseMechanismKernelS :
{Z : Type u_1} →
  [inst : MeasurableSpace Z] →
    {m b N : ℕ} →
      {h p a : ℝ} →
        0 < h →
          0 < ↑m →
            2 ≤ p →
              0 < a →
                ℝ →
                  ℝ →
                    ℕ →
                      ℕ →
                        (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ) →
                          Measurable (Function.uncurry subgrad) →
                            ProbabilityTheory.Kernel
                              ((Fin N → Z) ×
                                DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p))
                              (DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p))
:=
fun {Z} [MeasurableSpace Z] {m b N} {h p a} hh hm hp ha ε H T j subgrad hsub_joint =>
  have Ktr := DPTheory.HG08.matFTRLPhaseTranscriptKernelS hh hm hp ha ε H T j subgrad hsub_joint T;
  (ProbabilityTheory.Kernel.id.compProd (Ktr.comap Prod.fst ⋯)).map fun q =>
    DPTheory.HG08.matFTRLRelease h p a j q.1.2 T q.2
```

### `DPTheory.HG08.zeroMatMechanism` (`def`, L39589)

```lean
def DPTheory.HG08.zeroMatMechanism :
{Z : Type u_1} → (m b n : ℕ) → (Fin n → Z) → MeasureTheory.Measure (Matrix (Fin m) (Fin b) ℝ)
:=
fun {Z} m b n x => MeasureTheory.Measure.dirac 0
```

### `DPTheory.HG08.matrixERMMechanism` (`def`, L39640)

```lean
def DPTheory.HG08.matrixERMMechanism :
{Z : Type u_1} →
  [DecidableEq Z] →
    {m b n : ℕ} →
      {p ε δ : ℝ} →
        1 ≤ m →
          m ≤ b →
            1 ≤ n →
              2 ≤ p →
                0 < ε →
                  1 ≤ Real.log (1 / δ) →
                    (Z → Matrix (Fin m) (Fin b) ℝ → ℝ) →
                      (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ) →
                        (∀ (z : Z), Measurable (subgrad z)) →
                          (Fin n → Z) → MeasureTheory.Measure (Matrix (Fin m) (Fin b) ℝ)
:=
fun {Z} [DecidableEq Z] {m b n} {p ε δ} hm1 hmb hn1 hp hε0 hH1 loss subgrad hsub_m =>
  have D := ↑(m * b);
  let H := Real.log (1 / δ);
  let E := ↑n * ε;
  have loss0 := fun z X => loss z X - loss z 0;
  if D ≤ H then
    if 4 * D / E < 1 then fun S =>
      DPTheory.HG08.matGibbsMeasure m b p (E / 4) fun v =>
        if v ∈ DPTheory.HG08.matUnitBallVec m b p then
          (∑ i, loss0 (S i) (DPTheory.HG08.vecToMat v)) / ↑n +
            0 * DPTheory.HG08.schattenNormPow p (DPTheory.HG08.vecToMat v) /
              (↑m ^ (1 / p - 1 / p)) ^ p
        else 0
    else DPTheory.HG08.zeroMatMechanism m b n
  else
    if H ≤ ↑b ∧ ↑m * √(↑b * H) ≤ E then
      have B2 := D ^ (1 - 1 / 2) * H ^ (1 / 2) * ↑m ^ (1 / 2 - 1 / p) / E;
      if 1001 * B2 < 1 then fun S =>
        DPTheory.HG08.matGibbsMeasure m b p (D / (1000 * B2))
          (DPTheory.HG08.matGibbsLinearPotential p 2 p B2 0 loss0 S)
      else DPTheory.HG08.zeroMatMechanism m b n
    else
      if ↑b < H ∧ D ≤ E then
        have Bp := D ^ (1 - 1 / p) * H ^ (1 / p) * ↑m ^ (1 / p - 1 / p) / E;
        if 1001 * Bp < 1 then fun S =>
          DPTheory.HG08.matGibbsMeasure m b p (D / (1000 * Bp))
            (DPTheory.HG08.matGibbsLinearPotential p p p Bp 0 loss0 S)
        else DPTheory.HG08.zeroMatMechanism m b n
      else
        if p * √(↑b * H) ≤ E ∧ 345600150 * (D * H / E ^ 2) ^ (1 / p) ≤ 1 then
          let h := E / (p * √(↑b * H));
          have hb0 := ⋯;
          have hh := ⋯;
          have hm0 := ⋯;
          let a := (↑m / h ^ 2) ^ (1 / p);
          have ha := ⋯;
          have T := max 1 ⌈p * ↑m ^ 2 / a ^ 2⌉₊;
          DPTheory.HG08.matFTRLERMMechanism hh hm0 hp ha ε δ T subgrad hsub_m
        else DPTheory.HG08.zeroMatMechanism m b n
```

### `DPTheory.HG08.matrixSCOMechanism` (`def`, L39970)

```lean
def DPTheory.HG08.matrixSCOMechanism :
{Z : Type u_1} →
  [inst : MeasurableSpace Z] →
    [DecidableEq Z] →
      {m b n : ℕ} →
        {p ε δ : ℝ} →
          1 ≤ m →
            m ≤ b →
              1 ≤ n →
                2 ≤ p →
                  0 < ε →
                    1 ≤ Real.log (1 / δ) →
                      (Z → Matrix (Fin m) (Fin b) ℝ → ℝ) →
                        (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ) →
                          Measurable (Function.uncurry subgrad) →
                            (Fin n → Z) → MeasureTheory.Measure (Matrix (Fin m) (Fin b) ℝ)
:=
fun {Z} [MeasurableSpace Z] [DecidableEq Z] {m b n} {p ε δ} hm1 hmb hn1 hp hε0 hH1 loss subgrad
    hsub_joint =>
  have D := ↑(m * b);
  let H := Real.log (1 / δ);
  let E := ↑n * ε;
  have l := DPTheory.HG08.scoRegExp m n p;
  have Rl := ↑m ^ (1 / l - 1 / p);
  have Nreg := Rl * ↑n ^ (-(1 / l));
  have loss0 := fun z X => loss z X - loss z 0;
  if D ≤ H then
    if 4 * D / E + 5 * Nreg < 1 then fun S =>
      DPTheory.HG08.matGibbsMeasure m b p (E / 4) fun v =>
        if v ∈ DPTheory.HG08.matUnitBallVec m b p then
          (∑ i, loss0 (S i) (DPTheory.HG08.vecToMat v)) / ↑n +
            Nreg * DPTheory.HG08.schattenNormPow l (DPTheory.HG08.vecToMat v) / Rl ^ l
        else 0
    else DPTheory.HG08.zeroMatMechanism m b n
  else
    if H ≤ ↑b ∧ ↑m * √(↑b * H) ≤ E then
      have B2 := D ^ (1 - 1 / 2) * H ^ (1 / 2) * ↑m ^ (1 / 2 - 1 / p) / E;
      if 1001 * B2 + 5 * Nreg < 1 then fun S =>
        DPTheory.HG08.matGibbsMeasure m b p (D / (1000 * B2))
          (DPTheory.HG08.matGibbsLinearPotential p 2 l B2 Nreg loss0 S)
      else DPTheory.HG08.zeroMatMechanism m b n
    else
      if ↑b < H ∧ D ≤ E then
        have Bp := D ^ (1 - 1 / p) * H ^ (1 / p) * ↑m ^ (1 / p - 1 / p) / E;
        if 1001 * Bp + 5 * Nreg < 1 then fun S =>
          DPTheory.HG08.matGibbsMeasure m b p (D / (1000 * Bp))
            (DPTheory.HG08.matGibbsLinearPotential p p l Bp Nreg loss0 S)
        else DPTheory.HG08.zeroMatMechanism m b n
      else
        if p * √(↑b * H) ≤ E ∧ 1620000000000 * p ^ 2 * (D * H / E ^ 2) ^ (1 / p) ≤ 1 then
          let h := E / (p * √(↑b * H));
          have hb0 := ⋯;
          have hh := ⋯;
          have hm0 := ⋯;
          let a := (↑m / h ^ 2) ^ (1 / p);
          have ha := ⋯;
          have T := max 1 ⌈p * ↑m ^ 2 / a ^ 2⌉₊;
          have J := Nat.log 2 n;
          have hsub_m := ⋯;
          DPTheory.HG08.matLocalizedFTRLMechanism hh hm0 hp ha ε H T J subgrad hsub_m
        else DPTheory.HG08.zeroMatMechanism m b n
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (24)

### `DPTheory.HG08.blockFTRLTranscript_probZCDP` (`theorem`, L3277)

```lean
theorem DPTheory.HG08.blockFTRLTranscript_probZCDP :
∀ {Z : Type u_1} [inst : DecidableEq Z] {d N T : ℕ} {h p ε H : ℝ},
  0 < h →
    h ≤ ↑d →
      2 ≤ p →
        0 < ε →
          0 < H →
            1 ≤ N →
              1 ≤ T →
                ∀ (j : ℕ) (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ),
                  (∀ (z : Z) (x : Fin d → ℝ),
                      DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp p) (subgrad z x) ≤ 1) →
                    ∀
                      (queryRule :
                        (t : ℕ) → (Fin t → Fin (DPTheory.HG08.flatBlockDim d h p) → ℝ) → Fin d → ℝ)
                      (hmeas :
                        ∀ (S : Fin N → Z) (t : ℕ),
                          Measurable fun hist idx =>
                            have ic := finProdFinEquiv.symm idx;
                            DPTheory.HG08.batchClippedGrad h p j (↑ic.1) subgrad S
                              (queryRule t hist) ic.2),
                      DPTheory.ProbZCDP
                        (DPTheory.HG08.blockFTRLTranscript h p ε H T j subgrad queryRule hmeas)
                        DPTheory.HammingAdj (ε ^ 2 / (8 * H))
```

### `DPTheory.HG08.blockFTRLTranscript_probApproxDP` (`theorem`, L3372)

```lean
theorem DPTheory.HG08.blockFTRLTranscript_probApproxDP :
∀ {Z : Type u_1} [inst : DecidableEq Z] {d N T : ℕ} {h p ε δ : ℝ},
  0 < h →
    h ≤ ↑d →
      2 ≤ p →
        0 < ε →
          ε ≤ 1 →
            0 < δ →
              1 ≤ Real.log (1 / δ) →
                1 ≤ N →
                  1 ≤ T →
                    ∀ (j : ℕ) (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ),
                      (∀ (z : Z) (x : Fin d → ℝ),
                          DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp p) (subgrad z x) ≤ 1) →
                        ∀
                          (queryRule :
                            (t : ℕ) →
                              (Fin t → Fin (DPTheory.HG08.flatBlockDim d h p) → ℝ) → Fin d → ℝ)
                          (hmeas :
                            ∀ (S : Fin N → Z) (t : ℕ),
                              Measurable fun hist idx =>
                                have ic := finProdFinEquiv.symm idx;
                                DPTheory.HG08.batchClippedGrad h p j (↑ic.1) subgrad S
                                  (queryRule t hist) ic.2),
                          DPTheory.ProbApproxDP
                            (DPTheory.HG08.blockFTRLTranscript h p ε (Real.log (1 / δ)) T j subgrad
                              queryRule hmeas)
                            DPTheory.HammingAdj ε δ
```

### `DPTheory.HG08.gibbsPureDP_erm_privacy_and_risk` (`theorem`, L7196)

```lean
theorem DPTheory.HG08.gibbsPureDP_erm_privacy_and_risk :
∀ {Z : Type u_1} [inst : DecidableEq Z] {d n : ℕ} {p ε : ℝ},
  1 ≤ d →
    1 ≤ n →
      1 < p →
        0 < ε →
          ∀ (loss : Z → (Fin d → ℝ) → ℝ),
            (∀ (z : Z), Measurable (loss z)) →
              (∀ (z : Z) (x y : Fin d → ℝ),
                  DPTheory.HG08.lpNorm p x ≤ 1 →
                    DPTheory.HG08.lpNorm p y ≤ 1 →
                      |loss z x - loss z y| ≤ DPTheory.HG08.lpNorm p (x - y)) →
                (∀ (z : Z), ConvexOn ℝ (DPTheory.HG08.lpUnitBall d p) (loss z)) →
                  have ν := DPTheory.HG08.lpBallMeasure d p;
                  have k := ↑n * ε / 4;
                  have V := fun S x =>
                    if x ∈ DPTheory.HG08.lpUnitBall d p then
                      (∑ i, (loss (S i) x - loss (S i) 0)) / ↑n
                    else 0;
                  have M := fun S => DPTheory.HG08.gibbsMeasure ν k (V S);
                  DPTheory.ProbPureDP M DPTheory.HammingAdj ε ∧
                    (∀ (δ : ℝ), 0 ≤ δ → DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ) ∧
                      (∀ (S : Fin n → Z), ∀ᵐ (x : Fin d → ℝ) ∂M S, DPTheory.HG08.lpNorm p x ≤ 1) ∧
                        ∀ (S : Fin n → Z) (xstar : Fin d → ℝ),
                          DPTheory.HG08.lpNorm p xstar ≤ 1 →
                            MeasureTheory.Integrable
                                (fun x => (∑ i, loss (S i) x) / ↑n - (∑ i, loss (S i) xstar) / ↑n)
                                (M S) ∧
                              ∫ (x : Fin d → ℝ),
                                  (∑ i, loss (S i) x) / ↑n - (∑ i, loss (S i) xstar) / ↑n ∂M S ≤
                                4 * ↑d / (↑n * ε)
```

### `DPTheory.HG08.gibbs_probApproxDP_of_subWeibull_eq8` (`theorem`, L7648)

```lean
theorem DPTheory.HG08.gibbs_probApproxDP_of_subWeibull_eq8 :
∀ {Z : Type u_1} [inst : DecidableEq Z] {d n : ℕ} {p s ε δ : ℝ},
  1 ≤ d →
    1 ≤ n →
      2 ≤ p →
        2 ≤ s →
          s ≤ p →
            0 < ε →
              ε ≤ 1 →
                0 < δ →
                  1 ≤ Real.log (1 / δ) →
                    ∀ (V : (Fin n → Z) → (Fin d → ℝ) → ℝ),
                      (∀ (S : Fin n → Z), Measurable (V S)) →
                        (∀ (S : Fin n → Z), ∃ B, ∀ (x : Fin d → ℝ), |V S x| ≤ B) →
                          (∀ (S S' : Fin n → Z),
                              DPTheory.HammingAdj S S' →
                                ∀ (x y : Fin d → ℝ),
                                  DPTheory.HG08.lpNorm p x ≤ 1 →
                                    DPTheory.HG08.lpNorm p y ≤ 1 →
                                      |↑n / 2 * (V S x - V S' x) - ↑n / 2 * (V S y - V S' y)| ≤
                                        DPTheory.HG08.lpNorm s (x - y)) →
                            (∀ (S : Fin n → Z),
                                have H := Real.log (1 / δ);
                                have Rs := ↑d ^ (1 / s - 1 / p);
                                have Bs := ↑d ^ (1 - 1 / s) * H ^ (1 / s) * Rs / (↑n * ε);
                                have k := ↑d / (1000 * Bs);
                                have κ := k * Bs / (2 ^ s * Rs ^ s);
                                DPTheory.HG08.SubWeibullGibbsEq8 p k s κ (V S)) →
                              have H := Real.log (1 / δ);
                              have Rs := ↑d ^ (1 / s - 1 / p);
                              have Bs := ↑d ^ (1 - 1 / s) * H ^ (1 / s) * Rs / (↑n * ε);
                              have k := ↑d / (1000 * Bs);
                              DPTheory.ProbApproxDP
                                (fun S =>
                                  DPTheory.HG08.gibbsMeasure (DPTheory.HG08.lpBallMeasure d p) k
                                    (V S))
                                DPTheory.HammingAdj ε δ
```

### `DPTheory.HG08.fp_erm_minimax_large_regime` (`theorem`, L18517)

```lean
theorem DPTheory.HG08.fp_erm_minimax_large_regime :
∀ {d n : ℕ} {p ε δ : ℝ},
  2 ≤ p →
    10 ^ 48 ≤ ↑d →
      10 ^ 8 ≤ n →
        0 < ε →
          ε ≤ 1 →
            0 < δ →
              δ ≤ 1 / (400 * ↑n) →
                ∀ (M_alg : (Fin n → Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ)),
                  DPTheory.ProbApproxDP M_alg DPTheory.HammingAdj ε δ →
                    (∀ (S : Fin n → Fin d → ℝ),
                        ∀ᵐ (x : Fin d → ℝ) ∂M_alg S, DPTheory.HG08.lpNorm p x ≤ 1) →
                      ∃ S xStar,
                        (∀ (k : Fin n), DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp p) (S k) ≤ 1) ∧
                          DPTheory.HG08.lpNorm p xStar ≤ 1 ∧
                            10 ^ (-74) *
                                DPTheory.HG08.minimaxPrivRate p (↑d) 1 (↑n * ε)
                                  (DPTheory.HG08.HMinus (↑d) (↑n) δ) ≤
                              ∫ (x : Fin d → ℝ),
                                1 / ↑n *
                                  ∑ k,
                                    (DPTheory.HG08.linLoss (S k) x -
                                      DPTheory.HG08.linLoss (S k) xStar) ∂M_alg S
```

### `DPTheory.HG08.fp_sco_minimax_large_regime` (`theorem`, L19181)

```lean
theorem DPTheory.HG08.fp_sco_minimax_large_regime :
∀ {d n : ℕ} {p ε δ : ℝ},
  2 ≤ p →
    10 ^ 48 ≤ ↑d →
      10 ^ 8 ≤ n →
        0 < ε →
          ε ≤ 1 →
            0 < δ →
              δ ≤ 1 / (400 * ↑n) →
                ∀ (M_alg : (Fin n → Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ)),
                  DPTheory.ProbApproxDP M_alg DPTheory.HammingAdj ε δ →
                    (∀ (S : Fin n → Fin d → ℝ),
                        ∀ᵐ (x : Fin d → ℝ) ∂M_alg S, DPTheory.HG08.lpNorm p x ≤ 1) →
                      ∃ D,
                        ∃ (_ : MeasureTheory.IsProbabilityMeasure D),
                          ∃ xStar,
                            (∀ᵐ (z : Fin d → ℝ) ∂D,
                                DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp p) z ≤ 1) ∧
                              DPTheory.HG08.lpNorm p xStar ≤ 1 ∧
                                10 ^ (-74) *
                                    DPTheory.HG08.minimaxPrivRate p (↑d) 1 (↑n * ε)
                                      (DPTheory.HG08.HMinus (↑d) (↑n) δ) ≤
                                  ∫ (S : Fin n → Fin d → ℝ),
                                    ∫ (x : Fin d → ℝ),
                                      ∫ (z : Fin d → ℝ),
                                        DPTheory.HG08.linLoss z x -
                                          DPTheory.HG08.linLoss z
                                            xStar ∂D ∂M_alg S ∂MeasureTheory.Measure.pi fun x => D
```

### `DPTheory.HG08.scalar_small_case_erm_dp_lower_bound` (`theorem`, L19856)

```lean
theorem DPTheory.HG08.scalar_small_case_erm_dp_lower_bound :
∀ {d n : ℕ} {p ε δ : ℝ},
  1 ≤ d →
    1 ≤ n →
      2 ≤ p →
        0 < ε →
          ε ≤ 1 →
            0 < δ →
              δ ≤ 1 / (400 * ↑n) →
                ↑d < 10 ^ 48 ∨ n < 10 ^ 8 →
                  ∀ (M_alg : (Fin n → Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ)),
                    DPTheory.ProbApproxDP M_alg DPTheory.HammingAdj ε δ →
                      (∀ (S : Fin n → Fin d → ℝ),
                          ∀ᵐ (x : Fin d → ℝ) ∂M_alg S, DPTheory.HG08.lpNorm p x ≤ 1) →
                        ∃ S xStar,
                          (∀ (k : Fin n),
                              DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp p) (S k) ≤ 1) ∧
                            DPTheory.HG08.lpNorm p xStar ≤ 1 ∧
                              10 ^ (-74) *
                                  DPTheory.HG08.minimaxPrivRate p (↑d) 1 (↑n * ε)
                                    (DPTheory.HG08.HMinus (↑d) (↑n) δ) ≤
                                ∫ (x : Fin d → ℝ),
                                  1 / ↑n *
                                    ∑ k,
                                      (DPTheory.HG08.linLoss (S k) x -
                                        DPTheory.HG08.linLoss (S k) xStar) ∂M_alg S
```

### `DPTheory.HG08.scalar_small_case_sco_dp_lower_bound` (`theorem`, L20049)

```lean
theorem DPTheory.HG08.scalar_small_case_sco_dp_lower_bound :
∀ {d n : ℕ} {p ε δ : ℝ},
  1 ≤ d →
    1 ≤ n →
      2 ≤ p →
        0 < ε →
          ε ≤ 1 →
            0 < δ →
              δ ≤ 1 / (400 * ↑n) →
                ↑d < 10 ^ 48 ∨ n < 10 ^ 8 →
                  ∀ (M_alg : (Fin n → Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ)),
                    DPTheory.ProbApproxDP M_alg DPTheory.HammingAdj ε δ →
                      (∀ (S : Fin n → Fin d → ℝ),
                          ∀ᵐ (x : Fin d → ℝ) ∂M_alg S, DPTheory.HG08.lpNorm p x ≤ 1) →
                        ∃ D,
                          ∃ (_ : MeasureTheory.IsProbabilityMeasure D),
                            ∃ xStar,
                              (∀ᵐ (z : Fin d → ℝ) ∂D,
                                  DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp p) z ≤ 1) ∧
                                DPTheory.HG08.lpNorm p xStar ≤ 1 ∧
                                  10 ^ (-74) *
                                      DPTheory.HG08.minimaxPrivRate p (↑d) 1 (↑n * ε)
                                        (DPTheory.HG08.HMinus (↑d) (↑n) δ) ≤
                                    ∫ (S : Fin n → Fin d → ℝ),
                                      ∫ (x : Fin d → ℝ),
                                        ∫ (z : Fin d → ℝ),
                                          DPTheory.HG08.linLoss z x -
                                            DPTheory.HG08.linLoss z
                                              xStar ∂D ∂M_alg S ∂MeasureTheory.Measure.pi fun x => D
```

### `DPTheory.HG08.vector_erm_dp_minimax_lower_bound` (`theorem`, L20977)

```lean
theorem DPTheory.HG08.vector_erm_dp_minimax_lower_bound :
∀ {d n : ℕ} {p ε δ : ℝ},
  1 ≤ d →
    1 ≤ n →
      2 ≤ p →
        0 < ε →
          ε ≤ 1 →
            0 < δ →
              δ ≤ 1 / (400 * ↑n) →
                ∀ (M_alg : (Fin n → Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ)),
                  DPTheory.ProbApproxDP M_alg DPTheory.HammingAdj ε δ →
                    (∀ (S : Fin n → Fin d → ℝ),
                        ∀ᵐ (x : Fin d → ℝ) ∂M_alg S, DPTheory.HG08.lpNorm p x ≤ 1) →
                      ∃ S xStar,
                        (∀ (k : Fin n), DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp p) (S k) ≤ 1) ∧
                          DPTheory.HG08.lpNorm p xStar ≤ 1 ∧
                            10 ^ (-74) *
                                DPTheory.HG08.minimaxPrivRate p (↑d) 1 (↑n * ε)
                                  (DPTheory.HG08.HMinus (↑d) (↑n) δ) ≤
                              ∫ (x : Fin d → ℝ),
                                1 / ↑n *
                                  ∑ k,
                                    (DPTheory.HG08.linLoss (S k) x -
                                      DPTheory.HG08.linLoss (S k) xStar) ∂M_alg S
```

### `DPTheory.HG08.vector_sco_dp_minimax_lower_bound` (`theorem`, L21000)

```lean
theorem DPTheory.HG08.vector_sco_dp_minimax_lower_bound :
∀ {d n : ℕ} {p ε δ : ℝ},
  1 ≤ d →
    1 ≤ n →
      2 ≤ p →
        0 < ε →
          ε ≤ 1 →
            0 < δ →
              δ ≤ 1 / (400 * ↑n) →
                ∀ (M_alg : (Fin n → Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ)),
                  DPTheory.ProbApproxDP M_alg DPTheory.HammingAdj ε δ →
                    (∀ (S : Fin n → Fin d → ℝ),
                        ∀ᵐ (x : Fin d → ℝ) ∂M_alg S, DPTheory.HG08.lpNorm p x ≤ 1) →
                      ∃ D,
                        ∃ (_ : MeasureTheory.IsProbabilityMeasure D),
                          ∃ xStar,
                            (∀ᵐ (z : Fin d → ℝ) ∂D,
                                DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp p) z ≤ 1) ∧
                              DPTheory.HG08.lpNorm p xStar ≤ 1 ∧
                                10 ^ (-74) / 2 *
                                    min 1
                                      (DPTheory.HG08.statRate p ↑d ↑n +
                                        DPTheory.HG08.minimaxPrivRate p (↑d) 1 (↑n * ε)
                                          (DPTheory.HG08.HMinus (↑d) (↑n) δ)) ≤
                                  ∫ (S : Fin n → Fin d → ℝ),
                                    ∫ (x : Fin d → ℝ),
                                      ∫ (z : Fin d → ℝ),
                                        DPTheory.HG08.linLoss z x -
                                          DPTheory.HG08.linLoss z
                                            xStar ∂D ∂M_alg S ∂MeasureTheory.Measure.pi fun x => D
```

### `DPTheory.HG08.matrixBlockFTRLTranscript_probZCDP_and_probApproxDP` (`theorem`, L22594)

```lean
theorem DPTheory.HG08.matrixBlockFTRLTranscript_probZCDP_and_probApproxDP :
∀ {Z : Type u_1} [inst : DecidableEq Z] {m b N T : ℕ} {h p ε δ : ℝ},
  0 < h →
    h ≤ ↑m →
      2 ≤ p →
        0 < ε →
          ε ≤ 1 →
            0 < δ →
              1 ≤ Real.log (1 / δ) →
                1 ≤ N →
                  1 ≤ T →
                    ∀ (j : ℕ) (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ),
                      (∀ (z : Z) (X : Matrix (Fin m) (Fin b) ℝ),
                          DPTheory.HG08.schattenNorm (DPTheory.HG08.dualExp p) (subgrad z X) ≤ 1) →
                        ∀
                          (queryRule :
                            (k : ℕ) →
                              (Fin k → Fin (DPTheory.HG08.flatMatBlockDim m b h p) → ℝ) →
                                Matrix (Fin m) (Fin b) ℝ)
                          (hmeas :
                            ∀ (S : Fin N → Z) (k : ℕ),
                              Measurable fun hist idx =>
                                have irc := (DPTheory.HG08.flatMatBlockEquiv m b h p).symm idx;
                                DPTheory.HG08.matrixBatchClippedGrad h p j (↑irc.1) subgrad S
                                  (queryRule k hist) irc.2.1 irc.2.2),
                          have H := Real.log (1 / δ);
                          have M :=
                            DPTheory.HG08.matrixBlockFTRLTranscript h p ε H T j subgrad queryRule
                              hmeas;
                          DPTheory.ProbZCDP M DPTheory.HammingAdj (ε ^ 2 / (8 * H)) ∧
                            DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ
```

### `DPTheory.HG08.gibbsPureDP_sco_privacy_and_risk` (`theorem`, L24422)

```lean
theorem DPTheory.HG08.gibbsPureDP_sco_privacy_and_risk :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] [inst_1 : DecidableEq Z] {d n : ℕ} {p l ε : ℝ},
  1 ≤ d →
    1 ≤ n →
      2 ≤ p →
        2 ≤ l →
          l ≤ p →
            0 < ε →
              ∀ (loss : Z → (Fin d → ℝ) → ℝ),
                Measurable (Function.uncurry loss) →
                  (∀ (z : Z) (x y : Fin d → ℝ),
                      DPTheory.HG08.lpNorm p x ≤ 1 →
                        DPTheory.HG08.lpNorm p y ≤ 1 →
                          |loss z x - loss z y| ≤ DPTheory.HG08.lpNorm p (x - y)) →
                    (∀ (z : Z), ConvexOn ℝ (DPTheory.HG08.lpUnitBall d p) (loss z)) →
                      (∀ (z : Z), loss z 0 = 0) →
                        have Rl := ↑d ^ (1 / l - 1 / p);
                        have Nreg := Rl * ↑n ^ (-(1 / l));
                        have k := ↑n * ε / 4;
                        have V := fun S x =>
                          if x ∈ DPTheory.HG08.lpUnitBall d p then
                            (∑ i, loss (S i) x) / ↑n + Nreg * DPTheory.HG08.lpNormPow l x / Rl ^ l
                          else 0;
                        have M := fun S =>
                          DPTheory.HG08.gibbsMeasure (DPTheory.HG08.lpBallMeasure d p) k (V S);
                        DPTheory.ProbPureDP M DPTheory.HammingAdj ε ∧
                          (∀ (δ : ℝ), 0 ≤ δ → DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ) ∧
                            (∀ (S : Fin n → Z),
                                ∀ᵐ (x : Fin d → ℝ) ∂M S, DPTheory.HG08.lpNorm p x ≤ 1) ∧
                              (∀ (S : Fin n → Z) (xstar : Fin d → ℝ),
                                  DPTheory.HG08.lpNorm p xstar ≤ 1 →
                                    MeasureTheory.Integrable
                                        (fun x =>
                                          (∑ i, loss (S i) x) / ↑n - (∑ i, loss (S i) xstar) / ↑n)
                                        (M S) ∧
                                      ∫ (x : Fin d → ℝ),
                                          (∑ i, loss (S i) x) / ↑n -
                                            (∑ i, loss (S i) xstar) / ↑n ∂M S ≤
                                        4 * ↑d / (↑n * ε) + Nreg) ∧
                                ∀ (D : MeasureTheory.Measure Z)
                                  [MeasureTheory.IsProbabilityMeasure D] (xstar : Fin d → ℝ),
                                  DPTheory.HG08.lpNorm p xstar ≤ 1 →
                                    have Pn := MeasureTheory.Measure.pi fun x => D;
                                    ∫ (S : Fin n → Z),
                                        ∫ (z : Z), ∫ (x : Fin d → ℝ), loss z x ∂M S ∂D -
                                          ∫ (z : Z), loss z xstar ∂D ∂Pn ≤
                                      4 * ↑d / (↑n * ε) + 5 * Nreg
```

### `DPTheory.HG08.vector_erm_dp_minimax_upper_bound` (`theorem`, L24971)

```lean
theorem DPTheory.HG08.vector_erm_dp_minimax_upper_bound :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] [inst_1 : DecidableEq Z] {d n : ℕ} {p ε δ : ℝ}
  (hd1 : 1 ≤ d) (hn1 : 1 ≤ n) (hp : 2 ≤ p) (hε0 : 0 < ε),
  ε ≤ 1 →
    0 < δ →
      ∀ (hH1 : 1 ≤ Real.log (1 / δ)) (loss : Z → (Fin d → ℝ) → ℝ),
        Measurable (Function.uncurry loss) →
          ∀ (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ) (hsub_m : ∀ (z : Z), Measurable (subgrad z)),
            (∀ (z : Z) (x : Fin d → ℝ),
                DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp p) (subgrad z x) ≤ 1) →
              (∀ (z : Z) (x y : Fin d → ℝ),
                  DPTheory.HG08.lpNorm p x ≤ 1 →
                    DPTheory.HG08.lpNorm p y ≤ 1 →
                      loss z x - loss z y ≤ DPTheory.HG08.vecIP (subgrad z x) (x - y)) →
                have Hplus := min (↑d) (Real.log (1 / δ));
                have M := DPTheory.HG08.vectorERMMechanism hd1 hn1 hp hε0 hH1 loss subgrad hsub_m;
                DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ ∧
                  (∀ (S : Fin n → Z), ∀ᵐ (x : Fin d → ℝ) ∂M S, DPTheory.HG08.lpNorm p x ≤ 1) ∧
                    ∀ (S : Fin n → Z) (xstar : Fin d → ℝ),
                      DPTheory.HG08.lpNorm p xstar ≤ 1 →
                        ∫ (x : Fin d → ℝ),
                            DPTheory.HG08.empLoss loss S x -
                              DPTheory.HG08.empLoss loss S xstar ∂M S ≤
                          min 1 (172800150 * DPTheory.HG08.minimaxPrivRate p (↑d) 1 (↑n * ε) Hplus)
```

### `DPTheory.HG08.vector_sco_dp_minimax_upper_bound` (`theorem`, L25254)

```lean
theorem DPTheory.HG08.vector_sco_dp_minimax_upper_bound :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] [inst_1 : DecidableEq Z] {d n : ℕ} {p ε δ B : ℝ}
  (hd1 : 1 ≤ d) (hn1 : 1 ≤ n) (hp : 2 ≤ p) (hε0 : 0 < ε),
  ε ≤ 1 →
    0 < δ →
      ∀ (hH1 : 1 ≤ Real.log (1 / δ)) (loss : Z → (Fin d → ℝ) → ℝ),
        Measurable (Function.uncurry loss) →
          (∀ (z : Z), |loss z 0| ≤ B) →
            ∀ (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ)
              (hsub_joint : Measurable (Function.uncurry subgrad)),
              (∀ (z : Z) (x : Fin d → ℝ),
                  DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp p) (subgrad z x) ≤ 1) →
                (∀ (z : Z) (x y : Fin d → ℝ),
                    DPTheory.HG08.lpNorm p x ≤ 1 →
                      DPTheory.HG08.lpNorm p y ≤ 1 →
                        loss z x - loss z y ≤ DPTheory.HG08.vecIP (subgrad z x) (x - y)) →
                  have Hplus := min (↑d) (Real.log (1 / δ));
                  have M :=
                    DPTheory.HG08.vectorSCOMechanism hd1 hn1 hp hε0 hH1 loss subgrad hsub_joint;
                  DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ ∧
                    (∀ (S : Fin n → Z), ∀ᵐ (x : Fin d → ℝ) ∂M S, DPTheory.HG08.lpNorm p x ≤ 1) ∧
                      ∀ (D : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure D]
                        (xstar : Fin d → ℝ),
                        DPTheory.HG08.lpNorm p xstar ≤ 1 →
                          have Pn := MeasureTheory.Measure.pi fun x => D;
                          ∫ (S : Fin n → Z),
                              ∫ (x : Fin d → ℝ), DPTheory.HG08.popRisk D loss x ∂M S -
                                DPTheory.HG08.popRisk D loss xstar ∂Pn ≤
                            min 1
                              (810000000000 *
                                (DPTheory.HG08.statRate p ↑d ↑n +
                                  p ^ 2 * DPTheory.HG08.minimaxPrivRate p (↑d) 1 (↑n * ε) Hplus))
```

### `DPTheory.HG08.matrix_scalar_small_case_erm_dp_lower_bound` (`theorem`, L27261)

```lean
theorem DPTheory.HG08.matrix_scalar_small_case_erm_dp_lower_bound :
∀ {m b n : ℕ} {p ε δ : ℝ},
  1 ≤ m →
    m ≤ b →
      1 ≤ n →
        2 ≤ p →
          0 < ε →
            ε ≤ 1 →
              0 < δ →
                δ ≤ 1 / (400 * ↑n) →
                  ↑(m * b) < 10 ^ 48 ∨ n < 10 ^ 8 →
                    ∀
                      (M_alg :
                        (Fin n → Matrix (Fin m) (Fin b) ℝ) →
                          MeasureTheory.Measure (Matrix (Fin m) (Fin b) ℝ)),
                      DPTheory.ProbApproxDP M_alg DPTheory.HammingAdj ε δ →
                        (∀ (S : Fin n → Matrix (Fin m) (Fin b) ℝ),
                            ∀ᵐ (X : Matrix (Fin m) (Fin b) ℝ) ∂M_alg S,
                              DPTheory.HG08.schattenNorm p X ≤ 1) →
                          ∃ S XStar,
                            (∀ (k : Fin n),
                                DPTheory.HG08.schattenNorm (DPTheory.HG08.dualExp p) (S k) ≤ 1) ∧
                              DPTheory.HG08.schattenNorm p XStar ≤ 1 ∧
                                10 ^ (-122) *
                                    DPTheory.HG08.minimaxPrivRate p (↑m) (↑b) (↑n * ε)
                                      (DPTheory.HG08.HMinus (↑m * ↑b) (↑n) δ) ≤
                                  ∫ (X : Matrix (Fin m) (Fin b) ℝ),
                                    1 / ↑n *
                                      ∑ k,
                                        (DPTheory.HG08.matLinLoss (S k) X -
                                          DPTheory.HG08.matLinLoss (S k) XStar) ∂M_alg S
```

### `DPTheory.HG08.matrix_scalar_small_case_sco_dp_lower_bound` (`theorem`, L27342)

```lean
theorem DPTheory.HG08.matrix_scalar_small_case_sco_dp_lower_bound :
∀ {m b n : ℕ} {p ε δ : ℝ},
  1 ≤ m →
    m ≤ b →
      1 ≤ n →
        2 ≤ p →
          0 < ε →
            ε ≤ 1 →
              0 < δ →
                δ ≤ 1 / (400 * ↑n) →
                  ↑(m * b) < 10 ^ 48 ∨ n < 10 ^ 8 →
                    ∀
                      (M_alg :
                        (Fin n → Matrix (Fin m) (Fin b) ℝ) →
                          MeasureTheory.Measure (Matrix (Fin m) (Fin b) ℝ)),
                      DPTheory.ProbApproxDP M_alg DPTheory.HammingAdj ε δ →
                        (∀ (S : Fin n → Matrix (Fin m) (Fin b) ℝ),
                            ∀ᵐ (X : Matrix (Fin m) (Fin b) ℝ) ∂M_alg S,
                              DPTheory.HG08.schattenNorm p X ≤ 1) →
                          ∃ D,
                            ∃ (_ : MeasureTheory.IsProbabilityMeasure D),
                              ∃ XStar,
                                (∀ᵐ (Z : Matrix (Fin m) (Fin b) ℝ) ∂D,
                                    DPTheory.HG08.schattenNorm (DPTheory.HG08.dualExp p) Z ≤ 1) ∧
                                  DPTheory.HG08.schattenNorm p XStar ≤ 1 ∧
                                    10 ^ (-122) *
                                        DPTheory.HG08.minimaxPrivRate p (↑m) (↑b) (↑n * ε)
                                          (DPTheory.HG08.HMinus (↑m * ↑b) (↑n) δ) ≤
                                      ∫ (S : Fin n → Matrix (Fin m) (Fin b) ℝ),
                                        ∫ (X : Matrix (Fin m) (Fin b) ℝ),
                                          ∫ (Z : Matrix (Fin m) (Fin b) ℝ),
                                            DPTheory.HG08.matLinLoss Z X -
                                              DPTheory.HG08.matLinLoss Z
                                                XStar ∂D ∂M_alg
                                            S ∂MeasureTheory.Measure.pi fun x => D
```

### `DPTheory.HG08.matrix_fp_erm_minimax_large_regime` (`theorem`, L28427)

```lean
theorem DPTheory.HG08.matrix_fp_erm_minimax_large_regime :
∀ {m b n : ℕ} {p ε δ : ℝ},
  1 ≤ m →
    m ≤ b →
      10 ^ 48 ≤ ↑m * ↑b →
        10 ^ 8 ≤ n →
          2 ≤ p →
            0 < ε →
              ε ≤ 1 →
                0 < δ →
                  δ ≤ 1 / (400 * ↑n) →
                    ∀
                      (M_alg :
                        (Fin n → Matrix (Fin m) (Fin b) ℝ) →
                          MeasureTheory.Measure (Matrix (Fin m) (Fin b) ℝ)),
                      DPTheory.ProbApproxDP M_alg DPTheory.HammingAdj ε δ →
                        (∀ (S : Fin n → Matrix (Fin m) (Fin b) ℝ),
                            ∀ᵐ (X : Matrix (Fin m) (Fin b) ℝ) ∂M_alg S,
                              DPTheory.HG08.schattenNorm p X ≤ 1) →
                          ∃ S XStar,
                            (∀ (k : Fin n),
                                DPTheory.HG08.schattenNorm (DPTheory.HG08.dualExp p) (S k) ≤ 1) ∧
                              DPTheory.HG08.schattenNorm p XStar ≤ 1 ∧
                                10 ^ (-74) *
                                    DPTheory.HG08.minimaxPrivRate p (↑m) (↑b) (↑n * ε)
                                      (DPTheory.HG08.HMinus (↑m * ↑b) (↑n) δ) ≤
                                  ∫ (X : Matrix (Fin m) (Fin b) ℝ),
                                    1 / ↑n *
                                      ∑ k,
                                        (DPTheory.HG08.matLinLoss (S k) X -
                                          DPTheory.HG08.matLinLoss (S k) XStar) ∂M_alg S
```

### `DPTheory.HG08.matrix_fp_sco_minimax_large_regime` (`theorem`, L29015)

```lean
theorem DPTheory.HG08.matrix_fp_sco_minimax_large_regime :
∀ {m b n : ℕ} {p ε δ : ℝ},
  1 ≤ m →
    m ≤ b →
      10 ^ 48 ≤ ↑m * ↑b →
        10 ^ 8 ≤ n →
          2 ≤ p →
            0 < ε →
              ε ≤ 1 →
                0 < δ →
                  δ ≤ 1 / (400 * ↑n) →
                    ∀
                      (M_alg :
                        (Fin n → Matrix (Fin m) (Fin b) ℝ) →
                          MeasureTheory.Measure (Matrix (Fin m) (Fin b) ℝ)),
                      DPTheory.ProbApproxDP M_alg DPTheory.HammingAdj ε δ →
                        (∀ (S : Fin n → Matrix (Fin m) (Fin b) ℝ),
                            ∀ᵐ (X : Matrix (Fin m) (Fin b) ℝ) ∂M_alg S,
                              DPTheory.HG08.schattenNorm p X ≤ 1) →
                          ∃ Dist,
                            ∃ (_ : MeasureTheory.IsProbabilityMeasure Dist),
                              ∃ XStar,
                                (∀ᵐ (Z : Matrix (Fin m) (Fin b) ℝ) ∂Dist,
                                    DPTheory.HG08.schattenNorm (DPTheory.HG08.dualExp p) Z ≤ 1) ∧
                                  DPTheory.HG08.schattenNorm p XStar ≤ 1 ∧
                                    10 ^ (-74) *
                                        DPTheory.HG08.minimaxPrivRate p (↑m) (↑b) (↑n * ε)
                                          (DPTheory.HG08.HMinus (↑m * ↑b) (↑n) δ) ≤
                                      ∫ (S : Fin n → Matrix (Fin m) (Fin b) ℝ),
                                        ∫ (X : Matrix (Fin m) (Fin b) ℝ),
                                          ∫ (Z : Matrix (Fin m) (Fin b) ℝ),
                                            DPTheory.HG08.matLinLoss Z X -
                                              DPTheory.HG08.matLinLoss Z
                                                XStar ∂Dist ∂M_alg
                                            S ∂MeasureTheory.Measure.pi fun x => Dist
```

### `DPTheory.HG08.matrix_erm_dp_minimax_lower_bound` (`theorem`, L29628)

```lean
theorem DPTheory.HG08.matrix_erm_dp_minimax_lower_bound :
∀ {m b n : ℕ} {p ε δ : ℝ},
  1 ≤ m →
    m ≤ b →
      1 ≤ n →
        2 ≤ p →
          0 < ε →
            ε ≤ 1 →
              0 < δ →
                δ ≤ 1 / (400 * ↑n) →
                  ∀
                    (M_alg :
                      (Fin n → Matrix (Fin m) (Fin b) ℝ) →
                        MeasureTheory.Measure (Matrix (Fin m) (Fin b) ℝ)),
                    DPTheory.ProbApproxDP M_alg DPTheory.HammingAdj ε δ →
                      (∀ (S : Fin n → Matrix (Fin m) (Fin b) ℝ),
                          ∀ᵐ (X : Matrix (Fin m) (Fin b) ℝ) ∂M_alg S,
                            DPTheory.HG08.schattenNorm p X ≤ 1) →
                        ∃ S XStar,
                          (∀ (k : Fin n),
                              DPTheory.HG08.schattenNorm (DPTheory.HG08.dualExp p) (S k) ≤ 1) ∧
                            DPTheory.HG08.schattenNorm p XStar ≤ 1 ∧
                              10 ^ (-122) *
                                  DPTheory.HG08.minimaxPrivRate p (↑m) (↑b) (↑n * ε)
                                    (DPTheory.HG08.HMinus (↑m * ↑b) (↑n) δ) ≤
                                ∫ (X : Matrix (Fin m) (Fin b) ℝ),
                                  1 / ↑n *
                                    ∑ k,
                                      (DPTheory.HG08.matLinLoss (S k) X -
                                        DPTheory.HG08.matLinLoss (S k) XStar) ∂M_alg S
```

### `DPTheory.HG08.matrix_sco_dp_minimax_lower_bound` (`theorem`, L29666)

```lean
theorem DPTheory.HG08.matrix_sco_dp_minimax_lower_bound :
∀ {m b n : ℕ} {p ε δ : ℝ},
  1 ≤ m →
    m ≤ b →
      1 ≤ n →
        2 ≤ p →
          0 < ε →
            ε ≤ 1 →
              0 < δ →
                δ ≤ 1 / (400 * ↑n) →
                  ∀
                    (M_alg :
                      (Fin n → Matrix (Fin m) (Fin b) ℝ) →
                        MeasureTheory.Measure (Matrix (Fin m) (Fin b) ℝ)),
                    DPTheory.ProbApproxDP M_alg DPTheory.HammingAdj ε δ →
                      (∀ (S : Fin n → Matrix (Fin m) (Fin b) ℝ),
                          ∀ᵐ (X : Matrix (Fin m) (Fin b) ℝ) ∂M_alg S,
                            DPTheory.HG08.schattenNorm p X ≤ 1) →
                        ∃ Dist,
                          ∃ (_ : MeasureTheory.IsProbabilityMeasure Dist),
                            ∃ XStar,
                              (∀ᵐ (Z : Matrix (Fin m) (Fin b) ℝ) ∂Dist,
                                  DPTheory.HG08.schattenNorm (DPTheory.HG08.dualExp p) Z ≤ 1) ∧
                                DPTheory.HG08.schattenNorm p XStar ≤ 1 ∧
                                  10 ^ (-122) / 2 *
                                      min 1
                                        (DPTheory.HG08.statRate p ↑m ↑n +
                                          DPTheory.HG08.minimaxPrivRate p (↑m) (↑b) (↑n * ε)
                                            (DPTheory.HG08.HMinus (↑m * ↑b) (↑n) δ)) ≤
                                    ∫ (S : Fin n → Matrix (Fin m) (Fin b) ℝ),
                                      ∫ (X : Matrix (Fin m) (Fin b) ℝ),
                                        ∫ (Z : Matrix (Fin m) (Fin b) ℝ),
                                          DPTheory.HG08.matLinLoss Z X -
                                            DPTheory.HG08.matLinLoss Z
                                              XStar ∂Dist ∂M_alg
                                          S ∂MeasureTheory.Measure.pi fun x => Dist
```

### `DPTheory.HG08.matGibbs_probApproxDP_of_subWeibull_eq8` (`theorem`, L32223)

```lean
theorem DPTheory.HG08.matGibbs_probApproxDP_of_subWeibull_eq8 :
∀ {Z : Type u_1} [inst : DecidableEq Z] {m b n : ℕ} {p s ε δ : ℝ},
  1 ≤ m →
    1 ≤ b →
      1 ≤ n →
        2 ≤ p →
          2 ≤ s →
            s ≤ p →
              0 < ε →
                ε ≤ 1 →
                  0 < δ →
                    1 ≤ Real.log (1 / δ) →
                      ∀ (V : (Fin n → Z) → (Fin (m * b) → ℝ) → ℝ),
                        (∀ (S : Fin n → Z), Measurable (V S)) →
                          (∀ (S : Fin n → Z), ∃ B, ∀ (x : Fin (m * b) → ℝ), |V S x| ≤ B) →
                            (∀ (S S' : Fin n → Z),
                                DPTheory.HammingAdj S S' →
                                  ∀ (x y : Fin (m * b) → ℝ),
                                    x ∈ DPTheory.HG08.matUnitBallVec m b p →
                                      y ∈ DPTheory.HG08.matUnitBallVec m b p →
                                        |↑n / 2 * (V S x - V S' x) - ↑n / 2 * (V S y - V S' y)| ≤
                                          DPTheory.HG08.schattenNorm s
                                            (DPTheory.HG08.vecToMat (x - y))) →
                              (∀ (S : Fin n → Z),
                                  have D := ↑(m * b);
                                  have H := Real.log (1 / δ);
                                  have Rs := ↑m ^ (1 / s - 1 / p);
                                  have Bs := D ^ (1 - 1 / s) * H ^ (1 / s) * Rs / (↑n * ε);
                                  have k := D / (1000 * Bs);
                                  have κ := k * Bs / (2 ^ s * Rs ^ s);
                                  DPTheory.HG08.MatSubWeibullGibbsEq8 m b p k s κ (V S)) →
                                have D := ↑(m * b);
                                have H := Real.log (1 / δ);
                                have Rs := ↑m ^ (1 / s - 1 / p);
                                have Bs := D ^ (1 - 1 / s) * H ^ (1 / s) * Rs / (↑n * ε);
                                have k := D / (1000 * Bs);
                                DPTheory.ProbApproxDP
                                  (fun S =>
                                    DPTheory.HG08.gibbsMeasure (DPTheory.HG08.matBallMeasure m b p)
                                      k (V S))
                                  DPTheory.HammingAdj ε δ
```

### `DPTheory.HG08.matGibbsPureDP_erm_and_sco` (`theorem`, L33006)

```lean
theorem DPTheory.HG08.matGibbsPureDP_erm_and_sco :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] [inst_1 : DecidableEq Z] {m b n : ℕ} {p l ε : ℝ},
  1 ≤ m →
    1 ≤ b →
      1 ≤ n →
        2 ≤ p →
          2 ≤ l →
            l ≤ p →
              0 < ε →
                ∀ (loss : Z → Matrix (Fin m) (Fin b) ℝ → ℝ),
                  Measurable (Function.uncurry loss) →
                    (∀ (z : Z) (X Y : Matrix (Fin m) (Fin b) ℝ),
                        DPTheory.HG08.schattenNorm p X ≤ 1 →
                          DPTheory.HG08.schattenNorm p Y ≤ 1 →
                            |loss z X - loss z Y| ≤ DPTheory.HG08.schattenNorm p (X - Y)) →
                      (∀ (z : Z), ConvexOn ℝ (DPTheory.HG08.matUnitBall m b p) (loss z)) →
                        (∀ (z : Z), loss z 0 = 0) →
                          ∀ (useSCO : Bool),
                            have D := ↑(m * b);
                            have Rl := ↑m ^ (1 / l - 1 / p);
                            have Nreg := if useSCO = true then Rl * ↑n ^ (-(1 / l)) else 0;
                            have k := ↑n * ε / 4;
                            have V := fun S v =>
                              if v ∈ DPTheory.HG08.matUnitBallVec m b p then
                                (∑ i, loss (S i) (DPTheory.HG08.vecToMat v)) / ↑n +
                                  Nreg *
                                      DPTheory.HG08.schattenNormPow l (DPTheory.HG08.vecToMat v) /
                                    Rl ^ l
                              else 0;
                            have M := fun S => DPTheory.HG08.matGibbsMeasure m b p k (V S);
                            DPTheory.ProbPureDP M DPTheory.HammingAdj ε ∧
                              (∀ (δ : ℝ), 0 ≤ δ → DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ) ∧
                                (∀ (S : Fin n → Z),
                                    ∀ᵐ (X : Matrix (Fin m) (Fin b) ℝ) ∂M S,
                                      DPTheory.HG08.schattenNorm p X ≤ 1) ∧
                                  (∀ (S : Fin n → Z) (Xstar : Matrix (Fin m) (Fin b) ℝ),
                                      DPTheory.HG08.schattenNorm p Xstar ≤ 1 →
                                        MeasureTheory.Integrable
                                            (fun X =>
                                              (∑ i, loss (S i) X) / ↑n -
                                                (∑ i, loss (S i) Xstar) / ↑n)
                                            (M S) ∧
                                          ∫ (X : Matrix (Fin m) (Fin b) ℝ),
                                              (∑ i, loss (S i) X) / ↑n -
                                                (∑ i, loss (S i) Xstar) / ↑n ∂M S ≤
                                            4 * D / (↑n * ε) + Nreg) ∧
                                    (useSCO = true →
                                      ∀ (D_dist : MeasureTheory.Measure Z)
                                        [MeasureTheory.IsProbabilityMeasure D_dist]
                                        (Xstar : Matrix (Fin m) (Fin b) ℝ),
                                        DPTheory.HG08.schattenNorm p Xstar ≤ 1 →
                                          have Pn := MeasureTheory.Measure.pi fun x => D_dist;
                                          ∫ (S : Fin n → Z),
                                              ∫ (z : Z),
                                                  ∫ (X : Matrix (Fin m) (Fin b) ℝ),
                                                    loss z X ∂M S ∂D_dist -
                                                ∫ (z : Z), loss z Xstar ∂D_dist ∂Pn ≤
                                            4 * D / (↑n * ε) + 5 * (Rl * ↑n ^ (-(1 / l))))
```

### `DPTheory.HG08.matrix_erm_dp_minimax_upper_bound` (`theorem`, L39691)

```lean
theorem DPTheory.HG08.matrix_erm_dp_minimax_upper_bound :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] [inst_1 : DecidableEq Z] {m b n : ℕ} {p ε δ : ℝ}
  (hm1 : 1 ≤ m) (hmb : m ≤ b) (hn1 : 1 ≤ n) (hp : 2 ≤ p) (hε0 : 0 < ε),
  ε ≤ 1 →
    0 < δ →
      ∀ (hH1 : 1 ≤ Real.log (1 / δ)) (loss : Z → Matrix (Fin m) (Fin b) ℝ → ℝ),
        Measurable (Function.uncurry loss) →
          ∀ (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ)
            (hsub_m : ∀ (z : Z), Measurable (subgrad z)),
            (∀ (z : Z) (X : Matrix (Fin m) (Fin b) ℝ),
                DPTheory.HG08.schattenNorm (DPTheory.HG08.dualExp p) (subgrad z X) ≤ 1) →
              (∀ (z : Z) (X Y : Matrix (Fin m) (Fin b) ℝ),
                  DPTheory.HG08.schattenNorm p X ≤ 1 →
                    DPTheory.HG08.schattenNorm p Y ≤ 1 →
                      loss z X - loss z Y ≤ DPTheory.HG08.matIP (subgrad z X) (X - Y)) →
                have Hplus := min (↑(m * b)) (Real.log (1 / δ));
                have M :=
                  DPTheory.HG08.matrixERMMechanism hm1 hmb hn1 hp hε0 hH1 loss subgrad hsub_m;
                DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ ∧
                  (∀ (S : Fin n → Z),
                      ∀ᵐ (X : Matrix (Fin m) (Fin b) ℝ) ∂M S, DPTheory.HG08.schattenNorm p X ≤ 1) ∧
                    ∀ (S : Fin n → Z) (Xstar : Matrix (Fin m) (Fin b) ℝ),
                      DPTheory.HG08.schattenNorm p Xstar ≤ 1 →
                        ∫ (X : Matrix (Fin m) (Fin b) ℝ),
                            DPTheory.HG08.matEmpLoss loss S X -
                              DPTheory.HG08.matEmpLoss loss S Xstar ∂M S ≤
                          min 1
                            (345600150 * DPTheory.HG08.minimaxPrivRate p (↑m) (↑b) (↑n * ε) Hplus)
```

### `DPTheory.HG08.matrix_sco_dp_minimax_upper_bound` (`theorem`, L40027)

```lean
theorem DPTheory.HG08.matrix_sco_dp_minimax_upper_bound :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] [inst_1 : DecidableEq Z] {m b n : ℕ} {p ε δ B : ℝ}
  (hm1 : 1 ≤ m) (hmb : m ≤ b) (hn1 : 1 ≤ n) (hp : 2 ≤ p) (hε0 : 0 < ε),
  ε ≤ 1 →
    0 < δ →
      ∀ (hH1 : 1 ≤ Real.log (1 / δ)) (loss : Z → Matrix (Fin m) (Fin b) ℝ → ℝ),
        Measurable (Function.uncurry loss) →
          (∀ (z : Z), |loss z 0| ≤ B) →
            ∀ (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ)
              (hsub_joint : Measurable (Function.uncurry subgrad)),
              (∀ (z : Z) (X : Matrix (Fin m) (Fin b) ℝ),
                  DPTheory.HG08.schattenNorm (DPTheory.HG08.dualExp p) (subgrad z X) ≤ 1) →
                (∀ (z : Z) (X Y : Matrix (Fin m) (Fin b) ℝ),
                    DPTheory.HG08.schattenNorm p X ≤ 1 →
                      DPTheory.HG08.schattenNorm p Y ≤ 1 →
                        loss z X - loss z Y ≤ DPTheory.HG08.matIP (subgrad z X) (X - Y)) →
                  have Hplus := min (↑(m * b)) (Real.log (1 / δ));
                  have M :=
                    DPTheory.HG08.matrixSCOMechanism hm1 hmb hn1 hp hε0 hH1 loss subgrad hsub_joint;
                  DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ ∧
                    (∀ (S : Fin n → Z),
                        ∀ᵐ (X : Matrix (Fin m) (Fin b) ℝ) ∂M S,
                          DPTheory.HG08.schattenNorm p X ≤ 1) ∧
                      ∀ (D_dist : MeasureTheory.Measure Z)
                        [MeasureTheory.IsProbabilityMeasure D_dist]
                        (Xstar : Matrix (Fin m) (Fin b) ℝ),
                        DPTheory.HG08.schattenNorm p Xstar ≤ 1 →
                          have Pn := MeasureTheory.Measure.pi fun x => D_dist;
                          ∫ (S : Fin n → Z),
                              ∫ (X : Matrix (Fin m) (Fin b) ℝ),
                                  DPTheory.HG08.matPopLoss loss D_dist X ∂M S -
                                DPTheory.HG08.matPopLoss loss D_dist Xstar ∂Pn ≤
                            min 1
                              (1620000000000 *
                                (DPTheory.HG08.statRate p ↑m ↑n +
                                  p ^ 2 * DPTheory.HG08.minimaxPrivRate p (↑m) (↑b) (↑n * ε) Hplus))
```

## 3. Compiled Non-Vacuity Witnesses (10)

### `DPTheory.HG08.vector_lift_p3_witness` (`theorem`, L22934)

```lean
theorem DPTheory.HG08.vector_lift_p3_witness :
∃ x g,
  x ≠ 0 ∧
    g ≠ 0 ∧
      DPTheory.HG08.lpNorm 3 x ≤ 1 ∧
        DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp 3) g ≤ 1 ∧
          have u := DPTheory.HG08.liftVector 2 3 x;
          u ∈ DPTheory.HG08.LiftedFeasibleSet 8 2 3 ∧
            DPTheory.HG08.blockSum u = x ∧
              ∑ i,
                  DPTheory.HG08.vecIP
                    (g - DPTheory.HG08.clipVec (DPTheory.HG08.blockClipThresh 2 8 3 1 ↑i) g)
                    (u i - 0) ≤
                32 * (8 / 2 ^ 2) ^ (1 / 3) * 2 ^ (-2 * 1 / 3)
```

### `DPTheory.HG08.vector_lift_p4_witness` (`theorem`, L22989)

```lean
theorem DPTheory.HG08.vector_lift_p4_witness :
∃ x,
  x ≠ 0 ∧
    DPTheory.HG08.lpNorm 4 x ≤ 1 ∧
      have u := DPTheory.HG08.liftVector 2 4 x;
      u ∈ DPTheory.HG08.LiftedFeasibleSet 16 2 4 ∧
        DPTheory.HG08.blockSum u = x ∧
          DPTheory.HG08.lpNormPow 4 (DPTheory.HG08.blockTailSum u) ≤
            32 ^ 4 * (16 / 2) * DPTheory.HG08.blockNorm 2 4 u ^ DPTheory.HG08.auxR 4
```

### `DPTheory.HG08.minimax_rate_separation_p3_witness` (`theorem`, L23025)

```lean
theorem DPTheory.HG08.minimax_rate_separation_p3_witness :
DPTheory.HG08.minimaxPrivRate 3 10000 1 1000 10 = (10000 * 10 / 1000 ^ 2) ^ (1 / 3) ∧
  DPTheory.HG08.minimaxPrivRate 3 10000 1 1000 10 < 1
```

### `DPTheory.HG08.minimax_rate_separation_p4_witness` (`theorem`, L23041)

```lean
theorem DPTheory.HG08.minimax_rate_separation_p4_witness :
DPTheory.HG08.minimaxPrivRate 4 10000 1 1000 10 = (10000 * 10 / 1000 ^ 2) ^ (1 / 4) ∧
  DPTheory.HG08.minimaxPrivRate 4 10000 1 1000 10 < 1
```

### `DPTheory.HG08.blockFTRL_probApproxDP_witness` (`theorem`, L23053)

```lean
theorem DPTheory.HG08.blockFTRL_probApproxDP_witness :
let d := 4;
let N := 10;
have T := 2;
let h := 2;
let p := 3;
have ε := 1 / 2;
have δ := Real.exp (-2);
have H := Real.log (1 / δ);
let subgrad := fun b x c => if ↑c = 0 then if b = true then 1 else -1 else 0;
let queryRule := fun x x_1 x_2 => 0;
have M := DPTheory.HG08.blockFTRLTranscript h p ε H T 0 subgrad queryRule ⋯;
(∀ (S : Fin N → Bool), (M S) Set.univ = 1) ∧
  DPTheory.ProbZCDP M DPTheory.HammingAdj (ε ^ 2 / (8 * H)) ∧
    DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ
```

### `DPTheory.HG08.matrix_spectral_lift_witness` (`theorem`, L23100)

```lean
theorem DPTheory.HG08.matrix_spectral_lift_witness :
have X := !![1 / 2, 1 / 4, 0; 0, 1 / 4, 1 / 2];
DPTheory.HG08.frobNormSq X = 5 / 8 ∧
  ∑ i, DPTheory.HG08.singularVal X i ^ 2 = 5 / 8 ∧ ∑ i, DPTheory.HG08.matrixSpectralLift 1 3 X i = X
```

### `DPTheory.HG08.vector_lift_p3_positive_clip_witness` (`theorem`, L23181)

```lean
theorem DPTheory.HG08.vector_lift_p3_positive_clip_witness :
∃ x g,
  x ≠ 0 ∧
    g ≠ 0 ∧
      DPTheory.HG08.lpNorm 3 x ≤ 1 ∧
        DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp 3) g ≤ 1 ∧
          have u := DPTheory.HG08.liftVector 2 3 x;
          u ∈ DPTheory.HG08.LiftedFeasibleSet 8 2 3 ∧
            DPTheory.HG08.blockSum u = x ∧
              0 <
                  ∑ i,
                    DPTheory.HG08.vecIP
                      (g - DPTheory.HG08.clipVec (DPTheory.HG08.blockClipThresh 2 8 3 0 ↑i) g)
                      (u i - 0) ∧
                ∑ i,
                    DPTheory.HG08.vecIP
                      (g - DPTheory.HG08.clipVec (DPTheory.HG08.blockClipThresh 2 8 3 0 ↑i) g)
                      (u i - 0) ≤
                  32 * (8 / 2 ^ 2) ^ (1 / 3) * 2 ^ (-2 * 0 / 3)
```

### `DPTheory.HG08.ftrl_end_to_end_witness` (`theorem`, L23303)

```lean
theorem DPTheory.HG08.ftrl_end_to_end_witness :
let d := 10 ^ 26;
let n := 3 * 10 ^ 26;
let p := 3;
let ε := 1;
let δ := Real.exp (-100);
let H := Real.log (1 / δ);
let h := ↑n * ε / (p * √H);
have hh := DPTheory.HG08.ftrl_end_to_end_witness._proof_1;
have hd := DPTheory.HG08.ftrl_end_to_end_witness._proof_2;
let a := (↑d / h ^ 2) ^ (1 / p);
have ha := ⋯;
have T := max 1 ⌈p * ↑d ^ 2 / a ^ 2⌉₊;
have loss := fun b x =>
  -if b = true then x ⟨0, DPTheory.HG08.ftrl_end_to_end_witness._proof_3⟩
    else -x ⟨0, DPTheory.HG08.ftrl_end_to_end_witness._proof_3⟩;
let subgrad := fun b x c => if ↑c = 0 then if b = true then -1 else 1 else 0;
have M :=
  DPTheory.HG08.ftrlERMMechanism hh hd DPTheory.HG08.ftrl_end_to_end_witness._proof_4 ha ε δ T
    subgrad ⋯;
δ ≤ 1 / (400 * ↑n) ∧
  DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ ∧
    (∀ (S : Fin n → Bool), ∀ᵐ (x : Fin d → ℝ) ∂M S, DPTheory.HG08.lpNorm p x ≤ 1) ∧
      ∀ (S : Fin n → Bool) (xstar : Fin d → ℝ),
        DPTheory.HG08.lpNorm p xstar ≤ 1 →
          ∫ (x : Fin d → ℝ),
              DPTheory.HG08.empLoss loss S x - DPTheory.HG08.empLoss loss S xstar ∂M S <
            1
```

### `DPTheory.HG08.matrix_spectral_clip_witness` (`theorem`, L23394)

```lean
theorem DPTheory.HG08.matrix_spectral_clip_witness :
have G := !![1 / 2, 1 / 4, 0; 0, 1 / 4, 1 / 2];
DPTheory.HG08.schattenNorm (DPTheory.HG08.dualExp 3) G ≤ 1 ∧
  0 < DPTheory.HG08.schattenNorm 1 (G - DPTheory.HG08.spectralClip (1 / 4) G) ∧
    DPTheory.HG08.schattenNorm 1 (G - DPTheory.HG08.spectralClip (1 / 4) G) ≤
        (1 / 4) ^ (1 - DPTheory.HG08.dualExp 3) ∧
      DPTheory.HG08.frobNormSq (DPTheory.HG08.spectralClip (1 / 4) G) ≤
        (1 / 4) ^ (2 - DPTheory.HG08.dualExp 3)
```

### `DPTheory.HG08.ftrl_end_to_end_combined_witness` (`theorem`, L25582)

```lean
theorem DPTheory.HG08.ftrl_end_to_end_combined_witness :
let d := 10 ^ 26;
let n := 3 * 10 ^ 26;
let p := 3;
let ε := 1;
let δ := Real.exp (-100);
let H := Real.log (1 / δ);
let h := ↑n * ε / (p * √H);
have hh := DPTheory.HG08.ftrl_end_to_end_witness._proof_1;
have hd := DPTheory.HG08.ftrl_end_to_end_witness._proof_2;
let a := (↑d / h ^ 2) ^ (1 / p);
have ha := ⋯;
have T := max 1 ⌈p * ↑d ^ 2 / a ^ 2⌉₊;
∃ loss subgrad,
  ∃ (hsub_m : ∀ (b : Bool), Measurable (subgrad b)),
    ∃ xstar,
      DPTheory.HG08.lpNorm p xstar ≤ 1 ∧
        have M :=
          DPTheory.HG08.ftrlERMMechanism hh hd DPTheory.HG08.ftrl_end_to_end_witness._proof_4 ha ε δ
            T subgrad hsub_m;
        have u := DPTheory.HG08.liftVector h p xstar;
        have g := subgrad false 0;
        δ ≤ 1 / (400 * ↑n) ∧
          DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ ∧
            (∀ (S : Fin n → Bool), ∀ᵐ (x : Fin d → ℝ) ∂M S, DPTheory.HG08.lpNorm p x ≤ 1) ∧
              (∀ (S : Fin n → Bool) (y : Fin d → ℝ),
                  DPTheory.HG08.lpNorm p y ≤ 1 →
                    ∫ (x : Fin d → ℝ),
                        DPTheory.HG08.empLoss loss S x - DPTheory.HG08.empLoss loss S y ∂M S <
                      1) ∧
                u ∈ DPTheory.HG08.LiftedFeasibleSet d h p ∧
                  DPTheory.HG08.blockSum u = xstar ∧
                    0 <
                        ∑ i,
                          DPTheory.HG08.vecIP
                            (g -
                              DPTheory.HG08.clipVec (DPTheory.HG08.blockClipThresh h (↑d) p 0 ↑i) g)
                            (u i - 0) ∧
                      ∑ i,
                          DPTheory.HG08.vecIP
                            (g -
                              DPTheory.HG08.clipVec (DPTheory.HG08.blockClipThresh h (↑d) p 0 ↑i) g)
                            (u i - 0) ≤
                        32 * a
```

## 4. Negative-Control / Anti-Gaming Theorems (3)

### `DPTheory.HG08.zero_measure_not_probApproxDP` (`theorem`, L23119)

```lean
theorem DPTheory.HG08.zero_measure_not_probApproxDP :
∀ {α : Type u_1} {β : Type u_2} [Nonempty α] [inst : MeasurableSpace β] (Adj : α → α → Prop)
  (ε δ : ℝ), DPTheory.ApproxDP (fun x => 0) Adj ε δ ∧ ¬DPTheory.ProbApproxDP (fun x => 0) Adj ε δ
```

### `DPTheory.HG08.unnoised_ftrl_not_probApproxDP` (`theorem`, L23132)

```lean
theorem DPTheory.HG08.unnoised_ftrl_not_probApproxDP :
∀ (ε : ℝ) {δ : ℝ},
  δ < 1 →
    have f := fun S => ((if S 0 = true then 1 else 0) + if S 1 = true then 1 else 0) / 2;
    ¬DPTheory.ProbApproxDP (fun S => MeasureTheory.Measure.dirac (f S)) DPTheory.HammingAdj ε δ
```

### `DPTheory.HG08.unclipped_sensitivity_violates_zcdp` (`theorem`, L23147)

```lean
theorem DPTheory.HG08.unclipped_sensitivity_violates_zcdp :
∀ {ρ : ℝ} (hρ : 0 < ρ),
  have q := fun S => if S 0 = true then 2 else 0;
  have v := Nonneg.mk (1 / (2 * ρ)) ⋯;
  ¬DPTheory.ProbZCDP (DPTheory.gaussianMech q v) DPTheory.HammingAdj ρ
```

## 5. Index of Remaining Public Declarations (630)

| Line | Kind | Declaration |
|---:|---|---|
| L192 | `theorem` | `DPTheory.HG08.dualExp_pos` |
| L195 | `theorem` | `DPTheory.HG08.one_lt_dualExp` |
| L200 | `theorem` | `DPTheory.HG08.dualExp_le_two` |
| L205 | `theorem` | `DPTheory.HG08.inv_add_inv_dualExp` |
| L212 | `theorem` | `DPTheory.HG08.dualExp_sub_one_mul` |
| L218 | `theorem` | `DPTheory.HG08.dualExp_sub_one_div_dualExp` |
| L226 | `theorem` | `DPTheory.HG08.dualExp_dualExp` |
| L235 | `theorem` | `DPTheory.HG08.vecIP_comm` |
| L238 | `theorem` | `DPTheory.HG08.vecIP_add_left` |
| L244 | `theorem` | `DPTheory.HG08.vecIP_add_right` |
| L248 | `theorem` | `DPTheory.HG08.vecIP_sub_left` |
| L254 | `theorem` | `DPTheory.HG08.vecIP_sub_right` |
| L258 | `theorem` | `DPTheory.HG08.vecIP_smul_left` |
| L264 | `theorem` | `DPTheory.HG08.vecIP_smul_right` |
| L268 | `theorem` | `DPTheory.HG08.vecIP_zero_left` |
| L269 | `theorem` | `DPTheory.HG08.vecIP_zero_right` |
| L283 | `theorem` | `DPTheory.HG08.lpNormPow_nonneg` |
| L286 | `theorem` | `DPTheory.HG08.lpNorm_nonneg` |
| L289 | `theorem` | `DPTheory.HG08.lpNorm_rpow` |
| L294 | `theorem` | `DPTheory.HG08.lpNormPow_zero` |
| L300 | `theorem` | `DPTheory.HG08.lpNorm_zero` |
| L305 | `theorem` | `DPTheory.HG08.lpNormPow_eq_zero_iff` |
| L322 | `theorem` | `DPTheory.HG08.lpNorm_eq_zero_iff` |
| L331 | `theorem` | `DPTheory.HG08.lpNormPow_smul` |
| L339 | `theorem` | `DPTheory.HG08.lpNorm_smul` |
| L345 | `theorem` | `DPTheory.HG08.lpNorm_neg` |
| L350 | `theorem` | `DPTheory.HG08.lpNormPow_two` |
| L355 | `theorem` | `DPTheory.HG08.lpNorm_two_sq` |
| L360 | `theorem` | `DPTheory.HG08.lpNorm_one_eq` |
| L364 | `theorem` | `DPTheory.HG08.linfNorm_le_iff` |
| L370 | `theorem` | `DPTheory.HG08.linfNorm_nonneg` |
| L373 | `theorem` | `DPTheory.HG08.abs_le_linfNorm` |
| L376 | `theorem` | `DPTheory.HG08.linfNorm_add_le` |
| L382 | `theorem` | `DPTheory.HG08.linfNorm_sub_le` |
| L388 | `theorem` | `DPTheory.HG08.linfNorm_smul` |
| L403 | `theorem` | `DPTheory.HG08.linfNorm_le_lpNorm` |
| L415 | `theorem` | `DPTheory.HG08.sum_abs_mul_le_lpNorm_mul` |
| L466 | `theorem` | `DPTheory.HG08.abs_vecIP_le_lpNorm_mul` |
| L475 | `theorem` | `DPTheory.HG08.abs_vecIP_le_l1_mul_linf` |
| L487 | `theorem` | `DPTheory.HG08.lpNorm_add_le` |
| L540 | `theorem` | `DPTheory.HG08.lpNorm_sub_le` |
| L545 | `theorem` | `DPTheory.HG08.lpNorm_sum_le` |
| L555 | `theorem` | `DPTheory.HG08.lpNorm_le_of_le` |
| L591 | `theorem` | `DPTheory.HG08.lpNorm_le_card_rpow_mul` |
| L659 | `theorem` | `DPTheory.HG08.lpNorm_le_dim_rpow_mul` |
| L665 | `theorem` | `DPTheory.HG08.lpNorm_interp` |
| L722 | `theorem` | `DPTheory.HG08.clarkson_midpoint_vector` |
| L757 | `def` | `DPTheory.HG08.gradHalfLpSq` |
| L762 | `def` | `DPTheory.HG08.dualMapLp` |
| L828 | `theorem` | `DPTheory.HG08.half_lpNorm_sq_smooth` |
| L1086 | `theorem` | `DPTheory.HG08.dualMapLp_norm_and_ip` |
| L1194 | `theorem` | `DPTheory.HG08.half_lpNorm_sq_strongConvex` |
| L1253 | `theorem` | `DPTheory.HG08.half_lpNorm_sq_midpoint` |
| L1302 | `theorem` | `DPTheory.HG08.smoothV_even` |
| L1304 | `theorem` | `DPTheory.HG08.smoothV_ge_four` |
| L1311 | `theorem` | `DPTheory.HG08.smoothV_ge_two_mul` |
| L1319 | `theorem` | `DPTheory.HG08.auxR_gt_one` |
| L1324 | `theorem` | `DPTheory.HG08.auxR_le_two` |
| L1333 | `theorem` | `DPTheory.HG08.blockThresh_pos` |
| L1337 | `theorem` | `DPTheory.HG08.blockThresh_le_dim` |
| L1339 | `theorem` | `DPTheory.HG08.blockThresh_zero` |
| L1342 | `theorem` | `DPTheory.HG08.blockThresh_ge_h` |
| L1350 | `theorem` | `DPTheory.HG08.blockThresh_succ` |
| L1361 | `theorem` | `DPTheory.HG08.blockThresh_le_two_pow_mul_prev` |
| L1370 | `theorem` | `DPTheory.HG08.blockThresh_last_eq_dim` |
| L1388 | `theorem` | `DPTheory.HG08.blockThresh_lt_dim_of_lt` |
| L1404 | `theorem` | `DPTheory.HG08.blockThresh_eq_pow_of_lt` |
| L1413 | `theorem` | `DPTheory.HG08.blockRadius_pos` |
| L1421 | `theorem` | `DPTheory.HG08.blockWeight_pos` |
| L1425 | `theorem` | `DPTheory.HG08.blockWeight_le_one` |
| L1431 | `theorem` | `DPTheory.HG08.sum_blockWeight_le_eight` |
| L1520 | `theorem` | `DPTheory.HG08.blockSum_add` |
| L1524 | `theorem` | `DPTheory.HG08.blockSum_smul` |
| L1542 | `theorem` | `DPTheory.HG08.liftedFeasibleSet_convex` |
| L1605 | `theorem` | `DPTheory.HG08.liftVector_mem_liftedFeasibleSet` |
| L1872 | `theorem` | `DPTheory.HG08.blockNormSq_nonneg` |
| L1879 | `theorem` | `DPTheory.HG08.blockNorm_nonneg` |
| L1882 | `theorem` | `DPTheory.HG08.blockNorm_sq` |
| L1887 | `theorem` | `DPTheory.HG08.blockNormSq_le_nine_on_K` |
| L1920 | `theorem` | `DPTheory.HG08.lifted_tail_interp_eq3` |
| L2139 | `theorem` | `DPTheory.HG08.abs_clipScalar_le_min` |
| L2163 | `theorem` | `DPTheory.HG08.clipScalar_eq_self_of_abs_le` |
| L2168 | `theorem` | `DPTheory.HG08.abs_sub_clipScalar_le` |
| L2183 | `theorem` | `DPTheory.HG08.lpNormSq_clipVec_le` |
| L2214 | `theorem` | `DPTheory.HG08.l1Norm_sub_clipVec_le` |
| L2254 | `theorem` | `DPTheory.HG08.blockClipThresh_pos` |
| L2260 | `theorem` | `DPTheory.HG08.blockClipThresh_zero_eq_one` |
| L2270 | `theorem` | `DPTheory.HG08.clipping_bias_eq4` |
| L2414 | `theorem` | `DPTheory.HG08.epsDeltaClose_of_renyiDiv_le` |
| L2528 | `theorem` | `DPTheory.HG08.zcdp_to_approxDP_at_H` |
| L2572 | `theorem` | `DPTheory.HG08.instIsProbabilityMeasureGaussianPi` |
| L2576 | `def` | `DPTheory.HG08.gaussianPiRatio` |
| L2581 | `theorem` | `DPTheory.HG08.measurable_gaussianPiRatio_joint` |
| L2599 | `theorem` | `DPTheory.HG08.measurable_gaussianPiRatio` |
| L2659 | `theorem` | `DPTheory.HG08.gaussianPi_eq_withDensity` |
| L2707 | `theorem` | `DPTheory.HG08.lintegral_gaussianPiRatio_rpow` |
| L2853 | `theorem` | `DPTheory.HG08.instIsMarkovKernelGaussianPiKernel` |
| L3018 | `theorem` | `DPTheory.HG08.adaptivePi_gaussian_renyiDiv_le` |
| L3092 | `theorem` | `DPTheory.HG08.totalBlockWeight_pos` |
| L3102 | `theorem` | `DPTheory.HG08.blockNoiseStd_pos` |
| L3121 | `theorem` | `DPTheory.HG08.blockClipped_sq_sensitivity_le` |
| L3245 | `theorem` | `DPTheory.HG08.blockNoiseVarVec_ne_zero` |
| L3393 | `theorem` | `DPTheory.HG08.adaptive_disjoint_phases_probApproxDP` |
| L3502 | `theorem` | `DPTheory.HG08.dyadicBatchOffset_succ` |
| L3506 | `theorem` | `DPTheory.HG08.dyadicBatchOffset_le` |
| L3529 | `theorem` | `DPTheory.HG08.dyadicBatch_partition` |
| L3593 | `theorem` | `DPTheory.HG08.localizedFTRL_probApproxDP` |
| L3612 | `theorem` | `DPTheory.HG08.preTruncation_linearization_bound` |
| L3646 | `def` | `DPTheory.HG08.dualBlockNormSq` |
| L3655 | `def` | `DPTheory.HG08.dualBlockNorm` |
| L3664 | `theorem` | `DPTheory.HG08.abs_liftedIP_le_dualBlockNorm_mul` |
| L3724 | `theorem` | `DPTheory.HG08.liftedPenalty_midpoint_growth` |
| L3861 | `theorem` | `DPTheory.HG08.ftrl_weighted_btl` |
| L3882 | `theorem` | `DPTheory.HG08.ftrl_one_step_stability` |
| L4072 | `theorem` | `DPTheory.HG08.ftrl_weighted_regret_bound` |
| L4152 | `theorem` | `DPTheory.HG08.sco_phase_telescoping_sum` |
| L4245 | `theorem` | `DPTheory.HG08.erm_midpoint_stability_eq7` |
| L4318 | `theorem` | `DPTheory.HG08.vector_minimaxPrivRate_eq` |
| L4336 | `theorem` | `DPTheory.HG08.vector_intermediate_regime_eq` |
| L4376 | `theorem` | `DPTheory.HG08.lp_upper_calibration_bound` |
| L4427 | `theorem` | `DPTheory.HG08.small_delta_log_equivalence` |
| L4463 | `theorem` | `DPTheory.HG08.fenchel_power_sup_le` |
| L4503 | `theorem` | `DPTheory.HG08.fenchel_power_sup_attained` |
| L4557 | `theorem` | `DPTheory.HG08.section5_renyi_to_epsDelta` |
| L4641 | `theorem` | `DPTheory.HG08.donsker_varadhan_klDiv` |
| L4727 | `theorem` | `DPTheory.HG08.kl_ge_two_kappa_pow` |
| L4797 | `theorem` | `DPTheory.HG08.gibbs_kl_generalization_bound` |
| L4865 | `theorem` | `DPTheory.HG08.gibbs_scaling_utility_bound` |
| L4918 | `theorem` | `DPTheory.HG08.gibbsPartition_pos_and_integrable` |
| L4946 | `theorem` | `DPTheory.HG08.gibbsMeasure_isProbabilityMeasure` |
| L4959 | `theorem` | `DPTheory.HG08.pureDP_gibbs_saturation` |
| L5068 | `def` | `DPTheory.HG08.rademacherWeight` |
| L5071 | `def` | `DPTheory.HG08.rademacherProdWeight` |
| L5075 | `theorem` | `DPTheory.HG08.signVal_sq` |
| L5078 | `theorem` | `DPTheory.HG08.mul_deriv_rademacherWeight` |
| L5082 | `theorem` | `DPTheory.HG08.hasDerivAt_rademacherWeight` |
| L5112 | `theorem` | `DPTheory.HG08.hasDerivAt_rademacherProdWeight` |
| L5117 | `theorem` | `DPTheory.HG08.one_sub_sq_mul_rademacherProdWeight_deriv` |
| L5138 | `theorem` | `DPTheory.HG08.fingerprinting_identity_1d` |
| L5211 | `theorem` | `DPTheory.HG08.fingerprinting_identity_eq12` |
| L5229 | `theorem` | `DPTheory.HG08.sparsePrototype_lpNorm_q_le` |
| L5251 | `theorem` | `DPTheory.HG08.sparsePrototype_lipschitz` |
| L5275 | `theorem` | `DPTheory.HG08.scaled_clipped_l2_le_sqrt_dim` |
| L5312 | `theorem` | `DPTheory.HG08.clipping_inner_product_cost` |
| L5337 | `theorem` | `DPTheory.HG08.abs_score_le_two_D` |
| L5399 | `theorem` | `DPTheory.HG08.approxDP_score_transfer_eq13` |
| L5651 | `theorem` | `DPTheory.HG08.approxDP_group_score_transfer_eq13` |
| L5681 | `theorem` | `DPTheory.HG08.erm_delta_sum_bound_t1` |
| L5689 | `theorem` | `DPTheory.HG08.erm_delta_sum_bound_tgt1` |
| L5717 | `theorem` | `DPTheory.HG08.sco_delta_sum_bound` |
| L5752 | `theorem` | `DPTheory.HG08.scalar_erm_dp_lower_bound` |
| L5810 | `theorem` | `DPTheory.HG08.nonprivate_lecam_affinity_bound` |
| L5880 | `theorem` | `DPTheory.HG08.fingerprinting_contradiction_core` |
| L5900 | `theorem` | `DPTheory.HG08.fingerprinting_intermediate_rate_eq10` |
| L5966 | `theorem` | `DPTheory.HG08.gramMatrix_isHermitian` |
| L5971 | `theorem` | `DPTheory.HG08.gramMatrix_posSemidef` |
| L5984 | `theorem` | `DPTheory.HG08.gramMatrix_eigenvalues_nonneg` |
| L5993 | `theorem` | `DPTheory.HG08.gramEigenvectorMat_mul_transpose` |
| L5999 | `theorem` | `DPTheory.HG08.transpose_mul_gramEigenvectorMat` |
| L6005 | `theorem` | `DPTheory.HG08.gramMatrix_spectral_decomp` |
| L6018 | `theorem` | `DPTheory.HG08.singularVal_nonneg` |
| L6022 | `theorem` | `DPTheory.HG08.singularVal_sq` |
| L6038 | `theorem` | `DPTheory.HG08.frobNormSq_nonneg` |
| L6041 | `theorem` | `DPTheory.HG08.trace_gramMatrix_eq_frobNormSq` |
| L6048 | `theorem` | `DPTheory.HG08.schattenNormPow_two_eq_frobNormSq` |
| L6068 | `theorem` | `DPTheory.HG08.schattenNorm_q_le_of_rank_le` |
| L6104 | `theorem` | `DPTheory.HG08.schattenNorm_interp` |
| L6120 | `theorem` | `DPTheory.HG08.spectralProj_transpose` |
| L6125 | `theorem` | `DPTheory.HG08.gramMatrix_spectralProj_mul` |
| L6152 | `theorem` | `DPTheory.HG08.frobNormSq_spectralProj_mul` |
| L6167 | `theorem` | `DPTheory.HG08.quadForm_gramMatrix_spectralProj_le` |
| L6219 | `theorem` | `DPTheory.HG08.matrixSpectralLift_sum_eq` |
| L6331 | `theorem` | `DPTheory.HG08.matrixSpectralLift_norm_bounds` |
| L6515 | `theorem` | `DPTheory.HG08.gramMatrix_spectralClip` |
| L6550 | `theorem` | `DPTheory.HG08.frobNormSq_spectralClip_le` |
| L6573 | `theorem` | `DPTheory.HG08.nuclearTail_sub_spectralClip_le` |
| L6592 | `theorem` | `DPTheory.HG08.matrix_rate_breakpoint_intermediate` |
| L6682 | `theorem` | `DPTheory.HG08.matrix_fingerprinting_intermediate_rate_eq10` |
| L6797 | `theorem` | `DPTheory.HG08.continuous_lpNorm_gibbs` |
| L6804 | `theorem` | `DPTheory.HG08.lpUnitBall_isClosed` |
| L6808 | `theorem` | `DPTheory.HG08.lpUnitBall_isCompact` |
| L6816 | `theorem` | `DPTheory.HG08.lpUnitBall_convex` |
| L6828 | `theorem` | `DPTheory.HG08.lpUnitBall_zero_mem` |
| L6833 | `theorem` | `DPTheory.HG08.lpBallMeasure_isFiniteMeasure` |
| L6847 | `theorem` | `DPTheory.HG08.lpBallMeasure_univ_ne_zero` |
| L6880 | `theorem` | `DPTheory.HG08.gibbsMeasure_lpBall_ae_mem` |
| L6889 | `theorem` | `DPTheory.HG08.gibbsMeasure_sub_const` |
| L6915 | `theorem` | `DPTheory.HG08.gibbsPartition_lpBall_contraction` |
| L7036 | `theorem` | `DPTheory.HG08.hasDerivAt_gibbsPartition` |
| L7103 | `theorem` | `DPTheory.HG08.gibbsMeasure_lpBall_excess_le` |
| L7349 | `theorem` | `DPTheory.HG08.gibbs_renyiDiv_of_subWeibull_eq8` |
| L7691 | `theorem` | `DPTheory.HG08.gibbs_symmetric_kl_eq` |
| L7862 | `theorem` | `DPTheory.HG08.gibbs_neighbor_lip_stability_of_subWeibull_eq8` |
| L8096 | `theorem` | `DPTheory.HG08.iid_replacement_generalization_kernel` |
| L8327 | `theorem` | `DPTheory.HG08.gibbsKernel_apply` |
| L8333 | `theorem` | `DPTheory.HG08.gibbsKernel_isMarkov` |
| L8892 | `theorem` | `DPTheory.HG08.gibbsLinearBranch_erm_and_sco_of_subWeibull_eq8` |
| L8994 | `def` | `DPTheory.HG08.flattenBlock` |
| L8999 | `theorem` | `DPTheory.HG08.unflattenBlock_flattenBlock` |
| L9006 | `theorem` | `DPTheory.HG08.flattenBlock_unflattenBlock` |
| L9013 | `theorem` | `DPTheory.HG08.continuous_unflattenBlock` |
| L9020 | `theorem` | `DPTheory.HG08.continuous_flattenBlock` |
| L9027 | `theorem` | `DPTheory.HG08.continuous_lpNormPow` |
| L9033 | `theorem` | `DPTheory.HG08.continuous_lpNorm` |
| L9038 | `theorem` | `DPTheory.HG08.continuous_linfNorm` |
| L9054 | `theorem` | `DPTheory.HG08.continuous_blockSum` |
| L9058 | `theorem` | `DPTheory.HG08.continuous_blockTailSum` |
| L9065 | `theorem` | `DPTheory.HG08.continuous_blockNormSq` |
| L9079 | `theorem` | `DPTheory.HG08.continuous_liftedIP` |
| L9089 | `theorem` | `DPTheory.HG08.continuous_liftedPenalty_joint` |
| L9100 | `theorem` | `DPTheory.HG08.liftedFeasibleSet_zero_mem` |
| L9122 | `theorem` | `DPTheory.HG08.liftedFeasibleSet_isClosed` |
| L9150 | `theorem` | `DPTheory.HG08.liftedFeasibleSet_isCompact` |
| L9169 | `theorem` | `DPTheory.HG08.blockNormSq_eq_zero_iff` |
| L9259 | `theorem` | `DPTheory.HG08.exists_ftrlMinimizer` |
| L9274 | `theorem` | `DPTheory.HG08.ftrlMinimizer_spec` |
| L9286 | `theorem` | `DPTheory.HG08.ftrlMinimizer_unique` |
| L9322 | `theorem` | `DPTheory.HG08.continuous_ftrlMinimizer` |
| L9350 | `theorem` | `DPTheory.HG08.continuous_ftrlWeightedAvgGrad` |
| L9388 | `theorem` | `DPTheory.HG08.continuous_ftrlIterate_joint` |
| L9399 | `theorem` | `DPTheory.HG08.continuous_ftrlRelease_joint` |
| L9424 | `theorem` | `DPTheory.HG08.ftrlRelease_mem` |
| L9499 | `theorem` | `DPTheory.HG08.integral_gaussianReal_even_pow_le` |
| L9597 | `theorem` | `DPTheory.HG08.integral_gaussianPi_lpNorm_sq_le` |
| L9710 | `theorem` | `DPTheory.HG08.integral_gaussianPi_zero_coord` |
| L9723 | `theorem` | `DPTheory.HG08.gaussianPi_eq_map_add` |
| L9741 | `theorem` | `DPTheory.HG08.integral_gaussianPi_sub_mean_ip` |
| L9768 | `def` | `DPTheory.HG08.finPrefix` |
| L9772 | `theorem` | `DPTheory.HG08.measurable_finPrefix` |
| L9776 | `theorem` | `DPTheory.HG08.adaptivePi_map_finPrefix` |
| L9820 | `def` | `DPTheory.HG08.finSnocEquivLocal` |
| L9834 | `theorem` | `DPTheory.HG08.integral_adaptivePi_step` |
| L9878 | `theorem` | `DPTheory.HG08.measurable_batchClippedGrad_ftrlQueryRule` |
| L9899 | `theorem` | `DPTheory.HG08.measurable_batchClippedGrad_ftrlQueryRule_fixed` |
| L9946 | `theorem` | `DPTheory.HG08.ftrlERMMechanism_probApproxDP` |
| L9991 | `def` | `DPTheory.HG08.blockFTRLStepKernel` |
| L10010 | `theorem` | `DPTheory.HG08.blockFTRLStepKernel_isMarkovKernel` |
| L10022 | `theorem` | `DPTheory.HG08.integral_blockFTRLTranscript_step` |
| L10062 | `theorem` | `DPTheory.HG08.integral_blockFTRLTranscript_step_le` |
| L10101 | `theorem` | `DPTheory.HG08.ftrlPhaseTranscript_second_moment_eq5` |
| L10709 | `theorem` | `DPTheory.HG08.abs_sub_le_lpNorm_of_subgrad` |
| L10736 | `theorem` | `DPTheory.HG08.convexOn_lpBall_of_subgrad` |
| L10769 | `theorem` | `DPTheory.HG08.convex_finset_avg_lpBall` |
| L10807 | `theorem` | `DPTheory.HG08.continuousOn_of_subgrad_bdd` |
| L10830 | `theorem` | `DPTheory.HG08.convex_liftedPenalty_finset` |
| L10965 | `theorem` | `DPTheory.HG08.dualBlockNormSq_sub_le` |
| L10997 | `theorem` | `DPTheory.HG08.dualBlockNormSq_weightedAvg_le` |
| L11039 | `theorem` | `DPTheory.HG08.blockFTRLTranscript_noise_ip_zero` |
| L11196 | `theorem` | `DPTheory.HG08.ftrlPhaseTranscript_noise_ip_zero` |
| L11223 | `theorem` | `DPTheory.HG08.ftrlRelease_mem_of_pos` |
| L11261 | `theorem` | `DPTheory.HG08.ftrlPhaseMechanism_excess_eq6` |
| L11835 | `theorem` | `DPTheory.HG08.ftrlPhaseMechanism_proximity_eq6` |
| L11967 | `theorem` | `DPTheory.HG08.ftrlPhaseMechanism_excess_and_proximity_eq6` |
| L12010 | `theorem` | `DPTheory.HG08.zeroVectorMechanism_privacy_and_risk` |
| L12050 | `theorem` | `DPTheory.HG08.ftrlERMMechanism_privacy_and_risk` |
| L12316 | `theorem` | `DPTheory.HG08.blockFTRLStepKernelJoint_isMarkov` |
| L12340 | `theorem` | `DPTheory.HG08.ftrlPhaseTranscriptKernelJoint_isMarkov` |
| L12358 | `theorem` | `DPTheory.HG08.ftrlPhaseTranscriptKernelJoint_eq` |
| L12401 | `theorem` | `DPTheory.HG08.ftrlPhaseMechanismKernel_isMarkov` |
| L12416 | `theorem` | `DPTheory.HG08.ftrlPhaseMechanismKernel_eq` |
| L12483 | `theorem` | `DPTheory.HG08.ftrlPhaseKernel_isMarkov` |
| L12499 | `theorem` | `DPTheory.HG08.ftrlPhaseKernel_apply_of_pos` |
| L12541 | `theorem` | `DPTheory.HG08.localizedFTRLMechanism_probApproxDP` |
| L12712 | `theorem` | `DPTheory.HG08.liftedPenalty_midpoint_head_tail` |
| L12830 | `def` | `DPTheory.HG08.ermPhaseObj` |
| L12836 | `theorem` | `DPTheory.HG08.continuousOn_ermPhaseObj` |
| L12871 | `theorem` | `DPTheory.HG08.exists_ermMinimizer` |
| L12886 | `def` | `DPTheory.HG08.ermMinimizer` |
| L12896 | `theorem` | `DPTheory.HG08.ermMinimizer_spec` |
| L12912 | `theorem` | `DPTheory.HG08.ermPhaseObj_quadratic_growth` |
| L13000 | `theorem` | `DPTheory.HG08.ermMinimizer_measurable_joint` |
| L13160 | `theorem` | `DPTheory.HG08.ermMinimizer_neighbor_stability_eq7` |
| L13502 | `theorem` | `DPTheory.HG08.integral_rpow_le_rpow_integral` |
| L13555 | `theorem` | `DPTheory.HG08.popRisk_lipschitz` |
| L13584 | `theorem` | `DPTheory.HG08.popRisk_bound` |
| L13610 | `theorem` | `DPTheory.HG08.popRisk_measurable` |
| L13619 | `theorem` | `DPTheory.HG08.sco_single_phase_erm_step` |
| L13797 | `theorem` | `DPTheory.HG08.sco_phase_penalty_expectation_bound` |
| L14029 | `theorem` | `DPTheory.HG08.sco_final_release_error` |
| L14281 | `def` | `DPTheory.HG08.dyadicPrefixSlice` |
| L14286 | `def` | `DPTheory.HG08.dyadicBatchFromPrefix` |
| L14298 | `theorem` | `DPTheory.HG08.dyadicBatchFromPrefix_eq` |
| L14301 | `theorem` | `DPTheory.HG08.measurePreserving_dyadicPrefix_batch` |
| L14431 | `theorem` | `DPTheory.HG08.ftrlPhaseTranscriptKernelS_isMarkov` |
| L14453 | `theorem` | `DPTheory.HG08.ftrlPhaseTranscriptKernelS_eq` |
| L14498 | `theorem` | `DPTheory.HG08.ftrlPhaseMechanismKernelS_isMarkov` |
| L14522 | `theorem` | `DPTheory.HG08.ftrlPhaseMechanismKernelS_eq` |
| L14578 | `def` | `DPTheory.HG08.localizedFTRLPrefixKernel` |
| L14613 | `theorem` | `DPTheory.HG08.localizedFTRLPrefixKernel_isMarkov` |
| L14647 | `theorem` | `DPTheory.HG08.localizedFTRLPrefixKernel_eq` |
| L14766 | `def` | `DPTheory.HG08.prevCenterOf` |
| L15073 | `theorem` | `DPTheory.HG08.localizedFTRLMechanism_privacy_and_risk` |
| L15584 | `theorem` | `DPTheory.HG08.vector_erm_ftrl_or_zero_privacy_and_risk` |
| L15653 | `theorem` | `DPTheory.HG08.vector_sco_ftrl_or_zero_privacy_and_risk` |
| L15750 | `def` | `DPTheory.HG08.H0Param` |
| L15768 | `def` | `DPTheory.HG08.supportParam` |
| L15776 | `def` | `DPTheory.HG08.gamma0Param` |
| L15782 | `def` | `DPTheory.HG08.ermRepeatParam` |
| L15786 | `def` | `DPTheory.HG08.gammaERMParam` |
| L15790 | `theorem` | `DPTheory.HG08.HMinus_ge_one` |
| L15804 | `theorem` | `DPTheory.HG08.H0Param_bounds` |
| L15822 | `theorem` | `DPTheory.HG08.param_checks_eq9` |
| L16112 | `theorem` | `DPTheory.HG08.fingerprinting_rate_eq10_all_regimes` |
| L16484 | `theorem` | `DPTheory.HG08.linLoss_subgrad` |
| L16494 | `theorem` | `DPTheory.HG08.linLoss_measurable` |
| L16503 | `theorem` | `DPTheory.HG08.unifIcc_isProbability` |
| L16515 | `theorem` | `DPTheory.HG08.unifCube_isProbability` |
| L16518 | `theorem` | `DPTheory.HG08.integral_unifIcc_eq` |
| L16526 | `theorem` | `DPTheory.HG08.unifIcc_ae_mem` |
| L16532 | `theorem` | `DPTheory.HG08.unifCube_ae_mem` |
| L16540 | `theorem` | `DPTheory.HG08.integral_unifIcc_sq` |
| L16550 | `theorem` | `DPTheory.HG08.hoeffding_rademacher_mgf` |
| L16664 | `theorem` | `DPTheory.HG08.sparseMask_nonempty` |
| L16668 | `theorem` | `DPTheory.HG08.sparseMask_inclusion_count` |
| L16724 | `theorem` | `DPTheory.HG08.protoRec_lpNorm_q_le` |
| L16740 | `def` | `DPTheory.HG08.protoSignWeight` |
| L16744 | `theorem` | `DPTheory.HG08.protoSignWeight_nonneg` |
| L16751 | `theorem` | `DPTheory.HG08.sum_protoSignWeight` |
| L16759 | `def` | `DPTheory.HG08.allProtoSignWeight` |
| L16763 | `theorem` | `DPTheory.HG08.allProtoSignWeight_nonneg` |
| L16768 | `theorem` | `DPTheory.HG08.sum_allProtoSignWeight` |
| L16774 | `def` | `DPTheory.HG08.fpClippedVec` |
| L16778 | `theorem` | `DPTheory.HG08.fpClippedVec_measurable` |
| L16792 | `theorem` | `DPTheory.HG08.fpClippedVec_l2_le` |
| L16798 | `theorem` | `DPTheory.HG08.fpClippedVec_entry_le` |
| L16804 | `def` | `DPTheory.HG08.fpScore` |
| L16809 | `theorem` | `DPTheory.HG08.fpScore_measurable` |
| L16821 | `theorem` | `DPTheory.HG08.fpScore_abs_le` |
| L16902 | `theorem` | `DPTheory.HG08.fp_joint_score_transfer_eq13` |
| L17417 | `theorem` | `DPTheory.HG08.fp_identity_eq12_unifCube` |
| L17744 | `def` | `DPTheory.HG08.empMean` |
| L17749 | `theorem` | `DPTheory.HG08.empMean_mse_bound` |
| L18022 | `theorem` | `DPTheory.HG08.fp_low_excess_to_eq11` |
| L18355 | `def` | `DPTheory.HG08.ermDataset` |
| L18363 | `theorem` | `DPTheory.HG08.ermDataset_valid` |
| L18370 | `theorem` | `DPTheory.HG08.ermDataset_dep` |
| L18381 | `theorem` | `DPTheory.HG08.ermDataset_hammingDist_le` |
| L18426 | `theorem` | `DPTheory.HG08.ermDataset_empLoss_eq` |
| L18898 | `theorem` | `DPTheory.HG08.scoDist_isProb` |
| L18911 | `theorem` | `DPTheory.HG08.scoDist_ae_valid` |
| L18933 | `theorem` | `DPTheory.HG08.scoDist_popLoss_eq` |
| L18981 | `def` | `DPTheory.HG08.scoIdxWeight` |
| L18985 | `def` | `DPTheory.HG08.scoMapIdx` |
| L18990 | `theorem` | `DPTheory.HG08.scoIdxWeight_nonneg` |
| L18998 | `theorem` | `DPTheory.HG08.sum_scoIdxWeight` |
| L19008 | `theorem` | `DPTheory.HG08.scoDist_pi_eq` |
| L19049 | `theorem` | `DPTheory.HG08.scoDist_pi_integral_eq` |
| L19061 | `theorem` | `DPTheory.HG08.scoIdx_multiplicity_moments` |
| L19787 | `def` | `DPTheory.HG08.stdBasisVec` |
| L19791 | `theorem` | `DPTheory.HG08.lpNorm_stdBasisVec` |
| L19799 | `theorem` | `DPTheory.HG08.vecIP_stdBasisVec_left` |
| L19807 | `theorem` | `DPTheory.HG08.small_case_minimaxPrivRate_le` |
| L20319 | `theorem` | `DPTheory.HG08.nonprivate_lecam_sco_lower_bound` |
| L21074 | `theorem` | `DPTheory.HG08.matIP_eq_trace_mul_transpose` |
| L21079 | `theorem` | `DPTheory.HG08.matIP_add_left` |
| L21084 | `theorem` | `DPTheory.HG08.matIP_sub_right` |
| L21089 | `theorem` | `DPTheory.HG08.matIP_comm` |
| L21094 | `theorem` | `DPTheory.HG08.schattenNorm_nonneg` |
| L21098 | `theorem` | `DPTheory.HG08.schattenNorm_eq_rpow` |
| L21104 | `theorem` | `DPTheory.HG08.schattenNorm_rpow` |
| L21110 | `theorem` | `DPTheory.HG08.schattenInfNorm_nonneg` |
| L21114 | `theorem` | `DPTheory.HG08.singularVal_le_schattenInfNorm` |
| L21119 | `theorem` | `DPTheory.HG08.sparseRows_singularVal_card_le` |
| L21250 | `theorem` | `DPTheory.HG08.sparseRows_schattenNorm_q_le` |
| L21306 | `theorem` | `DPTheory.HG08.hermitian_eigenvalues_multiset_eq_of_conj_diagonal` |
| L21348 | `theorem` | `DPTheory.HG08.singularVal_multiset_eq_of_gram_conj` |
| L21363 | `theorem` | `DPTheory.HG08.sum_singularVal_eq_of_gram_conj` |
| L21375 | `theorem` | `DPTheory.HG08.schattenInfNorm_le_of_gram_conj` |
| L21393 | `theorem` | `DPTheory.HG08.schattenNorm_one_sub_spectralClip_le` |
| L21464 | `theorem` | `DPTheory.HG08.matrixSpectralLift_perBlock_schatten_bounds` |
| L21662 | `theorem` | `DPTheory.HG08.matrixThinSVD_V_mul_transpose` |
| L21690 | `theorem` | `DPTheory.HG08.matrix_thinSVD_eq` |
| L21732 | `theorem` | `DPTheory.HG08.abs_matIP_le_doublySubstochastic` |
| L21879 | `theorem` | `DPTheory.HG08.abs_matIP_le_schattenNorm_mul` |
| L21959 | `theorem` | `DPTheory.HG08.abs_matIP_le_nuclear_mul_op` |
| L21983 | `theorem` | `DPTheory.HG08.schattenNorm_add_le` |
| L22088 | `theorem` | `DPTheory.HG08.schattenNorm_smul` |
| L22110 | `theorem` | `DPTheory.HG08.schattenInfNorm_smul` |
| L22144 | `theorem` | `DPTheory.HG08.schattenInfNorm_add_le` |
| L22246 | `theorem` | `DPTheory.HG08.matrixLiftedFeasibleSet_convex` |
| L22293 | `theorem` | `DPTheory.HG08.matrixSpectralLift_mem_feasibleSet` |
| L22317 | `theorem` | `DPTheory.HG08.matrix_clipping_bias_eq4` |
| L22479 | `theorem` | `DPTheory.HG08.frobNormSq_matrixBatchClippedGrad_sub_le` |
| L22566 | `theorem` | `DPTheory.HG08.matrixBlockFTRLStepKernel_isMarkov` |
| L22826 | `theorem` | `DPTheory.HG08.matrix_rate_breakpoints_all` |
| L23463 | `theorem` | `DPTheory.HG08.volume_midpoint_compact_1d` |
| L23513 | `theorem` | `DPTheory.HG08.volume_midpoint_measurable_1d` |
| L23562 | `theorem` | `DPTheory.HG08.prekopa_leindler_1d` |
| L23746 | `theorem` | `DPTheory.HG08.prekopa_leindler_pi` |
| L23987 | `theorem` | `DPTheory.HG08.subWeibullGibbsEq8_of_midpoint_deficit` |
| L24238 | `theorem` | `DPTheory.HG08.lpNormPow_midpoint_deficit` |
| L24250 | `theorem` | `DPTheory.HG08.lpNormPow_midpoint_le` |
| L24266 | `theorem` | `DPTheory.HG08.gibbsLinearBranch_erm_and_sco` |
| L24844 | `theorem` | `DPTheory.HG08.lip_and_convex_of_subgrad` |
| L24896 | `theorem` | `DPTheory.HG08.statRate_eq_Rl_pow` |
| L25773 | `def` | `DPTheory.HG08.instMeasurableSpaceMatrix` |
| L25777 | `theorem` | `DPTheory.HG08.instBorelSpaceMatrix` |
| L25781 | `theorem` | `DPTheory.HG08.instSecondCountableTopologyMatrix` |
| L25785 | `theorem` | `DPTheory.HG08.instMeasurableSingletonClassMatrix` |
| L25789 | `theorem` | `DPTheory.HG08.pi_map_coord_eq` |
| L25806 | `def` | `DPTheory.HG08.matToVec` |
| L25814 | `theorem` | `DPTheory.HG08.vecToMat_matToVec` |
| L25817 | `theorem` | `DPTheory.HG08.matToVec_vecToMat` |
| L25820 | `theorem` | `DPTheory.HG08.matToVec_add` |
| L25824 | `theorem` | `DPTheory.HG08.matToVec_sub` |
| L25828 | `theorem` | `DPTheory.HG08.matToVec_smul` |
| L25832 | `theorem` | `DPTheory.HG08.matToVec_zero` |
| L25835 | `theorem` | `DPTheory.HG08.vecToMat_zero` |
| L25838 | `theorem` | `DPTheory.HG08.vecToMat_add` |
| L25842 | `theorem` | `DPTheory.HG08.vecToMat_sub` |
| L25846 | `theorem` | `DPTheory.HG08.vecToMat_smul` |
| L25850 | `theorem` | `DPTheory.HG08.matIP_eq_vecIP` |
| L25856 | `theorem` | `DPTheory.HG08.frobNormSq_eq_lpNormPow_two` |
| L25863 | `theorem` | `DPTheory.HG08.schattenNorm_two_eq_sqrt_frob` |
| L25871 | `theorem` | `DPTheory.HG08.continuous_matToVec` |
| L25876 | `theorem` | `DPTheory.HG08.continuous_vecToMat` |
| L25881 | `theorem` | `DPTheory.HG08.continuous_frobNormSq` |
| L25886 | `theorem` | `DPTheory.HG08.schattenNorm_le_const_mul_sqrt_frob` |
| L25902 | `theorem` | `DPTheory.HG08.schattenInfNorm_le_sqrt_frob` |
| L25907 | `theorem` | `DPTheory.HG08.schattenNorm_zero_mat` |
| L25913 | `theorem` | `DPTheory.HG08.continuous_schattenNorm` |
| L25952 | `theorem` | `DPTheory.HG08.continuous_schattenInfNorm` |
| L25985 | `theorem` | `DPTheory.HG08.packing_quarter_separated_le` |
| L26077 | `theorem` | `DPTheory.HG08.exists_quarter_net` |
| L26133 | `def` | `DPTheory.HG08.matBilin` |
| L26137 | `theorem` | `DPTheory.HG08.abs_matBilin_le_schattenInfNorm` |
| L26209 | `theorem` | `DPTheory.HG08.schattenInfNorm_le_of_bilinear` |
| L26283 | `theorem` | `DPTheory.HG08.schattenInfNorm_le_of_quarter_net` |
| L26324 | `theorem` | `DPTheory.HG08.cosh_le_exp_half_sq` |
| L26385 | `theorem` | `DPTheory.HG08.mgf_le_exp_half_sq_of_Icc` |
| L26428 | `theorem` | `DPTheory.HG08.mgf_gaussianReal_std` |
| L26434 | `theorem` | `DPTheory.HG08.lintegral_prod_pi_fin` |
| L26465 | `theorem` | `DPTheory.HG08.lintegral_exp_sum_pi_fin_le` |
| L26484 | `theorem` | `DPTheory.HG08.pi_fin_abs_linear_tail_le` |
| L26535 | `theorem` | `DPTheory.HG08.lintegral_sq_le_of_subgauss_tail` |
| L26590 | `theorem` | `DPTheory.HG08.prob_schattenInfNorm_gt_le_of_mgf` |
| L26648 | `theorem` | `DPTheory.HG08.matrix_gaussian_schatten_sq_le` |
| L26758 | `theorem` | `DPTheory.HG08.unifCube_schattenInfNorm_tail` |
| L26811 | `theorem` | `DPTheory.HG08.isProbabilityMeasure_map_measurable` |
| L26817 | `theorem` | `DPTheory.HG08.probApproxDP_map` |
| L26832 | `theorem` | `DPTheory.HG08.matLinLoss_measurable` |
| L26845 | `def` | `DPTheory.HG08.matSgnVal` |
| L26848 | `theorem` | `DPTheory.HG08.matSgnVal_sq` |
| L26850 | `theorem` | `DPTheory.HG08.sum_matSgnVal_bool` |
| L26852 | `def` | `DPTheory.HG08.diagMat` |
| L26856 | `def` | `DPTheory.HG08.matDiag` |
| L26860 | `theorem` | `DPTheory.HG08.continuous_diagMat` |
| L26867 | `theorem` | `DPTheory.HG08.continuous_matDiag` |
| L26872 | `theorem` | `DPTheory.HG08.matIP_diagMat_left` |
| L26884 | `theorem` | `DPTheory.HG08.matDiag_diagMat` |
| L26888 | `theorem` | `DPTheory.HG08.schattenNorm_diagMat` |
| L26922 | `theorem` | `DPTheory.HG08.schattenNorm_signFlip_eq` |
| L26967 | `theorem` | `DPTheory.HG08.schattenNorm_sum_le` |
| L26976 | `theorem` | `DPTheory.HG08.avg_signFlip_eq_diagMat` |
| L27033 | `theorem` | `DPTheory.HG08.lpNorm_matDiag_le_schattenNorm` |
| L27061 | `theorem` | `DPTheory.HG08.measurableEmbedding_of_continuous_retract` |
| L27076 | `theorem` | `DPTheory.HG08.matrix_nonprivate_lecam_sco_lower_bound` |
| L27165 | `theorem` | `DPTheory.HG08.minimaxPrivRate_matrix_le_vector` |
| L27189 | `def` | `DPTheory.HG08.embedMat1` |
| L27193 | `def` | `DPTheory.HG08.projMat1` |
| L27197 | `theorem` | `DPTheory.HG08.projMat1_embedMat1` |
| L27204 | `theorem` | `DPTheory.HG08.continuous_embedMat1` |
| L27207 | `theorem` | `DPTheory.HG08.continuous_projMat1` |
| L27210 | `theorem` | `DPTheory.HG08.schattenNorm_embedMat1` |
| L27217 | `theorem` | `DPTheory.HG08.lpNorm_projMat1_le_schattenNorm` |
| L27230 | `theorem` | `DPTheory.HG08.matIP_embedMat1_left` |
| L27241 | `theorem` | `DPTheory.HG08.minimaxPrivRate_one_eq` |
| L27476 | `theorem` | `DPTheory.HG08.matProtoRec_schattenNorm_q_le` |
| L27496 | `theorem` | `DPTheory.HG08.matProtoRec_dep` |
| L27511 | `def` | `DPTheory.HG08.matEmpMean` |
| L27516 | `theorem` | `DPTheory.HG08.sum_allProtoSignWeight_col_marginal` |
| L27594 | `theorem` | `DPTheory.HG08.matEmpMean_mse_bound` |
| L27648 | `def` | `DPTheory.HG08.matComparator` |
| L27655 | `theorem` | `DPTheory.HG08.matComparator_schattenNorm_p_le` |
| L27685 | `def` | `DPTheory.HG08.matClippedFlatten` |
| L27690 | `theorem` | `DPTheory.HG08.matClippedFlatten_measurable` |
| L27695 | `theorem` | `DPTheory.HG08.lpNorm_two_matClippedFlatten_le_one` |
| L27718 | `theorem` | `DPTheory.HG08.fpClippedVec_matClippedFlatten_eq` |
| L27740 | `theorem` | `DPTheory.HG08.mat_fp_low_excess_to_eq11` |
| L28251 | `def` | `DPTheory.HG08.matErmDataset` |
| L28260 | `theorem` | `DPTheory.HG08.matErmDataset_valid` |
| L28268 | `theorem` | `DPTheory.HG08.matErmDataset_dep` |
| L28278 | `theorem` | `DPTheory.HG08.matErmDataset_hammingDist_le` |
| L28324 | `theorem` | `DPTheory.HG08.matErmDataset_empLoss_eq` |
| L28858 | `theorem` | `DPTheory.HG08.matScoDist_isProb` |
| L28869 | `theorem` | `DPTheory.HG08.matScoDist_ae_valid` |
| L28887 | `theorem` | `DPTheory.HG08.matScoDist_popLoss_eq` |
| L28951 | `def` | `DPTheory.HG08.matScoMapIdx` |
| L28959 | `theorem` | `DPTheory.HG08.matScoDist_pi_eq` |
| L29002 | `theorem` | `DPTheory.HG08.matScoDist_pi_integral_eq` |
| L29754 | `def` | `DPTheory.HG08.psdTracePow` |
| L29759 | `theorem` | `DPTheory.HG08.sum_diag_conj_rpow_le_psdTracePow` |
| L29813 | `theorem` | `DPTheory.HG08.psdTracePow_midpoint_le` |
| L29871 | `theorem` | `DPTheory.HG08.psdTracePow_eq_of_charpoly_eq` |
| L29918 | `theorem` | `DPTheory.HG08.posSemidef_entry_eq_zero_of_diag_zero` |
| L29945 | `theorem` | `DPTheory.HG08.psdTracePow_add_ge` |
| L30263 | `theorem` | `DPTheory.HG08.clarkson_midpoint_matrix` |
| L30303 | `theorem` | `DPTheory.HG08.exists_schatten_dual_achiever` |
| L30410 | `theorem` | `DPTheory.HG08.wordCount_cons_false` |
| L30422 | `theorem` | `DPTheory.HG08.wordCount_cons_true` |
| L30434 | `theorem` | `DPTheory.HG08.card_wordCount_eq` |
| L30483 | `theorem` | `DPTheory.HG08.pow_add_smul_eq_sum_words` |
| L30511 | `theorem` | `DPTheory.HG08.trace_pow_add_smul` |
| L30517 | `theorem` | `DPTheory.HG08.matWordProd_of_wordCount_two` |
| L30579 | `theorem` | `DPTheory.HG08.trace_pow_eq_sum_eig_pow` |
| L30615 | `theorem` | `DPTheory.HG08.trace_word_two_le` |
| L30854 | `theorem` | `DPTheory.HG08.sym_mat_half_schatten_sq_midpoint_smooth` |
| L31125 | `def` | `DPTheory.HG08.matDilate` |
| L31129 | `theorem` | `DPTheory.HG08.matDilate_isHermitian` |
| L31137 | `theorem` | `DPTheory.HG08.matDilate_add` |
| L31143 | `theorem` | `DPTheory.HG08.matDilate_sub` |
| L31149 | `theorem` | `DPTheory.HG08.fromBlocks_diag_pow` |
| L31156 | `theorem` | `DPTheory.HG08.mul_transpose_pow_comm_right` |
| L31163 | `theorem` | `DPTheory.HG08.trace_gram_right_pow_eq_left` |
| L31171 | `theorem` | `DPTheory.HG08.trace_matDilate_pow_two_mul` |
| L31187 | `theorem` | `DPTheory.HG08.half_schattenNorm_sq_midpoint_smooth` |
| L31225 | `theorem` | `DPTheory.HG08.fenchel_midpoint_strongConvex_of_smooth` |
| L31284 | `theorem` | `DPTheory.HG08.half_schattenNorm_sq_midpoint_strongConvex` |
| L31326 | `theorem` | `DPTheory.HG08.schattenNorm_le_dim_rpow_mul` |
| L31331 | `theorem` | `DPTheory.HG08.schattenNorm_le_of_le` |
| L31336 | `theorem` | `DPTheory.HG08.schattenNorm_neg_mat` |
| L31341 | `theorem` | `DPTheory.HG08.schattenNorm_sub_le` |
| L31346 | `theorem` | `DPTheory.HG08.schattenNormPow_nonneg` |
| L31350 | `theorem` | `DPTheory.HG08.fp2_continuousOn_finset_sum` |
| L31362 | `theorem` | `DPTheory.HG08.schattenInfNorm_le_schattenNorm` |
| L31367 | `theorem` | `DPTheory.HG08.abs_entry_le_schattenInfNorm` |
| L31410 | `theorem` | `DPTheory.HG08.matUnitBall_convex` |
| L31424 | `theorem` | `DPTheory.HG08.matUnitBallVec_convex` |
| L31431 | `theorem` | `DPTheory.HG08.matUnitBall_zero_mem` |
| L31436 | `theorem` | `DPTheory.HG08.matUnitBallVec_zero_mem` |
| L31441 | `theorem` | `DPTheory.HG08.matUnitBall_isClosed` |
| L31445 | `theorem` | `DPTheory.HG08.matUnitBallVec_isClosed` |
| L31449 | `theorem` | `DPTheory.HG08.matUnitBallVec_subset_cube` |
| L31461 | `theorem` | `DPTheory.HG08.matUnitBallVec_isCompact` |
| L31466 | `theorem` | `DPTheory.HG08.matBallMeasure_isFiniteMeasure` |
| L31478 | `theorem` | `DPTheory.HG08.matBallMeasure_univ_ne_zero` |
| L31515 | `theorem` | `DPTheory.HG08.gibbsMeasure_matBall_ae_mem` |
| L31527 | `theorem` | `DPTheory.HG08.gibbsPartition_matBall_contraction` |
| L31642 | `theorem` | `DPTheory.HG08.gibbsMeasure_matBall_excess_le` |
| L31736 | `theorem` | `DPTheory.HG08.matSubWeibullGibbsEq8_of_midpoint_deficit` |
| L31953 | `theorem` | `DPTheory.HG08.schattenNormPow_midpoint_deficit` |
| L31967 | `theorem` | `DPTheory.HG08.schattenNormPow_midpoint_le` |
| L31985 | `theorem` | `DPTheory.HG08.matGibbs_renyiDiv_of_subWeibull_eq8` |
| L32268 | `theorem` | `DPTheory.HG08.matGibbs_neighbor_lip_stability_of_subWeibull_eq8` |
| L32458 | `theorem` | `DPTheory.HG08.matGibbsLinearBranch_erm_and_sco` |
| L33459 | `theorem` | `DPTheory.HG08.schattenNorm_one_sub_spectralClip_eq` |
| L33517 | `theorem` | `DPTheory.HG08.frobNormSq_spectralClip_sub_le` |
| L33611 | `theorem` | `DPTheory.HG08.continuous_spectralClip` |
| L33666 | `def` | `DPTheory.HG08.matBlockNorm` |
| L33670 | `def` | `DPTheory.HG08.matDualBlockNormSq` |
| L33677 | `def` | `DPTheory.HG08.matDualBlockNorm` |
| L33693 | `theorem` | `DPTheory.HG08.continuous_matUnflattenBlock` |
| L33698 | `theorem` | `DPTheory.HG08.continuous_matBlockSum` |
| L33706 | `theorem` | `DPTheory.HG08.continuous_matBlockTailSum` |
| L33718 | `theorem` | `DPTheory.HG08.continuous_matLiftedIP` |
| L33730 | `theorem` | `DPTheory.HG08.continuous_matBlockNormSq` |
| L33744 | `theorem` | `DPTheory.HG08.continuous_matLiftedPenalty_joint` |
| L33761 | `theorem` | `DPTheory.HG08.continuous_matLiftedPenalty_left` |
| L33771 | `theorem` | `DPTheory.HG08.continuous_matLiftedPenalty_right` |
| L33781 | `theorem` | `DPTheory.HG08.matBlockNormSq_nonneg` |
| L33788 | `theorem` | `DPTheory.HG08.matBlockNorm_nonneg` |
| L33791 | `theorem` | `DPTheory.HG08.matLiftedFeasibleSet_zero_mem` |
| L33810 | `theorem` | `DPTheory.HG08.matLiftedFeasibleSet_isClosed` |
| L33838 | `theorem` | `DPTheory.HG08.matLiftedFeasibleSet_isCompact` |
| L33850 | `theorem` | `DPTheory.HG08.matBlockNormSq_le_nine_on_K` |
| L33873 | `theorem` | `DPTheory.HG08.abs_matLiftedIP_le_matDualBlockNorm_mul` |
| L33916 | `theorem` | `DPTheory.HG08.matLifted_tail_interp_eq3` |
| L34091 | `theorem` | `DPTheory.HG08.matLiftedPenalty_midpoint_growth` |
| L34198 | `theorem` | `DPTheory.HG08.matLiftedPenalty_midpoint_head_tail` |
| L34297 | `theorem` | `DPTheory.HG08.convex_matLiftedPenalty_finset` |
| L34381 | `theorem` | `DPTheory.HG08.matDualBlockNormSq_sub_le` |
| L34408 | `theorem` | `DPTheory.HG08.matDualBlockNormSq_weightedAvg_le` |
| L34443 | `theorem` | `DPTheory.HG08.exists_matFTRLMinimizer` |
| L34465 | `theorem` | `DPTheory.HG08.matFTRLMinimizer_spec` |
| L34474 | `theorem` | `DPTheory.HG08.matBlockNormSq_eq_zero_iff` |
| L34506 | `theorem` | `DPTheory.HG08.matFTRLMinimizer_unique` |
| L34542 | `theorem` | `DPTheory.HG08.continuous_matFTRLMinimizer` |
| L34583 | `theorem` | `DPTheory.HG08.continuous_matFTRLWeightedAvgGrad` |
| L34607 | `theorem` | `DPTheory.HG08.continuous_matFTRLIterate_joint` |
| L34623 | `theorem` | `DPTheory.HG08.continuous_matFTRLIterate_fixed` |
| L34651 | `theorem` | `DPTheory.HG08.continuous_matFTRLRelease_joint` |
| L34676 | `theorem` | `DPTheory.HG08.continuous_matFTRLRelease_fixed` |
| L34688 | `theorem` | `DPTheory.HG08.matFTRLRelease_mem_of_pos` |
| L34710 | `theorem` | `DPTheory.HG08.matFTRL_weighted_regret_bound` |
| L34906 | `theorem` | `DPTheory.HG08.measurable_matrixBatchClippedGrad_ftrlQueryRule_fixed` |
| L34952 | `theorem` | `DPTheory.HG08.integral_matrixBlockFTRLTranscript_step` |
| L34991 | `theorem` | `DPTheory.HG08.integral_matrixBlockFTRLTranscript_step_le` |
| L35032 | `theorem` | `DPTheory.HG08.matFTRLPhaseTranscript_second_moment_eq5` |
| L35525 | `theorem` | `DPTheory.HG08.abs_sub_le_schattenNorm_of_subgrad` |
| L35554 | `theorem` | `DPTheory.HG08.convexOn_matBall_of_subgrad` |
| L35588 | `theorem` | `DPTheory.HG08.convex_finset_avg_matBall` |
| L35629 | `theorem` | `DPTheory.HG08.continuousOn_matBall_of_subgrad_bdd` |
| L35656 | `theorem` | `DPTheory.HG08.matPreTruncation_linearization_bound` |
| L35696 | `theorem` | `DPTheory.HG08.matBlockFTRLTranscript_noise_ip_zero` |
| L35874 | `theorem` | `DPTheory.HG08.matFTRLPhaseTranscript_noise_ip_zero` |
| L35897 | `theorem` | `DPTheory.HG08.matFTRLPhaseMechanism_excess_eq6` |
| L36401 | `theorem` | `DPTheory.HG08.matFTRLPhaseMechanism_proximity_eq6` |
| L36536 | `theorem` | `DPTheory.HG08.matFTRLERMMechanism_probApproxDP` |
| L36572 | `theorem` | `DPTheory.HG08.matFTRLERMMechanism_privacy_and_risk` |
| L36819 | `theorem` | `DPTheory.HG08.matBlockFTRLStepKernelJoint_isMarkov` |
| L36844 | `theorem` | `DPTheory.HG08.matFTRLPhaseTranscriptKernelJoint_isMarkov` |
| L36863 | `theorem` | `DPTheory.HG08.matFTRLPhaseTranscriptKernelJoint_eq` |
| L36904 | `theorem` | `DPTheory.HG08.matFTRLPhaseMechanismKernel_isMarkov` |
| L36921 | `theorem` | `DPTheory.HG08.matFTRLPhaseMechanismKernel_eq` |
| L36985 | `theorem` | `DPTheory.HG08.matFTRLPhaseKernel_isMarkov` |
| L37001 | `theorem` | `DPTheory.HG08.matFTRLPhaseKernel_apply_of_pos` |
| L37041 | `theorem` | `DPTheory.HG08.matLocalizedFTRLMechanism_probApproxDP` |
| L37189 | `def` | `DPTheory.HG08.matErmPhaseObj` |
| L37195 | `theorem` | `DPTheory.HG08.continuousOn_matErmPhaseObj` |
| L37216 | `theorem` | `DPTheory.HG08.exists_matErmMinimizer` |
| L37232 | `def` | `DPTheory.HG08.matErmMinimizer` |
| L37243 | `theorem` | `DPTheory.HG08.matErmMinimizer_spec` |
| L37259 | `theorem` | `DPTheory.HG08.matErmPhaseObj_quadratic_growth` |
| L37356 | `theorem` | `DPTheory.HG08.matErmMinimizer_measurable_joint` |
| L37511 | `theorem` | `DPTheory.HG08.matErmMinimizer_neighbor_stability_eq7` |
| L37816 | `theorem` | `DPTheory.HG08.matPopLoss_lipschitz` |
| L37845 | `theorem` | `DPTheory.HG08.matPopLoss_bound` |
| L37871 | `theorem` | `DPTheory.HG08.matPopLoss_measurable` |
| L37880 | `theorem` | `DPTheory.HG08.matSco_single_phase_erm_step` |
| L38060 | `theorem` | `DPTheory.HG08.matSco_phase_penalty_expectation_bound` |
| L38233 | `theorem` | `DPTheory.HG08.matSco_final_release_error` |
| L38554 | `theorem` | `DPTheory.HG08.matFTRLPhaseTranscriptKernelS_isMarkov` |
| L38571 | `theorem` | `DPTheory.HG08.matFTRLPhaseTranscriptKernelS_eq` |
| L38609 | `theorem` | `DPTheory.HG08.matFTRLPhaseMechanismKernelS_isMarkov` |
| L38633 | `theorem` | `DPTheory.HG08.matFTRLPhaseMechanismKernelS_eq` |
| L38683 | `def` | `DPTheory.HG08.matLocalizedFTRLPrefixKernel` |
| L38718 | `theorem` | `DPTheory.HG08.matLocalizedFTRLPrefixKernel_isMarkov` |
| L38741 | `theorem` | `DPTheory.HG08.matLocalizedFTRLPrefixKernel_eq` |
| L38787 | `def` | `DPTheory.HG08.matPrevCenterOf` |
| L39120 | `theorem` | `DPTheory.HG08.matLocalizedFTRLMechanism_privacy_and_risk` |
