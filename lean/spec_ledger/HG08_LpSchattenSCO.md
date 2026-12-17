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
| Headline Transitive Local Defs Included | 192 / 192 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 10 |
| Negative-Control / Anti-Gaming Theorems | 3 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (195)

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

### `DPTheory.HG08.gradHalfLpSq` (`def`, L757)

```lean
def DPTheory.HG08.gradHalfLpSq :
{d : ℕ} → ℕ → (Fin d → ℝ) → Fin d → ℝ
:=
fun {d} v z => if z = 0 then 0 else DPTheory.HG08.lpNorm (↑v) z ^ (2 - ↑v) • fun j => z j ^ (v - 1)
```

### `DPTheory.HG08.dualMapLp` (`def`, L762)

```lean
def DPTheory.HG08.dualMapLp :
{d : ℕ} → ℕ → (Fin d → ℝ) → Fin d → ℝ
:=
fun {d} v x =>
  have r := DPTheory.HG08.dualExp ↑v;
  if x = 0 then 0
  else
    DPTheory.HG08.lpNorm r x ^ (2 - r) • fun j =>
      if 0 ≤ x j then |x j| ^ (r - 1) else -|x j| ^ (r - 1)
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

### `DPTheory.HG08.gaussianPiRatio` (`def`, L2576)

```lean
def DPTheory.HG08.gaussianPiRatio :
{k : ℕ} → (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → NNReal) → (Fin k → ℝ) → ENNReal
:=
fun {k} μ₁ μ₂ v x =>
  ∏ i,
    ProbabilityTheory.gaussianPDF (μ₁ i) (v i) (x i) /
      ProbabilityTheory.gaussianPDF (μ₂ i) (v i) (x i)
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

### `DPTheory.HG08.dualBlockNormSq` (`def`, L3646)

```lean
def DPTheory.HG08.dualBlockNormSq :
{d : ℕ} → (h p : ℝ) → DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p) → ℝ
:=
fun {d} h p g =>
  ∑ i,
    DPTheory.HG08.blockRadius h (↑d) p ↑i ^ 2 *
        DPTheory.HG08.lpNorm (↑(DPTheory.HG08.smoothV p)) (g i) ^ 2 /
      DPTheory.HG08.blockWeight h (↑d) p ↑i
```

### `DPTheory.HG08.dualBlockNorm` (`def`, L3655)

```lean
def DPTheory.HG08.dualBlockNorm :
{d : ℕ} → (h p : ℝ) → DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p) → ℝ
:=
fun {d} h p g => √(DPTheory.HG08.dualBlockNormSq h p g)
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

### `DPTheory.HG08.rademacherWeight` (`def`, L5068)

```lean
def DPTheory.HG08.rademacherWeight :
ℝ → Bool → ℝ
:=
fun z b => (1 + DPTheory.HG08.signVal b * z) / 2
```

### `DPTheory.HG08.rademacherProdWeight` (`def`, L5071)

```lean
def DPTheory.HG08.rademacherProdWeight :
{M : ℕ} → ℝ → (Fin M → Bool) → ℝ
:=
fun {M} z b => ∏ l, DPTheory.HG08.rademacherWeight z (b l)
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

### `DPTheory.HG08.flattenBlock` (`def`, L8994)

```lean
def DPTheory.HG08.flattenBlock :
{d : ℕ} →
  (h p : ℝ) →
    DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p) →
      Fin (DPTheory.HG08.flatBlockDim d h p) → ℝ
:=
fun {d} h p g idx =>
  have ic := finProdFinEquiv.symm idx;
  g ic.1 ic.2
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

### `DPTheory.HG08.finPrefix` (`def`, L9768)

```lean
def DPTheory.HG08.finPrefix :
{β : Type u_1} → {T t : ℕ} → t ≤ T → (Fin T → β) → Fin t → β
:=
fun {β} {T t} ht tr s => tr ⟨↑s, ⋯⟩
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

### `DPTheory.HG08.blockFTRLStepKernel` (`def`, L9991)

```lean
def DPTheory.HG08.blockFTRLStepKernel :
{Z : Type u_1} →
  {d N : ℕ} →
    (h p : ℝ) →
      ℝ →
        ℝ →
          ℕ →
            (j : ℕ) →
              (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ) →
                (queryRule :
                    (k : ℕ) → (Fin k → Fin (DPTheory.HG08.flatBlockDim d h p) → ℝ) → Fin d → ℝ) →
                  (∀ (S : Fin N → Z) (k : ℕ),
                      Measurable fun hist idx =>
                        have ic := finProdFinEquiv.symm idx;
                        DPTheory.HG08.batchClippedGrad h p j (↑ic.1) subgrad S (queryRule k hist)
                          ic.2) →
                    (k : ℕ) →
                      (Fin N → Z) →
                        ProbabilityTheory.Kernel
                          (Fin k → Fin (DPTheory.HG08.flatBlockDim d h p) → ℝ)
                          (Fin (DPTheory.HG08.flatBlockDim d h p) → ℝ)
:=
fun {Z} {d N} h p ε H T j subgrad queryRule hmeas k S =>
  DPTheory.HG08.gaussianPiKernel
    (fun hist idx =>
      have ic := finProdFinEquiv.symm idx;
      DPTheory.HG08.batchClippedGrad h p j (↑ic.1) subgrad S (queryRule k hist) ic.2)
    ⋯ (DPTheory.HG08.blockNoiseVarVec d h p ε H N T j)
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

### `DPTheory.HG08.ermPhaseObj` (`def`, L12830)

```lean
def DPTheory.HG08.ermPhaseObj :
{Z : Type u_1} →
  {d N : ℕ} →
    (h p : ℝ) →
      ℝ →
        ℕ →
          (Z → (Fin d → ℝ) → ℝ) →
            (Fin N → Z) →
              DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p) →
                DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p) → ℝ
:=
fun {Z} {d N} h p a j loss S c u =>
  DPTheory.HG08.empLoss loss S (DPTheory.HG08.blockSum u) + DPTheory.HG08.liftedPenalty h p a j c u
```

### `DPTheory.HG08.ermMinimizer` (`def`, L12886)

```lean
def DPTheory.HG08.ermMinimizer :
{Z : Type u_1} →
  {d N : ℕ} →
    (h p : ℝ) →
      ℝ →
        ℕ →
          (Z → (Fin d → ℝ) → ℝ) →
            (Fin N → Z) →
              DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p) →
                DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p)
:=
fun {Z} {d N} h p a j loss S c =>
  if hex :
      ∃ y ∈ DPTheory.HG08.LiftedFeasibleSet d h p,
        ∀ z ∈ DPTheory.HG08.LiftedFeasibleSet d h p,
          DPTheory.HG08.ermPhaseObj h p a j loss S c y ≤
            DPTheory.HG08.ermPhaseObj h p a j loss S c z then
    Classical.choose hex
  else 0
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

### `DPTheory.HG08.dyadicPrefixSlice` (`def`, L14281)

```lean
def DPTheory.HG08.dyadicPrefixSlice :
{Z : Type u_1} → {n : ℕ} → (k : ℕ) → (Fin n → Z) → Fin (DPTheory.HG08.dyadicBatchOffset n k) → Z
:=
fun {Z} {n} k S r => S ⟨↑r, ⋯⟩
```

### `DPTheory.HG08.dyadicBatchFromPrefix` (`def`, L14286)

```lean
def DPTheory.HG08.dyadicBatchFromPrefix :
{Z : Type u_1} →
  {n k : ℕ} →
    (j : ℕ) →
      j < k →
        (Fin (DPTheory.HG08.dyadicBatchOffset n k) → Z) →
          Fin (DPTheory.HG08.dyadicBatchSize n j) → Z
:=
fun {Z} {n k} j hj pre r => pre ⟨DPTheory.HG08.dyadicBatchOffset n j + ↑r, ⋯⟩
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

### `DPTheory.HG08.localizedFTRLPrefixKernel` (`def`, L14578)

```lean
def DPTheory.HG08.localizedFTRLPrefixKernel :
{Z : Type u_1} →
  [inst : MeasurableSpace Z] →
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
                        Measurable (Function.uncurry subgrad) →
                          (k : ℕ) →
                            ProbabilityTheory.Kernel (Fin (DPTheory.HG08.dyadicBatchOffset n k) → Z)
                              (Fin k →
                                DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p))
:=
fun {Z} [MeasurableSpace Z] {d n} {h p a} hh hd hp ha ε H T subgrad hsub_joint x =>
  Nat.brecOn x (DPTheory.HG08.localizedFTRLPrefixKernel._f hh hd hp ha ε H T subgrad hsub_joint)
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

### `DPTheory.HG08.H0Param` (`def`, L15750)

```lean
def DPTheory.HG08.H0Param :
ℝ → ℝ → ℝ → ℝ
:=
fun D n δ => min (DPTheory.HG08.HMinus D n δ) (D / 10 ^ 48)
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

### `DPTheory.HG08.supportParam` (`def`, L15768)

```lean
def DPTheory.HG08.supportParam :
ℕ → ℕ → ℕ → ℝ → ℝ → ℕ
:=
fun m b n E H₀ =>
  if n < DPTheory.HG08.protoCountRaw m b E H₀ then m else DPTheory.HG08.supportRaw m b E H₀
```

### `DPTheory.HG08.protoCountParam` (`def`, L15772)

```lean
def DPTheory.HG08.protoCountParam :
ℕ → ℕ → ℕ → ℝ → ℝ → ℕ
:=
fun m b n E H₀ =>
  if n < DPTheory.HG08.protoCountRaw m b E H₀ then n else DPTheory.HG08.protoCountRaw m b E H₀
```

### `DPTheory.HG08.gamma0Param` (`def`, L15776)

```lean
def DPTheory.HG08.gamma0Param :
ℕ → ℕ → ℕ → ℝ → ℝ → ℝ
:=
fun m b n E H₀ =>
  have D := ↑m * ↑b;
  have u := ↑(DPTheory.HG08.supportParam m b n E H₀) * ↑b;
  10 ^ (-22) * min 1 (D / E * √(H₀ / u))
```

### `DPTheory.HG08.ermRepeatParam` (`def`, L15782)

```lean
def DPTheory.HG08.ermRepeatParam :
ℕ → ℕ → ℕ → ℝ → ℝ → ℕ
:=
fun m b n E H₀ =>
  max 1 ⌊↑n * DPTheory.HG08.gamma0Param m b n E H₀ / ↑(DPTheory.HG08.protoCountParam m b n E H₀)⌋₊
```

### `DPTheory.HG08.gammaERMParam` (`def`, L15786)

```lean
def DPTheory.HG08.gammaERMParam :
ℕ → ℕ → ℕ → ℝ → ℝ → ℝ
:=
fun m b n E H₀ =>
  ↑(DPTheory.HG08.ermRepeatParam m b n E H₀) * ↑(DPTheory.HG08.protoCountParam m b n E H₀) / ↑n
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

### `DPTheory.HG08.protoSignWeight` (`def`, L16740)

```lean
def DPTheory.HG08.protoSignWeight :
{d : ℕ} → (Fin d → ℝ) → (Fin d → Bool) → ℝ
:=
fun {d} P b => ∏ j, DPTheory.HG08.rademacherWeight (P j) (b j)
```

### `DPTheory.HG08.allProtoSignWeight` (`def`, L16759)

```lean
def DPTheory.HG08.allProtoSignWeight :
{d M : ℕ} → (Fin d → ℝ) → (Fin M → Fin d → Bool) → ℝ
:=
fun {d M} P b => ∏ l, DPTheory.HG08.protoSignWeight P (b l)
```

### `DPTheory.HG08.fpClippedVec` (`def`, L16774)

```lean
def DPTheory.HG08.fpClippedVec :
(d : ℕ) → ℝ → (Fin d → ℝ) → Fin d → ℝ
:=
fun d p x =>
  if DPTheory.HG08.lpNorm p x ≤ 1 then DPTheory.HG08.clipVec 1000 fun j => ↑d ^ (1 / p) * x j else 0
```

### `DPTheory.HG08.fpScore` (`def`, L16804)

```lean
def DPTheory.HG08.fpScore :
{d s : ℕ} → ℝ → (Fin d → ℝ) → DPTheory.HG08.SparseMask d s → (Fin d → Bool) → (Fin d → ℝ) → ℝ
:=
fun {d s} p P mask b_l x =>
  ∑ j ∈ ↑mask, DPTheory.HG08.fpClippedVec d p x j * (DPTheory.HG08.signVal (b_l j) - P j)
```

### `DPTheory.HG08.empMean` (`def`, L17744)

```lean
def DPTheory.HG08.empMean :
{d M s : ℕ} → (Fin M → DPTheory.HG08.SparseMask d s) → (Fin M → Fin d → Bool) → Fin d → ℝ
:=
fun {d M s} I b j => ↑d / (↑s * ↑M) * ∑ l, DPTheory.HG08.protoVec I b l j
```

### `DPTheory.HG08.ermDataset` (`def`, L18355)

```lean
def DPTheory.HG08.ermDataset :
{d M s : ℕ} →
  (n : ℕ) →
    ℕ → ℝ → (Fin M → DPTheory.HG08.SparseMask d s) → (Fin M → Fin d → Bool) → Fin n → Fin d → ℝ
:=
fun {d M s} n t p I b k =>
  if h : ↑k < t * M ∧ 0 < t then DPTheory.HG08.protoRec s p I b ⟨↑k / t, ⋯⟩ else 0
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

### `DPTheory.HG08.scoIdxWeight` (`def`, L18981)

```lean
def DPTheory.HG08.scoIdxWeight :
{M n : ℕ} → ℝ → (Fin n → Option (Fin M)) → ℝ
:=
fun {M n} γ₀ idx =>
  ∏ k,
    match idx k with
    | none => 1 - γ₀
    | some val => γ₀ / ↑M
```

### `DPTheory.HG08.scoMapIdx` (`def`, L18985)

```lean
def DPTheory.HG08.scoMapIdx :
{d M s n : ℕ} →
  ℝ →
    (Fin M → DPTheory.HG08.SparseMask d s) →
      (Fin M → Fin d → Bool) → (Fin n → Option (Fin M)) → Fin n → Fin d → ℝ
:=
fun {d M s n} p I b idx k =>
  match (motive := Option (Fin M) → Fin d → ℝ) idx k with
  | none => 0
  | some l => DPTheory.HG08.protoRec s p I b l
```

### `DPTheory.HG08.stdBasisVec` (`def`, L19787)

```lean
def DPTheory.HG08.stdBasisVec :
(d : ℕ) → Fin d → Fin d → ℝ
:=
fun d r j => if j = r then 1 else 0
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

### `DPTheory.HG08.matToVec` (`def`, L25806)

```lean
def DPTheory.HG08.matToVec :
{m b : ℕ} → Matrix (Fin m) (Fin b) ℝ → Fin (m * b) → ℝ
:=
fun {m b} X idx =>
  have rc := finProdFinEquiv.symm idx;
  X rc.1 rc.2
```

### `DPTheory.HG08.vecToMat` (`def`, L25810)

```lean
def DPTheory.HG08.vecToMat :
{m b : ℕ} → (Fin (m * b) → ℝ) → Matrix (Fin m) (Fin b) ℝ
:=
fun {m b} v r c => v (finProdFinEquiv (r, c))
```

### `DPTheory.HG08.matBilin` (`def`, L26133)

```lean
def DPTheory.HG08.matBilin :
{m b : ℕ} → Matrix (Fin m) (Fin b) ℝ → (Fin m → ℝ) → (Fin b → ℝ) → ℝ
:=
fun {m b} A u v => ∑ i, ∑ j, u i * A i j * v j
```

### `DPTheory.HG08.matLinLoss` (`def`, L26829)

```lean
def DPTheory.HG08.matLinLoss :
{m b : ℕ} → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ → ℝ
:=
fun {m b} Z X => -DPTheory.HG08.matIP Z X
```

### `DPTheory.HG08.matSgnVal` (`def`, L26845)

```lean
def DPTheory.HG08.matSgnVal :
Bool → ℝ
:=
fun b => if b = true then 1 else -1
```

### `DPTheory.HG08.diagMat` (`def`, L26852)

```lean
def DPTheory.HG08.diagMat :
{m b : ℕ} → m ≤ b → (Fin m → ℝ) → Matrix (Fin m) (Fin b) ℝ
:=
fun {m b} _hmb v r c => if ↑r = ↑c then v r else 0
```

### `DPTheory.HG08.matDiag` (`def`, L26856)

```lean
def DPTheory.HG08.matDiag :
{m b : ℕ} → m ≤ b → Matrix (Fin m) (Fin b) ℝ → Fin m → ℝ
:=
fun {m b} hmb X r => X r ⟨↑r, ⋯⟩
```

### `DPTheory.HG08.embedMat1` (`def`, L27189)

```lean
def DPTheory.HG08.embedMat1 :
{m b : ℕ} → 1 ≤ m → m ≤ b → (Fin 1 → ℝ) → Matrix (Fin m) (Fin b) ℝ
:=
fun {m b} hm hmb v => v 0 • DPTheory.HG08.diagMat hmb (DPTheory.HG08.stdBasisVec m ⟨0, hm⟩)
```

### `DPTheory.HG08.projMat1` (`def`, L27193)

```lean
def DPTheory.HG08.projMat1 :
{m b : ℕ} → 1 ≤ m → m ≤ b → Matrix (Fin m) (Fin b) ℝ → Fin 1 → ℝ
:=
fun {m b} hm hmb X x => X ⟨0, hm⟩ ⟨0, ⋯⟩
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

### `DPTheory.HG08.matEmpMean` (`def`, L27511)

```lean
def DPTheory.HG08.matEmpMean :
{m b M s : ℕ} →
  (Fin M → DPTheory.HG08.SparseMask m s) → (Fin M → Fin (m * b) → Bool) → Matrix (Fin m) (Fin b) ℝ
:=
fun {m b M s} I bm r c => ↑m / (↑s * ↑M) * ∑ l, DPTheory.HG08.matProto I bm l r c
```

### `DPTheory.HG08.matComparator` (`def`, L27648)

```lean
def DPTheory.HG08.matComparator :
(m b : ℕ) → ℝ → (Fin (m * b) → ℝ) → Matrix (Fin m) (Fin b) ℝ
:=
fun m b p P =>
  if DPTheory.HG08.schattenInfNorm (DPTheory.HG08.vecToMat P) ≤ 20 * √↑b then
    (1 / (20 * ↑m ^ (1 / p) * √↑b)) • DPTheory.HG08.vecToMat P
  else 0
```

### `DPTheory.HG08.matClippedFlatten` (`def`, L27685)

```lean
def DPTheory.HG08.matClippedFlatten :
(m b : ℕ) → ℝ → Matrix (Fin m) (Fin b) ℝ → Fin (m * b) → ℝ
:=
fun m b p X =>
  if DPTheory.HG08.schattenNorm p X ≤ 1 then ↑m ^ (1 / p - 1 / 2) • DPTheory.HG08.matToVec X else 0
```

### `DPTheory.HG08.matErmDataset` (`def`, L28251)

```lean
def DPTheory.HG08.matErmDataset :
{m b M s : ℕ} →
  (n : ℕ) →
    ℕ →
      ℝ →
        (Fin M → DPTheory.HG08.SparseMask m s) →
          (Fin M → Fin (m * b) → Bool) → Fin n → Matrix (Fin m) (Fin b) ℝ
:=
fun {m b M s} n t p I bm k =>
  if h : ↑k < t * M ∧ 0 < t then DPTheory.HG08.matProtoRec s p I bm ⟨↑k / t, ⋯⟩ else 0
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

### `DPTheory.HG08.matScoMapIdx` (`def`, L28951)

```lean
def DPTheory.HG08.matScoMapIdx :
{m b M s n : ℕ} →
  ℝ →
    (Fin M → DPTheory.HG08.SparseMask m s) →
      (Fin M → Fin (m * b) → Bool) → (Fin n → Option (Fin M)) → Fin n → Matrix (Fin m) (Fin b) ℝ
:=
fun {m b M s n} p I bm idx k =>
  match idx k with
  | none => 0
  | some l => DPTheory.HG08.matProtoRec s p I bm l
```

### `DPTheory.HG08.psdTracePow` (`def`, L29754)

```lean
def DPTheory.HG08.psdTracePow :
{m : ℕ} → {A : Matrix (Fin m) (Fin m) ℝ} → A.PosSemidef → ℝ → ℝ
:=
fun {m} {A} hA s => ∑ i, ⋯.eigenvalues i ^ s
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

### `DPTheory.HG08.matDilate` (`def`, L31125)

```lean
def DPTheory.HG08.matDilate :
{m b : ℕ} → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin (m + b)) (Fin (m + b)) ℝ
:=
fun {m b} X => (Matrix.reindexAlgEquiv ℝ ℝ finSumFinEquiv) (Matrix.fromBlocks 0 X X.transpose 0)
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

### `DPTheory.HG08.matBlockNorm` (`def`, L33666)

```lean
def DPTheory.HG08.matBlockNorm :
{m b : ℕ} → (h p : ℝ) → DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p) → ℝ
:=
fun {m b} h p X => √(DPTheory.HG08.matBlockNormSq h p X)
```

### `DPTheory.HG08.matDualBlockNormSq` (`def`, L33670)

```lean
def DPTheory.HG08.matDualBlockNormSq :
{m b : ℕ} → (h p : ℝ) → DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p) → ℝ
:=
fun {m b} h p G =>
  ∑ i,
    DPTheory.HG08.blockRadius h (↑m) p ↑i ^ 2 *
        DPTheory.HG08.schattenNorm (↑(DPTheory.HG08.smoothV p)) (G i) ^ 2 /
      DPTheory.HG08.blockWeight h (↑m) p ↑i
```

### `DPTheory.HG08.matDualBlockNorm` (`def`, L33677)

```lean
def DPTheory.HG08.matDualBlockNorm :
{m b : ℕ} → (h p : ℝ) → DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p) → ℝ
:=
fun {m b} h p G => √(DPTheory.HG08.matDualBlockNormSq h p G)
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

### `DPTheory.HG08.matErmPhaseObj` (`def`, L37189)

```lean
def DPTheory.HG08.matErmPhaseObj :
{Z : Type u_1} →
  {m b N : ℕ} →
    (h p : ℝ) →
      ℝ →
        ℕ →
          (Z → Matrix (Fin m) (Fin b) ℝ → ℝ) →
            (Fin N → Z) →
              DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p) →
                DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p) → ℝ
:=
fun {Z} {m b N} h p a j loss S C U =>
  DPTheory.HG08.matEmpLoss loss S (DPTheory.HG08.matBlockSum U) +
    DPTheory.HG08.matLiftedPenalty h p a j C U
```

### `DPTheory.HG08.matErmMinimizer` (`def`, L37232)

```lean
def DPTheory.HG08.matErmMinimizer :
{Z : Type u_1} →
  {m b N : ℕ} →
    (h p : ℝ) →
      ℝ →
        ℕ →
          (Z → Matrix (Fin m) (Fin b) ℝ → ℝ) →
            (Fin N → Z) →
              DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p) →
                DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p)
:=
fun {Z} {m b N} h p a j loss S C =>
  if hex :
      ∃ Y ∈ DPTheory.HG08.MatrixLiftedFeasibleSet m b h p,
        ∀ Z' ∈ DPTheory.HG08.MatrixLiftedFeasibleSet m b h p,
          DPTheory.HG08.matErmPhaseObj h p a j loss S C Y ≤
            DPTheory.HG08.matErmPhaseObj h p a j loss S C Z' then
    Classical.choose hex
  else 0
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

### `DPTheory.HG08.matLocalizedFTRLPrefixKernel` (`def`, L38683)

```lean
def DPTheory.HG08.matLocalizedFTRLPrefixKernel :
{Z : Type u_1} →
  [inst : MeasurableSpace Z] →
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
                        Measurable (Function.uncurry subgrad) →
                          (k : ℕ) →
                            ProbabilityTheory.Kernel (Fin (DPTheory.HG08.dyadicBatchOffset n k) → Z)
                              (Fin k →
                                DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p))
:=
fun {Z} [MeasurableSpace Z] {m b n} {h p a} hh hm hp ha ε H T subgrad hsub_joint x =>
  Nat.brecOn x (DPTheory.HG08.matLocalizedFTRLPrefixKernel._f hh hm hp ha ε H T subgrad hsub_joint)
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

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (601)

### `DPTheory.HG08.dualExp_pos` (`theorem`, L192)

```lean
theorem DPTheory.HG08.dualExp_pos :
∀ {p : ℝ}, 1 < p → 0 < DPTheory.HG08.dualExp p
```

### `DPTheory.HG08.one_lt_dualExp` (`theorem`, L195)

```lean
theorem DPTheory.HG08.one_lt_dualExp :
∀ {p : ℝ}, 1 < p → 1 < DPTheory.HG08.dualExp p
```

### `DPTheory.HG08.dualExp_le_two` (`theorem`, L200)

```lean
theorem DPTheory.HG08.dualExp_le_two :
∀ {p : ℝ}, 2 ≤ p → DPTheory.HG08.dualExp p ≤ 2
```

### `DPTheory.HG08.inv_add_inv_dualExp` (`theorem`, L205)

```lean
theorem DPTheory.HG08.inv_add_inv_dualExp :
∀ {p : ℝ}, 1 < p → 1 / p + 1 / DPTheory.HG08.dualExp p = 1
```

### `DPTheory.HG08.dualExp_sub_one_mul` (`theorem`, L212)

```lean
theorem DPTheory.HG08.dualExp_sub_one_mul :
∀ {p : ℝ}, 1 < p → (p - 1) * (DPTheory.HG08.dualExp p - 1) = 1
```

### `DPTheory.HG08.dualExp_sub_one_div_dualExp` (`theorem`, L218)

```lean
theorem DPTheory.HG08.dualExp_sub_one_div_dualExp :
∀ {p : ℝ}, 1 < p → (DPTheory.HG08.dualExp p - 1) / DPTheory.HG08.dualExp p = 1 / p
```

### `DPTheory.HG08.dualExp_dualExp` (`theorem`, L226)

```lean
theorem DPTheory.HG08.dualExp_dualExp :
∀ {p : ℝ}, 1 < p → DPTheory.HG08.dualExp (DPTheory.HG08.dualExp p) = p
```

### `DPTheory.HG08.vecIP_comm` (`theorem`, L235)

```lean
theorem DPTheory.HG08.vecIP_comm :
∀ {d : ℕ} (x y : Fin d → ℝ), DPTheory.HG08.vecIP x y = DPTheory.HG08.vecIP y x
```

### `DPTheory.HG08.vecIP_add_left` (`theorem`, L238)

```lean
theorem DPTheory.HG08.vecIP_add_left :
∀ {d : ℕ} (x y z : Fin d → ℝ),
  DPTheory.HG08.vecIP (x + y) z = DPTheory.HG08.vecIP x z + DPTheory.HG08.vecIP y z
```

### `DPTheory.HG08.vecIP_add_right` (`theorem`, L244)

```lean
theorem DPTheory.HG08.vecIP_add_right :
∀ {d : ℕ} (x y z : Fin d → ℝ),
  DPTheory.HG08.vecIP x (y + z) = DPTheory.HG08.vecIP x y + DPTheory.HG08.vecIP x z
```

### `DPTheory.HG08.vecIP_sub_left` (`theorem`, L248)

```lean
theorem DPTheory.HG08.vecIP_sub_left :
∀ {d : ℕ} (x y z : Fin d → ℝ),
  DPTheory.HG08.vecIP (x - y) z = DPTheory.HG08.vecIP x z - DPTheory.HG08.vecIP y z
```

### `DPTheory.HG08.vecIP_sub_right` (`theorem`, L254)

```lean
theorem DPTheory.HG08.vecIP_sub_right :
∀ {d : ℕ} (x y z : Fin d → ℝ),
  DPTheory.HG08.vecIP x (y - z) = DPTheory.HG08.vecIP x y - DPTheory.HG08.vecIP x z
```

### `DPTheory.HG08.vecIP_smul_left` (`theorem`, L258)

```lean
theorem DPTheory.HG08.vecIP_smul_left :
∀ {d : ℕ} (c : ℝ) (x y : Fin d → ℝ), DPTheory.HG08.vecIP (c • x) y = c * DPTheory.HG08.vecIP x y
```

### `DPTheory.HG08.vecIP_smul_right` (`theorem`, L264)

```lean
theorem DPTheory.HG08.vecIP_smul_right :
∀ {d : ℕ} (c : ℝ) (x y : Fin d → ℝ), DPTheory.HG08.vecIP x (c • y) = c * DPTheory.HG08.vecIP x y
```

### `DPTheory.HG08.vecIP_zero_left` (`theorem`, L268)

```lean
theorem DPTheory.HG08.vecIP_zero_left :
∀ {d : ℕ} (y : Fin d → ℝ), DPTheory.HG08.vecIP 0 y = 0
```

### `DPTheory.HG08.vecIP_zero_right` (`theorem`, L269)

```lean
theorem DPTheory.HG08.vecIP_zero_right :
∀ {d : ℕ} (x : Fin d → ℝ), DPTheory.HG08.vecIP x 0 = 0
```

### `DPTheory.HG08.lpNormPow_nonneg` (`theorem`, L283)

```lean
theorem DPTheory.HG08.lpNormPow_nonneg :
∀ {d : ℕ} (p : ℝ) (x : Fin d → ℝ), 0 ≤ DPTheory.HG08.lpNormPow p x
```

### `DPTheory.HG08.lpNorm_nonneg` (`theorem`, L286)

```lean
theorem DPTheory.HG08.lpNorm_nonneg :
∀ {d : ℕ} (p : ℝ) (x : Fin d → ℝ), 0 ≤ DPTheory.HG08.lpNorm p x
```

### `DPTheory.HG08.lpNorm_rpow` (`theorem`, L289)

```lean
theorem DPTheory.HG08.lpNorm_rpow :
∀ {d : ℕ} {p : ℝ},
  0 < p → ∀ (x : Fin d → ℝ), DPTheory.HG08.lpNorm p x ^ p = DPTheory.HG08.lpNormPow p x
```

### `DPTheory.HG08.lpNormPow_zero` (`theorem`, L294)

```lean
theorem DPTheory.HG08.lpNormPow_zero :
∀ {d : ℕ} {p : ℝ}, 0 < p → DPTheory.HG08.lpNormPow p 0 = 0
```

### `DPTheory.HG08.lpNorm_zero` (`theorem`, L300)

```lean
theorem DPTheory.HG08.lpNorm_zero :
∀ {d : ℕ} {p : ℝ}, 0 < p → DPTheory.HG08.lpNorm p 0 = 0
```

### `DPTheory.HG08.lpNormPow_eq_zero_iff` (`theorem`, L305)

```lean
theorem DPTheory.HG08.lpNormPow_eq_zero_iff :
∀ {d : ℕ} {p : ℝ}, 0 < p → ∀ (x : Fin d → ℝ), DPTheory.HG08.lpNormPow p x = 0 ↔ x = 0
```

### `DPTheory.HG08.lpNorm_eq_zero_iff` (`theorem`, L322)

```lean
theorem DPTheory.HG08.lpNorm_eq_zero_iff :
∀ {d : ℕ} {p : ℝ}, 0 < p → ∀ (x : Fin d → ℝ), DPTheory.HG08.lpNorm p x = 0 ↔ x = 0
```

### `DPTheory.HG08.lpNormPow_smul` (`theorem`, L331)

```lean
theorem DPTheory.HG08.lpNormPow_smul :
∀ {d : ℕ} {p : ℝ} (c : ℝ) (x : Fin d → ℝ),
  DPTheory.HG08.lpNormPow p (c • x) = |c| ^ p * DPTheory.HG08.lpNormPow p x
```

### `DPTheory.HG08.lpNorm_smul` (`theorem`, L339)

```lean
theorem DPTheory.HG08.lpNorm_smul :
∀ {d : ℕ} {p : ℝ},
  0 < p → ∀ (c : ℝ) (x : Fin d → ℝ), DPTheory.HG08.lpNorm p (c • x) = |c| * DPTheory.HG08.lpNorm p x
```

### `DPTheory.HG08.lpNorm_neg` (`theorem`, L345)

```lean
theorem DPTheory.HG08.lpNorm_neg :
∀ {d : ℕ} {p : ℝ} (x : Fin d → ℝ), DPTheory.HG08.lpNorm p (-x) = DPTheory.HG08.lpNorm p x
```

### `DPTheory.HG08.lpNormPow_two` (`theorem`, L350)

```lean
theorem DPTheory.HG08.lpNormPow_two :
∀ {d : ℕ} (x : Fin d → ℝ), DPTheory.HG08.lpNormPow 2 x = ∑ j, x j ^ 2
```

### `DPTheory.HG08.lpNorm_two_sq` (`theorem`, L355)

```lean
theorem DPTheory.HG08.lpNorm_two_sq :
∀ {d : ℕ} (x : Fin d → ℝ), DPTheory.HG08.lpNorm 2 x ^ 2 = ∑ j, x j ^ 2
```

### `DPTheory.HG08.lpNorm_one_eq` (`theorem`, L360)

```lean
theorem DPTheory.HG08.lpNorm_one_eq :
∀ {d : ℕ} (x : Fin d → ℝ), DPTheory.HG08.lpNorm 1 x = ∑ j, |x j|
```

### `DPTheory.HG08.linfNorm_le_iff` (`theorem`, L364)

```lean
theorem DPTheory.HG08.linfNorm_le_iff :
∀ {d : ℕ} (x : Fin d → ℝ) {M : ℝ}, DPTheory.HG08.linfNorm x ≤ M ↔ 0 ≤ M ∧ ∀ (j : Fin d), |x j| ≤ M
```

### `DPTheory.HG08.linfNorm_nonneg` (`theorem`, L370)

```lean
theorem DPTheory.HG08.linfNorm_nonneg :
∀ {d : ℕ} (x : Fin d → ℝ), 0 ≤ DPTheory.HG08.linfNorm x
```

### `DPTheory.HG08.abs_le_linfNorm` (`theorem`, L373)

```lean
theorem DPTheory.HG08.abs_le_linfNorm :
∀ {d : ℕ} (x : Fin d → ℝ) (j : Fin d), |x j| ≤ DPTheory.HG08.linfNorm x
```

### `DPTheory.HG08.linfNorm_add_le` (`theorem`, L376)

```lean
theorem DPTheory.HG08.linfNorm_add_le :
∀ {d : ℕ} (x y : Fin d → ℝ),
  DPTheory.HG08.linfNorm (x + y) ≤ DPTheory.HG08.linfNorm x + DPTheory.HG08.linfNorm y
```

### `DPTheory.HG08.linfNorm_sub_le` (`theorem`, L382)

```lean
theorem DPTheory.HG08.linfNorm_sub_le :
∀ {d : ℕ} (x y : Fin d → ℝ),
  DPTheory.HG08.linfNorm (x - y) ≤ DPTheory.HG08.linfNorm x + DPTheory.HG08.linfNorm y
```

### `DPTheory.HG08.linfNorm_smul` (`theorem`, L388)

```lean
theorem DPTheory.HG08.linfNorm_smul :
∀ {d : ℕ} (c : ℝ) (x : Fin d → ℝ), DPTheory.HG08.linfNorm (c • x) = |c| * DPTheory.HG08.linfNorm x
```

### `DPTheory.HG08.linfNorm_le_lpNorm` (`theorem`, L403)

```lean
theorem DPTheory.HG08.linfNorm_le_lpNorm :
∀ {d : ℕ} {p : ℝ}, 0 < p → ∀ (x : Fin d → ℝ), DPTheory.HG08.linfNorm x ≤ DPTheory.HG08.lpNorm p x
```

### `DPTheory.HG08.sum_abs_mul_le_lpNorm_mul` (`theorem`, L415)

```lean
theorem DPTheory.HG08.sum_abs_mul_le_lpNorm_mul :
∀ {d : ℕ} {p : ℝ},
  1 < p →
    ∀ (x y : Fin d → ℝ),
      ∑ j, |x j| * |y j| ≤
        DPTheory.HG08.lpNorm p x * DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp p) y
```

### `DPTheory.HG08.abs_vecIP_le_lpNorm_mul` (`theorem`, L466)

```lean
theorem DPTheory.HG08.abs_vecIP_le_lpNorm_mul :
∀ {d : ℕ} {p : ℝ},
  1 < p →
    ∀ (x y : Fin d → ℝ),
      |DPTheory.HG08.vecIP x y| ≤
        DPTheory.HG08.lpNorm p x * DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp p) y
```

### `DPTheory.HG08.abs_vecIP_le_l1_mul_linf` (`theorem`, L475)

```lean
theorem DPTheory.HG08.abs_vecIP_le_l1_mul_linf :
∀ {d : ℕ} (x y : Fin d → ℝ),
  |DPTheory.HG08.vecIP x y| ≤ DPTheory.HG08.lpNorm 1 x * DPTheory.HG08.linfNorm y
```

### `DPTheory.HG08.lpNorm_add_le` (`theorem`, L487)

```lean
theorem DPTheory.HG08.lpNorm_add_le :
∀ {d : ℕ} {p : ℝ},
  1 ≤ p →
    ∀ (x y : Fin d → ℝ),
      DPTheory.HG08.lpNorm p (x + y) ≤ DPTheory.HG08.lpNorm p x + DPTheory.HG08.lpNorm p y
```

### `DPTheory.HG08.lpNorm_sub_le` (`theorem`, L540)

```lean
theorem DPTheory.HG08.lpNorm_sub_le :
∀ {d : ℕ} {p : ℝ},
  1 ≤ p →
    ∀ (x y : Fin d → ℝ),
      DPTheory.HG08.lpNorm p (x - y) ≤ DPTheory.HG08.lpNorm p x + DPTheory.HG08.lpNorm p y
```

### `DPTheory.HG08.lpNorm_sum_le` (`theorem`, L545)

```lean
theorem DPTheory.HG08.lpNorm_sum_le :
∀ {d : ℕ} {ι : Type u_1} (s : Finset ι) {p : ℝ},
  1 ≤ p →
    ∀ (f : ι → Fin d → ℝ),
      DPTheory.HG08.lpNorm p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, DPTheory.HG08.lpNorm p (f i)
```

### `DPTheory.HG08.lpNorm_le_of_le` (`theorem`, L555)

```lean
theorem DPTheory.HG08.lpNorm_le_of_le :
∀ {d : ℕ} {r p : ℝ},
  0 < r → r ≤ p → ∀ (x : Fin d → ℝ), DPTheory.HG08.lpNorm p x ≤ DPTheory.HG08.lpNorm r x
```

### `DPTheory.HG08.lpNorm_le_card_rpow_mul` (`theorem`, L591)

```lean
theorem DPTheory.HG08.lpNorm_le_card_rpow_mul :
∀ {d : ℕ} {r p : ℝ},
  0 < r →
    r ≤ p →
      ∀ (x : Fin d → ℝ) (S : Finset (Fin d)),
        (∀ j ∉ S, x j = 0) →
          ∀ {K : ℝ},
            ↑S.card ≤ K → DPTheory.HG08.lpNorm r x ≤ K ^ (1 / r - 1 / p) * DPTheory.HG08.lpNorm p x
```

### `DPTheory.HG08.lpNorm_le_dim_rpow_mul` (`theorem`, L659)

```lean
theorem DPTheory.HG08.lpNorm_le_dim_rpow_mul :
∀ {d : ℕ} {r p : ℝ},
  0 < r →
    r ≤ p →
      ∀ (x : Fin d → ℝ), DPTheory.HG08.lpNorm r x ≤ ↑d ^ (1 / r - 1 / p) * DPTheory.HG08.lpNorm p x
```

### `DPTheory.HG08.lpNorm_interp` (`theorem`, L665)

```lean
theorem DPTheory.HG08.lpNorm_interp :
∀ {d : ℕ} {r p : ℝ},
  0 < r →
    r ≤ p →
      ∀ (x : Fin d → ℝ),
        DPTheory.HG08.lpNorm p x ≤
          DPTheory.HG08.linfNorm x ^ (1 - r / p) * DPTheory.HG08.lpNorm r x ^ (r / p)
```

### `DPTheory.HG08.clarkson_midpoint_vector` (`theorem`, L722)

```lean
theorem DPTheory.HG08.clarkson_midpoint_vector :
∀ {d : ℕ} {p : ℝ},
  2 ≤ p →
    ∀ (x y : Fin d → ℝ),
      DPTheory.HG08.lpNormPow p ((1 / 2) • (x + y)) +
          DPTheory.HG08.lpNormPow p ((1 / 2) • (x - y)) ≤
        (DPTheory.HG08.lpNormPow p x + DPTheory.HG08.lpNormPow p y) / 2
```

### `DPTheory.HG08.half_lpNorm_sq_smooth` (`theorem`, L828)

```lean
theorem DPTheory.HG08.half_lpNorm_sq_smooth :
∀ {d v : ℕ},
  Even v →
    2 ≤ v →
      ∀ (z h : Fin d → ℝ),
        DPTheory.HG08.lpNorm (↑v) (z + h) ^ 2 / 2 ≤
          DPTheory.HG08.lpNorm (↑v) z ^ 2 / 2 +
              DPTheory.HG08.vecIP (DPTheory.HG08.gradHalfLpSq v z) h +
            (↑v - 1) / 2 * DPTheory.HG08.lpNorm (↑v) h ^ 2
```

### `DPTheory.HG08.dualMapLp_norm_and_ip` (`theorem`, L1086)

```lean
theorem DPTheory.HG08.dualMapLp_norm_and_ip :
∀ {d v : ℕ},
  Even v →
    2 ≤ v →
      ∀ (x : Fin d → ℝ),
        DPTheory.HG08.lpNorm (↑v) (DPTheory.HG08.dualMapLp v x) =
            DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp ↑v) x ∧
          DPTheory.HG08.vecIP x (DPTheory.HG08.dualMapLp v x) =
              DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp ↑v) x ^ 2 ∧
            DPTheory.HG08.gradHalfLpSq v (DPTheory.HG08.dualMapLp v x) = x
```

### `DPTheory.HG08.half_lpNorm_sq_strongConvex` (`theorem`, L1194)

```lean
theorem DPTheory.HG08.half_lpNorm_sq_strongConvex :
∀ {d v : ℕ},
  Even v →
    2 ≤ v →
      ∀ (x y : Fin d → ℝ),
        DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp ↑v) x ^ 2 / 2 ≥
          DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp ↑v) y ^ 2 / 2 +
              DPTheory.HG08.vecIP (DPTheory.HG08.dualMapLp v y) (x - y) +
            DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp ↑v) (x - y) ^ 2 / (2 * (↑v - 1))
```

### `DPTheory.HG08.half_lpNorm_sq_midpoint` (`theorem`, L1253)

```lean
theorem DPTheory.HG08.half_lpNorm_sq_midpoint :
∀ {d v : ℕ},
  Even v →
    2 ≤ v →
      ∀ (x y : Fin d → ℝ),
        (DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp ↑v) x ^ 2 / 2 +
                DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp ↑v) y ^ 2 / 2) /
              2 -
            DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp ↑v) ((1 / 2) • (x + y)) ^ 2 / 2 ≥
          DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp ↑v) (x - y) ^ 2 / (8 * (↑v - 1))
```

### `DPTheory.HG08.smoothV_even` (`theorem`, L1302)

```lean
theorem DPTheory.HG08.smoothV_even :
∀ (p : ℝ), Even (DPTheory.HG08.smoothV p)
```

### `DPTheory.HG08.smoothV_ge_four` (`theorem`, L1304)

```lean
theorem DPTheory.HG08.smoothV_ge_four :
∀ {p : ℝ}, 2 ≤ p → 4 ≤ DPTheory.HG08.smoothV p
```

### `DPTheory.HG08.smoothV_ge_two_mul` (`theorem`, L1311)

```lean
theorem DPTheory.HG08.smoothV_ge_two_mul :
∀ (p : ℝ), 2 * p ≤ ↑(DPTheory.HG08.smoothV p)
```

### `DPTheory.HG08.auxR_gt_one` (`theorem`, L1319)

```lean
theorem DPTheory.HG08.auxR_gt_one :
∀ {p : ℝ}, 2 ≤ p → 1 < DPTheory.HG08.auxR p
```

### `DPTheory.HG08.auxR_le_two` (`theorem`, L1324)

```lean
theorem DPTheory.HG08.auxR_le_two :
∀ {p : ℝ}, 2 ≤ p → DPTheory.HG08.auxR p ≤ 2
```

### `DPTheory.HG08.blockThresh_pos` (`theorem`, L1333)

```lean
theorem DPTheory.HG08.blockThresh_pos :
∀ {h d p : ℝ}, 0 < h → 0 < d → ∀ (i : ℕ), 0 < DPTheory.HG08.blockThresh h d p i
```

### `DPTheory.HG08.blockThresh_le_dim` (`theorem`, L1337)

```lean
theorem DPTheory.HG08.blockThresh_le_dim :
∀ (h d p : ℝ) (i : ℕ), DPTheory.HG08.blockThresh h d p i ≤ d
```

### `DPTheory.HG08.blockThresh_zero` (`theorem`, L1339)

```lean
theorem DPTheory.HG08.blockThresh_zero :
∀ {h d p : ℝ}, h ≤ d → DPTheory.HG08.blockThresh h d p 0 = h
```

### `DPTheory.HG08.blockThresh_ge_h` (`theorem`, L1342)

```lean
theorem DPTheory.HG08.blockThresh_ge_h :
∀ {h d p : ℝ}, 0 < h → h ≤ d → 0 ≤ p → ∀ (i : ℕ), h ≤ DPTheory.HG08.blockThresh h d p i
```

### `DPTheory.HG08.blockThresh_succ` (`theorem`, L1350)

```lean
theorem DPTheory.HG08.blockThresh_succ :
∀ {h d p : ℝ},
  0 ≤ p →
    0 ≤ d →
      ∀ (i : ℕ),
        DPTheory.HG08.blockThresh h d p (i + 1) = min d (2 ^ p * DPTheory.HG08.blockThresh h d p i)
```

### `DPTheory.HG08.blockThresh_le_two_pow_mul_prev` (`theorem`, L1361)

```lean
theorem DPTheory.HG08.blockThresh_le_two_pow_mul_prev :
∀ {h d p : ℝ},
  0 ≤ p →
    0 ≤ d →
      ∀ (i : ℕ), DPTheory.HG08.blockThresh h d p (i + 1) ≤ 2 ^ p * DPTheory.HG08.blockThresh h d p i
```

### `DPTheory.HG08.blockThresh_last_eq_dim` (`theorem`, L1370)

```lean
theorem DPTheory.HG08.blockThresh_last_eq_dim :
∀ {h d p : ℝ},
  0 < h → h ≤ d → 0 < p → DPTheory.HG08.blockThresh h d p (DPTheory.HG08.numBlockSteps h d p) = d
```

### `DPTheory.HG08.blockThresh_lt_dim_of_lt` (`theorem`, L1388)

```lean
theorem DPTheory.HG08.blockThresh_lt_dim_of_lt :
∀ {h d p : ℝ},
  0 < h → h ≤ d → 0 < p → ∀ {i : ℕ}, i < DPTheory.HG08.numBlockSteps h d p → 2 ^ (p * ↑i) * h < d
```

### `DPTheory.HG08.blockThresh_eq_pow_of_lt` (`theorem`, L1404)

```lean
theorem DPTheory.HG08.blockThresh_eq_pow_of_lt :
∀ {h d p : ℝ},
  0 < h →
    h ≤ d →
      0 < p →
        ∀ {i : ℕ},
          i < DPTheory.HG08.numBlockSteps h d p →
            DPTheory.HG08.blockThresh h d p i = 2 ^ (p * ↑i) * h
```

### `DPTheory.HG08.blockRadius_pos` (`theorem`, L1413)

```lean
theorem DPTheory.HG08.blockRadius_pos :
∀ {h d p : ℝ}, 0 < h → 0 < d → ∀ (i : ℕ), 0 < DPTheory.HG08.blockRadius h d p i
```

### `DPTheory.HG08.blockWeight_pos` (`theorem`, L1421)

```lean
theorem DPTheory.HG08.blockWeight_pos :
∀ {h d p : ℝ}, 0 < h → 0 < d → ∀ (i : ℕ), 0 < DPTheory.HG08.blockWeight h d p i
```

### `DPTheory.HG08.blockWeight_le_one` (`theorem`, L1425)

```lean
theorem DPTheory.HG08.blockWeight_le_one :
∀ {h d p : ℝ}, 0 < h → 0 < d → 0 < p → ∀ (i : ℕ), DPTheory.HG08.blockWeight h d p i ≤ 1
```

### `DPTheory.HG08.sum_blockWeight_le_eight` (`theorem`, L1431)

```lean
theorem DPTheory.HG08.sum_blockWeight_le_eight :
∀ {h d p : ℝ}, 0 < h → h ≤ d → 0 < p → ∑ i, DPTheory.HG08.blockWeight h d p ↑i ≤ 8
```

### `DPTheory.HG08.blockSum_add` (`theorem`, L1520)

```lean
theorem DPTheory.HG08.blockSum_add :
∀ {d L : ℕ} (x y : DPTheory.HG08.LiftedVec d L),
  DPTheory.HG08.blockSum (x + y) = DPTheory.HG08.blockSum x + DPTheory.HG08.blockSum y
```

### `DPTheory.HG08.blockSum_smul` (`theorem`, L1524)

```lean
theorem DPTheory.HG08.blockSum_smul :
∀ {d L : ℕ} (c : ℝ) (x : DPTheory.HG08.LiftedVec d L),
  DPTheory.HG08.blockSum (c • x) = c • DPTheory.HG08.blockSum x
```

### `DPTheory.HG08.liftedFeasibleSet_convex` (`theorem`, L1542)

```lean
theorem DPTheory.HG08.liftedFeasibleSet_convex :
∀ {d : ℕ} {h p : ℝ}, 2 ≤ p → Convex ℝ (DPTheory.HG08.LiftedFeasibleSet d h p)
```

### `DPTheory.HG08.liftVector_mem_liftedFeasibleSet` (`theorem`, L1605)

```lean
theorem DPTheory.HG08.liftVector_mem_liftedFeasibleSet :
∀ {d : ℕ} {h p : ℝ},
  1 ≤ h →
    h ≤ ↑d →
      2 ≤ p →
        ∀ {x : Fin d → ℝ},
          DPTheory.HG08.lpNorm p x ≤ 1 →
            DPTheory.HG08.blockSum (DPTheory.HG08.liftVector h p x) = x ∧
              DPTheory.HG08.liftVector h p x ∈ DPTheory.HG08.LiftedFeasibleSet d h p
```

### `DPTheory.HG08.blockNormSq_nonneg` (`theorem`, L1872)

```lean
theorem DPTheory.HG08.blockNormSq_nonneg :
∀ {d : ℕ} {h p : ℝ},
  0 < h →
    0 < ↑d →
      ∀ (u : DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p)),
        0 ≤ DPTheory.HG08.blockNormSq h p u
```

### `DPTheory.HG08.blockNorm_nonneg` (`theorem`, L1879)

```lean
theorem DPTheory.HG08.blockNorm_nonneg :
∀ {d : ℕ} (h p : ℝ) (u : DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p)),
  0 ≤ DPTheory.HG08.blockNorm h p u
```

### `DPTheory.HG08.blockNorm_sq` (`theorem`, L1882)

```lean
theorem DPTheory.HG08.blockNorm_sq :
∀ {d : ℕ} {h p : ℝ},
  0 < h →
    0 < ↑d →
      ∀ (u : DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p)),
        DPTheory.HG08.blockNorm h p u ^ 2 = DPTheory.HG08.blockNormSq h p u
```

### `DPTheory.HG08.blockNormSq_le_nine_on_K` (`theorem`, L1887)

```lean
theorem DPTheory.HG08.blockNormSq_le_nine_on_K :
∀ {d : ℕ} {h p : ℝ},
  0 < h →
    h ≤ ↑d →
      2 ≤ p →
        ∀ {x : DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p)},
          x ∈ DPTheory.HG08.LiftedFeasibleSet d h p → DPTheory.HG08.blockNormSq h p x ≤ 9
```

### `DPTheory.HG08.lifted_tail_interp_eq3` (`theorem`, L1920)

```lean
theorem DPTheory.HG08.lifted_tail_interp_eq3 :
∀ {d : ℕ} {h p : ℝ},
  0 < h →
    h ≤ ↑d →
      2 ≤ p →
        ∀ {x y : DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p)},
          x ∈ DPTheory.HG08.LiftedFeasibleSet d h p →
            y ∈ DPTheory.HG08.LiftedFeasibleSet d h p →
              DPTheory.HG08.lpNormPow p (DPTheory.HG08.blockTailSum (x - y)) ≤
                32 ^ p * (↑d / h) * DPTheory.HG08.blockNorm h p (x - y) ^ DPTheory.HG08.auxR p
```

### `DPTheory.HG08.abs_clipScalar_le_min` (`theorem`, L2139)

```lean
theorem DPTheory.HG08.abs_clipScalar_le_min :
∀ {t g : ℝ}, 0 ≤ t → |DPTheory.HG08.clipScalar t g| ≤ min t |g|
```

### `DPTheory.HG08.clipScalar_eq_self_of_abs_le` (`theorem`, L2163)

```lean
theorem DPTheory.HG08.clipScalar_eq_self_of_abs_le :
∀ {t g : ℝ}, |g| ≤ t → DPTheory.HG08.clipScalar t g = g
```

### `DPTheory.HG08.abs_sub_clipScalar_le` (`theorem`, L2168)

```lean
theorem DPTheory.HG08.abs_sub_clipScalar_le :
∀ {t g : ℝ}, 0 ≤ t → |g - DPTheory.HG08.clipScalar t g| ≤ if |g| ≤ t then 0 else |g|
```

### `DPTheory.HG08.lpNormSq_clipVec_le` (`theorem`, L2183)

```lean
theorem DPTheory.HG08.lpNormSq_clipVec_le :
∀ {d : ℕ} {q t : ℝ},
  1 < q →
    q ≤ 2 →
      0 < t →
        ∀ {g : Fin d → ℝ},
          DPTheory.HG08.lpNorm q g ≤ 1 → ∑ j, DPTheory.HG08.clipVec t g j ^ 2 ≤ t ^ (2 - q)
```

### `DPTheory.HG08.l1Norm_sub_clipVec_le` (`theorem`, L2214)

```lean
theorem DPTheory.HG08.l1Norm_sub_clipVec_le :
∀ {d : ℕ} {q t : ℝ},
  1 < q →
    0 < t →
      ∀ {g : Fin d → ℝ},
        DPTheory.HG08.lpNorm q g ≤ 1 →
          DPTheory.HG08.lpNorm 1 (g - DPTheory.HG08.clipVec t g) ≤ t ^ (1 - q)
```

### `DPTheory.HG08.blockClipThresh_pos` (`theorem`, L2254)

```lean
theorem DPTheory.HG08.blockClipThresh_pos :
∀ {h d p : ℝ}, 0 < h → 0 < d → ∀ (j i : ℕ), 0 < DPTheory.HG08.blockClipThresh h d p j i
```

### `DPTheory.HG08.blockClipThresh_zero_eq_one` (`theorem`, L2260)

```lean
theorem DPTheory.HG08.blockClipThresh_zero_eq_one :
∀ {h d p : ℝ}, 0 < h → h ≤ d → 1 < p → ∀ (j : ℕ), DPTheory.HG08.blockClipThresh h d p j 0 = 1
```

### `DPTheory.HG08.clipping_bias_eq4` (`theorem`, L2270)

```lean
theorem DPTheory.HG08.clipping_bias_eq4 :
∀ {d : ℕ} {h p : ℝ},
  0 < h →
    h ≤ ↑d →
      2 ≤ p →
        ∀ (j : ℕ) {x y : DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p)},
          x ∈ DPTheory.HG08.LiftedFeasibleSet d h p →
            y ∈ DPTheory.HG08.LiftedFeasibleSet d h p →
              ∀ {g : Fin d → ℝ},
                DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp p) g ≤ 1 →
                  ∑ i,
                      DPTheory.HG08.vecIP
                        (g - DPTheory.HG08.clipVec (DPTheory.HG08.blockClipThresh h (↑d) p j ↑i) g)
                        (x i - y i) ≤
                    32 * (↑d / h ^ 2) ^ (1 / p) * 2 ^ (-2 * ↑j / p)
```

### `DPTheory.HG08.epsDeltaClose_of_renyiDiv_le` (`theorem`, L2414)

```lean
theorem DPTheory.HG08.epsDeltaClose_of_renyiDiv_le :
∀ {β : Type u_1} [inst : MeasurableSpace β] {μ ν : MeasureTheory.Measure β}
  [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν] {r γ δ : ℝ},
  1 < r →
    0 ≤ γ →
      0 < δ →
        DPTheory.renyiDiv r μ ν ≤ ENNReal.ofReal γ →
          DPTheory.EpsDeltaClose μ ν (γ + Real.log (1 / δ) / (r - 1)) δ
```

### `DPTheory.HG08.zcdp_to_approxDP_at_H` (`theorem`, L2528)

```lean
theorem DPTheory.HG08.zcdp_to_approxDP_at_H :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {M : α → MeasureTheory.Measure β}
  {Adj : α → α → Prop} {ε δ : ℝ},
  0 < ε →
    ε ≤ 1 →
      0 < δ →
        1 ≤ Real.log (1 / δ) →
          DPTheory.ProbZCDP M Adj (ε ^ 2 / (8 * Real.log (1 / δ))) → DPTheory.ProbApproxDP M Adj ε δ
```

### `DPTheory.HG08.instIsProbabilityMeasureGaussianPi` (`theorem`, L2572)

```lean
theorem DPTheory.HG08.instIsProbabilityMeasureGaussianPi :
∀ {k : ℕ} (μ : Fin k → ℝ) (v : Fin k → NNReal),
  MeasureTheory.IsProbabilityMeasure (DPTheory.HG08.gaussianPi μ v)
```

### `DPTheory.HG08.measurable_gaussianPiRatio_joint` (`theorem`, L2581)

```lean
theorem DPTheory.HG08.measurable_gaussianPiRatio_joint :
∀ {α : Type u_1} [inst : MeasurableSpace α] {k : ℕ} {m₁ m₂ : α → Fin k → ℝ},
  Measurable m₁ →
    Measurable m₂ →
      ∀ (v : Fin k → NNReal),
        Measurable fun p => DPTheory.HG08.gaussianPiRatio (m₁ p.1) (m₂ p.1) v p.2
```

### `DPTheory.HG08.measurable_gaussianPiRatio` (`theorem`, L2599)

```lean
theorem DPTheory.HG08.measurable_gaussianPiRatio :
∀ {k : ℕ} (μ₁ μ₂ : Fin k → ℝ) (v : Fin k → NNReal),
  Measurable (DPTheory.HG08.gaussianPiRatio μ₁ μ₂ v)
```

### `DPTheory.HG08.gaussianPi_eq_withDensity` (`theorem`, L2659)

```lean
theorem DPTheory.HG08.gaussianPi_eq_withDensity :
∀ {k : ℕ} (μ₁ μ₂ : Fin k → ℝ) {v : Fin k → NNReal},
  (∀ (i : Fin k), v i ≠ 0) →
    DPTheory.HG08.gaussianPi μ₁ v =
      (DPTheory.HG08.gaussianPi μ₂ v).withDensity (DPTheory.HG08.gaussianPiRatio μ₁ μ₂ v)
```

### `DPTheory.HG08.lintegral_gaussianPiRatio_rpow` (`theorem`, L2707)

```lean
theorem DPTheory.HG08.lintegral_gaussianPiRatio_rpow :
∀ {k : ℕ} {r : ℝ},
  1 < r →
    ∀ (μ₁ μ₂ : Fin k → ℝ) {v : Fin k → NNReal},
      (∀ (i : Fin k), v i ≠ 0) →
        ∫⁻ (x : Fin k → ℝ),
            DPTheory.HG08.gaussianPiRatio μ₁ μ₂ v x ^ r ∂DPTheory.HG08.gaussianPi μ₂ v =
          ENNReal.ofReal (Real.exp (r * (r - 1) * ∑ i, (μ₁ i - μ₂ i) ^ 2 / (2 * ↑(v i))))
```

### `DPTheory.HG08.instIsMarkovKernelGaussianPiKernel` (`theorem`, L2853)

```lean
theorem DPTheory.HG08.instIsMarkovKernelGaussianPiKernel :
∀ {α : Type u_1} [inst : MeasurableSpace α] {k : ℕ} (m : α → Fin k → ℝ) (hm : Measurable m)
  (v : Fin k → NNReal), ProbabilityTheory.IsMarkovKernel (DPTheory.HG08.gaussianPiKernel m hm v)
```

### `DPTheory.HG08.adaptivePi_gaussian_renyiDiv_le` (`theorem`, L3018)

```lean
theorem DPTheory.HG08.adaptivePi_gaussian_renyiDiv_le :
∀ {k : ℕ} (m₁ m₂ : (t : ℕ) → (Fin t → Fin k → ℝ) → Fin k → ℝ) (hm₁ : ∀ (t : ℕ), Measurable (m₁ t))
  (hm₂ : ∀ (t : ℕ), Measurable (m₂ t)) (v : Fin k → NNReal),
  (∀ (i : Fin k), v i ≠ 0) →
    ∀ (s_sq : ℕ → ℝ),
      (∀ (t : ℕ), 0 ≤ s_sq t) →
        (∀ (t : ℕ) (h : Fin t → Fin k → ℝ), ∑ i, (m₁ t h i - m₂ t h i) ^ 2 / ↑(v i) ≤ s_sq t) →
          ∀ {r : ℝ},
            1 < r →
              ∀ (T : ℕ),
                have κ₁ := fun t x => DPTheory.HG08.gaussianPiKernel (m₁ t) ⋯ v;
                have κ₂ := fun t x => DPTheory.HG08.gaussianPiKernel (m₂ t) ⋯ v;
                DPTheory.renyiDiv r (DPTheory.adaptivePi κ₁ T ()) (DPTheory.adaptivePi κ₂ T ()) ≤
                  ENNReal.ofReal ((r * ∑ t, s_sq ↑t) / 2)
```

### `DPTheory.HG08.totalBlockWeight_pos` (`theorem`, L3092)

```lean
theorem DPTheory.HG08.totalBlockWeight_pos :
∀ {h d p : ℝ}, 0 < h → 0 < d → 0 < DPTheory.HG08.totalBlockWeight h d p
```

### `DPTheory.HG08.blockNoiseStd_pos` (`theorem`, L3102)

```lean
theorem DPTheory.HG08.blockNoiseStd_pos :
∀ {h d p ε H : ℝ} {N T : ℕ},
  0 < h →
    0 < d →
      0 < ε → 0 < H → 1 ≤ N → 1 ≤ T → ∀ (j i : ℕ), 0 < DPTheory.HG08.blockNoiseStd h d p ε H N T j i
```

### `DPTheory.HG08.blockClipped_sq_sensitivity_le` (`theorem`, L3121)

```lean
theorem DPTheory.HG08.blockClipped_sq_sensitivity_le :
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
                    ∀ {S S' : Fin N → Z},
                      DPTheory.HammingAdj S S' →
                        ∀ (x : Fin d → ℝ),
                          ∑ i,
                              (∑ c,
                                  (DPTheory.HG08.batchClippedGrad h p j (↑i) subgrad S x c -
                                      DPTheory.HG08.batchClippedGrad h p j (↑i) subgrad S' x c) ^
                                    2) /
                                DPTheory.HG08.blockNoiseStd h (↑d) p ε H N T j ↑i ^ 2 ≤
                            ε ^ 2 / (4 * ↑T * H)
```

### `DPTheory.HG08.blockNoiseVarVec_ne_zero` (`theorem`, L3245)

```lean
theorem DPTheory.HG08.blockNoiseVarVec_ne_zero :
∀ {d N T : ℕ} {h p ε H : ℝ},
  0 < h →
    0 < ↑d →
      0 < ε →
        0 < H →
          1 ≤ N →
            1 ≤ T →
              ∀ (j : ℕ) (idx : Fin (DPTheory.HG08.flatBlockDim d h p)),
                DPTheory.HG08.blockNoiseVarVec d h p ε H N T j idx ≠ 0
```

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

### `DPTheory.HG08.adaptive_disjoint_phases_probApproxDP` (`theorem`, L3393)

```lean
theorem DPTheory.HG08.adaptive_disjoint_phases_probApproxDP :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {Adj : α → α → Prop} {B : ℕ → Type u_3}
  {AdjB : (j : ℕ) → B j → B j → Prop} (batch : (j : ℕ) → α → B j)
  (κ : (j : ℕ) → B j → ProbabilityTheory.Kernel (Fin j → β) β)
  [∀ (j : ℕ) (b : B j), ProbabilityTheory.IsMarkovKernel (κ j b)] {ε δ : ℝ},
  0 ≤ ε →
    0 ≤ δ →
      (∀ (j : ℕ) (h : Fin j → β), DPTheory.ApproxDP (fun b => (κ j b) h) (AdjB j) ε δ) →
        ∀ (J : ℕ),
          (∀ (x y : α),
              Adj x y →
                (∀ (j : Fin J), batch (↑j) x = batch (↑j) y) ∨
                  ∃ j₀,
                    AdjB (↑j₀) (batch (↑j₀) x) (batch (↑j₀) y) ∧
                      ∀ (j : Fin J), j ≠ j₀ → batch (↑j) x = batch (↑j) y) →
            DPTheory.ProbApproxDP (DPTheory.adaptivePi (fun j x => κ j (batch j x)) J) Adj ε δ
```

### `DPTheory.HG08.dyadicBatchOffset_succ` (`theorem`, L3502)

```lean
theorem DPTheory.HG08.dyadicBatchOffset_succ :
∀ (n j : ℕ),
  DPTheory.HG08.dyadicBatchOffset n (j + 1) =
    DPTheory.HG08.dyadicBatchOffset n j + DPTheory.HG08.dyadicBatchSize n j
```

### `DPTheory.HG08.dyadicBatchOffset_le` (`theorem`, L3506)

```lean
theorem DPTheory.HG08.dyadicBatchOffset_le :
∀ (n J : ℕ), DPTheory.HG08.dyadicBatchOffset n J ≤ n
```

### `DPTheory.HG08.dyadicBatch_partition` (`theorem`, L3529)

```lean
theorem DPTheory.HG08.dyadicBatch_partition :
∀ {Z : Type u_1} [inst : DecidableEq Z] {n : ℕ} (J : ℕ) (S S' : Fin n → Z),
  DPTheory.HammingAdj S S' →
    (∀ (j : Fin J), DPTheory.HG08.dyadicBatch (↑j) S = DPTheory.HG08.dyadicBatch (↑j) S') ∨
      ∃ j₀,
        DPTheory.HammingAdj (DPTheory.HG08.dyadicBatch (↑j₀) S)
            (DPTheory.HG08.dyadicBatch (↑j₀) S') ∧
          ∀ (j : Fin J),
            j ≠ j₀ → DPTheory.HG08.dyadicBatch (↑j) S = DPTheory.HG08.dyadicBatch (↑j) S'
```

### `DPTheory.HG08.localizedFTRL_probApproxDP` (`theorem`, L3593)

```lean
theorem DPTheory.HG08.localizedFTRL_probApproxDP :
∀ {Z : Type u_1} [inst : DecidableEq Z] {n : ℕ} (J : ℕ) {β : Type u_2} [inst_1 : MeasurableSpace β]
  (phaseKernel :
    (j : ℕ) →
      (Fin (DPTheory.HG08.dyadicBatchSize n j) → Z) → ProbabilityTheory.Kernel (Fin j → β) β)
  [∀ (j : ℕ) (b : Fin (DPTheory.HG08.dyadicBatchSize n j) → Z),
      ProbabilityTheory.IsMarkovKernel (phaseKernel j b)]
  {ε δ : ℝ},
  0 ≤ ε →
    0 ≤ δ →
      (∀ (j : ℕ) (h : Fin j → β),
          DPTheory.ApproxDP (fun b => (phaseKernel j b) h) DPTheory.HammingAdj ε δ) →
        DPTheory.ProbApproxDP
          (DPTheory.adaptivePi (fun j S => phaseKernel j (DPTheory.HG08.dyadicBatch j S)) J)
          DPTheory.HammingAdj ε δ
```

### `DPTheory.HG08.preTruncation_linearization_bound` (`theorem`, L3612)

```lean
theorem DPTheory.HG08.preTruncation_linearization_bound :
∀ {d : ℕ} {h p : ℝ},
  0 < h →
    h ≤ ↑d →
      2 ≤ p →
        ∀ (j : ℕ) {f : (Fin d → ℝ) → ℝ}
          {x y : DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p)},
          x ∈ DPTheory.HG08.LiftedFeasibleSet d h p →
            y ∈ DPTheory.HG08.LiftedFeasibleSet d h p →
              ∀ {g : Fin d → ℝ},
                DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp p) g ≤ 1 →
                  f (DPTheory.HG08.blockSum x) - f (DPTheory.HG08.blockSum y) ≤
                      DPTheory.HG08.vecIP g (DPTheory.HG08.blockSum x - DPTheory.HG08.blockSum y) →
                    f (DPTheory.HG08.blockSum x) - f (DPTheory.HG08.blockSum y) ≤
                      ∑ i,
                          DPTheory.HG08.vecIP
                            (DPTheory.HG08.clipVec (DPTheory.HG08.blockClipThresh h (↑d) p j ↑i) g)
                            (x i - y i) +
                        32 * (↑d / h ^ 2) ^ (1 / p) * 2 ^ (-2 * ↑j / p)
```

### `DPTheory.HG08.abs_liftedIP_le_dualBlockNorm_mul` (`theorem`, L3664)

```lean
theorem DPTheory.HG08.abs_liftedIP_le_dualBlockNorm_mul :
∀ {d : ℕ} {h p : ℝ},
  0 < h →
    0 < ↑d →
      2 ≤ p →
        ∀ (g u : DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p)),
          |DPTheory.HG08.liftedIP g u| ≤
            DPTheory.HG08.dualBlockNorm h p g * DPTheory.HG08.blockNorm h p u
```

### `DPTheory.HG08.liftedPenalty_midpoint_growth` (`theorem`, L3724)

```lean
theorem DPTheory.HG08.liftedPenalty_midpoint_growth :
∀ {d : ℕ} {h p a : ℝ},
  0 < h →
    0 < ↑d →
      2 ≤ p →
        0 ≤ a →
          ∀ (j : ℕ) (c x y : DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p)),
            (DPTheory.HG08.liftedPenalty h p a j c x + DPTheory.HG08.liftedPenalty h p a j c y) /
                  2 -
                DPTheory.HG08.liftedPenalty h p a j c ((1 / 2) • (x + y)) ≥
              a * 256 ^ j / (4 * (↑(DPTheory.HG08.smoothV p) - 1)) *
                  DPTheory.HG08.blockNormSq h p (x - y) +
                a * 4 ^ j * (h / ↑d) * 32 ^ (-p) *
                  DPTheory.HG08.lpNormPow p ((1 / 2) • DPTheory.HG08.blockTailSum (x - y))
```

### `DPTheory.HG08.ftrl_weighted_btl` (`theorem`, L3861)

```lean
theorem DPTheory.HG08.ftrl_weighted_btl :
∀ {E : Type u_1} {K : Set E} (ℓ : ℕ → E → ℝ) (x : ℕ → E),
  (∀ (t : ℕ), x t ∈ K) →
    (∀ (t : ℕ),
        ∀ y ∈ K,
          ∑ s ∈ Finset.range t, ↑(s + 1) * ℓ s (x t) ≤ ∑ s ∈ Finset.range t, ↑(s + 1) * ℓ s y) →
      ∀ (T : ℕ) {y : E},
        y ∈ K →
          ∑ t ∈ Finset.range T, ↑(t + 1) * ℓ t (x (t + 1)) ≤ ∑ t ∈ Finset.range T, ↑(t + 1) * ℓ t y
```

### `DPTheory.HG08.ftrl_one_step_stability` (`theorem`, L3882)

```lean
theorem DPTheory.HG08.ftrl_one_step_stability :
∀ {d : ℕ} {h p lam : ℝ},
  0 < h →
    0 < ↑d →
      2 ≤ p →
        0 < lam →
          ∀ {K : Set (DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p))},
            Convex ℝ K →
              ∀ {Q : DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p) → ℝ},
                (∀ (u v : DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p)),
                    (Q u + Q v) / 2 - Q ((1 / 2) • (u + v)) ≥
                      lam / 4 * DPTheory.HG08.blockNormSq h p (u - v)) →
                  ∀ (g : ℕ → DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p))
                    (t : ℕ)
                    {xt xt1 : DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p)},
                    xt ∈ K →
                      xt1 ∈ K →
                        (∀ z ∈ K,
                            have W_t := ∑ s ∈ Finset.range t, ↑(s + 1);
                            have gbar :=
                              if W_t = 0 then 0
                              else (1 / W_t) • ∑ s ∈ Finset.range t, ↑(s + 1) • g s;
                            DPTheory.HG08.liftedIP gbar xt + Q xt ≤
                              DPTheory.HG08.liftedIP gbar z + Q z) →
                          (∀ z ∈ K,
                              ∑ s ∈ Finset.range (t + 1),
                                  ↑(s + 1) * (DPTheory.HG08.liftedIP (g s) xt1 + Q xt1) ≤
                                ∑ s ∈ Finset.range (t + 1),
                                  ↑(s + 1) * (DPTheory.HG08.liftedIP (g s) z + Q z)) →
                            have W_t := ∑ s ∈ Finset.range t, ↑(s + 1);
                            have gbar :=
                              if W_t = 0 then 0
                              else (1 / W_t) • ∑ s ∈ Finset.range t, ↑(s + 1) • g s;
                            ↑(t + 1) *
                                (DPTheory.HG08.liftedIP (g t) xt + Q xt -
                                  (DPTheory.HG08.liftedIP (g t) xt1 + Q xt1)) ≤
                              4 / lam * DPTheory.HG08.dualBlockNorm h p (g t - gbar) ^ 2
```

### `DPTheory.HG08.ftrl_weighted_regret_bound` (`theorem`, L4072)

```lean
theorem DPTheory.HG08.ftrl_weighted_regret_bound :
∀ {d T : ℕ} {h p lam : ℝ},
  0 < h →
    0 < ↑d →
      2 ≤ p →
        0 < lam →
          1 ≤ T →
            ∀ {K : Set (DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p))},
              Convex ℝ K →
                ∀ {Q : DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p) → ℝ},
                  (∀ (u v : DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p)),
                      (Q u + Q v) / 2 - Q ((1 / 2) • (u + v)) ≥
                        lam / 4 * DPTheory.HG08.blockNormSq h p (u - v)) →
                    ∀ (g x : ℕ → DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p)),
                      (∀ (t : ℕ), x t ∈ K) →
                        (∀ (t : ℕ),
                            ∀ z ∈ K,
                              have W_t := ∑ s ∈ Finset.range t, ↑(s + 1);
                              have gbar :=
                                if W_t = 0 then 0
                                else (1 / W_t) • ∑ s ∈ Finset.range t, ↑(s + 1) • g s;
                              DPTheory.HG08.liftedIP gbar (x t) + Q (x t) ≤
                                DPTheory.HG08.liftedIP gbar z + Q z) →
                          (∀ (t : ℕ),
                              ∀ z ∈ K,
                                ∑ s ∈ Finset.range t,
                                    ↑(s + 1) * (DPTheory.HG08.liftedIP (g s) (x t) + Q (x t)) ≤
                                  ∑ s ∈ Finset.range t,
                                    ↑(s + 1) * (DPTheory.HG08.liftedIP (g s) z + Q z)) →
                            ∀
                              {y :
                                DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p)},
                              y ∈ K →
                                (∑ t ∈ Finset.range T,
                                      ↑(t + 1) *
                                        (DPTheory.HG08.liftedIP (g t) (x t) + Q (x t) -
                                          (DPTheory.HG08.liftedIP (g t) y + Q y))) /
                                    ∑ t ∈ Finset.range T, ↑(t + 1) ≤
                                  8 / (lam * ↑T) *
                                    ((∑ t ∈ Finset.range T,
                                        DPTheory.HG08.dualBlockNorm h p
                                            (g t -
                                              have W_t := ∑ s ∈ Finset.range t, ↑(s + 1);
                                              if W_t = 0 then 0
                                              else
                                                (1 / W_t) • ∑ s ∈ Finset.range t, ↑(s + 1) • g s) ^
                                          2) /
                                      ↑T)
```

### `DPTheory.HG08.sco_phase_telescoping_sum` (`theorem`, L4152)

```lean
theorem DPTheory.HG08.sco_phase_telescoping_sum :
∀ {p a C1 C2 : ℝ},
  2 ≤ p →
    0 ≤ a →
      0 ≤ C1 →
        0 ≤ C2 →
          ∀ (J : ℕ) (F : ℕ → ℝ),
            (∀ j < J,
                F (j + 1) - F j ≤
                  C1 * a * (128 ^ (-↑j) + 2 ^ (-↑j / (p - 1))) + C2 * p * a * 2 ^ (-2 * ↑j / p)) →
              F J - F 0 ≤ (C1 * (2 + 2 * p) + C2 * p * (1 + p)) * a
```

### `DPTheory.HG08.erm_midpoint_stability_eq7` (`theorem`, L4245)

```lean
theorem DPTheory.HG08.erm_midpoint_stability_eq7 :
∀ {p A C N d0 d1 : ℝ},
  2 ≤ p →
    0 < A →
      0 < C →
        0 < N →
          0 ≤ d0 →
            0 ≤ d1 →
              A * d0 ^ 2 + 2 ^ (2 - p) * C * d1 ^ p ≤ 2 * (d0 + d1) / N →
                d0 + d1 ≤ 8 / (N * A) + 2 * (2 ^ p / (N * C)) ^ (1 / (p - 1))
```

### `DPTheory.HG08.vector_minimaxPrivRate_eq` (`theorem`, L4318)

```lean
theorem DPTheory.HG08.vector_minimaxPrivRate_eq :
∀ {p d E H : ℝ},
  2 ≤ p →
    0 < d →
      0 < E →
        1 ≤ H →
          DPTheory.HG08.minimaxPrivRate p d 1 E H =
            min 1 (min ((d * H / E ^ 2) ^ (1 / p)) (d ^ (1 - 1 / p) * H ^ (1 / p) / E))
```

### `DPTheory.HG08.vector_intermediate_regime_eq` (`theorem`, L4336)

```lean
theorem DPTheory.HG08.vector_intermediate_regime_eq :
∀ {p d E H : ℝ},
  2 ≤ p →
    0 < d →
      1 ≤ H →
        √(d * H) ≤ E → E ≤ d → DPTheory.HG08.minimaxPrivRate p d 1 E H = (d * H / E ^ 2) ^ (1 / p)
```

### `DPTheory.HG08.lp_upper_calibration_bound` (`theorem`, L4376)

```lean
theorem DPTheory.HG08.lp_upper_calibration_bound :
∀ {p d E H : ℝ},
  2 ≤ p →
    0 < d →
      0 < E →
        0 < H →
          have h := E / (p * √H);
          have a := (d / h ^ 2) ^ (1 / p);
          a = p ^ (2 / p) * (d * H / E ^ 2) ^ (1 / p) ∧ a ≤ 3 * (d * H / E ^ 2) ^ (1 / p)
```

### `DPTheory.HG08.small_delta_log_equivalence` (`theorem`, L4427)

```lean
theorem DPTheory.HG08.small_delta_log_equivalence :
∀ {n η δ : ℝ},
  1 < n →
    0 < η → 0 < δ → δ ≤ n ^ (-(1 + η)) → Real.log (1 / δ) ≤ (1 + 1 / η) * Real.log (1 / (n * δ))
```

### `DPTheory.HG08.fenchel_power_sup_le` (`theorem`, L4463)

```lean
theorem DPTheory.HG08.fenchel_power_sup_le :
∀ {s κ t z : ℝ},
  1 < s →
    0 < κ →
      0 ≤ z →
        |t| * z - 2 * κ * z ^ s ≤
          |t| ^ DPTheory.HG08.dualExp s /
            (DPTheory.HG08.dualExp s * (2 * s * κ) ^ (DPTheory.HG08.dualExp s - 1))
```

### `DPTheory.HG08.fenchel_power_sup_attained` (`theorem`, L4503)

```lean
theorem DPTheory.HG08.fenchel_power_sup_attained :
∀ {s κ t : ℝ},
  1 < s →
    0 < κ →
      have zstar := (|t| / (2 * s * κ)) ^ (1 / (s - 1));
      0 ≤ zstar ∧
        |t| * zstar - 2 * κ * zstar ^ s =
          |t| ^ DPTheory.HG08.dualExp s /
            (DPTheory.HG08.dualExp s * (2 * s * κ) ^ (DPTheory.HG08.dualExp s - 1))
```

### `DPTheory.HG08.section5_renyi_to_epsDelta` (`theorem`, L4557)

```lean
theorem DPTheory.HG08.section5_renyi_to_epsDelta :
∀ {β : Type u_1} [inst : MeasurableSpace β] {π π' : MeasureTheory.Measure β}
  [MeasureTheory.IsProbabilityMeasure π] [MeasureTheory.IsProbabilityMeasure π'] {s ε δ : ℝ},
  2 ≤ s →
    0 < ε →
      ε ≤ 1 →
        0 < δ →
          1 ≤ Real.log (1 / δ) →
            (have H := Real.log (1 / δ);
              have s' := DPTheory.HG08.dualExp s;
              have α := 1 + 2 * H / ε;
              DPTheory.renyiDiv α π π' ≤
                ENNReal.ofReal (8 * α ^ s' * ε ^ s' / (1000 * H ^ (s' - 1)) / (α - 1))) →
              DPTheory.EpsDeltaClose π π' ε δ
```

### `DPTheory.HG08.donsker_varadhan_klDiv` (`theorem`, L4641)

```lean
theorem DPTheory.HG08.donsker_varadhan_klDiv :
∀ {β : Type u_1} [inst : MeasurableSpace β] {μ ν : MeasureTheory.Measure β}
  [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν],
  InformationTheory.klDiv μ ν ≠ ⊤ →
    ∀ {f : β → ℝ},
      Measurable f →
        ∀ {M : ℝ},
          (∀ (x : β), |f x| ≤ M) →
            ∫ (x : β), f x ∂μ - Real.log (∫ (x : β), Real.exp (f x) ∂ν) ≤
              (InformationTheory.klDiv μ ν).toReal
```

### `DPTheory.HG08.kl_ge_two_kappa_pow` (`theorem`, L4727)

```lean
theorem DPTheory.HG08.kl_ge_two_kappa_pow :
∀ {β : Type u_1} [inst : MeasurableSpace β] {π π' : MeasureTheory.Measure β}
  [MeasureTheory.IsProbabilityMeasure π] [MeasureTheory.IsProbabilityMeasure π'],
  InformationTheory.klDiv π π' ≠ ⊤ →
    ∀ {l κ W M : ℝ},
      1 < l →
        0 < κ →
          0 ≤ W →
            ∀ {g : β → ℝ},
              Measurable g →
                (∀ (x : β), |g x| ≤ M) →
                  W ≤ ∫ (x : β), g x ∂π - ∫ (x : β), g x ∂π' →
                    (∀ (t : ℝ),
                        0 < t →
                          Real.log (∫ (x : β), Real.exp (t * (g x - ∫ (y : β), g y ∂π')) ∂π') ≤
                            t ^ DPTheory.HG08.dualExp l /
                              (DPTheory.HG08.dualExp l *
                                (2 * l * κ) ^ (DPTheory.HG08.dualExp l - 1))) →
                      2 * κ * W ^ l ≤ (InformationTheory.klDiv π π').toReal
```

### `DPTheory.HG08.gibbs_kl_generalization_bound` (`theorem`, L4797)

```lean
theorem DPTheory.HG08.gibbs_kl_generalization_bound :
∀ {l n k Rl W kl1 kl2 : ℝ},
  2 ≤ l →
    0 < n →
      0 < k →
        0 < Rl →
          0 ≤ W →
            2 * (k * (Rl * n ^ (-(1 / l))) / (2 ^ l * Rl ^ l)) * W ^ l ≤ kl1 →
              2 * (k * (Rl * n ^ (-(1 / l))) / (2 ^ l * Rl ^ l)) * W ^ l ≤ kl2 →
                kl1 + kl2 ≤ 2 * k * W / n →
                  have N := Rl * n ^ (-(1 / l));
                  W ≤ (2 ^ l * Rl ^ l / (n * N)) ^ (1 / (l - 1)) ∧
                    (2 ^ l * Rl ^ l / (n * N)) ^ (1 / (l - 1)) ≤ 4 * N
```

### `DPTheory.HG08.gibbs_scaling_utility_bound` (`theorem`, L4865)

```lean
theorem DPTheory.HG08.gibbs_scaling_utility_bound :
∀ {Z : ℝ → ℝ} {k D E_V : ℝ},
  0 < k →
    0 < Z k →
      HasDerivAt Z (-E_V * Z k) k →
        (∀ (t : ℝ), 0 < t → t < 1 → t ^ D * Z (k * t) ≤ Z k) → k * E_V ≤ D
```

### `DPTheory.HG08.gibbsPartition_pos_and_integrable` (`theorem`, L4918)

```lean
theorem DPTheory.HG08.gibbsPartition_pos_and_integrable :
∀ {β : Type u_1} [inst : MeasurableSpace β] {ν : MeasureTheory.Measure β}
  [MeasureTheory.IsFiniteMeasure ν],
  ν Set.univ ≠ 0 →
    ∀ (k : ℝ) {V : β → ℝ},
      Measurable V →
        ∀ {B : ℝ},
          (∀ (x : β), |V x| ≤ B) →
            0 < DPTheory.HG08.gibbsPartition ν k V ∧
              MeasureTheory.Integrable (fun x => Real.exp (-k * V x)) ν
```

### `DPTheory.HG08.gibbsMeasure_isProbabilityMeasure` (`theorem`, L4946)

```lean
theorem DPTheory.HG08.gibbsMeasure_isProbabilityMeasure :
∀ {β : Type u_1} [inst : MeasurableSpace β] {ν : MeasureTheory.Measure β}
  [MeasureTheory.IsFiniteMeasure ν],
  ν Set.univ ≠ 0 →
    ∀ (k : ℝ) {V : β → ℝ},
      Measurable V →
        ∀ {B : ℝ},
          (∀ (x : β), |V x| ≤ B) →
            MeasureTheory.IsProbabilityMeasure (DPTheory.HG08.gibbsMeasure ν k V)
```

### `DPTheory.HG08.pureDP_gibbs_saturation` (`theorem`, L4959)

```lean
theorem DPTheory.HG08.pureDP_gibbs_saturation :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {Adj : α → α → Prop}
  {ν : MeasureTheory.Measure β} [MeasureTheory.IsFiniteMeasure ν],
  ν Set.univ ≠ 0 →
    ∀ {n ε : ℝ},
      0 < n →
        0 ≤ ε →
          ∀ (V : α → β → ℝ),
            (∀ (S : α), Measurable (V S)) →
              (∀ (S : α), ∃ B, ∀ (x : β), |V S x| ≤ B) →
                (∀ (S S' : α), Adj S S' → ∀ (x : β), |V S x - V S' x| ≤ 2 / n) →
                  have k := n * ε / 4;
                  DPTheory.ProbPureDP (fun S => DPTheory.HG08.gibbsMeasure ν k (V S)) Adj ε ∧
                    (∀ (δ : ℝ),
                        0 ≤ δ →
                          DPTheory.ProbApproxDP (fun S => DPTheory.HG08.gibbsMeasure ν k (V S)) Adj
                            ε δ) ∧
                      ∀ (D : ℝ), 0 < ε → D / k = 4 * D / (n * ε)
```

### `DPTheory.HG08.signVal_sq` (`theorem`, L5075)

```lean
theorem DPTheory.HG08.signVal_sq :
∀ (b : Bool), DPTheory.HG08.signVal b ^ 2 = 1
```

### `DPTheory.HG08.mul_deriv_rademacherWeight` (`theorem`, L5078)

```lean
theorem DPTheory.HG08.mul_deriv_rademacherWeight :
∀ (z : ℝ) (b : Bool),
  (1 - z ^ 2) * (DPTheory.HG08.signVal b / 2) =
    (DPTheory.HG08.signVal b - z) * DPTheory.HG08.rademacherWeight z b
```

### `DPTheory.HG08.hasDerivAt_rademacherWeight` (`theorem`, L5082)

```lean
theorem DPTheory.HG08.hasDerivAt_rademacherWeight :
∀ (z : ℝ) (b : Bool),
  HasDerivAt (fun t => DPTheory.HG08.rademacherWeight t b) (DPTheory.HG08.signVal b / 2) z
```

### `DPTheory.HG08.hasDerivAt_rademacherProdWeight` (`theorem`, L5112)

```lean
theorem DPTheory.HG08.hasDerivAt_rademacherProdWeight :
∀ {M : ℕ} (b : Fin M → Bool) (z : ℝ),
  HasDerivAt (fun t => DPTheory.HG08.rademacherProdWeight t b)
    (∑ l,
      DPTheory.HG08.signVal (b l) / 2 *
        ∏ j ∈ Finset.univ.erase l, DPTheory.HG08.rademacherWeight z (b j))
    z
```

### `DPTheory.HG08.one_sub_sq_mul_rademacherProdWeight_deriv` (`theorem`, L5117)

```lean
theorem DPTheory.HG08.one_sub_sq_mul_rademacherProdWeight_deriv :
∀ {M : ℕ} (b : Fin M → Bool) (z : ℝ),
  (1 - z ^ 2) *
      ∑ l,
        DPTheory.HG08.signVal (b l) / 2 *
          ∏ j ∈ Finset.univ.erase l, DPTheory.HG08.rademacherWeight z (b j) =
    (∑ l, (DPTheory.HG08.signVal (b l) - z)) * DPTheory.HG08.rademacherProdWeight z b
```

### `DPTheory.HG08.fingerprinting_identity_1d` (`theorem`, L5138)

```lean
theorem DPTheory.HG08.fingerprinting_identity_1d :
∀ {M : ℕ} (g : (Fin M → Bool) → ℝ),
  ∫ (z : ℝ) in -1..1,
      1 / 2 *
        ∑ b,
          (g b * ∑ l, (DPTheory.HG08.signVal (b l) - z)) * DPTheory.HG08.rademacherProdWeight z b =
    2 * ∫ (z : ℝ) in -1..1, 1 / 2 * (z * ∑ b, g b * DPTheory.HG08.rademacherProdWeight z b)
```

### `DPTheory.HG08.fingerprinting_identity_eq12` (`theorem`, L5211)

```lean
theorem DPTheory.HG08.fingerprinting_identity_eq12 :
∀ {D : ℕ} (M_c : Fin D → ℕ) (g : (c : Fin D) → (Fin (M_c c) → Bool) → ℝ),
  ∑ c,
      ∫ (z : ℝ) in -1..1,
        1 / 2 *
          ∑ b,
            (g c b * ∑ l, (DPTheory.HG08.signVal (b l) - z)) *
              DPTheory.HG08.rademacherProdWeight z b =
    2 * ∑ c, ∫ (z : ℝ) in -1..1, 1 / 2 * (z * ∑ b, g c b * DPTheory.HG08.rademacherProdWeight z b)
```

### `DPTheory.HG08.sparsePrototype_lpNorm_q_le` (`theorem`, L5229)

```lean
theorem DPTheory.HG08.sparsePrototype_lpNorm_q_le :
∀ {d s : ℕ} {q : ℝ},
  0 < q →
    ∀ {z : Fin d → ℝ} {S : Finset (Fin d)},
      S.card ≤ s →
        (∀ j ∉ S, z j = 0) → (∀ (j : Fin d), |z j| ≤ 1) → DPTheory.HG08.lpNorm q z ≤ ↑s ^ (1 / q)
```

### `DPTheory.HG08.sparsePrototype_lipschitz` (`theorem`, L5251)

```lean
theorem DPTheory.HG08.sparsePrototype_lipschitz :
∀ {d s : ℕ} {p : ℝ},
  1 < p →
    1 ≤ s →
      ∀ {z : Fin d → ℝ} {S : Finset (Fin d)},
        S.card ≤ s →
          (∀ j ∉ S, z j = 0) →
            (∀ (j : Fin d), |z j| ≤ 1) →
              ∀ (x y : Fin d → ℝ),
                |-DPTheory.HG08.vecIP z x / ↑s ^ (1 / DPTheory.HG08.dualExp p) -
                      -DPTheory.HG08.vecIP z y / ↑s ^ (1 / DPTheory.HG08.dualExp p)| ≤
                  DPTheory.HG08.lpNorm p (x - y)
```

### `DPTheory.HG08.scaled_clipped_l2_le_sqrt_dim` (`theorem`, L5275)

```lean
theorem DPTheory.HG08.scaled_clipped_l2_le_sqrt_dim :
∀ {d : ℕ} {p : ℝ},
  2 ≤ p →
    ∀ {x : Fin d → ℝ},
      DPTheory.HG08.lpNorm p x ≤ 1 →
        have W := fun j => ↑d ^ (1 / p) * x j;
        have V := DPTheory.HG08.clipVec 1000 W;
        DPTheory.HG08.lpNorm 2 W ≤ √↑d ∧ DPTheory.HG08.lpNorm 2 V ≤ √↑d
```

### `DPTheory.HG08.clipping_inner_product_cost` (`theorem`, L5312)

```lean
theorem DPTheory.HG08.clipping_inner_product_cost :
∀ {D : ℕ} (P W : Fin D → ℝ),
  (∀ (j : Fin D), |P j| ≤ 1) →
    DPTheory.HG08.vecIP P W - DPTheory.HG08.vecIP P (DPTheory.HG08.clipVec 1000 W) ≤
      (∑ j, W j ^ 2) / 1000
```

### `DPTheory.HG08.abs_score_le_two_D` (`theorem`, L5337)

```lean
theorem DPTheory.HG08.abs_score_le_two_D :
∀ {D : ℕ} (V z P : Fin D → ℝ) (I : Fin D → Bool),
  DPTheory.HG08.lpNorm 2 V ≤ √↑D →
    (∀ (j : Fin D), |z j| ≤ 1) →
      (∀ (j : Fin D), |P j| ≤ 1) → |∑ j, if I j = true then V j * (z j - P j) else 0| ≤ 2 * ↑D
```

### `DPTheory.HG08.approxDP_score_transfer_eq13` (`theorem`, L5399)

```lean
theorem DPTheory.HG08.approxDP_score_transfer_eq13 :
∀ {β : Type u_1} [inst : MeasurableSpace β] {μ ν : MeasureTheory.Measure β}
  [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν] {x Δ D σ : ℝ},
  0 ≤ x →
    0 ≤ Δ →
      0 < D →
        0 < σ →
          DPTheory.EpsDeltaClose μ ν x Δ →
            DPTheory.EpsDeltaClose ν μ x Δ →
              ∀ {X : β → ℝ},
                Measurable X →
                  (∀ (ω : β), |X ω| ≤ 2 * D) →
                    ∫ (ω : β), X ω ∂ν = 0 →
                      ∫ (ω : β), |X ω| ∂ν ≤ 2 * σ →
                        (∀ (z : ℝ),
                            0 ≤ z → (ν {ω | z ≤ X ω}).toReal ≤ Real.exp (-z ^ 2 / (2 * σ ^ 2))) →
                          ∫ (ω : β), X ω ∂μ ≤ 10 * σ * √x + 4 * D * Δ
```

### `DPTheory.HG08.approxDP_group_score_transfer_eq13` (`theorem`, L5651)

```lean
theorem DPTheory.HG08.approxDP_group_score_transfer_eq13 :
∀ {n K : ℕ} {Z : Type u_1} {β : Type u_2} [inst : DecidableEq Z] [inst_1 : MeasurableSpace β]
  {M : (Fin n → Z) → MeasureTheory.Measure β} {ε δ D σ : ℝ},
  DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
    0 < D →
      0 < σ →
        ∀ {S S' : Fin n → Z},
          DPTheory.HammingDist S S' ≤ K →
            ∀ {X : β → ℝ},
              Measurable X →
                (∀ (ω : β), |X ω| ≤ 2 * D) →
                  ∫ (ω : β), X ω ∂M S' = 0 →
                    ∫ (ω : β), |X ω| ∂M S' ≤ 2 * σ →
                      (∀ (z : ℝ),
                          0 ≤ z → ((M S') {ω | z ≤ X ω}).toReal ≤ Real.exp (-z ^ 2 / (2 * σ ^ 2))) →
                        ∫ (ω : β), X ω ∂M S ≤
                          10 * σ * √(↑K * ε) +
                            4 * D * ((∑ i ∈ Finset.range K, Real.exp (↑i * ε)) * δ)
```

### `DPTheory.HG08.erm_delta_sum_bound_t1` (`theorem`, L5681)

```lean
theorem DPTheory.HG08.erm_delta_sum_bound_t1 :
∀ {M n δ : ℝ}, 0 < n → M ≤ n → 0 ≤ δ → δ ≤ 1 / (400 * n) → M * δ ≤ 1 / 400
```

### `DPTheory.HG08.erm_delta_sum_bound_tgt1` (`theorem`, L5689)

```lean
theorem DPTheory.HG08.erm_delta_sum_bound_tgt1 :
∀ {n γ₀ δ H₀ : ℝ},
  0 < n →
    0 < δ →
      0 ≤ H₀ →
        H₀ ≤ Real.log (1 / (n * δ)) →
          0 ≤ γ₀ → γ₀ ≤ 10 ^ (-22) → n * γ₀ * δ * Real.exp (10 ^ (-8) * H₀) ≤ 10 ^ (-22)
```

### `DPTheory.HG08.sco_delta_sum_bound` (`theorem`, L5717)

```lean
theorem DPTheory.HG08.sco_delta_sum_bound :
∀ {n γ₀ δ H₀ : ℝ},
  0 < n →
    0 < δ →
      1 ≤ H₀ →
        H₀ ≤ Real.log (1 / (n * δ)) →
          0 ≤ γ₀ → γ₀ ≤ 10 ^ (-22) → n * γ₀ * δ * Real.exp (2 + 2 * 10 ^ (-8) * H₀) ≤ 10 ^ (-20)
```

### `DPTheory.HG08.scalar_erm_dp_lower_bound` (`theorem`, L5752)

```lean
theorem DPTheory.HG08.scalar_erm_dp_lower_bound :
∀ {n k : ℕ} {Z : Type u_1} {β : Type u_2} [inst : DecidableEq Z] [inst_1 : MeasurableSpace β]
  {M : (Fin n → Z) → MeasureTheory.Measure β} {ε δ : ℝ},
  DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
    ↑k * ε ≤ 1 →
      ∀ {S_pos S_neg : Fin n → Z},
        DPTheory.HammingDist S_pos S_neg ≤ k →
          ∀ {E : Set β},
            MeasurableSet E →
              (1 - Real.exp 1 * ↑k * δ) / Real.exp 1 ≤ ((M S_pos) Eᶜ).toReal + ((M S_neg) E).toReal
```

### `DPTheory.HG08.nonprivate_lecam_affinity_bound` (`theorem`, L5810)

```lean
theorem DPTheory.HG08.nonprivate_lecam_affinity_bound :
∀ {k n : ℕ},
  1 ≤ k →
    k ≤ n →
      have τ := √(↑k / ↑n) / 10;
      1 - τ ^ 2 / ↑k ≤ 1 - (1 - √(1 - τ ^ 2)) / ↑k ∧
        1 - ↑n * τ ^ 2 / ↑k ≤ (1 - τ ^ 2 / ↑k) ^ n ∧
          √(1 - (1 - τ ^ 2 / ↑k) ^ (2 * n)) ≤ √(2 * ↑n * τ ^ 2 / ↑k) ∧
            √(2 * ↑n * τ ^ 2 / ↑k) < 1 / 6
```

### `DPTheory.HG08.fingerprinting_contradiction_core` (`theorem`, L5880)

```lean
theorem DPTheory.HG08.fingerprinting_contradiction_core :
∀ {M : ℕ} {D innerPV u E γ Δ_sum : ℝ},
  0 < D →
    ∀ (E_X : Fin M → ℝ),
      28e-3 * D < 2 * innerPV →
        ∑ l, E_X l = 2 * innerPV →
          ∑ l, E_X l ≤ 10000 * √(u * ↑M * E * γ) + 4 * D * Δ_sum →
            10000 * √(u * ↑M * E * γ) ≤ 1e-3 * D → Δ_sum ≤ 1 / 400 → False
```

### `DPTheory.HG08.fingerprinting_intermediate_rate_eq10` (`theorem`, L5900)

```lean
theorem DPTheory.HG08.fingerprinting_intermediate_rate_eq10 :
∀ {p d E H₀ s : ℝ},
  2 ≤ p →
    0 < d →
      0 < E →
        0 < H₀ →
          d ^ 2 * H₀ / E ^ 2 ≤ s →
            s ≤ 2 * (d ^ 2 * H₀ / E ^ 2) →
              have γ := 10 ^ (-22) * (d / E * √(H₀ / s));
              10 ^ (-23) * (d * H₀ / E ^ 2) ^ (1 / p) ≤ γ * (s / d) ^ (1 / p)
```

### `DPTheory.HG08.gramMatrix_isHermitian` (`theorem`, L5966)

```lean
theorem DPTheory.HG08.gramMatrix_isHermitian :
∀ {m b : ℕ} (X : Matrix (Fin m) (Fin b) ℝ), (DPTheory.HG08.gramMatrix X).IsHermitian
```

### `DPTheory.HG08.gramMatrix_posSemidef` (`theorem`, L5971)

```lean
theorem DPTheory.HG08.gramMatrix_posSemidef :
∀ {m b : ℕ} (X : Matrix (Fin m) (Fin b) ℝ), (DPTheory.HG08.gramMatrix X).PosSemidef
```

### `DPTheory.HG08.gramMatrix_eigenvalues_nonneg` (`theorem`, L5984)

```lean
theorem DPTheory.HG08.gramMatrix_eigenvalues_nonneg :
∀ {m b : ℕ} (X : Matrix (Fin m) (Fin b) ℝ) (i : Fin m), 0 ≤ ⋯.eigenvalues i
```

### `DPTheory.HG08.gramEigenvectorMat_mul_transpose` (`theorem`, L5993)

```lean
theorem DPTheory.HG08.gramEigenvectorMat_mul_transpose :
∀ {m b : ℕ} (X : Matrix (Fin m) (Fin b) ℝ),
  DPTheory.HG08.gramEigenvectorMat X * (DPTheory.HG08.gramEigenvectorMat X).transpose = 1
```

### `DPTheory.HG08.transpose_mul_gramEigenvectorMat` (`theorem`, L5999)

```lean
theorem DPTheory.HG08.transpose_mul_gramEigenvectorMat :
∀ {m b : ℕ} (X : Matrix (Fin m) (Fin b) ℝ),
  (DPTheory.HG08.gramEigenvectorMat X).transpose * DPTheory.HG08.gramEigenvectorMat X = 1
```

### `DPTheory.HG08.gramMatrix_spectral_decomp` (`theorem`, L6005)

```lean
theorem DPTheory.HG08.gramMatrix_spectral_decomp :
∀ {m b : ℕ} (X : Matrix (Fin m) (Fin b) ℝ),
  DPTheory.HG08.gramMatrix X =
    DPTheory.HG08.gramEigenvectorMat X * Matrix.diagonal ⋯.eigenvalues *
      (DPTheory.HG08.gramEigenvectorMat X).transpose
```

### `DPTheory.HG08.singularVal_nonneg` (`theorem`, L6018)

```lean
theorem DPTheory.HG08.singularVal_nonneg :
∀ {m b : ℕ} (X : Matrix (Fin m) (Fin b) ℝ) (i : Fin m), 0 ≤ DPTheory.HG08.singularVal X i
```

### `DPTheory.HG08.singularVal_sq` (`theorem`, L6022)

```lean
theorem DPTheory.HG08.singularVal_sq :
∀ {m b : ℕ} (X : Matrix (Fin m) (Fin b) ℝ) (i : Fin m),
  DPTheory.HG08.singularVal X i ^ 2 = ⋯.eigenvalues i
```

### `DPTheory.HG08.frobNormSq_nonneg` (`theorem`, L6038)

```lean
theorem DPTheory.HG08.frobNormSq_nonneg :
∀ {m b : ℕ} (X : Matrix (Fin m) (Fin b) ℝ), 0 ≤ DPTheory.HG08.frobNormSq X
```

### `DPTheory.HG08.trace_gramMatrix_eq_frobNormSq` (`theorem`, L6041)

```lean
theorem DPTheory.HG08.trace_gramMatrix_eq_frobNormSq :
∀ {m b : ℕ} (X : Matrix (Fin m) (Fin b) ℝ),
  (DPTheory.HG08.gramMatrix X).trace = DPTheory.HG08.frobNormSq X
```

### `DPTheory.HG08.schattenNormPow_two_eq_frobNormSq` (`theorem`, L6048)

```lean
theorem DPTheory.HG08.schattenNormPow_two_eq_frobNormSq :
∀ {m b : ℕ} (X : Matrix (Fin m) (Fin b) ℝ),
  ∑ i, DPTheory.HG08.singularVal X i ^ 2 = DPTheory.HG08.frobNormSq X
```

### `DPTheory.HG08.schattenNorm_q_le_of_rank_le` (`theorem`, L6068)

```lean
theorem DPTheory.HG08.schattenNorm_q_le_of_rank_le :
∀ {m b s : ℕ} {q : ℝ},
  0 < q →
    ∀ {Z : Matrix (Fin m) (Fin b) ℝ},
      {i | DPTheory.HG08.singularVal Z i ≠ 0}.card ≤ s →
        DPTheory.HG08.schattenNorm q Z ≤ ↑s ^ (1 / q) * DPTheory.HG08.schattenInfNorm Z
```

### `DPTheory.HG08.schattenNorm_interp` (`theorem`, L6104)

```lean
theorem DPTheory.HG08.schattenNorm_interp :
∀ {m b : ℕ} {r p : ℝ},
  0 < r →
    r ≤ p →
      ∀ (X : Matrix (Fin m) (Fin b) ℝ),
        DPTheory.HG08.schattenNorm p X ≤
          DPTheory.HG08.schattenInfNorm X ^ (1 - r / p) * DPTheory.HG08.schattenNorm r X ^ (r / p)
```

### `DPTheory.HG08.spectralProj_transpose` (`theorem`, L6120)

```lean
theorem DPTheory.HG08.spectralProj_transpose :
∀ {m b : ℕ} (X : Matrix (Fin m) (Fin b) ℝ) (S : Finset (Fin m)),
  (DPTheory.HG08.spectralProj X S).transpose = DPTheory.HG08.spectralProj X S
```

### `DPTheory.HG08.gramMatrix_spectralProj_mul` (`theorem`, L6125)

```lean
theorem DPTheory.HG08.gramMatrix_spectralProj_mul :
∀ {m b : ℕ} (X : Matrix (Fin m) (Fin b) ℝ) (S : Finset (Fin m)),
  DPTheory.HG08.gramMatrix (DPTheory.HG08.spectralProj X S * X) =
    (DPTheory.HG08.gramEigenvectorMat X *
        Matrix.diagonal fun i => if i ∈ S then ⋯.eigenvalues i else 0) *
      (DPTheory.HG08.gramEigenvectorMat X).transpose
```

### `DPTheory.HG08.frobNormSq_spectralProj_mul` (`theorem`, L6152)

```lean
theorem DPTheory.HG08.frobNormSq_spectralProj_mul :
∀ {m b : ℕ} (X : Matrix (Fin m) (Fin b) ℝ) (S : Finset (Fin m)),
  DPTheory.HG08.frobNormSq (DPTheory.HG08.spectralProj X S * X) =
    ∑ i ∈ S, DPTheory.HG08.singularVal X i ^ 2
```

### `DPTheory.HG08.quadForm_gramMatrix_spectralProj_le` (`theorem`, L6167)

```lean
theorem DPTheory.HG08.quadForm_gramMatrix_spectralProj_le :
∀ {m b : ℕ} (X : Matrix (Fin m) (Fin b) ℝ) (S : Finset (Fin m)) {B : ℝ},
  0 ≤ B →
    (∀ i ∈ S, DPTheory.HG08.singularVal X i ≤ B) →
      ∀ (v : Fin m → ℝ),
        v ⬝ᵥ (DPTheory.HG08.gramMatrix (DPTheory.HG08.spectralProj X S * X)).mulVec v ≤
          B ^ 2 * v ⬝ᵥ v
```

### `DPTheory.HG08.matrixSpectralLift_sum_eq` (`theorem`, L6219)

```lean
theorem DPTheory.HG08.matrixSpectralLift_sum_eq :
∀ {m b : ℕ} {h p : ℝ},
  0 < h →
    h ≤ ↑m →
      2 ≤ p → ∀ (X : Matrix (Fin m) (Fin b) ℝ), ∑ i, DPTheory.HG08.matrixSpectralLift h p X i = X
```

### `DPTheory.HG08.matrixSpectralLift_norm_bounds` (`theorem`, L6331)

```lean
theorem DPTheory.HG08.matrixSpectralLift_norm_bounds :
∀ {m b : ℕ} {h p : ℝ},
  1 ≤ h →
    h ≤ ↑m →
      2 ≤ p →
        ∀ {X : Matrix (Fin m) (Fin b) ℝ},
          DPTheory.HG08.schattenNorm p X ≤ 1 →
            DPTheory.HG08.frobNormSq (DPTheory.HG08.matrixSpectralLift h p X 0) ≤ h ^ (1 - 2 / p) ∧
              ∀ (i : Fin (DPTheory.HG08.numBlockSteps h (↑m) p + 1)),
                0 < ↑i →
                  ∀ (v : Fin m → ℝ),
                    v ⬝ᵥ
                        (DPTheory.HG08.gramMatrix (DPTheory.HG08.matrixSpectralLift h p X i)).mulVec
                          v ≤
                      (2 * DPTheory.HG08.blockThresh h (↑m) p ↑i ^ (-(1 / p))) ^ 2 * v ⬝ᵥ v
```

### `DPTheory.HG08.gramMatrix_spectralClip` (`theorem`, L6515)

```lean
theorem DPTheory.HG08.gramMatrix_spectralClip :
∀ {m b : ℕ} {t : ℝ},
  0 ≤ t →
    ∀ (G : Matrix (Fin m) (Fin b) ℝ),
      DPTheory.HG08.gramMatrix (DPTheory.HG08.spectralClip t G) =
        (DPTheory.HG08.gramEigenvectorMat G *
            Matrix.diagonal fun i => min t (DPTheory.HG08.singularVal G i) ^ 2) *
          (DPTheory.HG08.gramEigenvectorMat G).transpose
```

### `DPTheory.HG08.frobNormSq_spectralClip_le` (`theorem`, L6550)

```lean
theorem DPTheory.HG08.frobNormSq_spectralClip_le :
∀ {m b : ℕ} {q t : ℝ},
  1 < q →
    q ≤ 2 →
      0 < t →
        ∀ {G : Matrix (Fin m) (Fin b) ℝ},
          DPTheory.HG08.schattenNorm q G ≤ 1 →
            DPTheory.HG08.frobNormSq (DPTheory.HG08.spectralClip t G) ≤ t ^ (2 - q)
```

### `DPTheory.HG08.nuclearTail_sub_spectralClip_le` (`theorem`, L6573)

```lean
theorem DPTheory.HG08.nuclearTail_sub_spectralClip_le :
∀ {m b : ℕ} {q t : ℝ},
  1 < q →
    0 < t →
      ∀ {G : Matrix (Fin m) (Fin b) ℝ},
        DPTheory.HG08.schattenNorm q G ≤ 1 →
          ∑ i, max 0 (DPTheory.HG08.singularVal G i - t) ≤ t ^ (1 - q)
```

### `DPTheory.HG08.matrix_rate_breakpoint_intermediate` (`theorem`, L6592)

```lean
theorem DPTheory.HG08.matrix_rate_breakpoint_intermediate :
∀ {p m b E H : ℝ},
  2 ≤ p →
    0 < m →
      0 < b →
        1 ≤ H →
          √(m * b * H) ≤ E →
            E ≤ m * b →
              E ≤ m * b * √(H / b) →
                DPTheory.HG08.minimaxPrivRate p m b E H = (m * b * H / E ^ 2) ^ (1 / p)
```

### `DPTheory.HG08.matrix_fingerprinting_intermediate_rate_eq10` (`theorem`, L6682)

```lean
theorem DPTheory.HG08.matrix_fingerprinting_intermediate_rate_eq10 :
∀ {p m b E H₀ s : ℝ},
  2 ≤ p →
    0 < m →
      0 < b →
        0 < E →
          0 < H₀ →
            m ^ 2 * b * H₀ / E ^ 2 ≤ s →
              s ≤ 2 * (m ^ 2 * b * H₀ / E ^ 2) →
                have D := m * b;
                have u := s * b;
                have γ := 10 ^ (-22) * (D / E * √(H₀ / u));
                10 ^ (-23) * (D * H₀ / E ^ 2) ^ (1 / p) ≤ γ * (s / m) ^ (1 / p)
```

### `DPTheory.HG08.continuous_lpNorm_gibbs` (`theorem`, L6797)

```lean
theorem DPTheory.HG08.continuous_lpNorm_gibbs :
∀ {d : ℕ} {p : ℝ}, 0 < p → Continuous (DPTheory.HG08.lpNorm p)
```

### `DPTheory.HG08.lpUnitBall_isClosed` (`theorem`, L6804)

```lean
theorem DPTheory.HG08.lpUnitBall_isClosed :
∀ {d : ℕ} {p : ℝ}, 0 < p → IsClosed (DPTheory.HG08.lpUnitBall d p)
```

### `DPTheory.HG08.lpUnitBall_isCompact` (`theorem`, L6808)

```lean
theorem DPTheory.HG08.lpUnitBall_isCompact :
∀ {d : ℕ} {p : ℝ}, 0 < p → IsCompact (DPTheory.HG08.lpUnitBall d p)
```

### `DPTheory.HG08.lpUnitBall_convex` (`theorem`, L6816)

```lean
theorem DPTheory.HG08.lpUnitBall_convex :
∀ {d : ℕ} {p : ℝ}, 1 ≤ p → Convex ℝ (DPTheory.HG08.lpUnitBall d p)
```

### `DPTheory.HG08.lpUnitBall_zero_mem` (`theorem`, L6828)

```lean
theorem DPTheory.HG08.lpUnitBall_zero_mem :
∀ {d : ℕ} {p : ℝ}, 0 < p → 0 ∈ DPTheory.HG08.lpUnitBall d p
```

### `DPTheory.HG08.lpBallMeasure_isFiniteMeasure` (`theorem`, L6833)

```lean
theorem DPTheory.HG08.lpBallMeasure_isFiniteMeasure :
∀ {d : ℕ} {p : ℝ}, 0 < p → MeasureTheory.IsFiniteMeasure (DPTheory.HG08.lpBallMeasure d p)
```

### `DPTheory.HG08.lpBallMeasure_univ_ne_zero` (`theorem`, L6847)

```lean
theorem DPTheory.HG08.lpBallMeasure_univ_ne_zero :
∀ {d : ℕ} {p : ℝ}, 1 ≤ d → 0 < p → (DPTheory.HG08.lpBallMeasure d p) Set.univ ≠ 0
```

### `DPTheory.HG08.gibbsMeasure_lpBall_ae_mem` (`theorem`, L6880)

```lean
theorem DPTheory.HG08.gibbsMeasure_lpBall_ae_mem :
∀ {d : ℕ} {p k : ℝ},
  0 < p →
    ∀ (V : (Fin d → ℝ) → ℝ),
      ∀ᵐ (x : Fin d → ℝ) ∂DPTheory.HG08.gibbsMeasure (DPTheory.HG08.lpBallMeasure d p) k V,
        DPTheory.HG08.lpNorm p x ≤ 1
```

### `DPTheory.HG08.gibbsMeasure_sub_const` (`theorem`, L6889)

```lean
theorem DPTheory.HG08.gibbsMeasure_sub_const :
∀ {β : Type u_1} [inst : MeasurableSpace β] {ν : MeasureTheory.Measure β}
  [MeasureTheory.IsFiniteMeasure ν],
  ν Set.univ ≠ 0 →
    ∀ (k c : ℝ) {V : β → ℝ},
      Measurable V →
        ∀ {B : ℝ},
          (∀ (x : β), |V x| ≤ B) →
            (DPTheory.HG08.gibbsMeasure ν k fun x => V x - c) = DPTheory.HG08.gibbsMeasure ν k V
```

### `DPTheory.HG08.gibbsPartition_lpBall_contraction` (`theorem`, L6915)

```lean
theorem DPTheory.HG08.gibbsPartition_lpBall_contraction :
∀ {d : ℕ} {p k : ℝ},
  1 ≤ p →
    0 < k →
      ∀ {V : (Fin d → ℝ) → ℝ},
        Measurable V →
          ∀ {B : ℝ},
            (∀ (x : Fin d → ℝ), |V x| ≤ B) →
              ConvexOn ℝ (DPTheory.HG08.lpUnitBall d p) V →
                ∀ {x₀ : Fin d → ℝ},
                  x₀ ∈ DPTheory.HG08.lpUnitBall d p →
                    V x₀ = 0 →
                      (∀ x ∈ DPTheory.HG08.lpUnitBall d p, 0 ≤ V x) →
                        ∀ (t : ℝ),
                          0 < t →
                            t < 1 →
                              t ^ ↑d *
                                  DPTheory.HG08.gibbsPartition (DPTheory.HG08.lpBallMeasure d p)
                                    (k * t) V ≤
                                DPTheory.HG08.gibbsPartition (DPTheory.HG08.lpBallMeasure d p) k V
```

### `DPTheory.HG08.hasDerivAt_gibbsPartition` (`theorem`, L7036)

```lean
theorem DPTheory.HG08.hasDerivAt_gibbsPartition :
∀ {β : Type u_1} [inst : MeasurableSpace β] {ν : MeasureTheory.Measure β}
  [MeasureTheory.IsFiniteMeasure ν],
  ν Set.univ ≠ 0 →
    ∀ (k₀ : ℝ) {V : β → ℝ},
      Measurable V →
        ∀ {B : ℝ},
          (∀ (x : β), |V x| ≤ B) →
            HasDerivAt (fun k => DPTheory.HG08.gibbsPartition ν k V)
              ((-∫ (x : β), V x ∂DPTheory.HG08.gibbsMeasure ν k₀ V) *
                DPTheory.HG08.gibbsPartition ν k₀ V)
              k₀
```

### `DPTheory.HG08.gibbsMeasure_lpBall_excess_le` (`theorem`, L7103)

```lean
theorem DPTheory.HG08.gibbsMeasure_lpBall_excess_le :
∀ {d : ℕ} {p k : ℝ},
  1 ≤ d →
    1 ≤ p →
      0 < k →
        ∀ {V : (Fin d → ℝ) → ℝ},
          Measurable V →
            ContinuousOn V (DPTheory.HG08.lpUnitBall d p) →
              ConvexOn ℝ (DPTheory.HG08.lpUnitBall d p) V →
                ∀ {xstar : Fin d → ℝ},
                  xstar ∈ DPTheory.HG08.lpUnitBall d p →
                    have π := DPTheory.HG08.gibbsMeasure (DPTheory.HG08.lpBallMeasure d p) k V;
                    MeasureTheory.Integrable (fun x => V x - V xstar) π ∧
                      ∫ (x : Fin d → ℝ), V x - V xstar ∂π ≤ ↑d / k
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

### `DPTheory.HG08.gibbs_renyiDiv_of_subWeibull_eq8` (`theorem`, L7349)

```lean
theorem DPTheory.HG08.gibbs_renyiDiv_of_subWeibull_eq8 :
∀ {d : ℕ} {p s ε δ n : ℝ},
  1 ≤ d →
    2 ≤ p →
      2 ≤ s →
        s ≤ p →
          0 < ε →
            0 < δ →
              1 ≤ Real.log (1 / δ) →
                0 < n →
                  ∀ {V V' : (Fin d → ℝ) → ℝ},
                    Measurable V →
                      Measurable V' →
                        ∀ {BV BV' : ℝ},
                          (∀ (x : Fin d → ℝ), |V x| ≤ BV) →
                            (∀ (x : Fin d → ℝ), |V' x| ≤ BV') →
                              (∀ (x y : Fin d → ℝ),
                                  DPTheory.HG08.lpNorm p x ≤ 1 →
                                    DPTheory.HG08.lpNorm p y ≤ 1 →
                                      |n / 2 * (V x - V' x) - n / 2 * (V y - V' y)| ≤
                                        DPTheory.HG08.lpNorm s (x - y)) →
                                have H := Real.log (1 / δ);
                                have Rs := ↑d ^ (1 / s - 1 / p);
                                have Bs := ↑d ^ (1 - 1 / s) * H ^ (1 / s) * Rs / (n * ε);
                                have k := ↑d / (1000 * Bs);
                                have κ := k * Bs / (2 ^ s * Rs ^ s);
                                DPTheory.HG08.SubWeibullGibbsEq8 p k s κ V' →
                                  have s' := DPTheory.HG08.dualExp s;
                                  have α := 1 + 2 * H / ε;
                                  DPTheory.renyiDiv α
                                      (DPTheory.HG08.gibbsMeasure (DPTheory.HG08.lpBallMeasure d p)
                                        k V)
                                      (DPTheory.HG08.gibbsMeasure (DPTheory.HG08.lpBallMeasure d p)
                                        k V') ≤
                                    ENNReal.ofReal
                                      (8 * α ^ s' * ε ^ s' / (1000 * H ^ (s' - 1)) / (α - 1))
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

### `DPTheory.HG08.gibbs_symmetric_kl_eq` (`theorem`, L7691)

```lean
theorem DPTheory.HG08.gibbs_symmetric_kl_eq :
∀ {β : Type u_1} [inst : MeasurableSpace β] {ν : MeasureTheory.Measure β}
  [MeasureTheory.IsFiniteMeasure ν],
  ν Set.univ ≠ 0 →
    ∀ (k : ℝ) {V V' : β → ℝ},
      Measurable V →
        Measurable V' →
          ∀ {BV BV' : ℝ},
            (∀ (x : β), |V x| ≤ BV) →
              (∀ (x : β), |V' x| ≤ BV') →
                have π := DPTheory.HG08.gibbsMeasure ν k V;
                have π' := DPTheory.HG08.gibbsMeasure ν k V';
                InformationTheory.klDiv π π' ≠ ⊤ ∧
                  InformationTheory.klDiv π' π ≠ ⊤ ∧
                    (InformationTheory.klDiv π π').toReal + (InformationTheory.klDiv π' π).toReal =
                      k * (∫ (x : β), V' x - V x ∂π - ∫ (x : β), V' x - V x ∂π')
```

### `DPTheory.HG08.gibbs_neighbor_lip_stability_of_subWeibull_eq8` (`theorem`, L7862)

```lean
theorem DPTheory.HG08.gibbs_neighbor_lip_stability_of_subWeibull_eq8 :
∀ {d : ℕ} {p l n k : ℝ},
  1 ≤ d →
    2 ≤ p →
      2 ≤ l →
        l ≤ p →
          0 < n →
            0 < k →
              ∀ {V V' : (Fin d → ℝ) → ℝ},
                Measurable V →
                  Measurable V' →
                    ∀ {BV BV' : ℝ},
                      (∀ (x : Fin d → ℝ), |V x| ≤ BV) →
                        (∀ (x : Fin d → ℝ), |V' x| ≤ BV') →
                          (∀ (x y : Fin d → ℝ),
                              DPTheory.HG08.lpNorm p x ≤ 1 →
                                DPTheory.HG08.lpNorm p y ≤ 1 →
                                  |n / 2 * (V' x - V x) - n / 2 * (V' y - V y)| ≤
                                    DPTheory.HG08.lpNorm l (x - y)) →
                            have Rl := ↑d ^ (1 / l - 1 / p);
                            have N := Rl * n ^ (-(1 / l));
                            have κ := k * N / (2 ^ l * Rl ^ l);
                            DPTheory.HG08.SubWeibullGibbsEq8 p k l κ V →
                              DPTheory.HG08.SubWeibullGibbsEq8 p k l κ V' →
                                ∀ (f : (Fin d → ℝ) → ℝ),
                                  Measurable f →
                                    (∀ (x y : Fin d → ℝ),
                                        DPTheory.HG08.lpNorm p x ≤ 1 →
                                          DPTheory.HG08.lpNorm p y ≤ 1 →
                                            |f x - f y| ≤ DPTheory.HG08.lpNorm l (x - y)) →
                                      |∫ (x : Fin d → ℝ),
                                              f
                                                x ∂DPTheory.HG08.gibbsMeasure
                                                (DPTheory.HG08.lpBallMeasure d p) k V -
                                            ∫ (x : Fin d → ℝ),
                                              f
                                                x ∂DPTheory.HG08.gibbsMeasure
                                                (DPTheory.HG08.lpBallMeasure d p) k V'| ≤
                                        4 * N
```

### `DPTheory.HG08.iid_replacement_generalization_kernel` (`theorem`, L8096)

```lean
theorem DPTheory.HG08.iid_replacement_generalization_kernel :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] [inst_1 : DecidableEq Z] {d n : ℕ},
  1 ≤ n →
    ∀ (D : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure D]
      (κ : ProbabilityTheory.Kernel (Fin n → Z) (Fin d → ℝ)) [ProbabilityTheory.IsMarkovKernel κ]
      (loss : Z → (Fin d → ℝ) → ℝ),
      Measurable (Function.uncurry loss) →
        ∀ {B : ℝ},
          (∀ (z : Z) (x : Fin d → ℝ), |loss z x| ≤ B) →
            ∀ {Δ : ℝ},
              (∀ (S S' : Fin n → Z),
                  DPTheory.HammingAdj S S' →
                    ∀ (z : Z),
                      |∫ (x : Fin d → ℝ), loss z x ∂κ S - ∫ (x : Fin d → ℝ), loss z x ∂κ S'| ≤ Δ) →
                have Pn := MeasureTheory.Measure.pi fun x => D;
                have popRisk := fun S => ∫ (z : Z), ∫ (x : Fin d → ℝ), loss z x ∂κ S ∂D;
                have empRisk := fun S => (∑ k, ∫ (x : Fin d → ℝ), loss (S k) x ∂κ S) / ↑n;
                MeasureTheory.Integrable (fun S => popRisk S - empRisk S) Pn ∧
                  ∫ (S : Fin n → Z), popRisk S - empRisk S ∂Pn ≤ Δ
```

### `DPTheory.HG08.gibbsKernel_apply` (`theorem`, L8327)

```lean
theorem DPTheory.HG08.gibbsKernel_apply :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace α] [inst_1 : MeasurableSpace β]
  {ν : MeasureTheory.Measure β} [inst_2 : MeasureTheory.IsFiniteMeasure ν] (hν_pos : ν Set.univ ≠ 0)
  (k : ℝ) (V : α → β → ℝ) (hV_m : Measurable (Function.uncurry V))
  (hV_bdd : ∀ (S : α), ∃ B, ∀ (x : β), |V S x| ≤ B) (S : α),
  (DPTheory.HG08.gibbsKernel hν_pos k V hV_m hV_bdd) S = DPTheory.HG08.gibbsMeasure ν k (V S)
```

### `DPTheory.HG08.gibbsKernel_isMarkov` (`theorem`, L8333)

```lean
theorem DPTheory.HG08.gibbsKernel_isMarkov :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace α] [inst_1 : MeasurableSpace β]
  {ν : MeasureTheory.Measure β} [inst_2 : MeasureTheory.IsFiniteMeasure ν] (hν_pos : ν Set.univ ≠ 0)
  (k : ℝ) (V : α → β → ℝ) (hV_m : Measurable (Function.uncurry V))
  (hV_bdd : ∀ (S : α), ∃ B, ∀ (x : β), |V S x| ≤ B),
  ProbabilityTheory.IsMarkovKernel (DPTheory.HG08.gibbsKernel hν_pos k V hV_m hV_bdd)
```

### `DPTheory.HG08.gibbsLinearBranch_erm_and_sco_of_subWeibull_eq8` (`theorem`, L8892)

```lean
theorem DPTheory.HG08.gibbsLinearBranch_erm_and_sco_of_subWeibull_eq8 :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] [inst_1 : DecidableEq Z] {d n : ℕ} {p s l ε δ : ℝ},
  1 ≤ d →
    1 ≤ n →
      2 ≤ p →
        2 ≤ s →
          s ≤ p →
            2 ≤ l →
              l ≤ p →
                0 < ε →
                  ε ≤ 1 →
                    0 < δ →
                      1 ≤ Real.log (1 / δ) →
                        ∀ (loss : Z → (Fin d → ℝ) → ℝ),
                          Measurable (Function.uncurry loss) →
                            (∀ (z : Z) (x y : Fin d → ℝ),
                                DPTheory.HG08.lpNorm p x ≤ 1 →
                                  DPTheory.HG08.lpNorm p y ≤ 1 →
                                    |loss z x - loss z y| ≤ DPTheory.HG08.lpNorm p (x - y)) →
                              (∀ (z : Z), ConvexOn ℝ (DPTheory.HG08.lpUnitBall d p) (loss z)) →
                                (∀ (z : Z), loss z 0 = 0) →
                                  ∀ (useSCO : Bool),
                                    have H := Real.log (1 / δ);
                                    have Rs := ↑d ^ (1 / s - 1 / p);
                                    have Rl := ↑d ^ (1 / l - 1 / p);
                                    have Bs := ↑d ^ (1 - 1 / s) * H ^ (1 / s) * Rs / (↑n * ε);
                                    have Nreg := if useSCO = true then Rl * ↑n ^ (-(1 / l)) else 0;
                                    have k := ↑d / (1000 * Bs);
                                    have κs := k * Bs / (2 ^ s * Rs ^ s);
                                    have κl := k * (Rl * ↑n ^ (-(1 / l))) / (2 ^ l * Rl ^ l);
                                    have V := DPTheory.HG08.gibbsLinearPotential p s l Bs Nreg loss;
                                    have M := fun S =>
                                      DPTheory.HG08.gibbsMeasure (DPTheory.HG08.lpBallMeasure d p) k
                                        (V S);
                                    (∀ (S : Fin n → Z),
                                        DPTheory.HG08.SubWeibullGibbsEq8 p k s κs (V S)) →
                                      DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ ∧
                                        (∀ (S : Fin n → Z),
                                            ∀ᵐ (x : Fin d → ℝ) ∂M S, DPTheory.HG08.lpNorm p x ≤ 1) ∧
                                          (∀ (S : Fin n → Z) (xstar : Fin d → ℝ),
                                              DPTheory.HG08.lpNorm p xstar ≤ 1 →
                                                MeasureTheory.Integrable
                                                    (fun x =>
                                                      (∑ i, loss (S i) x) / ↑n -
                                                        (∑ i, loss (S i) xstar) / ↑n)
                                                    (M S) ∧
                                                  ∫ (x : Fin d → ℝ),
                                                      (∑ i, loss (S i) x) / ↑n -
                                                        (∑ i, loss (S i) xstar) / ↑n ∂M S ≤
                                                    1001 * Bs + Nreg) ∧
                                            (useSCO = true →
                                              (∀ (S : Fin n → Z),
                                                  DPTheory.HG08.SubWeibullGibbsEq8 p k l κl (V S)) →
                                                ∀ (D : MeasureTheory.Measure Z)
                                                  [MeasureTheory.IsProbabilityMeasure D]
                                                  (xstar : Fin d → ℝ),
                                                  DPTheory.HG08.lpNorm p xstar ≤ 1 →
                                                    have Pn := MeasureTheory.Measure.pi fun x => D;
                                                    ∫ (S : Fin n → Z),
                                                        ∫ (z : Z),
                                                            ∫ (x : Fin d → ℝ), loss z x ∂M S ∂D -
                                                          ∫ (z : Z), loss z xstar ∂D ∂Pn ≤
                                                      1001 * Bs + 5 * (Rl * ↑n ^ (-(1 / l))))
```

### `DPTheory.HG08.unflattenBlock_flattenBlock` (`theorem`, L8999)

```lean
theorem DPTheory.HG08.unflattenBlock_flattenBlock :
∀ {d : ℕ} (h p : ℝ) (g : DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p)),
  DPTheory.HG08.unflattenBlock h p (DPTheory.HG08.flattenBlock h p g) = g
```

### `DPTheory.HG08.flattenBlock_unflattenBlock` (`theorem`, L9006)

```lean
theorem DPTheory.HG08.flattenBlock_unflattenBlock :
∀ {d : ℕ} (h p : ℝ) (v : Fin (DPTheory.HG08.flatBlockDim d h p) → ℝ),
  DPTheory.HG08.flattenBlock h p (DPTheory.HG08.unflattenBlock h p v) = v
```

### `DPTheory.HG08.continuous_unflattenBlock` (`theorem`, L9013)

```lean
theorem DPTheory.HG08.continuous_unflattenBlock :
∀ {d : ℕ} (h p : ℝ), Continuous (DPTheory.HG08.unflattenBlock h p)
```

### `DPTheory.HG08.continuous_flattenBlock` (`theorem`, L9020)

```lean
theorem DPTheory.HG08.continuous_flattenBlock :
∀ {d : ℕ} (h p : ℝ), Continuous (DPTheory.HG08.flattenBlock h p)
```

### `DPTheory.HG08.continuous_lpNormPow` (`theorem`, L9027)

```lean
theorem DPTheory.HG08.continuous_lpNormPow :
∀ {d : ℕ} {p : ℝ}, 0 ≤ p → Continuous (DPTheory.HG08.lpNormPow p)
```

### `DPTheory.HG08.continuous_lpNorm` (`theorem`, L9033)

```lean
theorem DPTheory.HG08.continuous_lpNorm :
∀ {d : ℕ} {p : ℝ}, 0 < p → Continuous (DPTheory.HG08.lpNorm p)
```

### `DPTheory.HG08.continuous_linfNorm` (`theorem`, L9038)

```lean
theorem DPTheory.HG08.continuous_linfNorm :
∀ {d : ℕ}, Continuous DPTheory.HG08.linfNorm
```

### `DPTheory.HG08.continuous_blockSum` (`theorem`, L9054)

```lean
theorem DPTheory.HG08.continuous_blockSum :
∀ {d L : ℕ}, Continuous DPTheory.HG08.blockSum
```

### `DPTheory.HG08.continuous_blockTailSum` (`theorem`, L9058)

```lean
theorem DPTheory.HG08.continuous_blockTailSum :
∀ {d L : ℕ}, Continuous DPTheory.HG08.blockTailSum
```

### `DPTheory.HG08.continuous_blockNormSq` (`theorem`, L9065)

```lean
theorem DPTheory.HG08.continuous_blockNormSq :
∀ {d : ℕ} {h p : ℝ}, 2 ≤ p → Continuous (DPTheory.HG08.blockNormSq h p)
```

### `DPTheory.HG08.continuous_liftedIP` (`theorem`, L9079)

```lean
theorem DPTheory.HG08.continuous_liftedIP :
∀ {d L : ℕ}, Continuous fun q => DPTheory.HG08.liftedIP q.1 q.2
```

### `DPTheory.HG08.continuous_liftedPenalty_joint` (`theorem`, L9089)

```lean
theorem DPTheory.HG08.continuous_liftedPenalty_joint :
∀ {d : ℕ} {h p a : ℝ},
  2 ≤ p → ∀ (j : ℕ), Continuous fun q => DPTheory.HG08.liftedPenalty h p a j q.1 q.2
```

### `DPTheory.HG08.liftedFeasibleSet_zero_mem` (`theorem`, L9100)

```lean
theorem DPTheory.HG08.liftedFeasibleSet_zero_mem :
∀ {d : ℕ} {h p : ℝ}, 0 < h → 0 < ↑d → 2 ≤ p → 0 ∈ DPTheory.HG08.LiftedFeasibleSet d h p
```

### `DPTheory.HG08.liftedFeasibleSet_isClosed` (`theorem`, L9122)

```lean
theorem DPTheory.HG08.liftedFeasibleSet_isClosed :
∀ {d : ℕ} {h p : ℝ}, 2 ≤ p → IsClosed (DPTheory.HG08.LiftedFeasibleSet d h p)
```

### `DPTheory.HG08.liftedFeasibleSet_isCompact` (`theorem`, L9150)

```lean
theorem DPTheory.HG08.liftedFeasibleSet_isCompact :
∀ {d : ℕ} {h p : ℝ}, 0 < h → 0 < ↑d → 2 ≤ p → IsCompact (DPTheory.HG08.LiftedFeasibleSet d h p)
```

### `DPTheory.HG08.blockNormSq_eq_zero_iff` (`theorem`, L9169)

```lean
theorem DPTheory.HG08.blockNormSq_eq_zero_iff :
∀ {d : ℕ} {h p : ℝ},
  0 < h →
    0 < ↑d →
      2 ≤ p →
        ∀ (u : DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p)),
          DPTheory.HG08.blockNormSq h p u = 0 ↔ u = 0
```

### `DPTheory.HG08.exists_ftrlMinimizer` (`theorem`, L9259)

```lean
theorem DPTheory.HG08.exists_ftrlMinimizer :
∀ {d : ℕ} {h p a : ℝ},
  0 < h →
    0 < ↑d →
      2 ≤ p →
        ∀ (j : ℕ) (gbar c : DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p)),
          ∃ x ∈ DPTheory.HG08.LiftedFeasibleSet d h p,
            ∀ z ∈ DPTheory.HG08.LiftedFeasibleSet d h p,
              DPTheory.HG08.liftedIP gbar x + DPTheory.HG08.liftedPenalty h p a j c x ≤
                DPTheory.HG08.liftedIP gbar z + DPTheory.HG08.liftedPenalty h p a j c z
```

### `DPTheory.HG08.ftrlMinimizer_spec` (`theorem`, L9274)

```lean
theorem DPTheory.HG08.ftrlMinimizer_spec :
∀ {d : ℕ} {h p a : ℝ},
  0 < h →
    0 < ↑d →
      2 ≤ p →
        ∀ (j : ℕ) (gbar c : DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p)),
          DPTheory.HG08.ftrlMinimizer h p a j gbar c ∈ DPTheory.HG08.LiftedFeasibleSet d h p ∧
            ∀ z ∈ DPTheory.HG08.LiftedFeasibleSet d h p,
              DPTheory.HG08.liftedIP gbar (DPTheory.HG08.ftrlMinimizer h p a j gbar c) +
                  DPTheory.HG08.liftedPenalty h p a j c
                    (DPTheory.HG08.ftrlMinimizer h p a j gbar c) ≤
                DPTheory.HG08.liftedIP gbar z + DPTheory.HG08.liftedPenalty h p a j c z
```

### `DPTheory.HG08.ftrlMinimizer_unique` (`theorem`, L9286)

```lean
theorem DPTheory.HG08.ftrlMinimizer_unique :
∀ {d : ℕ} {h p a : ℝ},
  0 < h →
    0 < ↑d →
      2 ≤ p →
        0 < a →
          ∀ (j : ℕ) (gbar c : DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p))
            {x : DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p)},
            x ∈ DPTheory.HG08.LiftedFeasibleSet d h p →
              (∀ z ∈ DPTheory.HG08.LiftedFeasibleSet d h p,
                  DPTheory.HG08.liftedIP gbar x + DPTheory.HG08.liftedPenalty h p a j c x ≤
                    DPTheory.HG08.liftedIP gbar z + DPTheory.HG08.liftedPenalty h p a j c z) →
                x = DPTheory.HG08.ftrlMinimizer h p a j gbar c
```

### `DPTheory.HG08.continuous_ftrlMinimizer` (`theorem`, L9322)

```lean
theorem DPTheory.HG08.continuous_ftrlMinimizer :
∀ {d : ℕ} {h p a : ℝ},
  0 < h →
    0 < ↑d →
      2 ≤ p → 0 < a → ∀ (j : ℕ), Continuous fun q => DPTheory.HG08.ftrlMinimizer h p a j q.1 q.2
```

### `DPTheory.HG08.continuous_ftrlWeightedAvgGrad` (`theorem`, L9350)

```lean
theorem DPTheory.HG08.continuous_ftrlWeightedAvgGrad :
∀ {d : ℕ} (h p : ℝ) (t : ℕ), Continuous (DPTheory.HG08.ftrlWeightedAvgGrad h p t)
```

### `DPTheory.HG08.continuous_ftrlIterate_joint` (`theorem`, L9388)

```lean
theorem DPTheory.HG08.continuous_ftrlIterate_joint :
∀ {d : ℕ} {h p a : ℝ},
  0 < h →
    0 < ↑d →
      2 ≤ p → 0 < a → ∀ (j t : ℕ), Continuous fun q => DPTheory.HG08.ftrlIterate h p a j q.1 t q.2
```

### `DPTheory.HG08.continuous_ftrlRelease_joint` (`theorem`, L9399)

```lean
theorem DPTheory.HG08.continuous_ftrlRelease_joint :
∀ {d : ℕ} {h p a : ℝ},
  0 < h →
    0 < ↑d →
      2 ≤ p → 0 < a → ∀ (j T : ℕ), Continuous fun q => DPTheory.HG08.ftrlRelease h p a j q.1 T q.2
```

### `DPTheory.HG08.ftrlRelease_mem` (`theorem`, L9424)

```lean
theorem DPTheory.HG08.ftrlRelease_mem :
∀ {d : ℕ} {h p a : ℝ},
  0 < h →
    0 < ↑d →
      2 ≤ p →
        ∀ (j T : ℕ) {c : DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p)},
          c ∈ DPTheory.HG08.LiftedFeasibleSet d h p →
            ∀ (tr : Fin T → Fin (DPTheory.HG08.flatBlockDim d h p) → ℝ),
              DPTheory.HG08.ftrlRelease h p a j c T tr ∈ DPTheory.HG08.LiftedFeasibleSet d h p
```

### `DPTheory.HG08.integral_gaussianReal_even_pow_le` (`theorem`, L9499)

```lean
theorem DPTheory.HG08.integral_gaussianReal_even_pow_le :
∀ {k : ℕ},
  1 ≤ k →
    ∀ (v : NNReal),
      MeasureTheory.Integrable (fun x => x ^ (2 * k)) (ProbabilityTheory.gaussianReal 0 v) ∧
        ∫ (x : ℝ), x ^ (2 * k) ∂ProbabilityTheory.gaussianReal 0 v ≤ (6 * ↑(2 * k) * ↑v) ^ k
```

### `DPTheory.HG08.integral_gaussianPi_lpNorm_sq_le` (`theorem`, L9597)

```lean
theorem DPTheory.HG08.integral_gaussianPi_lpNorm_sq_le :
∀ {d k : ℕ},
  1 ≤ d →
    1 ≤ k →
      ∀ (v : NNReal),
        have vdeg := ↑(2 * k);
        have μ := DPTheory.HG08.gaussianPi 0 fun x => v;
        MeasureTheory.Integrable (fun ξ => DPTheory.HG08.lpNorm vdeg ξ ^ 2) μ ∧
          ∫ (ξ : Fin d → ℝ), DPTheory.HG08.lpNorm vdeg ξ ^ 2 ∂μ ≤ 6 * vdeg * ↑d ^ (2 / vdeg) * ↑v
```

### `DPTheory.HG08.integral_gaussianPi_zero_coord` (`theorem`, L9710)

```lean
theorem DPTheory.HG08.integral_gaussianPi_zero_coord :
∀ {k : ℕ} (v : Fin k → NNReal) (i : Fin k),
  MeasureTheory.Integrable (fun ξ => ξ i) (DPTheory.HG08.gaussianPi 0 v) ∧
    ∫ (ξ : Fin k → ℝ), ξ i ∂DPTheory.HG08.gaussianPi 0 v = 0
```

### `DPTheory.HG08.gaussianPi_eq_map_add` (`theorem`, L9723)

```lean
theorem DPTheory.HG08.gaussianPi_eq_map_add :
∀ {k : ℕ} (μ : Fin k → ℝ) (v : Fin k → NNReal),
  DPTheory.HG08.gaussianPi μ v =
    MeasureTheory.Measure.map (fun z => μ + z) (DPTheory.HG08.gaussianPi 0 v)
```

### `DPTheory.HG08.integral_gaussianPi_sub_mean_ip` (`theorem`, L9741)

```lean
theorem DPTheory.HG08.integral_gaussianPi_sub_mean_ip :
∀ {k : ℕ} (μ w : Fin k → ℝ) (v : Fin k → NNReal),
  MeasureTheory.Integrable (fun g => ∑ idx, (g idx - μ idx) * w idx)
      (DPTheory.HG08.gaussianPi μ v) ∧
    ∫ (g : Fin k → ℝ), ∑ idx, (g idx - μ idx) * w idx ∂DPTheory.HG08.gaussianPi μ v = 0
```

### `DPTheory.HG08.measurable_finPrefix` (`theorem`, L9772)

```lean
theorem DPTheory.HG08.measurable_finPrefix :
∀ {β : Type u_1} [inst : MeasurableSpace β] {T t : ℕ} (ht : t ≤ T),
  Measurable (DPTheory.HG08.finPrefix ht)
```

### `DPTheory.HG08.adaptivePi_map_finPrefix` (`theorem`, L9776)

```lean
theorem DPTheory.HG08.adaptivePi_map_finPrefix :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β]
  (κ : (k : ℕ) → α → ProbabilityTheory.Kernel (Fin k → β) β)
  [∀ (k : ℕ) (a : α), ProbabilityTheory.IsMarkovKernel (κ k a)] (a : α) {T t : ℕ} (ht : t ≤ T),
  MeasureTheory.Measure.map (DPTheory.HG08.finPrefix ht) (DPTheory.adaptivePi κ T a) =
    DPTheory.adaptivePi κ t a
```

### `DPTheory.HG08.integral_adaptivePi_step` (`theorem`, L9834)

```lean
theorem DPTheory.HG08.integral_adaptivePi_step :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β]
  (κ : (k : ℕ) → α → ProbabilityTheory.Kernel (Fin k → β) β)
  [∀ (k : ℕ) (a : α), ProbabilityTheory.IsMarkovKernel (κ k a)] (a : α) {T t : ℕ} (ht : t < T)
  {Φ : (Fin t → β) → β → ℝ},
  (Measurable fun p => Φ p.1 p.2) →
    MeasureTheory.Integrable (fun p => Φ p.1 p.2) ((DPTheory.adaptivePi κ t a).compProd (κ t a)) →
      MeasureTheory.Integrable (fun tr => Φ (DPTheory.HG08.finPrefix ⋯ tr) (tr ⟨t, ht⟩))
          (DPTheory.adaptivePi κ T a) ∧
        ∫ (tr : Fin T → β),
            Φ (DPTheory.HG08.finPrefix ⋯ tr) (tr ⟨t, ht⟩) ∂DPTheory.adaptivePi κ T a =
          ∫ (hist : Fin t → β), ∫ (y : β), Φ hist y ∂(κ t a) hist ∂DPTheory.adaptivePi κ t a
```

### `DPTheory.HG08.measurable_batchClippedGrad_ftrlQueryRule` (`theorem`, L9878)

```lean
theorem DPTheory.HG08.measurable_batchClippedGrad_ftrlQueryRule :
∀ {Z : Type u_1} {d N : ℕ} {h p a : ℝ},
  0 < h →
    0 < ↑d →
      2 ≤ p →
        0 < a →
          ∀ (j : ℕ) (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ),
            (∀ (z : Z), Measurable (subgrad z)) →
              ∀ (S : Fin N → Z) (t : ℕ),
                Measurable fun q idx =>
                  have ic := finProdFinEquiv.symm idx;
                  DPTheory.HG08.batchClippedGrad h p j (↑ic.1) subgrad S
                    (DPTheory.HG08.ftrlQueryRule h p a j q.1 t q.2) ic.2
```

### `DPTheory.HG08.measurable_batchClippedGrad_ftrlQueryRule_fixed` (`theorem`, L9899)

```lean
theorem DPTheory.HG08.measurable_batchClippedGrad_ftrlQueryRule_fixed :
∀ {Z : Type u_1} {d N : ℕ} {h p a : ℝ},
  0 < h →
    0 < ↑d →
      2 ≤ p →
        0 < a →
          ∀ (j : ℕ) (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ),
            (∀ (z : Z), Measurable (subgrad z)) →
              ∀ (c : DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p))
                (S : Fin N → Z) (t : ℕ),
                Measurable fun hist idx =>
                  have ic := finProdFinEquiv.symm idx;
                  DPTheory.HG08.batchClippedGrad h p j (↑ic.1) subgrad S
                    (DPTheory.HG08.ftrlQueryRule h p a j c t hist) ic.2
```

### `DPTheory.HG08.ftrlERMMechanism_probApproxDP` (`theorem`, L9946)

```lean
theorem DPTheory.HG08.ftrlERMMechanism_probApproxDP :
∀ {Z : Type u_1} [inst : DecidableEq Z] {d n T : ℕ} {h p a ε δ : ℝ} (hh : 0 < h) (hld : h ≤ ↑d)
  (hp : 2 ≤ p) (ha : 0 < a),
  0 < ε →
    ε ≤ 1 →
      0 < δ →
        1 ≤ Real.log (1 / δ) →
          1 ≤ n →
            1 ≤ T →
              ∀ (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ)
                (hsub_m : ∀ (z : Z), Measurable (subgrad z)),
                (∀ (z : Z) (x : Fin d → ℝ),
                    DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp p) (subgrad z x) ≤ 1) →
                  have hd := ⋯;
                  have M := DPTheory.HG08.ftrlERMMechanism hh hd hp ha ε δ T subgrad hsub_m;
                  DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ ∧
                    ∀ (S : Fin n → Z), ∀ᵐ (x : Fin d → ℝ) ∂M S, DPTheory.HG08.lpNorm p x ≤ 1
```

### `DPTheory.HG08.blockFTRLStepKernel_isMarkovKernel` (`theorem`, L10010)

```lean
theorem DPTheory.HG08.blockFTRLStepKernel_isMarkovKernel :
∀ {Z : Type u_1} {d N : ℕ} (h p ε H : ℝ) (T j : ℕ) (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ)
  (queryRule : (k : ℕ) → (Fin k → Fin (DPTheory.HG08.flatBlockDim d h p) → ℝ) → Fin d → ℝ)
  (hmeas :
    ∀ (S : Fin N → Z) (k : ℕ),
      Measurable fun hist idx =>
        have ic := finProdFinEquiv.symm idx;
        DPTheory.HG08.batchClippedGrad h p j (↑ic.1) subgrad S (queryRule k hist) ic.2)
  (k : ℕ) (S : Fin N → Z),
  ProbabilityTheory.IsMarkovKernel
    (DPTheory.HG08.blockFTRLStepKernel h p ε H T j subgrad queryRule hmeas k S)
```

### `DPTheory.HG08.integral_blockFTRLTranscript_step` (`theorem`, L10022)

```lean
theorem DPTheory.HG08.integral_blockFTRLTranscript_step :
∀ {Z : Type u_1} {d N T : ℕ} {h p ε H : ℝ} (j : ℕ) (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ)
  (queryRule : (k : ℕ) → (Fin k → Fin (DPTheory.HG08.flatBlockDim d h p) → ℝ) → Fin d → ℝ)
  (hmeas :
    ∀ (S : Fin N → Z) (k : ℕ),
      Measurable fun hist idx =>
        have ic := finProdFinEquiv.symm idx;
        DPTheory.HG08.batchClippedGrad h p j (↑ic.1) subgrad S (queryRule k hist) ic.2)
  (S : Fin N → Z) {t : ℕ} (ht : t < T)
  {Φ :
    (Fin t → Fin (DPTheory.HG08.flatBlockDim d h p) → ℝ) →
      (Fin (DPTheory.HG08.flatBlockDim d h p) → ℝ) → ℝ},
  Measurable (Function.uncurry Φ) →
    ∀ {B : ℝ},
      (∀ (hist : Fin t → Fin (DPTheory.HG08.flatBlockDim d h p) → ℝ),
          have ν :=
            DPTheory.HG08.gaussianPi
              (fun idx =>
                have ic := finProdFinEquiv.symm idx;
                DPTheory.HG08.batchClippedGrad h p j (↑ic.1) subgrad S (queryRule t hist) ic.2)
              (DPTheory.HG08.blockNoiseVarVec d h p ε H N T j);
          MeasureTheory.Integrable (fun g => Φ hist g) ν ∧
            ∫ (g : Fin (DPTheory.HG08.flatBlockDim d h p) → ℝ), ‖Φ hist g‖ ∂ν ≤ B) →
        have μ := DPTheory.HG08.blockFTRLTranscript h p ε H T j subgrad queryRule hmeas S;
        have μt :=
          DPTheory.adaptivePi
            (DPTheory.HG08.blockFTRLStepKernel h p ε H T j subgrad queryRule hmeas) t S;
        MeasureTheory.Integrable (fun tr => Φ (DPTheory.HG08.finPrefix ⋯ tr) (tr ⟨t, ht⟩)) μ ∧
          ∫ (tr : Fin T → Fin (DPTheory.HG08.flatBlockDim d h p) → ℝ),
              Φ (DPTheory.HG08.finPrefix ⋯ tr) (tr ⟨t, ht⟩) ∂μ =
            ∫ (hist : Fin t → Fin (DPTheory.HG08.flatBlockDim d h p) → ℝ),
              ∫ (g : Fin (DPTheory.HG08.flatBlockDim d h p) → ℝ),
                Φ hist g ∂DPTheory.HG08.gaussianPi
                  (fun idx =>
                    have ic := finProdFinEquiv.symm idx;
                    DPTheory.HG08.batchClippedGrad h p j (↑ic.1) subgrad S (queryRule t hist) ic.2)
                  (DPTheory.HG08.blockNoiseVarVec d h p ε H N T j) ∂μt
```

### `DPTheory.HG08.integral_blockFTRLTranscript_step_le` (`theorem`, L10062)

```lean
theorem DPTheory.HG08.integral_blockFTRLTranscript_step_le :
∀ {Z : Type u_1} {d N T : ℕ} {h p ε H : ℝ} (j : ℕ) (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ)
  (queryRule : (k : ℕ) → (Fin k → Fin (DPTheory.HG08.flatBlockDim d h p) → ℝ) → Fin d → ℝ)
  (hmeas :
    ∀ (S : Fin N → Z) (k : ℕ),
      Measurable fun hist idx =>
        have ic := finProdFinEquiv.symm idx;
        DPTheory.HG08.batchClippedGrad h p j (↑ic.1) subgrad S (queryRule k hist) ic.2)
  (S : Fin N → Z) {t : ℕ} (ht : t < T)
  {Φ :
    (Fin t → Fin (DPTheory.HG08.flatBlockDim d h p) → ℝ) →
      (Fin (DPTheory.HG08.flatBlockDim d h p) → ℝ) → ℝ},
  Measurable (Function.uncurry Φ) →
    ∀ {B : ℝ},
      (∀ (hist : Fin t → Fin (DPTheory.HG08.flatBlockDim d h p) → ℝ),
          have ν :=
            DPTheory.HG08.gaussianPi
              (fun idx =>
                have ic := finProdFinEquiv.symm idx;
                DPTheory.HG08.batchClippedGrad h p j (↑ic.1) subgrad S (queryRule t hist) ic.2)
              (DPTheory.HG08.blockNoiseVarVec d h p ε H N T j);
          MeasureTheory.Integrable (fun g => Φ hist g) ν ∧
            ∫ (g : Fin (DPTheory.HG08.flatBlockDim d h p) → ℝ), ‖Φ hist g‖ ∂ν ≤ B) →
        have μ := DPTheory.HG08.blockFTRLTranscript h p ε H T j subgrad queryRule hmeas S;
        MeasureTheory.Integrable (fun tr => Φ (DPTheory.HG08.finPrefix ⋯ tr) (tr ⟨t, ht⟩)) μ ∧
          ∫ (tr : Fin T → Fin (DPTheory.HG08.flatBlockDim d h p) → ℝ),
              Φ (DPTheory.HG08.finPrefix ⋯ tr) (tr ⟨t, ht⟩) ∂μ ≤
            B
```

### `DPTheory.HG08.ftrlPhaseTranscript_second_moment_eq5` (`theorem`, L10101)

```lean
theorem DPTheory.HG08.ftrlPhaseTranscript_second_moment_eq5 :
∀ {Z : Type u_1} {d n N T : ℕ} {h p ε H : ℝ} (hh1 : 1 ≤ h) (hld : h ≤ ↑d) (hp : 2 ≤ p),
  0 < ε →
    0 < H →
      1 ≤ n →
        1 ≤ N →
          1 ≤ T →
            ∀ (j : ℕ),
              ↑n * ε = p * h * √H →
                ↑n / 2 ^ (j + 2) ≤ ↑N →
                  p * ↑d ^ 2 / ((↑d / h ^ 2) ^ (1 / p)) ^ 2 ≤ ↑T →
                    ∀ (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ)
                      (hsub_m : ∀ (z : Z), Measurable (subgrad z)),
                      (∀ (z : Z) (x : Fin d → ℝ),
                          DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp p) (subgrad z x) ≤ 1) →
                        ∀ (c : DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p))
                          (S : Fin N → Z) {t : ℕ} (ht : t < T),
                          have hh := ⋯;
                          have hd := ⋯;
                          let a := (↑d / h ^ 2) ^ (1 / p);
                          have ha := ⋯;
                          have μ :=
                            DPTheory.HG08.ftrlPhaseTranscript hh hd hp ha ε H T j subgrad hsub_m c
                              S;
                          MeasureTheory.Integrable
                              (fun tr =>
                                DPTheory.HG08.dualBlockNormSq h p
                                  (DPTheory.HG08.unflattenBlock h p (tr ⟨t, ht⟩)))
                              μ ∧
                            ∫ (tr : Fin T → Fin (DPTheory.HG08.flatBlockDim d h p) → ℝ),
                                DPTheory.HG08.dualBlockNormSq h p
                                  (DPTheory.HG08.unflattenBlock h p (tr ⟨t, ht⟩)) ∂μ ≤
                              600000 * ↑T * a ^ 2 * 16 ^ j / p
```

### `DPTheory.HG08.abs_sub_le_lpNorm_of_subgrad` (`theorem`, L10709)

```lean
theorem DPTheory.HG08.abs_sub_le_lpNorm_of_subgrad :
∀ {d : ℕ} {p : ℝ},
  1 < p →
    ∀ {f : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → Fin d → ℝ},
      (∀ (x : Fin d → ℝ), DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp p) (g x) ≤ 1) →
        (∀ (x y : Fin d → ℝ),
            DPTheory.HG08.lpNorm p x ≤ 1 →
              DPTheory.HG08.lpNorm p y ≤ 1 → f x - f y ≤ DPTheory.HG08.vecIP (g x) (x - y)) →
          ∀ {x y : Fin d → ℝ},
            DPTheory.HG08.lpNorm p x ≤ 1 →
              DPTheory.HG08.lpNorm p y ≤ 1 → |f x - f y| ≤ DPTheory.HG08.lpNorm p (x - y)
```

### `DPTheory.HG08.convexOn_lpBall_of_subgrad` (`theorem`, L10736)

```lean
theorem DPTheory.HG08.convexOn_lpBall_of_subgrad :
∀ {d : ℕ} {p : ℝ},
  1 ≤ p →
    ∀ {f : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → Fin d → ℝ},
      (∀ (x y : Fin d → ℝ),
          DPTheory.HG08.lpNorm p x ≤ 1 →
            DPTheory.HG08.lpNorm p y ≤ 1 → f x - f y ≤ DPTheory.HG08.vecIP (g x) (x - y)) →
        ∀ {x y : Fin d → ℝ},
          DPTheory.HG08.lpNorm p x ≤ 1 →
            DPTheory.HG08.lpNorm p y ≤ 1 →
              ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → f (a • x + b • y) ≤ a * f x + b * f y
```

### `DPTheory.HG08.convex_finset_avg_lpBall` (`theorem`, L10769)

```lean
theorem DPTheory.HG08.convex_finset_avg_lpBall :
∀ {d : ℕ} {p : ℝ},
  1 ≤ p →
    ∀ {f : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → Fin d → ℝ},
      (∀ (x y : Fin d → ℝ),
          DPTheory.HG08.lpNorm p x ≤ 1 →
            DPTheory.HG08.lpNorm p y ≤ 1 → f x - f y ≤ DPTheory.HG08.vecIP (g x) (x - y)) →
        ∀ {ι : Type u_1} (s : Finset ι) (w : ι → ℝ) (x : ι → Fin d → ℝ),
          (∀ i ∈ s, 0 ≤ w i) →
            ∑ i ∈ s, w i = 1 →
              (∀ i ∈ s, DPTheory.HG08.lpNorm p (x i) ≤ 1) →
                DPTheory.HG08.lpNorm p (∑ i ∈ s, w i • x i) ≤ 1 ∧
                  f (∑ i ∈ s, w i • x i) ≤ ∑ i ∈ s, w i * f (x i)
```

### `DPTheory.HG08.continuousOn_of_subgrad_bdd` (`theorem`, L10807)

```lean
theorem DPTheory.HG08.continuousOn_of_subgrad_bdd :
∀ {d : ℕ} {p : ℝ},
  1 < p →
    ∀ {f : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → Fin d → ℝ},
      (∀ (x : Fin d → ℝ), DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp p) (g x) ≤ 1) →
        (∀ (x y : Fin d → ℝ),
            DPTheory.HG08.lpNorm p x ≤ 1 →
              DPTheory.HG08.lpNorm p y ≤ 1 → f x - f y ≤ DPTheory.HG08.vecIP (g x) (x - y)) →
          ContinuousOn f {x | DPTheory.HG08.lpNorm p x ≤ 1}
```

### `DPTheory.HG08.convex_liftedPenalty_finset` (`theorem`, L10830)

```lean
theorem DPTheory.HG08.convex_liftedPenalty_finset :
∀ {d : ℕ} {h p a : ℝ},
  0 < h →
    0 < ↑d →
      2 ≤ p →
        0 ≤ a →
          ∀ (j : ℕ) (c : DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p))
            {ι : Type u_1} (s : Finset ι) (w : ι → ℝ)
            (x : ι → DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p)),
            (∀ i ∈ s, 0 ≤ w i) →
              ∑ i ∈ s, w i = 1 →
                DPTheory.HG08.liftedPenalty h p a j c (∑ i ∈ s, w i • x i) ≤
                  ∑ i ∈ s, w i * DPTheory.HG08.liftedPenalty h p a j c (x i)
```

### `DPTheory.HG08.dualBlockNormSq_sub_le` (`theorem`, L10965)

```lean
theorem DPTheory.HG08.dualBlockNormSq_sub_le :
∀ {d : ℕ} {h p : ℝ},
  0 < h →
    0 < ↑d →
      2 ≤ p →
        ∀ (u w : DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p)),
          DPTheory.HG08.dualBlockNormSq h p (u - w) ≤
            2 * DPTheory.HG08.dualBlockNormSq h p u + 2 * DPTheory.HG08.dualBlockNormSq h p w
```

### `DPTheory.HG08.dualBlockNormSq_weightedAvg_le` (`theorem`, L10997)

```lean
theorem DPTheory.HG08.dualBlockNormSq_weightedAvg_le :
∀ {d : ℕ} {h p : ℝ},
  0 < h →
    0 < ↑d →
      2 ≤ p →
        ∀ {ι : Type u_1} (s : Finset ι) (w : ι → ℝ)
          (g : ι → DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p)),
          (∀ k ∈ s, 0 ≤ w k) →
            ∑ k ∈ s, w k = 1 →
              DPTheory.HG08.dualBlockNormSq h p (∑ k ∈ s, w k • g k) ≤
                ∑ k ∈ s, w k * DPTheory.HG08.dualBlockNormSq h p (g k)
```

### `DPTheory.HG08.blockFTRLTranscript_noise_ip_zero` (`theorem`, L11039)

```lean
theorem DPTheory.HG08.blockFTRLTranscript_noise_ip_zero :
∀ {Z : Type u_1} {d N T : ℕ} {h p ε H : ℝ},
  2 ≤ p →
    ∀ (j : ℕ) (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ)
      (queryRule : (k : ℕ) → (Fin k → Fin (DPTheory.HG08.flatBlockDim d h p) → ℝ) → Fin d → ℝ)
      (hmeas :
        ∀ (S : Fin N → Z) (k : ℕ),
          Measurable fun hist idx =>
            have ic := finProdFinEquiv.symm idx;
            DPTheory.HG08.batchClippedGrad h p j (↑ic.1) subgrad S (queryRule k hist) ic.2)
      (S : Fin N → Z) {t : ℕ} (ht : t < T)
      (xRule :
        (Fin t → Fin (DPTheory.HG08.flatBlockDim d h p) → ℝ) →
          DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p)),
      Measurable xRule →
        (∀ (hist : Fin t → Fin (DPTheory.HG08.flatBlockDim d h p) → ℝ),
            xRule hist ∈ DPTheory.HG08.LiftedFeasibleSet d h p) →
          ∀ {y : DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p)},
            y ∈ DPTheory.HG08.LiftedFeasibleSet d h p →
              have μ := DPTheory.HG08.blockFTRLTranscript h p ε H T j subgrad queryRule hmeas S;
              have meanVec := fun hist i coord =>
                DPTheory.HG08.batchClippedGrad h p j (↑i) subgrad S (queryRule t hist) coord;
              MeasureTheory.Integrable
                  (fun tr =>
                    DPTheory.HG08.liftedIP
                      (DPTheory.HG08.unflattenBlock h p (tr ⟨t, ht⟩) -
                        meanVec (DPTheory.HG08.finPrefix ⋯ tr))
                      (xRule (DPTheory.HG08.finPrefix ⋯ tr) - y))
                  μ ∧
                ∫ (tr : Fin T → Fin (DPTheory.HG08.flatBlockDim d h p) → ℝ),
                    DPTheory.HG08.liftedIP
                      (DPTheory.HG08.unflattenBlock h p (tr ⟨t, ht⟩) -
                        meanVec (DPTheory.HG08.finPrefix ⋯ tr))
                      (xRule (DPTheory.HG08.finPrefix ⋯ tr) - y) ∂μ =
                  0
```

### `DPTheory.HG08.ftrlPhaseTranscript_noise_ip_zero` (`theorem`, L11196)

```lean
theorem DPTheory.HG08.ftrlPhaseTranscript_noise_ip_zero :
∀ {Z : Type u_1} {d N T : ℕ} {h p a ε H : ℝ} (hh : 0 < h) (hd : 0 < ↑d) (hp : 2 ≤ p) (ha : 0 < a)
  (j : ℕ) (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ) (hsub_m : ∀ (z : Z), Measurable (subgrad z))
  (c : DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p)) (S : Fin N → Z) {t : ℕ}
  (ht : t < T) {y : DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p)},
  y ∈ DPTheory.HG08.LiftedFeasibleSet d h p →
    have μ := DPTheory.HG08.ftrlPhaseTranscript hh hd hp ha ε H T j subgrad hsub_m c S;
    have meanVec := fun hist i coord =>
      DPTheory.HG08.batchClippedGrad h p j (↑i) subgrad S
        (DPTheory.HG08.ftrlQueryRule h p a j c t hist) coord;
    MeasureTheory.Integrable
        (fun tr =>
          DPTheory.HG08.liftedIP
            (DPTheory.HG08.unflattenBlock h p (tr ⟨t, ht⟩) - meanVec (DPTheory.HG08.finPrefix ⋯ tr))
            (DPTheory.HG08.ftrlIterate h p a j c t (DPTheory.HG08.finPrefix ⋯ tr) - y))
        μ ∧
      ∫ (tr : Fin T → Fin (DPTheory.HG08.flatBlockDim d h p) → ℝ),
          DPTheory.HG08.liftedIP
            (DPTheory.HG08.unflattenBlock h p (tr ⟨t, ht⟩) - meanVec (DPTheory.HG08.finPrefix ⋯ tr))
            (DPTheory.HG08.ftrlIterate h p a j c t (DPTheory.HG08.finPrefix ⋯ tr) - y) ∂μ =
        0
```

### `DPTheory.HG08.ftrlRelease_mem_of_pos` (`theorem`, L11223)

```lean
theorem DPTheory.HG08.ftrlRelease_mem_of_pos :
∀ {d T : ℕ} {h p a : ℝ},
  0 < h →
    0 < ↑d →
      2 ≤ p →
        ∀ (j : ℕ),
          1 ≤ T →
            ∀ (c : DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p))
              (tr : Fin T → Fin (DPTheory.HG08.flatBlockDim d h p) → ℝ),
              DPTheory.HG08.ftrlRelease h p a j c T tr ∈ DPTheory.HG08.LiftedFeasibleSet d h p
```

### `DPTheory.HG08.ftrlPhaseMechanism_excess_eq6` (`theorem`, L11261)

```lean
theorem DPTheory.HG08.ftrlPhaseMechanism_excess_eq6 :
∀ {Z : Type u_1} {d n N T : ℕ} {h p ε H : ℝ} (hh1 : 1 ≤ h) (hld : h ≤ ↑d) (hp : 2 ≤ p),
  0 < ε →
    0 < H →
      1 ≤ n →
        1 ≤ N →
          1 ≤ T →
            ∀ (j : ℕ),
              ↑n * ε = p * h * √H →
                ↑n / 2 ^ (j + 2) ≤ ↑N →
                  p * ↑d ^ 2 / ((↑d / h ^ 2) ^ (1 / p)) ^ 2 ≤ ↑T →
                    ∀ (loss : Z → (Fin d → ℝ) → ℝ) (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ)
                      (hsub_m : ∀ (z : Z), Measurable (subgrad z)),
                      (∀ (z : Z) (x : Fin d → ℝ),
                          DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp p) (subgrad z x) ≤ 1) →
                        (∀ (z : Z) (x y : Fin d → ℝ),
                            DPTheory.HG08.lpNorm p x ≤ 1 →
                              DPTheory.HG08.lpNorm p y ≤ 1 →
                                loss z x - loss z y ≤ DPTheory.HG08.vecIP (subgrad z x) (x - y)) →
                          ∀ (c : DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p))
                            (S : Fin N → Z),
                            have hh := ⋯;
                            have hd := ⋯;
                            let a := (↑d / h ^ 2) ^ (1 / p);
                            have ha := ⋯;
                            have μ :=
                              DPTheory.HG08.ftrlPhaseMechanism hh hd hp ha ε H T j subgrad hsub_m c
                                S;
                            have Φ := fun u =>
                              DPTheory.HG08.empLoss loss S (DPTheory.HG08.blockSum u) +
                                DPTheory.HG08.liftedPenalty h p a j c u;
                            ∀ y ∈ DPTheory.HG08.LiftedFeasibleSet d h p,
                              MeasureTheory.Integrable (fun u => Φ u - Φ y) μ ∧
                                ∫ (u :
                                    DPTheory.HG08.LiftedVec d
                                      (DPTheory.HG08.numBlockSteps h (↑d) p)),
                                    Φ u - Φ y ∂μ ≤
                                  57600032 * a * 2 ^ (-2 * ↑j / p)
```

### `DPTheory.HG08.ftrlPhaseMechanism_proximity_eq6` (`theorem`, L11835)

```lean
theorem DPTheory.HG08.ftrlPhaseMechanism_proximity_eq6 :
∀ {Z : Type u_1} {d n N T : ℕ} {h p ε H : ℝ} (hh1 : 1 ≤ h) (hld : h ≤ ↑d) (hp : 2 ≤ p),
  0 < ε →
    0 < H →
      1 ≤ n →
        1 ≤ N →
          1 ≤ T →
            ∀ (j : ℕ),
              ↑n * ε = p * h * √H →
                ↑n / 2 ^ (j + 2) ≤ ↑N →
                  p * ↑d ^ 2 / ((↑d / h ^ 2) ^ (1 / p)) ^ 2 ≤ ↑T →
                    ∀ (loss : Z → (Fin d → ℝ) → ℝ) (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ)
                      (hsub_m : ∀ (z : Z), Measurable (subgrad z)),
                      (∀ (z : Z) (x : Fin d → ℝ),
                          DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp p) (subgrad z x) ≤ 1) →
                        (∀ (z : Z) (x y : Fin d → ℝ),
                            DPTheory.HG08.lpNorm p x ≤ 1 →
                              DPTheory.HG08.lpNorm p y ≤ 1 →
                                loss z x - loss z y ≤ DPTheory.HG08.vecIP (subgrad z x) (x - y)) →
                          ∀ (c : DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p))
                            (S : Fin N → Z),
                            have hh := ⋯;
                            have hd := ⋯;
                            let a := (↑d / h ^ 2) ^ (1 / p);
                            have ha := ⋯;
                            have μ :=
                              DPTheory.HG08.ftrlPhaseMechanism hh hd hp ha ε H T j subgrad hsub_m c
                                S;
                            have Φ := fun u =>
                              DPTheory.HG08.empLoss loss S (DPTheory.HG08.blockSum u) +
                                DPTheory.HG08.liftedPenalty h p a j c u;
                            ∀ yj ∈ DPTheory.HG08.LiftedFeasibleSet d h p,
                              (∀ z ∈ DPTheory.HG08.LiftedFeasibleSet d h p, Φ yj ≤ Φ z) →
                                MeasureTheory.Integrable
                                    (fun u => DPTheory.HG08.blockNormSq h p (u - yj)) μ ∧
                                  ∫ (u :
                                      DPTheory.HG08.LiftedVec d
                                        (DPTheory.HG08.numBlockSteps h (↑d) p)),
                                      DPTheory.HG08.blockNormSq h p (u - yj) ∂μ ≤
                                    345600192 * p * 256 ^ (-↑j) * 2 ^ (-2 * ↑j / p)
```

### `DPTheory.HG08.ftrlPhaseMechanism_excess_and_proximity_eq6` (`theorem`, L11967)

```lean
theorem DPTheory.HG08.ftrlPhaseMechanism_excess_and_proximity_eq6 :
∀ {Z : Type u_1} {d n N T : ℕ} {h p ε H : ℝ} (hh1 : 1 ≤ h) (hld : h ≤ ↑d) (hp : 2 ≤ p),
  0 < ε →
    0 < H →
      1 ≤ n →
        1 ≤ N →
          1 ≤ T →
            ∀ (j : ℕ),
              ↑n * ε = p * h * √H →
                ↑n / 2 ^ (j + 2) ≤ ↑N →
                  p * ↑d ^ 2 / ((↑d / h ^ 2) ^ (1 / p)) ^ 2 ≤ ↑T →
                    ∀ (loss : Z → (Fin d → ℝ) → ℝ) (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ)
                      (hsub_m : ∀ (z : Z), Measurable (subgrad z)),
                      (∀ (z : Z) (x : Fin d → ℝ),
                          DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp p) (subgrad z x) ≤ 1) →
                        (∀ (z : Z) (x y : Fin d → ℝ),
                            DPTheory.HG08.lpNorm p x ≤ 1 →
                              DPTheory.HG08.lpNorm p y ≤ 1 →
                                loss z x - loss z y ≤ DPTheory.HG08.vecIP (subgrad z x) (x - y)) →
                          ∀ (c : DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p))
                            (S : Fin N → Z),
                            have hh := ⋯;
                            have hd := ⋯;
                            let a := (↑d / h ^ 2) ^ (1 / p);
                            have ha := ⋯;
                            have μ :=
                              DPTheory.HG08.ftrlPhaseMechanism hh hd hp ha ε H T j subgrad hsub_m c
                                S;
                            have Φ := fun u =>
                              DPTheory.HG08.empLoss loss S (DPTheory.HG08.blockSum u) +
                                DPTheory.HG08.liftedPenalty h p a j c u;
                            (∀ y ∈ DPTheory.HG08.LiftedFeasibleSet d h p,
                                MeasureTheory.Integrable (fun u => Φ u - Φ y) μ ∧
                                  ∫ (u :
                                      DPTheory.HG08.LiftedVec d
                                        (DPTheory.HG08.numBlockSteps h (↑d) p)),
                                      Φ u - Φ y ∂μ ≤
                                    57600032 * a * 2 ^ (-2 * ↑j / p)) ∧
                              ∀ yj ∈ DPTheory.HG08.LiftedFeasibleSet d h p,
                                (∀ z ∈ DPTheory.HG08.LiftedFeasibleSet d h p, Φ yj ≤ Φ z) →
                                  MeasureTheory.Integrable
                                      (fun u => DPTheory.HG08.blockNormSq h p (u - yj)) μ ∧
                                    ∫ (u :
                                        DPTheory.HG08.LiftedVec d
                                          (DPTheory.HG08.numBlockSteps h (↑d) p)),
                                        DPTheory.HG08.blockNormSq h p (u - yj) ∂μ ≤
                                      345600192 * p * 256 ^ (-↑j) * 2 ^ (-2 * ↑j / p)
```

### `DPTheory.HG08.zeroVectorMechanism_privacy_and_risk` (`theorem`, L12010)

```lean
theorem DPTheory.HG08.zeroVectorMechanism_privacy_and_risk :
∀ {Z : Type u_1} [inst : DecidableEq Z] {d n : ℕ} {p ε δ : ℝ},
  1 < p →
    0 ≤ ε →
      0 ≤ δ →
        ∀ (loss : Z → (Fin d → ℝ) → ℝ) (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ),
          (∀ (z : Z) (x : Fin d → ℝ),
              DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp p) (subgrad z x) ≤ 1) →
            (∀ (z : Z) (x y : Fin d → ℝ),
                DPTheory.HG08.lpNorm p x ≤ 1 →
                  DPTheory.HG08.lpNorm p y ≤ 1 →
                    loss z x - loss z y ≤ DPTheory.HG08.vecIP (subgrad z x) (x - y)) →
              have M := DPTheory.HG08.zeroVectorMechanism d n;
              DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ ∧
                (∀ (S : Fin n → Z), ∀ᵐ (x : Fin d → ℝ) ∂M S, DPTheory.HG08.lpNorm p x ≤ 1) ∧
                  ∀ (S : Fin n → Z) (xstar : Fin d → ℝ),
                    1 ≤ n →
                      DPTheory.HG08.lpNorm p xstar ≤ 1 →
                        ∫ (x : Fin d → ℝ),
                            DPTheory.HG08.empLoss loss S x -
                              DPTheory.HG08.empLoss loss S xstar ∂M S ≤
                          1
```

### `DPTheory.HG08.ftrlERMMechanism_privacy_and_risk` (`theorem`, L12050)

```lean
theorem DPTheory.HG08.ftrlERMMechanism_privacy_and_risk :
∀ {Z : Type u_1} [inst : DecidableEq Z] {d n : ℕ} {p ε δ : ℝ} (hd1 : 1 ≤ d) (hn1 : 1 ≤ n)
  (hp : 2 ≤ p) (hε0 : 0 < ε),
  ε ≤ 1 →
    0 < δ →
      ∀ (hH1 : 1 ≤ Real.log (1 / δ)),
        p * √(Real.log (1 / δ)) ≤ ↑n * ε →
          ↑n * ε ≤ ↑d * p * √(Real.log (1 / δ)) →
            ∀ (loss : Z → (Fin d → ℝ) → ℝ) (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ)
              (hsub_m : ∀ (z : Z), Measurable (subgrad z)),
              (∀ (z : Z) (x : Fin d → ℝ),
                  DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp p) (subgrad z x) ≤ 1) →
                (∀ (z : Z) (x y : Fin d → ℝ),
                    DPTheory.HG08.lpNorm p x ≤ 1 →
                      DPTheory.HG08.lpNorm p y ≤ 1 →
                        loss z x - loss z y ≤ DPTheory.HG08.vecIP (subgrad z x) (x - y)) →
                  let H := Real.log (1 / δ);
                  let h := ↑n * ε / (p * √H);
                  have hh := ⋯;
                  have hd := ⋯;
                  let a := (↑d / h ^ 2) ^ (1 / p);
                  have ha := ⋯;
                  have T := max 1 ⌈p * ↑d ^ 2 / a ^ 2⌉₊;
                  have M := DPTheory.HG08.ftrlERMMechanism hh hd hp ha ε δ T subgrad hsub_m;
                  DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ ∧
                    (∀ (S : Fin n → Z), ∀ᵐ (x : Fin d → ℝ) ∂M S, DPTheory.HG08.lpNorm p x ≤ 1) ∧
                      ∀ (S : Fin n → Z) (xstar : Fin d → ℝ),
                        DPTheory.HG08.lpNorm p xstar ≤ 1 →
                          MeasureTheory.Integrable
                              (fun x =>
                                DPTheory.HG08.empLoss loss S x - DPTheory.HG08.empLoss loss S xstar)
                              (M S) ∧
                            ∫ (x : Fin d → ℝ),
                                  DPTheory.HG08.empLoss loss S x -
                                    DPTheory.HG08.empLoss loss S xstar ∂M S ≤
                                57600050 * a ∧
                              57600050 * a ≤ 172800150 * (↑d * H / (↑n * ε) ^ 2) ^ (1 / p)
```

### `DPTheory.HG08.blockFTRLStepKernelJoint_isMarkov` (`theorem`, L12316)

```lean
theorem DPTheory.HG08.blockFTRLStepKernelJoint_isMarkov :
∀ {Z : Type u_1} {d N : ℕ} {h p a : ℝ} (hh : 0 < h) (hd : 0 < ↑d) (hp : 2 ≤ p) (ha : 0 < a)
  (ε H : ℝ) (T j : ℕ) (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ)
  (hsub_m : ∀ (z : Z), Measurable (subgrad z)) (S : Fin N → Z) (t : ℕ),
  ProbabilityTheory.IsMarkovKernel
    (DPTheory.HG08.blockFTRLStepKernelJoint hh hd hp ha ε H T j subgrad hsub_m S t)
```

### `DPTheory.HG08.ftrlPhaseTranscriptKernelJoint_isMarkov` (`theorem`, L12340)

```lean
theorem DPTheory.HG08.ftrlPhaseTranscriptKernelJoint_isMarkov :
∀ {Z : Type u_1} {d N : ℕ} {h p a : ℝ} (hh : 0 < h) (hd : 0 < ↑d) (hp : 2 ≤ p) (ha : 0 < a)
  (ε H : ℝ) (T j : ℕ) (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ)
  (hsub_m : ∀ (z : Z), Measurable (subgrad z)) (S : Fin N → Z) (t : ℕ),
  ProbabilityTheory.IsMarkovKernel
    (DPTheory.HG08.ftrlPhaseTranscriptKernelJoint hh hd hp ha ε H T j subgrad hsub_m S t)
```

### `DPTheory.HG08.ftrlPhaseTranscriptKernelJoint_eq` (`theorem`, L12358)

```lean
theorem DPTheory.HG08.ftrlPhaseTranscriptKernelJoint_eq :
∀ {Z : Type u_1} {d N : ℕ} {h p a : ℝ} (hh : 0 < h) (hd : 0 < ↑d) (hp : 2 ≤ p) (ha : 0 < a)
  (ε H : ℝ) (T j : ℕ) (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ)
  (hsub_m : ∀ (z : Z), Measurable (subgrad z)) (S : Fin N → Z)
  (c : DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p)) (t : ℕ),
  (DPTheory.HG08.ftrlPhaseTranscriptKernelJoint hh hd hp ha ε H T j subgrad hsub_m S t) c =
    DPTheory.adaptivePi
      (DPTheory.HG08.blockFTRLStepKernel h p ε H T j subgrad (DPTheory.HG08.ftrlQueryRule h p a j c)
        ⋯)
      t S
```

### `DPTheory.HG08.ftrlPhaseMechanismKernel_isMarkov` (`theorem`, L12401)

```lean
theorem DPTheory.HG08.ftrlPhaseMechanismKernel_isMarkov :
∀ {Z : Type u_1} {d N : ℕ} {h p a : ℝ} (hh : 0 < h) (hd : 0 < ↑d) (hp : 2 ≤ p) (ha : 0 < a)
  (ε H : ℝ) (T j : ℕ) (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ)
  (hsub_m : ∀ (z : Z), Measurable (subgrad z)) (S : Fin N → Z),
  ProbabilityTheory.IsMarkovKernel
    (DPTheory.HG08.ftrlPhaseMechanismKernel hh hd hp ha ε H T j subgrad hsub_m S)
```

### `DPTheory.HG08.ftrlPhaseMechanismKernel_eq` (`theorem`, L12416)

```lean
theorem DPTheory.HG08.ftrlPhaseMechanismKernel_eq :
∀ {Z : Type u_1} {d N : ℕ} {h p a : ℝ} (hh : 0 < h) (hd : 0 < ↑d) (hp : 2 ≤ p) (ha : 0 < a)
  (ε H : ℝ) (T j : ℕ) (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ)
  (hsub_m : ∀ (z : Z), Measurable (subgrad z)) (S : Fin N → Z)
  (c : DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p)),
  (DPTheory.HG08.ftrlPhaseMechanismKernel hh hd hp ha ε H T j subgrad hsub_m S) c =
    DPTheory.HG08.ftrlPhaseMechanism hh hd hp ha ε H T j subgrad hsub_m c S
```

### `DPTheory.HG08.ftrlPhaseKernel_isMarkov` (`theorem`, L12483)

```lean
theorem DPTheory.HG08.ftrlPhaseKernel_isMarkov :
∀ {Z : Type u_1} {d n : ℕ} {h p a : ℝ} (hh : 0 < h) (hd : 0 < ↑d) (hp : 2 ≤ p) (ha : 0 < a)
  (ε H : ℝ) (T : ℕ) (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ)
  (hsub_m : ∀ (z : Z), Measurable (subgrad z)) (j : ℕ)
  (batch : Fin (DPTheory.HG08.dyadicBatchSize n j) → Z),
  ProbabilityTheory.IsMarkovKernel
    (DPTheory.HG08.ftrlPhaseKernel hh hd hp ha ε H T subgrad hsub_m j batch)
```

### `DPTheory.HG08.ftrlPhaseKernel_apply_of_pos` (`theorem`, L12499)

```lean
theorem DPTheory.HG08.ftrlPhaseKernel_apply_of_pos :
∀ {Z : Type u_1} {d n : ℕ} {h p a : ℝ} (hh : 0 < h) (hd : 0 < ↑d) (hp : 2 ≤ p) (ha : 0 < a)
  (ε H : ℝ) (T : ℕ) (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ)
  (hsub_m : ∀ (z : Z), Measurable (subgrad z)) (j : ℕ),
  1 ≤ DPTheory.HG08.dyadicBatchSize n j →
    ∀ (batch : Fin (DPTheory.HG08.dyadicBatchSize n j) → Z)
      (hist : Fin j → DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p)),
      (DPTheory.HG08.ftrlPhaseKernel hh hd hp ha ε H T subgrad hsub_m j batch) hist =
        DPTheory.HG08.ftrlPhaseMechanism hh hd hp ha ε H T j subgrad hsub_m
          (if hj : 0 < j then hist ⟨j - 1, ⋯⟩ else 0) batch
```

### `DPTheory.HG08.localizedFTRLMechanism_probApproxDP` (`theorem`, L12541)

```lean
theorem DPTheory.HG08.localizedFTRLMechanism_probApproxDP :
∀ {Z : Type u_1} [inst : DecidableEq Z] {d n T J : ℕ} {h p a ε δ : ℝ} (hh : 0 < h) (hld : h ≤ ↑d)
  (hp : 2 ≤ p) (ha : 0 < a),
  0 < ε →
    ε ≤ 1 →
      0 < δ →
        1 ≤ Real.log (1 / δ) →
          1 ≤ T →
            ∀ (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ) (hsub_m : ∀ (z : Z), Measurable (subgrad z)),
              (∀ (z : Z) (x : Fin d → ℝ),
                  DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp p) (subgrad z x) ≤ 1) →
                have hd := ⋯;
                have H := Real.log (1 / δ);
                have M := DPTheory.HG08.localizedFTRLMechanism hh hd hp ha ε H T J subgrad hsub_m;
                DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ ∧
                  ∀ (S : Fin n → Z), ∀ᵐ (x : Fin d → ℝ) ∂M S, DPTheory.HG08.lpNorm p x ≤ 1
```

### `DPTheory.HG08.liftedPenalty_midpoint_head_tail` (`theorem`, L12712)

```lean
theorem DPTheory.HG08.liftedPenalty_midpoint_head_tail :
∀ {d : ℕ} {h p a : ℝ},
  0 < h →
    0 < ↑d →
      2 ≤ p →
        0 ≤ a →
          ∀ (j : ℕ) (c x y : DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p)),
            have A := a * 256 ^ j / h ^ (1 - 2 / p);
            have C := a * 4 ^ j * (h / ↑d) * 32 ^ (-p);
            (DPTheory.HG08.liftedPenalty h p a j c x + DPTheory.HG08.liftedPenalty h p a j c y) /
                  2 -
                DPTheory.HG08.liftedPenalty h p a j c ((1 / 2) • (x + y)) ≥
              A / 4 * DPTheory.HG08.lpNorm 2 ((x - y) 0) ^ 2 +
                2 ^ (-p) * C * DPTheory.HG08.lpNorm p (DPTheory.HG08.blockTailSum (x - y)) ^ p
```

### `DPTheory.HG08.continuousOn_ermPhaseObj` (`theorem`, L12836)

```lean
theorem DPTheory.HG08.continuousOn_ermPhaseObj :
∀ {Z : Type u_1} {d N : ℕ} {h p a : ℝ},
  2 ≤ p →
    ∀ (j : ℕ) (loss : Z → (Fin d → ℝ) → ℝ) (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ),
      (∀ (z : Z) (x : Fin d → ℝ),
          DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp p) (subgrad z x) ≤ 1) →
        (∀ (z : Z) (x y : Fin d → ℝ),
            DPTheory.HG08.lpNorm p x ≤ 1 →
              DPTheory.HG08.lpNorm p y ≤ 1 →
                loss z x - loss z y ≤ DPTheory.HG08.vecIP (subgrad z x) (x - y)) →
          ∀ (S : Fin N → Z) (c : DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p)),
            ContinuousOn (DPTheory.HG08.ermPhaseObj h p a j loss S c)
              (DPTheory.HG08.LiftedFeasibleSet d h p)
```

### `DPTheory.HG08.exists_ermMinimizer` (`theorem`, L12871)

```lean
theorem DPTheory.HG08.exists_ermMinimizer :
∀ {Z : Type u_1} {d N : ℕ} {h p a : ℝ},
  0 < h →
    0 < ↑d →
      2 ≤ p →
        0 < a →
          ∀ (j : ℕ) (loss : Z → (Fin d → ℝ) → ℝ) (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ),
            (∀ (z : Z) (x : Fin d → ℝ),
                DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp p) (subgrad z x) ≤ 1) →
              (∀ (z : Z) (x y : Fin d → ℝ),
                  DPTheory.HG08.lpNorm p x ≤ 1 →
                    DPTheory.HG08.lpNorm p y ≤ 1 →
                      loss z x - loss z y ≤ DPTheory.HG08.vecIP (subgrad z x) (x - y)) →
                ∀ (S : Fin N → Z)
                  (c : DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p)),
                  ∃ y ∈ DPTheory.HG08.LiftedFeasibleSet d h p,
                    ∀ z ∈ DPTheory.HG08.LiftedFeasibleSet d h p,
                      DPTheory.HG08.ermPhaseObj h p a j loss S c y ≤
                        DPTheory.HG08.ermPhaseObj h p a j loss S c z
```

### `DPTheory.HG08.ermMinimizer_spec` (`theorem`, L12896)

```lean
theorem DPTheory.HG08.ermMinimizer_spec :
∀ {Z : Type u_1} {d N : ℕ} {h p a : ℝ},
  0 < h →
    0 < ↑d →
      2 ≤ p →
        0 < a →
          ∀ (j : ℕ) (loss : Z → (Fin d → ℝ) → ℝ) (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ),
            (∀ (z : Z) (x : Fin d → ℝ),
                DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp p) (subgrad z x) ≤ 1) →
              (∀ (z : Z) (x y : Fin d → ℝ),
                  DPTheory.HG08.lpNorm p x ≤ 1 →
                    DPTheory.HG08.lpNorm p y ≤ 1 →
                      loss z x - loss z y ≤ DPTheory.HG08.vecIP (subgrad z x) (x - y)) →
                ∀ (S : Fin N → Z)
                  (c : DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p)),
                  DPTheory.HG08.ermMinimizer h p a j loss S c ∈
                      DPTheory.HG08.LiftedFeasibleSet d h p ∧
                    ∀ z ∈ DPTheory.HG08.LiftedFeasibleSet d h p,
                      DPTheory.HG08.ermPhaseObj h p a j loss S c
                          (DPTheory.HG08.ermMinimizer h p a j loss S c) ≤
                        DPTheory.HG08.ermPhaseObj h p a j loss S c z
```

### `DPTheory.HG08.ermPhaseObj_quadratic_growth` (`theorem`, L12912)

```lean
theorem DPTheory.HG08.ermPhaseObj_quadratic_growth :
∀ {Z : Type u_1} {d N : ℕ} {h p a : ℝ},
  0 < h →
    0 < ↑d →
      2 ≤ p →
        0 < a →
          1 ≤ N →
            ∀ (j : ℕ) (loss : Z → (Fin d → ℝ) → ℝ) (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ),
              (∀ (z : Z) (x : Fin d → ℝ),
                  DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp p) (subgrad z x) ≤ 1) →
                (∀ (z : Z) (x y : Fin d → ℝ),
                    DPTheory.HG08.lpNorm p x ≤ 1 →
                      DPTheory.HG08.lpNorm p y ≤ 1 →
                        loss z x - loss z y ≤ DPTheory.HG08.vecIP (subgrad z x) (x - y)) →
                  ∀ (S : Fin N → Z)
                    (c : DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p))
                    {u : DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p)},
                    u ∈ DPTheory.HG08.LiftedFeasibleSet d h p →
                      have y := DPTheory.HG08.ermMinimizer h p a j loss S c;
                      have lam := a * 256 ^ j / (↑(DPTheory.HG08.smoothV p) - 1);
                      lam / 2 * DPTheory.HG08.blockNormSq h p (u - y) ≤
                        DPTheory.HG08.ermPhaseObj h p a j loss S c u -
                          DPTheory.HG08.ermPhaseObj h p a j loss S c y
```

### `DPTheory.HG08.ermMinimizer_measurable_joint` (`theorem`, L13000)

```lean
theorem DPTheory.HG08.ermMinimizer_measurable_joint :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {d N : ℕ} {h p a : ℝ},
  0 < h →
    0 < ↑d →
      2 ≤ p →
        0 < a →
          1 ≤ N →
            ∀ (j : ℕ) (loss : Z → (Fin d → ℝ) → ℝ),
              Measurable (Function.uncurry loss) →
                ∀ (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ),
                  (∀ (z : Z) (x : Fin d → ℝ),
                      DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp p) (subgrad z x) ≤ 1) →
                    (∀ (z : Z) (x y : Fin d → ℝ),
                        DPTheory.HG08.lpNorm p x ≤ 1 →
                          DPTheory.HG08.lpNorm p y ≤ 1 →
                            loss z x - loss z y ≤ DPTheory.HG08.vecIP (subgrad z x) (x - y)) →
                      Measurable fun q => DPTheory.HG08.ermMinimizer h p a j loss q.1 q.2
```

### `DPTheory.HG08.ermMinimizer_neighbor_stability_eq7` (`theorem`, L13160)

```lean
theorem DPTheory.HG08.ermMinimizer_neighbor_stability_eq7 :
∀ {Z : Type u_1} [inst : DecidableEq Z] {d n N : ℕ} {h p : ℝ},
  1 ≤ h →
    h ≤ ↑d →
      h ≤ ↑n →
        2 ≤ p →
          1 ≤ N →
            ∀ (j : ℕ),
              ↑n / 2 ^ (j + 2) ≤ ↑N →
                ∀ (loss : Z → (Fin d → ℝ) → ℝ) (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ),
                  (∀ (z : Z) (x : Fin d → ℝ),
                      DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp p) (subgrad z x) ≤ 1) →
                    (∀ (z : Z) (x y : Fin d → ℝ),
                        DPTheory.HG08.lpNorm p x ≤ 1 →
                          DPTheory.HG08.lpNorm p y ≤ 1 →
                            loss z x - loss z y ≤ DPTheory.HG08.vecIP (subgrad z x) (x - y)) →
                      ∀ (c : DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p))
                        {S S' : Fin N → Z},
                        DPTheory.HammingAdj S S' →
                          have a := (↑d / h ^ 2) ^ (1 / p);
                          have y := DPTheory.HG08.ermMinimizer h p a j loss S c;
                          have y' := DPTheory.HG08.ermMinimizer h p a j loss S' c;
                          DPTheory.HG08.lpNorm p
                              (DPTheory.HG08.blockSum y - DPTheory.HG08.blockSum y') ≤
                            32768 * a * (128 ^ (-↑j) + 2 ^ (-↑j / (p - 1)))
```

### `DPTheory.HG08.integral_rpow_le_rpow_integral` (`theorem`, L13502)

```lean
theorem DPTheory.HG08.integral_rpow_le_rpow_integral :
∀ {β : Type u_1} [inst : MeasurableSpace β] {μ : MeasureTheory.Measure β}
  [MeasureTheory.IsProbabilityMeasure μ] {f : β → ℝ} {α : ℝ},
  0 < α →
    α ≤ 1 →
      (∀ (x : β), 0 ≤ f x) →
        MeasureTheory.Integrable f μ →
          MeasureTheory.Integrable (fun x => f x ^ α) μ →
            ∫ (x : β), f x ^ α ∂μ ≤ (∫ (x : β), f x ∂μ) ^ α
```

### `DPTheory.HG08.popRisk_lipschitz` (`theorem`, L13555)

```lean
theorem DPTheory.HG08.popRisk_lipschitz :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {d : ℕ} {p B : ℝ},
  1 < p →
    ∀ (D : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure D]
      (loss : Z → (Fin d → ℝ) → ℝ),
      Measurable (Function.uncurry loss) →
        (∀ (z : Z), |loss z 0| ≤ B) →
          ∀ (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ),
            (∀ (z : Z) (x : Fin d → ℝ),
                DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp p) (subgrad z x) ≤ 1) →
              (∀ (z : Z) (x y : Fin d → ℝ),
                  DPTheory.HG08.lpNorm p x ≤ 1 →
                    DPTheory.HG08.lpNorm p y ≤ 1 →
                      loss z x - loss z y ≤ DPTheory.HG08.vecIP (subgrad z x) (x - y)) →
                ∀ {x y : Fin d → ℝ},
                  DPTheory.HG08.lpNorm p x ≤ 1 →
                    DPTheory.HG08.lpNorm p y ≤ 1 →
                      |DPTheory.HG08.popRisk D loss x - DPTheory.HG08.popRisk D loss y| ≤
                        DPTheory.HG08.lpNorm p (x - y)
```

### `DPTheory.HG08.popRisk_bound` (`theorem`, L13584)

```lean
theorem DPTheory.HG08.popRisk_bound :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {d : ℕ} {p B : ℝ},
  1 < p →
    ∀ (D : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure D]
      (loss : Z → (Fin d → ℝ) → ℝ),
      Measurable (Function.uncurry loss) →
        (∀ (z : Z), |loss z 0| ≤ B) →
          ∀ (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ),
            (∀ (z : Z) (x : Fin d → ℝ),
                DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp p) (subgrad z x) ≤ 1) →
              (∀ (z : Z) (x y : Fin d → ℝ),
                  DPTheory.HG08.lpNorm p x ≤ 1 →
                    DPTheory.HG08.lpNorm p y ≤ 1 →
                      loss z x - loss z y ≤ DPTheory.HG08.vecIP (subgrad z x) (x - y)) →
                ∀ {x : Fin d → ℝ},
                  DPTheory.HG08.lpNorm p x ≤ 1 → |DPTheory.HG08.popRisk D loss x| ≤ B + 1
```

### `DPTheory.HG08.popRisk_measurable` (`theorem`, L13610)

```lean
theorem DPTheory.HG08.popRisk_measurable :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {d : ℕ} (D : MeasureTheory.Measure Z)
  [MeasureTheory.IsProbabilityMeasure D] (loss : Z → (Fin d → ℝ) → ℝ),
  Measurable (Function.uncurry loss) → Measurable (DPTheory.HG08.popRisk D loss)
```

### `DPTheory.HG08.sco_single_phase_erm_step` (`theorem`, L13619)

```lean
theorem DPTheory.HG08.sco_single_phase_erm_step :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] [DecidableEq Z] {d n N : ℕ} {h p B : ℝ},
  1 ≤ h →
    h ≤ ↑d →
      h ≤ ↑n →
        2 ≤ p →
          1 ≤ N →
            ∀ (j : ℕ),
              ↑n / 2 ^ (j + 2) ≤ ↑N →
                ∀ (D : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure D]
                  (loss : Z → (Fin d → ℝ) → ℝ),
                  Measurable (Function.uncurry loss) →
                    (∀ (z : Z), |loss z 0| ≤ B) →
                      ∀ (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ),
                        (∀ (z : Z) (x : Fin d → ℝ),
                            DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp p) (subgrad z x) ≤ 1) →
                          (∀ (z : Z) (x y : Fin d → ℝ),
                              DPTheory.HG08.lpNorm p x ≤ 1 →
                                DPTheory.HG08.lpNorm p y ≤ 1 →
                                  loss z x - loss z y ≤ DPTheory.HG08.vecIP (subgrad z x) (x - y)) →
                            ∀
                              (c y_prev :
                                DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p)),
                              y_prev ∈ DPTheory.HG08.LiftedFeasibleSet d h p →
                                have a := (↑d / h ^ 2) ^ (1 / p);
                                have PN := MeasureTheory.Measure.pi fun x => D;
                                ∫ (S : Fin N → Z),
                                    DPTheory.HG08.popRisk D loss
                                      (DPTheory.HG08.blockSum
                                        (DPTheory.HG08.ermMinimizer h p a j loss S c)) ∂PN ≤
                                  DPTheory.HG08.popRisk D loss (DPTheory.HG08.blockSum y_prev) +
                                      DPTheory.HG08.liftedPenalty h p a j c y_prev +
                                    32768 * a * (128 ^ (-↑j) + 2 ^ (-↑j / (p - 1)))
```

### `DPTheory.HG08.sco_phase_penalty_expectation_bound` (`theorem`, L13797)

```lean
theorem DPTheory.HG08.sco_phase_penalty_expectation_bound :
∀ {Z : Type u_1} {d n N T : ℕ} {h p ε H : ℝ} (hh1 : 1 ≤ h) (hld : h ≤ ↑d) (hp : 2 ≤ p),
  0 < ε →
    0 < H →
      1 ≤ n →
        1 ≤ N →
          1 ≤ T →
            ∀ (j : ℕ),
              ↑n * ε = p * h * √H →
                ↑n / 2 ^ (j + 2) ≤ ↑N →
                  p * ↑d ^ 2 / ((↑d / h ^ 2) ^ (1 / p)) ^ 2 ≤ ↑T →
                    ∀ (loss : Z → (Fin d → ℝ) → ℝ) (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ)
                      (hsub_m : ∀ (z : Z), Measurable (subgrad z)),
                      (∀ (z : Z) (x : Fin d → ℝ),
                          DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp p) (subgrad z x) ≤ 1) →
                        (∀ (z : Z) (x y : Fin d → ℝ),
                            DPTheory.HG08.lpNorm p x ≤ 1 →
                              DPTheory.HG08.lpNorm p y ≤ 1 →
                                loss z x - loss z y ≤ DPTheory.HG08.vecIP (subgrad z x) (x - y)) →
                          ∀ (c : DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p))
                            (S : Fin N → Z),
                            have hh := ⋯;
                            have hd := ⋯;
                            let a := (↑d / h ^ 2) ^ (1 / p);
                            have ha := ⋯;
                            have μ :=
                              DPTheory.HG08.ftrlPhaseMechanism hh hd hp ha ε H T j subgrad hsub_m c
                                S;
                            have yj := DPTheory.HG08.ermMinimizer h p a j loss S c;
                            ∫ (u :
                                DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p)),
                                DPTheory.HG08.liftedPenalty h p a (j + 1) u yj ∂μ ≤
                              260 * 345600192 * p * a * 2 ^ (-2 * ↑j / p)
```

### `DPTheory.HG08.sco_final_release_error` (`theorem`, L14029)

```lean
theorem DPTheory.HG08.sco_final_release_error :
∀ {Z : Type u_1} {d n N T : ℕ} {h p ε H : ℝ} (hh1 : 1 ≤ h) (hld : h ≤ ↑d) (hp : 2 ≤ p),
  0 < ε →
    0 < H →
      1 ≤ n →
        1 ≤ N →
          1 ≤ T →
            ∀ (j : ℕ),
              ↑n * ε = p * h * √H →
                ↑n / 2 ^ (j + 2) ≤ ↑N →
                  p * ↑d ^ 2 / ((↑d / h ^ 2) ^ (1 / p)) ^ 2 ≤ ↑T →
                    h ≤ 4 * 2 ^ j →
                      ∀ (loss : Z → (Fin d → ℝ) → ℝ) (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ)
                        (hsub_m : ∀ (z : Z), Measurable (subgrad z)),
                        (∀ (z : Z) (x : Fin d → ℝ),
                            DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp p) (subgrad z x) ≤ 1) →
                          (∀ (z : Z) (x y : Fin d → ℝ),
                              DPTheory.HG08.lpNorm p x ≤ 1 →
                                DPTheory.HG08.lpNorm p y ≤ 1 →
                                  loss z x - loss z y ≤ DPTheory.HG08.vecIP (subgrad z x) (x - y)) →
                            ∀ (c : DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p))
                              (S : Fin N → Z),
                              have hh := ⋯;
                              have hd := ⋯;
                              let a := (↑d / h ^ 2) ^ (1 / p);
                              have ha := ⋯;
                              have μ :=
                                DPTheory.HG08.ftrlPhaseMechanism hh hd hp ha ε H T j subgrad hsub_m
                                  c S;
                              have yj := DPTheory.HG08.ermMinimizer h p a j loss S c;
                              ∫ (u :
                                  DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p)),
                                  DPTheory.HG08.lpNorm p
                                    (DPTheory.HG08.blockSum u - DPTheory.HG08.blockSum yj) ∂μ ≤
                                1300000 * √p * a
```

### `DPTheory.HG08.dyadicBatchFromPrefix_eq` (`theorem`, L14298)

```lean
theorem DPTheory.HG08.dyadicBatchFromPrefix_eq :
∀ {Z : Type u_1} {n k j : ℕ} (hj : j < k) (S : Fin n → Z),
  DPTheory.HG08.dyadicBatchFromPrefix j hj (DPTheory.HG08.dyadicPrefixSlice k S) =
    DPTheory.HG08.dyadicBatch j S
```

### `DPTheory.HG08.measurePreserving_dyadicPrefix_batch` (`theorem`, L14301)

```lean
theorem DPTheory.HG08.measurePreserving_dyadicPrefix_batch :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {n : ℕ} (k : ℕ) (D : MeasureTheory.Measure Z)
  [MeasureTheory.IsProbabilityMeasure D],
  MeasureTheory.MeasurePreserving
    (fun S => (DPTheory.HG08.dyadicPrefixSlice k S, DPTheory.HG08.dyadicBatch k S))
    (MeasureTheory.Measure.pi fun x => D)
    ((MeasureTheory.Measure.pi fun x => D).prod (MeasureTheory.Measure.pi fun x => D))
```

### `DPTheory.HG08.ftrlPhaseTranscriptKernelS_isMarkov` (`theorem`, L14431)

```lean
theorem DPTheory.HG08.ftrlPhaseTranscriptKernelS_isMarkov :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {d N : ℕ} {h p a : ℝ} (hh : 0 < h) (hd : 0 < ↑d)
  (hp : 2 ≤ p) (ha : 0 < a) (ε H : ℝ) (T j : ℕ) (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ)
  (hsub_joint : Measurable (Function.uncurry subgrad)) (t : ℕ),
  ProbabilityTheory.IsMarkovKernel
    (DPTheory.HG08.ftrlPhaseTranscriptKernelS hh hd hp ha ε H T j subgrad hsub_joint t)
```

### `DPTheory.HG08.ftrlPhaseTranscriptKernelS_eq` (`theorem`, L14453)

```lean
theorem DPTheory.HG08.ftrlPhaseTranscriptKernelS_eq :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {d N : ℕ} {h p a : ℝ} (hh : 0 < h) (hd : 0 < ↑d)
  (hp : 2 ≤ p) (ha : 0 < a) (ε H : ℝ) (T j : ℕ) (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ)
  (hsub_joint : Measurable (Function.uncurry subgrad)) (S : Fin N → Z)
  (c : DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p)) (t : ℕ),
  have hsub_m := ⋯;
  (DPTheory.HG08.ftrlPhaseTranscriptKernelS hh hd hp ha ε H T j subgrad hsub_joint t) (S, c) =
    (DPTheory.HG08.ftrlPhaseTranscriptKernelJoint hh hd hp ha ε H T j subgrad hsub_m S t) c
```

### `DPTheory.HG08.ftrlPhaseMechanismKernelS_isMarkov` (`theorem`, L14498)

```lean
theorem DPTheory.HG08.ftrlPhaseMechanismKernelS_isMarkov :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {d N : ℕ} {h p a : ℝ} (hh : 0 < h) (hd : 0 < ↑d)
  (hp : 2 ≤ p) (ha : 0 < a) (ε H : ℝ) (T j : ℕ) (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ)
  (hsub_joint : Measurable (Function.uncurry subgrad)),
  ProbabilityTheory.IsMarkovKernel
    (DPTheory.HG08.ftrlPhaseMechanismKernelS hh hd hp ha ε H T j subgrad hsub_joint)
```

### `DPTheory.HG08.ftrlPhaseMechanismKernelS_eq` (`theorem`, L14522)

```lean
theorem DPTheory.HG08.ftrlPhaseMechanismKernelS_eq :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {d N : ℕ} {h p a : ℝ} (hh : 0 < h) (hd : 0 < ↑d)
  (hp : 2 ≤ p) (ha : 0 < a) (ε H : ℝ) (T j : ℕ) (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ)
  (hsub_joint : Measurable (Function.uncurry subgrad)) (S : Fin N → Z)
  (c : DPTheory.HG08.LiftedVec d (DPTheory.HG08.numBlockSteps h (↑d) p)),
  have hsub_m := ⋯;
  (DPTheory.HG08.ftrlPhaseMechanismKernelS hh hd hp ha ε H T j subgrad hsub_joint) (S, c) =
    DPTheory.HG08.ftrlPhaseMechanism hh hd hp ha ε H T j subgrad hsub_m c S
```

### `DPTheory.HG08.localizedFTRLPrefixKernel_isMarkov` (`theorem`, L14613)

```lean
theorem DPTheory.HG08.localizedFTRLPrefixKernel_isMarkov :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {d n : ℕ} {h p a : ℝ} (hh : 0 < h) (hd : 0 < ↑d)
  (hp : 2 ≤ p) (ha : 0 < a) (ε H : ℝ) (T : ℕ) (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ)
  (hsub_joint : Measurable (Function.uncurry subgrad)) (k : ℕ),
  ProbabilityTheory.IsMarkovKernel
    (DPTheory.HG08.localizedFTRLPrefixKernel hh hd hp ha ε H T subgrad hsub_joint k)
```

### `DPTheory.HG08.localizedFTRLPrefixKernel_eq` (`theorem`, L14647)

```lean
theorem DPTheory.HG08.localizedFTRLPrefixKernel_eq :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {d n : ℕ} {h p a : ℝ} (hh : 0 < h) (hd : 0 < ↑d)
  (hp : 2 ≤ p) (ha : 0 < a) (ε H : ℝ) (T : ℕ) (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ)
  (hsub_joint : Measurable (Function.uncurry subgrad)) (S : Fin n → Z) (k : ℕ),
  have hsub_m := ⋯;
  (DPTheory.HG08.localizedFTRLPrefixKernel hh hd hp ha ε H T subgrad hsub_joint k)
      (DPTheory.HG08.dyadicPrefixSlice k S) =
    DPTheory.HG08.localizedFTRLTranscript hh hd hp ha ε H T k subgrad hsub_m S
```

### `DPTheory.HG08.localizedFTRLMechanism_privacy_and_risk` (`theorem`, L15073)

```lean
theorem DPTheory.HG08.localizedFTRLMechanism_privacy_and_risk :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] [inst_1 : DecidableEq Z] {d n : ℕ} {p ε δ B : ℝ}
  (hd1 : 1 ≤ d) (hn1 : 1 ≤ n) (hp : 2 ≤ p) (hε0 : 0 < ε),
  ε ≤ 1 →
    0 < δ →
      ∀ (hH1 : 1 ≤ Real.log (1 / δ)),
        p * √(Real.log (1 / δ)) ≤ ↑n * ε →
          ↑n * ε ≤ ↑d * p * √(Real.log (1 / δ)) →
            ∀ (D : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure D]
              (loss : Z → (Fin d → ℝ) → ℝ),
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
                        let H := Real.log (1 / δ);
                        let h := ↑n * ε / (p * √H);
                        have hh := ⋯;
                        have hd := ⋯;
                        let a := (↑d / h ^ 2) ^ (1 / p);
                        have ha := ⋯;
                        have T := max 1 ⌈p * ↑d ^ 2 / a ^ 2⌉₊;
                        have J := Nat.log 2 n;
                        have hsub_m := ⋯;
                        have M :=
                          DPTheory.HG08.localizedFTRLMechanism hh hd hp ha ε H T J subgrad hsub_m;
                        have Pn := MeasureTheory.Measure.pi fun x => D;
                        DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ ∧
                          (∀ (S : Fin n → Z),
                              ∀ᵐ (x : Fin d → ℝ) ∂M S, DPTheory.HG08.lpNorm p x ≤ 1) ∧
                            ∀ (xstar : Fin d → ℝ),
                              DPTheory.HG08.lpNorm p xstar ≤ 1 →
                                MeasureTheory.Integrable
                                    (fun S =>
                                      ∫ (x : Fin d → ℝ), DPTheory.HG08.popRisk D loss x ∂M S -
                                        DPTheory.HG08.popRisk D loss xstar)
                                    Pn ∧
                                  ∫ (S : Fin n → Z),
                                        ∫ (x : Fin d → ℝ), DPTheory.HG08.popRisk D loss x ∂M S -
                                          DPTheory.HG08.popRisk D loss xstar ∂Pn ≤
                                      270000000000 * p ^ 2 * a ∧
                                    270000000000 * p ^ 2 * a ≤
                                      810000000000 * p ^ 2 * (↑d * H / (↑n * ε) ^ 2) ^ (1 / p)
```

### `DPTheory.HG08.vector_erm_ftrl_or_zero_privacy_and_risk` (`theorem`, L15584)

```lean
theorem DPTheory.HG08.vector_erm_ftrl_or_zero_privacy_and_risk :
∀ {Z : Type u_1} [inst : DecidableEq Z] {d n : ℕ} {p ε δ : ℝ},
  1 ≤ d →
    1 ≤ n →
      2 ≤ p →
        0 < ε →
          ε ≤ 1 →
            0 < δ →
              1 ≤ Real.log (1 / δ) →
                ↑n * ε ≤ ↑d * p * √(Real.log (1 / δ)) →
                  ∀ (loss : Z → (Fin d → ℝ) → ℝ) (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ),
                    (∀ (z : Z), Measurable (subgrad z)) →
                      (∀ (z : Z) (x : Fin d → ℝ),
                          DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp p) (subgrad z x) ≤ 1) →
                        (∀ (z : Z) (x y : Fin d → ℝ),
                            DPTheory.HG08.lpNorm p x ≤ 1 →
                              DPTheory.HG08.lpNorm p y ≤ 1 →
                                loss z x - loss z y ≤ DPTheory.HG08.vecIP (subgrad z x) (x - y)) →
                          have H := Real.log (1 / δ);
                          ∃ M,
                            DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ ∧
                              (∀ (S : Fin n → Z),
                                  ∀ᵐ (x : Fin d → ℝ) ∂M S, DPTheory.HG08.lpNorm p x ≤ 1) ∧
                                ∀ (S : Fin n → Z) (xstar : Fin d → ℝ),
                                  DPTheory.HG08.lpNorm p xstar ≤ 1 →
                                    ∫ (x : Fin d → ℝ),
                                        DPTheory.HG08.empLoss loss S x -
                                          DPTheory.HG08.empLoss loss S xstar ∂M S ≤
                                      min 1 (172800150 * (↑d * H / (↑n * ε) ^ 2) ^ (1 / p))
```

### `DPTheory.HG08.vector_sco_ftrl_or_zero_privacy_and_risk` (`theorem`, L15653)

```lean
theorem DPTheory.HG08.vector_sco_ftrl_or_zero_privacy_and_risk :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] [inst_1 : DecidableEq Z] {d n : ℕ} {p ε δ B : ℝ},
  1 ≤ d →
    1 ≤ n →
      2 ≤ p →
        0 < ε →
          ε ≤ 1 →
            0 < δ →
              1 ≤ Real.log (1 / δ) →
                ↑n * ε ≤ ↑d * p * √(Real.log (1 / δ)) →
                  ∀ (D : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure D]
                    (loss : Z → (Fin d → ℝ) → ℝ),
                    Measurable (Function.uncurry loss) →
                      (∀ (z : Z), |loss z 0| ≤ B) →
                        ∀ (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ),
                          Measurable (Function.uncurry subgrad) →
                            (∀ (z : Z) (x : Fin d → ℝ),
                                DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp p) (subgrad z x) ≤ 1) →
                              (∀ (z : Z) (x y : Fin d → ℝ),
                                  DPTheory.HG08.lpNorm p x ≤ 1 →
                                    DPTheory.HG08.lpNorm p y ≤ 1 →
                                      loss z x - loss z y ≤
                                        DPTheory.HG08.vecIP (subgrad z x) (x - y)) →
                                have H := Real.log (1 / δ);
                                have Pn := MeasureTheory.Measure.pi fun x => D;
                                ∃ M,
                                  DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ ∧
                                    (∀ (S : Fin n → Z),
                                        ∀ᵐ (x : Fin d → ℝ) ∂M S, DPTheory.HG08.lpNorm p x ≤ 1) ∧
                                      ∀ (xstar : Fin d → ℝ),
                                        DPTheory.HG08.lpNorm p xstar ≤ 1 →
                                          ∫ (S : Fin n → Z),
                                              ∫ (x : Fin d → ℝ),
                                                  DPTheory.HG08.popRisk D loss x ∂M S -
                                                DPTheory.HG08.popRisk D loss xstar ∂Pn ≤
                                            min 1
                                              (810000000000 * p ^ 2 *
                                                (↑d * H / (↑n * ε) ^ 2) ^ (1 / p))
```

### `DPTheory.HG08.HMinus_ge_one` (`theorem`, L15790)

```lean
theorem DPTheory.HG08.HMinus_ge_one :
∀ {D n δ : ℝ}, 1 ≤ D → 0 < n → 0 < δ → δ ≤ 1 / (400 * n) → 1 ≤ DPTheory.HG08.HMinus D n δ
```

### `DPTheory.HG08.H0Param_bounds` (`theorem`, L15804)

```lean
theorem DPTheory.HG08.H0Param_bounds :
∀ {D n δ : ℝ},
  10 ^ 48 ≤ D →
    0 < n →
      0 < δ →
        δ ≤ 1 / (400 * n) →
          1 ≤ DPTheory.HG08.H0Param D n δ ∧
            DPTheory.HG08.H0Param D n δ ≤ DPTheory.HG08.HMinus D n δ ∧
              DPTheory.HG08.H0Param D n δ ≤ D / 10 ^ 48 ∧
                10 ^ (-48) * DPTheory.HG08.HMinus D n δ ≤ DPTheory.HG08.H0Param D n δ
```

### `DPTheory.HG08.param_checks_eq9` (`theorem`, L15822)

```lean
theorem DPTheory.HG08.param_checks_eq9 :
∀ {m b n : ℕ} {ε δ : ℝ},
  1 ≤ m →
    1 ≤ b →
      10 ^ 48 ≤ ↑m * ↑b →
        10 ^ 8 ≤ n →
          0 < ε →
            ε ≤ 1 →
              0 < δ →
                δ ≤ 1 / (400 * ↑n) →
                  have D := ↑m * ↑b;
                  have E := ↑n * ε;
                  have H₀ := DPTheory.HG08.H0Param D (↑n) δ;
                  have s := DPTheory.HG08.supportParam m b n E H₀;
                  have M := DPTheory.HG08.protoCountParam m b n E H₀;
                  have u := ↑s * ↑b;
                  have γ₀ := DPTheory.HG08.gamma0Param m b n E H₀;
                  have t := DPTheory.HG08.ermRepeatParam m b n E H₀;
                  have γ_erm := DPTheory.HG08.gammaERMParam m b n E H₀;
                  1 ≤ s ∧
                    s ≤ m ∧
                      10 ^ 48 * H₀ ≤ u ∧
                        s = DPTheory.HG08.supportRaw m b E H₀ ∧
                          1 ≤ M ∧
                            M ≤ n ∧
                              10 ^ 8 * D / u ≤ ↑M ∧
                                ↑M ≤ 2 * 10 ^ (-14) * D / √(u * H₀) ∧
                                  γ₀ / 2 ≤ γ_erm ∧
                                    γ_erm ≤ 1 ∧
                                      t * M ≤ n ∧ (1 < t → γ_erm ≤ γ₀ ∧ ↑t * ε ≤ 10 ^ (-8) * H₀)
```

### `DPTheory.HG08.fingerprinting_rate_eq10_all_regimes` (`theorem`, L16112)

```lean
theorem DPTheory.HG08.fingerprinting_rate_eq10_all_regimes :
∀ {m b n : ℕ} {p ε δ : ℝ},
  2 ≤ p →
    1 ≤ m →
      1 ≤ b →
        10 ^ 48 ≤ ↑m * ↑b →
          10 ^ 8 ≤ n →
            0 < ε →
              ε ≤ 1 →
                0 < δ →
                  δ ≤ 1 / (400 * ↑n) →
                    have D := ↑m * ↑b;
                    have E := ↑n * ε;
                    have Hm := DPTheory.HG08.HMinus D (↑n) δ;
                    have H₀ := DPTheory.HG08.H0Param D (↑n) δ;
                    have s := DPTheory.HG08.supportParam m b n E H₀;
                    have γ₀ := DPTheory.HG08.gamma0Param m b n E H₀;
                    have γ_erm := DPTheory.HG08.gammaERMParam m b n E H₀;
                    10 ^ (-71) * DPTheory.HG08.minimaxPrivRate p (↑m) (↑b) E Hm ≤
                        γ₀ * (↑s / ↑m) ^ (1 / p) ∧
                      10 ^ (-71) * DPTheory.HG08.minimaxPrivRate p (↑m) (↑b) E Hm ≤
                        γ_erm * (↑s / ↑m) ^ (1 / p)
```

### `DPTheory.HG08.linLoss_subgrad` (`theorem`, L16484)

```lean
theorem DPTheory.HG08.linLoss_subgrad :
∀ {d : ℕ} (z x y : Fin d → ℝ),
  DPTheory.HG08.linLoss z x - DPTheory.HG08.linLoss z y ≤ DPTheory.HG08.vecIP (-z) (x - y)
```

### `DPTheory.HG08.linLoss_measurable` (`theorem`, L16494)

```lean
theorem DPTheory.HG08.linLoss_measurable :
∀ {d : ℕ}, Measurable (Function.uncurry DPTheory.HG08.linLoss)
```

### `DPTheory.HG08.unifIcc_isProbability` (`theorem`, L16503)

```lean
theorem DPTheory.HG08.unifIcc_isProbability :
MeasureTheory.IsProbabilityMeasure DPTheory.HG08.unifIcc
```

### `DPTheory.HG08.unifCube_isProbability` (`theorem`, L16515)

```lean
theorem DPTheory.HG08.unifCube_isProbability :
∀ (d : ℕ), MeasureTheory.IsProbabilityMeasure (DPTheory.HG08.unifCube d)
```

### `DPTheory.HG08.integral_unifIcc_eq` (`theorem`, L16518)

```lean
theorem DPTheory.HG08.integral_unifIcc_eq :
∀ {f : ℝ → ℝ},
  Continuous f → ∫ (z : ℝ), f z ∂DPTheory.HG08.unifIcc = ∫ (z : ℝ) in -1..1, 1 / 2 * f z
```

### `DPTheory.HG08.unifIcc_ae_mem` (`theorem`, L16526)

```lean
theorem DPTheory.HG08.unifIcc_ae_mem :
∀ᵐ (z : ℝ) ∂DPTheory.HG08.unifIcc, z ∈ Set.Icc (-1) 1
```

### `DPTheory.HG08.unifCube_ae_mem` (`theorem`, L16532)

```lean
theorem DPTheory.HG08.unifCube_ae_mem :
∀ (d : ℕ), ∀ᵐ (P : Fin d → ℝ) ∂DPTheory.HG08.unifCube d, ∀ (j : Fin d), |P j| ≤ 1
```

### `DPTheory.HG08.integral_unifIcc_sq` (`theorem`, L16540)

```lean
theorem DPTheory.HG08.integral_unifIcc_sq :
∫ (z : ℝ), z ^ 2 ∂DPTheory.HG08.unifIcc = 1 / 3
```

### `DPTheory.HG08.hoeffding_rademacher_mgf` (`theorem`, L16550)

```lean
theorem DPTheory.HG08.hoeffding_rademacher_mgf :
∀ {p t : ℝ},
  |p| ≤ 1 →
    DPTheory.HG08.rademacherWeight p true * Real.exp (t * (1 - p)) +
        DPTheory.HG08.rademacherWeight p false * Real.exp (t * (-1 - p)) ≤
      Real.exp (t ^ 2 / 2)
```

### `DPTheory.HG08.sparseMask_nonempty` (`theorem`, L16664)

```lean
theorem DPTheory.HG08.sparseMask_nonempty :
∀ {d s : ℕ}, s ≤ d → Nonempty (DPTheory.HG08.SparseMask d s)
```

### `DPTheory.HG08.sparseMask_inclusion_count` (`theorem`, L16668)

```lean
theorem DPTheory.HG08.sparseMask_inclusion_count :
∀ {d s : ℕ} (j : Fin d),
  ↑d * ↑{I | j ∈ ↑I}.card = ↑s * ↑(Fintype.card (DPTheory.HG08.SparseMask d s))
```

### `DPTheory.HG08.protoRec_lpNorm_q_le` (`theorem`, L16724)

```lean
theorem DPTheory.HG08.protoRec_lpNorm_q_le :
∀ {d M s : ℕ} {p : ℝ},
  1 < p →
    1 ≤ s →
      ∀ (I : Fin M → DPTheory.HG08.SparseMask d s) (b : Fin M → Fin d → Bool) (l : Fin M),
        DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp p) (DPTheory.HG08.protoRec s p I b l) ≤ 1
```

### `DPTheory.HG08.protoSignWeight_nonneg` (`theorem`, L16744)

```lean
theorem DPTheory.HG08.protoSignWeight_nonneg :
∀ {d : ℕ} {P : Fin d → ℝ},
  (∀ (j : Fin d), |P j| ≤ 1) → ∀ (b : Fin d → Bool), 0 ≤ DPTheory.HG08.protoSignWeight P b
```

### `DPTheory.HG08.sum_protoSignWeight` (`theorem`, L16751)

```lean
theorem DPTheory.HG08.sum_protoSignWeight :
∀ {d : ℕ} (P : Fin d → ℝ), ∑ b, DPTheory.HG08.protoSignWeight P b = 1
```

### `DPTheory.HG08.allProtoSignWeight_nonneg` (`theorem`, L16763)

```lean
theorem DPTheory.HG08.allProtoSignWeight_nonneg :
∀ {d M : ℕ} {P : Fin d → ℝ},
  (∀ (j : Fin d), |P j| ≤ 1) →
    ∀ (b : Fin M → Fin d → Bool), 0 ≤ DPTheory.HG08.allProtoSignWeight P b
```

### `DPTheory.HG08.sum_allProtoSignWeight` (`theorem`, L16768)

```lean
theorem DPTheory.HG08.sum_allProtoSignWeight :
∀ {d M : ℕ} (P : Fin d → ℝ), ∑ b, DPTheory.HG08.allProtoSignWeight P b = 1
```

### `DPTheory.HG08.fpClippedVec_measurable` (`theorem`, L16778)

```lean
theorem DPTheory.HG08.fpClippedVec_measurable :
∀ {d : ℕ} {p : ℝ}, 0 < p → Measurable (DPTheory.HG08.fpClippedVec d p)
```

### `DPTheory.HG08.fpClippedVec_l2_le` (`theorem`, L16792)

```lean
theorem DPTheory.HG08.fpClippedVec_l2_le :
∀ {d : ℕ} {p : ℝ},
  2 ≤ p → ∀ (x : Fin d → ℝ), DPTheory.HG08.lpNorm 2 (DPTheory.HG08.fpClippedVec d p x) ≤ √↑d
```

### `DPTheory.HG08.fpClippedVec_entry_le` (`theorem`, L16798)

```lean
theorem DPTheory.HG08.fpClippedVec_entry_le :
∀ {d : ℕ} {p : ℝ} (x : Fin d → ℝ) (j : Fin d), |DPTheory.HG08.fpClippedVec d p x j| ≤ 1000
```

### `DPTheory.HG08.fpScore_measurable` (`theorem`, L16809)

```lean
theorem DPTheory.HG08.fpScore_measurable :
∀ {d s : ℕ} {p : ℝ},
  0 < p →
    ∀ (P : Fin d → ℝ) (mask : DPTheory.HG08.SparseMask d s),
      Measurable (Function.uncurry (DPTheory.HG08.fpScore p P mask))
```

### `DPTheory.HG08.fpScore_abs_le` (`theorem`, L16821)

```lean
theorem DPTheory.HG08.fpScore_abs_le :
∀ {d s : ℕ} {p : ℝ},
  2 ≤ p →
    ∀ {P : Fin d → ℝ},
      (∀ (j : Fin d), |P j| ≤ 1) →
        ∀ (mask : DPTheory.HG08.SparseMask d s) (b_l : Fin d → Bool) (x : Fin d → ℝ),
          |DPTheory.HG08.fpScore p P mask b_l x| ≤ 2 * ↑d
```

### `DPTheory.HG08.fp_joint_score_transfer_eq13` (`theorem`, L16902)

```lean
theorem DPTheory.HG08.fp_joint_score_transfer_eq13 :
∀ {Z : Type u_1} [inst : DecidableEq Z] {d n s K : ℕ} {p ε δ : ℝ},
  1 ≤ d →
    1 ≤ s →
      2 ≤ p →
        ∀ {M : (Fin n → Z) → MeasureTheory.Measure (Fin d → ℝ)},
          DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
            ∀ {P : Fin d → ℝ},
              (∀ (j : Fin d), |P j| ≤ 1) →
                ∀ (mask : DPTheory.HG08.SparseMask d s) (S₀ : Fin n → Z)
                  (S_of : (Fin d → Bool) → Fin n → Z),
                  (∀ (b_l : Fin d → Bool), DPTheory.HammingDist (S_of b_l) S₀ ≤ K) →
                    have Δ_K := (∑ i ∈ Finset.range K, Real.exp (↑i * ε)) * δ;
                    ∑ b_l,
                        DPTheory.HG08.protoSignWeight P b_l *
                          ∫ (x : Fin d → ℝ), DPTheory.HG08.fpScore p P mask b_l x ∂M (S_of b_l) ≤
                      10000 * √↑s * √(↑K * ε) + 4 * ↑d * Δ_K
```

### `DPTheory.HG08.fp_identity_eq12_unifCube` (`theorem`, L17417)

```lean
theorem DPTheory.HG08.fp_identity_eq12_unifCube :
∀ {d M s : ℕ} (I : Fin M → DPTheory.HG08.SparseMask d s) (V : (Fin M → Fin d → Bool) → Fin d → ℝ),
  (∀ (b b' : Fin M → Fin d → Bool), (∀ (l : Fin M), ∀ j ∈ ↑(I l), b l j = b' l j) → V b = V b') →
    ∑ l,
        ∫ (P : Fin d → ℝ),
          ∑ b,
            DPTheory.HG08.allProtoSignWeight P b *
              ∑ j ∈ ↑(I l),
                V b j * (DPTheory.HG08.signVal (b l j) - P j) ∂DPTheory.HG08.unifCube d =
      2 *
        ∫ (P : Fin d → ℝ),
          ∑ b,
            DPTheory.HG08.allProtoSignWeight P b *
              DPTheory.HG08.vecIP P (V b) ∂DPTheory.HG08.unifCube d
```

### `DPTheory.HG08.empMean_mse_bound` (`theorem`, L17749)

```lean
theorem DPTheory.HG08.empMean_mse_bound :
∀ {d M s : ℕ},
  1 ≤ d →
    1 ≤ s →
      s ≤ d →
        1 ≤ M →
          ∀ {P : Fin d → ℝ},
            (∀ (j : Fin d), |P j| ≤ 1) →
              1 / ↑(Fintype.card (Fin M → DPTheory.HG08.SparseMask d s)) *
                  ∑ I,
                    ∑ b,
                      DPTheory.HG08.allProtoSignWeight P b *
                        DPTheory.HG08.lpNormPow 2 (DPTheory.HG08.empMean I b - P) ≤
                ↑d ^ 2 / (↑s * ↑M)
```

### `DPTheory.HG08.fp_low_excess_to_eq11` (`theorem`, L18022)

```lean
theorem DPTheory.HG08.fp_low_excess_to_eq11 :
∀ {d M s : ℕ} {p γ : ℝ},
  1 ≤ d →
    1 ≤ s →
      s ≤ d →
        1 ≤ M →
          2 ≤ p →
            0 < γ →
              10 ^ 8 * ↑d / ↑s ≤ ↑M →
                ∀
                  (Q :
                    (Fin M → DPTheory.HG08.SparseMask d s) →
                      (Fin M → Fin d → Bool) → MeasureTheory.Measure (Fin d → ℝ))
                  [∀ (I : Fin M → DPTheory.HG08.SparseMask d s) (b : Fin M → Fin d → Bool),
                      MeasureTheory.IsProbabilityMeasure (Q I b)],
                  (∀ (I : Fin M → DPTheory.HG08.SparseMask d s) (b : Fin M → Fin d → Bool),
                      ∀ᵐ (x : Fin d → ℝ) ∂Q I b, DPTheory.HG08.lpNorm p x ≤ 1) →
                    1 / ↑(Fintype.card (Fin M → DPTheory.HG08.SparseMask d s)) *
                          ∑ I,
                            ∫ (P : Fin d → ℝ),
                              ∑ b,
                                DPTheory.HG08.allProtoSignWeight P b *
                                  ∫ (x : Fin d → ℝ),
                                    γ * (↑s / ↑d) ^ (1 / p) * (↑d ^ (1 / p) / ↑d) *
                                      (DPTheory.HG08.vecIP (DPTheory.HG08.empMean I b)
                                          ((1 / ↑d ^ (1 / p)) • P) -
                                        DPTheory.HG08.vecIP (DPTheory.HG08.empMean I b)
                                          x) ∂Q I b ∂DPTheory.HG08.unifCube d ≤
                        1e-3 * γ * (↑s / ↑d) ^ (1 / p) →
                      28e-3 * ↑d <
                        2 *
                          (1 / ↑(Fintype.card (Fin M → DPTheory.HG08.SparseMask d s)) *
                            ∑ I,
                              ∫ (P : Fin d → ℝ),
                                ∑ b,
                                  DPTheory.HG08.allProtoSignWeight P b *
                                    DPTheory.HG08.vecIP P fun j =>
                                      ∫ (x : Fin d → ℝ),
                                        DPTheory.HG08.fpClippedVec d p x
                                          j ∂Q I b ∂DPTheory.HG08.unifCube d)
```

### `DPTheory.HG08.ermDataset_valid` (`theorem`, L18363)

```lean
theorem DPTheory.HG08.ermDataset_valid :
∀ {d M s n t : ℕ} {p : ℝ},
  1 < p →
    1 ≤ s →
      ∀ (I : Fin M → DPTheory.HG08.SparseMask d s) (b : Fin M → Fin d → Bool) (k : Fin n),
        DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp p) (DPTheory.HG08.ermDataset n t p I b k) ≤ 1
```

### `DPTheory.HG08.ermDataset_dep` (`theorem`, L18370)

```lean
theorem DPTheory.HG08.ermDataset_dep :
∀ {d M s n t : ℕ} {p : ℝ} (I : Fin M → DPTheory.HG08.SparseMask d s) {b b' : Fin M → Fin d → Bool},
  (∀ (l : Fin M), ∀ j ∈ ↑(I l), b l j = b' l j) →
    DPTheory.HG08.ermDataset n t p I b = DPTheory.HG08.ermDataset n t p I b'
```

### `DPTheory.HG08.ermDataset_hammingDist_le` (`theorem`, L18381)

```lean
theorem DPTheory.HG08.ermDataset_hammingDist_le :
∀ {d M s n t : ℕ} {p : ℝ},
  1 ≤ n →
    ∀ (I : Fin M → DPTheory.HG08.SparseMask d s) (b : Fin M → Fin d → Bool) (l : Fin M)
      (b_l : Fin d → Bool),
      have S₀ := fun k =>
        if h : ↑k < t * M ∧ 0 < t then
          if ↑k / t = ↑l then 0 else DPTheory.HG08.protoRec s p I b ⟨↑k / t, ⋯⟩
        else 0;
      DPTheory.HammingDist (DPTheory.HG08.ermDataset n t p I (Function.update b l b_l)) S₀ ≤ t
```

### `DPTheory.HG08.ermDataset_empLoss_eq` (`theorem`, L18426)

```lean
theorem DPTheory.HG08.ermDataset_empLoss_eq :
∀ {d M s n t : ℕ} {p : ℝ},
  1 ≤ d →
    1 ≤ s →
      1 ≤ M →
        1 ≤ n →
          1 ≤ t →
            t * M ≤ n →
              1 < p →
                ∀ (I : Fin M → DPTheory.HG08.SparseMask d s) (b : Fin M → Fin d → Bool)
                  (x : Fin d → ℝ),
                  1 / ↑n * ∑ k, DPTheory.HG08.linLoss (DPTheory.HG08.ermDataset n t p I b k) x =
                    -(↑t * ↑M / ↑n * (↑s / ↑d) ^ (1 / p) * (↑d ^ (1 / p) / ↑d) *
                        DPTheory.HG08.vecIP (DPTheory.HG08.empMean I b) x)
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

### `DPTheory.HG08.scoDist_isProb` (`theorem`, L18898)

```lean
theorem DPTheory.HG08.scoDist_isProb :
∀ {d M s : ℕ} {p γ₀ : ℝ},
  1 ≤ M →
    0 ≤ γ₀ →
      γ₀ ≤ 1 →
        ∀ (I : Fin M → DPTheory.HG08.SparseMask d s) (b : Fin M → Fin d → Bool),
          MeasureTheory.IsProbabilityMeasure (DPTheory.HG08.scoDist p γ₀ I b)
```

### `DPTheory.HG08.scoDist_ae_valid` (`theorem`, L18911)

```lean
theorem DPTheory.HG08.scoDist_ae_valid :
∀ {d M s : ℕ} {p γ₀ : ℝ},
  1 < p →
    1 ≤ s →
      ∀ (I : Fin M → DPTheory.HG08.SparseMask d s) (b : Fin M → Fin d → Bool),
        ∀ᵐ (z : Fin d → ℝ) ∂DPTheory.HG08.scoDist p γ₀ I b,
          DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp p) z ≤ 1
```

### `DPTheory.HG08.scoDist_popLoss_eq` (`theorem`, L18933)

```lean
theorem DPTheory.HG08.scoDist_popLoss_eq :
∀ {d M s : ℕ} {p γ₀ : ℝ},
  1 ≤ d →
    1 ≤ s →
      1 ≤ M →
        1 < p →
          0 ≤ γ₀ →
            γ₀ ≤ 1 →
              ∀ (I : Fin M → DPTheory.HG08.SparseMask d s) (b : Fin M → Fin d → Bool)
                (x : Fin d → ℝ),
                ∫ (z : Fin d → ℝ), DPTheory.HG08.linLoss z x ∂DPTheory.HG08.scoDist p γ₀ I b =
                  -(γ₀ * (↑s / ↑d) ^ (1 / p) * (↑d ^ (1 / p) / ↑d) *
                      DPTheory.HG08.vecIP (DPTheory.HG08.empMean I b) x)
```

### `DPTheory.HG08.scoIdxWeight_nonneg` (`theorem`, L18990)

```lean
theorem DPTheory.HG08.scoIdxWeight_nonneg :
∀ {M n : ℕ} {γ₀ : ℝ},
  0 ≤ γ₀ → γ₀ ≤ 1 → ∀ (idx : Fin n → Option (Fin M)), 0 ≤ DPTheory.HG08.scoIdxWeight γ₀ idx
```

### `DPTheory.HG08.sum_scoIdxWeight` (`theorem`, L18998)

```lean
theorem DPTheory.HG08.sum_scoIdxWeight :
∀ {M n : ℕ} {γ₀ : ℝ}, 1 ≤ M → ∑ idx, DPTheory.HG08.scoIdxWeight γ₀ idx = 1
```

### `DPTheory.HG08.scoDist_pi_eq` (`theorem`, L19008)

```lean
theorem DPTheory.HG08.scoDist_pi_eq :
∀ {d M s n : ℕ} {p γ₀ : ℝ},
  1 ≤ M →
    0 ≤ γ₀ →
      γ₀ ≤ 1 →
        ∀ (I : Fin M → DPTheory.HG08.SparseMask d s) (b : Fin M → Fin d → Bool),
          (MeasureTheory.Measure.pi fun x => DPTheory.HG08.scoDist p γ₀ I b) =
            ∑ idx,
              ENNReal.ofReal (DPTheory.HG08.scoIdxWeight γ₀ idx) •
                MeasureTheory.Measure.dirac (DPTheory.HG08.scoMapIdx p I b idx)
```

### `DPTheory.HG08.scoDist_pi_integral_eq` (`theorem`, L19049)

```lean
theorem DPTheory.HG08.scoDist_pi_integral_eq :
∀ {d M s n : ℕ} {p γ₀ : ℝ},
  1 ≤ M →
    0 ≤ γ₀ →
      γ₀ ≤ 1 →
        ∀ (I : Fin M → DPTheory.HG08.SparseMask d s) (b : Fin M → Fin d → Bool)
          (F : (Fin n → Fin d → ℝ) → ℝ),
          (∫ (S : Fin n → Fin d → ℝ),
              F S ∂MeasureTheory.Measure.pi fun x => DPTheory.HG08.scoDist p γ₀ I b) =
            ∑ idx, DPTheory.HG08.scoIdxWeight γ₀ idx * F (DPTheory.HG08.scoMapIdx p I b idx)
```

### `DPTheory.HG08.scoIdx_multiplicity_moments` (`theorem`, L19061)

```lean
theorem DPTheory.HG08.scoIdx_multiplicity_moments :
∀ {M n : ℕ} {γ₀ ε : ℝ},
  1 ≤ M →
    1 ≤ n →
      0 ≤ γ₀ →
        γ₀ ≤ 1 →
          ∀ (l : Fin M),
            have K := fun idx => {k | idx k = some l}.card;
            ∑ idx, DPTheory.HG08.scoIdxWeight γ₀ idx * ↑(K idx) = ↑n * (γ₀ / ↑M) ∧
              ∑ idx, DPTheory.HG08.scoIdxWeight γ₀ idx * (↑(K idx) * Real.exp (↑(K idx) * ε)) =
                ↑n * (γ₀ / ↑M) * Real.exp ε * (1 + γ₀ / ↑M * (Real.exp ε - 1)) ^ (n - 1)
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

### `DPTheory.HG08.lpNorm_stdBasisVec` (`theorem`, L19791)

```lean
theorem DPTheory.HG08.lpNorm_stdBasisVec :
∀ {d : ℕ} {p : ℝ}, 0 < p → ∀ (r : Fin d), DPTheory.HG08.lpNorm p (DPTheory.HG08.stdBasisVec d r) = 1
```

### `DPTheory.HG08.vecIP_stdBasisVec_left` (`theorem`, L19799)

```lean
theorem DPTheory.HG08.vecIP_stdBasisVec_left :
∀ {d : ℕ} (r : Fin d) (x : Fin d → ℝ), DPTheory.HG08.vecIP (DPTheory.HG08.stdBasisVec d r) x = x r
```

### `DPTheory.HG08.small_case_minimaxPrivRate_le` (`theorem`, L19807)

```lean
theorem DPTheory.HG08.small_case_minimaxPrivRate_le :
∀ {d n : ℕ} {p ε δ : ℝ},
  1 ≤ d →
    1 ≤ n →
      2 ≤ p →
        0 < ε →
          ε ≤ 1 →
            0 < δ →
              δ ≤ 1 / (400 * ↑n) →
                ↑d < 10 ^ 48 ∨ n < 10 ^ 8 →
                  DPTheory.HG08.minimaxPrivRate p (↑d) 1 (↑n * ε)
                      (DPTheory.HG08.HMinus (↑d) (↑n) δ) ≤
                    10 ^ 48 * min 1 (1 / (↑n * ε))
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

### `DPTheory.HG08.nonprivate_lecam_sco_lower_bound` (`theorem`, L20319)

```lean
theorem DPTheory.HG08.nonprivate_lecam_sco_lower_bound :
∀ {d n : ℕ} {p : ℝ},
  1 ≤ d →
    1 ≤ n →
      2 ≤ p →
        ∀ (M_alg : (Fin n → Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ)),
          (∀ (S : Fin n → Fin d → ℝ), MeasureTheory.IsProbabilityMeasure (M_alg S)) →
            (∀ (S : Fin n → Fin d → ℝ), ∀ᵐ (x : Fin d → ℝ) ∂M_alg S, DPTheory.HG08.lpNorm p x ≤ 1) →
              ∃ D,
                ∃ (_ : MeasureTheory.IsProbabilityMeasure D),
                  ∃ xStar,
                    (∀ᵐ (z : Fin d → ℝ) ∂D, DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp p) z ≤ 1) ∧
                      DPTheory.HG08.lpNorm p xStar ≤ 1 ∧
                        1 / 20 * DPTheory.HG08.statRate p ↑d ↑n ≤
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

### `DPTheory.HG08.matIP_eq_trace_mul_transpose` (`theorem`, L21074)

```lean
theorem DPTheory.HG08.matIP_eq_trace_mul_transpose :
∀ {m b : ℕ} (A B : Matrix (Fin m) (Fin b) ℝ), DPTheory.HG08.matIP A B = (A * B.transpose).trace
```

### `DPTheory.HG08.matIP_add_left` (`theorem`, L21079)

```lean
theorem DPTheory.HG08.matIP_add_left :
∀ {m b : ℕ} (A₁ A₂ B : Matrix (Fin m) (Fin b) ℝ),
  DPTheory.HG08.matIP (A₁ + A₂) B = DPTheory.HG08.matIP A₁ B + DPTheory.HG08.matIP A₂ B
```

### `DPTheory.HG08.matIP_sub_right` (`theorem`, L21084)

```lean
theorem DPTheory.HG08.matIP_sub_right :
∀ {m b : ℕ} (A B₁ B₂ : Matrix (Fin m) (Fin b) ℝ),
  DPTheory.HG08.matIP A (B₁ - B₂) = DPTheory.HG08.matIP A B₁ - DPTheory.HG08.matIP A B₂
```

### `DPTheory.HG08.matIP_comm` (`theorem`, L21089)

```lean
theorem DPTheory.HG08.matIP_comm :
∀ {m b : ℕ} (A B : Matrix (Fin m) (Fin b) ℝ), DPTheory.HG08.matIP A B = DPTheory.HG08.matIP B A
```

### `DPTheory.HG08.schattenNorm_nonneg` (`theorem`, L21094)

```lean
theorem DPTheory.HG08.schattenNorm_nonneg :
∀ {m b : ℕ} (p : ℝ) (X : Matrix (Fin m) (Fin b) ℝ), 0 ≤ DPTheory.HG08.schattenNorm p X
```

### `DPTheory.HG08.schattenNorm_eq_rpow` (`theorem`, L21098)

```lean
theorem DPTheory.HG08.schattenNorm_eq_rpow :
∀ {m b : ℕ} (p : ℝ) (X : Matrix (Fin m) (Fin b) ℝ),
  DPTheory.HG08.schattenNorm p X = (∑ i, DPTheory.HG08.singularVal X i ^ p) ^ (1 / p)
```

### `DPTheory.HG08.schattenNorm_rpow` (`theorem`, L21104)

```lean
theorem DPTheory.HG08.schattenNorm_rpow :
∀ {m b : ℕ} {p : ℝ},
  0 < p →
    ∀ (X : Matrix (Fin m) (Fin b) ℝ),
      DPTheory.HG08.schattenNorm p X ^ p = ∑ i, DPTheory.HG08.singularVal X i ^ p
```

### `DPTheory.HG08.schattenInfNorm_nonneg` (`theorem`, L21110)

```lean
theorem DPTheory.HG08.schattenInfNorm_nonneg :
∀ {m b : ℕ} (X : Matrix (Fin m) (Fin b) ℝ), 0 ≤ DPTheory.HG08.schattenInfNorm X
```

### `DPTheory.HG08.singularVal_le_schattenInfNorm` (`theorem`, L21114)

```lean
theorem DPTheory.HG08.singularVal_le_schattenInfNorm :
∀ {m b : ℕ} (X : Matrix (Fin m) (Fin b) ℝ) (i : Fin m),
  DPTheory.HG08.singularVal X i ≤ DPTheory.HG08.schattenInfNorm X
```

### `DPTheory.HG08.sparseRows_singularVal_card_le` (`theorem`, L21119)

```lean
theorem DPTheory.HG08.sparseRows_singularVal_card_le :
∀ {m b s : ℕ} (X : Matrix (Fin m) (Fin b) ℝ) (I : Finset (Fin m)),
  I.card ≤ s →
    (∀ i ∉ I, ∀ (j : Fin b), X i j = 0) → {i | DPTheory.HG08.singularVal X i ≠ 0}.card ≤ s
```

### `DPTheory.HG08.sparseRows_schattenNorm_q_le` (`theorem`, L21250)

```lean
theorem DPTheory.HG08.sparseRows_schattenNorm_q_le :
∀ {m b s : ℕ} {q : ℝ},
  0 < q →
    q ≤ 2 →
      ∀ (X : Matrix (Fin m) (Fin b) ℝ) (I : Finset (Fin m)),
        I.card ≤ s →
          (∀ i ∉ I, ∀ (j : Fin b), X i j = 0) →
            (∀ (i : Fin m) (j : Fin b), |X i j| ≤ 1) →
              DPTheory.HG08.schattenNorm q X ≤ ↑s ^ (1 / q) * ↑b ^ (1 / 2)
```

### `DPTheory.HG08.hermitian_eigenvalues_multiset_eq_of_conj_diagonal` (`theorem`, L21306)

```lean
theorem DPTheory.HG08.hermitian_eigenvalues_multiset_eq_of_conj_diagonal :
∀ {m : ℕ} {A U : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian),
  U.transpose * U = 1 →
    ∀ (d : Fin m → ℝ),
      A = U * Matrix.diagonal d * U.transpose →
        Multiset.map hA.eigenvalues Finset.univ.val = Multiset.map d Finset.univ.val
```

### `DPTheory.HG08.singularVal_multiset_eq_of_gram_conj` (`theorem`, L21348)

```lean
theorem DPTheory.HG08.singularVal_multiset_eq_of_gram_conj :
∀ {m b : ℕ} {Y : Matrix (Fin m) (Fin b) ℝ} {U : Matrix (Fin m) (Fin m) ℝ},
  U.transpose * U = 1 →
    ∀ {σ : Fin m → ℝ},
      (∀ (i : Fin m), 0 ≤ σ i) →
        DPTheory.HG08.gramMatrix Y = (U * Matrix.diagonal fun i => σ i ^ 2) * U.transpose →
          Multiset.map (DPTheory.HG08.singularVal Y) Finset.univ.val =
            Multiset.map σ Finset.univ.val
```

### `DPTheory.HG08.sum_singularVal_eq_of_gram_conj` (`theorem`, L21363)

```lean
theorem DPTheory.HG08.sum_singularVal_eq_of_gram_conj :
∀ {m b : ℕ} {Y : Matrix (Fin m) (Fin b) ℝ} {U : Matrix (Fin m) (Fin m) ℝ},
  U.transpose * U = 1 →
    ∀ {σ : Fin m → ℝ},
      (∀ (i : Fin m), 0 ≤ σ i) →
        DPTheory.HG08.gramMatrix Y = (U * Matrix.diagonal fun i => σ i ^ 2) * U.transpose →
          ∀ (f : ℝ → ℝ), ∑ i, f (DPTheory.HG08.singularVal Y i) = ∑ i, f (σ i)
```

### `DPTheory.HG08.schattenInfNorm_le_of_gram_conj` (`theorem`, L21375)

```lean
theorem DPTheory.HG08.schattenInfNorm_le_of_gram_conj :
∀ {m b : ℕ} {Y : Matrix (Fin m) (Fin b) ℝ} {U : Matrix (Fin m) (Fin m) ℝ},
  U.transpose * U = 1 →
    ∀ {σ : Fin m → ℝ},
      (∀ (i : Fin m), 0 ≤ σ i) →
        DPTheory.HG08.gramMatrix Y = (U * Matrix.diagonal fun i => σ i ^ 2) * U.transpose →
          ∀ {M : ℝ}, 0 ≤ M → (∀ (i : Fin m), σ i ≤ M) → DPTheory.HG08.schattenInfNorm Y ≤ M
```

### `DPTheory.HG08.schattenNorm_one_sub_spectralClip_le` (`theorem`, L21393)

```lean
theorem DPTheory.HG08.schattenNorm_one_sub_spectralClip_le :
∀ {m b : ℕ} {q t : ℝ},
  1 < q →
    0 < t →
      ∀ (G : Matrix (Fin m) (Fin b) ℝ),
        DPTheory.HG08.schattenNorm q G ≤ 1 →
          DPTheory.HG08.schattenNorm 1 (G - DPTheory.HG08.spectralClip t G) =
              ∑ i, max 0 (DPTheory.HG08.singularVal G i - t) ∧
            DPTheory.HG08.schattenNorm 1 (G - DPTheory.HG08.spectralClip t G) ≤ t ^ (1 - q)
```

### `DPTheory.HG08.matrixSpectralLift_perBlock_schatten_bounds` (`theorem`, L21464)

```lean
theorem DPTheory.HG08.matrixSpectralLift_perBlock_schatten_bounds :
∀ {m b : ℕ} {h p : ℝ},
  1 ≤ h →
    h ≤ ↑m →
      2 ≤ p →
        ∀ {X : Matrix (Fin m) (Fin b) ℝ},
          DPTheory.HG08.schattenNorm p X ≤ 1 →
            ∀ (i : Fin (DPTheory.HG08.numBlockSteps h (↑m) p + 1)),
              DPTheory.HG08.schattenNorm (DPTheory.HG08.auxR p)
                    (DPTheory.HG08.matrixSpectralLift h p X i) ≤
                  DPTheory.HG08.blockRadius h (↑m) p ↑i ∧
                (0 < ↑i →
                  DPTheory.HG08.schattenInfNorm (DPTheory.HG08.matrixSpectralLift h p X i) ≤
                    2 * DPTheory.HG08.blockThresh h (↑m) p ↑i ^ (-(1 / p)))
```

### `DPTheory.HG08.matrixThinSVD_V_mul_transpose` (`theorem`, L21662)

```lean
theorem DPTheory.HG08.matrixThinSVD_V_mul_transpose :
∀ {m b : ℕ} (X : Matrix (Fin m) (Fin b) ℝ),
  DPTheory.HG08.matrixThinSVD_V X * (DPTheory.HG08.matrixThinSVD_V X).transpose =
    Matrix.diagonal fun i => if DPTheory.HG08.singularVal X i = 0 then 0 else 1
```

### `DPTheory.HG08.matrix_thinSVD_eq` (`theorem`, L21690)

```lean
theorem DPTheory.HG08.matrix_thinSVD_eq :
∀ {m b : ℕ} (X : Matrix (Fin m) (Fin b) ℝ),
  X =
    DPTheory.HG08.gramEigenvectorMat X * Matrix.diagonal (DPTheory.HG08.singularVal X) *
      DPTheory.HG08.matrixThinSVD_V X
```

### `DPTheory.HG08.abs_matIP_le_doublySubstochastic` (`theorem`, L21732)

```lean
theorem DPTheory.HG08.abs_matIP_le_doublySubstochastic :
∀ {m b : ℕ} (A B : Matrix (Fin m) (Fin b) ℝ),
  ∃ M,
    (∀ (i k : Fin m), 0 ≤ M i k) ∧
      (∀ (i : Fin m), ∑ k, M i k ≤ 1) ∧
        (∀ (k : Fin m), ∑ i, M i k ≤ 1) ∧
          |DPTheory.HG08.matIP A B| ≤
            ∑ i, ∑ k, M i k * (DPTheory.HG08.singularVal A i * DPTheory.HG08.singularVal B k)
```

### `DPTheory.HG08.abs_matIP_le_schattenNorm_mul` (`theorem`, L21879)

```lean
theorem DPTheory.HG08.abs_matIP_le_schattenNorm_mul :
∀ {m b : ℕ} {p : ℝ},
  1 < p →
    ∀ (A B : Matrix (Fin m) (Fin b) ℝ),
      |DPTheory.HG08.matIP A B| ≤
        DPTheory.HG08.schattenNorm p A * DPTheory.HG08.schattenNorm (DPTheory.HG08.dualExp p) B
```

### `DPTheory.HG08.abs_matIP_le_nuclear_mul_op` (`theorem`, L21959)

```lean
theorem DPTheory.HG08.abs_matIP_le_nuclear_mul_op :
∀ {m b : ℕ} (A B : Matrix (Fin m) (Fin b) ℝ),
  |DPTheory.HG08.matIP A B| ≤ DPTheory.HG08.schattenNorm 1 A * DPTheory.HG08.schattenInfNorm B
```

### `DPTheory.HG08.schattenNorm_add_le` (`theorem`, L21983)

```lean
theorem DPTheory.HG08.schattenNorm_add_le :
∀ {m b : ℕ} {p : ℝ},
  1 ≤ p →
    ∀ (A B : Matrix (Fin m) (Fin b) ℝ),
      DPTheory.HG08.schattenNorm p (A + B) ≤
        DPTheory.HG08.schattenNorm p A + DPTheory.HG08.schattenNorm p B
```

### `DPTheory.HG08.schattenNorm_smul` (`theorem`, L22088)

```lean
theorem DPTheory.HG08.schattenNorm_smul :
∀ {m b : ℕ} {p : ℝ},
  0 < p →
    ∀ (c : ℝ) (X : Matrix (Fin m) (Fin b) ℝ),
      DPTheory.HG08.schattenNorm p (c • X) = |c| * DPTheory.HG08.schattenNorm p X
```

### `DPTheory.HG08.schattenInfNorm_smul` (`theorem`, L22110)

```lean
theorem DPTheory.HG08.schattenInfNorm_smul :
∀ {m b : ℕ} (c : ℝ) (X : Matrix (Fin m) (Fin b) ℝ),
  DPTheory.HG08.schattenInfNorm (c • X) = |c| * DPTheory.HG08.schattenInfNorm X
```

### `DPTheory.HG08.schattenInfNorm_add_le` (`theorem`, L22144)

```lean
theorem DPTheory.HG08.schattenInfNorm_add_le :
∀ {m b : ℕ} (A B : Matrix (Fin m) (Fin b) ℝ),
  DPTheory.HG08.schattenInfNorm (A + B) ≤
    DPTheory.HG08.schattenInfNorm A + DPTheory.HG08.schattenInfNorm B
```

### `DPTheory.HG08.matrixLiftedFeasibleSet_convex` (`theorem`, L22246)

```lean
theorem DPTheory.HG08.matrixLiftedFeasibleSet_convex :
∀ {m b : ℕ} {h p : ℝ}, 2 ≤ p → Convex ℝ (DPTheory.HG08.MatrixLiftedFeasibleSet m b h p)
```

### `DPTheory.HG08.matrixSpectralLift_mem_feasibleSet` (`theorem`, L22293)

```lean
theorem DPTheory.HG08.matrixSpectralLift_mem_feasibleSet :
∀ {m b : ℕ} {h p : ℝ},
  1 ≤ h →
    h ≤ ↑m →
      2 ≤ p →
        ∀ {X : Matrix (Fin m) (Fin b) ℝ},
          DPTheory.HG08.schattenNorm p X ≤ 1 →
            ∑ i, DPTheory.HG08.matrixSpectralLift h p X i = X ∧
              DPTheory.HG08.matrixSpectralLift h p X ∈ DPTheory.HG08.MatrixLiftedFeasibleSet m b h p
```

### `DPTheory.HG08.matrix_clipping_bias_eq4` (`theorem`, L22317)

```lean
theorem DPTheory.HG08.matrix_clipping_bias_eq4 :
∀ {m b : ℕ} {h p : ℝ},
  0 < h →
    h ≤ ↑m →
      2 ≤ p →
        ∀ (j : ℕ) {X Y : Fin (DPTheory.HG08.numBlockSteps h (↑m) p + 1) → Matrix (Fin m) (Fin b) ℝ},
          X ∈ DPTheory.HG08.MatrixLiftedFeasibleSet m b h p →
            Y ∈ DPTheory.HG08.MatrixLiftedFeasibleSet m b h p →
              ∀ {G : Matrix (Fin m) (Fin b) ℝ},
                DPTheory.HG08.schattenNorm (DPTheory.HG08.dualExp p) G ≤ 1 →
                  ∑ i,
                      DPTheory.HG08.matIP
                        (G -
                          DPTheory.HG08.spectralClip (DPTheory.HG08.blockClipThresh h (↑m) p j ↑i)
                            G)
                        (X i - Y i) ≤
                    32 * (↑m / h ^ 2) ^ (1 / p) * 2 ^ (-2 * ↑j / p)
```

### `DPTheory.HG08.frobNormSq_matrixBatchClippedGrad_sub_le` (`theorem`, L22479)

```lean
theorem DPTheory.HG08.frobNormSq_matrixBatchClippedGrad_sub_le :
∀ {Z : Type u_1} [inst : DecidableEq Z] {m b N : ℕ} {h p : ℝ},
  0 < h →
    0 < ↑m →
      2 ≤ p →
        1 ≤ N →
          ∀ (j i : ℕ) (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ),
            (∀ (z : Z) (X : Matrix (Fin m) (Fin b) ℝ),
                DPTheory.HG08.schattenNorm (DPTheory.HG08.dualExp p) (subgrad z X) ≤ 1) →
              ∀ {S S' : Fin N → Z},
                DPTheory.HammingAdj S S' →
                  ∀ (X : Matrix (Fin m) (Fin b) ℝ),
                    DPTheory.HG08.frobNormSq
                        (DPTheory.HG08.matrixBatchClippedGrad h p j i subgrad S X -
                          DPTheory.HG08.matrixBatchClippedGrad h p j i subgrad S' X) ≤
                      4 *
                          DPTheory.HG08.blockClipThresh h (↑m) p j i ^
                            (2 - DPTheory.HG08.dualExp p) /
                        ↑N ^ 2
```

### `DPTheory.HG08.matrixBlockFTRLStepKernel_isMarkov` (`theorem`, L22566)

```lean
theorem DPTheory.HG08.matrixBlockFTRLStepKernel_isMarkov :
∀ {Z : Type u_1} {m b N : ℕ} (h p ε H : ℝ) (T j : ℕ)
  (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ)
  (queryRule :
    (k : ℕ) → (Fin k → Fin (DPTheory.HG08.flatMatBlockDim m b h p) → ℝ) → Matrix (Fin m) (Fin b) ℝ)
  (hmeas :
    ∀ (S : Fin N → Z) (k : ℕ),
      Measurable fun hist idx =>
        have irc := (DPTheory.HG08.flatMatBlockEquiv m b h p).symm idx;
        DPTheory.HG08.matrixBatchClippedGrad h p j (↑irc.1) subgrad S (queryRule k hist) irc.2.1
          irc.2.2)
  (k : ℕ) (S : Fin N → Z),
  ProbabilityTheory.IsMarkovKernel
    (DPTheory.HG08.matrixBlockFTRLStepKernel h p ε H T j subgrad queryRule hmeas k S)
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

### `DPTheory.HG08.matrix_rate_breakpoints_all` (`theorem`, L22826)

```lean
theorem DPTheory.HG08.matrix_rate_breakpoints_all :
∀ {p m b E H : ℝ},
  2 ≤ p →
    1 ≤ m →
      1 ≤ b →
        0 < E →
          1 ≤ H →
            H ≤ m * b →
              have D := m * b;
              have q := DPTheory.HG08.dualExp p;
              (E ≤ √(D * H) → DPTheory.HG08.minimaxPrivRate p m b E H = 1) ∧
                (√(D * H) ≤ E →
                    E ≤ m * √(b * H) →
                      E ≤ D → DPTheory.HG08.minimaxPrivRate p m b E H = (D * H / E ^ 2) ^ (1 / p)) ∧
                  (H ≤ b →
                      m * √(b * H) ≤ E →
                        DPTheory.HG08.minimaxPrivRate p m b E H = m ^ (1 / q) * √(b * H) / E) ∧
                    (b ≤ H →
                        D ≤ E →
                          DPTheory.HG08.minimaxPrivRate p m b E H = D ^ (1 / q) * H ^ (1 / p) / E) ∧
                      (H = D → DPTheory.HG08.minimaxPrivRate p m b E H = min 1 (D / E))
```

### `DPTheory.HG08.volume_midpoint_compact_1d` (`theorem`, L23463)

```lean
theorem DPTheory.HG08.volume_midpoint_compact_1d :
∀ {K L : Set ℝ},
  IsCompact K →
    IsCompact L →
      K.Nonempty →
        L.Nonempty →
          ENNReal.ofReal (1 / 2) * MeasureTheory.volume K +
              ENNReal.ofReal (1 / 2) * MeasureTheory.volume L ≤
            MeasureTheory.volume {z | ∃ x ∈ K, ∃ y ∈ L, z = (x + y) / 2}
```

### `DPTheory.HG08.volume_midpoint_measurable_1d` (`theorem`, L23513)

```lean
theorem DPTheory.HG08.volume_midpoint_measurable_1d :
∀ {A B C : Set ℝ},
  MeasurableSet A →
    MeasurableSet B →
      A.Nonempty →
        B.Nonempty →
          MeasureTheory.volume A ≠ ⊤ →
            MeasureTheory.volume B ≠ ⊤ →
              (∀ x ∈ A, ∀ y ∈ B, (x + y) / 2 ∈ C) →
                ENNReal.ofReal (1 / 2) * MeasureTheory.volume A +
                    ENNReal.ofReal (1 / 2) * MeasureTheory.volume B ≤
                  MeasureTheory.volume C
```

### `DPTheory.HG08.prekopa_leindler_1d` (`theorem`, L23562)

```lean
theorem DPTheory.HG08.prekopa_leindler_1d :
∀ {R Mf Mg : ℝ},
  0 ≤ R →
    ∀ {f g h : ℝ → ℝ},
      Measurable f →
        Measurable g →
          Measurable h →
            (∀ (x : ℝ), 0 ≤ f x) →
              (∀ (y : ℝ), 0 ≤ g y) →
                (∀ (z : ℝ), 0 ≤ h z) →
                  (∀ (x : ℝ), f x ≤ Mf) →
                    (∀ (y : ℝ), g y ≤ Mg) →
                      (∀ x ∉ Set.Icc (-R) R, f x = 0) →
                        (∀ y ∉ Set.Icc (-R) R, g y = 0) →
                          (∀ (x y : ℝ), √(f x * g y) ≤ h ((x + y) / 2)) →
                            ENNReal.ofReal √((∫ (x : ℝ), f x) * ∫ (y : ℝ), g y) ≤
                              ∫⁻ (z : ℝ), ENNReal.ofReal (h z)
```

### `DPTheory.HG08.prekopa_leindler_pi` (`theorem`, L23746)

```lean
theorem DPTheory.HG08.prekopa_leindler_pi :
∀ (d : ℕ) {R Mf Mg : ℝ},
  0 ≤ R →
    ∀ {f g h : (Fin d → ℝ) → ℝ},
      Measurable f →
        Measurable g →
          Measurable h →
            (∀ (x : Fin d → ℝ), 0 ≤ f x) →
              (∀ (y : Fin d → ℝ), 0 ≤ g y) →
                (∀ (z : Fin d → ℝ), 0 ≤ h z) →
                  (∀ (x : Fin d → ℝ), f x ≤ Mf) →
                    (∀ (y : Fin d → ℝ), g y ≤ Mg) →
                      (∀ (x : Fin d → ℝ), (∃ i, x i ∉ Set.Icc (-R) R) → f x = 0) →
                        (∀ (y : Fin d → ℝ), (∃ i, y i ∉ Set.Icc (-R) R) → g y = 0) →
                          (∀ (x y : Fin d → ℝ), √(f x * g y) ≤ h ((1 / 2) • (x + y))) →
                            ENNReal.ofReal √((∫ (x : Fin d → ℝ), f x) * ∫ (y : Fin d → ℝ), g y) ≤
                              ∫⁻ (z : Fin d → ℝ), ENNReal.ofReal (h z)
```

### `DPTheory.HG08.subWeibullGibbsEq8_of_midpoint_deficit` (`theorem`, L23987)

```lean
theorem DPTheory.HG08.subWeibullGibbsEq8_of_midpoint_deficit :
∀ {d : ℕ} {p k s κ : ℝ},
  1 ≤ d →
    1 < p →
      1 < s →
        s ≤ p →
          0 < k →
            0 < κ →
              ∀ {V : (Fin d → ℝ) → ℝ},
                Measurable V →
                  ∀ {BV : ℝ},
                    (∀ (x : Fin d → ℝ), |V x| ≤ BV) →
                      (∀ (x y : Fin d → ℝ),
                          DPTheory.HG08.lpNorm p x ≤ 1 →
                            DPTheory.HG08.lpNorm p y ≤ 1 →
                              k * V ((1 / 2) • (x + y)) ≤
                                (k * V x + k * V y) / 2 - κ * DPTheory.HG08.lpNorm s (x - y) ^ s) →
                        DPTheory.HG08.SubWeibullGibbsEq8 p k s κ V
```

### `DPTheory.HG08.lpNormPow_midpoint_deficit` (`theorem`, L24238)

```lean
theorem DPTheory.HG08.lpNormPow_midpoint_deficit :
∀ {d : ℕ} {s : ℝ},
  2 ≤ s →
    ∀ (x y : Fin d → ℝ),
      DPTheory.HG08.lpNormPow s ((1 / 2) • (x + y)) ≤
        (DPTheory.HG08.lpNormPow s x + DPTheory.HG08.lpNormPow s y) / 2 -
          1 / 2 ^ s * DPTheory.HG08.lpNorm s (x - y) ^ s
```

### `DPTheory.HG08.lpNormPow_midpoint_le` (`theorem`, L24250)

```lean
theorem DPTheory.HG08.lpNormPow_midpoint_le :
∀ {d : ℕ} {q : ℝ},
  1 ≤ q →
    ∀ (x y : Fin d → ℝ),
      DPTheory.HG08.lpNormPow q ((1 / 2) • (x + y)) ≤
        (DPTheory.HG08.lpNormPow q x + DPTheory.HG08.lpNormPow q y) / 2
```

### `DPTheory.HG08.gibbsLinearBranch_erm_and_sco` (`theorem`, L24266)

```lean
theorem DPTheory.HG08.gibbsLinearBranch_erm_and_sco :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] [inst_1 : DecidableEq Z] {d n : ℕ} {p s l ε δ : ℝ},
  1 ≤ d →
    1 ≤ n →
      2 ≤ p →
        2 ≤ s →
          s ≤ p →
            2 ≤ l →
              l ≤ p →
                0 < ε →
                  ε ≤ 1 →
                    0 < δ →
                      1 ≤ Real.log (1 / δ) →
                        ∀ (loss : Z → (Fin d → ℝ) → ℝ),
                          Measurable (Function.uncurry loss) →
                            (∀ (z : Z) (x y : Fin d → ℝ),
                                DPTheory.HG08.lpNorm p x ≤ 1 →
                                  DPTheory.HG08.lpNorm p y ≤ 1 →
                                    |loss z x - loss z y| ≤ DPTheory.HG08.lpNorm p (x - y)) →
                              (∀ (z : Z), ConvexOn ℝ (DPTheory.HG08.lpUnitBall d p) (loss z)) →
                                (∀ (z : Z), loss z 0 = 0) →
                                  ∀ (useSCO : Bool),
                                    have H := Real.log (1 / δ);
                                    have Rs := ↑d ^ (1 / s - 1 / p);
                                    have Rl := ↑d ^ (1 / l - 1 / p);
                                    have Bs := ↑d ^ (1 - 1 / s) * H ^ (1 / s) * Rs / (↑n * ε);
                                    have Nreg := if useSCO = true then Rl * ↑n ^ (-(1 / l)) else 0;
                                    have k := ↑d / (1000 * Bs);
                                    have V := DPTheory.HG08.gibbsLinearPotential p s l Bs Nreg loss;
                                    have M := fun S =>
                                      DPTheory.HG08.gibbsMeasure (DPTheory.HG08.lpBallMeasure d p) k
                                        (V S);
                                    DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ ∧
                                      (∀ (S : Fin n → Z),
                                          ∀ᵐ (x : Fin d → ℝ) ∂M S, DPTheory.HG08.lpNorm p x ≤ 1) ∧
                                        (∀ (S : Fin n → Z) (xstar : Fin d → ℝ),
                                            DPTheory.HG08.lpNorm p xstar ≤ 1 →
                                              MeasureTheory.Integrable
                                                  (fun x =>
                                                    (∑ i, loss (S i) x) / ↑n -
                                                      (∑ i, loss (S i) xstar) / ↑n)
                                                  (M S) ∧
                                                ∫ (x : Fin d → ℝ),
                                                    (∑ i, loss (S i) x) / ↑n -
                                                      (∑ i, loss (S i) xstar) / ↑n ∂M S ≤
                                                  1001 * Bs + Nreg) ∧
                                          (useSCO = true →
                                            ∀ (D : MeasureTheory.Measure Z)
                                              [MeasureTheory.IsProbabilityMeasure D]
                                              (xstar : Fin d → ℝ),
                                              DPTheory.HG08.lpNorm p xstar ≤ 1 →
                                                have Pn := MeasureTheory.Measure.pi fun x => D;
                                                ∫ (S : Fin n → Z),
                                                    ∫ (z : Z), ∫ (x : Fin d → ℝ), loss z x ∂M S ∂D -
                                                      ∫ (z : Z), loss z xstar ∂D ∂Pn ≤
                                                  1001 * Bs + 5 * (Rl * ↑n ^ (-(1 / l))))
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

### `DPTheory.HG08.lip_and_convex_of_subgrad` (`theorem`, L24844)

```lean
theorem DPTheory.HG08.lip_and_convex_of_subgrad :
∀ {Z : Type u_1} {d : ℕ} {p : ℝ},
  1 < p →
    ∀ (loss : Z → (Fin d → ℝ) → ℝ) (subgrad : Z → (Fin d → ℝ) → Fin d → ℝ),
      (∀ (z : Z) (x : Fin d → ℝ),
          DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp p) (subgrad z x) ≤ 1) →
        (∀ (z : Z) (x y : Fin d → ℝ),
            DPTheory.HG08.lpNorm p x ≤ 1 →
              DPTheory.HG08.lpNorm p y ≤ 1 →
                loss z x - loss z y ≤ DPTheory.HG08.vecIP (subgrad z x) (x - y)) →
          (∀ (z : Z) (x y : Fin d → ℝ),
              DPTheory.HG08.lpNorm p x ≤ 1 →
                DPTheory.HG08.lpNorm p y ≤ 1 →
                  |loss z x - loss z y| ≤ DPTheory.HG08.lpNorm p (x - y)) ∧
            ∀ (z : Z), ConvexOn ℝ (DPTheory.HG08.lpUnitBall d p) (loss z)
```

### `DPTheory.HG08.statRate_eq_Rl_pow` (`theorem`, L24896)

```lean
theorem DPTheory.HG08.statRate_eq_Rl_pow :
∀ {d n : ℕ} {p : ℝ},
  1 ≤ d →
    1 ≤ n →
      2 ≤ p →
        have l := if d ≤ n then 2 else p;
        DPTheory.HG08.statRate p ↑d ↑n = ↑d ^ (1 / l - 1 / p) * ↑n ^ (-(1 / l))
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

### `DPTheory.HG08.instBorelSpaceMatrix` (`theorem`, L25777)

```lean
theorem DPTheory.HG08.instBorelSpaceMatrix :
∀ {m b : ℕ}, BorelSpace (Matrix (Fin m) (Fin b) ℝ)
```

### `DPTheory.HG08.instSecondCountableTopologyMatrix` (`theorem`, L25781)

```lean
theorem DPTheory.HG08.instSecondCountableTopologyMatrix :
∀ {m b : ℕ}, SecondCountableTopology (Matrix (Fin m) (Fin b) ℝ)
```

### `DPTheory.HG08.instMeasurableSingletonClassMatrix` (`theorem`, L25785)

```lean
theorem DPTheory.HG08.instMeasurableSingletonClassMatrix :
∀ {m b : ℕ}, MeasurableSingletonClass (Matrix (Fin m) (Fin b) ℝ)
```

### `DPTheory.HG08.pi_map_coord_eq` (`theorem`, L25789)

```lean
theorem DPTheory.HG08.pi_map_coord_eq :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace α] [inst_1 : MeasurableSpace β] {n : ℕ}
  (μ : MeasureTheory.Measure α) [MeasureTheory.IsProbabilityMeasure μ] {f : α → β},
  Measurable f →
    (MeasureTheory.Measure.pi fun x => MeasureTheory.Measure.map f μ) =
      MeasureTheory.Measure.map (fun x i => f (x i)) (MeasureTheory.Measure.pi fun x => μ)
```

### `DPTheory.HG08.vecToMat_matToVec` (`theorem`, L25814)

```lean
theorem DPTheory.HG08.vecToMat_matToVec :
∀ {m b : ℕ} (X : Matrix (Fin m) (Fin b) ℝ), DPTheory.HG08.vecToMat (DPTheory.HG08.matToVec X) = X
```

### `DPTheory.HG08.matToVec_vecToMat` (`theorem`, L25817)

```lean
theorem DPTheory.HG08.matToVec_vecToMat :
∀ {m b : ℕ} (v : Fin (m * b) → ℝ), DPTheory.HG08.matToVec (DPTheory.HG08.vecToMat v) = v
```

### `DPTheory.HG08.matToVec_add` (`theorem`, L25820)

```lean
theorem DPTheory.HG08.matToVec_add :
∀ {m b : ℕ} (A B : Matrix (Fin m) (Fin b) ℝ),
  DPTheory.HG08.matToVec (A + B) = DPTheory.HG08.matToVec A + DPTheory.HG08.matToVec B
```

### `DPTheory.HG08.matToVec_sub` (`theorem`, L25824)

```lean
theorem DPTheory.HG08.matToVec_sub :
∀ {m b : ℕ} (A B : Matrix (Fin m) (Fin b) ℝ),
  DPTheory.HG08.matToVec (A - B) = DPTheory.HG08.matToVec A - DPTheory.HG08.matToVec B
```

### `DPTheory.HG08.matToVec_smul` (`theorem`, L25828)

```lean
theorem DPTheory.HG08.matToVec_smul :
∀ {m b : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin b) ℝ),
  DPTheory.HG08.matToVec (c • A) = c • DPTheory.HG08.matToVec A
```

### `DPTheory.HG08.matToVec_zero` (`theorem`, L25832)

```lean
theorem DPTheory.HG08.matToVec_zero :
∀ {m b : ℕ}, DPTheory.HG08.matToVec 0 = 0
```

### `DPTheory.HG08.vecToMat_zero` (`theorem`, L25835)

```lean
theorem DPTheory.HG08.vecToMat_zero :
∀ {m b : ℕ}, DPTheory.HG08.vecToMat 0 = 0
```

### `DPTheory.HG08.vecToMat_add` (`theorem`, L25838)

```lean
theorem DPTheory.HG08.vecToMat_add :
∀ {m b : ℕ} (u v : Fin (m * b) → ℝ),
  DPTheory.HG08.vecToMat (u + v) = DPTheory.HG08.vecToMat u + DPTheory.HG08.vecToMat v
```

### `DPTheory.HG08.vecToMat_sub` (`theorem`, L25842)

```lean
theorem DPTheory.HG08.vecToMat_sub :
∀ {m b : ℕ} (u v : Fin (m * b) → ℝ),
  DPTheory.HG08.vecToMat (u - v) = DPTheory.HG08.vecToMat u - DPTheory.HG08.vecToMat v
```

### `DPTheory.HG08.vecToMat_smul` (`theorem`, L25846)

```lean
theorem DPTheory.HG08.vecToMat_smul :
∀ {m b : ℕ} (c : ℝ) (v : Fin (m * b) → ℝ),
  DPTheory.HG08.vecToMat (c • v) = c • DPTheory.HG08.vecToMat v
```

### `DPTheory.HG08.matIP_eq_vecIP` (`theorem`, L25850)

```lean
theorem DPTheory.HG08.matIP_eq_vecIP :
∀ {m b : ℕ} (A B : Matrix (Fin m) (Fin b) ℝ),
  DPTheory.HG08.matIP A B =
    DPTheory.HG08.vecIP (DPTheory.HG08.matToVec A) (DPTheory.HG08.matToVec B)
```

### `DPTheory.HG08.frobNormSq_eq_lpNormPow_two` (`theorem`, L25856)

```lean
theorem DPTheory.HG08.frobNormSq_eq_lpNormPow_two :
∀ {m b : ℕ} (A : Matrix (Fin m) (Fin b) ℝ),
  DPTheory.HG08.frobNormSq A = DPTheory.HG08.lpNormPow 2 (DPTheory.HG08.matToVec A)
```

### `DPTheory.HG08.schattenNorm_two_eq_sqrt_frob` (`theorem`, L25863)

```lean
theorem DPTheory.HG08.schattenNorm_two_eq_sqrt_frob :
∀ {m b : ℕ} (A : Matrix (Fin m) (Fin b) ℝ),
  DPTheory.HG08.schattenNorm 2 A = √(DPTheory.HG08.frobNormSq A)
```

### `DPTheory.HG08.continuous_matToVec` (`theorem`, L25871)

```lean
theorem DPTheory.HG08.continuous_matToVec :
∀ {m b : ℕ}, Continuous DPTheory.HG08.matToVec
```

### `DPTheory.HG08.continuous_vecToMat` (`theorem`, L25876)

```lean
theorem DPTheory.HG08.continuous_vecToMat :
∀ {m b : ℕ}, Continuous DPTheory.HG08.vecToMat
```

### `DPTheory.HG08.continuous_frobNormSq` (`theorem`, L25881)

```lean
theorem DPTheory.HG08.continuous_frobNormSq :
∀ {m b : ℕ}, Continuous DPTheory.HG08.frobNormSq
```

### `DPTheory.HG08.schattenNorm_le_const_mul_sqrt_frob` (`theorem`, L25886)

```lean
theorem DPTheory.HG08.schattenNorm_le_const_mul_sqrt_frob :
∀ {m b : ℕ} {p : ℝ},
  1 ≤ p →
    ∀ (A : Matrix (Fin m) (Fin b) ℝ),
      DPTheory.HG08.schattenNorm p A ≤ max 1 (↑m ^ (1 / p - 1 / 2)) * √(DPTheory.HG08.frobNormSq A)
```

### `DPTheory.HG08.schattenInfNorm_le_sqrt_frob` (`theorem`, L25902)

```lean
theorem DPTheory.HG08.schattenInfNorm_le_sqrt_frob :
∀ {m b : ℕ} (A : Matrix (Fin m) (Fin b) ℝ),
  DPTheory.HG08.schattenInfNorm A ≤ √(DPTheory.HG08.frobNormSq A)
```

### `DPTheory.HG08.schattenNorm_zero_mat` (`theorem`, L25907)

```lean
theorem DPTheory.HG08.schattenNorm_zero_mat :
∀ {m b : ℕ} {p : ℝ}, 0 < p → DPTheory.HG08.schattenNorm p 0 = 0
```

### `DPTheory.HG08.continuous_schattenNorm` (`theorem`, L25913)

```lean
theorem DPTheory.HG08.continuous_schattenNorm :
∀ {m b : ℕ} {p : ℝ}, 1 ≤ p → Continuous (DPTheory.HG08.schattenNorm p)
```

### `DPTheory.HG08.continuous_schattenInfNorm` (`theorem`, L25952)

```lean
theorem DPTheory.HG08.continuous_schattenInfNorm :
∀ {m b : ℕ}, Continuous DPTheory.HG08.schattenInfNorm
```

### `DPTheory.HG08.packing_quarter_separated_le` (`theorem`, L25985)

```lean
theorem DPTheory.HG08.packing_quarter_separated_le :
∀ {k : ℕ} (S : Finset (Fin k → ℝ)),
  (∀ x ∈ S, DPTheory.HG08.lpNorm 2 x ≤ 1) →
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 / 4 < DPTheory.HG08.lpNorm 2 (x - y)) → S.card ≤ 9 ^ k
```

### `DPTheory.HG08.exists_quarter_net` (`theorem`, L26077)

```lean
theorem DPTheory.HG08.exists_quarter_net :
∀ (k : ℕ),
  ∃ N,
    N.card ≤ 9 ^ k ∧
      (∀ x ∈ N, DPTheory.HG08.lpNorm 2 x = 1) ∧
        ∀ (u : Fin k → ℝ),
          DPTheory.HG08.lpNorm 2 u = 1 → ∃ x ∈ N, DPTheory.HG08.lpNorm 2 (u - x) ≤ 1 / 4
```

### `DPTheory.HG08.abs_matBilin_le_schattenInfNorm` (`theorem`, L26137)

```lean
theorem DPTheory.HG08.abs_matBilin_le_schattenInfNorm :
∀ {m b : ℕ} (A : Matrix (Fin m) (Fin b) ℝ) (u : Fin m → ℝ) (v : Fin b → ℝ),
  |DPTheory.HG08.matBilin A u v| ≤
    DPTheory.HG08.schattenInfNorm A * DPTheory.HG08.lpNorm 2 u * DPTheory.HG08.lpNorm 2 v
```

### `DPTheory.HG08.schattenInfNorm_le_of_bilinear` (`theorem`, L26209)

```lean
theorem DPTheory.HG08.schattenInfNorm_le_of_bilinear :
∀ {m b : ℕ} (A : Matrix (Fin m) (Fin b) ℝ) {M : ℝ},
  0 ≤ M →
    (∀ (u : Fin m → ℝ) (v : Fin b → ℝ),
        DPTheory.HG08.lpNorm 2 u = 1 →
          DPTheory.HG08.lpNorm 2 v = 1 → |DPTheory.HG08.matBilin A u v| ≤ M) →
      DPTheory.HG08.schattenInfNorm A ≤ M
```

### `DPTheory.HG08.schattenInfNorm_le_of_quarter_net` (`theorem`, L26283)

```lean
theorem DPTheory.HG08.schattenInfNorm_le_of_quarter_net :
∀ {m b : ℕ} (A : Matrix (Fin m) (Fin b) ℝ) (Nm : Finset (Fin m → ℝ)) (Nb : Finset (Fin b → ℝ)),
  (∀ u ∈ Nm, DPTheory.HG08.lpNorm 2 u = 1) →
    (∀ (u : Fin m → ℝ),
        DPTheory.HG08.lpNorm 2 u = 1 → ∃ u0 ∈ Nm, DPTheory.HG08.lpNorm 2 (u - u0) ≤ 1 / 4) →
      (∀ (v : Fin b → ℝ),
          DPTheory.HG08.lpNorm 2 v = 1 → ∃ v0 ∈ Nb, DPTheory.HG08.lpNorm 2 (v - v0) ≤ 1 / 4) →
        ∀ {t : ℝ},
          0 ≤ t →
            (∀ u ∈ Nm, ∀ v ∈ Nb, |DPTheory.HG08.matBilin A u v| ≤ t / 2) →
              DPTheory.HG08.schattenInfNorm A ≤ t
```

### `DPTheory.HG08.cosh_le_exp_half_sq` (`theorem`, L26324)

```lean
theorem DPTheory.HG08.cosh_le_exp_half_sq :
∀ (c : ℝ), (Real.exp c + Real.exp (-c)) / 2 ≤ Real.exp (c ^ 2 / 2)
```

### `DPTheory.HG08.mgf_le_exp_half_sq_of_Icc` (`theorem`, L26385)

```lean
theorem DPTheory.HG08.mgf_le_exp_half_sq_of_Icc :
∀ {μ : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure μ],
  (∀ᵐ (y : ℝ) ∂μ, y ∈ Set.Icc (-1) 1) →
    ∫ (y : ℝ), y ∂μ = 0 → ∀ (c : ℝ), ∫ (y : ℝ), Real.exp (c * y) ∂μ ≤ Real.exp (c ^ 2 / 2)
```

### `DPTheory.HG08.mgf_gaussianReal_std` (`theorem`, L26428)

```lean
theorem DPTheory.HG08.mgf_gaussianReal_std :
∀ (c : ℝ), ∫ (y : ℝ), Real.exp (c * y) ∂ProbabilityTheory.gaussianReal 0 1 = Real.exp (c ^ 2 / 2)
```

### `DPTheory.HG08.lintegral_prod_pi_fin` (`theorem`, L26434)

```lean
theorem DPTheory.HG08.lintegral_prod_pi_fin :
∀ (N : ℕ) (μ : Fin N → MeasureTheory.Measure ℝ) [∀ (i : Fin N), MeasureTheory.SigmaFinite (μ i)]
  (f : Fin N → ℝ → ENNReal),
  (∀ (i : Fin N), Measurable (f i)) →
    ∫⁻ (ω : Fin N → ℝ), ∏ i, f i (ω i) ∂MeasureTheory.Measure.pi μ = ∏ i, ∫⁻ (y : ℝ), f i y ∂μ i
```

### `DPTheory.HG08.lintegral_exp_sum_pi_fin_le` (`theorem`, L26465)

```lean
theorem DPTheory.HG08.lintegral_exp_sum_pi_fin_le :
∀ {N : ℕ} (μ : Fin N → MeasureTheory.Measure ℝ)
  [∀ (i : Fin N), MeasureTheory.IsProbabilityMeasure (μ i)],
  (∀ (i : Fin N) (c : ℝ),
      ∫⁻ (y : ℝ), ENNReal.ofReal (Real.exp (c * y)) ∂μ i ≤ ENNReal.ofReal (Real.exp (c ^ 2 / 2))) →
    ∀ (a : Fin N → ℝ),
      ∫⁻ (ω : Fin N → ℝ), ENNReal.ofReal (Real.exp (∑ i, a i * ω i)) ∂MeasureTheory.Measure.pi μ ≤
        ENNReal.ofReal (Real.exp ((∑ i, a i ^ 2) / 2))
```

### `DPTheory.HG08.pi_fin_abs_linear_tail_le` (`theorem`, L26484)

```lean
theorem DPTheory.HG08.pi_fin_abs_linear_tail_le :
∀ {N : ℕ} (μ : Fin N → MeasureTheory.Measure ℝ)
  [∀ (i : Fin N), MeasureTheory.IsProbabilityMeasure (μ i)],
  (∀ (i : Fin N) (c : ℝ),
      ∫⁻ (y : ℝ), ENNReal.ofReal (Real.exp (c * y)) ∂μ i ≤ ENNReal.ofReal (Real.exp (c ^ 2 / 2))) →
    ∀ (a : Fin N → ℝ),
      ∑ i, a i ^ 2 = 1 →
        ∀ {s : ℝ},
          0 ≤ s →
            (MeasureTheory.Measure.pi μ) {ω | s < |∑ i, a i * ω i|} ≤
              ENNReal.ofReal (2 * Real.exp (-s ^ 2 / 2))
```

### `DPTheory.HG08.lintegral_sq_le_of_subgauss_tail` (`theorem`, L26535)

```lean
theorem DPTheory.HG08.lintegral_sq_le_of_subgauss_tail :
∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure μ] {X : Ω → ℝ},
  Measurable X →
    (∀ (ω : Ω), 0 ≤ X ω) →
      ∀ {C t0 : ℝ},
        0 ≤ C →
          0 ≤ t0 →
            (∀ (t : ℝ), t0 ≤ t → μ {ω | t < X ω} ≤ ENNReal.ofReal (C * Real.exp (-t ^ 2 / 8))) →
              ∫⁻ (ω : Ω), ENNReal.ofReal (X ω ^ 2) ∂μ ≤
                ENNReal.ofReal (t0 ^ 2 + 8 * C * Real.exp (-t0 ^ 2 / 8))
```

### `DPTheory.HG08.prob_schattenInfNorm_gt_le_of_mgf` (`theorem`, L26590)

```lean
theorem DPTheory.HG08.prob_schattenInfNorm_gt_le_of_mgf :
∀ {m b : ℕ} (μ : Fin (m * b) → MeasureTheory.Measure ℝ)
  [∀ (i : Fin (m * b)), MeasureTheory.IsProbabilityMeasure (μ i)],
  (∀ (i : Fin (m * b)) (c : ℝ),
      ∫⁻ (y : ℝ), ENNReal.ofReal (Real.exp (c * y)) ∂μ i ≤ ENNReal.ofReal (Real.exp (c ^ 2 / 2))) →
    ∀ {t : ℝ},
      0 ≤ t →
        (MeasureTheory.Measure.pi μ)
            {ω | t < DPTheory.HG08.schattenInfNorm (DPTheory.HG08.vecToMat ω)} ≤
          ENNReal.ofReal (2 * 9 ^ (m + b) * Real.exp (-t ^ 2 / 8))
```

### `DPTheory.HG08.matrix_gaussian_schatten_sq_le` (`theorem`, L26648)

```lean
theorem DPTheory.HG08.matrix_gaussian_schatten_sq_le :
∀ {m b : ℕ} {v : ℝ},
  1 ≤ m →
    m ≤ b →
      2 ≤ v →
        have μG := MeasureTheory.Measure.pi fun x => ProbabilityTheory.gaussianReal 0 1;
        MeasureTheory.Integrable
            (fun ω => DPTheory.HG08.schattenNorm v (DPTheory.HG08.vecToMat ω) ^ 2) μG ∧
          ∫ (ω : Fin (m * b) → ℝ), DPTheory.HG08.schattenNorm v (DPTheory.HG08.vecToMat ω) ^ 2 ∂μG ≤
            72 * ↑m ^ (2 / v) * ↑b
```

### `DPTheory.HG08.unifCube_schattenInfNorm_tail` (`theorem`, L26758)

```lean
theorem DPTheory.HG08.unifCube_schattenInfNorm_tail :
∀ {m b : ℕ},
  1 ≤ m →
    m ≤ b →
      (DPTheory.HG08.unifCube (m * b))
          {P | 20 * √↑b < DPTheory.HG08.schattenInfNorm (DPTheory.HG08.vecToMat P)} ≤
        ENNReal.ofReal (10 ^ (-8))
```

### `DPTheory.HG08.isProbabilityMeasure_map_measurable` (`theorem`, L26811)

```lean
theorem DPTheory.HG08.isProbabilityMeasure_map_measurable :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace α] [inst_1 : MeasurableSpace β]
  {μ : MeasureTheory.Measure α} [MeasureTheory.IsProbabilityMeasure μ] {f : α → β},
  Measurable f → MeasureTheory.IsProbabilityMeasure (MeasureTheory.Measure.map f μ)
```

### `DPTheory.HG08.probApproxDP_map` (`theorem`, L26817)

```lean
theorem DPTheory.HG08.probApproxDP_map :
∀ {X : Type u_1} {Y : Type u_2} {W : Type u_3} [inst : MeasurableSpace Y]
  [inst_1 : MeasurableSpace W] {Adj : X → X → Prop} {M : X → MeasureTheory.Measure Y} {ε δ : ℝ},
  DPTheory.ProbApproxDP M Adj ε δ →
    ∀ {f : Y → W},
      Measurable f → DPTheory.ProbApproxDP (fun x => MeasureTheory.Measure.map f (M x)) Adj ε δ
```

### `DPTheory.HG08.matLinLoss_measurable` (`theorem`, L26832)

```lean
theorem DPTheory.HG08.matLinLoss_measurable :
∀ {m b : ℕ}, Measurable (Function.uncurry DPTheory.HG08.matLinLoss)
```

### `DPTheory.HG08.matSgnVal_sq` (`theorem`, L26848)

```lean
theorem DPTheory.HG08.matSgnVal_sq :
∀ (b : Bool), DPTheory.HG08.matSgnVal b ^ 2 = 1
```

### `DPTheory.HG08.sum_matSgnVal_bool` (`theorem`, L26850)

```lean
theorem DPTheory.HG08.sum_matSgnVal_bool :
∑ b, DPTheory.HG08.matSgnVal b = 0
```

### `DPTheory.HG08.continuous_diagMat` (`theorem`, L26860)

```lean
theorem DPTheory.HG08.continuous_diagMat :
∀ {m b : ℕ} (hmb : m ≤ b), Continuous (DPTheory.HG08.diagMat hmb)
```

### `DPTheory.HG08.continuous_matDiag` (`theorem`, L26867)

```lean
theorem DPTheory.HG08.continuous_matDiag :
∀ {m b : ℕ} (hmb : m ≤ b), Continuous (DPTheory.HG08.matDiag hmb)
```

### `DPTheory.HG08.matIP_diagMat_left` (`theorem`, L26872)

```lean
theorem DPTheory.HG08.matIP_diagMat_left :
∀ {m b : ℕ} (hmb : m ≤ b) (v : Fin m → ℝ) (X : Matrix (Fin m) (Fin b) ℝ),
  DPTheory.HG08.matIP (DPTheory.HG08.diagMat hmb v) X =
    DPTheory.HG08.vecIP v (DPTheory.HG08.matDiag hmb X)
```

### `DPTheory.HG08.matDiag_diagMat` (`theorem`, L26884)

```lean
theorem DPTheory.HG08.matDiag_diagMat :
∀ {m b : ℕ} (hmb : m ≤ b) (v : Fin m → ℝ),
  DPTheory.HG08.matDiag hmb (DPTheory.HG08.diagMat hmb v) = v
```

### `DPTheory.HG08.schattenNorm_diagMat` (`theorem`, L26888)

```lean
theorem DPTheory.HG08.schattenNorm_diagMat :
∀ {m b : ℕ} (hmb : m ≤ b) {p : ℝ},
  0 < p →
    ∀ (v : Fin m → ℝ),
      DPTheory.HG08.schattenNorm p (DPTheory.HG08.diagMat hmb v) = DPTheory.HG08.lpNorm p v
```

### `DPTheory.HG08.schattenNorm_signFlip_eq` (`theorem`, L26922)

```lean
theorem DPTheory.HG08.schattenNorm_signFlip_eq :
∀ {m b : ℕ} {p : ℝ} (X : Matrix (Fin m) (Fin b) ℝ) (σL : Fin m → Bool) (σR : Fin b → Bool),
  DPTheory.HG08.schattenNorm p
      ((Matrix.diagonal fun r => DPTheory.HG08.matSgnVal (σL r)) * X *
        Matrix.diagonal fun c => DPTheory.HG08.matSgnVal (σR c)) =
    DPTheory.HG08.schattenNorm p X
```

### `DPTheory.HG08.schattenNorm_sum_le` (`theorem`, L26967)

```lean
theorem DPTheory.HG08.schattenNorm_sum_le :
∀ {ι : Type u_1} {m b : ℕ} {p : ℝ},
  1 ≤ p →
    ∀ (s : Finset ι) (f : ι → Matrix (Fin m) (Fin b) ℝ),
      DPTheory.HG08.schattenNorm p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, DPTheory.HG08.schattenNorm p (f i)
```

### `DPTheory.HG08.avg_signFlip_eq_diagMat` (`theorem`, L26976)

```lean
theorem DPTheory.HG08.avg_signFlip_eq_diagMat :
∀ {m b : ℕ} (hmb : m ≤ b) (X : Matrix (Fin m) (Fin b) ℝ),
  ((1 / 2 ^ (m + 1)) •
      ∑ st,
        (Matrix.diagonal fun r => DPTheory.HG08.matSgnVal (st.1 r)) * X *
          Matrix.diagonal fun c =>
            if hc : ↑c < m then DPTheory.HG08.matSgnVal (st.1 ⟨↑c, hc⟩)
            else DPTheory.HG08.matSgnVal st.2) =
    DPTheory.HG08.diagMat hmb (DPTheory.HG08.matDiag hmb X)
```

### `DPTheory.HG08.lpNorm_matDiag_le_schattenNorm` (`theorem`, L27033)

```lean
theorem DPTheory.HG08.lpNorm_matDiag_le_schattenNorm :
∀ {m b : ℕ} (hmb : m ≤ b) {p : ℝ},
  1 ≤ p →
    ∀ (X : Matrix (Fin m) (Fin b) ℝ),
      DPTheory.HG08.lpNorm p (DPTheory.HG08.matDiag hmb X) ≤ DPTheory.HG08.schattenNorm p X
```

### `DPTheory.HG08.measurableEmbedding_of_continuous_retract` (`theorem`, L27061)

```lean
theorem DPTheory.HG08.measurableEmbedding_of_continuous_retract :
∀ {α : Type u_1} {β : Type u_2} [inst : TopologicalSpace α] [inst_1 : MeasurableSpace α]
  [BorelSpace α] [inst_3 : TopologicalSpace β] [T2Space β] [inst_5 : MeasurableSpace β]
  [BorelSpace β] {e : α → β} {r : β → α},
  Continuous e → Continuous r → (∀ (x : α), r (e x) = x) → MeasurableEmbedding e
```

### `DPTheory.HG08.matrix_nonprivate_lecam_sco_lower_bound` (`theorem`, L27076)

```lean
theorem DPTheory.HG08.matrix_nonprivate_lecam_sco_lower_bound :
∀ {m b n : ℕ} {p : ℝ},
  1 ≤ m →
    m ≤ b →
      1 ≤ n →
        2 ≤ p →
          ∀
            (M_alg :
              (Fin n → Matrix (Fin m) (Fin b) ℝ) →
                MeasureTheory.Measure (Matrix (Fin m) (Fin b) ℝ)),
            (∀ (S : Fin n → Matrix (Fin m) (Fin b) ℝ),
                MeasureTheory.IsProbabilityMeasure (M_alg S)) →
              (∀ (S : Fin n → Matrix (Fin m) (Fin b) ℝ),
                  ∀ᵐ (X : Matrix (Fin m) (Fin b) ℝ) ∂M_alg S, DPTheory.HG08.schattenNorm p X ≤ 1) →
                ∃ D,
                  ∃ (_ : MeasureTheory.IsProbabilityMeasure D),
                    ∃ XStar,
                      (∀ᵐ (Z : Matrix (Fin m) (Fin b) ℝ) ∂D,
                          DPTheory.HG08.schattenNorm (DPTheory.HG08.dualExp p) Z ≤ 1) ∧
                        DPTheory.HG08.schattenNorm p XStar ≤ 1 ∧
                          1 / 20 * DPTheory.HG08.statRate p ↑m ↑n ≤
                            ∫ (S : Fin n → Matrix (Fin m) (Fin b) ℝ),
                              ∫ (X : Matrix (Fin m) (Fin b) ℝ),
                                ∫ (Z : Matrix (Fin m) (Fin b) ℝ),
                                  DPTheory.HG08.matLinLoss Z X -
                                    DPTheory.HG08.matLinLoss Z
                                      XStar ∂D ∂M_alg S ∂MeasureTheory.Measure.pi fun x => D
```

### `DPTheory.HG08.minimaxPrivRate_matrix_le_vector` (`theorem`, L27165)

```lean
theorem DPTheory.HG08.minimaxPrivRate_matrix_le_vector :
∀ {p m b E H : ℝ},
  2 ≤ p →
    0 < m →
      1 ≤ b →
        0 < E →
          0 ≤ H →
            DPTheory.HG08.minimaxPrivRate p m b E H ≤ DPTheory.HG08.minimaxPrivRate p (m * b) 1 E H
```

### `DPTheory.HG08.projMat1_embedMat1` (`theorem`, L27197)

```lean
theorem DPTheory.HG08.projMat1_embedMat1 :
∀ {m b : ℕ} (hm : 1 ≤ m) (hmb : m ≤ b) (v : Fin 1 → ℝ),
  DPTheory.HG08.projMat1 hm hmb (DPTheory.HG08.embedMat1 hm hmb v) = v
```

### `DPTheory.HG08.continuous_embedMat1` (`theorem`, L27204)

```lean
theorem DPTheory.HG08.continuous_embedMat1 :
∀ {m b : ℕ} (hm : 1 ≤ m) (hmb : m ≤ b), Continuous (DPTheory.HG08.embedMat1 hm hmb)
```

### `DPTheory.HG08.continuous_projMat1` (`theorem`, L27207)

```lean
theorem DPTheory.HG08.continuous_projMat1 :
∀ {m b : ℕ} (hm : 1 ≤ m) (hmb : m ≤ b), Continuous (DPTheory.HG08.projMat1 hm hmb)
```

### `DPTheory.HG08.schattenNorm_embedMat1` (`theorem`, L27210)

```lean
theorem DPTheory.HG08.schattenNorm_embedMat1 :
∀ {m b : ℕ} (hm : 1 ≤ m) (hmb : m ≤ b) {r : ℝ},
  0 < r →
    ∀ (v : Fin 1 → ℝ),
      DPTheory.HG08.schattenNorm r (DPTheory.HG08.embedMat1 hm hmb v) = DPTheory.HG08.lpNorm r v
```

### `DPTheory.HG08.lpNorm_projMat1_le_schattenNorm` (`theorem`, L27217)

```lean
theorem DPTheory.HG08.lpNorm_projMat1_le_schattenNorm :
∀ {m b : ℕ} (hm : 1 ≤ m) (hmb : m ≤ b) {p : ℝ},
  1 ≤ p →
    ∀ (X : Matrix (Fin m) (Fin b) ℝ),
      DPTheory.HG08.lpNorm p (DPTheory.HG08.projMat1 hm hmb X) ≤ DPTheory.HG08.schattenNorm p X
```

### `DPTheory.HG08.matIP_embedMat1_left` (`theorem`, L27230)

```lean
theorem DPTheory.HG08.matIP_embedMat1_left :
∀ {m b : ℕ} (hm : 1 ≤ m) (hmb : m ≤ b) (v : Fin 1 → ℝ) (X : Matrix (Fin m) (Fin b) ℝ),
  DPTheory.HG08.matIP (DPTheory.HG08.embedMat1 hm hmb v) X =
    DPTheory.HG08.vecIP v (DPTheory.HG08.projMat1 hm hmb X)
```

### `DPTheory.HG08.minimaxPrivRate_one_eq` (`theorem`, L27241)

```lean
theorem DPTheory.HG08.minimaxPrivRate_one_eq :
∀ {n : ℕ} {p ε δ : ℝ},
  1 ≤ n →
    2 ≤ p →
      0 < ε →
        0 < δ →
          δ ≤ 1 / (400 * ↑n) →
            DPTheory.HG08.minimaxPrivRate p 1 1 (↑n * ε) (DPTheory.HG08.HMinus 1 (↑n) δ) =
              min 1 (1 / (↑n * ε))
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

### `DPTheory.HG08.matProtoRec_schattenNorm_q_le` (`theorem`, L27476)

```lean
theorem DPTheory.HG08.matProtoRec_schattenNorm_q_le :
∀ {m b M s : ℕ} {p : ℝ},
  1 ≤ b →
    1 ≤ s →
      2 ≤ p →
        ∀ (I : Fin M → DPTheory.HG08.SparseMask m s) (bm : Fin M → Fin (m * b) → Bool) (l : Fin M),
          DPTheory.HG08.schattenNorm (DPTheory.HG08.dualExp p)
              (DPTheory.HG08.matProtoRec s p I bm l) ≤
            1
```

### `DPTheory.HG08.matProtoRec_dep` (`theorem`, L27496)

```lean
theorem DPTheory.HG08.matProtoRec_dep :
∀ {m b M s : ℕ} {p : ℝ} (I : Fin M → DPTheory.HG08.SparseMask m s)
  {bm bm' : Fin M → Fin (m * b) → Bool},
  (∀ (l : Fin M), ∀ idx ∈ ↑(DPTheory.HG08.liftRowMask (I l)), bm l idx = bm' l idx) →
    ∀ (l : Fin M), DPTheory.HG08.matProtoRec s p I bm l = DPTheory.HG08.matProtoRec s p I bm' l
```

### `DPTheory.HG08.sum_allProtoSignWeight_col_marginal` (`theorem`, L27516)

```lean
theorem DPTheory.HG08.sum_allProtoSignWeight_col_marginal :
∀ {m b M : ℕ} (P : Fin (m * b) → ℝ) (c : Fin b) (f : (Fin M → Fin m → Bool) → ℝ),
  (∑ bm, DPTheory.HG08.allProtoSignWeight P bm * f fun l r => bm l (finProdFinEquiv (r, c))) =
    ∑ bc, DPTheory.HG08.allProtoSignWeight (fun r => P (finProdFinEquiv (r, c))) bc * f bc
```

### `DPTheory.HG08.matEmpMean_mse_bound` (`theorem`, L27594)

```lean
theorem DPTheory.HG08.matEmpMean_mse_bound :
∀ {m b M s : ℕ},
  1 ≤ m →
    1 ≤ s →
      s ≤ m →
        1 ≤ M →
          ∀ {P : Fin (m * b) → ℝ},
            (∀ (idx : Fin (m * b)), |P idx| ≤ 1) →
              1 / ↑(Fintype.card (Fin M → DPTheory.HG08.SparseMask m s)) *
                  ∑ I,
                    ∑ bm,
                      DPTheory.HG08.allProtoSignWeight P bm *
                        DPTheory.HG08.frobNormSq
                          (DPTheory.HG08.matEmpMean I bm - DPTheory.HG08.vecToMat P) ≤
                ↑m ^ 2 * ↑b / (↑s * ↑M)
```

### `DPTheory.HG08.matComparator_schattenNorm_p_le` (`theorem`, L27655)

```lean
theorem DPTheory.HG08.matComparator_schattenNorm_p_le :
∀ {m b : ℕ} {p : ℝ},
  1 ≤ m →
    1 ≤ b →
      2 ≤ p →
        ∀ (P : Fin (m * b) → ℝ),
          DPTheory.HG08.schattenNorm p (DPTheory.HG08.matComparator m b p P) ≤ 1
```

### `DPTheory.HG08.matClippedFlatten_measurable` (`theorem`, L27690)

```lean
theorem DPTheory.HG08.matClippedFlatten_measurable :
∀ {m b : ℕ} {p : ℝ}, 1 ≤ p → Measurable (DPTheory.HG08.matClippedFlatten m b p)
```

### `DPTheory.HG08.lpNorm_two_matClippedFlatten_le_one` (`theorem`, L27695)

```lean
theorem DPTheory.HG08.lpNorm_two_matClippedFlatten_le_one :
∀ {m b : ℕ} {p : ℝ},
  1 ≤ m →
    2 ≤ p →
      ∀ (X : Matrix (Fin m) (Fin b) ℝ),
        DPTheory.HG08.lpNorm 2 (DPTheory.HG08.matClippedFlatten m b p X) ≤ 1
```

### `DPTheory.HG08.fpClippedVec_matClippedFlatten_eq` (`theorem`, L27718)

```lean
theorem DPTheory.HG08.fpClippedVec_matClippedFlatten_eq :
∀ {m b : ℕ} {p : ℝ},
  1 ≤ m →
    1 ≤ b →
      2 ≤ p →
        ∀ (X : Matrix (Fin m) (Fin b) ℝ),
          DPTheory.HG08.fpClippedVec (m * b) 2 (DPTheory.HG08.matClippedFlatten m b p X) =
            if DPTheory.HG08.schattenNorm p X ≤ 1 then
              DPTheory.HG08.clipVec 1000 fun idx =>
                ↑m ^ (1 / p) * √↑b * DPTheory.HG08.matToVec X idx
            else 0
```

### `DPTheory.HG08.mat_fp_low_excess_to_eq11` (`theorem`, L27740)

```lean
theorem DPTheory.HG08.mat_fp_low_excess_to_eq11 :
∀ {m b M s : ℕ} {p γ : ℝ},
  1 ≤ m →
    m ≤ b →
      1 ≤ s →
        s ≤ m →
          1 ≤ M →
            2 ≤ p →
              0 < γ →
                10 ^ 8 * (↑m * ↑b) / (↑s * ↑b) ≤ ↑M →
                  ∀
                    (Q :
                      (Fin M → DPTheory.HG08.SparseMask m s) →
                        (Fin M → Fin (m * b) → Bool) →
                          MeasureTheory.Measure (Matrix (Fin m) (Fin b) ℝ))
                    [∀ (I : Fin M → DPTheory.HG08.SparseMask m s) (bm : Fin M → Fin (m * b) → Bool),
                        MeasureTheory.IsProbabilityMeasure (Q I bm)],
                    (∀ (I : Fin M → DPTheory.HG08.SparseMask m s) (bm : Fin M → Fin (m * b) → Bool),
                        ∀ᵐ (X : Matrix (Fin m) (Fin b) ℝ) ∂Q I bm,
                          DPTheory.HG08.schattenNorm p X ≤ 1) →
                      1 / ↑(Fintype.card (Fin M → DPTheory.HG08.SparseMask m s)) *
                            ∑ I,
                              ∫ (P : Fin (m * b) → ℝ),
                                ∑ bm,
                                  DPTheory.HG08.allProtoSignWeight P bm *
                                    ∫ (X : Matrix (Fin m) (Fin b) ℝ),
                                      γ * (↑s / ↑m) ^ (1 / p) * (↑m ^ (1 / p) * √↑b / (↑m * ↑b)) *
                                        (DPTheory.HG08.matIP (DPTheory.HG08.matEmpMean I bm)
                                            (DPTheory.HG08.matComparator m b p P) -
                                          DPTheory.HG08.matIP (DPTheory.HG08.matEmpMean I bm)
                                            X) ∂Q I bm ∂DPTheory.HG08.unifCube (m * b) ≤
                          1e-3 * γ * (↑s / ↑m) ^ (1 / p) →
                        28e-3 * (↑m * ↑b) <
                          2 *
                            (1 / ↑(Fintype.card (Fin M → DPTheory.HG08.SparseMask m s)) *
                              ∑ I,
                                ∫ (P : Fin (m * b) → ℝ),
                                  ∑ bm,
                                    DPTheory.HG08.allProtoSignWeight P bm *
                                      DPTheory.HG08.vecIP P fun idx =>
                                        ∫ (X : Matrix (Fin m) (Fin b) ℝ),
                                          DPTheory.HG08.fpClippedVec (m * b) 2
                                            (DPTheory.HG08.matClippedFlatten m b p X)
                                            idx ∂Q I bm ∂DPTheory.HG08.unifCube (m * b))
```

### `DPTheory.HG08.matErmDataset_valid` (`theorem`, L28260)

```lean
theorem DPTheory.HG08.matErmDataset_valid :
∀ {m b M s n t : ℕ} {p : ℝ},
  1 ≤ b →
    1 ≤ s →
      2 ≤ p →
        ∀ (I : Fin M → DPTheory.HG08.SparseMask m s) (bm : Fin M → Fin (m * b) → Bool) (k : Fin n),
          DPTheory.HG08.schattenNorm (DPTheory.HG08.dualExp p)
              (DPTheory.HG08.matErmDataset n t p I bm k) ≤
            1
```

### `DPTheory.HG08.matErmDataset_dep` (`theorem`, L28268)

```lean
theorem DPTheory.HG08.matErmDataset_dep :
∀ {m b M s n t : ℕ} {p : ℝ} (I : Fin M → DPTheory.HG08.SparseMask m s)
  {bm bm' : Fin M → Fin (m * b) → Bool},
  (∀ (l : Fin M), ∀ idx ∈ ↑(DPTheory.HG08.liftRowMask (I l)), bm l idx = bm' l idx) →
    DPTheory.HG08.matErmDataset n t p I bm = DPTheory.HG08.matErmDataset n t p I bm'
```

### `DPTheory.HG08.matErmDataset_hammingDist_le` (`theorem`, L28278)

```lean
theorem DPTheory.HG08.matErmDataset_hammingDist_le :
∀ {m b M s n t : ℕ} {p : ℝ},
  1 ≤ n →
    ∀ (I : Fin M → DPTheory.HG08.SparseMask m s) (b0 : Fin M → Fin (m * b) → Bool) (l : Fin M)
      (b_l : Fin (m * b) → Bool),
      have S₀ := fun k =>
        if h : ↑k < t * M ∧ 0 < t then
          if ↑k / t = ↑l then 0 else DPTheory.HG08.matProtoRec s p I b0 ⟨↑k / t, ⋯⟩
        else 0;
      DPTheory.HammingDist (DPTheory.HG08.matErmDataset n t p I (Function.update b0 l b_l)) S₀ ≤ t
```

### `DPTheory.HG08.matErmDataset_empLoss_eq` (`theorem`, L28324)

```lean
theorem DPTheory.HG08.matErmDataset_empLoss_eq :
∀ {m b M s n t : ℕ} {p : ℝ},
  1 ≤ m →
    1 ≤ b →
      1 ≤ s →
        1 ≤ M →
          1 ≤ n →
            2 ≤ p →
              1 ≤ t →
                t * M ≤ n →
                  ∀ (I : Fin M → DPTheory.HG08.SparseMask m s) (bm : Fin M → Fin (m * b) → Bool)
                    (X : Matrix (Fin m) (Fin b) ℝ),
                    have γ := ↑t * ↑M / ↑n;
                    1 / ↑n *
                        ∑ k, DPTheory.HG08.matLinLoss (DPTheory.HG08.matErmDataset n t p I bm k) X =
                      -(γ * (↑s / ↑m) ^ (1 / p) * (↑m ^ (1 / p) * √↑b / (↑m * ↑b)) *
                          DPTheory.HG08.matIP (DPTheory.HG08.matEmpMean I bm) X)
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

### `DPTheory.HG08.matScoDist_isProb` (`theorem`, L28858)

```lean
theorem DPTheory.HG08.matScoDist_isProb :
∀ {m b M s : ℕ} {p γ₀ : ℝ},
  1 ≤ M →
    0 ≤ γ₀ →
      γ₀ ≤ 1 →
        ∀ (I : Fin M → DPTheory.HG08.SparseMask m s) (bm : Fin M → Fin (m * b) → Bool),
          MeasureTheory.IsProbabilityMeasure (DPTheory.HG08.matScoDist p γ₀ I bm)
```

### `DPTheory.HG08.matScoDist_ae_valid` (`theorem`, L28869)

```lean
theorem DPTheory.HG08.matScoDist_ae_valid :
∀ {m b M s : ℕ} {p γ₀ : ℝ},
  1 ≤ b →
    1 ≤ s →
      2 ≤ p →
        ∀ (I : Fin M → DPTheory.HG08.SparseMask m s) (bm : Fin M → Fin (m * b) → Bool),
          ∀ᵐ (Z : Matrix (Fin m) (Fin b) ℝ) ∂DPTheory.HG08.matScoDist p γ₀ I bm,
            DPTheory.HG08.schattenNorm (DPTheory.HG08.dualExp p) Z ≤ 1
```

### `DPTheory.HG08.matScoDist_popLoss_eq` (`theorem`, L28887)

```lean
theorem DPTheory.HG08.matScoDist_popLoss_eq :
∀ {m b M s : ℕ} {p γ₀ : ℝ},
  1 ≤ m →
    1 ≤ b →
      1 ≤ s →
        1 ≤ M →
          2 ≤ p →
            0 ≤ γ₀ →
              ∀ (I : Fin M → DPTheory.HG08.SparseMask m s) (bm : Fin M → Fin (m * b) → Bool)
                (X : Matrix (Fin m) (Fin b) ℝ),
                ∫ (Z : Matrix (Fin m) (Fin b) ℝ),
                    DPTheory.HG08.matLinLoss Z X ∂DPTheory.HG08.matScoDist p γ₀ I bm =
                  -(γ₀ * (↑s / ↑m) ^ (1 / p) * (↑m ^ (1 / p) * √↑b / (↑m * ↑b)) *
                      DPTheory.HG08.matIP (DPTheory.HG08.matEmpMean I bm) X)
```

### `DPTheory.HG08.matScoDist_pi_eq` (`theorem`, L28959)

```lean
theorem DPTheory.HG08.matScoDist_pi_eq :
∀ {m b M s n : ℕ} {p γ₀ : ℝ},
  1 ≤ M →
    0 ≤ γ₀ →
      γ₀ ≤ 1 →
        ∀ (I : Fin M → DPTheory.HG08.SparseMask m s) (bm : Fin M → Fin (m * b) → Bool),
          (MeasureTheory.Measure.pi fun x => DPTheory.HG08.matScoDist p γ₀ I bm) =
            ∑ idx,
              ENNReal.ofReal (DPTheory.HG08.scoIdxWeight γ₀ idx) •
                MeasureTheory.Measure.dirac (DPTheory.HG08.matScoMapIdx p I bm idx)
```

### `DPTheory.HG08.matScoDist_pi_integral_eq` (`theorem`, L29002)

```lean
theorem DPTheory.HG08.matScoDist_pi_integral_eq :
∀ {m b M s n : ℕ} {p γ₀ : ℝ},
  1 ≤ M →
    0 ≤ γ₀ →
      γ₀ ≤ 1 →
        ∀ (I : Fin M → DPTheory.HG08.SparseMask m s) (bm : Fin M → Fin (m * b) → Bool)
          (F : (Fin n → Matrix (Fin m) (Fin b) ℝ) → ℝ),
          (∫ (S : Fin n → Matrix (Fin m) (Fin b) ℝ),
              F S ∂MeasureTheory.Measure.pi fun x => DPTheory.HG08.matScoDist p γ₀ I bm) =
            ∑ idx, DPTheory.HG08.scoIdxWeight γ₀ idx * F (DPTheory.HG08.matScoMapIdx p I bm idx)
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

### `DPTheory.HG08.sum_diag_conj_rpow_le_psdTracePow` (`theorem`, L29759)

```lean
theorem DPTheory.HG08.sum_diag_conj_rpow_le_psdTracePow :
∀ {m : ℕ} {A Q : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosSemidef),
  Q.transpose * Q = 1 →
    Q * Q.transpose = 1 →
      ∀ {s : ℝ}, 1 ≤ s → ∑ i, (Q.transpose * A * Q) i i ^ s ≤ DPTheory.HG08.psdTracePow hA s
```

### `DPTheory.HG08.psdTracePow_midpoint_le` (`theorem`, L29813)

```lean
theorem DPTheory.HG08.psdTracePow_midpoint_le :
∀ {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) {s : ℝ},
  1 ≤ s →
    have hM := ⋯;
    DPTheory.HG08.psdTracePow hM s ≤
      (DPTheory.HG08.psdTracePow hA s + DPTheory.HG08.psdTracePow hB s) / 2
```

### `DPTheory.HG08.psdTracePow_eq_of_charpoly_eq` (`theorem`, L29871)

```lean
theorem DPTheory.HG08.psdTracePow_eq_of_charpoly_eq :
∀ {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef),
  A.charpoly = B.charpoly →
    ∀ (s : ℝ), DPTheory.HG08.psdTracePow hA s = DPTheory.HG08.psdTracePow hB s
```

### `DPTheory.HG08.posSemidef_entry_eq_zero_of_diag_zero` (`theorem`, L29918)

```lean
theorem DPTheory.HG08.posSemidef_entry_eq_zero_of_diag_zero :
∀ {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ},
  A.PosSemidef → ∀ {j : Fin m}, A j j = 0 → ∀ (k : Fin m), A j k = 0 ∧ A k j = 0
```

### `DPTheory.HG08.psdTracePow_add_ge` (`theorem`, L29945)

```lean
theorem DPTheory.HG08.psdTracePow_add_ge :
∀ {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) {s : ℝ},
  1 ≤ s →
    DPTheory.HG08.psdTracePow hA s + DPTheory.HG08.psdTracePow hB s ≤ DPTheory.HG08.psdTracePow ⋯ s
```

### `DPTheory.HG08.clarkson_midpoint_matrix` (`theorem`, L30263)

```lean
theorem DPTheory.HG08.clarkson_midpoint_matrix :
∀ {m b : ℕ} {p : ℝ},
  2 ≤ p →
    ∀ (X Y : Matrix (Fin m) (Fin b) ℝ),
      DPTheory.HG08.schattenNorm p ((1 / 2) • (X + Y)) ^ p +
          DPTheory.HG08.schattenNorm p ((1 / 2) • (X - Y)) ^ p ≤
        (DPTheory.HG08.schattenNorm p X ^ p + DPTheory.HG08.schattenNorm p Y ^ p) / 2
```

### `DPTheory.HG08.exists_schatten_dual_achiever` (`theorem`, L30303)

```lean
theorem DPTheory.HG08.exists_schatten_dual_achiever :
∀ {m b : ℕ} {r : ℝ},
  1 < r →
    ∀ (X : Matrix (Fin m) (Fin b) ℝ) {c : ℝ},
      0 ≤ c →
        ∃ Z,
          DPTheory.HG08.schattenNorm (DPTheory.HG08.dualExp r) Z ≤ c ∧
            DPTheory.HG08.matIP X Z = DPTheory.HG08.schattenNorm r X * c
```

### `DPTheory.HG08.wordCount_cons_false` (`theorem`, L30410)

```lean
theorem DPTheory.HG08.wordCount_cons_false :
∀ {v : ℕ} (w : Fin v → Bool), DPTheory.HG08.wordCount (Fin.cons false w) = DPTheory.HG08.wordCount w
```

### `DPTheory.HG08.wordCount_cons_true` (`theorem`, L30422)

```lean
theorem DPTheory.HG08.wordCount_cons_true :
∀ {v : ℕ} (w : Fin v → Bool),
  DPTheory.HG08.wordCount (Fin.cons true w) = DPTheory.HG08.wordCount w + 1
```

### `DPTheory.HG08.card_wordCount_eq` (`theorem`, L30434)

```lean
theorem DPTheory.HG08.card_wordCount_eq :
∀ (v k : ℕ), {w | DPTheory.HG08.wordCount w = k}.card = v.choose k
```

### `DPTheory.HG08.pow_add_smul_eq_sum_words` (`theorem`, L30483)

```lean
theorem DPTheory.HG08.pow_add_smul_eq_sum_words :
∀ {n : ℕ} (Z H : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (v : ℕ),
  (Z + t • H) ^ v = ∑ w, t ^ DPTheory.HG08.wordCount w • DPTheory.HG08.matWordProd Z H v w
```

### `DPTheory.HG08.trace_pow_add_smul` (`theorem`, L30511)

```lean
theorem DPTheory.HG08.trace_pow_add_smul :
∀ {n : ℕ} (Z H : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (v : ℕ),
  ((Z + t • H) ^ v).trace =
    ∑ w, t ^ DPTheory.HG08.wordCount w * (DPTheory.HG08.matWordProd Z H v w).trace
```

### `DPTheory.HG08.matWordProd_of_wordCount_two` (`theorem`, L30517)

```lean
theorem DPTheory.HG08.matWordProd_of_wordCount_two :
∀ {n : ℕ} (Z H : Matrix (Fin n) (Fin n) ℝ) (v : ℕ) (w : Fin v → Bool),
  DPTheory.HG08.wordCount w = 2 →
    ∃ a b c, a + b + c + 2 = v ∧ DPTheory.HG08.matWordProd Z H v w = Z ^ a * H * Z ^ b * H * Z ^ c
```

### `DPTheory.HG08.trace_pow_eq_sum_eig_pow` (`theorem`, L30579)

```lean
theorem DPTheory.HG08.trace_pow_eq_sum_eig_pow :
∀ {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : Z.IsHermitian) (v : ℕ),
  (Z ^ v).trace = ∑ i, hZ.eigenvalues i ^ v
```

### `DPTheory.HG08.trace_word_two_le` (`theorem`, L30615)

```lean
theorem DPTheory.HG08.trace_word_two_le :
∀ {n k : ℕ},
  1 ≤ k →
    ∀ {Z H : Matrix (Fin n) (Fin n) ℝ},
      Z.IsHermitian →
        H.IsHermitian →
          ∀ {c1 c2 : ℕ},
            c1 + c2 = 2 * k - 2 →
              (Z ^ c1 * H * Z ^ c2 * H).trace ≤
                (Z ^ (2 * k)).trace ^ (↑(k - 1) / ↑k) * (H ^ (2 * k)).trace ^ (1 / ↑k)
```

### `DPTheory.HG08.sym_mat_half_schatten_sq_midpoint_smooth` (`theorem`, L30854)

```lean
theorem DPTheory.HG08.sym_mat_half_schatten_sq_midpoint_smooth :
∀ {n k : ℕ},
  1 ≤ k →
    ∀ {Z H : Matrix (Fin n) (Fin n) ℝ},
      Z.IsHermitian →
        H.IsHermitian →
          have v := 2 * k;
          1 / 2 * ((Z + H) ^ v).trace ^ (2 / ↑v) + 1 / 2 * ((Z - H) ^ v).trace ^ (2 / ↑v) -
              (Z ^ v).trace ^ (2 / ↑v) ≤
            (↑v - 1) * (H ^ v).trace ^ (2 / ↑v)
```

### `DPTheory.HG08.matDilate_isHermitian` (`theorem`, L31129)

```lean
theorem DPTheory.HG08.matDilate_isHermitian :
∀ {m b : ℕ} (X : Matrix (Fin m) (Fin b) ℝ), (DPTheory.HG08.matDilate X).IsHermitian
```

### `DPTheory.HG08.matDilate_add` (`theorem`, L31137)

```lean
theorem DPTheory.HG08.matDilate_add :
∀ {m b : ℕ} (X Y : Matrix (Fin m) (Fin b) ℝ),
  DPTheory.HG08.matDilate (X + Y) = DPTheory.HG08.matDilate X + DPTheory.HG08.matDilate Y
```

### `DPTheory.HG08.matDilate_sub` (`theorem`, L31143)

```lean
theorem DPTheory.HG08.matDilate_sub :
∀ {m b : ℕ} (X Y : Matrix (Fin m) (Fin b) ℝ),
  DPTheory.HG08.matDilate (X - Y) = DPTheory.HG08.matDilate X - DPTheory.HG08.matDilate Y
```

### `DPTheory.HG08.fromBlocks_diag_pow` (`theorem`, L31149)

```lean
theorem DPTheory.HG08.fromBlocks_diag_pow :
∀ {m b : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin b) (Fin b) ℝ) (k : ℕ),
  Matrix.fromBlocks A 0 0 B ^ k = Matrix.fromBlocks (A ^ k) 0 0 (B ^ k)
```

### `DPTheory.HG08.mul_transpose_pow_comm_right` (`theorem`, L31156)

```lean
theorem DPTheory.HG08.mul_transpose_pow_comm_right :
∀ {m b : ℕ} (X : Matrix (Fin m) (Fin b) ℝ) (k : ℕ),
  X * (X.transpose * X) ^ k = (X * X.transpose) ^ k * X
```

### `DPTheory.HG08.trace_gram_right_pow_eq_left` (`theorem`, L31163)

```lean
theorem DPTheory.HG08.trace_gram_right_pow_eq_left :
∀ {m b : ℕ} (X : Matrix (Fin m) (Fin b) ℝ) {k : ℕ},
  1 ≤ k → ((X.transpose * X) ^ k).trace = ((X * X.transpose) ^ k).trace
```

### `DPTheory.HG08.trace_matDilate_pow_two_mul` (`theorem`, L31171)

```lean
theorem DPTheory.HG08.trace_matDilate_pow_two_mul :
∀ {m b k : ℕ},
  1 ≤ k →
    ∀ (X : Matrix (Fin m) (Fin b) ℝ),
      (DPTheory.HG08.matDilate X ^ (2 * k)).trace = 2 * ((X * X.transpose) ^ k).trace
```

### `DPTheory.HG08.half_schattenNorm_sq_midpoint_smooth` (`theorem`, L31187)

```lean
theorem DPTheory.HG08.half_schattenNorm_sq_midpoint_smooth :
∀ {m b k : ℕ},
  1 ≤ k →
    ∀ (Z H : Matrix (Fin m) (Fin b) ℝ),
      have v := 2 * k;
      1 / 2 * DPTheory.HG08.schattenNorm (↑v) (Z + H) ^ 2 +
            1 / 2 * DPTheory.HG08.schattenNorm (↑v) (Z - H) ^ 2 -
          DPTheory.HG08.schattenNorm (↑v) Z ^ 2 ≤
        (↑v - 1) * DPTheory.HG08.schattenNorm (↑v) H ^ 2
```

### `DPTheory.HG08.fenchel_midpoint_strongConvex_of_smooth` (`theorem`, L31225)

```lean
theorem DPTheory.HG08.fenchel_midpoint_strongConvex_of_smooth :
∀ {E : Type u_1} [inst : AddCommGroup E] [inst_1 : Module ℝ E] (ip : E → E → ℝ),
  (∀ (x y z : E), ip (x + y) z = ip x z + ip y z) →
    (∀ (x y z : E), ip x (y + z) = ip x y + ip x z) →
      (∀ (x y z : E), ip (x - y) z = ip x z - ip y z) →
        (∀ (x y z : E), ip x (y - z) = ip x y - ip x z) →
          ∀ (Nr Nv : E → ℝ),
            (∀ (x : E), 0 ≤ Nr x) →
              (∀ (z : E), 0 ≤ Nv z) →
                (∀ (c : ℝ) (x : E), 0 ≤ c → Nr (c • x) = c * Nr x) →
                  (∀ (x z : E), ip x z ≤ Nr x * Nv z) →
                    (∀ (x : E) (c : ℝ), 0 ≤ c → ∃ z, Nv z ≤ c ∧ ip x z = Nr x * c) →
                      ∀ {L : ℝ},
                        0 < L →
                          (∀ (z h : E),
                              1 / 2 * Nv (z + h) ^ 2 + 1 / 2 * Nv (z - h) ^ 2 - Nv z ^ 2 ≤
                                L * Nv h ^ 2) →
                            ∀ (X Y : E),
                              Nr ((1 / 2) • (X + Y)) ^ 2 + 1 / (4 * L) * Nr (X - Y) ^ 2 ≤
                                (Nr X ^ 2 + Nr Y ^ 2) / 2
```

### `DPTheory.HG08.half_schattenNorm_sq_midpoint_strongConvex` (`theorem`, L31284)

```lean
theorem DPTheory.HG08.half_schattenNorm_sq_midpoint_strongConvex :
∀ {m b : ℕ} {p : ℝ},
  2 ≤ p →
    ∀ (X Y : Matrix (Fin m) (Fin b) ℝ),
      DPTheory.HG08.schattenNorm (DPTheory.HG08.auxR p) ((1 / 2) • (X + Y)) ^ 2 +
          1 / (4 * (↑(DPTheory.HG08.smoothV p) - 1)) *
            DPTheory.HG08.schattenNorm (DPTheory.HG08.auxR p) (X - Y) ^ 2 ≤
        (DPTheory.HG08.schattenNorm (DPTheory.HG08.auxR p) X ^ 2 +
            DPTheory.HG08.schattenNorm (DPTheory.HG08.auxR p) Y ^ 2) /
          2
```

### `DPTheory.HG08.schattenNorm_le_dim_rpow_mul` (`theorem`, L31326)

```lean
theorem DPTheory.HG08.schattenNorm_le_dim_rpow_mul :
∀ {m b : ℕ} {l p : ℝ},
  0 < l →
    l ≤ p →
      ∀ (X : Matrix (Fin m) (Fin b) ℝ),
        DPTheory.HG08.schattenNorm l X ≤ ↑m ^ (1 / l - 1 / p) * DPTheory.HG08.schattenNorm p X
```

### `DPTheory.HG08.schattenNorm_le_of_le` (`theorem`, L31331)

```lean
theorem DPTheory.HG08.schattenNorm_le_of_le :
∀ {m b : ℕ} {l p : ℝ},
  0 < l →
    l ≤ p →
      ∀ (X : Matrix (Fin m) (Fin b) ℝ),
        DPTheory.HG08.schattenNorm p X ≤ DPTheory.HG08.schattenNorm l X
```

### `DPTheory.HG08.schattenNorm_neg_mat` (`theorem`, L31336)

```lean
theorem DPTheory.HG08.schattenNorm_neg_mat :
∀ {m b : ℕ} {p : ℝ},
  0 < p →
    ∀ (X : Matrix (Fin m) (Fin b) ℝ),
      DPTheory.HG08.schattenNorm p (-X) = DPTheory.HG08.schattenNorm p X
```

### `DPTheory.HG08.schattenNorm_sub_le` (`theorem`, L31341)

```lean
theorem DPTheory.HG08.schattenNorm_sub_le :
∀ {m b : ℕ} {p : ℝ},
  1 ≤ p →
    ∀ (X Y : Matrix (Fin m) (Fin b) ℝ),
      DPTheory.HG08.schattenNorm p (X - Y) ≤
        DPTheory.HG08.schattenNorm p X + DPTheory.HG08.schattenNorm p Y
```

### `DPTheory.HG08.schattenNormPow_nonneg` (`theorem`, L31346)

```lean
theorem DPTheory.HG08.schattenNormPow_nonneg :
∀ {m b : ℕ} (p : ℝ) (X : Matrix (Fin m) (Fin b) ℝ), 0 ≤ DPTheory.HG08.schattenNormPow p X
```

### `DPTheory.HG08.fp2_continuousOn_finset_sum` (`theorem`, L31350)

```lean
theorem DPTheory.HG08.fp2_continuousOn_finset_sum :
∀ {α : Type u_1} {ι : Type u_2} [inst : TopologicalSpace α] (s : Finset ι) {S : Set α}
  {f : ι → α → ℝ}, (∀ i ∈ s, ContinuousOn (f i) S) → ContinuousOn (fun x => ∑ i ∈ s, f i x) S
```

### `DPTheory.HG08.schattenInfNorm_le_schattenNorm` (`theorem`, L31362)

```lean
theorem DPTheory.HG08.schattenInfNorm_le_schattenNorm :
∀ {m b : ℕ} {p : ℝ},
  0 < p →
    ∀ (X : Matrix (Fin m) (Fin b) ℝ),
      DPTheory.HG08.schattenInfNorm X ≤ DPTheory.HG08.schattenNorm p X
```

### `DPTheory.HG08.abs_entry_le_schattenInfNorm` (`theorem`, L31367)

```lean
theorem DPTheory.HG08.abs_entry_le_schattenInfNorm :
∀ {m b : ℕ} (X : Matrix (Fin m) (Fin b) ℝ) (r : Fin m) (c : Fin b),
  |X r c| ≤ DPTheory.HG08.schattenInfNorm X
```

### `DPTheory.HG08.matUnitBall_convex` (`theorem`, L31410)

```lean
theorem DPTheory.HG08.matUnitBall_convex :
∀ {m b : ℕ} {p : ℝ}, 1 ≤ p → Convex ℝ (DPTheory.HG08.matUnitBall m b p)
```

### `DPTheory.HG08.matUnitBallVec_convex` (`theorem`, L31424)

```lean
theorem DPTheory.HG08.matUnitBallVec_convex :
∀ {m b : ℕ} {p : ℝ}, 1 ≤ p → Convex ℝ (DPTheory.HG08.matUnitBallVec m b p)
```

### `DPTheory.HG08.matUnitBall_zero_mem` (`theorem`, L31431)

```lean
theorem DPTheory.HG08.matUnitBall_zero_mem :
∀ {m b : ℕ} {p : ℝ}, 0 < p → 0 ∈ DPTheory.HG08.matUnitBall m b p
```

### `DPTheory.HG08.matUnitBallVec_zero_mem` (`theorem`, L31436)

```lean
theorem DPTheory.HG08.matUnitBallVec_zero_mem :
∀ {m b : ℕ} {p : ℝ}, 0 < p → 0 ∈ DPTheory.HG08.matUnitBallVec m b p
```

### `DPTheory.HG08.matUnitBall_isClosed` (`theorem`, L31441)

```lean
theorem DPTheory.HG08.matUnitBall_isClosed :
∀ {m b : ℕ} {p : ℝ}, 1 ≤ p → IsClosed (DPTheory.HG08.matUnitBall m b p)
```

### `DPTheory.HG08.matUnitBallVec_isClosed` (`theorem`, L31445)

```lean
theorem DPTheory.HG08.matUnitBallVec_isClosed :
∀ {m b : ℕ} {p : ℝ}, 1 ≤ p → IsClosed (DPTheory.HG08.matUnitBallVec m b p)
```

### `DPTheory.HG08.matUnitBallVec_subset_cube` (`theorem`, L31449)

```lean
theorem DPTheory.HG08.matUnitBallVec_subset_cube :
∀ {m b : ℕ} {p : ℝ},
  1 ≤ p → DPTheory.HG08.matUnitBallVec m b p ⊆ Set.univ.pi fun x => Set.Icc (-1) 1
```

### `DPTheory.HG08.matUnitBallVec_isCompact` (`theorem`, L31461)

```lean
theorem DPTheory.HG08.matUnitBallVec_isCompact :
∀ {m b : ℕ} {p : ℝ}, 1 ≤ p → IsCompact (DPTheory.HG08.matUnitBallVec m b p)
```

### `DPTheory.HG08.matBallMeasure_isFiniteMeasure` (`theorem`, L31466)

```lean
theorem DPTheory.HG08.matBallMeasure_isFiniteMeasure :
∀ {m b : ℕ} {p : ℝ}, 1 ≤ p → MeasureTheory.IsFiniteMeasure (DPTheory.HG08.matBallMeasure m b p)
```

### `DPTheory.HG08.matBallMeasure_univ_ne_zero` (`theorem`, L31478)

```lean
theorem DPTheory.HG08.matBallMeasure_univ_ne_zero :
∀ {m b : ℕ} {p : ℝ}, 1 ≤ m → 1 ≤ b → 2 ≤ p → (DPTheory.HG08.matBallMeasure m b p) Set.univ ≠ 0
```

### `DPTheory.HG08.gibbsMeasure_matBall_ae_mem` (`theorem`, L31515)

```lean
theorem DPTheory.HG08.gibbsMeasure_matBall_ae_mem :
∀ {m b : ℕ} {p k : ℝ},
  1 ≤ p →
    ∀ (V : (Fin (m * b) → ℝ) → ℝ),
      ∀ᵐ (v : Fin (m * b) → ℝ) ∂DPTheory.HG08.gibbsMeasure (DPTheory.HG08.matBallMeasure m b p) k V,
        v ∈ DPTheory.HG08.matUnitBallVec m b p
```

### `DPTheory.HG08.gibbsPartition_matBall_contraction` (`theorem`, L31527)

```lean
theorem DPTheory.HG08.gibbsPartition_matBall_contraction :
∀ {m b : ℕ} {p k : ℝ},
  1 ≤ p →
    0 < k →
      ∀ {V : (Fin (m * b) → ℝ) → ℝ},
        Measurable V →
          ∀ {B : ℝ},
            (∀ (x : Fin (m * b) → ℝ), |V x| ≤ B) →
              ConvexOn ℝ (DPTheory.HG08.matUnitBallVec m b p) V →
                ∀ {x₀ : Fin (m * b) → ℝ},
                  x₀ ∈ DPTheory.HG08.matUnitBallVec m b p →
                    V x₀ = 0 →
                      (∀ x ∈ DPTheory.HG08.matUnitBallVec m b p, 0 ≤ V x) →
                        ∀ (t : ℝ),
                          0 < t →
                            t ≤ 1 →
                              t ^ ↑(m * b) *
                                  DPTheory.HG08.gibbsPartition (DPTheory.HG08.matBallMeasure m b p)
                                    (k * t) V ≤
                                DPTheory.HG08.gibbsPartition (DPTheory.HG08.matBallMeasure m b p) k
                                  V
```

### `DPTheory.HG08.gibbsMeasure_matBall_excess_le` (`theorem`, L31642)

```lean
theorem DPTheory.HG08.gibbsMeasure_matBall_excess_le :
∀ {m b : ℕ} {p k : ℝ},
  1 ≤ m →
    1 ≤ b →
      2 ≤ p →
        0 < k →
          ∀ {V : (Fin (m * b) → ℝ) → ℝ},
            Measurable V →
              ContinuousOn V (DPTheory.HG08.matUnitBallVec m b p) →
                ConvexOn ℝ (DPTheory.HG08.matUnitBallVec m b p) V →
                  ∀ {xstar : Fin (m * b) → ℝ},
                    xstar ∈ DPTheory.HG08.matUnitBallVec m b p →
                      have π := DPTheory.HG08.gibbsMeasure (DPTheory.HG08.matBallMeasure m b p) k V;
                      MeasureTheory.Integrable (fun x => V x - V xstar) π ∧
                        ∫ (x : Fin (m * b) → ℝ), V x - V xstar ∂π ≤ ↑(m * b) / k
```

### `DPTheory.HG08.matSubWeibullGibbsEq8_of_midpoint_deficit` (`theorem`, L31736)

```lean
theorem DPTheory.HG08.matSubWeibullGibbsEq8_of_midpoint_deficit :
∀ {m b : ℕ} {p k s κ : ℝ},
  1 ≤ m →
    1 ≤ b →
      2 ≤ p →
        1 < s →
          s ≤ p →
            0 < k →
              0 < κ →
                ∀ {V : (Fin (m * b) → ℝ) → ℝ},
                  Measurable V →
                    ∀ {BV : ℝ},
                      (∀ (x : Fin (m * b) → ℝ), |V x| ≤ BV) →
                        (∀ (x y : Fin (m * b) → ℝ),
                            x ∈ DPTheory.HG08.matUnitBallVec m b p →
                              y ∈ DPTheory.HG08.matUnitBallVec m b p →
                                k * V ((1 / 2) • (x + y)) ≤
                                  (k * V x + k * V y) / 2 -
                                    κ *
                                      DPTheory.HG08.schattenNorm s
                                          (DPTheory.HG08.vecToMat (x - y)) ^
                                        s) →
                          DPTheory.HG08.MatSubWeibullGibbsEq8 m b p k s κ V
```

### `DPTheory.HG08.schattenNormPow_midpoint_deficit` (`theorem`, L31953)

```lean
theorem DPTheory.HG08.schattenNormPow_midpoint_deficit :
∀ {m b : ℕ} {s : ℝ},
  2 ≤ s →
    ∀ (X Y : Matrix (Fin m) (Fin b) ℝ),
      DPTheory.HG08.schattenNormPow s ((1 / 2) • (X + Y)) ≤
        (DPTheory.HG08.schattenNormPow s X + DPTheory.HG08.schattenNormPow s Y) / 2 -
          1 / 2 ^ s * DPTheory.HG08.schattenNorm s (X - Y) ^ s
```

### `DPTheory.HG08.schattenNormPow_midpoint_le` (`theorem`, L31967)

```lean
theorem DPTheory.HG08.schattenNormPow_midpoint_le :
∀ {m b : ℕ} {q : ℝ},
  1 ≤ q →
    ∀ (X Y : Matrix (Fin m) (Fin b) ℝ),
      DPTheory.HG08.schattenNormPow q ((1 / 2) • (X + Y)) ≤
        (DPTheory.HG08.schattenNormPow q X + DPTheory.HG08.schattenNormPow q Y) / 2
```

### `DPTheory.HG08.matGibbs_renyiDiv_of_subWeibull_eq8` (`theorem`, L31985)

```lean
theorem DPTheory.HG08.matGibbs_renyiDiv_of_subWeibull_eq8 :
∀ {m b : ℕ} {p s ε δ n : ℝ},
  1 ≤ m →
    1 ≤ b →
      2 ≤ p →
        2 ≤ s →
          s ≤ p →
            0 < ε →
              0 < δ →
                1 ≤ Real.log (1 / δ) →
                  0 < n →
                    ∀ {V V' : (Fin (m * b) → ℝ) → ℝ},
                      Measurable V →
                        Measurable V' →
                          ∀ {BV BV' : ℝ},
                            (∀ (x : Fin (m * b) → ℝ), |V x| ≤ BV) →
                              (∀ (x : Fin (m * b) → ℝ), |V' x| ≤ BV') →
                                (∀ (x y : Fin (m * b) → ℝ),
                                    x ∈ DPTheory.HG08.matUnitBallVec m b p →
                                      y ∈ DPTheory.HG08.matUnitBallVec m b p →
                                        |n / 2 * (V x - V' x) - n / 2 * (V y - V' y)| ≤
                                          DPTheory.HG08.schattenNorm s
                                            (DPTheory.HG08.vecToMat (x - y))) →
                                  have D := ↑(m * b);
                                  have H := Real.log (1 / δ);
                                  have Rs := ↑m ^ (1 / s - 1 / p);
                                  have Bs := D ^ (1 - 1 / s) * H ^ (1 / s) * Rs / (n * ε);
                                  have k := D / (1000 * Bs);
                                  have κ := k * Bs / (2 ^ s * Rs ^ s);
                                  DPTheory.HG08.MatSubWeibullGibbsEq8 m b p k s κ V' →
                                    ∀ (α : ℝ),
                                      1 < α →
                                        DPTheory.renyiDiv α
                                            (DPTheory.HG08.gibbsMeasure
                                              (DPTheory.HG08.matBallMeasure m b p) k V)
                                            (DPTheory.HG08.gibbsMeasure
                                              (DPTheory.HG08.matBallMeasure m b p) k V') ≤
                                          ENNReal.ofReal
                                            (8 * α ^ DPTheory.HG08.dualExp s *
                                                  ε ^ DPTheory.HG08.dualExp s /
                                                (1000 * H ^ (DPTheory.HG08.dualExp s - 1)) /
                                              (α - 1))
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

### `DPTheory.HG08.matGibbs_neighbor_lip_stability_of_subWeibull_eq8` (`theorem`, L32268)

```lean
theorem DPTheory.HG08.matGibbs_neighbor_lip_stability_of_subWeibull_eq8 :
∀ {m b : ℕ} {p l n k : ℝ},
  1 ≤ m →
    1 ≤ b →
      2 ≤ p →
        2 ≤ l →
          l ≤ p →
            0 < n →
              0 < k →
                ∀ {V V' : (Fin (m * b) → ℝ) → ℝ},
                  Measurable V →
                    Measurable V' →
                      ∀ {BV BV' : ℝ},
                        (∀ (x : Fin (m * b) → ℝ), |V x| ≤ BV) →
                          (∀ (x : Fin (m * b) → ℝ), |V' x| ≤ BV') →
                            (∀ (x y : Fin (m * b) → ℝ),
                                x ∈ DPTheory.HG08.matUnitBallVec m b p →
                                  y ∈ DPTheory.HG08.matUnitBallVec m b p →
                                    |n / 2 * (V' x - V x) - n / 2 * (V' y - V y)| ≤
                                      DPTheory.HG08.schattenNorm l
                                        (DPTheory.HG08.vecToMat (x - y))) →
                              have Rl := ↑m ^ (1 / l - 1 / p);
                              have N := Rl * n ^ (-(1 / l));
                              have κ := k * N / (2 ^ l * Rl ^ l);
                              DPTheory.HG08.MatSubWeibullGibbsEq8 m b p k l κ V →
                                DPTheory.HG08.MatSubWeibullGibbsEq8 m b p k l κ V' →
                                  ∀ (f : (Fin (m * b) → ℝ) → ℝ),
                                    Measurable f →
                                      (∀ (x y : Fin (m * b) → ℝ),
                                          x ∈ DPTheory.HG08.matUnitBallVec m b p →
                                            y ∈ DPTheory.HG08.matUnitBallVec m b p →
                                              |f x - f y| ≤
                                                DPTheory.HG08.schattenNorm l
                                                  (DPTheory.HG08.vecToMat (x - y))) →
                                        |∫ (x : Fin (m * b) → ℝ),
                                                f
                                                  x ∂DPTheory.HG08.gibbsMeasure
                                                  (DPTheory.HG08.matBallMeasure m b p) k V -
                                              ∫ (x : Fin (m * b) → ℝ),
                                                f
                                                  x ∂DPTheory.HG08.gibbsMeasure
                                                  (DPTheory.HG08.matBallMeasure m b p) k V'| ≤
                                          4 * N
```

### `DPTheory.HG08.matGibbsLinearBranch_erm_and_sco` (`theorem`, L32458)

```lean
theorem DPTheory.HG08.matGibbsLinearBranch_erm_and_sco :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] [inst_1 : DecidableEq Z] {m b n : ℕ} {p s l ε δ : ℝ},
  1 ≤ m →
    1 ≤ b →
      1 ≤ n →
        2 ≤ p →
          2 ≤ s →
            s ≤ p →
              2 ≤ l →
                l ≤ p →
                  0 < ε →
                    ε ≤ 1 →
                      0 < δ →
                        1 ≤ Real.log (1 / δ) →
                          ∀ (loss : Z → Matrix (Fin m) (Fin b) ℝ → ℝ),
                            Measurable (Function.uncurry loss) →
                              (∀ (z : Z) (X Y : Matrix (Fin m) (Fin b) ℝ),
                                  DPTheory.HG08.schattenNorm p X ≤ 1 →
                                    DPTheory.HG08.schattenNorm p Y ≤ 1 →
                                      |loss z X - loss z Y| ≤
                                        DPTheory.HG08.schattenNorm p (X - Y)) →
                                (∀ (z : Z), ConvexOn ℝ (DPTheory.HG08.matUnitBall m b p) (loss z)) →
                                  (∀ (z : Z), loss z 0 = 0) →
                                    ∀ (useSCO : Bool),
                                      have D := ↑(m * b);
                                      have H := Real.log (1 / δ);
                                      have Rs := ↑m ^ (1 / s - 1 / p);
                                      have Rl := ↑m ^ (1 / l - 1 / p);
                                      have Bs := D ^ (1 - 1 / s) * H ^ (1 / s) * Rs / (↑n * ε);
                                      have Nreg :=
                                        if useSCO = true then Rl * ↑n ^ (-(1 / l)) else 0;
                                      have k := D / (1000 * Bs);
                                      have V :=
                                        DPTheory.HG08.matGibbsLinearPotential p s l Bs Nreg loss;
                                      have M := fun S =>
                                        DPTheory.HG08.matGibbsMeasure m b p k (V S);
                                      DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ ∧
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
                                                    1001 * Bs + Nreg) ∧
                                            (useSCO = true →
                                              ∀ (D_dist : MeasureTheory.Measure Z)
                                                [MeasureTheory.IsProbabilityMeasure D_dist]
                                                (Xstar : Matrix (Fin m) (Fin b) ℝ),
                                                DPTheory.HG08.schattenNorm p Xstar ≤ 1 →
                                                  have Pn :=
                                                    MeasureTheory.Measure.pi fun x => D_dist;
                                                  ∫ (S : Fin n → Z),
                                                      ∫ (z : Z),
                                                          ∫ (X : Matrix (Fin m) (Fin b) ℝ),
                                                            loss z X ∂M S ∂D_dist -
                                                        ∫ (z : Z), loss z Xstar ∂D_dist ∂Pn ≤
                                                    1001 * Bs + 5 * (Rl * ↑n ^ (-(1 / l))))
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

### `DPTheory.HG08.schattenNorm_one_sub_spectralClip_eq` (`theorem`, L33459)

```lean
theorem DPTheory.HG08.schattenNorm_one_sub_spectralClip_eq :
∀ {m b : ℕ} {t : ℝ},
  0 ≤ t →
    ∀ (G : Matrix (Fin m) (Fin b) ℝ),
      DPTheory.HG08.schattenNorm 1 (G - DPTheory.HG08.spectralClip t G) =
        ∑ i, max 0 (DPTheory.HG08.singularVal G i - t)
```

### `DPTheory.HG08.frobNormSq_spectralClip_sub_le` (`theorem`, L33517)

```lean
theorem DPTheory.HG08.frobNormSq_spectralClip_sub_le :
∀ {m b : ℕ} {t : ℝ},
  0 ≤ t →
    ∀ (G₁ G₂ : Matrix (Fin m) (Fin b) ℝ),
      DPTheory.HG08.frobNormSq (DPTheory.HG08.spectralClip t G₁ - DPTheory.HG08.spectralClip t G₂) ≤
        DPTheory.HG08.frobNormSq (G₁ - G₂)
```

### `DPTheory.HG08.continuous_spectralClip` (`theorem`, L33611)

```lean
theorem DPTheory.HG08.continuous_spectralClip :
∀ {m b : ℕ} {t : ℝ}, 0 ≤ t → Continuous (DPTheory.HG08.spectralClip t)
```

### `DPTheory.HG08.continuous_matUnflattenBlock` (`theorem`, L33693)

```lean
theorem DPTheory.HG08.continuous_matUnflattenBlock :
∀ {m b : ℕ} (h p : ℝ), Continuous (DPTheory.HG08.matUnflattenBlock h p)
```

### `DPTheory.HG08.continuous_matBlockSum` (`theorem`, L33698)

```lean
theorem DPTheory.HG08.continuous_matBlockSum :
∀ {m b L : ℕ}, Continuous DPTheory.HG08.matBlockSum
```

### `DPTheory.HG08.continuous_matBlockTailSum` (`theorem`, L33706)

```lean
theorem DPTheory.HG08.continuous_matBlockTailSum :
∀ {m b L : ℕ}, Continuous DPTheory.HG08.matBlockTailSum
```

### `DPTheory.HG08.continuous_matLiftedIP` (`theorem`, L33718)

```lean
theorem DPTheory.HG08.continuous_matLiftedIP :
∀ {m b L : ℕ}, Continuous fun q => DPTheory.HG08.matLiftedIP q.1 q.2
```

### `DPTheory.HG08.continuous_matBlockNormSq` (`theorem`, L33730)

```lean
theorem DPTheory.HG08.continuous_matBlockNormSq :
∀ {m b : ℕ} {h p : ℝ}, 2 ≤ p → Continuous (DPTheory.HG08.matBlockNormSq h p)
```

### `DPTheory.HG08.continuous_matLiftedPenalty_joint` (`theorem`, L33744)

```lean
theorem DPTheory.HG08.continuous_matLiftedPenalty_joint :
∀ {m b : ℕ} {h p a : ℝ},
  2 ≤ p → ∀ (j : ℕ), Continuous fun q => DPTheory.HG08.matLiftedPenalty h p a j q.1 q.2
```

### `DPTheory.HG08.continuous_matLiftedPenalty_left` (`theorem`, L33761)

```lean
theorem DPTheory.HG08.continuous_matLiftedPenalty_left :
∀ {m b : ℕ} {h p a : ℝ},
  2 ≤ p →
    ∀ (j : ℕ) (C : DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p)),
      Continuous fun X => DPTheory.HG08.matLiftedPenalty h p a j C X
```

### `DPTheory.HG08.continuous_matLiftedPenalty_right` (`theorem`, L33771)

```lean
theorem DPTheory.HG08.continuous_matLiftedPenalty_right :
∀ {m b : ℕ} {h p a : ℝ},
  2 ≤ p →
    ∀ (j : ℕ) (Y : DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p)),
      Continuous fun C => DPTheory.HG08.matLiftedPenalty h p a j C Y
```

### `DPTheory.HG08.matBlockNormSq_nonneg` (`theorem`, L33781)

```lean
theorem DPTheory.HG08.matBlockNormSq_nonneg :
∀ {m b : ℕ} {h p : ℝ},
  0 < h →
    0 < ↑m →
      ∀ (X : DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p)),
        0 ≤ DPTheory.HG08.matBlockNormSq h p X
```

### `DPTheory.HG08.matBlockNorm_nonneg` (`theorem`, L33788)

```lean
theorem DPTheory.HG08.matBlockNorm_nonneg :
∀ {m b : ℕ} (h p : ℝ) (X : DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p)),
  0 ≤ DPTheory.HG08.matBlockNorm h p X
```

### `DPTheory.HG08.matLiftedFeasibleSet_zero_mem` (`theorem`, L33791)

```lean
theorem DPTheory.HG08.matLiftedFeasibleSet_zero_mem :
∀ {m b : ℕ} {h p : ℝ}, 0 < h → 0 < ↑m → 2 ≤ p → 0 ∈ DPTheory.HG08.MatrixLiftedFeasibleSet m b h p
```

### `DPTheory.HG08.matLiftedFeasibleSet_isClosed` (`theorem`, L33810)

```lean
theorem DPTheory.HG08.matLiftedFeasibleSet_isClosed :
∀ {m b : ℕ} {h p : ℝ}, 2 ≤ p → IsClosed (DPTheory.HG08.MatrixLiftedFeasibleSet m b h p)
```

### `DPTheory.HG08.matLiftedFeasibleSet_isCompact` (`theorem`, L33838)

```lean
theorem DPTheory.HG08.matLiftedFeasibleSet_isCompact :
∀ {m b : ℕ} {h p : ℝ},
  0 < h → 0 < ↑m → 2 ≤ p → IsCompact (DPTheory.HG08.MatrixLiftedFeasibleSet m b h p)
```

### `DPTheory.HG08.matBlockNormSq_le_nine_on_K` (`theorem`, L33850)

```lean
theorem DPTheory.HG08.matBlockNormSq_le_nine_on_K :
∀ {m b : ℕ} {h p : ℝ},
  0 < h →
    h ≤ ↑m →
      2 ≤ p →
        ∀ {X : DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p)},
          X ∈ DPTheory.HG08.MatrixLiftedFeasibleSet m b h p → DPTheory.HG08.matBlockNormSq h p X ≤ 9
```

### `DPTheory.HG08.abs_matLiftedIP_le_matDualBlockNorm_mul` (`theorem`, L33873)

```lean
theorem DPTheory.HG08.abs_matLiftedIP_le_matDualBlockNorm_mul :
∀ {m b : ℕ} {h p : ℝ},
  0 < h →
    0 < ↑m →
      2 ≤ p →
        ∀ (G X : DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p)),
          |DPTheory.HG08.matLiftedIP G X| ≤
            DPTheory.HG08.matDualBlockNorm h p G * DPTheory.HG08.matBlockNorm h p X
```

### `DPTheory.HG08.matLifted_tail_interp_eq3` (`theorem`, L33916)

```lean
theorem DPTheory.HG08.matLifted_tail_interp_eq3 :
∀ {m b : ℕ} {h p : ℝ},
  0 < h →
    h ≤ ↑m →
      2 ≤ p →
        ∀ {X Y : DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p)},
          X ∈ DPTheory.HG08.MatrixLiftedFeasibleSet m b h p →
            Y ∈ DPTheory.HG08.MatrixLiftedFeasibleSet m b h p →
              DPTheory.HG08.schattenNormPow p (DPTheory.HG08.matBlockTailSum (X - Y)) ≤
                32 ^ p * (↑m / h) * DPTheory.HG08.matBlockNorm h p (X - Y) ^ DPTheory.HG08.auxR p
```

### `DPTheory.HG08.matLiftedPenalty_midpoint_growth` (`theorem`, L34091)

```lean
theorem DPTheory.HG08.matLiftedPenalty_midpoint_growth :
∀ {m b : ℕ} {h p a : ℝ},
  0 < h →
    0 < ↑m →
      2 ≤ p →
        0 ≤ a →
          ∀ (j : ℕ) (C X Y : DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p)),
            (DPTheory.HG08.matLiftedPenalty h p a j C X +
                    DPTheory.HG08.matLiftedPenalty h p a j C Y) /
                  2 -
                DPTheory.HG08.matLiftedPenalty h p a j C ((1 / 2) • (X + Y)) ≥
              a * 256 ^ j / (4 * (↑(DPTheory.HG08.smoothV p) - 1)) *
                  DPTheory.HG08.matBlockNormSq h p (X - Y) +
                a * 4 ^ j * (h / ↑m) * 32 ^ (-p) *
                  DPTheory.HG08.schattenNormPow p ((1 / 2) • DPTheory.HG08.matBlockTailSum (X - Y))
```

### `DPTheory.HG08.matLiftedPenalty_midpoint_head_tail` (`theorem`, L34198)

```lean
theorem DPTheory.HG08.matLiftedPenalty_midpoint_head_tail :
∀ {m b : ℕ} {h p a : ℝ},
  0 < h →
    0 < ↑m →
      2 ≤ p →
        0 ≤ a →
          ∀ (j : ℕ) (C X Y : DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p)),
            have A := a * 256 ^ j / h ^ (1 - 2 / p);
            have Cc := a * 4 ^ j * (h / ↑m) * 32 ^ (-p);
            (DPTheory.HG08.matLiftedPenalty h p a j C X +
                    DPTheory.HG08.matLiftedPenalty h p a j C Y) /
                  2 -
                DPTheory.HG08.matLiftedPenalty h p a j C ((1 / 2) • (X + Y)) ≥
              A / 4 * DPTheory.HG08.schattenNorm 2 ((X - Y) 0) ^ 2 +
                2 ^ (-p) * Cc *
                  DPTheory.HG08.schattenNorm p (DPTheory.HG08.matBlockTailSum (X - Y)) ^ p
```

### `DPTheory.HG08.convex_matLiftedPenalty_finset` (`theorem`, L34297)

```lean
theorem DPTheory.HG08.convex_matLiftedPenalty_finset :
∀ {m b : ℕ} {h p a : ℝ},
  0 < h →
    0 < ↑m →
      2 ≤ p →
        0 ≤ a →
          ∀ (j : ℕ) (C : DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p))
            {ι : Type u_1} (s : Finset ι) (w : ι → ℝ)
            (X : ι → DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p)),
            (∀ i ∈ s, 0 ≤ w i) →
              ∑ i ∈ s, w i = 1 →
                DPTheory.HG08.matLiftedPenalty h p a j C (∑ i ∈ s, w i • X i) ≤
                  ∑ i ∈ s, w i * DPTheory.HG08.matLiftedPenalty h p a j C (X i)
```

### `DPTheory.HG08.matDualBlockNormSq_sub_le` (`theorem`, L34381)

```lean
theorem DPTheory.HG08.matDualBlockNormSq_sub_le :
∀ {m b : ℕ} {h p : ℝ},
  0 < h →
    0 < ↑m →
      2 ≤ p →
        ∀ (U W : DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p)),
          DPTheory.HG08.matDualBlockNormSq h p (U - W) ≤
            2 * DPTheory.HG08.matDualBlockNormSq h p U + 2 * DPTheory.HG08.matDualBlockNormSq h p W
```

### `DPTheory.HG08.matDualBlockNormSq_weightedAvg_le` (`theorem`, L34408)

```lean
theorem DPTheory.HG08.matDualBlockNormSq_weightedAvg_le :
∀ {m b : ℕ} {h p : ℝ},
  0 < h →
    0 < ↑m →
      2 ≤ p →
        ∀ {ι : Type u_1} (s : Finset ι) (w : ι → ℝ)
          (G : ι → DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p)),
          (∀ k ∈ s, 0 ≤ w k) →
            ∑ k ∈ s, w k = 1 →
              DPTheory.HG08.matDualBlockNormSq h p (∑ k ∈ s, w k • G k) ≤
                ∑ k ∈ s, w k * DPTheory.HG08.matDualBlockNormSq h p (G k)
```

### `DPTheory.HG08.exists_matFTRLMinimizer` (`theorem`, L34443)

```lean
theorem DPTheory.HG08.exists_matFTRLMinimizer :
∀ {m b : ℕ} {h p a : ℝ},
  0 < h →
    0 < ↑m →
      2 ≤ p →
        ∀ (j : ℕ) (G C : DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p)),
          ∃ X ∈ DPTheory.HG08.MatrixLiftedFeasibleSet m b h p,
            ∀ Z ∈ DPTheory.HG08.MatrixLiftedFeasibleSet m b h p,
              DPTheory.HG08.matFTRLObj h p a j G C X ≤ DPTheory.HG08.matFTRLObj h p a j G C Z
```

### `DPTheory.HG08.matFTRLMinimizer_spec` (`theorem`, L34465)

```lean
theorem DPTheory.HG08.matFTRLMinimizer_spec :
∀ {m b : ℕ} {h p a : ℝ},
  0 < h →
    0 < ↑m →
      2 ≤ p →
        ∀ (j : ℕ) (G C : DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p)),
          DPTheory.HG08.matFTRLMinimizer h p a j G C ∈
              DPTheory.HG08.MatrixLiftedFeasibleSet m b h p ∧
            ∀ Z ∈ DPTheory.HG08.MatrixLiftedFeasibleSet m b h p,
              DPTheory.HG08.matFTRLObj h p a j G C (DPTheory.HG08.matFTRLMinimizer h p a j G C) ≤
                DPTheory.HG08.matFTRLObj h p a j G C Z
```

### `DPTheory.HG08.matBlockNormSq_eq_zero_iff` (`theorem`, L34474)

```lean
theorem DPTheory.HG08.matBlockNormSq_eq_zero_iff :
∀ {m b : ℕ} {h p : ℝ},
  0 < h →
    0 < ↑m →
      2 ≤ p →
        ∀ (U : DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p)),
          DPTheory.HG08.matBlockNormSq h p U = 0 ↔ U = 0
```

### `DPTheory.HG08.matFTRLMinimizer_unique` (`theorem`, L34506)

```lean
theorem DPTheory.HG08.matFTRLMinimizer_unique :
∀ {m b : ℕ} {h p a : ℝ},
  0 < h →
    0 < ↑m →
      2 ≤ p →
        0 < a →
          ∀ (j : ℕ) (G C Y : DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p)),
            Y ∈ DPTheory.HG08.MatrixLiftedFeasibleSet m b h p →
              (∀ Z ∈ DPTheory.HG08.MatrixLiftedFeasibleSet m b h p,
                  DPTheory.HG08.matFTRLObj h p a j G C Y ≤ DPTheory.HG08.matFTRLObj h p a j G C Z) →
                Y = DPTheory.HG08.matFTRLMinimizer h p a j G C
```

### `DPTheory.HG08.continuous_matFTRLMinimizer` (`theorem`, L34542)

```lean
theorem DPTheory.HG08.continuous_matFTRLMinimizer :
∀ {m b : ℕ} {h p a : ℝ},
  0 < h →
    0 < ↑m →
      2 ≤ p → 0 < a → ∀ (j : ℕ), Continuous fun q => DPTheory.HG08.matFTRLMinimizer h p a j q.1 q.2
```

### `DPTheory.HG08.continuous_matFTRLWeightedAvgGrad` (`theorem`, L34583)

```lean
theorem DPTheory.HG08.continuous_matFTRLWeightedAvgGrad :
∀ {m b : ℕ} (h p : ℝ) (t : ℕ), Continuous (DPTheory.HG08.matFTRLWeightedAvgGrad h p t)
```

### `DPTheory.HG08.continuous_matFTRLIterate_joint` (`theorem`, L34607)

```lean
theorem DPTheory.HG08.continuous_matFTRLIterate_joint :
∀ {m b : ℕ} {h p a : ℝ},
  0 < h →
    0 < ↑m →
      2 ≤ p →
        0 < a → ∀ (j t : ℕ), Continuous fun q => DPTheory.HG08.matFTRLIterate h p a j q.1 t q.2
```

### `DPTheory.HG08.continuous_matFTRLIterate_fixed` (`theorem`, L34623)

```lean
theorem DPTheory.HG08.continuous_matFTRLIterate_fixed :
∀ {m b : ℕ} {h p a : ℝ},
  0 < h →
    0 < ↑m →
      2 ≤ p →
        0 < a →
          ∀ (j t : ℕ) (C : DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p)),
            Continuous (DPTheory.HG08.matFTRLIterate h p a j C t)
```

### `DPTheory.HG08.continuous_matFTRLRelease_joint` (`theorem`, L34651)

```lean
theorem DPTheory.HG08.continuous_matFTRLRelease_joint :
∀ {m b : ℕ} {h p a : ℝ},
  0 < h →
    0 < ↑m →
      2 ≤ p →
        0 < a → ∀ (j T : ℕ), Continuous fun q => DPTheory.HG08.matFTRLRelease h p a j q.1 T q.2
```

### `DPTheory.HG08.continuous_matFTRLRelease_fixed` (`theorem`, L34676)

```lean
theorem DPTheory.HG08.continuous_matFTRLRelease_fixed :
∀ {m b : ℕ} {h p a : ℝ},
  0 < h →
    0 < ↑m →
      2 ≤ p →
        0 < a →
          ∀ (j T : ℕ) (C : DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p)),
            Continuous (DPTheory.HG08.matFTRLRelease h p a j C T)
```

### `DPTheory.HG08.matFTRLRelease_mem_of_pos` (`theorem`, L34688)

```lean
theorem DPTheory.HG08.matFTRLRelease_mem_of_pos :
∀ {m b T : ℕ} {h p a : ℝ},
  0 < h →
    0 < ↑m →
      2 ≤ p →
        ∀ (j : ℕ),
          1 ≤ T →
            ∀ (C : DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p))
              (tr : Fin T → Fin (DPTheory.HG08.flatMatBlockDim m b h p) → ℝ),
              DPTheory.HG08.matFTRLRelease h p a j C T tr ∈
                DPTheory.HG08.MatrixLiftedFeasibleSet m b h p
```

### `DPTheory.HG08.matFTRL_weighted_regret_bound` (`theorem`, L34710)

```lean
theorem DPTheory.HG08.matFTRL_weighted_regret_bound :
∀ {m b T : ℕ} {h p lam : ℝ},
  0 < h →
    0 < ↑m →
      2 ≤ p →
        0 < lam →
          1 ≤ T →
            ∀ {K : Set (DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p))},
              Convex ℝ K →
                ∀ {Q : DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p) → ℝ},
                  (∀ (U V : DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p)),
                      (Q U + Q V) / 2 - Q ((1 / 2) • (U + V)) ≥
                        lam / 4 * DPTheory.HG08.matBlockNormSq h p (U - V)) →
                    ∀
                      (g x :
                        ℕ → DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p)),
                      (∀ (t : ℕ), x t ∈ K) →
                        (∀ (t : ℕ),
                            ∀ Z ∈ K,
                              have W_t := ∑ s ∈ Finset.range t, ↑(s + 1);
                              have gbar :=
                                if W_t = 0 then 0
                                else (1 / W_t) • ∑ s ∈ Finset.range t, ↑(s + 1) • g s;
                              DPTheory.HG08.matLiftedIP gbar (x t) + Q (x t) ≤
                                DPTheory.HG08.matLiftedIP gbar Z + Q Z) →
                          (∀ (t : ℕ),
                              ∀ Z ∈ K,
                                ∑ s ∈ Finset.range t,
                                    ↑(s + 1) * (DPTheory.HG08.matLiftedIP (g s) (x t) + Q (x t)) ≤
                                  ∑ s ∈ Finset.range t,
                                    ↑(s + 1) * (DPTheory.HG08.matLiftedIP (g s) Z + Q Z)) →
                            ∀
                              {y :
                                DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p)},
                              y ∈ K →
                                (∑ t ∈ Finset.range T,
                                      ↑(t + 1) *
                                        (DPTheory.HG08.matLiftedIP (g t) (x t) + Q (x t) -
                                          (DPTheory.HG08.matLiftedIP (g t) y + Q y))) /
                                    ∑ t ∈ Finset.range T, ↑(t + 1) ≤
                                  8 / (lam * ↑T) *
                                    ((∑ t ∈ Finset.range T,
                                        DPTheory.HG08.matDualBlockNormSq h p
                                          (g t -
                                            have W_t := ∑ s ∈ Finset.range t, ↑(s + 1);
                                            if W_t = 0 then 0
                                            else
                                              (1 / W_t) • ∑ s ∈ Finset.range t, ↑(s + 1) • g s)) /
                                      ↑T)
```

### `DPTheory.HG08.measurable_matrixBatchClippedGrad_ftrlQueryRule_fixed` (`theorem`, L34906)

```lean
theorem DPTheory.HG08.measurable_matrixBatchClippedGrad_ftrlQueryRule_fixed :
∀ {Z : Type u_1} {m b N : ℕ} {h p a : ℝ},
  0 < h →
    0 < ↑m →
      2 ≤ p →
        0 < a →
          ∀ (j : ℕ) (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ),
            (∀ (z : Z), Measurable (subgrad z)) →
              ∀ (C : DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p))
                (S : Fin N → Z) (k : ℕ),
                Measurable fun hist idx =>
                  have irc := (DPTheory.HG08.flatMatBlockEquiv m b h p).symm idx;
                  DPTheory.HG08.matrixBatchClippedGrad h p j (↑irc.1) subgrad S
                    (DPTheory.HG08.matFTRLQueryRule h p a j C k hist) irc.2.1 irc.2.2
```

### `DPTheory.HG08.integral_matrixBlockFTRLTranscript_step` (`theorem`, L34952)

```lean
theorem DPTheory.HG08.integral_matrixBlockFTRLTranscript_step :
∀ {Z : Type u_1} {m b N T : ℕ} {h p ε H : ℝ} (j : ℕ)
  (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ)
  (queryRule :
    (k : ℕ) → (Fin k → Fin (DPTheory.HG08.flatMatBlockDim m b h p) → ℝ) → Matrix (Fin m) (Fin b) ℝ)
  (hmeas :
    ∀ (S : Fin N → Z) (k : ℕ),
      Measurable fun hist idx =>
        have irc := (DPTheory.HG08.flatMatBlockEquiv m b h p).symm idx;
        DPTheory.HG08.matrixBatchClippedGrad h p j (↑irc.1) subgrad S (queryRule k hist) irc.2.1
          irc.2.2)
  (S : Fin N → Z) {t : ℕ} (ht : t < T)
  {Φ :
    (Fin t → Fin (DPTheory.HG08.flatMatBlockDim m b h p) → ℝ) →
      (Fin (DPTheory.HG08.flatMatBlockDim m b h p) → ℝ) → ℝ},
  Measurable (Function.uncurry Φ) →
    ∀ {B : ℝ},
      (∀ (hist : Fin t → Fin (DPTheory.HG08.flatMatBlockDim m b h p) → ℝ),
          have ν :=
            DPTheory.HG08.gaussianPi
              (fun idx =>
                have irc := (DPTheory.HG08.flatMatBlockEquiv m b h p).symm idx;
                DPTheory.HG08.matrixBatchClippedGrad h p j (↑irc.1) subgrad S (queryRule t hist)
                  irc.2.1 irc.2.2)
              (DPTheory.HG08.matBlockNoiseVarVec m b h p ε H N T j);
          MeasureTheory.Integrable (fun g => Φ hist g) ν ∧
            ∫ (g : Fin (DPTheory.HG08.flatMatBlockDim m b h p) → ℝ), ‖Φ hist g‖ ∂ν ≤ B) →
        have μ := DPTheory.HG08.matrixBlockFTRLTranscript h p ε H T j subgrad queryRule hmeas S;
        have μt :=
          DPTheory.adaptivePi
            (DPTheory.HG08.matrixBlockFTRLStepKernel h p ε H T j subgrad queryRule hmeas) t S;
        MeasureTheory.Integrable (fun tr => Φ (DPTheory.HG08.finPrefix ⋯ tr) (tr ⟨t, ht⟩)) μ ∧
          ∫ (tr : Fin T → Fin (DPTheory.HG08.flatMatBlockDim m b h p) → ℝ),
              Φ (DPTheory.HG08.finPrefix ⋯ tr) (tr ⟨t, ht⟩) ∂μ =
            ∫ (hist : Fin t → Fin (DPTheory.HG08.flatMatBlockDim m b h p) → ℝ),
              ∫ (g : Fin (DPTheory.HG08.flatMatBlockDim m b h p) → ℝ),
                Φ hist
                  g ∂DPTheory.HG08.gaussianPi
                  (fun idx =>
                    have irc := (DPTheory.HG08.flatMatBlockEquiv m b h p).symm idx;
                    DPTheory.HG08.matrixBatchClippedGrad h p j (↑irc.1) subgrad S (queryRule t hist)
                      irc.2.1 irc.2.2)
                  (DPTheory.HG08.matBlockNoiseVarVec m b h p ε H N T j) ∂μt
```

### `DPTheory.HG08.integral_matrixBlockFTRLTranscript_step_le` (`theorem`, L34991)

```lean
theorem DPTheory.HG08.integral_matrixBlockFTRLTranscript_step_le :
∀ {Z : Type u_1} {m b N T : ℕ} {h p ε H : ℝ} (j : ℕ)
  (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ)
  (queryRule :
    (k : ℕ) → (Fin k → Fin (DPTheory.HG08.flatMatBlockDim m b h p) → ℝ) → Matrix (Fin m) (Fin b) ℝ)
  (hmeas :
    ∀ (S : Fin N → Z) (k : ℕ),
      Measurable fun hist idx =>
        have irc := (DPTheory.HG08.flatMatBlockEquiv m b h p).symm idx;
        DPTheory.HG08.matrixBatchClippedGrad h p j (↑irc.1) subgrad S (queryRule k hist) irc.2.1
          irc.2.2)
  (S : Fin N → Z) {t : ℕ} (ht : t < T)
  {Φ :
    (Fin t → Fin (DPTheory.HG08.flatMatBlockDim m b h p) → ℝ) →
      (Fin (DPTheory.HG08.flatMatBlockDim m b h p) → ℝ) → ℝ},
  Measurable (Function.uncurry Φ) →
    ∀ {B : ℝ},
      (∀ (hist : Fin t → Fin (DPTheory.HG08.flatMatBlockDim m b h p) → ℝ),
          have ν :=
            DPTheory.HG08.gaussianPi
              (fun idx =>
                have irc := (DPTheory.HG08.flatMatBlockEquiv m b h p).symm idx;
                DPTheory.HG08.matrixBatchClippedGrad h p j (↑irc.1) subgrad S (queryRule t hist)
                  irc.2.1 irc.2.2)
              (DPTheory.HG08.matBlockNoiseVarVec m b h p ε H N T j);
          MeasureTheory.Integrable (fun g => Φ hist g) ν ∧
            ∫ (g : Fin (DPTheory.HG08.flatMatBlockDim m b h p) → ℝ), ‖Φ hist g‖ ∂ν ≤ B) →
        have μ := DPTheory.HG08.matrixBlockFTRLTranscript h p ε H T j subgrad queryRule hmeas S;
        MeasureTheory.Integrable (fun tr => Φ (DPTheory.HG08.finPrefix ⋯ tr) (tr ⟨t, ht⟩)) μ ∧
          ∫ (tr : Fin T → Fin (DPTheory.HG08.flatMatBlockDim m b h p) → ℝ),
              Φ (DPTheory.HG08.finPrefix ⋯ tr) (tr ⟨t, ht⟩) ∂μ ≤
            B
```

### `DPTheory.HG08.matFTRLPhaseTranscript_second_moment_eq5` (`theorem`, L35032)

```lean
theorem DPTheory.HG08.matFTRLPhaseTranscript_second_moment_eq5 :
∀ {Z : Type u_1} {m b n N T : ℕ} {h p ε H : ℝ} (hh1 : 1 ≤ h) (hlm : h ≤ ↑m),
  m ≤ b →
    ∀ (hp : 2 ≤ p),
      0 < ε →
        0 < H →
          1 ≤ n →
            1 ≤ N →
              1 ≤ T →
                ∀ (j : ℕ),
                  ↑n * ε = p * h * √(↑b * H) →
                    ↑n / 2 ^ (j + 2) ≤ ↑N →
                      p * ↑m ^ 2 / ((↑m / h ^ 2) ^ (1 / p)) ^ 2 ≤ ↑T →
                        ∀ (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ)
                          (hsub_m : ∀ (z : Z), Measurable (subgrad z)),
                          (∀ (z : Z) (X : Matrix (Fin m) (Fin b) ℝ),
                              DPTheory.HG08.schattenNorm (DPTheory.HG08.dualExp p) (subgrad z X) ≤
                                1) →
                            ∀
                              (C :
                                DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p))
                              (S : Fin N → Z) {t : ℕ} (ht : t < T),
                              have hh := ⋯;
                              have hm := ⋯;
                              let a := (↑m / h ^ 2) ^ (1 / p);
                              have ha := ⋯;
                              have μ :=
                                DPTheory.HG08.matFTRLPhaseTranscript hh hm hp ha ε H T j subgrad
                                  hsub_m C S;
                              MeasureTheory.Integrable
                                  (fun tr =>
                                    DPTheory.HG08.matDualBlockNormSq h p
                                      (DPTheory.HG08.matUnflattenBlock h p (tr ⟨t, ht⟩)))
                                  μ ∧
                                ∫ (tr : Fin T → Fin (DPTheory.HG08.flatMatBlockDim m b h p) → ℝ),
                                    DPTheory.HG08.matDualBlockNormSq h p
                                      (DPTheory.HG08.matUnflattenBlock h p (tr ⟨t, ht⟩)) ∂μ ≤
                                  1200000 * ↑T * a ^ 2 * 16 ^ j / p
```

### `DPTheory.HG08.abs_sub_le_schattenNorm_of_subgrad` (`theorem`, L35525)

```lean
theorem DPTheory.HG08.abs_sub_le_schattenNorm_of_subgrad :
∀ {m b : ℕ} {p : ℝ},
  1 < p →
    ∀ {f : Matrix (Fin m) (Fin b) ℝ → ℝ} {g : Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ},
      (∀ (X : Matrix (Fin m) (Fin b) ℝ),
          DPTheory.HG08.schattenNorm (DPTheory.HG08.dualExp p) (g X) ≤ 1) →
        (∀ (X Y : Matrix (Fin m) (Fin b) ℝ),
            DPTheory.HG08.schattenNorm p X ≤ 1 →
              DPTheory.HG08.schattenNorm p Y ≤ 1 → f X - f Y ≤ DPTheory.HG08.matIP (g X) (X - Y)) →
          ∀ {X Y : Matrix (Fin m) (Fin b) ℝ},
            DPTheory.HG08.schattenNorm p X ≤ 1 →
              DPTheory.HG08.schattenNorm p Y ≤ 1 →
                |f X - f Y| ≤ DPTheory.HG08.schattenNorm p (X - Y)
```

### `DPTheory.HG08.convexOn_matBall_of_subgrad` (`theorem`, L35554)

```lean
theorem DPTheory.HG08.convexOn_matBall_of_subgrad :
∀ {m b : ℕ} {p : ℝ},
  1 ≤ p →
    ∀ {f : Matrix (Fin m) (Fin b) ℝ → ℝ} {g : Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ},
      (∀ (X Y : Matrix (Fin m) (Fin b) ℝ),
          DPTheory.HG08.schattenNorm p X ≤ 1 →
            DPTheory.HG08.schattenNorm p Y ≤ 1 → f X - f Y ≤ DPTheory.HG08.matIP (g X) (X - Y)) →
        ∀ {X Y : Matrix (Fin m) (Fin b) ℝ},
          DPTheory.HG08.schattenNorm p X ≤ 1 →
            DPTheory.HG08.schattenNorm p Y ≤ 1 →
              ∀ {α β : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → f (α • X + β • Y) ≤ α * f X + β * f Y
```

### `DPTheory.HG08.convex_finset_avg_matBall` (`theorem`, L35588)

```lean
theorem DPTheory.HG08.convex_finset_avg_matBall :
∀ {m b : ℕ} {p : ℝ},
  1 ≤ p →
    ∀ {f : Matrix (Fin m) (Fin b) ℝ → ℝ} {g : Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ},
      (∀ (X Y : Matrix (Fin m) (Fin b) ℝ),
          DPTheory.HG08.schattenNorm p X ≤ 1 →
            DPTheory.HG08.schattenNorm p Y ≤ 1 → f X - f Y ≤ DPTheory.HG08.matIP (g X) (X - Y)) →
        ∀ {ι : Type u_1} (s : Finset ι) (w : ι → ℝ) (X : ι → Matrix (Fin m) (Fin b) ℝ),
          (∀ i ∈ s, 0 ≤ w i) →
            ∑ i ∈ s, w i = 1 →
              (∀ i ∈ s, DPTheory.HG08.schattenNorm p (X i) ≤ 1) →
                DPTheory.HG08.schattenNorm p (∑ i ∈ s, w i • X i) ≤ 1 ∧
                  f (∑ i ∈ s, w i • X i) ≤ ∑ i ∈ s, w i * f (X i)
```

### `DPTheory.HG08.continuousOn_matBall_of_subgrad_bdd` (`theorem`, L35629)

```lean
theorem DPTheory.HG08.continuousOn_matBall_of_subgrad_bdd :
∀ {m b : ℕ} {p : ℝ},
  1 < p →
    ∀ {f : Matrix (Fin m) (Fin b) ℝ → ℝ} {g : Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ},
      (∀ (X : Matrix (Fin m) (Fin b) ℝ),
          DPTheory.HG08.schattenNorm (DPTheory.HG08.dualExp p) (g X) ≤ 1) →
        (∀ (X Y : Matrix (Fin m) (Fin b) ℝ),
            DPTheory.HG08.schattenNorm p X ≤ 1 →
              DPTheory.HG08.schattenNorm p Y ≤ 1 → f X - f Y ≤ DPTheory.HG08.matIP (g X) (X - Y)) →
          ContinuousOn f {X | DPTheory.HG08.schattenNorm p X ≤ 1}
```

### `DPTheory.HG08.matPreTruncation_linearization_bound` (`theorem`, L35656)

```lean
theorem DPTheory.HG08.matPreTruncation_linearization_bound :
∀ {m b : ℕ} {h p : ℝ},
  0 < h →
    h ≤ ↑m →
      2 ≤ p →
        ∀ (j : ℕ) {X Y : DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p)},
          X ∈ DPTheory.HG08.MatrixLiftedFeasibleSet m b h p →
            Y ∈ DPTheory.HG08.MatrixLiftedFeasibleSet m b h p →
              ∀ {f : Matrix (Fin m) (Fin b) ℝ → ℝ} {G : Matrix (Fin m) (Fin b) ℝ},
                DPTheory.HG08.schattenNorm (DPTheory.HG08.dualExp p) G ≤ 1 →
                  f (DPTheory.HG08.matBlockSum X) - f (DPTheory.HG08.matBlockSum Y) ≤
                      DPTheory.HG08.matIP G
                        (DPTheory.HG08.matBlockSum X - DPTheory.HG08.matBlockSum Y) →
                    f (DPTheory.HG08.matBlockSum X) - f (DPTheory.HG08.matBlockSum Y) ≤
                      ∑ i,
                          DPTheory.HG08.matIP
                            (DPTheory.HG08.spectralClip
                              (DPTheory.HG08.blockClipThresh h (↑m) p j ↑i) G)
                            (X i - Y i) +
                        32 * (↑m / h ^ 2) ^ (1 / p) * 2 ^ (-2 * ↑j / p)
```

### `DPTheory.HG08.matBlockFTRLTranscript_noise_ip_zero` (`theorem`, L35696)

```lean
theorem DPTheory.HG08.matBlockFTRLTranscript_noise_ip_zero :
∀ {Z : Type u_1} {m b N T : ℕ} {h p ε H : ℝ},
  2 ≤ p →
    ∀ (j : ℕ) (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ)
      (queryRule :
        (k : ℕ) →
          (Fin k → Fin (DPTheory.HG08.flatMatBlockDim m b h p) → ℝ) → Matrix (Fin m) (Fin b) ℝ)
      (hmeas :
        ∀ (S : Fin N → Z) (k : ℕ),
          Measurable fun hist idx =>
            have irc := (DPTheory.HG08.flatMatBlockEquiv m b h p).symm idx;
            DPTheory.HG08.matrixBatchClippedGrad h p j (↑irc.1) subgrad S (queryRule k hist) irc.2.1
              irc.2.2)
      (S : Fin N → Z) {t : ℕ} (ht : t < T)
      (xRule :
        (Fin t → Fin (DPTheory.HG08.flatMatBlockDim m b h p) → ℝ) →
          DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p)),
      Measurable xRule →
        (∀ (hist : Fin t → Fin (DPTheory.HG08.flatMatBlockDim m b h p) → ℝ),
            xRule hist ∈ DPTheory.HG08.MatrixLiftedFeasibleSet m b h p) →
          ∀ {Y : DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p)},
            Y ∈ DPTheory.HG08.MatrixLiftedFeasibleSet m b h p →
              have μ :=
                DPTheory.HG08.matrixBlockFTRLTranscript h p ε H T j subgrad queryRule hmeas S;
              have meanMat := fun hist i =>
                DPTheory.HG08.matrixBatchClippedGrad h p j (↑i) subgrad S (queryRule t hist);
              MeasureTheory.Integrable
                  (fun tr =>
                    DPTheory.HG08.matLiftedIP
                      (DPTheory.HG08.matUnflattenBlock h p (tr ⟨t, ht⟩) -
                        meanMat (DPTheory.HG08.finPrefix ⋯ tr))
                      (xRule (DPTheory.HG08.finPrefix ⋯ tr) - Y))
                  μ ∧
                ∫ (tr : Fin T → Fin (DPTheory.HG08.flatMatBlockDim m b h p) → ℝ),
                    DPTheory.HG08.matLiftedIP
                      (DPTheory.HG08.matUnflattenBlock h p (tr ⟨t, ht⟩) -
                        meanMat (DPTheory.HG08.finPrefix ⋯ tr))
                      (xRule (DPTheory.HG08.finPrefix ⋯ tr) - Y) ∂μ =
                  0
```

### `DPTheory.HG08.matFTRLPhaseTranscript_noise_ip_zero` (`theorem`, L35874)

```lean
theorem DPTheory.HG08.matFTRLPhaseTranscript_noise_ip_zero :
∀ {Z : Type u_1} {m b N T : ℕ} {h p a ε H : ℝ} (hh : 0 < h) (hm : 0 < ↑m) (hp : 2 ≤ p) (ha : 0 < a)
  (j : ℕ) (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ)
  (hsub_m : ∀ (z : Z), Measurable (subgrad z))
  (C : DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p)) (S : Fin N → Z) {t : ℕ}
  (ht : t < T) {Y : DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p)},
  Y ∈ DPTheory.HG08.MatrixLiftedFeasibleSet m b h p →
    have μ := DPTheory.HG08.matFTRLPhaseTranscript hh hm hp ha ε H T j subgrad hsub_m C S;
    have meanMat := fun hist i =>
      DPTheory.HG08.matrixBatchClippedGrad h p j (↑i) subgrad S
        (DPTheory.HG08.matFTRLQueryRule h p a j C t hist);
    MeasureTheory.Integrable
        (fun tr =>
          DPTheory.HG08.matLiftedIP
            (DPTheory.HG08.matUnflattenBlock h p (tr ⟨t, ht⟩) -
              meanMat (DPTheory.HG08.finPrefix ⋯ tr))
            (DPTheory.HG08.matFTRLIterate h p a j C t (DPTheory.HG08.finPrefix ⋯ tr) - Y))
        μ ∧
      ∫ (tr : Fin T → Fin (DPTheory.HG08.flatMatBlockDim m b h p) → ℝ),
          DPTheory.HG08.matLiftedIP
            (DPTheory.HG08.matUnflattenBlock h p (tr ⟨t, ht⟩) -
              meanMat (DPTheory.HG08.finPrefix ⋯ tr))
            (DPTheory.HG08.matFTRLIterate h p a j C t (DPTheory.HG08.finPrefix ⋯ tr) - Y) ∂μ =
        0
```

### `DPTheory.HG08.matFTRLPhaseMechanism_excess_eq6` (`theorem`, L35897)

```lean
theorem DPTheory.HG08.matFTRLPhaseMechanism_excess_eq6 :
∀ {Z : Type u_1} {m b n N T : ℕ} {h p ε H : ℝ} (hh1 : 1 ≤ h) (hlm : h ≤ ↑m),
  m ≤ b →
    ∀ (hp : 2 ≤ p),
      0 < ε →
        0 < H →
          1 ≤ n →
            1 ≤ N →
              1 ≤ T →
                ∀ (j : ℕ),
                  ↑n * ε = p * h * √(↑b * H) →
                    ↑n / 2 ^ (j + 2) ≤ ↑N →
                      p * ↑m ^ 2 / ((↑m / h ^ 2) ^ (1 / p)) ^ 2 ≤ ↑T →
                        ∀ (loss : Z → Matrix (Fin m) (Fin b) ℝ → ℝ)
                          (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ)
                          (hsub_m : ∀ (z : Z), Measurable (subgrad z)),
                          (∀ (z : Z) (X : Matrix (Fin m) (Fin b) ℝ),
                              DPTheory.HG08.schattenNorm (DPTheory.HG08.dualExp p) (subgrad z X) ≤
                                1) →
                            (∀ (z : Z) (X Y : Matrix (Fin m) (Fin b) ℝ),
                                DPTheory.HG08.schattenNorm p X ≤ 1 →
                                  DPTheory.HG08.schattenNorm p Y ≤ 1 →
                                    loss z X - loss z Y ≤
                                      DPTheory.HG08.matIP (subgrad z X) (X - Y)) →
                              ∀
                                (C :
                                  DPTheory.HG08.LiftedMat m b
                                    (DPTheory.HG08.numBlockSteps h (↑m) p))
                                (S : Fin N → Z),
                                have hh := ⋯;
                                have hm := ⋯;
                                let a := (↑m / h ^ 2) ^ (1 / p);
                                have ha := ⋯;
                                have μ :=
                                  DPTheory.HG08.matFTRLPhaseMechanism hh hm hp ha ε H T j subgrad
                                    hsub_m C S;
                                have Φ := fun U =>
                                  DPTheory.HG08.matEmpLoss loss S (DPTheory.HG08.matBlockSum U) +
                                    DPTheory.HG08.matLiftedPenalty h p a j C U;
                                ∀ Y ∈ DPTheory.HG08.MatrixLiftedFeasibleSet m b h p,
                                  MeasureTheory.Integrable (fun U => Φ U - Φ Y) μ ∧
                                    ∫ (U :
                                        DPTheory.HG08.LiftedMat m b
                                          (DPTheory.HG08.numBlockSteps h (↑m) p)),
                                        Φ U - Φ Y ∂μ ≤
                                      115200032 * a * 2 ^ (-2 * ↑j / p)
```

### `DPTheory.HG08.matFTRLPhaseMechanism_proximity_eq6` (`theorem`, L36401)

```lean
theorem DPTheory.HG08.matFTRLPhaseMechanism_proximity_eq6 :
∀ {Z : Type u_1} {m b n N T : ℕ} {h p ε H : ℝ} (hh1 : 1 ≤ h) (hlm : h ≤ ↑m),
  m ≤ b →
    ∀ (hp : 2 ≤ p),
      0 < ε →
        0 < H →
          1 ≤ n →
            1 ≤ N →
              1 ≤ T →
                ∀ (j : ℕ),
                  ↑n * ε = p * h * √(↑b * H) →
                    ↑n / 2 ^ (j + 2) ≤ ↑N →
                      p * ↑m ^ 2 / ((↑m / h ^ 2) ^ (1 / p)) ^ 2 ≤ ↑T →
                        ∀ (loss : Z → Matrix (Fin m) (Fin b) ℝ → ℝ)
                          (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ)
                          (hsub_m : ∀ (z : Z), Measurable (subgrad z)),
                          (∀ (z : Z) (X : Matrix (Fin m) (Fin b) ℝ),
                              DPTheory.HG08.schattenNorm (DPTheory.HG08.dualExp p) (subgrad z X) ≤
                                1) →
                            (∀ (z : Z) (X Y : Matrix (Fin m) (Fin b) ℝ),
                                DPTheory.HG08.schattenNorm p X ≤ 1 →
                                  DPTheory.HG08.schattenNorm p Y ≤ 1 →
                                    loss z X - loss z Y ≤
                                      DPTheory.HG08.matIP (subgrad z X) (X - Y)) →
                              ∀
                                (C :
                                  DPTheory.HG08.LiftedMat m b
                                    (DPTheory.HG08.numBlockSteps h (↑m) p))
                                (S : Fin N → Z),
                                have hh := ⋯;
                                have hm := ⋯;
                                let a := (↑m / h ^ 2) ^ (1 / p);
                                have ha := ⋯;
                                have μ :=
                                  DPTheory.HG08.matFTRLPhaseMechanism hh hm hp ha ε H T j subgrad
                                    hsub_m C S;
                                have Φ := fun U =>
                                  DPTheory.HG08.matEmpLoss loss S (DPTheory.HG08.matBlockSum U) +
                                    DPTheory.HG08.matLiftedPenalty h p a j C U;
                                ∀ Yj ∈ DPTheory.HG08.MatrixLiftedFeasibleSet m b h p,
                                  (∀ Z' ∈ DPTheory.HG08.MatrixLiftedFeasibleSet m b h p,
                                      Φ Yj ≤ Φ Z') →
                                    MeasureTheory.Integrable
                                        (fun U => DPTheory.HG08.matBlockNormSq h p (U - Yj)) μ ∧
                                      ∫ (U :
                                          DPTheory.HG08.LiftedMat m b
                                            (DPTheory.HG08.numBlockSteps h (↑m) p)),
                                          DPTheory.HG08.matBlockNormSq h p (U - Yj) ∂μ ≤
                                        691200192 * p * 256 ^ (-↑j) * 2 ^ (-2 * ↑j / p)
```

### `DPTheory.HG08.matFTRLERMMechanism_probApproxDP` (`theorem`, L36536)

```lean
theorem DPTheory.HG08.matFTRLERMMechanism_probApproxDP :
∀ {T : ℕ} {Z : Type u_1} [inst : DecidableEq Z] {m b n : ℕ} {h p a : ℝ} (hh : 0 < h) (hlm : h ≤ ↑m)
  (hp : 2 ≤ p) (ha : 0 < a) {ε δ : ℝ},
  0 < ε →
    ε ≤ 1 →
      0 < δ →
        1 ≤ Real.log (1 / δ) →
          1 ≤ n →
            1 ≤ T →
              ∀ (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ)
                (hsub_m : ∀ (z : Z), Measurable (subgrad z)),
                (∀ (z : Z) (X : Matrix (Fin m) (Fin b) ℝ),
                    DPTheory.HG08.schattenNorm (DPTheory.HG08.dualExp p) (subgrad z X) ≤ 1) →
                  have hm := ⋯;
                  have M := DPTheory.HG08.matFTRLERMMechanism hh hm hp ha ε δ T subgrad hsub_m;
                  DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ ∧
                    ∀ (S : Fin n → Z),
                      ∀ᵐ (X : Matrix (Fin m) (Fin b) ℝ) ∂M S, DPTheory.HG08.schattenNorm p X ≤ 1
```

### `DPTheory.HG08.matFTRLERMMechanism_privacy_and_risk` (`theorem`, L36572)

```lean
theorem DPTheory.HG08.matFTRLERMMechanism_privacy_and_risk :
∀ {Z : Type u_1} [inst : DecidableEq Z] {m b n : ℕ} {p ε δ : ℝ} (hm1 : 1 ≤ m) (hmb : m ≤ b)
  (hn1 : 1 ≤ n) (hp : 2 ≤ p) (hε0 : 0 < ε),
  ε ≤ 1 →
    0 < δ →
      ∀ (hH1 : 1 ≤ Real.log (1 / δ)),
        p * √(↑b * Real.log (1 / δ)) ≤ ↑n * ε →
          ↑n * ε ≤ ↑m * p * √(↑b * Real.log (1 / δ)) →
            ∀ (loss : Z → Matrix (Fin m) (Fin b) ℝ → ℝ)
              (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ)
              (hsub_m : ∀ (z : Z), Measurable (subgrad z)),
              (∀ (z : Z) (X : Matrix (Fin m) (Fin b) ℝ),
                  DPTheory.HG08.schattenNorm (DPTheory.HG08.dualExp p) (subgrad z X) ≤ 1) →
                (∀ (z : Z) (X Y : Matrix (Fin m) (Fin b) ℝ),
                    DPTheory.HG08.schattenNorm p X ≤ 1 →
                      DPTheory.HG08.schattenNorm p Y ≤ 1 →
                        loss z X - loss z Y ≤ DPTheory.HG08.matIP (subgrad z X) (X - Y)) →
                  let H := Real.log (1 / δ);
                  let h := ↑n * ε / (p * √(↑b * H));
                  have hh := ⋯;
                  have hm := ⋯;
                  let a := (↑m / h ^ 2) ^ (1 / p);
                  have ha := ⋯;
                  have T := max 1 ⌈p * ↑m ^ 2 / a ^ 2⌉₊;
                  have M := DPTheory.HG08.matFTRLERMMechanism hh hm hp ha ε δ T subgrad hsub_m;
                  DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ ∧
                    (∀ (S : Fin n → Z),
                        ∀ᵐ (X : Matrix (Fin m) (Fin b) ℝ) ∂M S,
                          DPTheory.HG08.schattenNorm p X ≤ 1) ∧
                      ∀ (S : Fin n → Z) (Xstar : Matrix (Fin m) (Fin b) ℝ),
                        DPTheory.HG08.schattenNorm p Xstar ≤ 1 →
                          MeasureTheory.Integrable
                              (fun X =>
                                DPTheory.HG08.matEmpLoss loss S X -
                                  DPTheory.HG08.matEmpLoss loss S Xstar)
                              (M S) ∧
                            ∫ (X : Matrix (Fin m) (Fin b) ℝ),
                                  DPTheory.HG08.matEmpLoss loss S X -
                                    DPTheory.HG08.matEmpLoss loss S Xstar ∂M S ≤
                                115200050 * a ∧
                              115200050 * a ≤ 345600150 * (↑(m * b) * H / (↑n * ε) ^ 2) ^ (1 / p)
```

### `DPTheory.HG08.matBlockFTRLStepKernelJoint_isMarkov` (`theorem`, L36819)

```lean
theorem DPTheory.HG08.matBlockFTRLStepKernelJoint_isMarkov :
∀ {Z : Type u_1} {m b N : ℕ} {h p a : ℝ} (hh : 0 < h) (hm : 0 < ↑m) (hp : 2 ≤ p) (ha : 0 < a)
  (ε H : ℝ) (T j : ℕ) (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ)
  (hsub_m : ∀ (z : Z), Measurable (subgrad z)) (S : Fin N → Z) (t : ℕ),
  ProbabilityTheory.IsMarkovKernel
    (DPTheory.HG08.matBlockFTRLStepKernelJoint hh hm hp ha ε H T j subgrad hsub_m S t)
```

### `DPTheory.HG08.matFTRLPhaseTranscriptKernelJoint_isMarkov` (`theorem`, L36844)

```lean
theorem DPTheory.HG08.matFTRLPhaseTranscriptKernelJoint_isMarkov :
∀ {Z : Type u_1} {m b N : ℕ} {h p a : ℝ} (hh : 0 < h) (hm : 0 < ↑m) (hp : 2 ≤ p) (ha : 0 < a)
  (ε H : ℝ) (T j : ℕ) (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ)
  (hsub_m : ∀ (z : Z), Measurable (subgrad z)) (S : Fin N → Z) (t : ℕ),
  ProbabilityTheory.IsMarkovKernel
    (DPTheory.HG08.matFTRLPhaseTranscriptKernelJoint hh hm hp ha ε H T j subgrad hsub_m S t)
```

### `DPTheory.HG08.matFTRLPhaseTranscriptKernelJoint_eq` (`theorem`, L36863)

```lean
theorem DPTheory.HG08.matFTRLPhaseTranscriptKernelJoint_eq :
∀ {Z : Type u_1} {m b N : ℕ} {h p a : ℝ} (hh : 0 < h) (hm : 0 < ↑m) (hp : 2 ≤ p) (ha : 0 < a)
  (ε H : ℝ) (T j : ℕ) (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ)
  (hsub_m : ∀ (z : Z), Measurable (subgrad z)) (S : Fin N → Z)
  (C : DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p)) (t : ℕ),
  (DPTheory.HG08.matFTRLPhaseTranscriptKernelJoint hh hm hp ha ε H T j subgrad hsub_m S t) C =
    DPTheory.adaptivePi
      (DPTheory.HG08.matrixBlockFTRLStepKernel h p ε H T j subgrad
        (DPTheory.HG08.matFTRLQueryRule h p a j C) ⋯)
      t S
```

### `DPTheory.HG08.matFTRLPhaseMechanismKernel_isMarkov` (`theorem`, L36904)

```lean
theorem DPTheory.HG08.matFTRLPhaseMechanismKernel_isMarkov :
∀ {Z : Type u_1} {m b N : ℕ} {h p a : ℝ} (hh : 0 < h) (hm : 0 < ↑m) (hp : 2 ≤ p) (ha : 0 < a)
  (ε H : ℝ) (T j : ℕ) (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ)
  (hsub_m : ∀ (z : Z), Measurable (subgrad z)) (S : Fin N → Z),
  ProbabilityTheory.IsMarkovKernel
    (DPTheory.HG08.matFTRLPhaseMechanismKernel hh hm hp ha ε H T j subgrad hsub_m S)
```

### `DPTheory.HG08.matFTRLPhaseMechanismKernel_eq` (`theorem`, L36921)

```lean
theorem DPTheory.HG08.matFTRLPhaseMechanismKernel_eq :
∀ {Z : Type u_1} {m b N : ℕ} {h p a : ℝ} (hh : 0 < h) (hm : 0 < ↑m) (hp : 2 ≤ p) (ha : 0 < a)
  (ε H : ℝ) (T j : ℕ) (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ)
  (hsub_m : ∀ (z : Z), Measurable (subgrad z)) (S : Fin N → Z)
  (C : DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p)),
  (DPTheory.HG08.matFTRLPhaseMechanismKernel hh hm hp ha ε H T j subgrad hsub_m S) C =
    DPTheory.HG08.matFTRLPhaseMechanism hh hm hp ha ε H T j subgrad hsub_m C S
```

### `DPTheory.HG08.matFTRLPhaseKernel_isMarkov` (`theorem`, L36985)

```lean
theorem DPTheory.HG08.matFTRLPhaseKernel_isMarkov :
∀ {Z : Type u_1} {m b n : ℕ} {h p a : ℝ} (hh : 0 < h) (hm : 0 < ↑m) (hp : 2 ≤ p) (ha : 0 < a)
  (ε H : ℝ) (T : ℕ) (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ)
  (hsub_m : ∀ (z : Z), Measurable (subgrad z)) (j : ℕ)
  (batch : Fin (DPTheory.HG08.dyadicBatchSize n j) → Z),
  ProbabilityTheory.IsMarkovKernel
    (DPTheory.HG08.matFTRLPhaseKernel hh hm hp ha ε H T subgrad hsub_m j batch)
```

### `DPTheory.HG08.matFTRLPhaseKernel_apply_of_pos` (`theorem`, L37001)

```lean
theorem DPTheory.HG08.matFTRLPhaseKernel_apply_of_pos :
∀ {Z : Type u_1} {m b n : ℕ} {h p a : ℝ} (hh : 0 < h) (hm : 0 < ↑m) (hp : 2 ≤ p) (ha : 0 < a)
  (ε H : ℝ) (T : ℕ) (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ)
  (hsub_m : ∀ (z : Z), Measurable (subgrad z)) (j : ℕ),
  1 ≤ DPTheory.HG08.dyadicBatchSize n j →
    ∀ (batch : Fin (DPTheory.HG08.dyadicBatchSize n j) → Z)
      (hist : Fin j → DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p)),
      (DPTheory.HG08.matFTRLPhaseKernel hh hm hp ha ε H T subgrad hsub_m j batch) hist =
        DPTheory.HG08.matFTRLPhaseMechanism hh hm hp ha ε H T j subgrad hsub_m
          (if hj : 0 < j then hist ⟨j - 1, ⋯⟩ else 0) batch
```

### `DPTheory.HG08.matLocalizedFTRLMechanism_probApproxDP` (`theorem`, L37041)

```lean
theorem DPTheory.HG08.matLocalizedFTRLMechanism_probApproxDP :
∀ {Z : Type u_1} [inst : DecidableEq Z] {m b n T J : ℕ} {h p a ε δ : ℝ} (hh : 0 < h) (hlm : h ≤ ↑m)
  (hp : 2 ≤ p) (ha : 0 < a),
  0 < ε →
    ε ≤ 1 →
      0 < δ →
        1 ≤ Real.log (1 / δ) →
          1 ≤ T →
            ∀ (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ)
              (hsub_m : ∀ (z : Z), Measurable (subgrad z)),
              (∀ (z : Z) (X : Matrix (Fin m) (Fin b) ℝ),
                  DPTheory.HG08.schattenNorm (DPTheory.HG08.dualExp p) (subgrad z X) ≤ 1) →
                have hm := ⋯;
                have H := Real.log (1 / δ);
                have M :=
                  DPTheory.HG08.matLocalizedFTRLMechanism hh hm hp ha ε H T J subgrad hsub_m;
                DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ ∧
                  ∀ (S : Fin n → Z),
                    ∀ᵐ (X : Matrix (Fin m) (Fin b) ℝ) ∂M S, DPTheory.HG08.schattenNorm p X ≤ 1
```

### `DPTheory.HG08.continuousOn_matErmPhaseObj` (`theorem`, L37195)

```lean
theorem DPTheory.HG08.continuousOn_matErmPhaseObj :
∀ {Z : Type u_1} {m b N : ℕ} {h p a : ℝ},
  2 ≤ p →
    ∀ (j : ℕ) (loss : Z → Matrix (Fin m) (Fin b) ℝ → ℝ)
      (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ),
      (∀ (z : Z) (X : Matrix (Fin m) (Fin b) ℝ),
          DPTheory.HG08.schattenNorm (DPTheory.HG08.dualExp p) (subgrad z X) ≤ 1) →
        (∀ (z : Z) (X Y : Matrix (Fin m) (Fin b) ℝ),
            DPTheory.HG08.schattenNorm p X ≤ 1 →
              DPTheory.HG08.schattenNorm p Y ≤ 1 →
                loss z X - loss z Y ≤ DPTheory.HG08.matIP (subgrad z X) (X - Y)) →
          ∀ (S : Fin N → Z)
            (C : DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p)),
            ContinuousOn (DPTheory.HG08.matErmPhaseObj h p a j loss S C)
              (DPTheory.HG08.MatrixLiftedFeasibleSet m b h p)
```

### `DPTheory.HG08.exists_matErmMinimizer` (`theorem`, L37216)

```lean
theorem DPTheory.HG08.exists_matErmMinimizer :
∀ {Z : Type u_1} {m b N : ℕ} {h p a : ℝ},
  0 < h →
    0 < ↑m →
      2 ≤ p →
        0 < a →
          ∀ (j : ℕ) (loss : Z → Matrix (Fin m) (Fin b) ℝ → ℝ)
            (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ),
            (∀ (z : Z) (X : Matrix (Fin m) (Fin b) ℝ),
                DPTheory.HG08.schattenNorm (DPTheory.HG08.dualExp p) (subgrad z X) ≤ 1) →
              (∀ (z : Z) (X Y : Matrix (Fin m) (Fin b) ℝ),
                  DPTheory.HG08.schattenNorm p X ≤ 1 →
                    DPTheory.HG08.schattenNorm p Y ≤ 1 →
                      loss z X - loss z Y ≤ DPTheory.HG08.matIP (subgrad z X) (X - Y)) →
                ∀ (S : Fin N → Z)
                  (C : DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p)),
                  ∃ Y ∈ DPTheory.HG08.MatrixLiftedFeasibleSet m b h p,
                    ∀ Z' ∈ DPTheory.HG08.MatrixLiftedFeasibleSet m b h p,
                      DPTheory.HG08.matErmPhaseObj h p a j loss S C Y ≤
                        DPTheory.HG08.matErmPhaseObj h p a j loss S C Z'
```

### `DPTheory.HG08.matErmMinimizer_spec` (`theorem`, L37243)

```lean
theorem DPTheory.HG08.matErmMinimizer_spec :
∀ {Z : Type u_1} {m b N : ℕ} {h p a : ℝ},
  0 < h →
    0 < ↑m →
      2 ≤ p →
        0 < a →
          ∀ (j : ℕ) (loss : Z → Matrix (Fin m) (Fin b) ℝ → ℝ)
            (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ),
            (∀ (z : Z) (X : Matrix (Fin m) (Fin b) ℝ),
                DPTheory.HG08.schattenNorm (DPTheory.HG08.dualExp p) (subgrad z X) ≤ 1) →
              (∀ (z : Z) (X Y : Matrix (Fin m) (Fin b) ℝ),
                  DPTheory.HG08.schattenNorm p X ≤ 1 →
                    DPTheory.HG08.schattenNorm p Y ≤ 1 →
                      loss z X - loss z Y ≤ DPTheory.HG08.matIP (subgrad z X) (X - Y)) →
                ∀ (S : Fin N → Z)
                  (C : DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p)),
                  DPTheory.HG08.matErmMinimizer h p a j loss S C ∈
                      DPTheory.HG08.MatrixLiftedFeasibleSet m b h p ∧
                    ∀ Z' ∈ DPTheory.HG08.MatrixLiftedFeasibleSet m b h p,
                      DPTheory.HG08.matErmPhaseObj h p a j loss S C
                          (DPTheory.HG08.matErmMinimizer h p a j loss S C) ≤
                        DPTheory.HG08.matErmPhaseObj h p a j loss S C Z'
```

### `DPTheory.HG08.matErmPhaseObj_quadratic_growth` (`theorem`, L37259)

```lean
theorem DPTheory.HG08.matErmPhaseObj_quadratic_growth :
∀ {Z : Type u_1} {m b N : ℕ} {h p a : ℝ},
  0 < h →
    0 < ↑m →
      2 ≤ p →
        0 < a →
          1 ≤ N →
            ∀ (j : ℕ) (loss : Z → Matrix (Fin m) (Fin b) ℝ → ℝ)
              (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ),
              (∀ (z : Z) (X : Matrix (Fin m) (Fin b) ℝ),
                  DPTheory.HG08.schattenNorm (DPTheory.HG08.dualExp p) (subgrad z X) ≤ 1) →
                (∀ (z : Z) (X Y : Matrix (Fin m) (Fin b) ℝ),
                    DPTheory.HG08.schattenNorm p X ≤ 1 →
                      DPTheory.HG08.schattenNorm p Y ≤ 1 →
                        loss z X - loss z Y ≤ DPTheory.HG08.matIP (subgrad z X) (X - Y)) →
                  ∀ (S : Fin N → Z)
                    (C : DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p))
                    {U : DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p)},
                    U ∈ DPTheory.HG08.MatrixLiftedFeasibleSet m b h p →
                      have Y := DPTheory.HG08.matErmMinimizer h p a j loss S C;
                      have lam := a * 256 ^ j / (↑(DPTheory.HG08.smoothV p) - 1);
                      lam / 2 * DPTheory.HG08.matBlockNormSq h p (U - Y) ≤
                        DPTheory.HG08.matErmPhaseObj h p a j loss S C U -
                          DPTheory.HG08.matErmPhaseObj h p a j loss S C Y
```

### `DPTheory.HG08.matErmMinimizer_measurable_joint` (`theorem`, L37356)

```lean
theorem DPTheory.HG08.matErmMinimizer_measurable_joint :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {m b N : ℕ} {h p a : ℝ},
  0 < h →
    0 < ↑m →
      2 ≤ p →
        0 < a →
          1 ≤ N →
            ∀ (j : ℕ) (loss : Z → Matrix (Fin m) (Fin b) ℝ → ℝ),
              Measurable (Function.uncurry loss) →
                ∀ (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ),
                  (∀ (z : Z) (X : Matrix (Fin m) (Fin b) ℝ),
                      DPTheory.HG08.schattenNorm (DPTheory.HG08.dualExp p) (subgrad z X) ≤ 1) →
                    (∀ (z : Z) (X Y : Matrix (Fin m) (Fin b) ℝ),
                        DPTheory.HG08.schattenNorm p X ≤ 1 →
                          DPTheory.HG08.schattenNorm p Y ≤ 1 →
                            loss z X - loss z Y ≤ DPTheory.HG08.matIP (subgrad z X) (X - Y)) →
                      Measurable fun q => DPTheory.HG08.matErmMinimizer h p a j loss q.1 q.2
```

### `DPTheory.HG08.matErmMinimizer_neighbor_stability_eq7` (`theorem`, L37511)

```lean
theorem DPTheory.HG08.matErmMinimizer_neighbor_stability_eq7 :
∀ {Z : Type u_1} [inst : DecidableEq Z] {m b n N : ℕ} {h p : ℝ},
  1 ≤ h →
    h ≤ ↑m →
      h ≤ ↑n →
        2 ≤ p →
          1 ≤ N →
            ∀ (j : ℕ),
              ↑n / 2 ^ (j + 2) ≤ ↑N →
                ∀ (loss : Z → Matrix (Fin m) (Fin b) ℝ → ℝ)
                  (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ),
                  (∀ (z : Z) (X : Matrix (Fin m) (Fin b) ℝ),
                      DPTheory.HG08.schattenNorm (DPTheory.HG08.dualExp p) (subgrad z X) ≤ 1) →
                    (∀ (z : Z) (X Y : Matrix (Fin m) (Fin b) ℝ),
                        DPTheory.HG08.schattenNorm p X ≤ 1 →
                          DPTheory.HG08.schattenNorm p Y ≤ 1 →
                            loss z X - loss z Y ≤ DPTheory.HG08.matIP (subgrad z X) (X - Y)) →
                      ∀ (C : DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p))
                        {S S' : Fin N → Z},
                        DPTheory.HammingAdj S S' →
                          have a := (↑m / h ^ 2) ^ (1 / p);
                          have Y := DPTheory.HG08.matErmMinimizer h p a j loss S C;
                          have Y' := DPTheory.HG08.matErmMinimizer h p a j loss S' C;
                          DPTheory.HG08.schattenNorm p
                              (DPTheory.HG08.matBlockSum Y - DPTheory.HG08.matBlockSum Y') ≤
                            32768 * a * (128 ^ (-↑j) + 2 ^ (-↑j / (p - 1)))
```

### `DPTheory.HG08.matPopLoss_lipschitz` (`theorem`, L37816)

```lean
theorem DPTheory.HG08.matPopLoss_lipschitz :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {m b : ℕ} {p B : ℝ},
  1 < p →
    ∀ (D : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure D]
      (loss : Z → Matrix (Fin m) (Fin b) ℝ → ℝ),
      Measurable (Function.uncurry loss) →
        (∀ (z : Z), |loss z 0| ≤ B) →
          ∀ (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ),
            (∀ (z : Z) (X : Matrix (Fin m) (Fin b) ℝ),
                DPTheory.HG08.schattenNorm (DPTheory.HG08.dualExp p) (subgrad z X) ≤ 1) →
              (∀ (z : Z) (X Y : Matrix (Fin m) (Fin b) ℝ),
                  DPTheory.HG08.schattenNorm p X ≤ 1 →
                    DPTheory.HG08.schattenNorm p Y ≤ 1 →
                      loss z X - loss z Y ≤ DPTheory.HG08.matIP (subgrad z X) (X - Y)) →
                ∀ {X Y : Matrix (Fin m) (Fin b) ℝ},
                  DPTheory.HG08.schattenNorm p X ≤ 1 →
                    DPTheory.HG08.schattenNorm p Y ≤ 1 →
                      |DPTheory.HG08.matPopLoss loss D X - DPTheory.HG08.matPopLoss loss D Y| ≤
                        DPTheory.HG08.schattenNorm p (X - Y)
```

### `DPTheory.HG08.matPopLoss_bound` (`theorem`, L37845)

```lean
theorem DPTheory.HG08.matPopLoss_bound :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {m b : ℕ} {p B : ℝ},
  1 < p →
    ∀ (D : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure D]
      (loss : Z → Matrix (Fin m) (Fin b) ℝ → ℝ),
      Measurable (Function.uncurry loss) →
        (∀ (z : Z), |loss z 0| ≤ B) →
          ∀ (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ),
            (∀ (z : Z) (X : Matrix (Fin m) (Fin b) ℝ),
                DPTheory.HG08.schattenNorm (DPTheory.HG08.dualExp p) (subgrad z X) ≤ 1) →
              (∀ (z : Z) (X Y : Matrix (Fin m) (Fin b) ℝ),
                  DPTheory.HG08.schattenNorm p X ≤ 1 →
                    DPTheory.HG08.schattenNorm p Y ≤ 1 →
                      loss z X - loss z Y ≤ DPTheory.HG08.matIP (subgrad z X) (X - Y)) →
                ∀ {X : Matrix (Fin m) (Fin b) ℝ},
                  DPTheory.HG08.schattenNorm p X ≤ 1 → |DPTheory.HG08.matPopLoss loss D X| ≤ B + 1
```

### `DPTheory.HG08.matPopLoss_measurable` (`theorem`, L37871)

```lean
theorem DPTheory.HG08.matPopLoss_measurable :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {m b : ℕ} (D : MeasureTheory.Measure Z)
  [MeasureTheory.IsProbabilityMeasure D] (loss : Z → Matrix (Fin m) (Fin b) ℝ → ℝ),
  Measurable (Function.uncurry loss) → Measurable (DPTheory.HG08.matPopLoss loss D)
```

### `DPTheory.HG08.matSco_single_phase_erm_step` (`theorem`, L37880)

```lean
theorem DPTheory.HG08.matSco_single_phase_erm_step :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] [DecidableEq Z] {m b n N : ℕ} {h p B : ℝ},
  1 ≤ h →
    h ≤ ↑m →
      h ≤ ↑n →
        2 ≤ p →
          1 ≤ N →
            ∀ (j : ℕ),
              ↑n / 2 ^ (j + 2) ≤ ↑N →
                ∀ (D : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure D]
                  (loss : Z → Matrix (Fin m) (Fin b) ℝ → ℝ),
                  Measurable (Function.uncurry loss) →
                    (∀ (z : Z), |loss z 0| ≤ B) →
                      ∀ (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ),
                        (∀ (z : Z) (X : Matrix (Fin m) (Fin b) ℝ),
                            DPTheory.HG08.schattenNorm (DPTheory.HG08.dualExp p) (subgrad z X) ≤
                              1) →
                          (∀ (z : Z) (X Y : Matrix (Fin m) (Fin b) ℝ),
                              DPTheory.HG08.schattenNorm p X ≤ 1 →
                                DPTheory.HG08.schattenNorm p Y ≤ 1 →
                                  loss z X - loss z Y ≤ DPTheory.HG08.matIP (subgrad z X) (X - Y)) →
                            ∀
                              (C Y_prev :
                                DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p)),
                              Y_prev ∈ DPTheory.HG08.MatrixLiftedFeasibleSet m b h p →
                                have a := (↑m / h ^ 2) ^ (1 / p);
                                have PN := MeasureTheory.Measure.pi fun x => D;
                                ∫ (S : Fin N → Z),
                                    DPTheory.HG08.matPopLoss loss D
                                      (DPTheory.HG08.matBlockSum
                                        (DPTheory.HG08.matErmMinimizer h p a j loss S C)) ∂PN ≤
                                  DPTheory.HG08.matPopLoss loss D
                                        (DPTheory.HG08.matBlockSum Y_prev) +
                                      DPTheory.HG08.matLiftedPenalty h p a j C Y_prev +
                                    32768 * a * (128 ^ (-↑j) + 2 ^ (-↑j / (p - 1)))
```

### `DPTheory.HG08.matSco_phase_penalty_expectation_bound` (`theorem`, L38060)

```lean
theorem DPTheory.HG08.matSco_phase_penalty_expectation_bound :
∀ {Z : Type u_1} {m b n N T : ℕ} {h p ε H : ℝ} (hh1 : 1 ≤ h) (hlm : h ≤ ↑m),
  m ≤ b →
    ∀ (hp : 2 ≤ p),
      0 < ε →
        0 < H →
          1 ≤ n →
            1 ≤ N →
              1 ≤ T →
                ∀ (j : ℕ),
                  ↑n * ε = p * h * √(↑b * H) →
                    ↑n / 2 ^ (j + 2) ≤ ↑N →
                      p * ↑m ^ 2 / ((↑m / h ^ 2) ^ (1 / p)) ^ 2 ≤ ↑T →
                        ∀ (loss : Z → Matrix (Fin m) (Fin b) ℝ → ℝ)
                          (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ)
                          (hsub_m : ∀ (z : Z), Measurable (subgrad z)),
                          (∀ (z : Z) (X : Matrix (Fin m) (Fin b) ℝ),
                              DPTheory.HG08.schattenNorm (DPTheory.HG08.dualExp p) (subgrad z X) ≤
                                1) →
                            (∀ (z : Z) (X Y : Matrix (Fin m) (Fin b) ℝ),
                                DPTheory.HG08.schattenNorm p X ≤ 1 →
                                  DPTheory.HG08.schattenNorm p Y ≤ 1 →
                                    loss z X - loss z Y ≤
                                      DPTheory.HG08.matIP (subgrad z X) (X - Y)) →
                              ∀
                                (C :
                                  DPTheory.HG08.LiftedMat m b
                                    (DPTheory.HG08.numBlockSteps h (↑m) p))
                                (S : Fin N → Z),
                                have hh := ⋯;
                                have hm := ⋯;
                                let a := (↑m / h ^ 2) ^ (1 / p);
                                have ha := ⋯;
                                have μ :=
                                  DPTheory.HG08.matFTRLPhaseMechanism hh hm hp ha ε H T j subgrad
                                    hsub_m C S;
                                have Yj := DPTheory.HG08.matErmMinimizer h p a j loss S C;
                                ∫ (U :
                                    DPTheory.HG08.LiftedMat m b
                                      (DPTheory.HG08.numBlockSteps h (↑m) p)),
                                    DPTheory.HG08.matLiftedPenalty h p a (j + 1) U Yj ∂μ ≤
                                  260 * 691200192 * p * a * 2 ^ (-2 * ↑j / p)
```

### `DPTheory.HG08.matSco_final_release_error` (`theorem`, L38233)

```lean
theorem DPTheory.HG08.matSco_final_release_error :
∀ {Z : Type u_1} {m b n N T : ℕ} {h p ε H : ℝ} (hh1 : 1 ≤ h) (hlm : h ≤ ↑m),
  m ≤ b →
    ∀ (hp : 2 ≤ p),
      0 < ε →
        0 < H →
          1 ≤ n →
            1 ≤ N →
              1 ≤ T →
                ∀ (j : ℕ),
                  ↑n * ε = p * h * √(↑b * H) →
                    ↑n / 2 ^ (j + 2) ≤ ↑N →
                      p * ↑m ^ 2 / ((↑m / h ^ 2) ^ (1 / p)) ^ 2 ≤ ↑T →
                        h ≤ 4 * 2 ^ j →
                          ∀ (loss : Z → Matrix (Fin m) (Fin b) ℝ → ℝ)
                            (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ)
                            (hsub_m : ∀ (z : Z), Measurable (subgrad z)),
                            (∀ (z : Z) (X : Matrix (Fin m) (Fin b) ℝ),
                                DPTheory.HG08.schattenNorm (DPTheory.HG08.dualExp p) (subgrad z X) ≤
                                  1) →
                              (∀ (z : Z) (X Y : Matrix (Fin m) (Fin b) ℝ),
                                  DPTheory.HG08.schattenNorm p X ≤ 1 →
                                    DPTheory.HG08.schattenNorm p Y ≤ 1 →
                                      loss z X - loss z Y ≤
                                        DPTheory.HG08.matIP (subgrad z X) (X - Y)) →
                                ∀
                                  (C :
                                    DPTheory.HG08.LiftedMat m b
                                      (DPTheory.HG08.numBlockSteps h (↑m) p))
                                  (S : Fin N → Z),
                                  have hh := ⋯;
                                  have hm := ⋯;
                                  let a := (↑m / h ^ 2) ^ (1 / p);
                                  have ha := ⋯;
                                  have μ :=
                                    DPTheory.HG08.matFTRLPhaseMechanism hh hm hp ha ε H T j subgrad
                                      hsub_m C S;
                                  have Yj := DPTheory.HG08.matErmMinimizer h p a j loss S C;
                                  ∫ (U :
                                      DPTheory.HG08.LiftedMat m b
                                        (DPTheory.HG08.numBlockSteps h (↑m) p)),
                                      DPTheory.HG08.schattenNorm p
                                        (DPTheory.HG08.matBlockSum U -
                                          DPTheory.HG08.matBlockSum Yj) ∂μ ≤
                                    1900000 * √p * a
```

### `DPTheory.HG08.matFTRLPhaseTranscriptKernelS_isMarkov` (`theorem`, L38554)

```lean
theorem DPTheory.HG08.matFTRLPhaseTranscriptKernelS_isMarkov :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {m b N : ℕ} {h p a : ℝ} (hh : 0 < h) (hm : 0 < ↑m)
  (hp : 2 ≤ p) (ha : 0 < a) (ε H : ℝ) (T j : ℕ)
  (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ)
  (hsub_joint : Measurable (Function.uncurry subgrad)) (t : ℕ),
  ProbabilityTheory.IsMarkovKernel
    (DPTheory.HG08.matFTRLPhaseTranscriptKernelS hh hm hp ha ε H T j subgrad hsub_joint t)
```

### `DPTheory.HG08.matFTRLPhaseTranscriptKernelS_eq` (`theorem`, L38571)

```lean
theorem DPTheory.HG08.matFTRLPhaseTranscriptKernelS_eq :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {m b N : ℕ} {h p a : ℝ} (hh : 0 < h) (hm : 0 < ↑m)
  (hp : 2 ≤ p) (ha : 0 < a) (ε H : ℝ) (T j : ℕ)
  (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ)
  (hsub_joint : Measurable (Function.uncurry subgrad)) (S : Fin N → Z)
  (C : DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p)) (t : ℕ),
  have hsub_m := ⋯;
  (DPTheory.HG08.matFTRLPhaseTranscriptKernelS hh hm hp ha ε H T j subgrad hsub_joint t) (S, C) =
    (DPTheory.HG08.matFTRLPhaseTranscriptKernelJoint hh hm hp ha ε H T j subgrad hsub_m S t) C
```

### `DPTheory.HG08.matFTRLPhaseMechanismKernelS_isMarkov` (`theorem`, L38609)

```lean
theorem DPTheory.HG08.matFTRLPhaseMechanismKernelS_isMarkov :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {m b N : ℕ} {h p a : ℝ} (hh : 0 < h) (hm : 0 < ↑m)
  (hp : 2 ≤ p) (ha : 0 < a) (ε H : ℝ) (T j : ℕ)
  (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ)
  (hsub_joint : Measurable (Function.uncurry subgrad)),
  ProbabilityTheory.IsMarkovKernel
    (DPTheory.HG08.matFTRLPhaseMechanismKernelS hh hm hp ha ε H T j subgrad hsub_joint)
```

### `DPTheory.HG08.matFTRLPhaseMechanismKernelS_eq` (`theorem`, L38633)

```lean
theorem DPTheory.HG08.matFTRLPhaseMechanismKernelS_eq :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {m b N : ℕ} {h p a : ℝ} (hh : 0 < h) (hm : 0 < ↑m)
  (hp : 2 ≤ p) (ha : 0 < a) (ε H : ℝ) (T j : ℕ)
  (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ)
  (hsub_joint : Measurable (Function.uncurry subgrad)) (S : Fin N → Z)
  (C : DPTheory.HG08.LiftedMat m b (DPTheory.HG08.numBlockSteps h (↑m) p)),
  have hsub_m := ⋯;
  (DPTheory.HG08.matFTRLPhaseMechanismKernelS hh hm hp ha ε H T j subgrad hsub_joint) (S, C) =
    DPTheory.HG08.matFTRLPhaseMechanism hh hm hp ha ε H T j subgrad hsub_m C S
```

### `DPTheory.HG08.matLocalizedFTRLPrefixKernel_isMarkov` (`theorem`, L38718)

```lean
theorem DPTheory.HG08.matLocalizedFTRLPrefixKernel_isMarkov :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {m b n : ℕ} {h p a : ℝ} (hh : 0 < h) (hm : 0 < ↑m)
  (hp : 2 ≤ p) (ha : 0 < a) (ε H : ℝ) (T : ℕ)
  (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ)
  (hsub_joint : Measurable (Function.uncurry subgrad)) (k : ℕ),
  ProbabilityTheory.IsMarkovKernel
    (DPTheory.HG08.matLocalizedFTRLPrefixKernel hh hm hp ha ε H T subgrad hsub_joint k)
```

### `DPTheory.HG08.matLocalizedFTRLPrefixKernel_eq` (`theorem`, L38741)

```lean
theorem DPTheory.HG08.matLocalizedFTRLPrefixKernel_eq :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {m b n : ℕ} {h p a : ℝ} (hh : 0 < h) (hm : 0 < ↑m)
  (hp : 2 ≤ p) (ha : 0 < a) (ε H : ℝ) (T : ℕ)
  (subgrad : Z → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ)
  (hsub_joint : Measurable (Function.uncurry subgrad)) (S : Fin n → Z) (k : ℕ),
  have hsub_m := ⋯;
  (DPTheory.HG08.matLocalizedFTRLPrefixKernel hh hm hp ha ε H T subgrad hsub_joint k)
      (DPTheory.HG08.dyadicPrefixSlice k S) =
    DPTheory.HG08.matLocalizedFTRLTranscript hh hm hp ha ε H T k subgrad hsub_m S
```

### `DPTheory.HG08.matLocalizedFTRLMechanism_privacy_and_risk` (`theorem`, L39120)

```lean
theorem DPTheory.HG08.matLocalizedFTRLMechanism_privacy_and_risk :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] [inst_1 : DecidableEq Z] {m b n : ℕ} {p ε δ B : ℝ}
  (hm1 : 1 ≤ m) (hmb : m ≤ b) (hn1 : 1 ≤ n) (hp : 2 ≤ p) (hε0 : 0 < ε),
  ε ≤ 1 →
    0 < δ →
      ∀ (hH1 : 1 ≤ Real.log (1 / δ)),
        p * √(↑b * Real.log (1 / δ)) ≤ ↑n * ε →
          ↑n * ε ≤ ↑m * p * √(↑b * Real.log (1 / δ)) →
            ∀ (D : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure D]
              (loss : Z → Matrix (Fin m) (Fin b) ℝ → ℝ),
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
                        let H := Real.log (1 / δ);
                        let h := ↑n * ε / (p * √(↑b * H));
                        have hh := ⋯;
                        have hm := ⋯;
                        let a := (↑m / h ^ 2) ^ (1 / p);
                        have ha := ⋯;
                        have T := max 1 ⌈p * ↑m ^ 2 / a ^ 2⌉₊;
                        have J := Nat.log 2 n;
                        have hsub_m := ⋯;
                        have M :=
                          DPTheory.HG08.matLocalizedFTRLMechanism hh hm hp ha ε H T J subgrad
                            hsub_m;
                        have Pn := MeasureTheory.Measure.pi fun x => D;
                        DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ ∧
                          (∀ (S : Fin n → Z),
                              ∀ᵐ (X : Matrix (Fin m) (Fin b) ℝ) ∂M S,
                                DPTheory.HG08.schattenNorm p X ≤ 1) ∧
                            ∀ (Xstar : Matrix (Fin m) (Fin b) ℝ),
                              DPTheory.HG08.schattenNorm p Xstar ≤ 1 →
                                MeasureTheory.Integrable
                                    (fun S =>
                                      ∫ (X : Matrix (Fin m) (Fin b) ℝ),
                                          DPTheory.HG08.matPopLoss loss D X ∂M S -
                                        DPTheory.HG08.matPopLoss loss D Xstar)
                                    Pn ∧
                                  ∫ (S : Fin n → Z),
                                        ∫ (X : Matrix (Fin m) (Fin b) ℝ),
                                            DPTheory.HG08.matPopLoss loss D X ∂M S -
                                          DPTheory.HG08.matPopLoss loss D Xstar ∂Pn ≤
                                      540000000000 * p ^ 2 * a ∧
                                    540000000000 * p ^ 2 * a ≤
                                      1620000000000 * p ^ 2 *
                                        (↑(m * b) * H / (↑n * ε) ^ 2) ^ (1 / p)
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

## 5. Index of Remaining Public Declarations (4)

| Line | Kind | Declaration |
|---:|---|---|
| L9820 | `def` | `DPTheory.HG08.finSnocEquivLocal` |
| L14766 | `def` | `DPTheory.HG08.prevCenterOf` |
| L25773 | `def` | `DPTheory.HG08.instMeasurableSpaceMatrix` |
| L38787 | `def` | `DPTheory.HG08.matPrevCenterOf` |
