# Kernel SpecAudit Ledger: `Paper06_Halfspaces.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/Paper06_Halfspaces.lean` |
| Module | `DPTheory.Papers.Paper06_Halfspaces` |
| SHA-256 | `dec8b5be8d94f877b771a8618223547759c7764c94986743c9eb1c7229af80e5` |
| Line Count | 9,601 |
| Total Local Kernel Declarations | 742 |
| User-Visible Declarations | 393 (391 public, 2 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 0 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 105 / 105 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 5 |
| Negative-Control / Anti-Gaming Theorems | 5 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (105)

### `DPTheory.Paper06.dot` (`def`, L82)

```lean
def DPTheory.Paper06.dot :
{D : ℕ} → (Fin D → ℝ) → (Fin D → ℝ) → ℝ
:=
fun {D} u v => ∑ j, u j * v j
```

### `DPTheory.Paper06.normSq` (`def`, L86)

```lean
def DPTheory.Paper06.normSq :
{D : ℕ} → (Fin D → ℝ) → ℝ
:=
fun {D} u => ∑ j, u j ^ 2
```

### `DPTheory.Paper06.l2Norm` (`def`, L90)

```lean
def DPTheory.Paper06.l2Norm :
{D : ℕ} → (Fin D → ℝ) → ℝ
:=
fun {D} u => √(DPTheory.Paper06.normSq u)
```

### `DPTheory.Paper06.frobNormSq` (`def`, L94)

```lean
def DPTheory.Paper06.frobNormSq :
{D : ℕ} → Matrix (Fin D) (Fin D) ℝ → ℝ
:=
fun {D} A => ∑ i, ∑ j, A i j ^ 2
```

### `DPTheory.Paper06.unitBall` (`def`, L102)

```lean
def DPTheory.Paper06.unitBall :
(D : ℕ) → Set (Fin D → ℝ)
:=
fun D => {v | DPTheory.Paper06.l2Norm v ≤ 1}
```

### `DPTheory.Paper06.unitSphere` (`def`, L106)

```lean
def DPTheory.Paper06.unitSphere :
(D : ℕ) → Set (Fin D → ℝ)
:=
fun D => {v | DPTheory.Paper06.l2Norm v = 1}
```

### `DPTheory.Paper06.clip` (`def`, L110)

```lean
def DPTheory.Paper06.clip :
ℝ → ℝ → ℝ → ℝ
:=
fun a b z => min b (max a z)
```

### `DPTheory.Paper06.projBall` (`def`, L286)

```lean
def DPTheory.Paper06.projBall :
{D : ℕ} → (Fin D → ℝ) → Fin D → ℝ
:=
fun {D} w => if DPTheory.Paper06.l2Norm w ≤ 1 then w else (DPTheory.Paper06.l2Norm w)⁻¹ • w
```

### `DPTheory.Paper06.normalizeVec` (`def`, L348)

```lean
def DPTheory.Paper06.normalizeVec :
{D : ℕ} → (Fin D → ℝ) → Fin D → ℝ
:=
fun {D} v => if DPTheory.Paper06.l2Norm v = 0 then 0 else (DPTheory.Paper06.l2Norm v)⁻¹ • v
```

### `DPTheory.Paper06.qGamma` (`def`, L370)

```lean
def DPTheory.Paper06.qGamma :
ℝ → ℝ → ℝ
:=
fun γ t => DPTheory.Paper06.clip 0 1 ((γ - t) / γ)
```

### `DPTheory.Paper06.psiGamma` (`def`, L374)

```lean
def DPTheory.Paper06.psiGamma :
ℝ → ℝ → ℝ
:=
fun γ t => if t ≤ 0 then γ / 2 - t else if t < γ then (γ - t) ^ 2 / (2 * γ) else 0
```

### `DPTheory.Paper06.hGamma` (`def`, L380)

```lean
def DPTheory.Paper06.hGamma :
ℝ → ℝ → ℝ
:=
fun γ t => DPTheory.Paper06.qGamma γ t ^ 2
```

### `DPTheory.Paper06.empErr` (`def`, L657)

```lean
def DPTheory.Paper06.empErr :
{D n : ℕ} → (Fin n → Fin D → ℝ) → (Fin D → ℝ) → ℝ
:=
fun {D n} S w => (∑ i, if DPTheory.Paper06.dot w (S i) ≤ 0 then 1 else 0) / ↑n
```

### `DPTheory.Paper06.empPsi` (`def`, L661)

```lean
def DPTheory.Paper06.empPsi :
{D n : ℕ} → ℝ → (Fin n → Fin D → ℝ) → (Fin D → ℝ) → ℝ
:=
fun {D n} γ S u => (∑ i, DPTheory.Paper06.psiGamma γ (DPTheory.Paper06.dot u (S i))) / ↑n
```

### `DPTheory.Paper06.empH` (`def`, L665)

```lean
def DPTheory.Paper06.empH :
{D n : ℕ} → ℝ → (Fin n → Fin D → ℝ) → (Fin D → ℝ) → ℝ
:=
fun {D n} γ S u => (∑ i, DPTheory.Paper06.hGamma γ (DPTheory.Paper06.dot u (S i))) / ↑n
```

### `DPTheory.Paper06.gradEmpPsi` (`def`, L669)

```lean
def DPTheory.Paper06.gradEmpPsi :
{D n : ℕ} → ℝ → (Fin n → Fin D → ℝ) → (Fin D → ℝ) → Fin D → ℝ
:=
fun {D n} γ S u => -(1 / ↑n) • ∑ i, DPTheory.Paper06.qGamma γ (DPTheory.Paper06.dot u (S i)) • S i
```

### `DPTheory.Paper06.feasibleCone` (`def`, L674)

```lean
def DPTheory.Paper06.feasibleCone :
{D n : ℕ} → (Fin n → Fin D → ℝ) → Set (Fin D → ℝ)
:=
fun {D n} S => {w | ∀ (i : Fin n), 0 < DPTheory.Paper06.dot w (S i)}
```

### `DPTheory.Paper06.toEuclid` (`def`, L756)

```lean
def DPTheory.Paper06.toEuclid :
{D : ℕ} → (Fin D → ℝ) → EuclideanSpace ℝ (Fin D)
:=
fun {D} v => (EuclideanSpace.equiv (Fin D) ℝ).symm v
```

### `DPTheory.Paper06.rhoBudget` (`def`, L1259)

```lean
def DPTheory.Paper06.rhoBudget :
ℝ → ℝ → ℝ
:=
fun ε δ => (√(Real.log (1 / δ) + ε) - √(Real.log (1 / δ))) ^ 2
```

### `DPTheory.Paper06.gaussianVecPDF` (`def`, L1542)

```lean
def DPTheory.Paper06.gaussianVecPDF :
{m : ℕ} → (Fin m → ℝ) → NNReal → (Fin m → ℝ) → ENNReal
:=
fun {m} μ v x => ∏ j, ProbabilityTheory.gaussianPDF (μ j) v (x j)
```

### `DPTheory.Paper06.gaussianVecRatio` (`def`, L1546)

```lean
def DPTheory.Paper06.gaussianVecRatio :
{m : ℕ} → (Fin m → ℝ) → (Fin m → ℝ) → NNReal → (Fin m → ℝ) → ENNReal
:=
fun {m} μ₁ μ₂ v x =>
  ∏ j, ProbabilityTheory.gaussianPDF (μ₁ j) v (x j) / ProbabilityTheory.gaussianPDF (μ₂ j) v (x j)
```

### `DPTheory.Paper06.gaussianRealKernel` (`def`, L1585)

```lean
def DPTheory.Paper06.gaussianRealKernel :
{β : Type u_1} →
  [inst : MeasurableSpace β] →
    (q : β → ℝ) → Measurable q → (v : NNReal) → v ≠ 0 → ProbabilityTheory.Kernel β ℝ
:=
fun {β} [MeasurableSpace β] q hq v hv =>
  { toFun := fun b => ProbabilityTheory.gaussianReal (q b) v, measurable' := ⋯ }
```

### `DPTheory.Paper06.gaussianVecMeasure` (`def`, L1659)

```lean
def DPTheory.Paper06.gaussianVecMeasure :
{m : ℕ} → (Fin m → ℝ) → NNReal → MeasureTheory.Measure (Fin m → ℝ)
:=
fun {m} μ v => MeasureTheory.Measure.pi fun j => ProbabilityTheory.gaussianReal (μ j) v
```

### `DPTheory.Paper06.gaussianVecKernel` (`def`, L1770)

```lean
def DPTheory.Paper06.gaussianVecKernel :
{β : Type u_1} →
  [inst : MeasurableSpace β] →
    {m : ℕ} →
      (q : β → Fin m → ℝ) →
        Measurable q → (v : NNReal) → v ≠ 0 → ProbabilityTheory.Kernel β (Fin m → ℝ)
:=
fun {β} [MeasurableSpace β] {m} q hq v hv =>
  { toFun := fun b => DPTheory.Paper06.gaussianVecMeasure (q b) v, measurable' := ⋯ }
```

### `DPTheory.Paper06.precondDataset` (`def`, L2004)

```lean
def DPTheory.Paper06.precondDataset :
{D n : ℕ} → Matrix (Fin D) (Fin D) ℝ → (Fin n → Fin D → ℝ) → Fin n → Fin D → ℝ
:=
fun {D n} B S i => DPTheory.Paper06.normalizeVec (B.transpose.mulVec (S i))
```

### `DPTheory.Paper06.localDualWeight` (`def`, L2100)

```lean
def DPTheory.Paper06.localDualWeight :
{D K : ℕ} → ℝ → (Fin K → Fin D → ℝ) → (Fin D → ℝ) → ℝ
:=
fun {D K} γ xs a_tilde =>
  if K = 0 then 0
  else
    2 / (↑K * (↑K + 1)) *
      ∑ k, (↑↑k + 1) * DPTheory.Paper06.qGamma γ (DPTheory.Paper06.dot (xs k) a_tilde)
```

### `DPTheory.Paper06.empDualMass` (`def`, L2142)

```lean
def DPTheory.Paper06.empDualMass :
{D n K : ℕ} → ℝ → (Fin K → Fin D → ℝ) → (Fin n → Fin D → ℝ) → ℝ
:=
fun {D n K} γ xs S_tilde => (∑ i, DPTheory.Paper06.localDualWeight γ xs (S_tilde i)) / ↑n
```

### `DPTheory.Paper06.empSecondMomentMat` (`def`, L2170)

```lean
def DPTheory.Paper06.empSecondMomentMat :
{D n K : ℕ} → ℝ → (Fin K → Fin D → ℝ) → (Fin n → Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ
:=
fun {D n K} γ xs S_tilde a b =>
  (∑ i, DPTheory.Paper06.localDualWeight γ xs (S_tilde i) * S_tilde i a * S_tilde i b) / ↑n
```

### `DPTheory.Paper06.flattenMat` (`def`, L2176)

```lean
def DPTheory.Paper06.flattenMat :
{D : ℕ} → Matrix (Fin D) (Fin D) ℝ → Fin (D * D) → ℝ
:=
fun {D} A idx => A (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
```

### `DPTheory.Paper06.Alg1PrivacySpec` (`structure`, L2243)

```lean
structure DPTheory.Paper06.Alg1PrivacySpec : ℕ → ℕ → ℕ → ℕ → Type where
  .γ : {D n K R : ℕ} → DPTheory.Paper06.Alg1PrivacySpec D n K R → ℝ
  .ρ_round : {D n K R : ℕ} → DPTheory.Paper06.Alg1PrivacySpec D n K R → ℝ
  .hn : ∀ {D n K R : ℕ} (self : DPTheory.Paper06.Alg1PrivacySpec D n K R), 0 < n
  .hK : ∀ {D n K R : ℕ} (self : DPTheory.Paper06.Alg1PrivacySpec D n K R), 0 < K
  .hR : ∀ {D n K R : ℕ} (self : DPTheory.Paper06.Alg1PrivacySpec D n K R), 0 < R
  .hρ_pos : ∀ {D n K R : ℕ} (self : DPTheory.Paper06.Alg1PrivacySpec D n K R), 0 < self.ρ_round
```

### `DPTheory.Paper06.Alg1PrivacySpec.varG` (`def`, L2253)

```lean
def DPTheory.Paper06.Alg1PrivacySpec.varG :
{D n K R : ℕ} → DPTheory.Paper06.Alg1PrivacySpec D n K R → NNReal
:=
fun {D n K R} sp => Nonneg.mk (2 * ↑K / (↑n ^ 2 * (3 / 8 * sp.ρ_round))) ⋯
```

### `DPTheory.Paper06.Alg1PrivacySpec.varL` (`def`, L2260)

```lean
def DPTheory.Paper06.Alg1PrivacySpec.varL :
{D n K R : ℕ} → DPTheory.Paper06.Alg1PrivacySpec D n K R → NNReal
:=
fun {D n K R} sp => Nonneg.mk (1 / (2 * ↑n ^ 2 * (1 / 8 * sp.ρ_round))) ⋯
```

### `DPTheory.Paper06.Alg1PrivacySpec.varZ` (`def`, L2265)

```lean
def DPTheory.Paper06.Alg1PrivacySpec.varZ :
{D n K R : ℕ} → DPTheory.Paper06.Alg1PrivacySpec D n K R → NNReal
:=
fun {D n K R} sp => Nonneg.mk (1 / (2 * ↑n ^ 2 * (1 / 8 * sp.ρ_round))) ⋯
```

### `DPTheory.Paper06.Alg1PrivacySpec.varM` (`def`, L2270)

```lean
def DPTheory.Paper06.Alg1PrivacySpec.varM :
{D n K R : ℕ} → DPTheory.Paper06.Alg1PrivacySpec D n K R → NNReal
:=
fun {D n K R} sp => Nonneg.mk (2 / (↑n ^ 2 * (3 / 8 * sp.ρ_round))) ⋯
```

### `DPTheory.Paper06.RoundTranscript` (`abbrev`, L2316)

```lean
abbrev DPTheory.Paper06.RoundTranscript :
ℕ → ℕ → Type
:=
fun D K => (((Fin K → Fin D → ℝ) × ℝ) × ℝ) × (Fin (D * D) → ℝ)
```

### `DPTheory.Paper06.lcState` (`def`, L2378)

```lean
def DPTheory.Paper06.lcState :
{D : ℕ} → ℝ → (k : ℕ) → (Fin k → Fin D → ℝ) → (Fin D → ℝ) × (Fin D → ℝ)
:=
fun {D} γ x x_1 =>
  Nat.brecOn (motive := fun x => (Fin x → Fin D → ℝ) → (Fin D → ℝ) × (Fin D → ℝ)) x
    (DPTheory.Paper06.lcState._f γ) x_1
```

### `DPTheory.Paper06.lcQueryPoint` (`def`, L2392)

```lean
def DPTheory.Paper06.lcQueryPoint :
{D : ℕ} → ℝ → (k : ℕ) → (Fin k → Fin D → ℝ) → Fin D → ℝ
:=
fun {D} γ k gs =>
  have st := DPTheory.Paper06.lcState γ k gs;
  have τk := 2 / (↑k + 2);
  τk • st.2 + (1 - τk) • st.1
```

### `DPTheory.Paper06.lcAllQueryPoints` (`def`, L2446)

```lean
def DPTheory.Paper06.lcAllQueryPoints :
{D K : ℕ} → ℝ → (Fin K → Fin D → ℝ) → Fin K → Fin D → ℝ
:=
fun {D K} γ gs k => DPTheory.Paper06.lcQueryPoint γ ↑k fun j => gs ⟨↑j, ⋯⟩
```

### `DPTheory.Paper06.alg1Access1Measure` (`def`, L2461)

```lean
def DPTheory.Paper06.alg1Access1Measure :
{D n K R : ℕ} →
  DPTheory.Paper06.Alg1PrivacySpec D n K R →
    Matrix (Fin D) (Fin D) ℝ → (Fin n → Fin D → ℝ) → MeasureTheory.Measure (Fin K → Fin D → ℝ)
:=
fun {D n K R} sp B =>
  DPTheory.adaptivePi
    (fun k S =>
      DPTheory.Paper06.gaussianVecKernel
        (fun gs =>
          DPTheory.Paper06.gradEmpPsi sp.γ (DPTheory.Paper06.precondDataset B S)
            (DPTheory.Paper06.lcQueryPoint sp.γ k gs))
        ⋯ sp.varG ⋯)
    K
```

### `DPTheory.Paper06.alg1Access2Measure` (`def`, L2471)

```lean
def DPTheory.Paper06.alg1Access2Measure :
{D n K R : ℕ} →
  DPTheory.Paper06.Alg1PrivacySpec D n K R →
    Matrix (Fin D) (Fin D) ℝ → (Fin n → Fin D → ℝ) → MeasureTheory.Measure ((Fin K → Fin D → ℝ) × ℝ)
:=
fun {D n K R} sp B S =>
  (DPTheory.Paper06.alg1Access1Measure sp B S).compProd
    (DPTheory.Paper06.gaussianRealKernel
      (fun gs =>
        DPTheory.Paper06.empH sp.γ (DPTheory.Paper06.precondDataset B S)
          (DPTheory.Paper06.lcState sp.γ K gs).1)
      ⋯ sp.varL ⋯)
```

### `DPTheory.Paper06.alg1Access3Measure` (`def`, L2481)

```lean
def DPTheory.Paper06.alg1Access3Measure :
{D n K R : ℕ} →
  DPTheory.Paper06.Alg1PrivacySpec D n K R →
    Matrix (Fin D) (Fin D) ℝ →
      (Fin n → Fin D → ℝ) → MeasureTheory.Measure (((Fin K → Fin D → ℝ) × ℝ) × ℝ)
:=
fun {D n K R} sp B S =>
  (DPTheory.Paper06.alg1Access2Measure sp B S).compProd
    (DPTheory.Paper06.gaussianRealKernel
      (fun p =>
        DPTheory.Paper06.empDualMass sp.γ (DPTheory.Paper06.lcAllQueryPoints sp.γ p.1)
          (DPTheory.Paper06.precondDataset B S))
      ⋯ sp.varZ ⋯)
```

### `DPTheory.Paper06.alg1RoundMeasure` (`def`, L2491)

```lean
def DPTheory.Paper06.alg1RoundMeasure :
{D n K R : ℕ} →
  DPTheory.Paper06.Alg1PrivacySpec D n K R →
    Matrix (Fin D) (Fin D) ℝ →
      (Fin n → Fin D → ℝ) → MeasureTheory.Measure (DPTheory.Paper06.RoundTranscript D K)
:=
fun {D n K R} sp B S =>
  (DPTheory.Paper06.alg1Access3Measure sp B S).compProd
    (DPTheory.Paper06.gaussianVecKernel
      (fun p =>
        DPTheory.Paper06.flattenMat
          (DPTheory.Paper06.empSecondMomentMat sp.γ (DPTheory.Paper06.lcAllQueryPoints sp.γ p.1.1)
            (DPTheory.Paper06.precondDataset B S)))
      ⋯ sp.varM ⋯)
```

### `DPTheory.Paper06.tauLC` (`def`, L2765)

```lean
def DPTheory.Paper06.tauLC :
ℕ → ℝ
:=
fun k => 2 / (↑k + 2)
```

### `DPTheory.Paper06.alphaLC` (`def`, L2768)

```lean
def DPTheory.Paper06.alphaLC :
ℝ → ℕ → ℝ
:=
fun γ k => (↑k + 1) * γ / 4
```

### `DPTheory.Paper06.bigALC` (`def`, L2771)

```lean
def DPTheory.Paper06.bigALC :
ℝ → ℕ → ℝ
:=
fun γ k => (↑k + 1) * (↑k + 2) * γ / 8
```

### `DPTheory.Paper06.bigALCPrev` (`def`, L2774)

```lean
def DPTheory.Paper06.bigALCPrev :
ℝ → ℕ → ℝ
:=
fun γ k => ↑k * (↑k + 1) * γ / 8
```

### `DPTheory.Paper06.LCTrajectory` (`structure`, L2843)

```lean
structure DPTheory.Paper06.LCTrajectory : ℕ → ℕ → ℕ → Type where
  .γ : {D n K : ℕ} → DPTheory.Paper06.LCTrajectory D n K → ℝ
  .hγ : ∀ {D n K : ℕ} (self : DPTheory.Paper06.LCTrajectory D n K), 0 < self.γ
  .hn : ∀ {D n K : ℕ} (self : DPTheory.Paper06.LCTrajectory D n K), 0 < n
  .hK : ∀ {D n K : ℕ} (self : DPTheory.Paper06.LCTrajectory D n K), 0 < K
  .S_tilde : {D n K : ℕ} → DPTheory.Paper06.LCTrajectory D n K → Fin n → Fin D → ℝ
  .hnorm : ∀ {D n K : ℕ} (self : DPTheory.Paper06.LCTrajectory D n K) (i : Fin n),
  DPTheory.Paper06.l2Norm (self.S_tilde i) ≤ 1
  .ξ : {D n K : ℕ} → DPTheory.Paper06.LCTrajectory D n K → Fin K → Fin D → ℝ
  .y : {D n K : ℕ} → DPTheory.Paper06.LCTrajectory D n K → Fin (K + 1) → Fin D → ℝ
  .z : {D n K : ℕ} → DPTheory.Paper06.LCTrajectory D n K → Fin (K + 1) → Fin D → ℝ
  .x : {D n K : ℕ} → DPTheory.Paper06.LCTrajectory D n K → Fin K → Fin D → ℝ
  .hy0 : ∀ {D n K : ℕ} (self : DPTheory.Paper06.LCTrajectory D n K), self.y 0 = 0
  .hz0 : ∀ {D n K : ℕ} (self : DPTheory.Paper06.LCTrajectory D n K), self.z 0 = 0
  .hx_def : ∀ {D n K : ℕ} (self : DPTheory.Paper06.LCTrajectory D n K) (k : Fin K),
  self.x k =
    DPTheory.Paper06.tauLC ↑k • self.z k.castSucc +
      (1 - DPTheory.Paper06.tauLC ↑k) • self.y k.castSucc
  .hy_step : ∀ {D n K : ℕ} (self : DPTheory.Paper06.LCTrajectory D n K) (k : Fin K),
  self.y k.succ =
    DPTheory.Paper06.projBall
      (self.x k -
        (self.γ / 2) • (DPTheory.Paper06.gradEmpPsi self.γ self.S_tilde (self.x k) + self.ξ k))
  .hz_step : ∀ {D n K : ℕ} (self : DPTheory.Paper06.LCTrajectory D n K) (k : Fin K),
  self.z k.succ =
    DPTheory.Paper06.projBall
      (self.z k.castSucc -
        DPTheory.Paper06.alphaLC self.γ ↑k •
          (DPTheory.Paper06.gradEmpPsi self.γ self.S_tilde (self.x k) + self.ξ k))
```

### `DPTheory.Paper06.rAGD` (`def`, L2875)

```lean
def DPTheory.Paper06.rAGD :
{D n K : ℕ} → DPTheory.Paper06.LCTrajectory D n K → ℝ
:=
fun {D n K} tr =>
  have A_last := ↑K * (↑K + 1) * tr.γ / 8;
  4 / (tr.γ * ↑K * (↑K + 1)) +
        tr.γ / (2 * A_last) *
          ∑ k, DPTheory.Paper06.bigALC tr.γ ↑k * DPTheory.Paper06.normSq (tr.ξ k) +
      DPTheory.Paper06.l2Norm ((1 / A_last) • ∑ k, DPTheory.Paper06.alphaLC tr.γ ↑k • tr.ξ k) +
    |1 / A_last *
        ∑ k, DPTheory.Paper06.alphaLC tr.γ ↑k * DPTheory.Paper06.dot (tr.ξ k) (tr.z k.castSucc)|
```

### `DPTheory.Paper06.empDualVec` (`def`, L2883)

```lean
def DPTheory.Paper06.empDualVec :
{D n K : ℕ} → ℝ → (Fin K → Fin D → ℝ) → (Fin n → Fin D → ℝ) → Fin D → ℝ
:=
fun {D n K} γ xs S_tilde =>
  (1 / ↑n) • ∑ i, DPTheory.Paper06.localDualWeight γ xs (S_tilde i) • S_tilde i
```

### `DPTheory.Paper06.lcWeight` (`def`, L3326)

```lean
def DPTheory.Paper06.lcWeight :
ℕ → ℕ → ℝ
:=
fun K k => 2 * (↑k + 1) / (↑K * (↑K + 1))
```

### `DPTheory.Paper06.MatLe` (`def`, L3383)

```lean
def DPTheory.Paper06.MatLe :
{D : ℕ} → Matrix (Fin D) (Fin D) ℝ → Matrix (Fin D) (Fin D) ℝ → Prop
:=
fun {D} A B =>
  ∀ (v : Fin D → ℝ), DPTheory.Paper06.dot v (A.mulVec v) ≤ DPTheory.Paper06.dot v (B.mulVec v)
```

### `DPTheory.Paper06.OpNormLe` (`def`, L3387)

```lean
def DPTheory.Paper06.OpNormLe :
{D : ℕ} → Matrix (Fin D) (Fin D) ℝ → ℝ → Prop
:=
fun {D} A c =>
  ∀ (v : Fin D → ℝ), DPTheory.Paper06.l2Norm (A.mulVec v) ≤ c * DPTheory.Paper06.l2Norm v
```

### `DPTheory.Paper06.specMap` (`def`, L3411)

```lean
def DPTheory.Paper06.specMap :
{D : ℕ} → {A : Matrix (Fin D) (Fin D) ℝ} → A.IsHermitian → (ℝ → ℝ) → Matrix (Fin D) (Fin D) ℝ
:=
fun {D} {A} hA f =>
  (↑hA.eigenvectorUnitary * Matrix.diagonal fun i => f (hA.eigenvalues i)) *
    star ↑hA.eigenvectorUnitary
```

### `DPTheory.Paper06.unflattenMat` (`def`, L4365)

```lean
def DPTheory.Paper06.unflattenMat :
{D : ℕ} → (Fin (D * D) → ℝ) → Matrix (Fin D) (Fin D) ℝ
:=
fun {D} w a b => w (finProdFinEquiv (a, b))
```

### `DPTheory.Paper06.symmetrizeMat` (`def`, L4382)

```lean
def DPTheory.Paper06.symmetrizeMat :
{D : ℕ} → Matrix (Fin D) (Fin D) ℝ → Matrix (Fin D) (Fin D) ℝ
:=
fun {D} A => (1 / 2) • (A + A.transpose)
```

### `DPTheory.Paper06.rescalingFn` (`def`, L4425)

```lean
def DPTheory.Paper06.rescalingFn :
ℝ → ℝ
:=
fun t => (√(1 + 3 * DPTheory.Paper06.clip 0 2 t))⁻¹
```

### `DPTheory.Paper06.symRescalingMat` (`def`, L4604)

```lean
def DPTheory.Paper06.symRescalingMat :
{D : ℕ} → Matrix (Fin D) (Fin D) ℝ → Matrix (Fin D) (Fin D) ℝ
:=
fun {D} W => DPTheory.Paper06.specMap ⋯ DPTheory.Paper06.rescalingFn
```

### `DPTheory.Paper06.symRescalingFlat` (`def`, L4615)

```lean
def DPTheory.Paper06.symRescalingFlat :
{D : ℕ} → (Fin (D * D) → ℝ) → Fin (D * D) → ℝ
:=
fun {D} w =>
  DPTheory.Paper06.flattenMat (DPTheory.Paper06.symRescalingMat (DPTheory.Paper06.unflattenMat w))
```

### `DPTheory.Paper06.Alg1Output` (`abbrev`, L4687)

```lean
abbrev DPTheory.Paper06.Alg1Output :
ℕ → Type
:=
fun D => Unit ⊕ (Fin D → ℝ)
```

### `DPTheory.Paper06.Alg1PubState` (`abbrev`, L4691)

```lean
abbrev DPTheory.Paper06.Alg1PubState :
ℕ → Type
:=
fun D => (Fin (D * D) → ℝ) × Bool × DPTheory.Paper06.Alg1Output D
```

### `DPTheory.Paper06.alg1StateStep` (`def`, L4696)

```lean
def DPTheory.Paper06.alg1StateStep :
{D K : ℕ} →
  ℝ →
    ℝ →
      ℝ →
        DPTheory.Paper06.Alg1PubState D →
          DPTheory.Paper06.RoundTranscript D K → DPTheory.Paper06.Alg1PubState D
:=
fun {D K} γ α_emp τ_shift st t =>
  if st.2.1 = true then st
  else
    have B := DPTheory.Paper06.unflattenMat st.1;
    have gs := t.1.1.1;
    have H_tilde := t.1.1.2;
    have Z_tilde := t.1.2;
    have W0 := DPTheory.Paper06.unflattenMat t.2;
    have u_bar := (DPTheory.Paper06.lcState γ K gs).1;
    if H_tilde ≤ 3 / 4 * α_emp then (st.1, true, Sum.inr (B.mulVec u_bar))
    else
      if Z_tilde ≤ 1 / 8 * α_emp then (st.1, true, Sum.inl ())
      else
        have H_mat := (1 / Z_tilde) • DPTheory.Paper06.symmetrizeMat W0 + τ_shift • 1;
        have Linv := DPTheory.Paper06.symRescalingMat H_mat;
        (DPTheory.Paper06.flattenMat (B * Linv), false, Sum.inl ())
```

### `DPTheory.Paper06.alg1State` (`def`, L4832)

```lean
def DPTheory.Paper06.alg1State :
{D K : ℕ} →
  ℝ →
    ℝ →
      ℝ → (r : ℕ) → (Fin r → DPTheory.Paper06.RoundTranscript D K) → DPTheory.Paper06.Alg1PubState D
:=
fun {D K} γ α_emp τ_shift x x_1 =>
  Nat.brecOn (motive := fun x =>
    (Fin x → DPTheory.Paper06.RoundTranscript D K) → DPTheory.Paper06.Alg1PubState D) x
    (DPTheory.Paper06.alg1State._f γ α_emp τ_shift) x_1
```

### `DPTheory.Paper06.alg1Basis` (`def`, L4853)

```lean
def DPTheory.Paper06.alg1Basis :
{D K : ℕ} →
  ℝ → ℝ → ℝ → (r : ℕ) → (Fin r → DPTheory.Paper06.RoundTranscript D K) → Matrix (Fin D) (Fin D) ℝ
:=
fun {D K} γ α_emp τ_shift r h =>
  DPTheory.Paper06.unflattenMat (DPTheory.Paper06.alg1State γ α_emp τ_shift r h).1
```

### `DPTheory.Paper06.alg1DecodeOutput` (`def`, L4859)

```lean
def DPTheory.Paper06.alg1DecodeOutput :
{D K : ℕ} →
  ℝ →
    ℝ → ℝ → (R : ℕ) → (Fin R → DPTheory.Paper06.RoundTranscript D K) → DPTheory.Paper06.Alg1Output D
:=
fun {D K} γ α_emp τ_shift R h => (DPTheory.Paper06.alg1State γ α_emp τ_shift R h).2.2
```

### `DPTheory.Paper06.alg1QueryGrad` (`def`, L5013)

```lean
def DPTheory.Paper06.alg1QueryGrad :
{D n K : ℕ} →
  ℝ →
    ℝ →
      ℝ →
        (r k : ℕ) →
          (Fin n → Fin D → ℝ) ×
              (Fin r → DPTheory.Paper06.RoundTranscript D K) × (Fin k → Fin D → ℝ) →
            Fin D → ℝ
:=
fun {D n K} γ α_emp τ_shift r k p =>
  DPTheory.Paper06.gradEmpPsi γ
    (DPTheory.Paper06.precondDataset (DPTheory.Paper06.alg1Basis γ α_emp τ_shift r p.2.1) p.1)
    (DPTheory.Paper06.lcQueryPoint γ k p.2.2)
```

### `DPTheory.Paper06.alg1QueryH` (`def`, L5047)

```lean
def DPTheory.Paper06.alg1QueryH :
{D n K : ℕ} →
  ℝ →
    ℝ →
      ℝ →
        (r : ℕ) →
          (Fin n → Fin D → ℝ) ×
              (Fin r → DPTheory.Paper06.RoundTranscript D K) × (Fin K → Fin D → ℝ) →
            ℝ
:=
fun {D n K} γ α_emp τ_shift r p =>
  DPTheory.Paper06.empH γ
    (DPTheory.Paper06.precondDataset (DPTheory.Paper06.alg1Basis γ α_emp τ_shift r p.2.1) p.1)
    (DPTheory.Paper06.lcState γ K p.2.2).1
```

### `DPTheory.Paper06.alg1QueryZ` (`def`, L5071)

```lean
def DPTheory.Paper06.alg1QueryZ :
{D n K : ℕ} →
  ℝ →
    ℝ →
      ℝ →
        (r : ℕ) →
          (Fin n → Fin D → ℝ) ×
              ((Fin r → DPTheory.Paper06.RoundTranscript D K) × (Fin K → Fin D → ℝ)) × ℝ →
            ℝ
:=
fun {D n K} γ α_emp τ_shift r p =>
  DPTheory.Paper06.empDualMass γ (DPTheory.Paper06.lcAllQueryPoints γ p.2.1.2)
    (DPTheory.Paper06.precondDataset (DPTheory.Paper06.alg1Basis γ α_emp τ_shift r p.2.1.1) p.1)
```

### `DPTheory.Paper06.alg1QueryM` (`def`, L5096)

```lean
def DPTheory.Paper06.alg1QueryM :
{D n K : ℕ} →
  ℝ →
    ℝ →
      ℝ →
        (r : ℕ) →
          (Fin n → Fin D → ℝ) ×
              (((Fin r → DPTheory.Paper06.RoundTranscript D K) × (Fin K → Fin D → ℝ)) × ℝ) × ℝ →
            Fin (D * D) → ℝ
:=
fun {D n K} γ α_emp τ_shift r p =>
  DPTheory.Paper06.flattenMat
    (DPTheory.Paper06.empSecondMomentMat γ (DPTheory.Paper06.lcAllQueryPoints γ p.2.1.1.2)
      (DPTheory.Paper06.precondDataset (DPTheory.Paper06.alg1Basis γ α_emp τ_shift r p.2.1.1.1)
        p.1))
```

### `DPTheory.Paper06.alg1AdaptiveAccess1Kernel` (`def`, L5129)

```lean
def DPTheory.Paper06.alg1AdaptiveAccess1Kernel :
{D n K R : ℕ} →
  DPTheory.Paper06.Alg1PrivacySpec D n K R →
    ℝ →
      ℝ →
        (r : ℕ) →
          ProbabilityTheory.Kernel (Fin n → Fin D → ℝ)
              (Fin r → DPTheory.Paper06.RoundTranscript D K) →
            (k : ℕ) →
              ProbabilityTheory.Kernel (Fin n → Fin D → ℝ)
                ((Fin r → DPTheory.Paper06.RoundTranscript D K) × (Fin k → Fin D → ℝ))
:=
fun {D n K R} sp α_emp τ_shift r prev x =>
  Nat.brecOn x (DPTheory.Paper06.alg1AdaptiveAccess1Kernel._f sp α_emp τ_shift r prev)
```

### `DPTheory.Paper06.alg1AdaptiveRoundAppendKernel` (`def`, L5162)

```lean
def DPTheory.Paper06.alg1AdaptiveRoundAppendKernel :
{D n K R : ℕ} →
  DPTheory.Paper06.Alg1PrivacySpec D n K R →
    ℝ →
      ℝ →
        (r : ℕ) →
          ProbabilityTheory.Kernel (Fin n → Fin D → ℝ)
              (Fin r → DPTheory.Paper06.RoundTranscript D K) →
            ProbabilityTheory.Kernel (Fin n → Fin D → ℝ)
              (Fin (r + 1) → DPTheory.Paper06.RoundTranscript D K)
:=
fun {D n K R} sp α_emp τ_shift r prev =>
  have κ₁ := DPTheory.Paper06.alg1AdaptiveAccess1Kernel sp α_emp τ_shift r prev K;
  have κ₂ :=
    κ₁.compProd
      (DPTheory.Paper06.gaussianRealKernel (DPTheory.Paper06.alg1QueryH sp.γ α_emp τ_shift r) ⋯
        sp.varL ⋯);
  have κ₃ :=
    κ₂.compProd
      (DPTheory.Paper06.gaussianRealKernel (DPTheory.Paper06.alg1QueryZ sp.γ α_emp τ_shift r) ⋯
        sp.varZ ⋯);
  have κ₄ :=
    κ₃.compProd
      (DPTheory.Paper06.gaussianVecKernel (DPTheory.Paper06.alg1QueryM sp.γ α_emp τ_shift r) ⋯
        sp.varM ⋯);
  κ₄.map fun p => Fin.snoc p.1.1.1.1 (((p.1.1.1.2, p.1.1.2), p.1.2), p.2)
```

### `DPTheory.Paper06.alg1AdaptiveTranscriptKernel` (`def`, L5195)

```lean
def DPTheory.Paper06.alg1AdaptiveTranscriptKernel :
{D n K R : ℕ} →
  DPTheory.Paper06.Alg1PrivacySpec D n K R →
    ℝ →
      ℝ →
        (r : ℕ) →
          ProbabilityTheory.Kernel (Fin n → Fin D → ℝ)
            (Fin r → DPTheory.Paper06.RoundTranscript D K)
:=
fun {D n K R} sp α_emp τ_shift x =>
  Nat.brecOn x (DPTheory.Paper06.alg1AdaptiveTranscriptKernel._f sp α_emp τ_shift)
```

### `DPTheory.Paper06.alg1AdaptiveTranscript` (`def`, L5216)

```lean
def DPTheory.Paper06.alg1AdaptiveTranscript :
{D n K R : ℕ} →
  DPTheory.Paper06.Alg1PrivacySpec D n K R →
    ℝ →
      ℝ →
        (r : ℕ) →
          (Fin n → Fin D → ℝ) → MeasureTheory.Measure (Fin r → DPTheory.Paper06.RoundTranscript D K)
:=
fun {D n K R} sp α_emp τ_shift r S =>
  (DPTheory.Paper06.alg1AdaptiveTranscriptKernel sp α_emp τ_shift r) S
```

### `DPTheory.Paper06.alg1AdaptiveOutputKernel` (`def`, L5222)

```lean
def DPTheory.Paper06.alg1AdaptiveOutputKernel :
{D n K R : ℕ} →
  DPTheory.Paper06.Alg1PrivacySpec D n K R →
    ℝ → ℝ → ℕ → ProbabilityTheory.Kernel (Fin n → Fin D → ℝ) (DPTheory.Paper06.Alg1Output D)
:=
fun {D n K R} sp α_emp τ_shift r =>
  (DPTheory.Paper06.alg1AdaptiveTranscriptKernel sp α_emp τ_shift r).map
    (DPTheory.Paper06.alg1DecodeOutput sp.γ α_emp τ_shift r)
```

### `DPTheory.Paper06.alg1AdaptiveOutput` (`def`, L5235)

```lean
def DPTheory.Paper06.alg1AdaptiveOutput :
{D n K R : ℕ} →
  DPTheory.Paper06.Alg1PrivacySpec D n K R →
    ℝ → ℝ → ℕ → (Fin n → Fin D → ℝ) → MeasureTheory.Measure (DPTheory.Paper06.Alg1Output D)
:=
fun {D n K R} sp α_emp τ_shift r S =>
  (DPTheory.Paper06.alg1AdaptiveOutputKernel sp α_emp τ_shift r) S
```

### `DPTheory.Paper06.roundCount` (`def`, L5496)

```lean
def DPTheory.Paper06.roundCount :
ℕ → ℝ → ℕ
:=
fun D ρ₀ => ⌈↑D * Real.log (1 / ρ₀) / Real.log 1.35⌉₊
```

### `DPTheory.Paper06.alg1InnerSteps` (`def`, L6039)

```lean
def DPTheory.Paper06.alg1InnerSteps :
ℕ → ℝ → ℕ
:=
fun D α => ⌈10 / (1 / (8 * ↑D) * √(α / 4))⌉₊
```

### `DPTheory.Paper06.alg1SampleThreshold` (`def`, L6050)

```lean
def DPTheory.Paper06.alg1SampleThreshold :
ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
:=
fun D α β ε δ ρ₀ =>
  have R := DPTheory.Paper06.roundCount D ρ₀;
  have α_emp := α / 4;
  have ρ := DPTheory.Paper06.rhoBudget ε δ;
  have β₀ := β / (10 * ↑R);
  have M₀ := √↑D + √(2 * Real.log (1 / β₀));
  1300 * ↑D * √↑R * M₀ / (α_emp * √ρ)
```

### `DPTheory.Paper06.alg1PrescribedSpec` (`def`, L6085)

```lean
def DPTheory.Paper06.alg1PrescribedSpec :
{D n : ℕ} →
  2 ≤ D →
    0 < n →
      {α ε δ ρ₀ : ℝ} →
        0 < α →
          0 < ε →
            0 < δ →
              δ < 1 →
                0 < ρ₀ →
                  ρ₀ < 1 →
                    DPTheory.Paper06.Alg1PrivacySpec D n (DPTheory.Paper06.alg1InnerSteps D α)
                      (DPTheory.Paper06.roundCount D ρ₀)
:=
fun {D n} hD hn {α ε δ ρ₀} hα0 hε hδ0 hδ1 hρ0 hρ1 =>
  { γ := 1 / (8 * ↑D),
    ρ_round := DPTheory.Paper06.rhoBudget ε δ / ↑(DPTheory.Paper06.roundCount D ρ₀), hn := hn,
    hK := ⋯, hR := ⋯, hρ_pos := ⋯ }
```

### `DPTheory.Paper06.trPrefix` (`def`, L6101)

```lean
def DPTheory.Paper06.trPrefix :
{D K R : ℕ} →
  (Fin R → DPTheory.Paper06.RoundTranscript D K) →
    (m : ℕ) → m ≤ R → Fin m → DPTheory.Paper06.RoundTranscript D K
:=
fun {D K R} tr m hm j => tr ⟨↑j, ⋯⟩
```

### `DPTheory.Paper06.alg1StateAt` (`def`, L6106)

```lean
def DPTheory.Paper06.alg1StateAt :
{D K R : ℕ} →
  ℝ →
    ℝ →
      ℝ →
        (Fin R → DPTheory.Paper06.RoundTranscript D K) →
          (m : ℕ) → m ≤ R → DPTheory.Paper06.Alg1PubState D
:=
fun {D K R} γ α_emp τ_shift tr m hm =>
  DPTheory.Paper06.alg1State γ α_emp τ_shift m (DPTheory.Paper06.trPrefix tr m hm)
```

### `DPTheory.Paper06.alg1BasisAt` (`def`, L6111)

```lean
def DPTheory.Paper06.alg1BasisAt :
{D K R : ℕ} →
  ℝ →
    ℝ →
      ℝ →
        (Fin R → DPTheory.Paper06.RoundTranscript D K) → (m : ℕ) → m ≤ R → Matrix (Fin D) (Fin D) ℝ
:=
fun {D K R} γ α_emp τ_shift tr m hm =>
  DPTheory.Paper06.alg1Basis γ α_emp τ_shift m (DPTheory.Paper06.trPrefix tr m hm)
```

### `DPTheory.Paper06.alg1RoundGradNoise` (`def`, L6128)

```lean
def DPTheory.Paper06.alg1RoundGradNoise :
{D n K R : ℕ} →
  ℝ →
    ℝ →
      ℝ →
        (Fin n → Fin D → ℝ) →
          (Fin R → DPTheory.Paper06.RoundTranscript D K) → Fin R → Fin K → Fin D → ℝ
:=
fun {D n K R} γ α_emp τ_shift S tr r =>
  have B_r := DPTheory.Paper06.alg1BasisAt γ α_emp τ_shift tr ↑r ⋯;
  have gs := (tr r).1.1.1;
  fun k =>
  gs k -
    DPTheory.Paper06.gradEmpPsi γ (DPTheory.Paper06.precondDataset B_r S)
      (DPTheory.Paper06.lcAllQueryPoints γ gs k)
```

### `DPTheory.Paper06.alg1RoundNoiseL` (`def`, L6136)

```lean
def DPTheory.Paper06.alg1RoundNoiseL :
{D n K R : ℕ} →
  ℝ → ℝ → ℝ → (Fin n → Fin D → ℝ) → (Fin R → DPTheory.Paper06.RoundTranscript D K) → Fin R → ℝ
:=
fun {D n K R} γ α_emp τ_shift S tr r =>
  have B_r := DPTheory.Paper06.alg1BasisAt γ α_emp τ_shift tr ↑r ⋯;
  have gs := (tr r).1.1.1;
  (tr r).1.1.2 -
    DPTheory.Paper06.empH γ (DPTheory.Paper06.precondDataset B_r S)
      (DPTheory.Paper06.lcState γ K gs).1
```

### `DPTheory.Paper06.alg1RoundNoiseZ` (`def`, L6143)

```lean
def DPTheory.Paper06.alg1RoundNoiseZ :
{D n K R : ℕ} →
  ℝ → ℝ → ℝ → (Fin n → Fin D → ℝ) → (Fin R → DPTheory.Paper06.RoundTranscript D K) → Fin R → ℝ
:=
fun {D n K R} γ α_emp τ_shift S tr r =>
  have B_r := DPTheory.Paper06.alg1BasisAt γ α_emp τ_shift tr ↑r ⋯;
  have gs := (tr r).1.1.1;
  (tr r).1.2 -
    DPTheory.Paper06.empDualMass γ (DPTheory.Paper06.lcAllQueryPoints γ gs)
      (DPTheory.Paper06.precondDataset B_r S)
```

### `DPTheory.Paper06.alg1RoundNoiseMatE` (`def`, L6150)

```lean
def DPTheory.Paper06.alg1RoundNoiseMatE :
{D n K R : ℕ} →
  ℝ →
    ℝ →
      ℝ →
        (Fin n → Fin D → ℝ) →
          (Fin R → DPTheory.Paper06.RoundTranscript D K) → Fin R → Matrix (Fin D) (Fin D) ℝ
:=
fun {D n K R} γ α_emp τ_shift S tr r =>
  have B_r := DPTheory.Paper06.alg1BasisAt γ α_emp τ_shift tr ↑r ⋯;
  have gs := (tr r).1.1.1;
  DPTheory.Paper06.symmetrizeMat
    (DPTheory.Paper06.unflattenMat (tr r).2 -
      DPTheory.Paper06.empSecondMomentMat γ (DPTheory.Paper06.lcAllQueryPoints γ gs)
        (DPTheory.Paper06.precondDataset B_r S))
```

### `DPTheory.Paper06.alg1RoundTrajectory` (`def`, L6189)

```lean
def DPTheory.Paper06.alg1RoundTrajectory :
{D n K R : ℕ} →
  0 < n →
    0 < K →
      {γ : ℝ} →
        0 < γ →
          ℝ →
            ℝ →
              (Fin n → Fin D → ℝ) →
                (Fin R → DPTheory.Paper06.RoundTranscript D K) →
                  Fin R → DPTheory.Paper06.LCTrajectory D n K
:=
fun {D n K R} hn hK {γ} hγ α_emp τ_shift S tr r =>
  { γ := γ, hγ := hγ, hn := hn, hK := hK,
    S_tilde :=
      DPTheory.Paper06.precondDataset (DPTheory.Paper06.alg1BasisAt γ α_emp τ_shift tr ↑r ⋯) S,
    hnorm := ⋯, ξ := DPTheory.Paper06.alg1RoundGradNoise γ α_emp τ_shift S tr r,
    y := fun i => (DPTheory.Paper06.lcState γ ↑i fun j => (tr r).1.1.1 ⟨↑j, ⋯⟩).1,
    z := fun i => (DPTheory.Paper06.lcState γ ↑i fun j => (tr r).1.1.1 ⟨↑j, ⋯⟩).2,
    x := DPTheory.Paper06.lcAllQueryPoints γ (tr r).1.1.1, hy0 := ⋯, hz0 := ⋯, hx_def := ⋯,
    hy_step := ⋯, hz_step := ⋯ }
```

### `DPTheory.Paper06.alg1EventE1` (`def`, L6232)

```lean
def DPTheory.Paper06.alg1EventE1 :
{D n K R : ℕ} →
  DPTheory.Paper06.Alg1PrivacySpec D n K R →
    ℝ → ℝ → ℝ → (Fin n → Fin D → ℝ) → Fin R → Set (Fin R → DPTheory.Paper06.RoundTranscript D K)
:=
fun {D n K R} sp α_emp τ_shift β₀ S r =>
  {tr |
    ∑ k, DPTheory.Paper06.normSq (DPTheory.Paper06.alg1RoundGradNoise sp.γ α_emp τ_shift S tr r k) ≤
      ↑sp.varG * (2 * ↑K * ↑D + 3 * Real.log (1 / β₀))}
```

### `DPTheory.Paper06.alg1EventE2` (`def`, L6238)

```lean
def DPTheory.Paper06.alg1EventE2 :
{D n K R : ℕ} →
  DPTheory.Paper06.Alg1PrivacySpec D n K R →
    ℝ → ℝ → ℝ → ℝ → (Fin n → Fin D → ℝ) → Fin R → Set (Fin R → DPTheory.Paper06.RoundTranscript D K)
:=
fun {D n K R} sp α_emp τ_shift S₀ M₀ S r =>
  {tr |
    DPTheory.Paper06.l2Norm
        ((1 / DPTheory.Paper06.bigALCPrev sp.γ K) •
          ∑ k,
            DPTheory.Paper06.alphaLC sp.γ ↑k •
              DPTheory.Paper06.alg1RoundGradNoise sp.γ α_emp τ_shift S tr r k) ≤
      8 / (3 * S₀) * M₀}
```

### `DPTheory.Paper06.alg1EventE3` (`def`, L6245)

```lean
def DPTheory.Paper06.alg1EventE3 :
{D n K R : ℕ} →
  DPTheory.Paper06.Alg1PrivacySpec D n K R →
    ℝ → ℝ → ℝ → ℝ → (Fin n → Fin D → ℝ) → Fin R → Set (Fin R → DPTheory.Paper06.RoundTranscript D K)
:=
fun {D n K R} sp α_emp τ_shift S₀ M₀ S r =>
  {tr |
    |1 / DPTheory.Paper06.bigALCPrev sp.γ K *
          ∑ k,
            DPTheory.Paper06.alphaLC sp.γ ↑k *
              DPTheory.Paper06.dot (DPTheory.Paper06.alg1RoundGradNoise sp.γ α_emp τ_shift S tr r k)
                (DPTheory.Paper06.lcState sp.γ ↑k fun j => (tr r).1.1.1 ⟨↑j, ⋯⟩).2| ≤
      8 / (3 * S₀) * M₀}
```

### `DPTheory.Paper06.alg1EventE4` (`def`, L6255)

```lean
def DPTheory.Paper06.alg1EventE4 :
{D n K R : ℕ} →
  DPTheory.Paper06.Alg1PrivacySpec D n K R →
    ℝ → ℝ → ℝ → ℝ → (Fin n → Fin D → ℝ) → Fin R → Set (Fin R → DPTheory.Paper06.RoundTranscript D K)
:=
fun {D n K R} sp α_emp τ_shift S₀ M₀ S r =>
  {tr |
    |DPTheory.Paper06.alg1RoundNoiseL sp.γ α_emp τ_shift S tr r| ≤ 4 * M₀ / S₀ ∧
      |DPTheory.Paper06.alg1RoundNoiseZ sp.γ α_emp τ_shift S tr r| ≤ 4 * M₀ / S₀}
```

### `DPTheory.Paper06.alg1EventE5` (`def`, L6261)

```lean
def DPTheory.Paper06.alg1EventE5 :
{D n K R : ℕ} →
  DPTheory.Paper06.Alg1PrivacySpec D n K R →
    ℝ → ℝ → ℝ → ℝ → (Fin n → Fin D → ℝ) → Fin R → Set (Fin R → DPTheory.Paper06.RoundTranscript D K)
:=
fun {D n K R} sp α_emp τ_shift S₀ M₀ S r =>
  {tr |
    DPTheory.Paper06.OpNormLe (DPTheory.Paper06.alg1RoundNoiseMatE sp.γ α_emp τ_shift S tr r)
      (8 * M₀ / (√3 * S₀))}
```

### `DPTheory.Paper06.alg1FailureSet` (`def`, L6395)

```lean
def DPTheory.Paper06.alg1FailureSet :
{D n : ℕ} → (Fin n → Fin D → ℝ) → ℝ → Set (DPTheory.Paper06.Alg1Output D)
:=
fun {D n} S α =>
  {o |
    match o with
    | Sum.inl PUnit.unit => True
    | Sum.inr w => w = 0 ∨ α / 4 ≤ DPTheory.Paper06.empErr S w}
```

### `DPTheory.Paper06.LabeledEx` (`abbrev`, L6777)

```lean
abbrev DPTheory.Paper06.LabeledEx :
ℕ → Type
:=
fun d => (Fin d → ℝ) × Bool
```

### `DPTheory.Paper06.signBool` (`def`, L6780)

```lean
def DPTheory.Paper06.signBool :
Bool → ℝ
:=
fun b => if b = true then 1 else -1
```

### `DPTheory.Paper06.liftLabeled` (`def`, L6783)

```lean
def DPTheory.Paper06.liftLabeled :
{d : ℕ} → DPTheory.Paper06.LabeledEx d → Fin (d + 1) → ℝ
:=
fun {d} ex => Fin.snoc (DPTheory.Paper06.signBool ex.2 • ex.1) (DPTheory.Paper06.signBool ex.2)
```

### `DPTheory.Paper06.liftSample` (`def`, L6828)

```lean
def DPTheory.Paper06.liftSample :
{d n : ℕ} → (Fin n → DPTheory.Paper06.LabeledEx d) → Fin n → Fin (d + 1) → ℝ
:=
fun {d n} Z i => DPTheory.Paper06.liftLabeled (Z i)
```

### `DPTheory.Paper06.misclassSet` (`def`, L6864)

```lean
def DPTheory.Paper06.misclassSet :
{d : ℕ} → (Fin (d + 1) → ℝ) → Set (DPTheory.Paper06.LabeledEx d)
:=
fun {d} w => {ex | DPTheory.Paper06.dot w (DPTheory.Paper06.liftLabeled ex) ≤ 0}
```

### `DPTheory.Paper06.popErr` (`def`, L6873)

```lean
def DPTheory.Paper06.popErr :
{d : ℕ} → MeasureTheory.Measure (DPTheory.Paper06.LabeledEx d) → (Fin (d + 1) → ℝ) → ℝ
:=
fun {d} 𝒟 w => (𝒟 (DPTheory.Paper06.misclassSet w)).toReal
```

### `DPTheory.Paper06.outputPopErr` (`def`, L6918)

```lean
def DPTheory.Paper06.outputPopErr :
{d : ℕ} →
  MeasureTheory.Measure (DPTheory.Paper06.LabeledEx d) → DPTheory.Paper06.Alg1Output (d + 1) → ℝ
:=
fun {d} 𝒟 x =>
  match x with
  | Sum.inl PUnit.unit => 1
  | Sum.inr w => DPTheory.Paper06.popErr 𝒟 w
```

### `DPTheory.Paper06.iidSampleLaw` (`def`, L6939)

```lean
def DPTheory.Paper06.iidSampleLaw :
{d : ℕ} →
  MeasureTheory.Measure (DPTheory.Paper06.LabeledEx d) →
    (n : ℕ) → MeasureTheory.Measure (Fin n → DPTheory.Paper06.LabeledEx d)
:=
fun {d} 𝒟 n => MeasureTheory.Measure.pi fun x => 𝒟
```

### `DPTheory.Paper06.alg1PACJointLaw` (`def`, L6948)

```lean
def DPTheory.Paper06.alg1PACJointLaw :
{d n K R : ℕ} →
  MeasureTheory.Measure (DPTheory.Paper06.LabeledEx d) →
    DPTheory.Paper06.Alg1PrivacySpec (d + 1) n K R →
      ℝ →
        ℝ →
          MeasureTheory.Measure
            ((Fin n → DPTheory.Paper06.LabeledEx d) × DPTheory.Paper06.Alg1Output (d + 1))
:=
fun {d n K R} 𝒟 sp α_emp τ_shift =>
  (DPTheory.Paper06.iidSampleLaw 𝒟 n).compProd
    ((DPTheory.Paper06.alg1AdaptiveOutputKernel sp α_emp τ_shift R).comap
      DPTheory.Paper06.liftSample ⋯)
```

### `DPTheory.Paper06.gridRoundness` (`def`, L6962)

```lean
def DPTheory.Paper06.gridRoundness :
ℕ → ℝ → ℝ
:=
fun d U => 1 / (2 * U * ↑(d + 1) * (U * √↑(d + 1)) ^ (d + 1))
```

### `DPTheory.Paper06.vcSampleThreshold` (`def`, L7099)

```lean
def DPTheory.Paper06.vcSampleThreshold :
ℝ → ℕ → ℝ → ℝ → ℝ
:=
fun C_VC d α β => C_VC * (↑(d + 1) * Real.log (1 / α) + Real.log (1 / β)) / α
```

### `DPTheory.Paper06.HalfspaceRelativeVCBound` (`def`, L7104)

```lean
def DPTheory.Paper06.HalfspaceRelativeVCBound :
ℝ → Prop
:=
fun C_VC =>
  0 < C_VC ∧
    ∀ (d m : ℕ),
      1 ≤ d →
        0 < m →
          ∀ {α β : ℝ},
            0 < α →
              α < 1 / 2 →
                0 < β →
                  β < 1 / 2 →
                    ∀ (𝒟 : MeasureTheory.Measure (DPTheory.Paper06.LabeledEx d))
                      [MeasureTheory.IsProbabilityMeasure 𝒟],
                      DPTheory.Paper06.vcSampleThreshold C_VC d α β ≤ ↑m →
                        (DPTheory.Paper06.iidSampleLaw 𝒟 m)
                            {Z |
                              ∃ w,
                                DPTheory.Paper06.empErr (DPTheory.Paper06.liftSample Z) w ≤ α / 4 ∧
                                  DPTheory.Paper06.popErr 𝒟 w > α} ≤
                          ENNReal.ofReal (β / 2)
```

### `DPTheory.Paper06.SingValBounds` (`def`, L7784)

```lean
def DPTheory.Paper06.SingValBounds :
{D : ℕ} → Matrix (Fin D) (Fin D) ℝ → ℝ → ℝ → Prop
:=
fun {D} A smin smax =>
  0 < smin ∧
    smin ≤ smax ∧
      (∀ (v : Fin D → ℝ), smin * DPTheory.Paper06.l2Norm v ≤ DPTheory.Paper06.l2Norm (A.mulVec v)) ∧
        ∀ (v : Fin D → ℝ), DPTheory.Paper06.l2Norm (A.mulVec v) ≤ smax * DPTheory.Paper06.l2Norm v
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (275)

### `DPTheory.Paper06.clip_ge_left` (`theorem`, L114)

```lean
theorem DPTheory.Paper06.clip_ge_left :
∀ {a b z : ℝ}, a ≤ b → a ≤ DPTheory.Paper06.clip a b z
```

### `DPTheory.Paper06.clip_le_right` (`theorem`, L117)

```lean
theorem DPTheory.Paper06.clip_le_right :
∀ (a b z : ℝ), DPTheory.Paper06.clip a b z ≤ b
```

### `DPTheory.Paper06.clip_eq_self` (`theorem`, L120)

```lean
theorem DPTheory.Paper06.clip_eq_self :
∀ {a b z : ℝ}, a ≤ z → z ≤ b → DPTheory.Paper06.clip a b z = z
```

### `DPTheory.Paper06.clip_eq_left` (`theorem`, L124)

```lean
theorem DPTheory.Paper06.clip_eq_left :
∀ {a b z : ℝ}, a ≤ b → z ≤ a → DPTheory.Paper06.clip a b z = a
```

### `DPTheory.Paper06.clip_eq_right` (`theorem`, L128)

```lean
theorem DPTheory.Paper06.clip_eq_right :
∀ {a b z : ℝ}, a ≤ b → b ≤ z → DPTheory.Paper06.clip a b z = b
```

### `DPTheory.Paper06.dot_comm` (`theorem`, L132)

```lean
theorem DPTheory.Paper06.dot_comm :
∀ {D : ℕ} (u v : Fin D → ℝ), DPTheory.Paper06.dot u v = DPTheory.Paper06.dot v u
```

### `DPTheory.Paper06.dot_self` (`theorem`, L136)

```lean
theorem DPTheory.Paper06.dot_self :
∀ {D : ℕ} (u : Fin D → ℝ), DPTheory.Paper06.dot u u = DPTheory.Paper06.normSq u
```

### `DPTheory.Paper06.normSq_nonneg` (`theorem`, L140)

```lean
theorem DPTheory.Paper06.normSq_nonneg :
∀ {D : ℕ} (u : Fin D → ℝ), 0 ≤ DPTheory.Paper06.normSq u
```

### `DPTheory.Paper06.l2Norm_nonneg` (`theorem`, L143)

```lean
theorem DPTheory.Paper06.l2Norm_nonneg :
∀ {D : ℕ} (u : Fin D → ℝ), 0 ≤ DPTheory.Paper06.l2Norm u
```

### `DPTheory.Paper06.l2Norm_sq` (`theorem`, L146)

```lean
theorem DPTheory.Paper06.l2Norm_sq :
∀ {D : ℕ} (u : Fin D → ℝ), DPTheory.Paper06.l2Norm u ^ 2 = DPTheory.Paper06.normSq u
```

### `DPTheory.Paper06.l2Norm_eq_zero_iff` (`theorem`, L149)

```lean
theorem DPTheory.Paper06.l2Norm_eq_zero_iff :
∀ {D : ℕ} {u : Fin D → ℝ}, DPTheory.Paper06.l2Norm u = 0 ↔ u = 0
```

### `DPTheory.Paper06.normSq_eq_zero_iff` (`theorem`, L162)

```lean
theorem DPTheory.Paper06.normSq_eq_zero_iff :
∀ {D : ℕ} {u : Fin D → ℝ}, DPTheory.Paper06.normSq u = 0 ↔ u = 0
```

### `DPTheory.Paper06.dot_zero_left` (`theorem`, L167)

```lean
theorem DPTheory.Paper06.dot_zero_left :
∀ {D : ℕ} (v : Fin D → ℝ), DPTheory.Paper06.dot 0 v = 0
```

### `DPTheory.Paper06.dot_zero_right` (`theorem`, L170)

```lean
theorem DPTheory.Paper06.dot_zero_right :
∀ {D : ℕ} (u : Fin D → ℝ), DPTheory.Paper06.dot u 0 = 0
```

### `DPTheory.Paper06.dot_neg_left` (`theorem`, L173)

```lean
theorem DPTheory.Paper06.dot_neg_left :
∀ {D : ℕ} (u v : Fin D → ℝ), DPTheory.Paper06.dot (-u) v = -DPTheory.Paper06.dot u v
```

### `DPTheory.Paper06.dot_neg_right` (`theorem`, L176)

```lean
theorem DPTheory.Paper06.dot_neg_right :
∀ {D : ℕ} (u v : Fin D → ℝ), DPTheory.Paper06.dot u (-v) = -DPTheory.Paper06.dot u v
```

### `DPTheory.Paper06.dot_smul_left` (`theorem`, L179)

```lean
theorem DPTheory.Paper06.dot_smul_left :
∀ {D : ℕ} (c : ℝ) (u v : Fin D → ℝ), DPTheory.Paper06.dot (c • u) v = c * DPTheory.Paper06.dot u v
```

### `DPTheory.Paper06.dot_smul_right` (`theorem`, L184)

```lean
theorem DPTheory.Paper06.dot_smul_right :
∀ {D : ℕ} (c : ℝ) (u v : Fin D → ℝ), DPTheory.Paper06.dot u (c • v) = c * DPTheory.Paper06.dot u v
```

### `DPTheory.Paper06.dot_add_left` (`theorem`, L187)

```lean
theorem DPTheory.Paper06.dot_add_left :
∀ {D : ℕ} (u₁ u₂ v : Fin D → ℝ),
  DPTheory.Paper06.dot (u₁ + u₂) v = DPTheory.Paper06.dot u₁ v + DPTheory.Paper06.dot u₂ v
```

### `DPTheory.Paper06.dot_add_right` (`theorem`, L192)

```lean
theorem DPTheory.Paper06.dot_add_right :
∀ {D : ℕ} (u v₁ v₂ : Fin D → ℝ),
  DPTheory.Paper06.dot u (v₁ + v₂) = DPTheory.Paper06.dot u v₁ + DPTheory.Paper06.dot u v₂
```

### `DPTheory.Paper06.dot_sub_left` (`theorem`, L195)

```lean
theorem DPTheory.Paper06.dot_sub_left :
∀ {D : ℕ} (u₁ u₂ v : Fin D → ℝ),
  DPTheory.Paper06.dot (u₁ - u₂) v = DPTheory.Paper06.dot u₁ v - DPTheory.Paper06.dot u₂ v
```

### `DPTheory.Paper06.dot_sub_right` (`theorem`, L200)

```lean
theorem DPTheory.Paper06.dot_sub_right :
∀ {D : ℕ} (u v₁ v₂ : Fin D → ℝ),
  DPTheory.Paper06.dot u (v₁ - v₂) = DPTheory.Paper06.dot u v₁ - DPTheory.Paper06.dot u v₂
```

### `DPTheory.Paper06.dot_sum_left` (`theorem`, L203)

```lean
theorem DPTheory.Paper06.dot_sum_left :
∀ {D : ℕ} {ι : Type u_1} (s : Finset ι) (f : ι → Fin D → ℝ) (v : Fin D → ℝ),
  DPTheory.Paper06.dot (∑ i ∈ s, f i) v = ∑ i ∈ s, DPTheory.Paper06.dot (f i) v
```

### `DPTheory.Paper06.dot_sum_right` (`theorem`, L211)

```lean
theorem DPTheory.Paper06.dot_sum_right :
∀ {D : ℕ} {ι : Type u_1} (s : Finset ι) (u : Fin D → ℝ) (f : ι → Fin D → ℝ),
  DPTheory.Paper06.dot u (∑ i ∈ s, f i) = ∑ i ∈ s, DPTheory.Paper06.dot u (f i)
```

### `DPTheory.Paper06.normSq_smul` (`theorem`, L216)

```lean
theorem DPTheory.Paper06.normSq_smul :
∀ {D : ℕ} (c : ℝ) (u : Fin D → ℝ),
  DPTheory.Paper06.normSq (c • u) = c ^ 2 * DPTheory.Paper06.normSq u
```

### `DPTheory.Paper06.l2Norm_smul` (`theorem`, L221)

```lean
theorem DPTheory.Paper06.l2Norm_smul :
∀ {D : ℕ} (c : ℝ) (u : Fin D → ℝ), DPTheory.Paper06.l2Norm (c • u) = |c| * DPTheory.Paper06.l2Norm u
```

### `DPTheory.Paper06.normSq_neg` (`theorem`, L225)

```lean
theorem DPTheory.Paper06.normSq_neg :
∀ {D : ℕ} (u : Fin D → ℝ), DPTheory.Paper06.normSq (-u) = DPTheory.Paper06.normSq u
```

### `DPTheory.Paper06.l2Norm_neg` (`theorem`, L229)

```lean
theorem DPTheory.Paper06.l2Norm_neg :
∀ {D : ℕ} (u : Fin D → ℝ), DPTheory.Paper06.l2Norm (-u) = DPTheory.Paper06.l2Norm u
```

### `DPTheory.Paper06.normSq_add` (`theorem`, L233)

```lean
theorem DPTheory.Paper06.normSq_add :
∀ {D : ℕ} (u v : Fin D → ℝ),
  DPTheory.Paper06.normSq (u + v) =
    DPTheory.Paper06.normSq u + 2 * DPTheory.Paper06.dot u v + DPTheory.Paper06.normSq v
```

### `DPTheory.Paper06.normSq_sub` (`theorem`, L239)

```lean
theorem DPTheory.Paper06.normSq_sub :
∀ {D : ℕ} (u v : Fin D → ℝ),
  DPTheory.Paper06.normSq (u - v) =
    DPTheory.Paper06.normSq u - 2 * DPTheory.Paper06.dot u v + DPTheory.Paper06.normSq v
```

### `DPTheory.Paper06.dot_sq_le_normSq_mul` (`theorem`, L245)

```lean
theorem DPTheory.Paper06.dot_sq_le_normSq_mul :
∀ {D : ℕ} (u v : Fin D → ℝ),
  DPTheory.Paper06.dot u v ^ 2 ≤ DPTheory.Paper06.normSq u * DPTheory.Paper06.normSq v
```

### `DPTheory.Paper06.abs_dot_le_l2Norm_mul` (`theorem`, L251)

```lean
theorem DPTheory.Paper06.abs_dot_le_l2Norm_mul :
∀ {D : ℕ} (u v : Fin D → ℝ),
  |DPTheory.Paper06.dot u v| ≤ DPTheory.Paper06.l2Norm u * DPTheory.Paper06.l2Norm v
```

### `DPTheory.Paper06.dot_le_l2Norm_mul` (`theorem`, L259)

```lean
theorem DPTheory.Paper06.dot_le_l2Norm_mul :
∀ {D : ℕ} (u v : Fin D → ℝ),
  DPTheory.Paper06.dot u v ≤ DPTheory.Paper06.l2Norm u * DPTheory.Paper06.l2Norm v
```

### `DPTheory.Paper06.l2Norm_add_le` (`theorem`, L263)

```lean
theorem DPTheory.Paper06.l2Norm_add_le :
∀ {D : ℕ} (u v : Fin D → ℝ),
  DPTheory.Paper06.l2Norm (u + v) ≤ DPTheory.Paper06.l2Norm u + DPTheory.Paper06.l2Norm v
```

### `DPTheory.Paper06.l2Norm_sub_le` (`theorem`, L272)

```lean
theorem DPTheory.Paper06.l2Norm_sub_le :
∀ {D : ℕ} (u v : Fin D → ℝ),
  DPTheory.Paper06.l2Norm (u - v) ≤ DPTheory.Paper06.l2Norm u + DPTheory.Paper06.l2Norm v
```

### `DPTheory.Paper06.l2Norm_sum_le` (`theorem`, L277)

```lean
theorem DPTheory.Paper06.l2Norm_sum_le :
∀ {D : ℕ} {ι : Type u_1} (s : Finset ι) (f : ι → Fin D → ℝ),
  DPTheory.Paper06.l2Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, DPTheory.Paper06.l2Norm (f i)
```

### `DPTheory.Paper06.projBall_mem` (`theorem`, L290)

```lean
theorem DPTheory.Paper06.projBall_mem :
∀ {D : ℕ} (w : Fin D → ℝ), DPTheory.Paper06.l2Norm (DPTheory.Paper06.projBall w) ≤ 1
```

### `DPTheory.Paper06.projBall_optimality` (`theorem`, L297)

```lean
theorem DPTheory.Paper06.projBall_optimality :
∀ {D : ℕ} (w u : Fin D → ℝ),
  DPTheory.Paper06.l2Norm u ≤ 1 →
    0 ≤ DPTheory.Paper06.dot (DPTheory.Paper06.projBall w - w) (u - DPTheory.Paper06.projBall w)
```

### `DPTheory.Paper06.projBall_prox_max` (`theorem`, L320)

```lean
theorem DPTheory.Paper06.projBall_prox_max :
∀ {D : ℕ} {β : ℝ},
  0 < β →
    ∀ (x g v : Fin D → ℝ),
      DPTheory.Paper06.l2Norm v ≤ 1 →
        have y := DPTheory.Paper06.projBall (x - (1 / (2 * β)) • g);
        DPTheory.Paper06.dot g (x - v) - β * DPTheory.Paper06.normSq (x - v) ≤
          DPTheory.Paper06.dot g (x - y) - β * DPTheory.Paper06.normSq (x - y)
```

### `DPTheory.Paper06.l2Norm_normalizeVec_le_one` (`theorem`, L352)

```lean
theorem DPTheory.Paper06.l2Norm_normalizeVec_le_one :
∀ {D : ℕ} (v : Fin D → ℝ), DPTheory.Paper06.l2Norm (DPTheory.Paper06.normalizeVec v) ≤ 1
```

### `DPTheory.Paper06.l2Norm_normalizeVec_eq_one` (`theorem`, L360)

```lean
theorem DPTheory.Paper06.l2Norm_normalizeVec_eq_one :
∀ {D : ℕ} {v : Fin D → ℝ}, v ≠ 0 → DPTheory.Paper06.l2Norm (DPTheory.Paper06.normalizeVec v) = 1
```

### `DPTheory.Paper06.qGamma_nonneg` (`theorem`, L384)

```lean
theorem DPTheory.Paper06.qGamma_nonneg :
∀ (γ t : ℝ), 0 ≤ DPTheory.Paper06.qGamma γ t
```

### `DPTheory.Paper06.qGamma_le_one` (`theorem`, L387)

```lean
theorem DPTheory.Paper06.qGamma_le_one :
∀ (γ t : ℝ), DPTheory.Paper06.qGamma γ t ≤ 1
```

### `DPTheory.Paper06.qGamma_of_nonpos` (`theorem`, L390)

```lean
theorem DPTheory.Paper06.qGamma_of_nonpos :
∀ {γ t : ℝ}, 0 < γ → t ≤ 0 → DPTheory.Paper06.qGamma γ t = 1
```

### `DPTheory.Paper06.qGamma_of_mem` (`theorem`, L396)

```lean
theorem DPTheory.Paper06.qGamma_of_mem :
∀ {γ t : ℝ}, 0 < γ → 0 ≤ t → t ≤ γ → DPTheory.Paper06.qGamma γ t = (γ - t) / γ
```

### `DPTheory.Paper06.qGamma_of_ge` (`theorem`, L403)

```lean
theorem DPTheory.Paper06.qGamma_of_ge :
∀ {γ t : ℝ}, 0 < γ → γ ≤ t → DPTheory.Paper06.qGamma γ t = 0
```

### `DPTheory.Paper06.hGamma_nonneg` (`theorem`, L407)

```lean
theorem DPTheory.Paper06.hGamma_nonneg :
∀ (γ t : ℝ), 0 ≤ DPTheory.Paper06.hGamma γ t
```

### `DPTheory.Paper06.hGamma_le_one` (`theorem`, L409)

```lean
theorem DPTheory.Paper06.hGamma_le_one :
∀ (γ t : ℝ), DPTheory.Paper06.hGamma γ t ≤ 1
```

### `DPTheory.Paper06.hGamma_of_nonpos` (`theorem`, L413)

```lean
theorem DPTheory.Paper06.hGamma_of_nonpos :
∀ {γ t : ℝ}, 0 < γ → t ≤ 0 → DPTheory.Paper06.hGamma γ t = 1
```

### `DPTheory.Paper06.hGamma_of_mem` (`theorem`, L416)

```lean
theorem DPTheory.Paper06.hGamma_of_mem :
∀ {γ t : ℝ}, 0 < γ → 0 ≤ t → t ≤ γ → DPTheory.Paper06.hGamma γ t = ((γ - t) / γ) ^ 2
```

### `DPTheory.Paper06.hGamma_of_ge` (`theorem`, L420)

```lean
theorem DPTheory.Paper06.hGamma_of_ge :
∀ {γ t : ℝ}, 0 < γ → γ ≤ t → DPTheory.Paper06.hGamma γ t = 0
```

### `DPTheory.Paper06.psiGamma_nonneg` (`theorem`, L423)

```lean
theorem DPTheory.Paper06.psiGamma_nonneg :
∀ {γ : ℝ}, 0 < γ → ∀ (t : ℝ), 0 ≤ DPTheory.Paper06.psiGamma γ t
```

### `DPTheory.Paper06.hGamma_eq_min` (`theorem`, L430)

```lean
theorem DPTheory.Paper06.hGamma_eq_min :
∀ {γ : ℝ},
  0 < γ → ∀ (t : ℝ), DPTheory.Paper06.hGamma γ t = min 1 (2 / γ * DPTheory.Paper06.psiGamma γ t)
```

### `DPTheory.Paper06.pd_pointwise_identity` (`theorem`, L459)

```lean
theorem DPTheory.Paper06.pd_pointwise_identity :
∀ {γ : ℝ},
  0 < γ →
    ∀ (t : ℝ),
      DPTheory.Paper06.qGamma γ t * (γ - t) =
        DPTheory.Paper06.psiGamma γ t + γ / 2 * DPTheory.Paper06.qGamma γ t ^ 2
```

### `DPTheory.Paper06.pd_pointwise_ge` (`theorem`, L477)

```lean
theorem DPTheory.Paper06.pd_pointwise_ge :
∀ {γ : ℝ}, 0 < γ → ∀ (t : ℝ), DPTheory.Paper06.psiGamma γ t ≤ DPTheory.Paper06.qGamma γ t * (γ - t)
```

### `DPTheory.Paper06.halting_sandwich_pointwise` (`theorem`, L484)

```lean
theorem DPTheory.Paper06.halting_sandwich_pointwise :
∀ {γ : ℝ},
  0 < γ →
    ∀ (t : ℝ),
      (if t ≤ 0 then 1 else 0) ≤ DPTheory.Paper06.hGamma γ t ∧
        DPTheory.Paper06.hGamma γ t ≤ 2 / γ * DPTheory.Paper06.psiGamma γ t
```

### `DPTheory.Paper06.psiGamma_convex_and_smooth` (`theorem`, L495)

```lean
theorem DPTheory.Paper06.psiGamma_convex_and_smooth :
∀ {γ : ℝ},
  0 < γ →
    ∀ (s t : ℝ),
      DPTheory.Paper06.psiGamma γ t - DPTheory.Paper06.qGamma γ t * (s - t) ≤
          DPTheory.Paper06.psiGamma γ s ∧
        DPTheory.Paper06.psiGamma γ s ≤
          DPTheory.Paper06.psiGamma γ t - DPTheory.Paper06.qGamma γ t * (s - t) +
            (s - t) ^ 2 / (2 * γ)
```

### `DPTheory.Paper06.psiGamma_lipschitz` (`theorem`, L607)

```lean
theorem DPTheory.Paper06.psiGamma_lipschitz :
∀ {γ : ℝ},
  0 < γ → ∀ (s t : ℝ), |DPTheory.Paper06.psiGamma γ s - DPTheory.Paper06.psiGamma γ t| ≤ |s - t|
```

### `DPTheory.Paper06.qGamma_lipschitz` (`theorem`, L629)

```lean
theorem DPTheory.Paper06.qGamma_lipschitz :
∀ {γ : ℝ},
  0 < γ → ∀ (s t : ℝ), |DPTheory.Paper06.qGamma γ s - DPTheory.Paper06.qGamma γ t| ≤ |s - t| / γ
```

### `DPTheory.Paper06.halting_sandwich` (`theorem`, L678)

```lean
theorem DPTheory.Paper06.halting_sandwich :
∀ {D n : ℕ} {γ : ℝ},
  0 < γ →
    ∀ (S : Fin n → Fin D → ℝ) (u : Fin D → ℝ),
      DPTheory.Paper06.empErr S u ≤ DPTheory.Paper06.empH γ S u ∧
        DPTheory.Paper06.empH γ S u ≤ 2 / γ * DPTheory.Paper06.empPsi γ S u
```

### `DPTheory.Paper06.empH_zero` (`theorem`, L691)

```lean
theorem DPTheory.Paper06.empH_zero :
∀ {D n : ℕ}, 0 < n → ∀ {γ : ℝ}, 0 < γ → ∀ (S : Fin n → Fin D → ℝ), DPTheory.Paper06.empH γ S 0 = 1
```

### `DPTheory.Paper06.empPsi_convex_and_smooth` (`theorem`, L701)

```lean
theorem DPTheory.Paper06.empPsi_convex_and_smooth :
∀ {D n : ℕ},
  0 < n →
    ∀ {γ : ℝ},
      0 < γ →
        ∀ (S : Fin n → Fin D → ℝ),
          (∀ (i : Fin n), DPTheory.Paper06.l2Norm (S i) ≤ 1) →
            ∀ (x y : Fin D → ℝ),
              DPTheory.Paper06.empPsi γ S x +
                    DPTheory.Paper06.dot (DPTheory.Paper06.gradEmpPsi γ S x) (y - x) ≤
                  DPTheory.Paper06.empPsi γ S y ∧
                DPTheory.Paper06.empPsi γ S y ≤
                  DPTheory.Paper06.empPsi γ S x +
                      DPTheory.Paper06.dot (DPTheory.Paper06.gradEmpPsi γ S x) (y - x) +
                    DPTheory.Paper06.normSq (y - x) / (2 * γ)
```

### `DPTheory.Paper06.norm_toEuclid` (`theorem`, L760)

```lean
theorem DPTheory.Paper06.norm_toEuclid :
∀ {D : ℕ} (v : Fin D → ℝ), ‖DPTheory.Paper06.toEuclid v‖ = DPTheory.Paper06.l2Norm v
```

### `DPTheory.Paper06.dist_toEuclid` (`theorem`, L766)

```lean
theorem DPTheory.Paper06.dist_toEuclid :
∀ {D : ℕ} (u v : Fin D → ℝ),
  dist (DPTheory.Paper06.toEuclid u) (DPTheory.Paper06.toEuclid v) = DPTheory.Paper06.l2Norm (u - v)
```

### `DPTheory.Paper06.lemma1_roundness_ball_inscribed` (`theorem`, L771)

```lean
theorem DPTheory.Paper06.lemma1_roundness_ball_inscribed :
∀ {D n : ℕ},
  2 ≤ D →
    ∀ {U : ℝ},
      1 ≤ U →
        ∀ (S : Fin n → Fin D → ℝ),
          (∀ (i : Fin n), DPTheory.Paper06.l2Norm (S i) ≤ U * √↑D) →
            ∀ (wstar : Fin D → ℝ),
              1 ≤ DPTheory.Paper06.l2Norm wstar →
                (∀ (i : Fin n), 1 ≤ DPTheory.Paper06.dot wstar (S i)) →
                  have ρ₀ := 1 / (2 * U * √↑D * DPTheory.Paper06.l2Norm wstar);
                  have what := ((1 - ρ₀) / DPTheory.Paper06.l2Norm wstar) • wstar;
                  0 < ρ₀ ∧
                    ρ₀ < 1 / 2 ∧
                      ∀ (w : Fin D → ℝ),
                        DPTheory.Paper06.l2Norm (w - what) ≤ ρ₀ →
                          w ∈ DPTheory.Paper06.feasibleCone S ∧ DPTheory.Paper06.l2Norm w ≤ 1
```

### `DPTheory.Paper06.lemma1_roundness_volume_ratio` (`theorem`, L841)

```lean
theorem DPTheory.Paper06.lemma1_roundness_volume_ratio :
∀ {D n : ℕ},
  0 < D →
    ∀ (S : Fin n → Fin D → ℝ) (what : Fin D → ℝ) {ρ₀ : ℝ},
      0 ≤ ρ₀ →
        (∀ (w : Fin D → ℝ),
            DPTheory.Paper06.l2Norm (w - what) ≤ ρ₀ →
              w ∈ DPTheory.Paper06.feasibleCone S ∧ DPTheory.Paper06.l2Norm w ≤ 1) →
          ENNReal.ofReal (ρ₀ ^ D) * MeasureTheory.volume (Metric.closedBall 0 1) ≤
            MeasureTheory.volume
              (DPTheory.Paper06.toEuclid ''
                (DPTheory.Paper06.feasibleCone S ∩ DPTheory.Paper06.unitBall D))
```

### `DPTheory.Paper06.lemma1_roundness_bool_log` (`theorem`, L871)

```lean
theorem DPTheory.Paper06.lemma1_roundness_bool_log :
∀ {D : ℕ},
  2 ≤ D →
    have ρ₀ := 1 / (2 * ↑D * √↑D ^ D);
    0 < ρ₀ ∧ Real.log (1 / ρ₀) = (↑D + 2) / 2 * Real.log ↑D + Real.log 2
```

### `DPTheory.Paper06.lemma1_hadamard_norm_to_roundness` (`theorem`, L887)

```lean
theorem DPTheory.Paper06.lemma1_hadamard_norm_to_roundness :
∀ {D : ℕ},
  2 ≤ D →
    ∀ {U : ℝ},
      1 ≤ U →
        ∀ (wstar : Fin D → ℝ),
          1 ≤ DPTheory.Paper06.l2Norm wstar →
            (∀ (j : Fin D), |wstar j| ≤ (U * √↑D) ^ D) →
              DPTheory.Paper06.l2Norm wstar ≤ √↑D * (U * √↑D) ^ D ∧
                1 / (2 * U * ↑D * (U * √↑D) ^ D) ≤ 1 / (2 * U * √↑D * DPTheory.Paper06.l2Norm wstar)
```

### `DPTheory.Paper06.renyiDiv_extract_moment` (`theorem`, L932)

```lean
theorem DPTheory.Paper06.renyiDiv_extract_moment :
∀ {β : Type u_1} [inst : MeasurableSpace β] {r : ℝ},
  1 < r →
    ∀ (P Q : MeasureTheory.Measure β) [MeasureTheory.IsProbabilityMeasure P]
      [MeasureTheory.IsProbabilityMeasure Q] {a : ℝ},
      0 ≤ a →
        DPTheory.renyiDiv r P Q ≤ ENNReal.ofReal a →
          P.AbsolutelyContinuous Q ∧
            ∫⁻ (x : β), P.rnDeriv Q x ^ r ∂Q ≤ ENNReal.ofReal (Real.exp ((r - 1) * a))
```

### `DPTheory.Paper06.renyiDiv_le_of_moment` (`theorem`, L961)

```lean
theorem DPTheory.Paper06.renyiDiv_le_of_moment :
∀ {β : Type u_1} [inst : MeasurableSpace β] {r : ℝ},
  1 < r →
    ∀ (P Q : MeasureTheory.Measure β) {a : ℝ},
      0 ≤ a →
        P.AbsolutelyContinuous Q →
          ∫⁻ (x : β), P.rnDeriv Q x ^ r ∂Q ≤ ENNReal.ofReal (Real.exp ((r - 1) * a)) →
            DPTheory.renyiDiv r P Q ≤ ENNReal.ofReal a
```

### `DPTheory.Paper06.renyiDiv_map_equiv` (`theorem`, L984)

```lean
theorem DPTheory.Paper06.renyiDiv_map_equiv :
∀ {β : Type u_1} {γ : Type u_2} [inst : MeasurableSpace β] [inst_1 : MeasurableSpace γ] (r : ℝ)
  (P Q : MeasureTheory.Measure β) [MeasureTheory.IsProbabilityMeasure P]
  [MeasureTheory.IsProbabilityMeasure Q] (e : β ≃ᵐ γ),
  DPTheory.renyiDiv r (MeasureTheory.Measure.map (⇑e) P) (MeasureTheory.Measure.map (⇑e) Q) =
    DPTheory.renyiDiv r P Q
```

### `DPTheory.Paper06.renyiDiv_compProd_of_density` (`theorem`, L1050)

```lean
theorem DPTheory.Paper06.renyiDiv_compProd_of_density :
∀ {β : Type u_1} {γ : Type u_2} [inst : MeasurableSpace β] [inst_1 : MeasurableSpace γ] {r : ℝ},
  1 < r →
    ∀ (P₁ Q₁ : MeasureTheory.Measure β) [MeasureTheory.IsProbabilityMeasure P₁]
      [MeasureTheory.IsProbabilityMeasure Q₁] (κ₁ κ₂ : ProbabilityTheory.Kernel β γ)
      [ProbabilityTheory.IsMarkovKernel κ₁] [ProbabilityTheory.IsMarkovKernel κ₂]
      (g : β × γ → ENNReal),
      Measurable g →
        (∀ (b : β), κ₁ b = (κ₂ b).withDensity fun c => g (b, c)) →
          ∀ {a₁ a₂ : ℝ},
            0 ≤ a₁ →
              0 ≤ a₂ →
                DPTheory.renyiDiv r P₁ Q₁ ≤ ENNReal.ofReal a₁ →
                  (∀ (b : β),
                      ∫⁻ (c : γ), g (b, c) ^ r ∂κ₂ b ≤ ENNReal.ofReal (Real.exp ((r - 1) * a₂))) →
                    DPTheory.renyiDiv r (P₁.compProd κ₁) (Q₁.compProd κ₂) ≤ ENNReal.ofReal (a₁ + a₂)
```

### `DPTheory.Paper06.renyiDiv_prod_le_add` (`theorem`, L1117)

```lean
theorem DPTheory.Paper06.renyiDiv_prod_le_add :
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

### `DPTheory.Paper06.renyiDiv_pi_le_sum` (`theorem`, L1133)

```lean
theorem DPTheory.Paper06.renyiDiv_pi_le_sum :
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

### `DPTheory.Paper06.probZCDP_toProbApproxDP` (`theorem`, L1163)

```lean
theorem DPTheory.Paper06.probZCDP_toProbApproxDP :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {M : α → MeasureTheory.Measure β}
  {Adj : α → α → Prop} {ρ δ : ℝ},
  0 < ρ →
    0 < δ →
      δ < 1 →
        DPTheory.ProbZCDP M Adj ρ → DPTheory.ProbApproxDP M Adj (ρ + 2 * √(ρ * Real.log (1 / δ))) δ
```

### `DPTheory.Paper06.rhoBudget_props` (`theorem`, L1264)

```lean
theorem DPTheory.Paper06.rhoBudget_props :
∀ {ε δ : ℝ},
  0 < ε →
    0 < δ →
      δ < 1 →
        0 < DPTheory.Paper06.rhoBudget ε δ ∧
          DPTheory.Paper06.rhoBudget ε δ +
                2 * √(DPTheory.Paper06.rhoBudget ε δ * Real.log (1 / δ)) =
              ε ∧
            ε ^ 2 / (4 * (Real.log (1 / δ) + ε)) ≤ DPTheory.Paper06.rhoBudget ε δ
```

### `DPTheory.Paper06.rhoBudget_ge_standard` (`theorem`, L1305)

```lean
theorem DPTheory.Paper06.rhoBudget_ge_standard :
∀ {ε δ : ℝ},
  0 < ε →
    ε ≤ 1 → 0 < δ → δ < 1 / 2 → ε ^ 2 / (8 * Real.log (1 / δ)) ≤ DPTheory.Paper06.rhoBudget ε δ
```

### `DPTheory.Paper06.probZCDP_toProbApproxDP_calibrated` (`theorem`, L1327)

```lean
theorem DPTheory.Paper06.probZCDP_toProbApproxDP_calibrated :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {M : α → MeasureTheory.Measure β}
  {Adj : α → α → Prop} {ε δ : ℝ},
  0 < ε →
    0 < δ →
      δ < 1 →
        DPTheory.ProbZCDP M Adj (DPTheory.Paper06.rhoBudget ε δ) → DPTheory.ProbApproxDP M Adj ε δ
```

### `DPTheory.Paper06.renyiDiv_map_le` (`theorem`, L1337)

```lean
theorem DPTheory.Paper06.renyiDiv_map_le :
∀ {β : Type u_1} {γ : Type u_2} [inst : MeasurableSpace β] [inst_1 : MeasurableSpace γ] {r : ℝ},
  1 < r →
    ∀ (P Q : MeasureTheory.Measure β) [MeasureTheory.IsProbabilityMeasure P]
      [MeasureTheory.IsProbabilityMeasure Q] {f : β → γ},
      Measurable f →
        DPTheory.renyiDiv r (MeasureTheory.Measure.map f P) (MeasureTheory.Measure.map f Q) ≤
          DPTheory.renyiDiv r P Q
```

### `DPTheory.Paper06.probZCDP_postprocess_map` (`theorem`, L1515)

```lean
theorem DPTheory.Paper06.probZCDP_postprocess_map :
∀ {α : Type u_1} {β : Type u_2} {γ : Type u_3} [inst : MeasurableSpace β]
  [inst_1 : MeasurableSpace γ] {M : α → MeasureTheory.Measure β} {Adj : α → α → Prop} {ρ : ℝ},
  DPTheory.ProbZCDP M Adj ρ →
    ∀ {f : β → γ},
      Measurable f → DPTheory.ProbZCDP (fun x => MeasureTheory.Measure.map f (M x)) Adj ρ
```

### `DPTheory.Paper06.probApproxDP_postprocess_map` (`theorem`, L1530)

```lean
theorem DPTheory.Paper06.probApproxDP_postprocess_map :
∀ {α : Type u_1} {β : Type u_2} {γ : Type u_3} [inst : MeasurableSpace β]
  [inst_1 : MeasurableSpace γ] {M : α → MeasureTheory.Measure β} {Adj : α → α → Prop} {ε δ : ℝ},
  DPTheory.ProbApproxDP M Adj ε δ →
    ∀ {f : β → γ},
      Measurable f → DPTheory.ProbApproxDP (fun x => MeasureTheory.Measure.map f (M x)) Adj ε δ
```

### `DPTheory.Paper06.measurable_gaussianPDF_comp` (`theorem`, L1550)

```lean
theorem DPTheory.Paper06.measurable_gaussianPDF_comp :
∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] {q x : Ω → ℝ},
  Measurable q →
    Measurable x → ∀ (v : NNReal), Measurable fun ω => ProbabilityTheory.gaussianPDF (q ω) v (x ω)
```

### `DPTheory.Paper06.measurable_gaussianPDF_uncurry` (`theorem`, L1559)

```lean
theorem DPTheory.Paper06.measurable_gaussianPDF_uncurry :
∀ {β : Type u_1} [inst : MeasurableSpace β] {q : β → ℝ},
  Measurable q → ∀ (v : NNReal), Measurable fun p => ProbabilityTheory.gaussianPDF (q p.1) v p.2
```

### `DPTheory.Paper06.measurable_gaussianReal_comp` (`theorem`, L1565)

```lean
theorem DPTheory.Paper06.measurable_gaussianReal_comp :
∀ {β : Type u_1} [inst : MeasurableSpace β] {q : β → ℝ},
  Measurable q → ∀ {v : NNReal}, v ≠ 0 → Measurable fun b => ProbabilityTheory.gaussianReal (q b) v
```

### `DPTheory.Paper06.instIsMarkovKernelGaussianReal` (`theorem`, L1591)

```lean
theorem DPTheory.Paper06.instIsMarkovKernelGaussianReal :
∀ {β : Type u_1} [inst : MeasurableSpace β] (q : β → ℝ) (hq : Measurable q) (v : NNReal)
  (hv : v ≠ 0), ProbabilityTheory.IsMarkovKernel (DPTheory.Paper06.gaussianRealKernel q hq v hv)
```

### `DPTheory.Paper06.lintegral_gaussianPDF_ratio_rpow` (`theorem`, L1596)

```lean
theorem DPTheory.Paper06.lintegral_gaussianPDF_ratio_rpow :
∀ {r : ℝ},
  1 < r →
    ∀ (μ₁ μ₂ : ℝ) {v : NNReal},
      v ≠ 0 →
        ∫⁻ (x : ℝ),
            (ProbabilityTheory.gaussianPDF μ₁ v x / ProbabilityTheory.gaussianPDF μ₂ v x) ^
              r ∂ProbabilityTheory.gaussianReal μ₂ v =
          ENNReal.ofReal (Real.exp (r * (r - 1) * (μ₁ - μ₂) ^ 2 / (2 * ↑v)))
```

### `DPTheory.Paper06.gaussianReal_eq_withDensity_ratio` (`theorem`, L1645)

```lean
theorem DPTheory.Paper06.gaussianReal_eq_withDensity_ratio :
∀ (μ₁ μ₂ : ℝ) {v : NNReal},
  v ≠ 0 →
    ProbabilityTheory.gaussianReal μ₁ v =
      (ProbabilityTheory.gaussianReal μ₂ v).withDensity fun x =>
        ProbabilityTheory.gaussianPDF μ₁ v x / ProbabilityTheory.gaussianPDF μ₂ v x
```

### `DPTheory.Paper06.instIsProbabilityMeasureGaussianVecMeasure` (`theorem`, L1663)

```lean
theorem DPTheory.Paper06.instIsProbabilityMeasureGaussianVecMeasure :
∀ {m : ℕ} (μ : Fin m → ℝ) (v : NNReal),
  MeasureTheory.IsProbabilityMeasure (DPTheory.Paper06.gaussianVecMeasure μ v)
```

### `DPTheory.Paper06.gaussianVecMeasure_eq_withDensity_volume` (`theorem`, L1667)

```lean
theorem DPTheory.Paper06.gaussianVecMeasure_eq_withDensity_volume :
∀ {m : ℕ} (μ : Fin m → ℝ) {v : NNReal},
  v ≠ 0 →
    DPTheory.Paper06.gaussianVecMeasure μ v =
      (MeasureTheory.Measure.pi fun x => MeasureTheory.volume).withDensity
        (DPTheory.Paper06.gaussianVecPDF μ v)
```

### `DPTheory.Paper06.measurable_gaussianVecMeasure_comp` (`theorem`, L1740)

```lean
theorem DPTheory.Paper06.measurable_gaussianVecMeasure_comp :
∀ {β : Type u_1} [inst : MeasurableSpace β] {m : ℕ} {q : β → Fin m → ℝ},
  Measurable q →
    ∀ {v : NNReal}, v ≠ 0 → Measurable fun b => DPTheory.Paper06.gaussianVecMeasure (q b) v
```

### `DPTheory.Paper06.instIsMarkovKernelGaussianVec` (`theorem`, L1776)

```lean
theorem DPTheory.Paper06.instIsMarkovKernelGaussianVec :
∀ {β : Type u_1} [inst : MeasurableSpace β] {m : ℕ} (q : β → Fin m → ℝ) (hq : Measurable q)
  (v : NNReal) (hv : v ≠ 0),
  ProbabilityTheory.IsMarkovKernel (DPTheory.Paper06.gaussianVecKernel q hq v hv)
```

### `DPTheory.Paper06.gaussianVecMeasure_eq_withDensity_ratio` (`theorem`, L1781)

```lean
theorem DPTheory.Paper06.gaussianVecMeasure_eq_withDensity_ratio :
∀ {m : ℕ} (μ₁ μ₂ : Fin m → ℝ) {v : NNReal},
  v ≠ 0 →
    DPTheory.Paper06.gaussianVecMeasure μ₁ v =
      (DPTheory.Paper06.gaussianVecMeasure μ₂ v).withDensity
        (DPTheory.Paper06.gaussianVecRatio μ₁ μ₂ v)
```

### `DPTheory.Paper06.lintegral_gaussianVecRatio_rpow` (`theorem`, L1806)

```lean
theorem DPTheory.Paper06.lintegral_gaussianVecRatio_rpow :
∀ {m : ℕ} {r : ℝ},
  1 < r →
    ∀ (μ₁ μ₂ : Fin m → ℝ) {v : NNReal},
      v ≠ 0 →
        ∫⁻ (x : Fin m → ℝ),
            DPTheory.Paper06.gaussianVecRatio μ₁ μ₂ v x ^
              r ∂DPTheory.Paper06.gaussianVecMeasure μ₂ v =
          ENNReal.ofReal (Real.exp (r * (r - 1) * DPTheory.Paper06.normSq (μ₁ - μ₂) / (2 * ↑v)))
```

### `DPTheory.Paper06.probZCDP_adaptive_compProd_gaussianVec` (`theorem`, L1865)

```lean
theorem DPTheory.Paper06.probZCDP_adaptive_compProd_gaussianVec :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {m : ℕ} {Adj : α → α → Prop}
  {M₁ : α → MeasureTheory.Measure β} {q : α → β → Fin m → ℝ} (hq : ∀ (x : α), Measurable (q x))
  {v : NNReal} (hv : v ≠ 0) {ρ₁ ρ₂ Δ₂ : ℝ},
  0 < ρ₂ →
    0 ≤ Δ₂ →
      DPTheory.ProbZCDP M₁ Adj ρ₁ →
        (∀ (x y : α), Adj x y → ∀ (b : β), DPTheory.Paper06.normSq (q x b - q y b) ≤ Δ₂ ^ 2) →
          Δ₂ ^ 2 / (2 * ρ₂) ≤ ↑v →
            DPTheory.ProbZCDP
              (fun x => (M₁ x).compProd (DPTheory.Paper06.gaussianVecKernel (q x) ⋯ v hv)) Adj
              (ρ₁ + ρ₂)
```

### `DPTheory.Paper06.probZCDP_adaptive_compProd_gaussianReal` (`theorem`, L1912)

```lean
theorem DPTheory.Paper06.probZCDP_adaptive_compProd_gaussianReal :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {Adj : α → α → Prop}
  {M₁ : α → MeasureTheory.Measure β} {q : α → β → ℝ} (hq : ∀ (x : α), Measurable (q x)) {v : NNReal}
  (hv : v ≠ 0) {ρ₁ ρ₂ Δ₂ : ℝ},
  0 < ρ₂ →
    0 ≤ Δ₂ →
      DPTheory.ProbZCDP M₁ Adj ρ₁ →
        (∀ (x y : α), Adj x y → ∀ (b : β), |q x b - q y b| ≤ Δ₂) →
          Δ₂ ^ 2 / (2 * ρ₂) ≤ ↑v →
            DPTheory.ProbZCDP
              (fun x => (M₁ x).compProd (DPTheory.Paper06.gaussianRealKernel (q x) ⋯ v hv)) Adj
              (ρ₁ + ρ₂)
```

### `DPTheory.Paper06.probZCDP_map_equiv` (`theorem`, L1950)

```lean
theorem DPTheory.Paper06.probZCDP_map_equiv :
∀ {α : Type u_1} {β : Type u_2} {γ : Type u_3} [inst : MeasurableSpace β]
  [inst_1 : MeasurableSpace γ] {M : α → MeasureTheory.Measure β} {Adj : α → α → Prop} {ρ : ℝ},
  DPTheory.ProbZCDP M Adj ρ →
    ∀ (e : β ≃ᵐ γ), DPTheory.ProbZCDP (fun x => MeasureTheory.Measure.map (⇑e) (M x)) Adj ρ
```

### `DPTheory.Paper06.probZCDP_adaptive_pi_gaussianVec` (`theorem`, L1964)

```lean
theorem DPTheory.Paper06.probZCDP_adaptive_pi_gaussianVec :
∀ {α : Type u_1} {m : ℕ} {Adj : α → α → Prop} (q : (k : ℕ) → α → (Fin k → Fin m → ℝ) → Fin m → ℝ)
  (hq : ∀ (k : ℕ) (x : α), Measurable (q k x)) (v : NNReal) (hv : v ≠ 0) {ρ_step Δ₂ : ℝ},
  0 < ρ_step →
    0 ≤ Δ₂ →
      (∀ (k : ℕ) (x y : α),
          Adj x y →
            ∀ (h : Fin k → Fin m → ℝ), DPTheory.Paper06.normSq (q k x h - q k y h) ≤ Δ₂ ^ 2) →
        Δ₂ ^ 2 / (2 * ρ_step) ≤ ↑v →
          ∀ (K : ℕ),
            DPTheory.ProbZCDP
              (DPTheory.adaptivePi (fun k x => DPTheory.Paper06.gaussianVecKernel (q k x) ⋯ v hv) K)
              Adj (↑K * ρ_step)
```

### `DPTheory.Paper06.precondDataset_norm_le_one` (`theorem`, L2011)

```lean
theorem DPTheory.Paper06.precondDataset_norm_le_one :
∀ {D n : ℕ} (B : Matrix (Fin D) (Fin D) ℝ) (S : Fin n → Fin D → ℝ) (i : Fin n),
  DPTheory.Paper06.l2Norm (DPTheory.Paper06.precondDataset B S i) ≤ 1
```

### `DPTheory.Paper06.hammingAdj_exists_diff` (`theorem`, L2016)

```lean
theorem DPTheory.Paper06.hammingAdj_exists_diff :
∀ {n : ℕ} {X : Type u_1} [inst : DecidableEq X] {S S' : Fin n → X},
  DPTheory.HammingAdj S S' → S = S' ∨ ∃ i₀, ∀ (j : Fin n), j ≠ i₀ → S j = S' j
```

### `DPTheory.Paper06.access1_grad_sensitivity` (`theorem`, L2038)

```lean
theorem DPTheory.Paper06.access1_grad_sensitivity :
∀ {D n : ℕ},
  0 < n →
    ∀ (γ : ℝ) (B : Matrix (Fin D) (Fin D) ℝ) (x : Fin D → ℝ) {S S' : Fin n → Fin D → ℝ},
      DPTheory.HammingAdj S S' →
        DPTheory.Paper06.l2Norm
            (DPTheory.Paper06.gradEmpPsi γ (DPTheory.Paper06.precondDataset B S) x -
              DPTheory.Paper06.gradEmpPsi γ (DPTheory.Paper06.precondDataset B S') x) ≤
          2 / ↑n
```

### `DPTheory.Paper06.access2_empH_sensitivity` (`theorem`, L2077)

```lean
theorem DPTheory.Paper06.access2_empH_sensitivity :
∀ {D n : ℕ},
  0 < n →
    ∀ (γ : ℝ) (B : Matrix (Fin D) (Fin D) ℝ) (u : Fin D → ℝ) {S S' : Fin n → Fin D → ℝ},
      DPTheory.HammingAdj S S' →
        |DPTheory.Paper06.empH γ (DPTheory.Paper06.precondDataset B S) u -
              DPTheory.Paper06.empH γ (DPTheory.Paper06.precondDataset B S') u| ≤
          1 / ↑n
```

### `DPTheory.Paper06.sum_fin_succ_eq` (`theorem`, L2107)

```lean
theorem DPTheory.Paper06.sum_fin_succ_eq :
∀ (K : ℕ), ∑ k, (↑↑k + 1) = ↑K * (↑K + 1) / 2
```

### `DPTheory.Paper06.localDualWeight_nonneg` (`theorem`, L2119)

```lean
theorem DPTheory.Paper06.localDualWeight_nonneg :
∀ {D K : ℕ} (γ : ℝ) (xs : Fin K → Fin D → ℝ) (a_tilde : Fin D → ℝ),
  0 ≤ DPTheory.Paper06.localDualWeight γ xs a_tilde
```

### `DPTheory.Paper06.localDualWeight_le_one` (`theorem`, L2127)

```lean
theorem DPTheory.Paper06.localDualWeight_le_one :
∀ {D K : ℕ} (γ : ℝ) (xs : Fin K → Fin D → ℝ) (a_tilde : Fin D → ℝ),
  DPTheory.Paper06.localDualWeight γ xs a_tilde ≤ 1
```

### `DPTheory.Paper06.access3_dualMass_sensitivity` (`theorem`, L2147)

```lean
theorem DPTheory.Paper06.access3_dualMass_sensitivity :
∀ {D n K : ℕ},
  0 < n →
    ∀ (γ : ℝ) (B : Matrix (Fin D) (Fin D) ℝ) (xs : Fin K → Fin D → ℝ) {S S' : Fin n → Fin D → ℝ},
      DPTheory.HammingAdj S S' →
        |DPTheory.Paper06.empDualMass γ xs (DPTheory.Paper06.precondDataset B S) -
              DPTheory.Paper06.empDualMass γ xs (DPTheory.Paper06.precondDataset B S')| ≤
          1 / ↑n
```

### `DPTheory.Paper06.normSq_flattenMat` (`theorem`, L2180)

```lean
theorem DPTheory.Paper06.normSq_flattenMat :
∀ {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ),
  DPTheory.Paper06.normSq (DPTheory.Paper06.flattenMat A) = DPTheory.Paper06.frobNormSq A
```

### `DPTheory.Paper06.frobNormSq_outer` (`theorem`, L2186)

```lean
theorem DPTheory.Paper06.frobNormSq_outer :
∀ {D : ℕ} (c : ℝ) (v : Fin D → ℝ),
  (DPTheory.Paper06.frobNormSq fun a b => c * v a * v b) = c ^ 2 * DPTheory.Paper06.normSq v ^ 2
```

### `DPTheory.Paper06.access4_secondMoment_sensitivity` (`theorem`, L2192)

```lean
theorem DPTheory.Paper06.access4_secondMoment_sensitivity :
∀ {D n K : ℕ},
  0 < n →
    ∀ (γ : ℝ) (B : Matrix (Fin D) (Fin D) ℝ) (xs : Fin K → Fin D → ℝ) {S S' : Fin n → Fin D → ℝ},
      DPTheory.HammingAdj S S' →
        DPTheory.Paper06.l2Norm
            (DPTheory.Paper06.flattenMat
              (DPTheory.Paper06.empSecondMomentMat γ xs (DPTheory.Paper06.precondDataset B S) -
                DPTheory.Paper06.empSecondMomentMat γ xs (DPTheory.Paper06.precondDataset B S'))) ≤
          2 / ↑n
```

### `DPTheory.Paper06.Alg1PrivacySpec.varG_ne_zero` (`theorem`, L2275)

```lean
theorem DPTheory.Paper06.Alg1PrivacySpec.varG_ne_zero :
∀ {D n K R : ℕ} (sp : DPTheory.Paper06.Alg1PrivacySpec D n K R), sp.varG ≠ 0
```

### `DPTheory.Paper06.Alg1PrivacySpec.varL_ne_zero` (`theorem`, L2286)

```lean
theorem DPTheory.Paper06.Alg1PrivacySpec.varL_ne_zero :
∀ {D n K R : ℕ} (sp : DPTheory.Paper06.Alg1PrivacySpec D n K R), sp.varL ≠ 0
```

### `DPTheory.Paper06.Alg1PrivacySpec.varZ_ne_zero` (`theorem`, L2296)

```lean
theorem DPTheory.Paper06.Alg1PrivacySpec.varZ_ne_zero :
∀ {D n K R : ℕ} (sp : DPTheory.Paper06.Alg1PrivacySpec D n K R), sp.varZ ≠ 0
```

### `DPTheory.Paper06.Alg1PrivacySpec.varM_ne_zero` (`theorem`, L2306)

```lean
theorem DPTheory.Paper06.Alg1PrivacySpec.varM_ne_zero :
∀ {D n K R : ℕ} (sp : DPTheory.Paper06.Alg1PrivacySpec D n K R), sp.varM ≠ 0
```

### `DPTheory.Paper06.measurable_qGamma` (`theorem`, L2321)

```lean
theorem DPTheory.Paper06.measurable_qGamma :
∀ (γ : ℝ), Measurable (DPTheory.Paper06.qGamma γ)
```

### `DPTheory.Paper06.measurable_hGamma` (`theorem`, L2326)

```lean
theorem DPTheory.Paper06.measurable_hGamma :
∀ (γ : ℝ), Measurable (DPTheory.Paper06.hGamma γ)
```

### `DPTheory.Paper06.measurable_dot_left` (`theorem`, L2330)

```lean
theorem DPTheory.Paper06.measurable_dot_left :
∀ {D : ℕ} (a : Fin D → ℝ), Measurable fun u => DPTheory.Paper06.dot u a
```

### `DPTheory.Paper06.measurable_gradEmpPsi` (`theorem`, L2334)

```lean
theorem DPTheory.Paper06.measurable_gradEmpPsi :
∀ {D n : ℕ} (γ : ℝ) (S_tilde : Fin n → Fin D → ℝ),
  Measurable (DPTheory.Paper06.gradEmpPsi γ S_tilde)
```

### `DPTheory.Paper06.measurable_empH` (`theorem`, L2347)

```lean
theorem DPTheory.Paper06.measurable_empH :
∀ {D n : ℕ} (γ : ℝ) (S_tilde : Fin n → Fin D → ℝ), Measurable (DPTheory.Paper06.empH γ S_tilde)
```

### `DPTheory.Paper06.measurable_localDualWeight` (`theorem`, L2353)

```lean
theorem DPTheory.Paper06.measurable_localDualWeight :
∀ {D K : ℕ} (γ : ℝ) (a_tilde : Fin D → ℝ),
  Measurable fun xs => DPTheory.Paper06.localDualWeight γ xs a_tilde
```

### `DPTheory.Paper06.measurable_empDualMass` (`theorem`, L2363)

```lean
theorem DPTheory.Paper06.measurable_empDualMass :
∀ {D n K : ℕ} (γ : ℝ) (S_tilde : Fin n → Fin D → ℝ),
  Measurable fun xs => DPTheory.Paper06.empDualMass γ xs S_tilde
```

### `DPTheory.Paper06.measurable_empSecondMomentFlat` (`theorem`, L2369)

```lean
theorem DPTheory.Paper06.measurable_empSecondMomentFlat :
∀ {D n K : ℕ} (γ : ℝ) (S_tilde : Fin n → Fin D → ℝ),
  Measurable fun xs =>
    DPTheory.Paper06.flattenMat (DPTheory.Paper06.empSecondMomentMat γ xs S_tilde)
```

### `DPTheory.Paper06.measurable_l2Norm` (`theorem`, L2397)

```lean
theorem DPTheory.Paper06.measurable_l2Norm :
∀ {D : ℕ}, Measurable DPTheory.Paper06.l2Norm
```

### `DPTheory.Paper06.measurable_projBall` (`theorem`, L2401)

```lean
theorem DPTheory.Paper06.measurable_projBall :
∀ {D : ℕ}, Measurable DPTheory.Paper06.projBall
```

### `DPTheory.Paper06.measurable_const_smul_vec` (`theorem`, L2411)

```lean
theorem DPTheory.Paper06.measurable_const_smul_vec :
∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] {D : ℕ} (c : ℝ) {f : Ω → Fin D → ℝ},
  Measurable f → Measurable fun ω => c • f ω
```

### `DPTheory.Paper06.measurable_lcState` (`theorem`, L2418)

```lean
theorem DPTheory.Paper06.measurable_lcState :
∀ {D : ℕ} (γ : ℝ) (k : ℕ), Measurable (DPTheory.Paper06.lcState γ k)
```

### `DPTheory.Paper06.measurable_lcQueryPoint` (`theorem`, L2440)

```lean
theorem DPTheory.Paper06.measurable_lcQueryPoint :
∀ {D : ℕ} (γ : ℝ) (k : ℕ), Measurable (DPTheory.Paper06.lcQueryPoint γ k)
```

### `DPTheory.Paper06.measurable_lcAllQueryPoints` (`theorem`, L2452)

```lean
theorem DPTheory.Paper06.measurable_lcAllQueryPoints :
∀ {D K : ℕ} (γ : ℝ), Measurable (DPTheory.Paper06.lcAllQueryPoints γ)
```

### `DPTheory.Paper06.alg1Access1Measure_probZCDP` (`theorem`, L2502)

```lean
theorem DPTheory.Paper06.alg1Access1Measure_probZCDP :
∀ {D n K R : ℕ} (sp : DPTheory.Paper06.Alg1PrivacySpec D n K R) (B : Matrix (Fin D) (Fin D) ℝ),
  DPTheory.ProbZCDP (DPTheory.Paper06.alg1Access1Measure sp B) DPTheory.HammingAdj
    (3 / 8 * sp.ρ_round)
```

### `DPTheory.Paper06.alg1Access2Measure_probZCDP` (`theorem`, L2533)

```lean
theorem DPTheory.Paper06.alg1Access2Measure_probZCDP :
∀ {D n K R : ℕ} (sp : DPTheory.Paper06.Alg1PrivacySpec D n K R) (B : Matrix (Fin D) (Fin D) ℝ),
  DPTheory.ProbZCDP (DPTheory.Paper06.alg1Access2Measure sp B) DPTheory.HammingAdj
    (3 / 8 * sp.ρ_round + 1 / 8 * sp.ρ_round)
```

### `DPTheory.Paper06.alg1Access3Measure_probZCDP` (`theorem`, L2552)

```lean
theorem DPTheory.Paper06.alg1Access3Measure_probZCDP :
∀ {D n K R : ℕ} (sp : DPTheory.Paper06.Alg1PrivacySpec D n K R) (B : Matrix (Fin D) (Fin D) ℝ),
  DPTheory.ProbZCDP (DPTheory.Paper06.alg1Access3Measure sp B) DPTheory.HammingAdj
    (3 / 8 * sp.ρ_round + 1 / 8 * sp.ρ_round + 1 / 8 * sp.ρ_round)
```

### `DPTheory.Paper06.alg1RoundMeasure_probZCDP` (`theorem`, L2572)

```lean
theorem DPTheory.Paper06.alg1RoundMeasure_probZCDP :
∀ {D n K R : ℕ} (sp : DPTheory.Paper06.Alg1PrivacySpec D n K R) (B : Matrix (Fin D) (Fin D) ℝ),
  DPTheory.ProbZCDP (DPTheory.Paper06.alg1RoundMeasure sp B) DPTheory.HammingAdj sp.ρ_round
```

### `DPTheory.Paper06.probZCDP_adaptive_pi_of_density` (`theorem`, L2612)

```lean
theorem DPTheory.Paper06.probZCDP_adaptive_pi_of_density :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {Adj : α → α → Prop}
  (κ : (r : ℕ) → α → ProbabilityTheory.Kernel (Fin r → β) β)
  [∀ (r : ℕ) (x : α), ProbabilityTheory.IsMarkovKernel (κ r x)] {ρ_round : ℝ},
  0 ≤ ρ_round →
    (∀ (r : ℕ) (x y : α),
        Adj x y →
          ∃ g,
            Measurable g ∧
              (∀ (h : Fin r → β), (κ r x) h = ((κ r y) h).withDensity fun b => g (h, b)) ∧
                ∀ (order : ℝ),
                  1 < order →
                    ∀ (h : Fin r → β),
                      ∫⁻ (b : β), g (h, b) ^ order ∂(κ r y) h ≤
                        ENNReal.ofReal (Real.exp ((order - 1) * (order * ρ_round)))) →
      ∀ (R : ℕ), DPTheory.ProbZCDP (DPTheory.adaptivePi κ R) Adj (↑R * ρ_round)
```

### `DPTheory.Paper06.theorem1_privacy_adaptive_probZCDP` (`theorem`, L2667)

```lean
theorem DPTheory.Paper06.theorem1_privacy_adaptive_probZCDP :
∀ {D n K R : ℕ} {ε δ : ℝ},
  0 < ε →
    0 < δ →
      δ < 1 →
        0 < R →
          ∀
            (κ :
              (r : ℕ) →
                (Fin n → Fin D → ℝ) →
                  ProbabilityTheory.Kernel (Fin r → DPTheory.Paper06.RoundTranscript D K)
                    (DPTheory.Paper06.RoundTranscript D K))
            [∀ (r : ℕ) (S : Fin n → Fin D → ℝ), ProbabilityTheory.IsMarkovKernel (κ r S)],
            (∀ (r : ℕ) (S S' : Fin n → Fin D → ℝ),
                DPTheory.HammingAdj S S' →
                  ∃ g,
                    Measurable g ∧
                      (∀ (h : Fin r → DPTheory.Paper06.RoundTranscript D K),
                          (κ r S) h = ((κ r S') h).withDensity fun b => g (h, b)) ∧
                        ∀ (order : ℝ),
                          1 < order →
                            ∀ (h : Fin r → DPTheory.Paper06.RoundTranscript D K),
                              ∫⁻ (b : DPTheory.Paper06.RoundTranscript D K),
                                  g (h, b) ^ order ∂(κ r S') h ≤
                                ENNReal.ofReal
                                  (Real.exp
                                    ((order - 1) *
                                      (order * (DPTheory.Paper06.rhoBudget ε δ / ↑R))))) →
              DPTheory.ProbZCDP (DPTheory.adaptivePi κ R) DPTheory.HammingAdj
                (DPTheory.Paper06.rhoBudget ε δ)
```

### `DPTheory.Paper06.theorem1_privacy_adaptive_probApproxDP` (`theorem`, L2690)

```lean
theorem DPTheory.Paper06.theorem1_privacy_adaptive_probApproxDP :
∀ {D n K R : ℕ} {Ω : Type u_1} [inst : MeasurableSpace Ω] {ε δ : ℝ},
  0 < ε →
    0 < δ →
      δ < 1 →
        0 < R →
          ∀
            (κ :
              (r : ℕ) →
                (Fin n → Fin D → ℝ) →
                  ProbabilityTheory.Kernel (Fin r → DPTheory.Paper06.RoundTranscript D K)
                    (DPTheory.Paper06.RoundTranscript D K))
            [∀ (r : ℕ) (S : Fin n → Fin D → ℝ), ProbabilityTheory.IsMarkovKernel (κ r S)],
            (∀ (r : ℕ) (S S' : Fin n → Fin D → ℝ),
                DPTheory.HammingAdj S S' →
                  ∃ g,
                    Measurable g ∧
                      (∀ (h : Fin r → DPTheory.Paper06.RoundTranscript D K),
                          (κ r S) h = ((κ r S') h).withDensity fun b => g (h, b)) ∧
                        ∀ (order : ℝ),
                          1 < order →
                            ∀ (h : Fin r → DPTheory.Paper06.RoundTranscript D K),
                              ∫⁻ (b : DPTheory.Paper06.RoundTranscript D K),
                                  g (h, b) ^ order ∂(κ r S') h ≤
                                ENNReal.ofReal
                                  (Real.exp
                                    ((order - 1) *
                                      (order * (DPTheory.Paper06.rhoBudget ε δ / ↑R))))) →
              ∀ (decode : (Fin R → DPTheory.Paper06.RoundTranscript D K) → Ω),
                Measurable decode →
                  DPTheory.ProbApproxDP
                    (fun S => MeasureTheory.Measure.map decode (DPTheory.adaptivePi κ R S))
                    DPTheory.HammingAdj ε δ
```

### `DPTheory.Paper06.theorem1_alg1_schedule_probZCDP_and_probApproxDP` (`theorem`, L2709)

```lean
theorem DPTheory.Paper06.theorem1_alg1_schedule_probZCDP_and_probApproxDP :
∀ {D n K R : ℕ} {Ω : Type u_1} [inst : MeasurableSpace Ω] {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ)
  (hδ1 : δ < 1) (γ : ℝ) (hn : 0 < n) (hK : 0 < K) (hR : 0 < R)
  (B : Fin R → Matrix (Fin D) (Fin D) ℝ)
  (decode : (Fin R → DPTheory.Paper06.RoundTranscript D K) → Ω),
  Measurable decode →
    have sp :=
      { γ := γ, ρ_round := DPTheory.Paper06.rhoBudget ε δ / ↑R, hn := hn, hK := hK, hR := hR,
        hρ_pos := ⋯ };
    have fullMech := fun S =>
      MeasureTheory.Measure.pi fun r => DPTheory.Paper06.alg1RoundMeasure sp (B r) S;
    DPTheory.ProbZCDP fullMech DPTheory.HammingAdj (DPTheory.Paper06.rhoBudget ε δ) ∧
      DPTheory.ProbApproxDP (fun S => MeasureTheory.Measure.map decode (fullMech S))
        DPTheory.HammingAdj ε δ
```

### `DPTheory.Paper06.bigALCPrev_zero` (`theorem`, L2777)

```lean
theorem DPTheory.Paper06.bigALCPrev_zero :
∀ (γ : ℝ), DPTheory.Paper06.bigALCPrev γ 0 = 0
```

### `DPTheory.Paper06.bigALCPrev_succ` (`theorem`, L2780)

```lean
theorem DPTheory.Paper06.bigALCPrev_succ :
∀ (γ : ℝ) (k : ℕ), DPTheory.Paper06.bigALCPrev γ (k + 1) = DPTheory.Paper06.bigALC γ k
```

### `DPTheory.Paper06.tauLC_pos` (`theorem`, L2785)

```lean
theorem DPTheory.Paper06.tauLC_pos :
∀ (k : ℕ), 0 < DPTheory.Paper06.tauLC k
```

### `DPTheory.Paper06.tauLC_le_one` (`theorem`, L2788)

```lean
theorem DPTheory.Paper06.tauLC_le_one :
∀ (k : ℕ), DPTheory.Paper06.tauLC k ≤ 1
```

### `DPTheory.Paper06.alphaLC_pos` (`theorem`, L2793)

```lean
theorem DPTheory.Paper06.alphaLC_pos :
∀ {γ : ℝ}, 0 < γ → ∀ (k : ℕ), 0 < DPTheory.Paper06.alphaLC γ k
```

### `DPTheory.Paper06.bigALC_pos` (`theorem`, L2796)

```lean
theorem DPTheory.Paper06.bigALC_pos :
∀ {γ : ℝ}, 0 < γ → ∀ (k : ℕ), 0 < DPTheory.Paper06.bigALC γ k
```

### `DPTheory.Paper06.bigALC_eq_div` (`theorem`, L2799)

```lean
theorem DPTheory.Paper06.bigALC_eq_div :
∀ (γ : ℝ) (k : ℕ),
  DPTheory.Paper06.bigALC γ k = DPTheory.Paper06.alphaLC γ k / DPTheory.Paper06.tauLC k
```

### `DPTheory.Paper06.bigALC_mul_one_sub_tau` (`theorem`, L2805)

```lean
theorem DPTheory.Paper06.bigALC_mul_one_sub_tau :
∀ (γ : ℝ) (k : ℕ),
  DPTheory.Paper06.bigALC γ k * (1 - DPTheory.Paper06.tauLC k) = DPTheory.Paper06.bigALCPrev γ k
```

### `DPTheory.Paper06.bigALC_sub_prev` (`theorem`, L2812)

```lean
theorem DPTheory.Paper06.bigALC_sub_prev :
∀ (γ : ℝ) (k : ℕ),
  DPTheory.Paper06.bigALC γ k - DPTheory.Paper06.bigALCPrev γ k = DPTheory.Paper06.alphaLC γ k
```

### `DPTheory.Paper06.inv_two_alpha_tau_gt` (`theorem`, L2817)

```lean
theorem DPTheory.Paper06.inv_two_alpha_tau_gt :
∀ {γ : ℝ},
  0 < γ → ∀ (k : ℕ), 1 / γ < 1 / (2 * DPTheory.Paper06.alphaLC γ k * DPTheory.Paper06.tauLC k)
```

### `DPTheory.Paper06.sum_alphaLC` (`theorem`, L2833)

```lean
theorem DPTheory.Paper06.sum_alphaLC :
∀ (γ : ℝ) (K : ℕ), ∑ k, DPTheory.Paper06.alphaLC γ ↑k = ↑K * (↑K + 1) * γ / 8
```

### `DPTheory.Paper06.LCTrajectory.y_mem_ball` (`theorem`, L2863)

```lean
theorem DPTheory.Paper06.LCTrajectory.y_mem_ball :
∀ {D n K : ℕ} (tr : DPTheory.Paper06.LCTrajectory D n K) (j : Fin (K + 1)),
  DPTheory.Paper06.l2Norm (tr.y j) ≤ 1
```

### `DPTheory.Paper06.LCTrajectory.z_mem_ball` (`theorem`, L2869)

```lean
theorem DPTheory.Paper06.LCTrajectory.z_mem_ball :
∀ {D n K : ℕ} (tr : DPTheory.Paper06.LCTrajectory D n K) (j : Fin (K + 1)),
  DPTheory.Paper06.l2Norm (tr.z j) ≤ 1
```

### `DPTheory.Paper06.lemma2_accelerated_primal_dual` (`theorem`, L2888)

```lean
theorem DPTheory.Paper06.lemma2_accelerated_primal_dual :
∀ {D n K : ℕ} (tr : DPTheory.Paper06.LCTrajectory D n K),
  have Z := DPTheory.Paper06.empDualMass tr.γ tr.x tr.S_tilde;
  have p := DPTheory.Paper06.empDualVec tr.γ tr.x tr.S_tilde;
  tr.γ * Z - DPTheory.Paper06.l2Norm p ≥
    DPTheory.Paper06.empPsi tr.γ tr.S_tilde (tr.y (Fin.last K)) - DPTheory.Paper06.rAGD tr
```

### `DPTheory.Paper06.sum_sq_fin_succ` (`theorem`, L3330)

```lean
theorem DPTheory.Paper06.sum_sq_fin_succ :
∀ (K : ℕ), ∑ k, (↑↑k + 1) ^ 2 = ↑K * (↑K + 1) * (2 * ↑K + 1) / 6
```

### `DPTheory.Paper06.remark1_momentum_noise_cancellation` (`theorem`, L3343)

```lean
theorem DPTheory.Paper06.remark1_momentum_noise_cancellation :
∀ {K n : ℕ},
  0 < K →
    0 < n →
      ∀ {ρ₁ : ℝ},
        0 < ρ₁ →
          ∑ k, DPTheory.Paper06.lcWeight K ↑k ^ 2 = 2 * (2 * ↑K + 1) / (3 * ↑K * (↑K + 1)) ∧
            ∑ k, DPTheory.Paper06.lcWeight K ↑k ^ 2 ≤ 4 / (3 * ↑K) ∧
              2 * ↑K / (↑n ^ 2 * ρ₁) * ∑ k, DPTheory.Paper06.lcWeight K ↑k ^ 2 ≤
                8 / (3 * ↑n ^ 2 * ρ₁)
```

### `DPTheory.Paper06.dot_mulVec_eq_star_dotProduct` (`theorem`, L3391)

```lean
theorem DPTheory.Paper06.dot_mulVec_eq_star_dotProduct :
∀ {D : ℕ} (u v : Fin D → ℝ), DPTheory.Paper06.dot u v = u ⬝ᵥ v
```

### `DPTheory.Paper06.dot_mulVec_transpose` (`theorem`, L3394)

```lean
theorem DPTheory.Paper06.dot_mulVec_transpose :
∀ {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) (u v : Fin D → ℝ),
  DPTheory.Paper06.dot u (A.mulVec v) = DPTheory.Paper06.dot (A.transpose.mulVec u) v
```

### `DPTheory.Paper06.opNormLe_abs_quad` (`theorem`, L3401)

```lean
theorem DPTheory.Paper06.opNormLe_abs_quad :
∀ {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ} {c : ℝ},
  DPTheory.Paper06.OpNormLe A c →
    ∀ (v : Fin D → ℝ), |DPTheory.Paper06.dot v (A.mulVec v)| ≤ c * DPTheory.Paper06.normSq v
```

### `DPTheory.Paper06.specMap_isHermitian` (`theorem`, L3419)

```lean
theorem DPTheory.Paper06.specMap_isHermitian :
∀ {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ),
  (DPTheory.Paper06.specMap hA f).IsHermitian
```

### `DPTheory.Paper06.specMap_mul` (`theorem`, L3430)

```lean
theorem DPTheory.Paper06.specMap_mul :
∀ {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.IsHermitian) (f g : ℝ → ℝ),
  DPTheory.Paper06.specMap hA f * DPTheory.Paper06.specMap hA g =
    DPTheory.Paper06.specMap hA fun t => f t * g t
```

### `DPTheory.Paper06.specMap_one` (`theorem`, L3448)

```lean
theorem DPTheory.Paper06.specMap_one :
∀ {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.IsHermitian),
  (DPTheory.Paper06.specMap hA fun x => 1) = 1
```

### `DPTheory.Paper06.specMap_id` (`theorem`, L3454)

```lean
theorem DPTheory.Paper06.specMap_id :
∀ {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.IsHermitian), DPTheory.Paper06.specMap hA id = A
```

### `DPTheory.Paper06.specMap_det` (`theorem`, L3460)

```lean
theorem DPTheory.Paper06.specMap_det :
∀ {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ),
  (DPTheory.Paper06.specMap hA f).det = ∏ i, f (hA.eigenvalues i)
```

### `DPTheory.Paper06.normSq_star_eigenvectorUnitary_mulVec` (`theorem`, L3472)

```lean
theorem DPTheory.Paper06.normSq_star_eigenvectorUnitary_mulVec :
∀ {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.IsHermitian) (v : Fin D → ℝ),
  DPTheory.Paper06.normSq ((star ↑hA.eigenvectorUnitary).mulVec v) = DPTheory.Paper06.normSq v
```

### `DPTheory.Paper06.specMap_quadForm` (`theorem`, L3483)

```lean
theorem DPTheory.Paper06.specMap_quadForm :
∀ {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) (v : Fin D → ℝ),
  DPTheory.Paper06.dot v ((DPTheory.Paper06.specMap hA f).mulVec v) =
    ∑ i, f (hA.eigenvalues i) * (star ↑hA.eigenvectorUnitary).mulVec v i ^ 2
```

### `DPTheory.Paper06.specMap_eigenvalue_ge_of_loewner` (`theorem`, L3502)

```lean
theorem DPTheory.Paper06.specMap_eigenvalue_ge_of_loewner :
∀ {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.IsHermitian) {c : ℝ},
  (∀ (v : Fin D → ℝ), c * DPTheory.Paper06.normSq v ≤ DPTheory.Paper06.dot v (A.mulVec v)) →
    ∀ (i : Fin D), c ≤ hA.eigenvalues i
```

### `DPTheory.Paper06.one_le_prod_real` (`theorem`, L3530)

```lean
theorem DPTheory.Paper06.one_le_prod_real :
∀ {ι : Type u_1} (s : Finset ι) (f : ι → ℝ), (∀ i ∈ s, 1 ≤ f i) → 1 ≤ ∏ i ∈ s, f i
```

### `DPTheory.Paper06.det_le_det_of_loewner` (`theorem`, L3542)

```lean
theorem DPTheory.Paper06.det_le_det_of_loewner :
∀ {D : ℕ} {A B : Matrix (Fin D) (Fin D) ℝ} (hA : A.IsHermitian),
  B.IsHermitian → (∀ (i : Fin D), 0 < hA.eigenvalues i) → DPTheory.Paper06.MatLe A B → A.det ≤ B.det
```

### `DPTheory.Paper06.one_add_sum_le_prod_one_add` (`theorem`, L3612)

```lean
theorem DPTheory.Paper06.one_add_sum_le_prod_one_add :
∀ {ι : Type u_1} (s : Finset ι) (x : ι → ℝ),
  (∀ i ∈ s, 0 ≤ x i) → 1 + ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 + x i)
```

### `DPTheory.Paper06.unconditional_rescaling_conditioning` (`theorem`, L3627)

```lean
theorem DPTheory.Paper06.unconditional_rescaling_conditioning :
∀ {D : ℕ} {H : Matrix (Fin D) (Fin D) ℝ} (hH : H.IsHermitian),
  have L := DPTheory.Paper06.specMap hH fun t => √(1 + 3 * DPTheory.Paper06.clip 0 2 t);
  have Linv := DPTheory.Paper06.specMap hH fun t => (√(1 + 3 * DPTheory.Paper06.clip 0 2 t))⁻¹;
  L * Linv = 1 ∧
    Linv * L = 1 ∧
      1 ≤ L.det ∧
        ∀ (v : Fin D → ℝ),
          1 / 7 * DPTheory.Paper06.normSq v ≤ DPTheory.Paper06.normSq (Linv.mulVec v) ∧
            DPTheory.Paper06.normSq (Linv.mulVec v) ≤ DPTheory.Paper06.normSq v
```

### `DPTheory.Paper06.volume_growth_constant_bounds` (`theorem`, L3703)

```lean
theorem DPTheory.Paper06.volume_growth_constant_bounds :
∀ {D : ℕ},
  1 ≤ D →
    (1 + 3 / (4 * ↑D)) ^ (↑D / 2) ≤ Real.exp (3 / 8) ∧ 1.374 < 2 / Real.exp (3 / 8) ∧ 1.35 < 1.374
```

### `DPTheory.Paper06.smul_mat_mulVec` (`theorem`, L3731)

```lean
theorem DPTheory.Paper06.smul_mat_mulVec :
∀ {D : ℕ} (c : ℝ) (A : Matrix (Fin D) (Fin D) ℝ) (v : Fin D → ℝ), (c • A).mulVec v = c • A.mulVec v
```

### `DPTheory.Paper06.smul_one_mulVec` (`theorem`, L3736)

```lean
theorem DPTheory.Paper06.smul_one_mulVec :
∀ {D : ℕ} (c : ℝ) (v : Fin D → ℝ), (c • 1).mulVec v = c • v
```

### `DPTheory.Paper06.lemma3_cone_volume_growth` (`theorem`, L3740)

```lean
theorem DPTheory.Paper06.lemma3_cone_volume_growth :
∀ {D n K : ℕ},
  2 ≤ D →
    0 < n →
      0 < K →
        ∀ {α_emp : ℝ},
          0 < α_emp →
            α_emp ≤ 1 / 8 →
              ∀ (S : Fin n → Fin D → ℝ),
                (∀ (i : Fin n), S i ≠ 0) →
                  ∀ (B_r : Matrix (Fin D) (Fin D) ℝ),
                    IsUnit B_r.det →
                      ∀ (tr : DPTheory.Paper06.LCTrajectory D n K),
                        tr.γ = 1 / (8 * ↑D) →
                          tr.S_tilde = DPTheory.Paper06.precondDataset B_r S →
                            ∀ (ν_L ν_Z : ℝ) (E : Matrix (Fin D) (Fin D) ℝ),
                              E.IsHermitian →
                                DPTheory.Paper06.rAGD tr ≤ α_emp * tr.γ / 8 →
                                  |ν_L| ≤ α_emp / 8 →
                                    |ν_Z| ≤ 5 * α_emp / (1536 * ↑D) →
                                      DPTheory.Paper06.OpNormLe E (5 * α_emp / (1024 * ↑D)) →
                                        have yK := tr.y (Fin.last K);
                                        have H_tilde :=
                                          DPTheory.Paper06.empH tr.γ tr.S_tilde yK + ν_L;
                                        have Z := DPTheory.Paper06.empDualMass tr.γ tr.x tr.S_tilde;
                                        have Z_tilde := Z + ν_Z;
                                        have S_M :=
                                          DPTheory.Paper06.empSecondMomentMat tr.γ tr.x tr.S_tilde;
                                        have M_tilde := (1 / Z_tilde) • (S_M + E);
                                        have τ := 1 / (16 * ↑D);
                                        have H_mat := M_tilde + τ • 1;
                                        have K_r :=
                                          {u | B_r.mulVec u ∈ DPTheory.Paper06.feasibleCone S};
                                        (H_tilde ≤ 3 / 4 * α_emp →
                                            B_r.mulVec yK ≠ 0 ∧
                                              DPTheory.Paper06.empErr S (B_r.mulVec yK) < α_emp) ∧
                                          (H_tilde > 3 / 4 * α_emp →
                                            5 / 32 * α_emp < Z_tilde ∧
                                              1 / 8 * α_emp < Z_tilde ∧
                                                ∃ (hH : H_mat.IsHermitian),
                                                  have L_r :=
                                                    DPTheory.Paper06.specMap hH fun t =>
                                                      √(1 + 3 * DPTheory.Paper06.clip 0 2 t);
                                                  have L_inv :=
                                                    DPTheory.Paper06.specMap hH fun t =>
                                                      (√(1 + 3 * DPTheory.Paper06.clip 0 2 t))⁻¹;
                                                  have K_next :=
                                                    {u |
                                                      (B_r * L_inv).mulVec u ∈
                                                        DPTheory.Paper06.feasibleCone S};
                                                  2 ≤ L_r.det ∧
                                                    (∀ u ∈ K_r ∩ DPTheory.Paper06.unitSphere D,
                                                        DPTheory.Paper06.normSq (L_r.mulVec u) <
                                                          1 + 3 / (4 * ↑D)) ∧
                                                      ENNReal.ofReal (2 / Real.exp (3 / 8)) *
                                                            MeasureTheory.volume
                                                              (DPTheory.Paper06.toEuclid ''
                                                                (K_r ∩
                                                                  DPTheory.Paper06.unitBall D)) ≤
                                                          MeasureTheory.volume
                                                            (DPTheory.Paper06.toEuclid ''
                                                              (K_next ∩
                                                                DPTheory.Paper06.unitBall D)) ∧
                                                        ENNReal.ofReal 1.35 *
                                                            MeasureTheory.volume
                                                              (DPTheory.Paper06.toEuclid ''
                                                                (K_r ∩
                                                                  DPTheory.Paper06.unitBall D)) ≤
                                                          MeasureTheory.volume
                                                            (DPTheory.Paper06.toEuclid ''
                                                              (K_next ∩
                                                                DPTheory.Paper06.unitBall D)))
```

### `DPTheory.Paper06.flattenMat_unflattenMat` (`theorem`, L4369)

```lean
theorem DPTheory.Paper06.flattenMat_unflattenMat :
∀ {D : ℕ} (w : Fin (D * D) → ℝ), DPTheory.Paper06.flattenMat (DPTheory.Paper06.unflattenMat w) = w
```

### `DPTheory.Paper06.unflattenMat_flattenMat` (`theorem`, L4376)

```lean
theorem DPTheory.Paper06.unflattenMat_flattenMat :
∀ {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ),
  DPTheory.Paper06.unflattenMat (DPTheory.Paper06.flattenMat A) = A
```

### `DPTheory.Paper06.symmetrizeMat_isHermitian` (`theorem`, L4386)

```lean
theorem DPTheory.Paper06.symmetrizeMat_isHermitian :
∀ {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ), (DPTheory.Paper06.symmetrizeMat A).IsHermitian
```

### `DPTheory.Paper06.symmetrizeMat_eq_self_of_isHermitian` (`theorem`, L4394)

```lean
theorem DPTheory.Paper06.symmetrizeMat_eq_self_of_isHermitian :
∀ {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ}, A.IsHermitian → DPTheory.Paper06.symmetrizeMat A = A
```

### `DPTheory.Paper06.frobNormSq_transpose` (`theorem`, L4402)

```lean
theorem DPTheory.Paper06.frobNormSq_transpose :
∀ {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ),
  DPTheory.Paper06.frobNormSq A.transpose = DPTheory.Paper06.frobNormSq A
```

### `DPTheory.Paper06.frobNormSq_symmetrizeMat_le` (`theorem`, L4408)

```lean
theorem DPTheory.Paper06.frobNormSq_symmetrizeMat_le :
∀ {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ),
  DPTheory.Paper06.frobNormSq (DPTheory.Paper06.symmetrizeMat A) ≤ DPTheory.Paper06.frobNormSq A
```

### `DPTheory.Paper06.rescalingFn_lipschitz` (`theorem`, L4429)

```lean
theorem DPTheory.Paper06.rescalingFn_lipschitz :
∀ (s t : ℝ), |DPTheory.Paper06.rescalingFn s - DPTheory.Paper06.rescalingFn t| ≤ 3 / 2 * |s - t|
```

### `DPTheory.Paper06.frobNormSq_orthogonal_left` (`theorem`, L4482)

```lean
theorem DPTheory.Paper06.frobNormSq_orthogonal_left :
∀ {D : ℕ} {U : Matrix (Fin D) (Fin D) ℝ},
  star U * U = 1 →
    ∀ (X : Matrix (Fin D) (Fin D) ℝ),
      DPTheory.Paper06.frobNormSq (U * X) = DPTheory.Paper06.frobNormSq X
```

### `DPTheory.Paper06.frobNormSq_orthogonal_right` (`theorem`, L4500)

```lean
theorem DPTheory.Paper06.frobNormSq_orthogonal_right :
∀ {D : ℕ} {V : Matrix (Fin D) (Fin D) ℝ},
  V * star V = 1 →
    ∀ (X : Matrix (Fin D) (Fin D) ℝ),
      DPTheory.Paper06.frobNormSq (X * V) = DPTheory.Paper06.frobNormSq X
```

### `DPTheory.Paper06.frobNormSq_specMap_sub_le` (`theorem`, L4513)

```lean
theorem DPTheory.Paper06.frobNormSq_specMap_sub_le :
∀ {D : ℕ} {A B : Matrix (Fin D) (Fin D) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) {f : ℝ → ℝ}
  {L : ℝ},
  0 ≤ L →
    (∀ (s t : ℝ), |f s - f t| ≤ L * |s - t|) →
      DPTheory.Paper06.frobNormSq (DPTheory.Paper06.specMap hA f - DPTheory.Paper06.specMap hB f) ≤
        L ^ 2 * DPTheory.Paper06.frobNormSq (A - B)
```

### `DPTheory.Paper06.specMap_congr_of_lipschitz` (`theorem`, L4583)

```lean
theorem DPTheory.Paper06.specMap_congr_of_lipschitz :
∀ {D : ℕ} {A B : Matrix (Fin D) (Fin D) ℝ},
  A = B →
    ∀ (hA : A.IsHermitian) (hB : B.IsHermitian) {f : ℝ → ℝ} {L : ℝ},
      0 ≤ L →
        (∀ (s t : ℝ), |f s - f t| ≤ L * |s - t|) →
          DPTheory.Paper06.specMap hA f = DPTheory.Paper06.specMap hB f
```

### `DPTheory.Paper06.symRescalingMat_eq_specMap` (`theorem`, L4609)

```lean
theorem DPTheory.Paper06.symRescalingMat_eq_specMap :
∀ {D : ℕ} {H : Matrix (Fin D) (Fin D) ℝ} (hH : H.IsHermitian),
  DPTheory.Paper06.symRescalingMat H = DPTheory.Paper06.specMap hH DPTheory.Paper06.rescalingFn
```

### `DPTheory.Paper06.continuous_symRescalingFlat` (`theorem`, L4619)

```lean
theorem DPTheory.Paper06.continuous_symRescalingFlat :
∀ {D : ℕ}, Continuous DPTheory.Paper06.symRescalingFlat
```

### `DPTheory.Paper06.measurable_symRescalingFlat` (`theorem`, L4682)

```lean
theorem DPTheory.Paper06.measurable_symRescalingFlat :
∀ {D : ℕ}, Measurable DPTheory.Paper06.symRescalingFlat
```

### `DPTheory.Paper06.measurable_mulVec_flat` (`theorem`, L4723)

```lean
theorem DPTheory.Paper06.measurable_mulVec_flat :
∀ {D : ℕ}, Measurable fun p => (DPTheory.Paper06.unflattenMat p.1).mulVec p.2
```

### `DPTheory.Paper06.measurable_matMul_flat` (`theorem`, L4732)

```lean
theorem DPTheory.Paper06.measurable_matMul_flat :
∀ {D : ℕ},
  Measurable fun p =>
    DPTheory.Paper06.flattenMat
      (DPTheory.Paper06.unflattenMat p.1 * DPTheory.Paper06.unflattenMat p.2)
```

### `DPTheory.Paper06.measurable_alg1StateStep` (`theorem`, L4742)

```lean
theorem DPTheory.Paper06.measurable_alg1StateStep :
∀ {D K : ℕ} (γ α_emp τ_shift : ℝ),
  Measurable fun p => DPTheory.Paper06.alg1StateStep γ α_emp τ_shift p.1 p.2
```

### `DPTheory.Paper06.measurable_alg1State` (`theorem`, L4841)

```lean
theorem DPTheory.Paper06.measurable_alg1State :
∀ {D K : ℕ} (γ α_emp τ_shift : ℝ) (r : ℕ), Measurable (DPTheory.Paper06.alg1State γ α_emp τ_shift r)
```

### `DPTheory.Paper06.measurable_alg1DecodeOutput` (`theorem`, L4866)

```lean
theorem DPTheory.Paper06.measurable_alg1DecodeOutput :
∀ {D K : ℕ} (γ α_emp τ_shift : ℝ) (R : ℕ),
  Measurable (DPTheory.Paper06.alg1DecodeOutput γ α_emp τ_shift R)
```

### `DPTheory.Paper06.alg1Basis_isUnit` (`theorem`, L4870)

```lean
theorem DPTheory.Paper06.alg1Basis_isUnit :
∀ {D K : ℕ} (γ α_emp τ_shift : ℝ) (r : ℕ) (h : Fin r → DPTheory.Paper06.RoundTranscript D K),
  IsUnit (DPTheory.Paper06.alg1Basis γ α_emp τ_shift r h).det
```

### `DPTheory.Paper06.measurable_normalizeVec` (`theorem`, L4904)

```lean
theorem DPTheory.Paper06.measurable_normalizeVec :
∀ {D : ℕ}, Measurable DPTheory.Paper06.normalizeVec
```

### `DPTheory.Paper06.measurable_precondDataset_pair` (`theorem`, L4914)

```lean
theorem DPTheory.Paper06.measurable_precondDataset_pair :
∀ {D n : ℕ},
  Measurable fun p => DPTheory.Paper06.precondDataset (DPTheory.Paper06.unflattenMat p.2) p.1
```

### `DPTheory.Paper06.measurable_dot_pair` (`theorem`, L4927)

```lean
theorem DPTheory.Paper06.measurable_dot_pair :
∀ {D : ℕ}, Measurable fun p => DPTheory.Paper06.dot p.1 p.2
```

### `DPTheory.Paper06.measurable_gradEmpPsi_pair` (`theorem`, L4932)

```lean
theorem DPTheory.Paper06.measurable_gradEmpPsi_pair :
∀ {D n : ℕ} (γ : ℝ), Measurable fun p => DPTheory.Paper06.gradEmpPsi γ p.1 p.2
```

### `DPTheory.Paper06.measurable_empH_pair` (`theorem`, L4945)

```lean
theorem DPTheory.Paper06.measurable_empH_pair :
∀ {D n : ℕ} (γ : ℝ), Measurable fun p => DPTheory.Paper06.empH γ p.1 p.2
```

### `DPTheory.Paper06.measurable_localDualWeight_pair` (`theorem`, L4951)

```lean
theorem DPTheory.Paper06.measurable_localDualWeight_pair :
∀ {D K : ℕ} (γ : ℝ), Measurable fun p => DPTheory.Paper06.localDualWeight γ p.1 p.2
```

### `DPTheory.Paper06.measurable_empDualMass_pair` (`theorem`, L4963)

```lean
theorem DPTheory.Paper06.measurable_empDualMass_pair :
∀ {D n K : ℕ} (γ : ℝ), Measurable fun p => DPTheory.Paper06.empDualMass γ p.1 p.2
```

### `DPTheory.Paper06.measurable_empSecondMomentFlat_pair` (`theorem`, L4969)

```lean
theorem DPTheory.Paper06.measurable_empSecondMomentFlat_pair :
∀ {D n K : ℕ} (γ : ℝ),
  Measurable fun p => DPTheory.Paper06.flattenMat (DPTheory.Paper06.empSecondMomentMat γ p.1 p.2)
```

### `DPTheory.Paper06.measurable_precondDataset_alg1Basis` (`theorem`, L4983)

```lean
theorem DPTheory.Paper06.measurable_precondDataset_alg1Basis :
∀ {D n K : ℕ} (γ α_emp τ_shift : ℝ) (r : ℕ),
  Measurable fun p =>
    DPTheory.Paper06.precondDataset (DPTheory.Paper06.alg1Basis γ α_emp τ_shift r p.2) p.1
```

### `DPTheory.Paper06.isMarkovKernel_map_of_measurable` (`theorem`, L4995)

```lean
theorem DPTheory.Paper06.isMarkovKernel_map_of_measurable :
∀ {α : Type u_1} {β : Type u_2} {γ : Type u_3} [inst : MeasurableSpace α]
  [inst_1 : MeasurableSpace β] [inst_2 : MeasurableSpace γ] (κ : ProbabilityTheory.Kernel α β)
  [ProbabilityTheory.IsMarkovKernel κ] {f : β → γ},
  Measurable f → ProbabilityTheory.IsMarkovKernel (κ.map f)
```

### `DPTheory.Paper06.kernel_compProd_eval` (`theorem`, L5004)

```lean
theorem DPTheory.Paper06.kernel_compProd_eval :
∀ {α : Type u_1} {β : Type u_2} {γ : Type u_3} [inst : MeasurableSpace α]
  [inst_1 : MeasurableSpace β] [inst_2 : MeasurableSpace γ] (κ : ProbabilityTheory.Kernel α β)
  [ProbabilityTheory.IsSFiniteKernel κ] (η : ProbabilityTheory.Kernel (α × β) γ)
  [ProbabilityTheory.IsSFiniteKernel η] (a : α),
  (κ.compProd η) a = (κ a).compProd (η.comap (fun b => (a, b)) ⋯)
```

### `DPTheory.Paper06.measurable_alg1QueryGrad` (`theorem`, L5028)

```lean
theorem DPTheory.Paper06.measurable_alg1QueryGrad :
∀ {D n K : ℕ} (γ α_emp τ_shift : ℝ) (r k : ℕ),
  Measurable (DPTheory.Paper06.alg1QueryGrad γ α_emp τ_shift r k)
```

### `DPTheory.Paper06.measurable_alg1QueryH` (`theorem`, L5052)

```lean
theorem DPTheory.Paper06.measurable_alg1QueryH :
∀ {D n K : ℕ} (γ α_emp τ_shift : ℝ) (r : ℕ),
  Measurable (DPTheory.Paper06.alg1QueryH γ α_emp τ_shift r)
```

### `DPTheory.Paper06.measurable_alg1QueryZ` (`theorem`, L5077)

```lean
theorem DPTheory.Paper06.measurable_alg1QueryZ :
∀ {D n K : ℕ} (γ α_emp τ_shift : ℝ) (r : ℕ),
  Measurable (DPTheory.Paper06.alg1QueryZ γ α_emp τ_shift r)
```

### `DPTheory.Paper06.measurable_alg1QueryM` (`theorem`, L5104)

```lean
theorem DPTheory.Paper06.measurable_alg1QueryM :
∀ {D n K : ℕ} (γ α_emp τ_shift : ℝ) (r : ℕ),
  Measurable (DPTheory.Paper06.alg1QueryM γ α_emp τ_shift r)
```

### `DPTheory.Paper06.instIsMarkovKernelAlg1Access1` (`theorem`, L5143)

```lean
theorem DPTheory.Paper06.instIsMarkovKernelAlg1Access1 :
∀ {D n K R : ℕ} (sp : DPTheory.Paper06.Alg1PrivacySpec D n K R) (α_emp τ_shift : ℝ) (r : ℕ)
  (prev :
    ProbabilityTheory.Kernel (Fin n → Fin D → ℝ) (Fin r → DPTheory.Paper06.RoundTranscript D K))
  [ProbabilityTheory.IsMarkovKernel prev] (k : ℕ),
  ProbabilityTheory.IsMarkovKernel
    (DPTheory.Paper06.alg1AdaptiveAccess1Kernel sp α_emp τ_shift r prev k)
```

### `DPTheory.Paper06.instIsMarkovKernelAlg1RoundAppend` (`theorem`, L5180)

```lean
theorem DPTheory.Paper06.instIsMarkovKernelAlg1RoundAppend :
∀ {D n K R : ℕ} (sp : DPTheory.Paper06.Alg1PrivacySpec D n K R) (α_emp τ_shift : ℝ) (r : ℕ)
  (prev :
    ProbabilityTheory.Kernel (Fin n → Fin D → ℝ) (Fin r → DPTheory.Paper06.RoundTranscript D K))
  [ProbabilityTheory.IsMarkovKernel prev],
  ProbabilityTheory.IsMarkovKernel
    (DPTheory.Paper06.alg1AdaptiveRoundAppendKernel sp α_emp τ_shift r prev)
```

### `DPTheory.Paper06.instIsMarkovKernelAlg1Transcript` (`theorem`, L5205)

```lean
theorem DPTheory.Paper06.instIsMarkovKernelAlg1Transcript :
∀ {D n K R : ℕ} (sp : DPTheory.Paper06.Alg1PrivacySpec D n K R) (α_emp τ_shift : ℝ) (r : ℕ),
  ProbabilityTheory.IsMarkovKernel
    (DPTheory.Paper06.alg1AdaptiveTranscriptKernel sp α_emp τ_shift r)
```

### `DPTheory.Paper06.instIsMarkovKernelAlg1Output` (`theorem`, L5230)

```lean
theorem DPTheory.Paper06.instIsMarkovKernelAlg1Output :
∀ {D n K R : ℕ} (sp : DPTheory.Paper06.Alg1PrivacySpec D n K R) (α_emp τ_shift : ℝ) (r : ℕ),
  ProbabilityTheory.IsMarkovKernel (DPTheory.Paper06.alg1AdaptiveOutputKernel sp α_emp τ_shift r)
```

### `DPTheory.Paper06.alg1AdaptiveOutput_eq_map` (`theorem`, L5241)

```lean
theorem DPTheory.Paper06.alg1AdaptiveOutput_eq_map :
∀ {D n K R : ℕ} (sp : DPTheory.Paper06.Alg1PrivacySpec D n K R) (α_emp τ_shift : ℝ) (r : ℕ)
  (S : Fin n → Fin D → ℝ),
  DPTheory.Paper06.alg1AdaptiveOutput sp α_emp τ_shift r S =
    MeasureTheory.Measure.map (DPTheory.Paper06.alg1DecodeOutput sp.γ α_emp τ_shift r)
      (DPTheory.Paper06.alg1AdaptiveTranscript sp α_emp τ_shift r S)
```

### `DPTheory.Paper06.alg1AdaptiveAccess1_probZCDP` (`theorem`, L5250)

```lean
theorem DPTheory.Paper06.alg1AdaptiveAccess1_probZCDP :
∀ {D n K R : ℕ} (sp : DPTheory.Paper06.Alg1PrivacySpec D n K R) (α_emp τ_shift : ℝ) (r : ℕ)
  (prev :
    ProbabilityTheory.Kernel (Fin n → Fin D → ℝ) (Fin r → DPTheory.Paper06.RoundTranscript D K))
  [ProbabilityTheory.IsMarkovKernel prev] {ρ_prev : ℝ},
  DPTheory.ProbZCDP (fun S => prev S) DPTheory.HammingAdj ρ_prev →
    ∀ (k : ℕ),
      DPTheory.ProbZCDP
        (fun S => (DPTheory.Paper06.alg1AdaptiveAccess1Kernel sp α_emp τ_shift r prev k) S)
        DPTheory.HammingAdj (ρ_prev + ↑k * (3 / 8 * sp.ρ_round / ↑K))
```

### `DPTheory.Paper06.alg1AdaptiveRoundAppend_probZCDP` (`theorem`, L5322)

```lean
theorem DPTheory.Paper06.alg1AdaptiveRoundAppend_probZCDP :
∀ {D n K R : ℕ} (sp : DPTheory.Paper06.Alg1PrivacySpec D n K R) (α_emp τ_shift : ℝ) (r : ℕ)
  (prev :
    ProbabilityTheory.Kernel (Fin n → Fin D → ℝ) (Fin r → DPTheory.Paper06.RoundTranscript D K))
  [ProbabilityTheory.IsMarkovKernel prev] {ρ_prev : ℝ},
  DPTheory.ProbZCDP (fun S => prev S) DPTheory.HammingAdj ρ_prev →
    DPTheory.ProbZCDP
      (fun S => (DPTheory.Paper06.alg1AdaptiveRoundAppendKernel sp α_emp τ_shift r prev) S)
      DPTheory.HammingAdj (ρ_prev + sp.ρ_round)
```

### `DPTheory.Paper06.alg1AdaptiveTranscript_probZCDP` (`theorem`, L5429)

```lean
theorem DPTheory.Paper06.alg1AdaptiveTranscript_probZCDP :
∀ {D n K R : ℕ} (sp : DPTheory.Paper06.Alg1PrivacySpec D n K R) (α_emp τ_shift : ℝ) (r : ℕ),
  DPTheory.ProbZCDP (DPTheory.Paper06.alg1AdaptiveTranscript sp α_emp τ_shift r) DPTheory.HammingAdj
    (↑r * sp.ρ_round)
```

### `DPTheory.Paper06.theorem1_alg1_adaptive_privacy` (`theorem`, L5451)

```lean
theorem DPTheory.Paper06.theorem1_alg1_adaptive_privacy :
∀ {D n K R : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) (γ α_emp τ_shift : ℝ)
  (hn : 0 < n) (hK : 0 < K) (hR : 0 < R),
  have sp :=
    { γ := γ, ρ_round := DPTheory.Paper06.rhoBudget ε δ / ↑R, hn := hn, hK := hK, hR := hR,
      hρ_pos := ⋯ };
  DPTheory.ProbZCDP (DPTheory.Paper06.alg1AdaptiveTranscript sp α_emp τ_shift R) DPTheory.HammingAdj
      (DPTheory.Paper06.rhoBudget ε δ) ∧
    DPTheory.ProbZCDP (DPTheory.Paper06.alg1AdaptiveOutput sp α_emp τ_shift R) DPTheory.HammingAdj
        (DPTheory.Paper06.rhoBudget ε δ) ∧
      DPTheory.ProbApproxDP (DPTheory.Paper06.alg1AdaptiveOutput sp α_emp τ_shift R)
        DPTheory.HammingAdj ε δ
```

### `DPTheory.Paper06.roundCount_props` (`theorem`, L5500)

```lean
theorem DPTheory.Paper06.roundCount_props :
∀ {D : ℕ},
  1 ≤ D →
    ∀ {ρ₀ : ℝ},
      0 < ρ₀ →
        ρ₀ < 1 →
          1 ≤ DPTheory.Paper06.roundCount D ρ₀ ∧
            1 ≤ 1.35 ^ DPTheory.Paper06.roundCount D ρ₀ * ρ₀ ^ D
```

### `DPTheory.Paper06.theorem2_volume_contradiction_termination` (`theorem`, L5529)

```lean
theorem DPTheory.Paper06.theorem2_volume_contradiction_termination :
∀ {D : ℕ},
  1 ≤ D →
    ∀ {ρ₀ c : ℝ},
      0 < ρ₀ →
        ρ₀ < 1 →
          1.35 < c →
            ∀ (K : Fin (DPTheory.Paper06.roundCount D ρ₀ + 1) → Set (Fin D → ℝ))
              (halted : Fin (DPTheory.Paper06.roundCount D ρ₀) → Prop),
              ENNReal.ofReal (ρ₀ ^ D) * MeasureTheory.volume (Metric.closedBall 0 1) ≤
                  MeasureTheory.volume
                    (DPTheory.Paper06.toEuclid '' (K 0 ∩ DPTheory.Paper06.unitBall D)) →
                (∀ (r : Fin (DPTheory.Paper06.roundCount D ρ₀)),
                    ¬halted r →
                      ENNReal.ofReal c *
                          MeasureTheory.volume
                            (DPTheory.Paper06.toEuclid ''
                              (K r.castSucc ∩ DPTheory.Paper06.unitBall D)) ≤
                        MeasureTheory.volume
                          (DPTheory.Paper06.toEuclid '' (K r.succ ∩ DPTheory.Paper06.unitBall D))) →
                  ∃ r, halted r
```

### `DPTheory.Paper06.table2_constant_1300_continuous` (`theorem`, L5610)

```lean
theorem DPTheory.Paper06.table2_constant_1300_continuous :
∀ {D : ℕ},
  2 ≤ D →
    ∀ {α β₀ S₀ : ℝ},
      0 < α →
        α < 1 / 2 →
          0 < β₀ →
            β₀ < 1 →
              1300 * ↑D * (√↑D + √(2 * Real.log (1 / β₀))) / (α / 4) ≤ S₀ →
                have α_emp := α / 4;
                have γ := 1 / (8 * ↑D);
                have ξ := α_emp * γ / 8;
                have K := ⌈10 / (γ * √α_emp)⌉₊;
                have M₀ := √↑D + √(2 * Real.log (1 / β₀));
                ↑K ≤ 10.1 / (γ * √α_emp) ∧
                  4 / (γ * ↑K * (↑K + 1)) < ξ / 3 ∧
                    γ / 2 * (16 / (3 * S₀ ^ 2) * (2 * ↑K ^ 2 * ↑D + 3 * ↑K * Real.log (1 / β₀))) <
                        ξ / 6 ∧
                      8 / (3 * S₀) * M₀ < ξ / 6 ∧
                        (4 * M₀ / S₀ < α_emp / 16 ∧ 4 * M₀ / S₀ < 5 * α_emp / (1536 * ↑D)) ∧
                          8 * M₀ / (√3 * S₀) < 5 * α_emp / (1024 * ↑D) ∧
                            4 / (γ * ↑K * (↑K + 1)) + ξ / 6 + ξ / 6 + ξ / 6 < 5 / 6 * ξ
```

### `DPTheory.Paper06.table2_constant_1300_discrete` (`theorem`, L5851)

```lean
theorem DPTheory.Paper06.table2_constant_1300_discrete :
∀ {D : ℕ},
  2 ≤ D →
    ∀ {α β₀ S₀ cal : ℝ},
      0 < α →
        α < 1 / 2 →
          0 < β₀ →
            β₀ < 1 →
              1 ≤ cal →
                cal ≤ 1.001 →
                  1300 * ↑D * (√↑D + √(2 * Real.log (1 / β₀))) / (α / 4) ≤ S₀ →
                    have α_emp := α / 4;
                    have γ := 1 / (8 * ↑D);
                    have ξ := α_emp * γ / 8;
                    have K := ⌈10 / (γ * √α_emp)⌉₊;
                    have M₀ := √↑D + √(2 * Real.log (1 / β₀));
                    cal * (γ / 2) *
                          (16 / (3 * S₀ ^ 2) * (2 * ↑K ^ 2 * ↑D + 3 * ↑K * Real.log (1 / β₀))) <
                        ξ / 6 ∧
                      √cal * (8 / (3 * S₀)) * M₀ < ξ / 6 ∧
                        (√cal * (4 * M₀ / S₀) < α_emp / 16 ∧
                            √cal * (4 * M₀ / S₀) < 5 * α_emp / (1536 * ↑D)) ∧
                          2.58 * (4 * √cal / (√3 * S₀)) * M₀ < 5 * α_emp / (1024 * ↑D)
```

### `DPTheory.Paper06.alg1InnerSteps_pos` (`theorem`, L6044)

```lean
theorem DPTheory.Paper06.alg1InnerSteps_pos :
∀ {D : ℕ}, 2 ≤ D → ∀ {α : ℝ}, 0 < α → 0 < DPTheory.Paper06.alg1InnerSteps D α
```

### `DPTheory.Paper06.alg1SampleThreshold_implies_S0` (`theorem`, L6061)

```lean
theorem DPTheory.Paper06.alg1SampleThreshold_implies_S0 :
∀ {D n : ℕ},
  2 ≤ D →
    ∀ {α β ε δ ρ₀ : ℝ},
      0 < α →
        0 < ε →
          0 < δ →
            δ < 1 →
              0 < ρ₀ →
                ρ₀ < 1 →
                  DPTheory.Paper06.alg1SampleThreshold D α β ε δ ρ₀ ≤ ↑n →
                    have R := DPTheory.Paper06.roundCount D ρ₀;
                    have β₀ := β / (10 * ↑R);
                    have M₀ := √↑D + √(2 * Real.log (1 / β₀));
                    have S₀ := ↑n * √(DPTheory.Paper06.rhoBudget ε δ) / √↑R;
                    1300 * ↑D * M₀ / (α / 4) ≤ S₀
```

### `DPTheory.Paper06.alg1StateAt_succ` (`theorem`, L6116)

```lean
theorem DPTheory.Paper06.alg1StateAt_succ :
∀ {D K R : ℕ} (γ α_emp τ_shift : ℝ) (tr : Fin R → DPTheory.Paper06.RoundTranscript D K) (m : ℕ)
  (hm : m + 1 ≤ R),
  DPTheory.Paper06.alg1StateAt γ α_emp τ_shift tr (m + 1) hm =
    DPTheory.Paper06.alg1StateStep γ α_emp τ_shift
      (DPTheory.Paper06.alg1StateAt γ α_emp τ_shift tr m ⋯) (tr ⟨m, hm⟩)
```

### `DPTheory.Paper06.alg1RoundNoiseMatE_isHermitian` (`theorem`, L6159)

```lean
theorem DPTheory.Paper06.alg1RoundNoiseMatE_isHermitian :
∀ {D n K R : ℕ} (γ α_emp τ_shift : ℝ) (S : Fin n → Fin D → ℝ)
  (tr : Fin R → DPTheory.Paper06.RoundTranscript D K) (r : Fin R),
  (DPTheory.Paper06.alg1RoundNoiseMatE γ α_emp τ_shift S tr r).IsHermitian
```

### `DPTheory.Paper06.empSecondMomentMat_isHermitian` (`theorem`, L6164)

```lean
theorem DPTheory.Paper06.empSecondMomentMat_isHermitian :
∀ {D n K : ℕ} (γ : ℝ) (xs : Fin K → Fin D → ℝ) (S_tilde : Fin n → Fin D → ℝ),
  (DPTheory.Paper06.empSecondMomentMat γ xs S_tilde).IsHermitian
```

### `DPTheory.Paper06.symmetrizeMat_roundW0_eq` (`theorem`, L6173)

```lean
theorem DPTheory.Paper06.symmetrizeMat_roundW0_eq :
∀ {D n K R : ℕ} (γ α_emp τ_shift : ℝ) (S : Fin n → Fin D → ℝ)
  (tr : Fin R → DPTheory.Paper06.RoundTranscript D K) (r : Fin R),
  have B_r := DPTheory.Paper06.alg1BasisAt γ α_emp τ_shift tr ↑r ⋯;
  have gs := (tr r).1.1.1;
  DPTheory.Paper06.symmetrizeMat (DPTheory.Paper06.unflattenMat (tr r).2) =
    DPTheory.Paper06.empSecondMomentMat γ (DPTheory.Paper06.lcAllQueryPoints γ gs)
        (DPTheory.Paper06.precondDataset B_r S) +
      DPTheory.Paper06.alg1RoundNoiseMatE γ α_emp τ_shift S tr r
```

### `DPTheory.Paper06.alg1_events_imply_lemma3_bounds` (`theorem`, L6266)

```lean
theorem DPTheory.Paper06.alg1_events_imply_lemma3_bounds :
∀ {D n : ℕ} (hD : 2 ≤ D) (hn : 0 < n) {α β ε δ ρ₀ : ℝ} (hα0 : 0 < α),
  α < 1 / 2 →
    0 < β →
      β < 1 / 2 →
        ∀ (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ < 1),
          DPTheory.Paper06.alg1SampleThreshold D α β ε δ ρ₀ ≤ ↑n →
            ∀ (S : Fin n → Fin D → ℝ)
              (tr :
                Fin (DPTheory.Paper06.roundCount D ρ₀) →
                  DPTheory.Paper06.RoundTranscript D (DPTheory.Paper06.alg1InnerSteps D α))
              (r : Fin (DPTheory.Paper06.roundCount D ρ₀)),
              have sp := DPTheory.Paper06.alg1PrescribedSpec hD hn hα0 hε hδ0 hδ1 hρ0 hρ1;
              have R := DPTheory.Paper06.roundCount D ρ₀;
              have α_emp := α / 4;
              have τ_shift := 1 / (16 * ↑D);
              have β₀ := β / (10 * ↑R);
              have M₀ := √↑D + √(2 * Real.log (1 / β₀));
              have S₀ := ↑n * √(DPTheory.Paper06.rhoBudget ε δ) / √↑R;
              tr ∈ DPTheory.Paper06.alg1EventE1 sp α_emp τ_shift β₀ S r →
                tr ∈ DPTheory.Paper06.alg1EventE2 sp α_emp τ_shift S₀ M₀ S r →
                  tr ∈ DPTheory.Paper06.alg1EventE3 sp α_emp τ_shift S₀ M₀ S r →
                    tr ∈ DPTheory.Paper06.alg1EventE4 sp α_emp τ_shift S₀ M₀ S r →
                      tr ∈ DPTheory.Paper06.alg1EventE5 sp α_emp τ_shift S₀ M₀ S r →
                        have tr_lc :=
                          DPTheory.Paper06.alg1RoundTrajectory hn ⋯ ⋯ α_emp τ_shift S tr r;
                        DPTheory.Paper06.rAGD tr_lc ≤ α_emp * tr_lc.γ / 8 ∧
                          |DPTheory.Paper06.alg1RoundNoiseL sp.γ α_emp τ_shift S tr r| ≤ α_emp / 8 ∧
                            |DPTheory.Paper06.alg1RoundNoiseZ sp.γ α_emp τ_shift S tr r| ≤
                                5 * α_emp / (1536 * ↑D) ∧
                              DPTheory.Paper06.OpNormLe
                                (DPTheory.Paper06.alg1RoundNoiseMatE sp.γ α_emp τ_shift S tr r)
                                (5 * α_emp / (1024 * ↑D))
```

### `DPTheory.Paper06.measurable_empErr_vec` (`theorem`, L6403)

```lean
theorem DPTheory.Paper06.measurable_empErr_vec :
∀ {D n : ℕ} (S : Fin n → Fin D → ℝ), Measurable fun w => DPTheory.Paper06.empErr S w
```

### `DPTheory.Paper06.measurableSet_alg1FailureSet` (`theorem`, L6410)

```lean
theorem DPTheory.Paper06.measurableSet_alg1FailureSet :
∀ {D n : ℕ} (S : Fin n → Fin D → ℝ) (α : ℝ), MeasurableSet (DPTheory.Paper06.alg1FailureSet S α)
```

### `DPTheory.Paper06.theorem2_part1_homogeneous_lp` (`theorem`, L6420)

```lean
theorem DPTheory.Paper06.theorem2_part1_homogeneous_lp :
∀ {D n : ℕ} (hD : 2 ≤ D) (hn : 0 < n) {α β ε δ ρ₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2),
  0 < β →
    β < 1 / 2 →
      ∀ (hε : 0 < ε),
        ε ≤ 1 →
          ∀ (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ < 1),
            DPTheory.Paper06.alg1SampleThreshold D α β ε δ ρ₀ ≤ ↑n →
              ∀ (S : Fin n → Fin D → ℝ),
                (∀ (i : Fin n), S i ≠ 0) →
                  ∀ (u₀ : Fin D → ℝ),
                    (∀ (v : Fin D → ℝ),
                        DPTheory.Paper06.l2Norm (v - u₀) ≤ ρ₀ →
                          v ∈ DPTheory.Paper06.feasibleCone S ∩ DPTheory.Paper06.unitBall D) →
                      (have sp := DPTheory.Paper06.alg1PrescribedSpec hD hn hα0 hε hδ0 ⋯ hρ0 hρ1;
                        let R := DPTheory.Paper06.roundCount D ρ₀;
                        have α_emp := α / 4;
                        have τ_shift := 1 / (16 * ↑D);
                        have β₀ := β / (10 * ↑R);
                        have M₀ := √↑D + √(2 * Real.log (1 / β₀));
                        have S₀ := ↑n * √(DPTheory.Paper06.rhoBudget ε δ) / √↑R;
                        have μ := DPTheory.Paper06.alg1AdaptiveTranscript sp α_emp τ_shift R S;
                        (∀ (r : Fin R),
                            μ (DPTheory.Paper06.alg1EventE1 sp α_emp τ_shift β₀ S r)ᶜ ≤
                              ENNReal.ofReal β₀) ∧
                          (∀ (r : Fin R),
                              μ (DPTheory.Paper06.alg1EventE2 sp α_emp τ_shift S₀ M₀ S r)ᶜ ≤
                                ENNReal.ofReal β₀) ∧
                            (∀ (r : Fin R),
                                μ (DPTheory.Paper06.alg1EventE3 sp α_emp τ_shift S₀ M₀ S r)ᶜ ≤
                                  ENNReal.ofReal β₀) ∧
                              (∀ (r : Fin R),
                                  μ (DPTheory.Paper06.alg1EventE4 sp α_emp τ_shift S₀ M₀ S r)ᶜ ≤
                                    ENNReal.ofReal β₀) ∧
                                ∀ (r : Fin R),
                                  μ (DPTheory.Paper06.alg1EventE5 sp α_emp τ_shift S₀ M₀ S r)ᶜ ≤
                                    ENNReal.ofReal β₀) →
                        have sp := DPTheory.Paper06.alg1PrescribedSpec hD hn hα0 hε hδ0 ⋯ hρ0 hρ1;
                        have R := DPTheory.Paper06.roundCount D ρ₀;
                        have α_emp := α / 4;
                        have τ_shift := 1 / (16 * ↑D);
                        DPTheory.ProbZCDP (DPTheory.Paper06.alg1AdaptiveOutput sp α_emp τ_shift R)
                            DPTheory.HammingAdj (DPTheory.Paper06.rhoBudget ε δ) ∧
                          DPTheory.ProbApproxDP
                              (DPTheory.Paper06.alg1AdaptiveOutput sp α_emp τ_shift R)
                              DPTheory.HammingAdj ε δ ∧
                            (DPTheory.Paper06.alg1AdaptiveOutput sp α_emp τ_shift R S)
                                (DPTheory.Paper06.alg1FailureSet S α) ≤
                              ENNReal.ofReal (β / 2)
```

### `DPTheory.Paper06.theorem2_part1_absolute_violations` (`theorem`, L6744)

```lean
theorem DPTheory.Paper06.theorem2_part1_absolute_violations :
∀ {D n : ℕ},
  0 < n →
    ∀ {N_viol : ℝ},
      0 < N_viol →
        ∀ (S : Fin n → Fin D → ℝ) (w_small w_large : Fin D → ℝ),
          DPTheory.Paper06.l2Norm w_small = 1 →
            (2 * N_viol < ↑n → w_large ≠ 0 ∧ DPTheory.Paper06.empErr S w_large < N_viol / ↑n / 4) →
              have w := if ↑n ≤ 2 * N_viol then w_small else w_large;
              w ≠ 0 ∧ ↑n * DPTheory.Paper06.empErr S w ≤ 2 * N_viol
```

### `DPTheory.Paper06.measurable_signBool` (`theorem`, L6787)

```lean
theorem DPTheory.Paper06.measurable_signBool :
Measurable DPTheory.Paper06.signBool
```

### `DPTheory.Paper06.measurable_liftLabeled` (`theorem`, L6789)

```lean
theorem DPTheory.Paper06.measurable_liftLabeled :
∀ {d : ℕ}, Measurable DPTheory.Paper06.liftLabeled
```

### `DPTheory.Paper06.liftLabeled_ne_zero` (`theorem`, L6797)

```lean
theorem DPTheory.Paper06.liftLabeled_ne_zero :
∀ {d : ℕ} (ex : DPTheory.Paper06.LabeledEx d), DPTheory.Paper06.liftLabeled ex ≠ 0
```

### `DPTheory.Paper06.l2Norm_liftLabeled_le` (`theorem`, L6804)

```lean
theorem DPTheory.Paper06.l2Norm_liftLabeled_le :
∀ {d : ℕ} {U : ℝ},
  1 ≤ U →
    ∀ (ex : DPTheory.Paper06.LabeledEx d),
      (∀ (j : Fin d), |ex.1 j| ≤ U) →
        DPTheory.Paper06.l2Norm (DPTheory.Paper06.liftLabeled ex) ≤ U * √↑(d + 1)
```

### `DPTheory.Paper06.measurable_liftSample` (`theorem`, L6832)

```lean
theorem DPTheory.Paper06.measurable_liftSample :
∀ {d n : ℕ}, Measurable DPTheory.Paper06.liftSample
```

### `DPTheory.Paper06.hammingAdj_liftSample` (`theorem`, L6837)

```lean
theorem DPTheory.Paper06.hammingAdj_liftSample :
∀ {d n : ℕ} {X Y : Fin n → DPTheory.Paper06.LabeledEx d},
  DPTheory.HammingAdj X Y →
    DPTheory.HammingAdj (DPTheory.Paper06.liftSample X) (DPTheory.Paper06.liftSample Y)
```

### `DPTheory.Paper06.probZCDP_comp_liftSample` (`theorem`, L6847)

```lean
theorem DPTheory.Paper06.probZCDP_comp_liftSample :
∀ {d n : ℕ} {Ω : Type u_1} [inst : MeasurableSpace Ω]
  {M : (Fin n → Fin (d + 1) → ℝ) → MeasureTheory.Measure Ω} {ρ : ℝ},
  DPTheory.ProbZCDP M DPTheory.HammingAdj ρ →
    DPTheory.ProbZCDP (fun Z => M (DPTheory.Paper06.liftSample Z)) DPTheory.HammingAdj ρ
```

### `DPTheory.Paper06.probApproxDP_comp_liftSample` (`theorem`, L6855)

```lean
theorem DPTheory.Paper06.probApproxDP_comp_liftSample :
∀ {d n : ℕ} {Ω : Type u_1} [inst : MeasurableSpace Ω]
  {M : (Fin n → Fin (d + 1) → ℝ) → MeasureTheory.Measure Ω} {ε δ : ℝ},
  DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
    DPTheory.ProbApproxDP (fun Z => M (DPTheory.Paper06.liftSample Z)) DPTheory.HammingAdj ε δ
```

### `DPTheory.Paper06.measurableSet_misclassSet` (`theorem`, L6868)

```lean
theorem DPTheory.Paper06.measurableSet_misclassSet :
∀ {d : ℕ} (w : Fin (d + 1) → ℝ), MeasurableSet (DPTheory.Paper06.misclassSet w)
```

### `DPTheory.Paper06.measurable_popErr` (`theorem`, L6878)

```lean
theorem DPTheory.Paper06.measurable_popErr :
∀ {d : ℕ} (𝒟 : MeasureTheory.Measure (DPTheory.Paper06.LabeledEx d))
  [MeasureTheory.IsProbabilityMeasure 𝒟], Measurable (DPTheory.Paper06.popErr 𝒟)
```

### `DPTheory.Paper06.popErr_nonneg` (`theorem`, L6901)

```lean
theorem DPTheory.Paper06.popErr_nonneg :
∀ {d : ℕ} (𝒟 : MeasureTheory.Measure (DPTheory.Paper06.LabeledEx d)) (w : Fin (d + 1) → ℝ),
  0 ≤ DPTheory.Paper06.popErr 𝒟 w
```

### `DPTheory.Paper06.popErr_le_one` (`theorem`, L6905)

```lean
theorem DPTheory.Paper06.popErr_le_one :
∀ {d : ℕ} (𝒟 : MeasureTheory.Measure (DPTheory.Paper06.LabeledEx d))
  [MeasureTheory.IsProbabilityMeasure 𝒟] (w : Fin (d + 1) → ℝ), DPTheory.Paper06.popErr 𝒟 w ≤ 1
```

### `DPTheory.Paper06.popErr_zero` (`theorem`, L6911)

```lean
theorem DPTheory.Paper06.popErr_zero :
∀ {d : ℕ} (𝒟 : MeasureTheory.Measure (DPTheory.Paper06.LabeledEx d))
  [MeasureTheory.IsProbabilityMeasure 𝒟], DPTheory.Paper06.popErr 𝒟 0 = 1
```

### `DPTheory.Paper06.measurable_outputPopErr` (`theorem`, L6924)

```lean
theorem DPTheory.Paper06.measurable_outputPopErr :
∀ {d : ℕ} (𝒟 : MeasureTheory.Measure (DPTheory.Paper06.LabeledEx d))
  [MeasureTheory.IsProbabilityMeasure 𝒟], Measurable (DPTheory.Paper06.outputPopErr 𝒟)
```

### `DPTheory.Paper06.measurableSet_outputPopErr_gt` (`theorem`, L6934)

```lean
theorem DPTheory.Paper06.measurableSet_outputPopErr_gt :
∀ {d n : ℕ} (𝒟 : MeasureTheory.Measure (DPTheory.Paper06.LabeledEx d))
  [MeasureTheory.IsProbabilityMeasure 𝒟] (α : ℝ),
  MeasurableSet {p | DPTheory.Paper06.outputPopErr 𝒟 p.2 > α}
```

### `DPTheory.Paper06.instIsProbabilityMeasureIidSample` (`theorem`, L6944)

```lean
theorem DPTheory.Paper06.instIsProbabilityMeasureIidSample :
∀ {d : ℕ} (𝒟 : MeasureTheory.Measure (DPTheory.Paper06.LabeledEx d))
  [MeasureTheory.IsProbabilityMeasure 𝒟] (n : ℕ),
  MeasureTheory.IsProbabilityMeasure (DPTheory.Paper06.iidSampleLaw 𝒟 n)
```

### `DPTheory.Paper06.instIsProbabilityMeasureAlg1PACJoint` (`theorem`, L6956)

```lean
theorem DPTheory.Paper06.instIsProbabilityMeasureAlg1PACJoint :
∀ {d n K R : ℕ} (𝒟 : MeasureTheory.Measure (DPTheory.Paper06.LabeledEx d))
  [MeasureTheory.IsProbabilityMeasure 𝒟] (sp : DPTheory.Paper06.Alg1PrivacySpec (d + 1) n K R)
  (α_emp τ_shift : ℝ),
  MeasureTheory.IsProbabilityMeasure (DPTheory.Paper06.alg1PACJointLaw 𝒟 sp α_emp τ_shift)
```

### `DPTheory.Paper06.gridRoundness_pos` (`theorem`, L6967)

```lean
theorem DPTheory.Paper06.gridRoundness_pos :
∀ {d : ℕ} {U : ℝ}, 1 ≤ U → 0 < DPTheory.Paper06.gridRoundness d U
```

### `DPTheory.Paper06.gridRoundness_lt_one` (`theorem`, L6972)

```lean
theorem DPTheory.Paper06.gridRoundness_lt_one :
∀ {d : ℕ}, 1 ≤ d → ∀ {U : ℝ}, 1 ≤ U → DPTheory.Paper06.gridRoundness d U < 1
```

### `DPTheory.Paper06.pac_union_bound_transfer` (`theorem`, L6984)

```lean
theorem DPTheory.Paper06.pac_union_bound_transfer :
∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure μ] {d n : ℕ} {α β : ℝ},
  0 < α →
    α < 1 / 2 →
      0 < β →
        β < 1 / 2 →
          ∀ (𝒟 : MeasureTheory.Measure (DPTheory.Paper06.LabeledEx d))
            [MeasureTheory.IsProbabilityMeasure 𝒟] (Z : Ω → Fin n → DPTheory.Paper06.LabeledEx d)
            (o : Ω → DPTheory.Paper06.Alg1Output (d + 1)),
            μ
                  {ω |
                    match o ω with
                    | Sum.inl PUnit.unit => True
                    | Sum.inr w =>
                      ¬(w ≠ 0 ∧
                          DPTheory.Paper06.empErr (DPTheory.Paper06.liftSample (Z ω)) w < α / 4)} ≤
                ENNReal.ofReal (β / 2) →
              μ
                    {ω |
                      ∃ w,
                        DPTheory.Paper06.empErr (DPTheory.Paper06.liftSample (Z ω)) w ≤ α / 4 ∧
                          DPTheory.Paper06.popErr 𝒟 w > α} ≤
                  ENNReal.ofReal (β / 2) →
                μ {ω | DPTheory.Paper06.outputPopErr 𝒟 (o ω) > α} ≤ ENNReal.ofReal β
```

### `DPTheory.Paper06.measurableEmbedding_sum_inl` (`theorem`, L7034)

```lean
theorem DPTheory.Paper06.measurableEmbedding_sum_inl :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace α] [inst_1 : MeasurableSpace β],
  MeasurableEmbedding Sum.inl
```

### `DPTheory.Paper06.measurableEmbedding_sum_inr` (`theorem`, L7042)

```lean
theorem DPTheory.Paper06.measurableEmbedding_sum_inr :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace α] [inst_1 : MeasurableSpace β],
  MeasurableEmbedding Sum.inr
```

### `DPTheory.Paper06.measurableSet_jointFailure` (`theorem`, L7050)

```lean
theorem DPTheory.Paper06.measurableSet_jointFailure :
∀ {d n : ℕ} (α : ℝ),
  MeasurableSet
    {p |
      match p.2 with
      | Sum.inl PUnit.unit => True
      | Sum.inr w => w = 0 ∨ α / 4 ≤ DPTheory.Paper06.empErr (DPTheory.Paper06.liftSample p.1) w}
```

### `DPTheory.Paper06.theorem2_part2_pac_halfspaces` (`theorem`, L7123)

```lean
theorem DPTheory.Paper06.theorem2_part2_pac_halfspaces :
∀ {d n : ℕ} (hd : 1 ≤ d) (hn : 0 < n) {U α β ε δ C_VC : ℝ} (hU : 1 ≤ U) (hα0 : 0 < α)
  (hα1 : α < 1 / 2),
  0 < β →
    β < 1 / 2 →
      ∀ (hε : 0 < ε),
        ε ≤ 1 →
          ∀ (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
            (𝒟 : MeasureTheory.Measure (DPTheory.Paper06.LabeledEx d))
            [MeasureTheory.IsProbabilityMeasure 𝒟] (wstar : Fin (d + 1) → ℝ),
            1 ≤ DPTheory.Paper06.l2Norm wstar →
              (∀ (j : Fin (d + 1)), |wstar j| ≤ (U * √↑(d + 1)) ^ (d + 1)) →
                𝒟
                      {ex |
                        (∀ (j : Fin d), |ex.1 j| ≤ U) ∧
                          1 ≤ DPTheory.Paper06.dot wstar (DPTheory.Paper06.liftLabeled ex)} =
                    1 →
                  DPTheory.Paper06.alg1SampleThreshold (d + 1) α β ε δ
                        (DPTheory.Paper06.gridRoundness d U) ≤
                      ↑n →
                    DPTheory.Paper06.vcSampleThreshold C_VC d α β ≤ ↑n →
                      (have sp := DPTheory.Paper06.alg1PrescribedSpec ⋯ hn hα0 hε hδ0 ⋯ ⋯ ⋯;
                        let R :=
                          DPTheory.Paper06.roundCount (d + 1) (DPTheory.Paper06.gridRoundness d U);
                        have α_emp := α / 4;
                        have τ_shift := 1 / (16 * ↑(d + 1));
                        have β₀ := β / (10 * ↑R);
                        have M₀ := √↑(d + 1) + √(2 * Real.log (1 / β₀));
                        have S₀ := ↑n * √(DPTheory.Paper06.rhoBudget ε δ) / √↑R;
                        ∀ (Z : Fin n → DPTheory.Paper06.LabeledEx d),
                          (∀ (i : Fin n),
                              (∀ (j : Fin d), |(Z i).1 j| ≤ U) ∧
                                1 ≤
                                  DPTheory.Paper06.dot wstar (DPTheory.Paper06.liftLabeled (Z i))) →
                            have S := DPTheory.Paper06.liftSample Z;
                            have μ := DPTheory.Paper06.alg1AdaptiveTranscript sp α_emp τ_shift R S;
                            (∀ (r : Fin R),
                                μ (DPTheory.Paper06.alg1EventE1 sp α_emp τ_shift β₀ S r)ᶜ ≤
                                  ENNReal.ofReal β₀) ∧
                              (∀ (r : Fin R),
                                  μ (DPTheory.Paper06.alg1EventE2 sp α_emp τ_shift S₀ M₀ S r)ᶜ ≤
                                    ENNReal.ofReal β₀) ∧
                                (∀ (r : Fin R),
                                    μ (DPTheory.Paper06.alg1EventE3 sp α_emp τ_shift S₀ M₀ S r)ᶜ ≤
                                      ENNReal.ofReal β₀) ∧
                                  (∀ (r : Fin R),
                                      μ (DPTheory.Paper06.alg1EventE4 sp α_emp τ_shift S₀ M₀ S r)ᶜ ≤
                                        ENNReal.ofReal β₀) ∧
                                    ∀ (r : Fin R),
                                      μ (DPTheory.Paper06.alg1EventE5 sp α_emp τ_shift S₀ M₀ S r)ᶜ ≤
                                        ENNReal.ofReal β₀) →
                        DPTheory.Paper06.HalfspaceRelativeVCBound C_VC →
                          have sp := DPTheory.Paper06.alg1PrescribedSpec ⋯ hn hα0 hε hδ0 ⋯ ⋯ ⋯;
                          have R :=
                            DPTheory.Paper06.roundCount (d + 1)
                              (DPTheory.Paper06.gridRoundness d U);
                          have α_emp := α / 4;
                          have τ_shift := 1 / (16 * ↑(d + 1));
                          DPTheory.ProbZCDP (DPTheory.Paper06.alg1AdaptiveOutput sp α_emp τ_shift R)
                              DPTheory.HammingAdj (DPTheory.Paper06.rhoBudget ε δ) ∧
                            DPTheory.ProbApproxDP
                                (DPTheory.Paper06.alg1AdaptiveOutput sp α_emp τ_shift R)
                                DPTheory.HammingAdj ε δ ∧
                              DPTheory.ProbZCDP
                                  (fun Z =>
                                    DPTheory.Paper06.alg1AdaptiveOutput sp α_emp τ_shift R
                                      (DPTheory.Paper06.liftSample Z))
                                  DPTheory.HammingAdj (DPTheory.Paper06.rhoBudget ε δ) ∧
                                DPTheory.ProbApproxDP
                                    (fun Z =>
                                      DPTheory.Paper06.alg1AdaptiveOutput sp α_emp τ_shift R
                                        (DPTheory.Paper06.liftSample Z))
                                    DPTheory.HammingAdj ε δ ∧
                                  (DPTheory.Paper06.alg1PACJointLaw 𝒟 sp α_emp τ_shift)
                                      {p | DPTheory.Paper06.outputPopErr 𝒟 p.2 > α} ≤
                                    ENNReal.ofReal β
```

### `DPTheory.Paper06.theorem2_part2_pac_boolean_cube` (`theorem`, L7306)

```lean
theorem DPTheory.Paper06.theorem2_part2_pac_boolean_cube :
∀ {d n : ℕ} (hd : 1 ≤ d) (hn : 0 < n) {α β ε δ C_VC : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2),
  0 < β →
    β < 1 / 2 →
      ∀ (hε : 0 < ε),
        ε ≤ 1 →
          ∀ (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
            (𝒟 : MeasureTheory.Measure (DPTheory.Paper06.LabeledEx d))
            [MeasureTheory.IsProbabilityMeasure 𝒟] (wstar : Fin (d + 1) → ℝ),
            1 ≤ DPTheory.Paper06.l2Norm wstar →
              (∀ (j : Fin (d + 1)), |wstar j| ≤ (1 * √↑(d + 1)) ^ (d + 1)) →
                𝒟
                      {ex |
                        (∀ (j : Fin d), |ex.1 j| ≤ 1) ∧
                          1 ≤ DPTheory.Paper06.dot wstar (DPTheory.Paper06.liftLabeled ex)} =
                    1 →
                  DPTheory.Paper06.alg1SampleThreshold (d + 1) α β ε δ
                        (DPTheory.Paper06.gridRoundness d 1) ≤
                      ↑n →
                    DPTheory.Paper06.vcSampleThreshold C_VC d α β ≤ ↑n →
                      (have sp := DPTheory.Paper06.alg1PrescribedSpec ⋯ hn hα0 hε hδ0 ⋯ ⋯ ⋯;
                        let R :=
                          DPTheory.Paper06.roundCount (d + 1) (DPTheory.Paper06.gridRoundness d 1);
                        have α_emp := α / 4;
                        have τ_shift := 1 / (16 * ↑(d + 1));
                        have β₀ := β / (10 * ↑R);
                        have M₀ := √↑(d + 1) + √(2 * Real.log (1 / β₀));
                        have S₀ := ↑n * √(DPTheory.Paper06.rhoBudget ε δ) / √↑R;
                        ∀ (Z : Fin n → DPTheory.Paper06.LabeledEx d),
                          (∀ (i : Fin n),
                              (∀ (j : Fin d), |(Z i).1 j| ≤ 1) ∧
                                1 ≤
                                  DPTheory.Paper06.dot wstar (DPTheory.Paper06.liftLabeled (Z i))) →
                            have S := DPTheory.Paper06.liftSample Z;
                            have μ := DPTheory.Paper06.alg1AdaptiveTranscript sp α_emp τ_shift R S;
                            (∀ (r : Fin R),
                                μ (DPTheory.Paper06.alg1EventE1 sp α_emp τ_shift β₀ S r)ᶜ ≤
                                  ENNReal.ofReal β₀) ∧
                              (∀ (r : Fin R),
                                  μ (DPTheory.Paper06.alg1EventE2 sp α_emp τ_shift S₀ M₀ S r)ᶜ ≤
                                    ENNReal.ofReal β₀) ∧
                                (∀ (r : Fin R),
                                    μ (DPTheory.Paper06.alg1EventE3 sp α_emp τ_shift S₀ M₀ S r)ᶜ ≤
                                      ENNReal.ofReal β₀) ∧
                                  (∀ (r : Fin R),
                                      μ (DPTheory.Paper06.alg1EventE4 sp α_emp τ_shift S₀ M₀ S r)ᶜ ≤
                                        ENNReal.ofReal β₀) ∧
                                    ∀ (r : Fin R),
                                      μ (DPTheory.Paper06.alg1EventE5 sp α_emp τ_shift S₀ M₀ S r)ᶜ ≤
                                        ENNReal.ofReal β₀) →
                        DPTheory.Paper06.HalfspaceRelativeVCBound C_VC →
                          have sp := DPTheory.Paper06.alg1PrescribedSpec ⋯ hn hα0 hε hδ0 ⋯ ⋯ ⋯;
                          have R :=
                            DPTheory.Paper06.roundCount (d + 1)
                              (DPTheory.Paper06.gridRoundness d 1);
                          have α_emp := α / 4;
                          have τ_shift := 1 / (16 * ↑(d + 1));
                          Real.log (1 / DPTheory.Paper06.gridRoundness d 1) =
                              (↑(d + 1) + 2) / 2 * Real.log ↑(d + 1) + Real.log 2 ∧
                            DPTheory.ProbZCDP
                                (DPTheory.Paper06.alg1AdaptiveOutput sp α_emp τ_shift R)
                                DPTheory.HammingAdj (DPTheory.Paper06.rhoBudget ε δ) ∧
                              DPTheory.ProbApproxDP
                                  (DPTheory.Paper06.alg1AdaptiveOutput sp α_emp τ_shift R)
                                  DPTheory.HammingAdj ε δ ∧
                                DPTheory.ProbZCDP
                                    (fun Z =>
                                      DPTheory.Paper06.alg1AdaptiveOutput sp α_emp τ_shift R
                                        (DPTheory.Paper06.liftSample Z))
                                    DPTheory.HammingAdj (DPTheory.Paper06.rhoBudget ε δ) ∧
                                  DPTheory.ProbApproxDP
                                      (fun Z =>
                                        DPTheory.Paper06.alg1AdaptiveOutput sp α_emp τ_shift R
                                          (DPTheory.Paper06.liftSample Z))
                                      DPTheory.HammingAdj ε δ ∧
                                    (DPTheory.Paper06.alg1PACJointLaw 𝒟 sp α_emp τ_shift)
                                        {p | DPTheory.Paper06.outputPopErr 𝒟 p.2 > α} ≤
                                      ENNReal.ofReal β
```

### `DPTheory.Paper06.theorem2_arithmetic_complexity` (`theorem`, L7367)

```lean
theorem DPTheory.Paper06.theorem2_arithmetic_complexity :
∀ {R K n D : ℕ}, D ≤ K → D ≤ n → R * (K * n * D + n * D ^ 2 + D ^ 3) ≤ 3 * R * K * n * D
```

### `DPTheory.Paper06.sq_le_two_pow_two_mul_sub_one` (`theorem`, L7385)

```lean
theorem DPTheory.Paper06.sq_le_two_pow_two_mul_sub_one :
∀ {D : ℕ}, 1 ≤ D → D ^ 2 ≤ 2 ^ (2 * D - 1)
```

### `DPTheory.Paper06.lemma4_part1_unconditional_conditioning` (`theorem`, L7401)

```lean
theorem DPTheory.Paper06.lemma4_part1_unconditional_conditioning :
∀ {D R : ℕ},
  2 ≤ D →
    1 ≤ R →
      have P := 8 * R + 20 * D;
      1 / 3 < 1 / √7 - 1 / 100 ∧
        1.01 / (1 / √7 - 1 / 100) < 3.03 ∧
          2 ^ (2 * R + 1) * ↑D * 2 ^ (-↑P) ≤ 2 ^ (-42) / ↑D ∧
            (1 + 2 ^ (-42)) / (1 - 2 ^ (-42)) < 1.0001 ∧
              ∀ (κ : ℕ → ℝ),
                κ 0 = 1 →
                  (∀ (r : ℕ), 0 ≤ κ r) →
                    (∀ (r : ℕ), κ (r + 1) ≤ 3.03 * 1.0001 * κ r) →
                      ∀ r ≤ R, κ r ≤ 3.2 ^ r ∧ 3.2 ^ r < 2 ^ (2 * R)
```

### `DPTheory.Paper06.lemma4_perturbed_bounds_and_halting_sandwich` (`theorem`, L7480)

```lean
theorem DPTheory.Paper06.lemma4_perturbed_bounds_and_halting_sandwich :
∀ {D n : ℕ},
  0 < n →
    ∀ {γ ε_a : ℝ},
      0 < γ →
        0 ≤ ε_a →
          ε_a ≤ γ / 32 →
            ∀ (a_ex a_hat : Fin n → Fin D → ℝ),
              (∀ (i : Fin n), DPTheory.Paper06.l2Norm (a_ex i) = 1) →
                (∀ (i : Fin n), DPTheory.Paper06.l2Norm (a_hat i) ≤ 1) →
                  (∀ (i : Fin n), DPTheory.Paper06.l2Norm (a_hat i - a_ex i) ≤ ε_a) →
                    ∀ (qbar : Fin n → ℝ),
                      (∀ (i : Fin n), 0 ≤ qbar i) →
                        0 < (∑ i, qbar i) / ↑n →
                          have Z := (∑ i, qbar i) / ↑n;
                          have p_hat := (1 / ↑n) • ∑ i, qbar i • a_hat i;
                          have M_hat :=
                            Matrix.of fun a b => (∑ i, qbar i * a_hat i a * a_hat i b) / (↑n * Z);
                          (∀ u ∈ DPTheory.Paper06.unitSphere D,
                              (∀ (i : Fin n), 0 < DPTheory.Paper06.dot u (a_ex i)) →
                                DPTheory.Paper06.dot u (M_hat.mulVec u) ≤
                                    DPTheory.Paper06.dot u p_hat / Z + 2 * ε_a ∧
                                  DPTheory.Paper06.dot u p_hat / Z + 2 * ε_a ≤
                                    DPTheory.Paper06.l2Norm p_hat / Z + 2 * ε_a) ∧
                            1 - 2 * ε_a ≤ M_hat.trace ∧
                              ∀ u ∈ DPTheory.Paper06.unitBall D,
                                DPTheory.Paper06.empErr a_ex u ≤
                                  16 / 15 * DPTheory.Paper06.empH γ a_hat u
```

### `DPTheory.Paper06.lemma4_fp_volume_growth_factor` (`theorem`, L7691)

```lean
theorem DPTheory.Paper06.lemma4_fp_volume_growth_factor :
∀ {D : ℕ},
  2 ≤ D →
    ∀ {δ_eig : ℝ},
      0 ≤ δ_eig →
        δ_eig ≤ 1 / (1000 * ↑D) →
          1.9970 < √(4 - 3 / (128 * ↑D)) ∧
            (1 + 99 / (128 * ↑D)) ^ (↑D / 2) ≤ Real.exp (99 / 256) ∧
              Real.exp (99 / 256) < 1.47216 ∧
                1.3565 < 1.9970 / 1.47216 ∧
                  (0.9970 < Real.exp (-3e-3) ∧ Real.exp (-3e-3) ≤ ((1 - δ_eig) / (1 + δ_eig)) ^ D) ∧
                    1.35 < 1.352 ∧ 1.352 < 1.3565 * 0.9970 * (1 - 3 * 2 ^ (-42))
```

### `DPTheory.Paper06.opNormLe_abs_det_le` (`theorem`, L7805)

```lean
theorem DPTheory.Paper06.opNormLe_abs_det_le :
∀ {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ} {c : ℝ},
  0 ≤ c → DPTheory.Paper06.OpNormLe A c → |A.det| ≤ c ^ D
```

### `DPTheory.Paper06.SingValBounds.abs_det_ge_and_isUnit` (`theorem`, L7855)

```lean
theorem DPTheory.Paper06.SingValBounds.abs_det_ge_and_isUnit :
∀ {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ} {smin smax : ℝ},
  DPTheory.Paper06.SingValBounds A smin smax → smin ^ D ≤ |A.det| ∧ IsUnit A.det
```

### `DPTheory.Paper06.SingValBounds.mul` (`theorem`, L7909)

```lean
theorem DPTheory.Paper06.SingValBounds.mul :
∀ {D : ℕ} {A B : Matrix (Fin D) (Fin D) ℝ} {a1 a2 b1 b2 : ℝ},
  DPTheory.Paper06.SingValBounds A a1 a2 →
    DPTheory.Paper06.SingValBounds B b1 b2 →
      DPTheory.Paper06.SingValBounds (A * B) (a1 * b1) (a2 * b2)
```

### `DPTheory.Paper06.SingValBounds.smul_pos` (`theorem`, L7921)

```lean
theorem DPTheory.Paper06.SingValBounds.smul_pos :
∀ {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ} {a1 a2 c : ℝ},
  0 < c →
    DPTheory.Paper06.SingValBounds A a1 a2 →
      DPTheory.Paper06.SingValBounds (c • A) (c * a1) (c * a2)
```

### `DPTheory.Paper06.SingValBounds.inv_opNormLe` (`theorem`, L7932)

```lean
theorem DPTheory.Paper06.SingValBounds.inv_opNormLe :
∀ {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ} {smin smax : ℝ},
  DPTheory.Paper06.SingValBounds A smin smax → DPTheory.Paper06.OpNormLe A⁻¹ (1 / smin)
```

### `DPTheory.Paper06.SingValBounds.entry_le_smax` (`theorem`, L7944)

```lean
theorem DPTheory.Paper06.SingValBounds.entry_le_smax :
∀ {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ} {smin smax : ℝ},
  DPTheory.Paper06.SingValBounds A smin smax → ∀ (i j : Fin D), |A i j| ≤ smax
```

### `DPTheory.Paper06.SingValBounds.of_perturbation` (`theorem`, L7971)

```lean
theorem DPTheory.Paper06.SingValBounds.of_perturbation :
∀ {D : ℕ} {A E : Matrix (Fin D) (Fin D) ℝ} {smin smax δ : ℝ},
  DPTheory.Paper06.SingValBounds A smin smax →
    0 ≤ δ →
      δ < smin →
        DPTheory.Paper06.OpNormLe E δ → DPTheory.Paper06.SingValBounds (A + E) (smin - δ) (smax + δ)
```

### `DPTheory.Paper06.SingValBounds.of_orthogonal_diag` (`theorem`, L7992)

```lean
theorem DPTheory.Paper06.SingValBounds.of_orthogonal_diag :
∀ {D : ℕ} {Q : Matrix (Fin D) (Fin D) ℝ},
  Q.transpose * Q = 1 →
    ∀ {d : Fin D → ℝ} {a b : ℝ},
      0 < a →
        a ≤ b →
          (∀ (i : Fin D), a ≤ d i ∧ d i ≤ b) →
            DPTheory.Paper06.SingValBounds (Q * Matrix.diagonal d * Q.transpose) a b
```

### `DPTheory.Paper06.perturbation_id_singVal_and_det` (`theorem`, L8034)

```lean
theorem DPTheory.Paper06.perturbation_id_singVal_and_det :
∀ {D : ℕ} {Δ : Matrix (Fin D) (Fin D) ℝ} {δ : ℝ},
  0 ≤ δ →
    δ < 1 →
      DPTheory.Paper06.OpNormLe Δ δ →
        DPTheory.Paper06.SingValBounds (1 + Δ) (1 - δ) (1 + δ) ∧
          IsUnit (1 + Δ).det ∧
            DPTheory.Paper06.OpNormLe (1 + Δ)⁻¹ (1 / (1 - δ)) ∧ (1 + δ)⁻¹ ^ D ≤ |(1 + Δ)⁻¹.det|
```

### `DPTheory.Paper06.cone_volume_transport_linear` (`theorem`, L8058)

```lean
theorem DPTheory.Paper06.cone_volume_transport_linear :
∀ {D : ℕ} (T : Matrix (Fin D) (Fin D) ℝ) {c : ℝ},
  0 < c →
    ∀ (K₁ K₂ : Set (Fin D → ℝ)),
      (∀ u ∈ K₁, T.mulVec u ∈ K₂) →
        (∀ (t : ℝ), 0 < t → ∀ u ∈ K₁, t • u ∈ K₁) →
          (∀ (t : ℝ), 0 < t → ∀ v ∈ K₂, t • v ∈ K₂) →
            (∀ u ∈ K₁ ∩ DPTheory.Paper06.unitSphere D, DPTheory.Paper06.l2Norm (T.mulVec u) ≤ c) →
              ENNReal.ofReal (|T.det| / c ^ D) *
                  MeasureTheory.volume
                    (DPTheory.Paper06.toEuclid '' (K₁ ∩ DPTheory.Paper06.unitBall D)) ≤
                MeasureTheory.volume
                  (DPTheory.Paper06.toEuclid '' (K₂ ∩ DPTheory.Paper06.unitBall D))
```

### `DPTheory.Paper06.lemma4_part1_matrix_conditioning` (`theorem`, L8137)

```lean
theorem DPTheory.Paper06.lemma4_part1_matrix_conditioning :
∀ {D R : ℕ},
  2 ≤ D →
    1 ≤ R →
      ∀ (B : Fin (R + 1) → Matrix (Fin D) (Fin D) ℝ),
        B 0 = 1 →
          ∀ (L_hat_inv : Fin R → Matrix (Fin D) (Fin D) ℝ),
            (∀ (r : Fin R),
                L_hat_inv r = 1 ∨
                  ∃ Q d,
                    Q.transpose * Q = 1 ∧
                      (∀ (i : Fin D), 1 / √7 ≤ d i ∧ d i ≤ 1) ∧
                        DPTheory.Paper06.OpNormLe
                          (L_hat_inv r - Q * Matrix.diagonal d * Q.transpose) (1 / 100)) →
              ∀ (s : Fin R → ℤ),
                (∀ (r : Fin R), ∃ i j, 1 / 2 ≤ |(2 ^ s r • (B r.castSucc * L_hat_inv r)) i j|) →
                  ∀ (E_rnd : Fin R → Matrix (Fin D) (Fin D) ℝ),
                    (∀ (r : Fin R), B r.succ = 2 ^ s r • (B r.castSucc * L_hat_inv r) + E_rnd r) →
                      (∀ (r : Fin R),
                          DPTheory.Paper06.OpNormLe (E_rnd r) (↑D * 2 ^ (-↑(8 * R + 20 * D)))) →
                        have M := fun r => 2 ^ s r • (B r.castSucc * L_hat_inv r);
                        (∀ (r : Fin R), DPTheory.Paper06.SingValBounds (L_hat_inv r) (1 / 3) 1.01) ∧
                          (∀ (r : Fin (R + 1)),
                              ∃ smin smax,
                                DPTheory.Paper06.SingValBounds (B r) smin smax ∧
                                  smax / smin ≤ 3.2 ^ ↑r ∧ 3.2 ^ ↑r < 2 ^ (2 * R)) ∧
                            ∀ (r : Fin R),
                              IsUnit (M r).det ∧
                                B r.succ = M r * (1 + (M r)⁻¹ * E_rnd r) ∧
                                  DPTheory.Paper06.OpNormLe ((M r)⁻¹ * E_rnd r) (2 ^ (-42) / ↑D)
```

### `DPTheory.Paper06.lemma4_part2_halting_returned_output` (`theorem`, L8370)

```lean
theorem DPTheory.Paper06.lemma4_part2_halting_returned_output :
∀ {D n : ℕ},
  0 < n →
    ∀ {γ ε_a α_emp : ℝ},
      0 < γ →
        0 ≤ ε_a →
          ε_a ≤ γ / 32 →
            0 < α_emp →
              α_emp < 1 / 2 →
                ∀ (S : Fin n → Fin D → ℝ),
                  (∀ (i : Fin n), S i ≠ 0) →
                    ∀ (B_r : Matrix (Fin D) (Fin D) ℝ),
                      IsUnit B_r.det →
                        ∀ (a_hat : Fin n → Fin D → ℝ),
                          (∀ (i : Fin n), DPTheory.Paper06.l2Norm (a_hat i) ≤ 1) →
                            (∀ (i : Fin n),
                                DPTheory.Paper06.l2Norm
                                    (a_hat i - DPTheory.Paper06.precondDataset B_r S i) ≤
                                  ε_a) →
                              ∀ u_bar ∈ DPTheory.Paper06.unitBall D,
                                ∀ (H_tilde : ℝ),
                                  |H_tilde - DPTheory.Paper06.empH γ a_hat u_bar| ≤ α_emp / 8 →
                                    H_tilde ≤ 3 / 4 * α_emp →
                                      u_bar ≠ 0 ∧
                                        B_r.mulVec u_bar ≠ 0 ∧
                                          DPTheory.Paper06.empErr S (B_r.mulVec u_bar) ≤
                                              14 / 15 * α_emp ∧
                                            DPTheory.Paper06.empErr S (B_r.mulVec u_bar) < α_emp
```

### `DPTheory.Paper06.lemma4_part3_perturbed_cone_volume_growth` (`theorem`, L8452)

```lean
theorem DPTheory.Paper06.lemma4_part3_perturbed_cone_volume_growth :
∀ {D n : ℕ},
  2 ≤ D →
    0 < n →
      ∀ {γ ε_a δ_eig δ_rnd : ℝ},
        0 < γ →
          γ = 1 / (8 * ↑D) →
            0 ≤ ε_a →
              ε_a ≤ 1 / (256 * ↑D) →
                0 ≤ δ_eig →
                  δ_eig ≤ 1 / (1000 * ↑D) →
                    0 ≤ δ_rnd →
                      δ_rnd ≤ 2 ^ (-42) / ↑D →
                        ∀ (S : Fin n → Fin D → ℝ),
                          (∀ (i : Fin n), S i ≠ 0) →
                            ∀ (B_r : Matrix (Fin D) (Fin D) ℝ),
                              IsUnit B_r.det →
                                ∀ (a_hat : Fin n → Fin D → ℝ),
                                  (∀ (i : Fin n), DPTheory.Paper06.l2Norm (a_hat i) ≤ 1) →
                                    (∀ (i : Fin n),
                                        DPTheory.Paper06.l2Norm
                                            (a_hat i - DPTheory.Paper06.precondDataset B_r S i) ≤
                                          ε_a) →
                                      ∀ (qbar : Fin n → ℝ),
                                        (∀ (i : Fin n), 0 ≤ qbar i) →
                                          0 < (∑ i, qbar i) / ↑n →
                                            DPTheory.Paper06.l2Norm
                                                    ((1 / ↑n) • ∑ i, qbar i • a_hat i) /
                                                  ((∑ i, qbar i) / ↑n) <
                                                γ →
                                              ∀ (H_hat : Matrix (Fin D) (Fin D) ℝ)
                                                (hH_herm : H_hat.IsHermitian),
                                                DPTheory.Paper06.MatLe
                                                    (Matrix.of fun a b =>
                                                      (∑ i, qbar i * a_hat i a * a_hat i b) /
                                                        (↑n * ((∑ i, qbar i) / ↑n)))
                                                    H_hat →
                                                  DPTheory.Paper06.MatLe H_hat
                                                      ((Matrix.of fun a b =>
                                                          (∑ i, qbar i * a_hat i a * a_hat i b) /
                                                            (↑n * ((∑ i, qbar i) / ↑n))) +
                                                        (2 * (1 / (16 * ↑D))) • 1) →
                                                    ∀ (Δ_eig Δ_r : Matrix (Fin D) (Fin D) ℝ),
                                                      DPTheory.Paper06.OpNormLe Δ_eig δ_eig →
                                                        DPTheory.Paper06.OpNormLe Δ_r δ_rnd →
                                                          ∀ (s_r : ℤ),
                                                            have L_r :=
                                                              DPTheory.Paper06.specMap hH_herm
                                                                fun t =>
                                                                √(1 +
                                                                    3 *
                                                                      DPTheory.Paper06.clip 0 2 t);
                                                            have L_inv :=
                                                              DPTheory.Paper06.specMap hH_herm
                                                                fun t =>
                                                                (√(1 +
                                                                      3 *
                                                                        DPTheory.Paper06.clip 0 2
                                                                          t))⁻¹;
                                                            have L_hat_inv := L_inv * (1 + Δ_eig);
                                                            have B_next :=
                                                              2 ^ s_r • (B_r * L_hat_inv) *
                                                                (1 + Δ_r);
                                                            have K_r :=
                                                              {u |
                                                                B_r.mulVec u ∈
                                                                  DPTheory.Paper06.feasibleCone S};
                                                            have K_next :=
                                                              {u |
                                                                B_next.mulVec u ∈
                                                                  DPTheory.Paper06.feasibleCone S};
                                                            1.9970 < L_r.det ∧
                                                              (∀
                                                                  u ∈
                                                                    K_r ∩
                                                                      DPTheory.Paper06.unitSphere D,
                                                                  DPTheory.Paper06.normSq
                                                                      (L_r.mulVec u) <
                                                                    1 + 99 / (128 * ↑D)) ∧
                                                                ENNReal.ofReal 1.352 *
                                                                      MeasureTheory.volume
                                                                        (DPTheory.Paper06.toEuclid ''
                                                                          (K_r ∩
                                                                            DPTheory.Paper06.unitBall
                                                                              D)) ≤
                                                                    MeasureTheory.volume
                                                                      (DPTheory.Paper06.toEuclid ''
                                                                        (K_next ∩
                                                                          DPTheory.Paper06.unitBall
                                                                            D)) ∧
                                                                  ENNReal.ofReal 1.35 *
                                                                      MeasureTheory.volume
                                                                        (DPTheory.Paper06.toEuclid ''
                                                                          (K_r ∩
                                                                            DPTheory.Paper06.unitBall
                                                                              D)) ≤
                                                                    MeasureTheory.volume
                                                                      (DPTheory.Paper06.toEuclid ''
                                                                        (K_next ∩
                                                                          DPTheory.Paper06.unitBall
                                                                            D))
```

### `DPTheory.Paper06.remark2_quarter_net_eigen_bound` (`theorem`, L8905)

```lean
theorem DPTheory.Paper06.remark2_quarter_net_eigen_bound :
∀ {D : ℕ} {E : Matrix (Fin D) (Fin D) ℝ},
  E.IsHermitian →
    ∀ {u v : Fin D → ℝ},
      u ∈ DPTheory.Paper06.unitSphere D →
        v ∈ DPTheory.Paper06.unitSphere D →
          ∀ {lam : ℝ},
            E.mulVec u = lam • u →
              DPTheory.Paper06.OpNormLe E |lam| →
                DPTheory.Paper06.l2Norm (v - u) ≤ 1 / 4 →
                  have c := DPTheory.Paper06.dot v u;
                  have w := v - c • u;
                  DPTheory.Paper06.dot w u = 0 ∧
                    DPTheory.Paper06.normSq w ≤ 1 / 16 ∧
                      15 / 16 ≤ c ^ 2 ∧
                        DPTheory.Paper06.dot u (E.mulVec w) = 0 ∧
                          7 / 8 * |lam| ≤ |DPTheory.Paper06.dot v (E.mulVec v)|
```

### `DPTheory.Paper06.remark2_quarter_net_constant` (`theorem`, L8971)

```lean
theorem DPTheory.Paper06.remark2_quarter_net_constant :
8 / 7 * √(2 * Real.log 9 + Real.log 2) < 2.58
```

### `DPTheory.Paper06.halfspaceRelativeVCBound_const_gt` (`theorem`, L9088)

```lean
theorem DPTheory.Paper06.halfspaceRelativeVCBound_const_gt :
∀ {C_VC : ℝ}, DPTheory.Paper06.HalfspaceRelativeVCBound C_VC → 1 / (12 * Real.log 4) < C_VC
```

### `DPTheory.Paper06.symRescalingMat_diagonal` (`theorem`, L9216)

```lean
theorem DPTheory.Paper06.symRescalingMat_diagonal :
∀ {D : ℕ} (d : Fin D → ℝ),
  DPTheory.Paper06.symRescalingMat (Matrix.diagonal d) =
    Matrix.diagonal fun i => DPTheory.Paper06.rescalingFn (d i)
```

## 3. Compiled Non-Vacuity Witnesses (5)

### `DPTheory.Paper06.witness_theorem1_alg1_concrete` (`theorem`, L9251)

```lean
theorem DPTheory.Paper06.witness_theorem1_alg1_concrete :
have sp :=
  { γ := 1 / 16, ρ_round := DPTheory.Paper06.rhoBudget 1 (1 / 4) / 2,
    hn := DPTheory.Paper06.witness_theorem1_alg1_concrete._proof_1,
    hK := DPTheory.Paper06.witness_theorem1_alg1_concrete._proof_2,
    hR := DPTheory.Paper06.witness_theorem1_alg1_concrete._proof_2, hρ_pos := ⋯ };
DPTheory.ProbZCDP (DPTheory.Paper06.alg1AdaptiveTranscript sp (1 / 16) (1 / 32) 2)
    DPTheory.HammingAdj (DPTheory.Paper06.rhoBudget 1 (1 / 4)) ∧
  DPTheory.ProbZCDP (DPTheory.Paper06.alg1AdaptiveOutput sp (1 / 16) (1 / 32) 2) DPTheory.HammingAdj
      (DPTheory.Paper06.rhoBudget 1 (1 / 4)) ∧
    DPTheory.ProbApproxDP (DPTheory.Paper06.alg1AdaptiveOutput sp (1 / 16) (1 / 32) 2)
      DPTheory.HammingAdj 1 (1 / 4)
```

### `DPTheory.Paper06.witness_adaptive_basis_feedback_2round` (`theorem`, L9274)

```lean
theorem DPTheory.Paper06.witness_adaptive_basis_feedback_2round :
have S := fun x => ![1, 1];
have t₁ := (((fun x => 0, 1), 1), DPTheory.Paper06.flattenMat 0);
have t₂ := (((fun x => 0, 1), 1), DPTheory.Paper06.flattenMat (Matrix.diagonal ![1, 0]));
have B₁ := DPTheory.Paper06.alg1Basis (1 / 16) (1 / 16) (1 / 32) 1 fun x => t₁;
have B₂ := DPTheory.Paper06.alg1Basis (1 / 16) (1 / 16) (1 / 32) 1 fun x => t₂;
B₁ ≠ B₂ ∧
  DPTheory.Paper06.gradEmpPsi (1 / 16) (DPTheory.Paper06.precondDataset B₁ S) 0 ≠
    DPTheory.Paper06.gradEmpPsi (1 / 16) (DPTheory.Paper06.precondDataset B₂ S) 0
```

### `DPTheory.Paper06.witness_unconditional_rescaling_adversarial` (`theorem`, L9375)

```lean
theorem DPTheory.Paper06.witness_unconditional_rescaling_adversarial :
have H := Matrix.diagonal ![-100, 1000];
∃ (hH : H.IsHermitian),
  have L := DPTheory.Paper06.specMap hH fun t => √(1 + 3 * DPTheory.Paper06.clip 0 2 t);
  have Linv := DPTheory.Paper06.specMap hH fun t => (√(1 + 3 * DPTheory.Paper06.clip 0 2 t))⁻¹;
  L * Linv = 1 ∧
    Linv * L = 1 ∧
      1 ≤ L.det ∧
        ∀ (v : Fin 2 → ℝ),
          1 / 7 * DPTheory.Paper06.normSq v ≤ DPTheory.Paper06.normSq (Linv.mulVec v) ∧
            DPTheory.Paper06.normSq (Linv.mulVec v) ≤ DPTheory.Paper06.normSq v
```

### `DPTheory.Paper06.witness_lemma1_bool_d2` (`theorem`, L9398)

```lean
theorem DPTheory.Paper06.witness_lemma1_bool_d2 :
have S := fun x => ![1, 1];
have wstar := ![1, 1];
have ρ₀ := 1 / (2 * 1 * √2 * DPTheory.Paper06.l2Norm wstar);
have what := ((1 - ρ₀) / DPTheory.Paper06.l2Norm wstar) • wstar;
0 < ρ₀ ∧
  ρ₀ < 1 / 2 ∧
    ∀ (w : Fin 2 → ℝ),
      DPTheory.Paper06.l2Norm (w - what) ≤ ρ₀ →
        w ∈ DPTheory.Paper06.feasibleCone S ∧ DPTheory.Paper06.l2Norm w ≤ 1
```

### `DPTheory.Paper06.witness_lemma2_primal_dual_concrete` (`theorem`, L9421)

```lean
theorem DPTheory.Paper06.witness_lemma2_primal_dual_concrete :
∃ tr,
  tr.γ * DPTheory.Paper06.empDualMass tr.γ tr.x tr.S_tilde -
      DPTheory.Paper06.l2Norm (DPTheory.Paper06.empDualVec tr.γ tr.x tr.S_tilde) ≥
    DPTheory.Paper06.empPsi tr.γ tr.S_tilde (tr.y (Fin.last 1)) - DPTheory.Paper06.rAGD tr
```

## 4. Negative-Control / Anti-Gaming Theorems (5)

### `DPTheory.Paper06.zero_measure_not_probZCDP` (`theorem`, L9015)

```lean
theorem DPTheory.Paper06.zero_measure_not_probZCDP :
∀ (ρ : ℝ), ¬DPTheory.ProbZCDP (fun x => 0) (fun x y => x ≠ y) ρ
```

### `DPTheory.Paper06.zero_measure_not_probApproxDP` (`theorem`, L9024)

```lean
theorem DPTheory.Paper06.zero_measure_not_probApproxDP :
∀ (ε δ : ℝ), ¬DPTheory.ProbApproxDP (fun x => 0) (fun x y => x ≠ y) ε δ
```

### `DPTheory.Paper06.deterministic_nonconstant_not_probZCDP` (`theorem`, L9032)

```lean
theorem DPTheory.Paper06.deterministic_nonconstant_not_probZCDP :
∀ (ρ : ℝ), ¬DPTheory.ProbZCDP (fun x => MeasureTheory.Measure.dirac x) (fun x y => x ≠ y) ρ
```

### `DPTheory.Paper06.zero_measure_not_probMeasure` (`theorem`, L9046)

```lean
theorem DPTheory.Paper06.zero_measure_not_probMeasure :
¬MeasureTheory.IsProbabilityMeasure 0
```

### `DPTheory.Paper06.never_halting_fails_prob_utility` (`theorem`, L9053)

```lean
theorem DPTheory.Paper06.never_halting_fails_prob_utility :
∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure μ] {d D n : ℕ} {α β : ℝ},
  0 < α →
    α < 1 / 2 →
      0 < β →
        β < 1 / 2 →
          ∀ (S : Fin n → Fin D → ℝ) (𝒟 : MeasureTheory.Measure (DPTheory.Paper06.LabeledEx d))
            [MeasureTheory.IsProbabilityMeasure 𝒟],
            ¬μ ((fun x => Sum.inl ()) ⁻¹' DPTheory.Paper06.alg1FailureSet S α) ≤
                  ENNReal.ofReal (β / 2) ∧
              ¬μ ((fun x => Sum.inr 0) ⁻¹' DPTheory.Paper06.alg1FailureSet S α) ≤
                    ENNReal.ofReal (β / 2) ∧
                ¬μ {_ω | DPTheory.Paper06.outputPopErr 𝒟 (Sum.inl ()) > α} ≤ ENNReal.ofReal β
```

## 5. Index of Remaining Public Declarations (1)

| Line | Kind | Declaration |
|---:|---|---|
| L98 | `def` | `DPTheory.Paper06.frobNorm` |
