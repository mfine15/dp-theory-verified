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
| Headline Transitive Local Defs Included | 96 / 96 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 5 |
| Negative-Control / Anti-Gaming Theorems | 5 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (100)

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

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (20)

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

## 5. Index of Remaining Public Declarations (261)

| Line | Kind | Declaration |
|---:|---|---|
| L94 | `def` | `DPTheory.Paper06.frobNormSq` |
| L98 | `def` | `DPTheory.Paper06.frobNorm` |
| L114 | `theorem` | `DPTheory.Paper06.clip_ge_left` |
| L117 | `theorem` | `DPTheory.Paper06.clip_le_right` |
| L120 | `theorem` | `DPTheory.Paper06.clip_eq_self` |
| L124 | `theorem` | `DPTheory.Paper06.clip_eq_left` |
| L128 | `theorem` | `DPTheory.Paper06.clip_eq_right` |
| L132 | `theorem` | `DPTheory.Paper06.dot_comm` |
| L136 | `theorem` | `DPTheory.Paper06.dot_self` |
| L140 | `theorem` | `DPTheory.Paper06.normSq_nonneg` |
| L143 | `theorem` | `DPTheory.Paper06.l2Norm_nonneg` |
| L146 | `theorem` | `DPTheory.Paper06.l2Norm_sq` |
| L149 | `theorem` | `DPTheory.Paper06.l2Norm_eq_zero_iff` |
| L162 | `theorem` | `DPTheory.Paper06.normSq_eq_zero_iff` |
| L167 | `theorem` | `DPTheory.Paper06.dot_zero_left` |
| L170 | `theorem` | `DPTheory.Paper06.dot_zero_right` |
| L173 | `theorem` | `DPTheory.Paper06.dot_neg_left` |
| L176 | `theorem` | `DPTheory.Paper06.dot_neg_right` |
| L179 | `theorem` | `DPTheory.Paper06.dot_smul_left` |
| L184 | `theorem` | `DPTheory.Paper06.dot_smul_right` |
| L187 | `theorem` | `DPTheory.Paper06.dot_add_left` |
| L192 | `theorem` | `DPTheory.Paper06.dot_add_right` |
| L195 | `theorem` | `DPTheory.Paper06.dot_sub_left` |
| L200 | `theorem` | `DPTheory.Paper06.dot_sub_right` |
| L203 | `theorem` | `DPTheory.Paper06.dot_sum_left` |
| L211 | `theorem` | `DPTheory.Paper06.dot_sum_right` |
| L216 | `theorem` | `DPTheory.Paper06.normSq_smul` |
| L221 | `theorem` | `DPTheory.Paper06.l2Norm_smul` |
| L225 | `theorem` | `DPTheory.Paper06.normSq_neg` |
| L229 | `theorem` | `DPTheory.Paper06.l2Norm_neg` |
| L233 | `theorem` | `DPTheory.Paper06.normSq_add` |
| L239 | `theorem` | `DPTheory.Paper06.normSq_sub` |
| L245 | `theorem` | `DPTheory.Paper06.dot_sq_le_normSq_mul` |
| L251 | `theorem` | `DPTheory.Paper06.abs_dot_le_l2Norm_mul` |
| L259 | `theorem` | `DPTheory.Paper06.dot_le_l2Norm_mul` |
| L263 | `theorem` | `DPTheory.Paper06.l2Norm_add_le` |
| L272 | `theorem` | `DPTheory.Paper06.l2Norm_sub_le` |
| L277 | `theorem` | `DPTheory.Paper06.l2Norm_sum_le` |
| L290 | `theorem` | `DPTheory.Paper06.projBall_mem` |
| L297 | `theorem` | `DPTheory.Paper06.projBall_optimality` |
| L320 | `theorem` | `DPTheory.Paper06.projBall_prox_max` |
| L352 | `theorem` | `DPTheory.Paper06.l2Norm_normalizeVec_le_one` |
| L360 | `theorem` | `DPTheory.Paper06.l2Norm_normalizeVec_eq_one` |
| L384 | `theorem` | `DPTheory.Paper06.qGamma_nonneg` |
| L387 | `theorem` | `DPTheory.Paper06.qGamma_le_one` |
| L390 | `theorem` | `DPTheory.Paper06.qGamma_of_nonpos` |
| L396 | `theorem` | `DPTheory.Paper06.qGamma_of_mem` |
| L403 | `theorem` | `DPTheory.Paper06.qGamma_of_ge` |
| L407 | `theorem` | `DPTheory.Paper06.hGamma_nonneg` |
| L409 | `theorem` | `DPTheory.Paper06.hGamma_le_one` |
| L413 | `theorem` | `DPTheory.Paper06.hGamma_of_nonpos` |
| L416 | `theorem` | `DPTheory.Paper06.hGamma_of_mem` |
| L420 | `theorem` | `DPTheory.Paper06.hGamma_of_ge` |
| L423 | `theorem` | `DPTheory.Paper06.psiGamma_nonneg` |
| L430 | `theorem` | `DPTheory.Paper06.hGamma_eq_min` |
| L459 | `theorem` | `DPTheory.Paper06.pd_pointwise_identity` |
| L477 | `theorem` | `DPTheory.Paper06.pd_pointwise_ge` |
| L484 | `theorem` | `DPTheory.Paper06.halting_sandwich_pointwise` |
| L495 | `theorem` | `DPTheory.Paper06.psiGamma_convex_and_smooth` |
| L607 | `theorem` | `DPTheory.Paper06.psiGamma_lipschitz` |
| L629 | `theorem` | `DPTheory.Paper06.qGamma_lipschitz` |
| L678 | `theorem` | `DPTheory.Paper06.halting_sandwich` |
| L691 | `theorem` | `DPTheory.Paper06.empH_zero` |
| L701 | `theorem` | `DPTheory.Paper06.empPsi_convex_and_smooth` |
| L760 | `theorem` | `DPTheory.Paper06.norm_toEuclid` |
| L766 | `theorem` | `DPTheory.Paper06.dist_toEuclid` |
| L771 | `theorem` | `DPTheory.Paper06.lemma1_roundness_ball_inscribed` |
| L841 | `theorem` | `DPTheory.Paper06.lemma1_roundness_volume_ratio` |
| L871 | `theorem` | `DPTheory.Paper06.lemma1_roundness_bool_log` |
| L887 | `theorem` | `DPTheory.Paper06.lemma1_hadamard_norm_to_roundness` |
| L932 | `theorem` | `DPTheory.Paper06.renyiDiv_extract_moment` |
| L961 | `theorem` | `DPTheory.Paper06.renyiDiv_le_of_moment` |
| L984 | `theorem` | `DPTheory.Paper06.renyiDiv_map_equiv` |
| L1050 | `theorem` | `DPTheory.Paper06.renyiDiv_compProd_of_density` |
| L1117 | `theorem` | `DPTheory.Paper06.renyiDiv_prod_le_add` |
| L1133 | `theorem` | `DPTheory.Paper06.renyiDiv_pi_le_sum` |
| L1163 | `theorem` | `DPTheory.Paper06.probZCDP_toProbApproxDP` |
| L1264 | `theorem` | `DPTheory.Paper06.rhoBudget_props` |
| L1305 | `theorem` | `DPTheory.Paper06.rhoBudget_ge_standard` |
| L1327 | `theorem` | `DPTheory.Paper06.probZCDP_toProbApproxDP_calibrated` |
| L1337 | `theorem` | `DPTheory.Paper06.renyiDiv_map_le` |
| L1515 | `theorem` | `DPTheory.Paper06.probZCDP_postprocess_map` |
| L1530 | `theorem` | `DPTheory.Paper06.probApproxDP_postprocess_map` |
| L1542 | `def` | `DPTheory.Paper06.gaussianVecPDF` |
| L1546 | `def` | `DPTheory.Paper06.gaussianVecRatio` |
| L1550 | `theorem` | `DPTheory.Paper06.measurable_gaussianPDF_comp` |
| L1559 | `theorem` | `DPTheory.Paper06.measurable_gaussianPDF_uncurry` |
| L1565 | `theorem` | `DPTheory.Paper06.measurable_gaussianReal_comp` |
| L1591 | `theorem` | `DPTheory.Paper06.instIsMarkovKernelGaussianReal` |
| L1596 | `theorem` | `DPTheory.Paper06.lintegral_gaussianPDF_ratio_rpow` |
| L1645 | `theorem` | `DPTheory.Paper06.gaussianReal_eq_withDensity_ratio` |
| L1663 | `theorem` | `DPTheory.Paper06.instIsProbabilityMeasureGaussianVecMeasure` |
| L1667 | `theorem` | `DPTheory.Paper06.gaussianVecMeasure_eq_withDensity_volume` |
| L1740 | `theorem` | `DPTheory.Paper06.measurable_gaussianVecMeasure_comp` |
| L1776 | `theorem` | `DPTheory.Paper06.instIsMarkovKernelGaussianVec` |
| L1781 | `theorem` | `DPTheory.Paper06.gaussianVecMeasure_eq_withDensity_ratio` |
| L1806 | `theorem` | `DPTheory.Paper06.lintegral_gaussianVecRatio_rpow` |
| L1950 | `theorem` | `DPTheory.Paper06.probZCDP_map_equiv` |
| L2011 | `theorem` | `DPTheory.Paper06.precondDataset_norm_le_one` |
| L2016 | `theorem` | `DPTheory.Paper06.hammingAdj_exists_diff` |
| L2038 | `theorem` | `DPTheory.Paper06.access1_grad_sensitivity` |
| L2077 | `theorem` | `DPTheory.Paper06.access2_empH_sensitivity` |
| L2107 | `theorem` | `DPTheory.Paper06.sum_fin_succ_eq` |
| L2119 | `theorem` | `DPTheory.Paper06.localDualWeight_nonneg` |
| L2127 | `theorem` | `DPTheory.Paper06.localDualWeight_le_one` |
| L2147 | `theorem` | `DPTheory.Paper06.access3_dualMass_sensitivity` |
| L2180 | `theorem` | `DPTheory.Paper06.normSq_flattenMat` |
| L2186 | `theorem` | `DPTheory.Paper06.frobNormSq_outer` |
| L2192 | `theorem` | `DPTheory.Paper06.access4_secondMoment_sensitivity` |
| L2275 | `theorem` | `DPTheory.Paper06.Alg1PrivacySpec.varG_ne_zero` |
| L2286 | `theorem` | `DPTheory.Paper06.Alg1PrivacySpec.varL_ne_zero` |
| L2296 | `theorem` | `DPTheory.Paper06.Alg1PrivacySpec.varZ_ne_zero` |
| L2306 | `theorem` | `DPTheory.Paper06.Alg1PrivacySpec.varM_ne_zero` |
| L2321 | `theorem` | `DPTheory.Paper06.measurable_qGamma` |
| L2326 | `theorem` | `DPTheory.Paper06.measurable_hGamma` |
| L2330 | `theorem` | `DPTheory.Paper06.measurable_dot_left` |
| L2334 | `theorem` | `DPTheory.Paper06.measurable_gradEmpPsi` |
| L2347 | `theorem` | `DPTheory.Paper06.measurable_empH` |
| L2353 | `theorem` | `DPTheory.Paper06.measurable_localDualWeight` |
| L2363 | `theorem` | `DPTheory.Paper06.measurable_empDualMass` |
| L2369 | `theorem` | `DPTheory.Paper06.measurable_empSecondMomentFlat` |
| L2397 | `theorem` | `DPTheory.Paper06.measurable_l2Norm` |
| L2401 | `theorem` | `DPTheory.Paper06.measurable_projBall` |
| L2411 | `theorem` | `DPTheory.Paper06.measurable_const_smul_vec` |
| L2418 | `theorem` | `DPTheory.Paper06.measurable_lcState` |
| L2440 | `theorem` | `DPTheory.Paper06.measurable_lcQueryPoint` |
| L2452 | `theorem` | `DPTheory.Paper06.measurable_lcAllQueryPoints` |
| L2502 | `theorem` | `DPTheory.Paper06.alg1Access1Measure_probZCDP` |
| L2533 | `theorem` | `DPTheory.Paper06.alg1Access2Measure_probZCDP` |
| L2552 | `theorem` | `DPTheory.Paper06.alg1Access3Measure_probZCDP` |
| L2572 | `theorem` | `DPTheory.Paper06.alg1RoundMeasure_probZCDP` |
| L2777 | `theorem` | `DPTheory.Paper06.bigALCPrev_zero` |
| L2780 | `theorem` | `DPTheory.Paper06.bigALCPrev_succ` |
| L2785 | `theorem` | `DPTheory.Paper06.tauLC_pos` |
| L2788 | `theorem` | `DPTheory.Paper06.tauLC_le_one` |
| L2793 | `theorem` | `DPTheory.Paper06.alphaLC_pos` |
| L2796 | `theorem` | `DPTheory.Paper06.bigALC_pos` |
| L2799 | `theorem` | `DPTheory.Paper06.bigALC_eq_div` |
| L2805 | `theorem` | `DPTheory.Paper06.bigALC_mul_one_sub_tau` |
| L2812 | `theorem` | `DPTheory.Paper06.bigALC_sub_prev` |
| L2817 | `theorem` | `DPTheory.Paper06.inv_two_alpha_tau_gt` |
| L2833 | `theorem` | `DPTheory.Paper06.sum_alphaLC` |
| L2863 | `theorem` | `DPTheory.Paper06.LCTrajectory.y_mem_ball` |
| L2869 | `theorem` | `DPTheory.Paper06.LCTrajectory.z_mem_ball` |
| L2888 | `theorem` | `DPTheory.Paper06.lemma2_accelerated_primal_dual` |
| L3326 | `def` | `DPTheory.Paper06.lcWeight` |
| L3330 | `theorem` | `DPTheory.Paper06.sum_sq_fin_succ` |
| L3343 | `theorem` | `DPTheory.Paper06.remark1_momentum_noise_cancellation` |
| L3391 | `theorem` | `DPTheory.Paper06.dot_mulVec_eq_star_dotProduct` |
| L3394 | `theorem` | `DPTheory.Paper06.dot_mulVec_transpose` |
| L3401 | `theorem` | `DPTheory.Paper06.opNormLe_abs_quad` |
| L3419 | `theorem` | `DPTheory.Paper06.specMap_isHermitian` |
| L3430 | `theorem` | `DPTheory.Paper06.specMap_mul` |
| L3448 | `theorem` | `DPTheory.Paper06.specMap_one` |
| L3454 | `theorem` | `DPTheory.Paper06.specMap_id` |
| L3460 | `theorem` | `DPTheory.Paper06.specMap_det` |
| L3472 | `theorem` | `DPTheory.Paper06.normSq_star_eigenvectorUnitary_mulVec` |
| L3483 | `theorem` | `DPTheory.Paper06.specMap_quadForm` |
| L3502 | `theorem` | `DPTheory.Paper06.specMap_eigenvalue_ge_of_loewner` |
| L3530 | `theorem` | `DPTheory.Paper06.one_le_prod_real` |
| L3542 | `theorem` | `DPTheory.Paper06.det_le_det_of_loewner` |
| L3612 | `theorem` | `DPTheory.Paper06.one_add_sum_le_prod_one_add` |
| L3627 | `theorem` | `DPTheory.Paper06.unconditional_rescaling_conditioning` |
| L3703 | `theorem` | `DPTheory.Paper06.volume_growth_constant_bounds` |
| L3731 | `theorem` | `DPTheory.Paper06.smul_mat_mulVec` |
| L3736 | `theorem` | `DPTheory.Paper06.smul_one_mulVec` |
| L4369 | `theorem` | `DPTheory.Paper06.flattenMat_unflattenMat` |
| L4376 | `theorem` | `DPTheory.Paper06.unflattenMat_flattenMat` |
| L4386 | `theorem` | `DPTheory.Paper06.symmetrizeMat_isHermitian` |
| L4394 | `theorem` | `DPTheory.Paper06.symmetrizeMat_eq_self_of_isHermitian` |
| L4402 | `theorem` | `DPTheory.Paper06.frobNormSq_transpose` |
| L4408 | `theorem` | `DPTheory.Paper06.frobNormSq_symmetrizeMat_le` |
| L4429 | `theorem` | `DPTheory.Paper06.rescalingFn_lipschitz` |
| L4482 | `theorem` | `DPTheory.Paper06.frobNormSq_orthogonal_left` |
| L4500 | `theorem` | `DPTheory.Paper06.frobNormSq_orthogonal_right` |
| L4513 | `theorem` | `DPTheory.Paper06.frobNormSq_specMap_sub_le` |
| L4583 | `theorem` | `DPTheory.Paper06.specMap_congr_of_lipschitz` |
| L4609 | `theorem` | `DPTheory.Paper06.symRescalingMat_eq_specMap` |
| L4615 | `def` | `DPTheory.Paper06.symRescalingFlat` |
| L4619 | `theorem` | `DPTheory.Paper06.continuous_symRescalingFlat` |
| L4682 | `theorem` | `DPTheory.Paper06.measurable_symRescalingFlat` |
| L4723 | `theorem` | `DPTheory.Paper06.measurable_mulVec_flat` |
| L4732 | `theorem` | `DPTheory.Paper06.measurable_matMul_flat` |
| L4742 | `theorem` | `DPTheory.Paper06.measurable_alg1StateStep` |
| L4841 | `theorem` | `DPTheory.Paper06.measurable_alg1State` |
| L4866 | `theorem` | `DPTheory.Paper06.measurable_alg1DecodeOutput` |
| L4870 | `theorem` | `DPTheory.Paper06.alg1Basis_isUnit` |
| L4904 | `theorem` | `DPTheory.Paper06.measurable_normalizeVec` |
| L4914 | `theorem` | `DPTheory.Paper06.measurable_precondDataset_pair` |
| L4927 | `theorem` | `DPTheory.Paper06.measurable_dot_pair` |
| L4932 | `theorem` | `DPTheory.Paper06.measurable_gradEmpPsi_pair` |
| L4945 | `theorem` | `DPTheory.Paper06.measurable_empH_pair` |
| L4951 | `theorem` | `DPTheory.Paper06.measurable_localDualWeight_pair` |
| L4963 | `theorem` | `DPTheory.Paper06.measurable_empDualMass_pair` |
| L4969 | `theorem` | `DPTheory.Paper06.measurable_empSecondMomentFlat_pair` |
| L4983 | `theorem` | `DPTheory.Paper06.measurable_precondDataset_alg1Basis` |
| L4995 | `theorem` | `DPTheory.Paper06.isMarkovKernel_map_of_measurable` |
| L5004 | `theorem` | `DPTheory.Paper06.kernel_compProd_eval` |
| L5028 | `theorem` | `DPTheory.Paper06.measurable_alg1QueryGrad` |
| L5052 | `theorem` | `DPTheory.Paper06.measurable_alg1QueryH` |
| L5077 | `theorem` | `DPTheory.Paper06.measurable_alg1QueryZ` |
| L5104 | `theorem` | `DPTheory.Paper06.measurable_alg1QueryM` |
| L5143 | `theorem` | `DPTheory.Paper06.instIsMarkovKernelAlg1Access1` |
| L5180 | `theorem` | `DPTheory.Paper06.instIsMarkovKernelAlg1RoundAppend` |
| L5205 | `theorem` | `DPTheory.Paper06.instIsMarkovKernelAlg1Transcript` |
| L5230 | `theorem` | `DPTheory.Paper06.instIsMarkovKernelAlg1Output` |
| L5241 | `theorem` | `DPTheory.Paper06.alg1AdaptiveOutput_eq_map` |
| L5429 | `theorem` | `DPTheory.Paper06.alg1AdaptiveTranscript_probZCDP` |
| L5500 | `theorem` | `DPTheory.Paper06.roundCount_props` |
| L5610 | `theorem` | `DPTheory.Paper06.table2_constant_1300_continuous` |
| L5851 | `theorem` | `DPTheory.Paper06.table2_constant_1300_discrete` |
| L6044 | `theorem` | `DPTheory.Paper06.alg1InnerSteps_pos` |
| L6061 | `theorem` | `DPTheory.Paper06.alg1SampleThreshold_implies_S0` |
| L6116 | `theorem` | `DPTheory.Paper06.alg1StateAt_succ` |
| L6159 | `theorem` | `DPTheory.Paper06.alg1RoundNoiseMatE_isHermitian` |
| L6164 | `theorem` | `DPTheory.Paper06.empSecondMomentMat_isHermitian` |
| L6173 | `theorem` | `DPTheory.Paper06.symmetrizeMat_roundW0_eq` |
| L6403 | `theorem` | `DPTheory.Paper06.measurable_empErr_vec` |
| L6410 | `theorem` | `DPTheory.Paper06.measurableSet_alg1FailureSet` |
| L6787 | `theorem` | `DPTheory.Paper06.measurable_signBool` |
| L6789 | `theorem` | `DPTheory.Paper06.measurable_liftLabeled` |
| L6797 | `theorem` | `DPTheory.Paper06.liftLabeled_ne_zero` |
| L6804 | `theorem` | `DPTheory.Paper06.l2Norm_liftLabeled_le` |
| L6832 | `theorem` | `DPTheory.Paper06.measurable_liftSample` |
| L6837 | `theorem` | `DPTheory.Paper06.hammingAdj_liftSample` |
| L6847 | `theorem` | `DPTheory.Paper06.probZCDP_comp_liftSample` |
| L6855 | `theorem` | `DPTheory.Paper06.probApproxDP_comp_liftSample` |
| L6868 | `theorem` | `DPTheory.Paper06.measurableSet_misclassSet` |
| L6878 | `theorem` | `DPTheory.Paper06.measurable_popErr` |
| L6901 | `theorem` | `DPTheory.Paper06.popErr_nonneg` |
| L6905 | `theorem` | `DPTheory.Paper06.popErr_le_one` |
| L6911 | `theorem` | `DPTheory.Paper06.popErr_zero` |
| L6924 | `theorem` | `DPTheory.Paper06.measurable_outputPopErr` |
| L6934 | `theorem` | `DPTheory.Paper06.measurableSet_outputPopErr_gt` |
| L6944 | `theorem` | `DPTheory.Paper06.instIsProbabilityMeasureIidSample` |
| L6956 | `theorem` | `DPTheory.Paper06.instIsProbabilityMeasureAlg1PACJoint` |
| L6967 | `theorem` | `DPTheory.Paper06.gridRoundness_pos` |
| L6972 | `theorem` | `DPTheory.Paper06.gridRoundness_lt_one` |
| L6984 | `theorem` | `DPTheory.Paper06.pac_union_bound_transfer` |
| L7034 | `theorem` | `DPTheory.Paper06.measurableEmbedding_sum_inl` |
| L7042 | `theorem` | `DPTheory.Paper06.measurableEmbedding_sum_inr` |
| L7050 | `theorem` | `DPTheory.Paper06.measurableSet_jointFailure` |
| L7385 | `theorem` | `DPTheory.Paper06.sq_le_two_pow_two_mul_sub_one` |
| L7401 | `theorem` | `DPTheory.Paper06.lemma4_part1_unconditional_conditioning` |
| L7480 | `theorem` | `DPTheory.Paper06.lemma4_perturbed_bounds_and_halting_sandwich` |
| L7691 | `theorem` | `DPTheory.Paper06.lemma4_fp_volume_growth_factor` |
| L7805 | `theorem` | `DPTheory.Paper06.opNormLe_abs_det_le` |
| L7855 | `theorem` | `DPTheory.Paper06.SingValBounds.abs_det_ge_and_isUnit` |
| L7909 | `theorem` | `DPTheory.Paper06.SingValBounds.mul` |
| L7921 | `theorem` | `DPTheory.Paper06.SingValBounds.smul_pos` |
| L7932 | `theorem` | `DPTheory.Paper06.SingValBounds.inv_opNormLe` |
| L7944 | `theorem` | `DPTheory.Paper06.SingValBounds.entry_le_smax` |
| L7971 | `theorem` | `DPTheory.Paper06.SingValBounds.of_perturbation` |
| L7992 | `theorem` | `DPTheory.Paper06.SingValBounds.of_orthogonal_diag` |
| L8034 | `theorem` | `DPTheory.Paper06.perturbation_id_singVal_and_det` |
| L8058 | `theorem` | `DPTheory.Paper06.cone_volume_transport_linear` |
| L8370 | `theorem` | `DPTheory.Paper06.lemma4_part2_halting_returned_output` |
| L8905 | `theorem` | `DPTheory.Paper06.remark2_quarter_net_eigen_bound` |
| L8971 | `theorem` | `DPTheory.Paper06.remark2_quarter_net_constant` |
| L9088 | `theorem` | `DPTheory.Paper06.halfspaceRelativeVCBound_const_gt` |
| L9216 | `theorem` | `DPTheory.Paper06.symRescalingMat_diagonal` |
