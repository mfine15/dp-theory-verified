# Kernel SpecAudit Ledger: `Paper17_SyntheticInference.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/Paper17_SyntheticInference.lean` |
| Module | `DPTheory.Papers.Paper17_SyntheticInference` |
| SHA-256 | `2bcf6813cffa40dc431fa5dc7746c9f41fa746256971c68a0a412db0217dd746` |
| Line Count | 21,761 |
| Total Local Kernel Declarations | 1,041 |
| User-Visible Declarations | 458 (458 public, 0 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 0 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 89 / 89 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 14 |
| Negative-Control / Anti-Gaming Theorems | 11 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (92)

### `DPTheory.Paper17.stdNormalPDF` (`def`, L184)

```lean
def DPTheory.Paper17.stdNormalPDF :
ℝ → ℝ
:=
fun x => ProbabilityTheory.gaussianPDFReal 0 1 x
```

### `DPTheory.Paper17.stdNormalCDF` (`def`, L210)

```lean
def DPTheory.Paper17.stdNormalCDF :
ℝ → ℝ
:=
fun x => ((ProbabilityTheory.gaussianReal 0 1) (Set.Iic x)).toReal
```

### `DPTheory.Paper17.stdNormalQuantile` (`def`, L355)

```lean
def DPTheory.Paper17.stdNormalQuantile :
ℝ → ℝ
:=
fun p => Function.invFun DPTheory.Paper17.stdNormalCDF p
```

### `DPTheory.Paper17.nnSq` (`def`, L385)

```lean
def DPTheory.Paper17.nnSq :
ℝ → NNReal
:=
fun σ => Nonneg.mk (σ ^ 2) ⋯
```

### `DPTheory.Paper17.gaussianTradeoff` (`def`, L447)

```lean
def DPTheory.Paper17.gaussianTradeoff :
ℝ → ℝ → ℝ
:=
fun μ =>
  DPTheory.tradeoffFn (ProbabilityTheory.gaussianReal μ 1) (ProbabilityTheory.gaussianReal 0 1)
```

### `DPTheory.Paper17.pureDPToGDP` (`def`, L755)

```lean
def DPTheory.Paper17.pureDPToGDP :
ℝ → ℝ
:=
fun ε₀ => 2 * DPTheory.Paper17.stdNormalQuantile (Real.exp ε₀ / (1 + Real.exp ε₀))
```

### `DPTheory.Paper17.l2NormSq` (`def`, L1123)

```lean
def DPTheory.Paper17.l2NormSq :
{m : ℕ} → (Fin m → ℝ) → ℝ
:=
fun {m} v => ∑ j, v j ^ 2
```

### `DPTheory.Paper17.l2Norm` (`def`, L1127)

```lean
def DPTheory.Paper17.l2Norm :
{m : ℕ} → (Fin m → ℝ) → ℝ
:=
fun {m} v => √(DPTheory.Paper17.l2NormSq v)
```

### `DPTheory.Paper17.dotProd` (`def`, L1131)

```lean
def DPTheory.Paper17.dotProd :
{m : ℕ} → (Fin m → ℝ) → (Fin m → ℝ) → ℝ
:=
fun {m} u v => ∑ j, u j * v j
```

### `DPTheory.Paper17.clipL2` (`def`, L1218)

```lean
def DPTheory.Paper17.clipL2 :
{m : ℕ} → ℝ → (Fin m → ℝ) → Fin m → ℝ
:=
fun {m} c v j => if DPTheory.Paper17.l2Norm v ≤ c then v j else c / DPTheory.Paper17.l2Norm v * v j
```

### `DPTheory.Paper17.nnL2NormSq` (`def`, L1255)

```lean
def DPTheory.Paper17.nnL2NormSq :
{m : ℕ} → (Fin m → ℝ) → NNReal
:=
fun {m} u => Nonneg.mk (DPTheory.Paper17.l2NormSq u) ⋯
```

### `DPTheory.Paper17.matApply` (`def`, L1382)

```lean
def DPTheory.Paper17.matApply :
{K m : ℕ} → (Fin K → Fin K → ℝ) → (Fin K → Fin m → ℝ) → Fin K → Fin m → ℝ
:=
fun {K m} C Δ i r => ∑ j, C i j * Δ j r
```

### `DPTheory.Paper17.colNormSq` (`def`, L1386)

```lean
def DPTheory.Paper17.colNormSq :
{K : ℕ} → (Fin K → Fin K → ℝ) → Fin K → ℝ
:=
fun {K} C j => ∑ i, C i j ^ 2
```

### `DPTheory.Paper17.IsBBandedLowerTri` (`def`, L1390)

```lean
def DPTheory.Paper17.IsBBandedLowerTri :
{K : ℕ} → ℕ → (Fin K → Fin K → ℝ) → Prop
:=
fun {K} b C => ∀ (i j : Fin K), C i j ≠ 0 → ↑j ≤ ↑i ∧ ↑i < ↑j + b
```

### `DPTheory.Paper17.IsBMinSep` (`def`, L1394)

```lean
def DPTheory.Paper17.IsBMinSep :
{K m : ℕ} → ℕ → (Fin K → Fin m → ℝ) → Prop
:=
fun {K m} b Δ =>
  ∀ (j₁ j₂ : Fin K), j₁ ≠ j₂ → (∃ r, Δ j₁ r ≠ 0) → (∃ r, Δ j₂ r ≠ 0) → b ≤ (↑↑j₁ - ↑↑j₂).natAbs
```

### `DPTheory.Paper17.gaussianVecMeasure` (`def`, L1519)

```lean
def DPTheory.Paper17.gaussianVecMeasure :
{m : ℕ} → (Fin m → ℝ) → NNReal → MeasureTheory.Measure (Fin m → ℝ)
:=
fun {m} μ v => MeasureTheory.Measure.pi fun j => ProbabilityTheory.gaussianReal (μ j) v
```

### `DPTheory.Paper17.prefixHist` (`def`, L1775)

```lean
def DPTheory.Paper17.prefixHist :
{K : ℕ} → (k : Fin K) → (Fin K → ℝ) → Fin ↑k → ℝ
:=
fun {K} k y j => y ⟨↑j, ⋯⟩
```

### `DPTheory.Paper17.adaptiveGaussKernel` (`def`, L1783)

```lean
def DPTheory.Paper17.adaptiveGaussKernel :
{α : Type u_1} →
  ℝ → (K : ℕ) → ((k : Fin K) → α → (Fin ↑k → ℝ) → ℝ) → α → MeasureTheory.Measure (Fin K → ℝ)
:=
fun {α} σ x x_1 x_2 =>
  Nat.brecOn (motive := fun x =>
    ((k : Fin x) → α → (Fin ↑k → ℝ) → ℝ) → α → MeasureTheory.Measure (Fin x → ℝ)) x
    (DPTheory.Paper17.adaptiveGaussKernel._f σ) x_1 x_2
```

### `DPTheory.Paper17.adaptiveMartingale` (`def`, L1867)

```lean
def DPTheory.Paper17.adaptiveMartingale :
{α : Type u_1} → ℝ → (K : ℕ) → ((k : Fin K) → α → (Fin ↑k → ℝ) → ℝ) → α → α → (Fin K → ℝ) → ℝ
:=
fun {α} σ K q x y traj =>
  ∑ k,
    (q k x (DPTheory.Paper17.prefixHist k traj) - q k y (DPTheory.Paper17.prefixHist k traj)) / σ *
      ((traj k - q k y (DPTheory.Paper17.prefixHist k traj)) / σ)
```

### `DPTheory.Paper17.adaptiveQuadVar` (`def`, L1875)

```lean
def DPTheory.Paper17.adaptiveQuadVar :
{α : Type u_1} → ℝ → (K : ℕ) → ((k : Fin K) → α → (Fin ↑k → ℝ) → ℝ) → α → α → (Fin K → ℝ) → ℝ
:=
fun {α} σ K q x y traj =>
  ∑ k,
    ((q k x (DPTheory.Paper17.prefixHist k traj) - q k y (DPTheory.Paper17.prefixHist k traj)) /
        σ) ^
      2
```

### `DPTheory.Paper17.ensembleMean` (`def`, L3020)

```lean
def DPTheory.Paper17.ensembleMean :
{B p : ℕ} → (Fin B → Fin p → ℝ) → Fin p → ℝ
:=
fun {B p} θhat i => (∑ b, θhat b i) / ↑B
```

### `DPTheory.Paper17.sBet` (`def`, L3024)

```lean
def DPTheory.Paper17.sBet :
{B p : ℕ} → (Fin B → Fin p → ℝ) → Fin p → Fin p → ℝ
:=
fun {B p} θhat i j =>
  (∑ b,
      (θhat b i - DPTheory.Paper17.ensembleMean θhat i) *
        (θhat b j - DPTheory.Paper17.ensembleMean θhat j)) /
    (↑B - 1)
```

### `DPTheory.Paper17.quadForm` (`def`, L3030)

```lean
def DPTheory.Paper17.quadForm :
{p : ℕ} → (Fin p → Fin p → ℝ) → (Fin p → ℝ) → ℝ
:=
fun {p} M c => ∑ i, ∑ j, c i * M i j * c j
```

### `DPTheory.Paper17.studentPivot` (`def`, L3034)

```lean
def DPTheory.Paper17.studentPivot :
{B p : ℕ} → (Fin B → Fin p → ℝ) → (Fin p → ℝ) → (Fin p → ℝ) → ℝ
:=
fun {B p} θhat θ₀ c =>
  DPTheory.Paper17.dotProd c (DPTheory.Paper17.ensembleMean θhat - θ₀) /
    √((1 + 1 / ↑B) * DPTheory.Paper17.quadForm (DPTheory.Paper17.sBet θhat) c)
```

### `DPTheory.Paper17.sampleMean` (`def`, L3039)

```lean
def DPTheory.Paper17.sampleMean :
{B : ℕ} → (Fin B → ℝ) → ℝ
:=
fun {B} g => (∑ b, g b) / ↑B
```

### `DPTheory.Paper17.sampleVar` (`def`, L3043)

```lean
def DPTheory.Paper17.sampleVar :
{B : ℕ} → (Fin B → ℝ) → ℝ
:=
fun {B} g => (∑ b, (g b - DPTheory.Paper17.sampleMean g) ^ 2) / (↑B - 1)
```

### `DPTheory.Paper17.iidStdNormal` (`def`, L3227)

```lean
def DPTheory.Paper17.iidStdNormal :
(B : ℕ) → MeasureTheory.Measure (Fin B → ℝ)
:=
fun B => DPTheory.Paper17.gaussianVecMeasure 0 1
```

### `DPTheory.Paper17.jointLimitLaw` (`def`, L3234)

```lean
def DPTheory.Paper17.jointLimitLaw :
(B : ℕ) → MeasureTheory.Measure (ℝ × (Fin B → ℝ))
:=
fun B => (ProbabilityTheory.gaussianReal 0 1).prod (DPTheory.Paper17.iidStdNormal B)
```

### `DPTheory.Paper17.sampleVarLaw` (`def`, L3424)

```lean
def DPTheory.Paper17.sampleVarLaw :
ℕ → MeasureTheory.Measure ℝ
:=
fun B => MeasureTheory.Measure.map DPTheory.Paper17.sampleVar (DPTheory.Paper17.iidStdNormal B)
```

### `DPTheory.Paper17.studentTMeasure` (`def`, L3431)

```lean
def DPTheory.Paper17.studentTMeasure :
ℕ → MeasureTheory.Measure ℝ
:=
fun B =>
  MeasureTheory.Measure.map (fun p => p.1 / √p.2)
    ((ProbabilityTheory.gaussianReal 0 1).prod (DPTheory.Paper17.sampleVarLaw B))
```

### `DPTheory.Paper17.nonCentralTMeasure` (`def`, L3436)

```lean
def DPTheory.Paper17.nonCentralTMeasure :
ℕ → ℝ → MeasureTheory.Measure ℝ
:=
fun B ξ =>
  MeasureTheory.Measure.map (fun p => (p.1 + ξ) / √p.2)
    ((ProbabilityTheory.gaussianReal 0 1).prod (DPTheory.Paper17.sampleVarLaw B))
```

### `DPTheory.Paper17.pivotScale` (`def`, L3451)

```lean
def DPTheory.Paper17.pivotScale :
ℕ → ℝ → ℝ
:=
fun B γ => √((γ + 1 / ↑B) / (1 + 1 / ↑B))
```

### `DPTheory.Paper17.mech3LimitPivot` (`def`, L4194)

```lean
def DPTheory.Paper17.mech3LimitPivot :
{B : ℕ} → ℝ × (Fin B → ℝ) → ℝ
:=
fun {B} p =>
  have y := fun b => (p.1 + p.2 b) ^ 2;
  DPTheory.Paper17.sampleMean y / √((1 + 1 / ↑B) * DPTheory.Paper17.sampleVar y)
```

### `DPTheory.Paper17.lsObjective` (`def`, L4544)

```lean
def DPTheory.Paper17.lsObjective :
{p r : ℕ} →
  Matrix (Fin r) (Fin r) ℝ →
    Matrix (Fin p) (Fin r) ℝ → Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin r) ℝ → ℝ
:=
fun {p r} G C M A => M.trace - 2 * (A * C.transpose).trace + (A * G * A.transpose).trace
```

### `DPTheory.Paper17.cosinePriorDensity` (`def`, L5712)

```lean
def DPTheory.Paper17.cosinePriorDensity :
ℝ → ℝ → ℝ
:=
fun a u => if u ∈ Set.Icc (-a) a then 1 / a * Real.cos (Real.pi * u / (2 * a)) ^ 2 else 0
```

### `DPTheory.Paper17.cosinePriorScore` (`def`, L5717)

```lean
def DPTheory.Paper17.cosinePriorScore :
ℝ → ℝ → ℝ
:=
fun a u => if u ∈ Set.Ioo (-a) a then Real.pi / a * Real.tan (Real.pi * u / (2 * a)) else 0
```

### `DPTheory.Paper17.meanVec` (`def`, L5861)

```lean
def DPTheory.Paper17.meanVec :
{d : ℕ} → MeasureTheory.Measure (Fin d → ℝ) → Fin d → ℝ
:=
fun {d} P j => ∫ (x : Fin d → ℝ), x j ∂P
```

### `DPTheory.Paper17.ipmLin` (`def`, L5865)

```lean
def DPTheory.Paper17.ipmLin :
{d : ℕ} → MeasureTheory.Measure (Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ) → ℝ
:=
fun {d} P Q =>
  sSup
    {r |
      ∃ u,
        DPTheory.Paper17.l2Norm u ≤ 1 ∧
          r =
            |∫ (x : Fin d → ℝ), DPTheory.Paper17.dotProd u x ∂P -
                ∫ (x : Fin d → ℝ), DPTheory.Paper17.dotProd u x ∂Q|}
```

### `DPTheory.Paper17.wasserstein1` (`def`, L5871)

```lean
def DPTheory.Paper17.wasserstein1 :
{d : ℕ} → MeasureTheory.Measure (Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ) → ℝ
:=
fun {d} P Q =>
  sSup
    {r |
      ∃ f,
        (∀ (x y : Fin d → ℝ), |f x - f y| ≤ DPTheory.Paper17.l2Norm (x - y)) ∧
          MeasureTheory.Integrable f P ∧
            MeasureTheory.Integrable f Q ∧
              r = ∫ (x : Fin d → ℝ), f x ∂P - ∫ (x : Fin d → ℝ), f x ∂Q}
```

### `DPTheory.Paper17.staticReweightMeasure` (`def`, L6474)

```lean
def DPTheory.Paper17.staticReweightMeasure :
{M d : ℕ} → (Fin M → Fin d → ℝ) → (Fin M → ℝ) → MeasureTheory.Measure (Fin d → ℝ)
:=
fun {M d} z w => ∑ j, ENNReal.ofReal (w j) • MeasureTheory.Measure.dirac (z j)
```

### `DPTheory.Paper17.clippedMean` (`def`, L6892)

```lean
def DPTheory.Paper17.clippedMean :
{n d : ℕ} → ℝ → (Fin n → Fin d → ℝ) → Fin d → ℝ
:=
fun {n d} C D j => (∑ i, DPTheory.Paper17.clipL2 C (D i) j) / ↑n
```

### `DPTheory.Paper17.privateMeanMech` (`def`, L6896)

```lean
def DPTheory.Paper17.privateMeanMech :
{n d : ℕ} → ℝ → ℝ → (Fin n → Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ)
:=
fun {n d} C μ_DP D =>
  DPTheory.Paper17.gaussianVecMeasure (DPTheory.Paper17.clippedMean C D)
    (DPTheory.Paper17.nnSq (2 * C / (↑n * μ_DP)))
```

### `DPTheory.Paper17.transportedCloud` (`def`, L6970)

```lean
def DPTheory.Paper17.transportedCloud :
{M d : ℕ} → (Fin M → Fin d → ℝ) → (Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ)
:=
fun {M d} z μhat => DPTheory.Paper17.staticReweightMeasure (fun j => z j + μhat) fun x => 1 / ↑M
```

### `DPTheory.Paper17.flatRound` (`def`, L7915)

```lean
def DPTheory.Paper17.flatRound :
{K m : ℕ} → 0 < m → Fin (K * m) → Fin K
:=
fun {K m} _hm idx => ⟨↑idx / m, ⋯⟩
```

### `DPTheory.Paper17.flatCoord` (`def`, L7919)

```lean
def DPTheory.Paper17.flatCoord :
{K m : ℕ} → 0 < m → Fin (K * m) → Fin m
:=
fun {K m} hm idx => ⟨↑idx % m, ⋯⟩
```

### `DPTheory.Paper17.roundHist` (`def`, L7922)

```lean
def DPTheory.Paper17.roundHist :
{K m : ℕ} →
  (hm : 0 < m) →
    {idx : Fin (K * m)} →
      (j : Fin K) → ↑j ≤ ↑(DPTheory.Paper17.flatRound hm idx) → (Fin ↑idx → ℝ) → Fin (↑j * m) → ℝ
:=
fun {K m} hm {idx} j hj h t => h ⟨↑t, ⋯⟩
```

### `DPTheory.Paper17.fullRoundHist` (`def`, L7930)

```lean
def DPTheory.Paper17.fullRoundHist :
{K m : ℕ} → (j : Fin K) → (Fin (K * m) → ℝ) → Fin (↑j * m) → ℝ
:=
fun {K m} j traj t => traj ⟨↑t, ⋯⟩
```

### `DPTheory.Paper17.clippedRecordContrib` (`def`, L7939)

```lean
def DPTheory.Paper17.clippedRecordContrib :
{X : Type u_1} →
  {K m : ℕ} →
    ((k : Fin K) → X → (Fin (↑k * m) → ℝ) → Fin m → ℝ) →
      ((k : Fin K) → X → (Fin (↑k * m) → ℝ) → Fin m → ℝ) →
        ((k : Fin K) → X → (Fin (↑k * m) → ℝ) → ℝ) →
          ((k : Fin K) → X → (Fin (↑k * m) → ℝ) → Bool) →
            (k : Fin K) → X → (Fin (↑k * m) → ℝ) → Fin m → ℝ
:=
fun {X} {K m} φ pred c part k x h =>
  if part k x h = true then DPTheory.Paper17.clipL2 (c k x h) (φ k x h - pred k x h) else 0
```

### `DPTheory.Paper17.firewallFlatQuery` (`def`, L7959)

```lean
def DPTheory.Paper17.firewallFlatQuery :
{α : Type u_1} →
  {K m : ℕ} →
    0 < m →
      (Fin K → Fin K → ℝ) →
        ((k : Fin K) → α → (Fin (↑k * m) → ℝ) → Fin m → ℝ) →
          (idx : Fin (K * m)) → α → (Fin ↑idx → ℝ) → ℝ
:=
fun {α} {K m} hm C v idx D h =>
  ∑ j,
    if hj : ↑j ≤ ↑(DPTheory.Paper17.flatRound hm idx) then
      C (DPTheory.Paper17.flatRound hm idx) j *
        v j D (DPTheory.Paper17.roundHist hm j hj h) (DPTheory.Paper17.flatCoord hm idx)
    else 0
```

### `DPTheory.Paper17.firewallMeasureKernel` (`def`, L7972)

```lean
def DPTheory.Paper17.firewallMeasureKernel :
{α : Type u_1} →
  {K m : ℕ} →
    0 < m →
      ℝ →
        (Fin K → Fin K → ℝ) →
          ((k : Fin K) → α → (Fin (↑k * m) → ℝ) → Fin m → ℝ) →
            α → MeasureTheory.Measure (Fin (K * m) → ℝ)
:=
fun {α} {K m} hm σ C v =>
  DPTheory.Paper17.adaptiveGaussKernel σ (K * m) (DPTheory.Paper17.firewallFlatQuery hm C v)
```

### `DPTheory.Paper17.canonicalP` (`def`, L8288)

```lean
def DPTheory.Paper17.canonicalP :
MeasureTheory.Measure ℝ
:=
MeasureTheory.volume.restrict (Set.Icc 0 1)
```

### `DPTheory.Paper17.canonicalInv` (`def`, L8297)

```lean
def DPTheory.Paper17.canonicalInv :
(ℝ → ℝ) → ℝ → ℝ
:=
fun f u => if u ∈ Set.Icc 0 1 then sInf {t | t ∈ Set.Icc 0 1 ∧ f t ≤ u} else 0
```

### `DPTheory.Paper17.canonicalQ` (`def`, L8302)

```lean
def DPTheory.Paper17.canonicalQ :
(ℝ → ℝ) → MeasureTheory.Measure ℝ
:=
fun f => MeasureTheory.Measure.map (DPTheory.Paper17.canonicalInv f) DPTheory.Paper17.canonicalP
```

### `DPTheory.Paper17.tensorTradeoff` (`def`, L8932)

```lean
def DPTheory.Paper17.tensorTradeoff :
(ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ
:=
fun f₁ f₂ =>
  DPTheory.tradeoffFn (DPTheory.Paper17.canonicalP.prod DPTheory.Paper17.canonicalP)
    ((DPTheory.Paper17.canonicalQ f₁).prod (DPTheory.Paper17.canonicalQ f₂))
```

### `DPTheory.Paper17.tensorList` (`def`, L9578)

```lean
def DPTheory.Paper17.tensorList :
List (ℝ → ℝ) → ℝ → ℝ
:=
fun x => List.brecOn (motive := fun x => ℝ → ℝ) x DPTheory.Paper17.tensorList._f
```

### `DPTheory.Paper17.poissonSubsampleMix` (`def`, L9584)

```lean
def DPTheory.Paper17.poissonSubsampleMix :
ℝ → (ℝ → ℝ) → MeasureTheory.Measure ℝ
:=
fun q f =>
  ENNReal.ofReal q • DPTheory.Paper17.canonicalQ f +
    ENNReal.ofReal (1 - q) • DPTheory.Paper17.canonicalP
```

### `DPTheory.Paper17.uniformFintypeMeasure` (`def`, L9707)

```lean
def DPTheory.Paper17.uniformFintypeMeasure :
(α : Type u_1) → [Fintype α] → [Nonempty α] → [inst : MeasurableSpace α] → MeasureTheory.Measure α
:=
fun α [Fintype α] [Nonempty α] [MeasurableSpace α] =>
  ENNReal.ofReal (↑(Fintype.card α))⁻¹ • MeasureTheory.Measure.count
```

### `DPTheory.Paper17.permSplitSel` (`def`, L9723)

```lean
def DPTheory.Paper17.permSplitSel :
{X : Type u_1} →
  {n_sel n_inf : ℕ} → Equiv.Perm (Fin (n_sel + n_inf)) → (Fin (n_sel + n_inf) → X) → Fin n_sel → X
:=
fun {X} {n_sel n_inf} π D i => D (π (Fin.castAdd n_inf i))
```

### `DPTheory.Paper17.permSplitInf` (`def`, L9728)

```lean
def DPTheory.Paper17.permSplitInf :
{X : Type u_1} →
  {n_sel n_inf : ℕ} → Equiv.Perm (Fin (n_sel + n_inf)) → (Fin (n_sel + n_inf) → X) → Fin n_inf → X
:=
fun {X} {n_sel n_inf} π D j => D (π (Fin.natAdd n_sel j))
```

### `DPTheory.Paper17.bernoulliBoolMeasure` (`def`, L9953)

```lean
def DPTheory.Paper17.bernoulliBoolMeasure :
ℝ → MeasureTheory.Measure Bool
:=
fun p =>
  ENNReal.ofReal p • MeasureTheory.Measure.dirac true +
    ENNReal.ofReal (1 - p) • MeasureTheory.Measure.dirac false
```

### `DPTheory.Paper17.bernoulliSplitList` (`def`, L9964)

```lean
def DPTheory.Paper17.bernoulliSplitList :
{X : Type u_1} →
  [inst : MeasurableSpace (Multiset X × Multiset X)] →
    ℝ → List X → MeasureTheory.Measure (Multiset X × Multiset X)
:=
fun {X} [MeasurableSpace (Multiset X × Multiset X)] p x =>
  List.brecOn x (DPTheory.Paper17.bernoulliSplitList._f p)
```

### `DPTheory.Paper17.bernoulliSplitMultiset` (`def`, L10040)

```lean
def DPTheory.Paper17.bernoulliSplitMultiset :
{X : Type u_1} →
  [inst : MeasurableSpace (Multiset X × Multiset X)] →
    [DiscreteMeasurableSpace (Multiset X × Multiset X)] →
      {p : ℝ} → p ∈ Set.Icc 0 1 → Multiset X → MeasureTheory.Measure (Multiset X × Multiset X)
:=
fun {X} [MeasurableSpace (Multiset X × Multiset X)]
    [DiscreteMeasurableSpace (Multiset X × Multiset X)] {p} hp D =>
  Quot.lift (DPTheory.Paper17.bernoulliSplitList p) ⋯ D
```

### `DPTheory.Paper17.fixedSizeEnsembleKernel` (`def`, L10324)

```lean
def DPTheory.Paper17.fixedSizeEnsembleKernel :
{Y : Type u_1} →
  {X_syn : Type u_2} →
    [MeasurableSpace Y] →
      [inst : MeasurableSpace X_syn] →
        (B n_pub : ℕ) →
          (Y → MeasureTheory.Measure (Fin n_pub → X_syn)) →
            Y → MeasureTheory.Measure (Fin B → Fin n_pub → X_syn)
:=
fun {Y} {X_syn} [MeasurableSpace Y] [MeasurableSpace X_syn] B n_pub sampleTable y =>
  MeasureTheory.Measure.pi fun x => sampleTable y
```

### `DPTheory.Paper17.matVec` (`def`, L10356)

```lean
def DPTheory.Paper17.matVec :
{p q : ℕ} → Matrix (Fin p) (Fin q) ℝ → (Fin q → ℝ) → Fin p → ℝ
:=
fun {p q} A v => A.mulVec v
```

### `DPTheory.Paper17.rademacherMeasure` (`def`, L10532)

```lean
def DPTheory.Paper17.rademacherMeasure :
MeasureTheory.Measure ℝ
:=
ENNReal.ofReal (1 / 2) • MeasureTheory.Measure.dirac (-1) +
  ENNReal.ofReal (1 / 2) • MeasureTheory.Measure.dirac 1
```

### `DPTheory.Paper17.fairSignLaw` (`def`, L10542)

```lean
def DPTheory.Paper17.fairSignLaw :
MeasureTheory.Measure (ℝ × ℝ)
:=
DPTheory.Paper17.rademacherMeasure.prod DPTheory.Paper17.rademacherMeasure
```

### `DPTheory.Paper17.hotellingT2` (`def`, L10716)

```lean
def DPTheory.Paper17.hotellingT2 :
{B p : ℕ} → (Fin B → Fin p → ℝ) → (Fin p → ℝ) → ℝ
:=
fun {B p} θhat θ₀ =>
  (1 + 1 / ↑B)⁻¹ *
    DPTheory.Paper17.dotProd (DPTheory.Paper17.ensembleMean θhat - θ₀)
      ((Matrix.of (DPTheory.Paper17.sBet θhat))⁻¹.mulVec (DPTheory.Paper17.ensembleMean θhat - θ₀))
```

### `DPTheory.Paper17.hotellingF` (`def`, L10722)

```lean
def DPTheory.Paper17.hotellingF :
{B p : ℕ} → (Fin B → Fin p → ℝ) → (Fin p → ℝ) → ℝ
:=
fun {B p} θhat θ₀ => (↑B - ↑p) / (↑p * (↑B - 1)) * DPTheory.Paper17.hotellingT2 θhat θ₀
```

### `DPTheory.Paper17.hotellingFLaw` (`def`, L10830)

```lean
def DPTheory.Paper17.hotellingFLaw :
ℕ → ℕ → MeasureTheory.Measure ℝ
:=
fun B p =>
  MeasureTheory.Measure.map (fun q => DPTheory.Paper17.hotellingF (fun b => q.1 + q.2 b) 0)
    ((DPTheory.Paper17.gaussianVecMeasure 0 1).prod
      (MeasureTheory.Measure.pi fun x => DPTheory.Paper17.gaussianVecMeasure 0 1))
```

### `DPTheory.Paper17.gramMat` (`def`, L10872)

```lean
def DPTheory.Paper17.gramMat :
{X : Type u_1} →
  [inst : MeasurableSpace X] →
    {r : ℕ} → MeasureTheory.Measure X → (X → Fin r → ℝ) → Matrix (Fin r) (Fin r) ℝ
:=
fun {X} [MeasurableSpace X] {r} Q b => Matrix.of fun a c => ∫ (x : X), b x a * b x c ∂Q
```

### `DPTheory.Paper17.crossMat` (`def`, L10877)

```lean
def DPTheory.Paper17.crossMat :
{X : Type u_1} →
  [inst : MeasurableSpace X] →
    {p r : ℕ} →
      MeasureTheory.Measure X → (X → Fin p → ℝ) → (X → Fin r → ℝ) → Matrix (Fin p) (Fin r) ℝ
:=
fun {X} [MeasurableSpace X] {p r} Q ψ b => Matrix.of fun i a => ∫ (x : X), ψ x i * b x a ∂Q
```

### `DPTheory.Paper17.scoreMat` (`def`, L10882)

```lean
def DPTheory.Paper17.scoreMat :
{X : Type u_1} →
  [inst : MeasurableSpace X] →
    {p : ℕ} → MeasureTheory.Measure X → (X → Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ
:=
fun {X} [MeasurableSpace X] {p} Q ψ => Matrix.of fun i j => ∫ (x : X), ψ x i * ψ x j ∂Q
```

### `DPTheory.Paper17.lsObjectiveQ` (`def`, L10887)

```lean
def DPTheory.Paper17.lsObjectiveQ :
{X : Type u_1} →
  [inst : MeasurableSpace X] →
    {p r : ℕ} →
      MeasureTheory.Measure X → (X → Fin p → ℝ) → (X → Fin r → ℝ) → Matrix (Fin p) (Fin r) ℝ → ℝ
:=
fun {X} [MeasurableSpace X] {p r} Q ψ b A =>
  ∫ (x : X), DPTheory.Paper17.l2NormSq (ψ x - A.mulVec (b x)) ∂Q
```

### `DPTheory.Paper17.rhoUnrep` (`def`, L10893)

```lean
def DPTheory.Paper17.rhoUnrep :
{X : Type u_1} →
  [inst : MeasurableSpace X] →
    {p r : ℕ} → MeasureTheory.Measure X → (X → Fin p → ℝ) → (X → Fin r → ℝ) → ℝ
:=
fun {X} [MeasurableSpace X] {p r} Q ψ b =>
  √(sInf {v | ∃ A, v = DPTheory.Paper17.lsObjectiveQ Q ψ b A} /
      (DPTheory.Paper17.scoreMat Q ψ).trace)
```

### `DPTheory.Paper17.TendstoInProb` (`def`, L11154)

```lean
def DPTheory.Paper17.TendstoInProb :
{Ω : Type u_1} →
  {E : Type u_2} →
    [inst : MeasurableSpace Ω] →
      [PseudoMetricSpace E] → MeasureTheory.Measure Ω → (ℕ → Ω → E) → E → Prop
:=
fun {Ω} {E} [MeasurableSpace Ω] [PseudoMetricSpace E] μ X x₀ =>
  ∀ ε > 0, Filter.Tendsto (fun n => μ {ω | ε < dist (X n ω) x₀}) Filter.atTop (nhds 0)
```

### `DPTheory.Paper17.radMeasure` (`def`, L11512)

```lean
def DPTheory.Paper17.radMeasure :
MeasureTheory.Measure ℝ
:=
(1 / 2) • MeasureTheory.Measure.dirac (-1) + (1 / 2) • MeasureTheory.Measure.dirac 1
```

### `DPTheory.Paper17.kurt3Measure` (`def`, L11522)

```lean
def DPTheory.Paper17.kurt3Measure :
MeasureTheory.Measure ℝ
:=
(1 / 6) • MeasureTheory.Measure.dirac (-√3) + (2 / 3) • MeasureTheory.Measure.dirac 0 +
  (1 / 6) • MeasureTheory.Measure.dirac √3
```

### `DPTheory.Paper17.cosinePriorMeasure` (`def`, L11805)

```lean
def DPTheory.Paper17.cosinePriorMeasure :
ℝ → MeasureTheory.Measure ℝ
:=
fun a =>
  MeasureTheory.volume.withDensity fun u => ENNReal.ofReal (DPTheory.Paper17.cosinePriorDensity a u)
```

### `DPTheory.Paper17.expectedW1SqRisk` (`def`, L12173)

```lean
def DPTheory.Paper17.expectedW1SqRisk :
{n d : ℕ} →
  {Ω_M : Type u_1} →
    [inst : MeasurableSpace Ω_M] →
      ((Fin n → Fin d → ℝ) → MeasureTheory.Measure Ω_M) →
        (Ω_M → MeasureTheory.Measure (Fin d → ℝ)) → (Fin d → ℝ) → ENNReal
:=
fun {n d} {Ω_M} [MeasurableSpace Ω_M] M synthLaw θ =>
  ∫⁻ (D : Fin n → Fin d → ℝ),
    ∫⁻ (m : Ω_M),
      ENNReal.ofReal
        (DPTheory.Paper17.wasserstein1 (DPTheory.Paper17.gaussianVecMeasure θ 1) (synthLaw m) ^
          2) ∂M D ∂MeasureTheory.Measure.pi fun x => DPTheory.Paper17.gaussianVecMeasure θ 1
```

### `DPTheory.Paper17.minimaxW1Risk` (`def`, L12183)

```lean
def DPTheory.Paper17.minimaxW1Risk :
{n d : ℕ} →
  {Ω_M : Type u_1} →
    [inst : MeasurableSpace Ω_M] →
      ((Fin n → Fin d → ℝ) → MeasureTheory.Measure Ω_M) →
        (Ω_M → MeasureTheory.Measure (Fin d → ℝ)) → ℝ → ENNReal
:=
fun {n d} {Ω_M} [MeasurableSpace Ω_M] M synthLaw R_W =>
  ⨆ θ, ⨆ (_ : DPTheory.Paper17.l2Norm θ ≤ R_W), DPTheory.Paper17.expectedW1SqRisk M synthLaw θ
```

### `DPTheory.Paper17.HasFiniteFirstMoment` (`def`, L15579)

```lean
def DPTheory.Paper17.HasFiniteFirstMoment :
{d : ℕ} → MeasureTheory.Measure (Fin d → ℝ) → Prop
:=
fun {d} P =>
  MeasureTheory.IsProbabilityMeasure P ∧
    MeasureTheory.Integrable (fun x => DPTheory.Paper17.l2Norm x) P
```

### `DPTheory.Paper17.wasserstein2` (`def`, L15792)

```lean
def DPTheory.Paper17.wasserstein2 :
{d : ℕ} → MeasureTheory.Measure (Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ) → ℝ
:=
fun {d} P Q =>
  sInf
    {v |
      ∃ γ,
        MeasureTheory.IsProbabilityMeasure γ ∧
          MeasureTheory.Measure.map Prod.fst γ = P ∧
            MeasureTheory.Measure.map Prod.snd γ = Q ∧
              MeasureTheory.Integrable (fun p => DPTheory.Paper17.l2NormSq (p.1 - p.2)) γ ∧
                v = √(∫ (p : (Fin d → ℝ) × (Fin d → ℝ)), DPTheory.Paper17.l2NormSq (p.1 - p.2) ∂γ)}
```

### `DPTheory.Paper17.adaptiveTranscript` (`def`, L17176)

```lean
def DPTheory.Paper17.adaptiveTranscript :
{α : Type u_1} →
  {Ω : Type u_2} →
    [inst : MeasurableSpace Ω] →
      (K : ℕ) →
        ((k : Fin K) → α → (Fin ↑k → Ω) → MeasureTheory.Measure Ω) →
          α → MeasureTheory.Measure (Fin K → Ω)
:=
fun {α} {Ω} [MeasurableSpace Ω] x x_1 x_2 =>
  Nat.brecOn (motive := fun x =>
    ((k : Fin x) → α → (Fin ↑k → Ω) → MeasureTheory.Measure Ω) →
      α → MeasureTheory.Measure (Fin x → Ω))
    x DPTheory.Paper17.adaptiveTranscript._f x_1 x_2
```

### `DPTheory.Paper17.poissonSubsampleRaw` (`def`, L17505)

```lean
def DPTheory.Paper17.poissonSubsampleRaw :
ℝ → (ℝ → ℝ) → ℝ → ℝ
:=
fun q f t => q * f t + (1 - q) * (1 - t)
```

### `DPTheory.Paper17.poissonSubsampleRawInv` (`def`, L17509)

```lean
def DPTheory.Paper17.poissonSubsampleRawInv :
ℝ → (ℝ → ℝ) → ℝ → ℝ
:=
fun q f t => sInf {u | u ∈ Set.Icc 0 1 ∧ DPTheory.Paper17.poissonSubsampleRaw q f u ≤ t}
```

### `DPTheory.Paper17.poissonSubsampleCurve` (`def`, L17513)

```lean
def DPTheory.Paper17.poissonSubsampleCurve :
ℝ → (ℝ → ℝ) → ℝ → ℝ
:=
fun q f t =>
  sSup
    {y |
      ∃ a b,
        a ≤ 0 ∧
          (∀ u ∈ Set.Icc 0 1,
              a * u + b ≤
                min (DPTheory.Paper17.poissonSubsampleRaw q f u)
                  (DPTheory.Paper17.poissonSubsampleRawInv q f u)) ∧
            y = a * t + b}
```

### `DPTheory.Paper17.alternatingTranscript` (`def`, L17873)

```lean
def DPTheory.Paper17.alternatingTranscript :
{α : Type u_1} →
  {Ω_sel : Type u_2} →
    {Ω_meas : Type u_3} →
      [inst : MeasurableSpace Ω_sel] →
        [inst_1 : MeasurableSpace Ω_meas] →
          (K : ℕ) →
            ((k : Fin K) → α → (Fin ↑k → Ω_sel × Ω_meas) → MeasureTheory.Measure Ω_sel) →
              ((k : Fin K) → α → (Fin ↑k → Ω_sel × Ω_meas) → Ω_sel → MeasureTheory.Measure Ω_meas) →
                α → MeasureTheory.Measure (Fin K → Ω_sel × Ω_meas)
:=
fun {α} {Ω_sel} {Ω_meas} [MeasurableSpace Ω_sel] [MeasurableSpace Ω_meas] x x_1 x_2 x_3 =>
  Nat.brecOn (motive := fun x =>
    ((k : Fin x) → α → (Fin ↑k → Ω_sel × Ω_meas) → MeasureTheory.Measure Ω_sel) →
      ((k : Fin x) → α → (Fin ↑k → Ω_sel × Ω_meas) → Ω_sel → MeasureTheory.Measure Ω_meas) →
        α → MeasureTheory.Measure (Fin x → Ω_sel × Ω_meas))
    x DPTheory.Paper17.alternatingTranscript._f x_1 x_2 x_3
```

### `DPTheory.Paper17.latentSimTranscript` (`def`, L17888)

```lean
def DPTheory.Paper17.latentSimTranscript :
{α : Type u_1} →
  {Ω_sel : Type u_2} →
    {Ω_meas : Type u_3} →
      [inst : MeasurableSpace Ω_sel] →
        [inst_1 : MeasurableSpace Ω_meas] →
          (K : ℕ) →
            ((k : Fin K) → (Fin ↑k → Ω_sel × Ω_meas) → ℝ → MeasureTheory.Measure Ω_sel) →
              ((k : Fin K) → α → (Fin ↑k → Ω_sel × Ω_meas) → Ω_sel → MeasureTheory.Measure Ω_meas) →
                α → (Fin K → ℝ) → MeasureTheory.Measure (Fin K → Ω_sel × Ω_meas)
:=
fun {α} {Ω_sel} {Ω_meas} [MeasurableSpace Ω_sel] [MeasurableSpace Ω_meas] x x_1 x_2 x_3 x_4 =>
  Nat.brecOn (motive := fun x =>
    ((k : Fin x) → (Fin ↑k → Ω_sel × Ω_meas) → ℝ → MeasureTheory.Measure Ω_sel) →
      ((k : Fin x) → α → (Fin ↑k → Ω_sel × Ω_meas) → Ω_sel → MeasureTheory.Measure Ω_meas) →
        α → (Fin x → ℝ) → MeasureTheory.Measure (Fin x → Ω_sel × Ω_meas))
    x DPTheory.Paper17.latentSimTranscript._f x_1 x_2 x_3 x_4
```

### `DPTheory.Paper17.centralFMeasure` (`def`, L18479)

```lean
def DPTheory.Paper17.centralFMeasure :
ℕ → ℕ → MeasureTheory.Measure ℝ
:=
fun p q =>
  MeasureTheory.Measure.map
    (fun z => DPTheory.Paper17.l2NormSq z.1 / ↑p / (DPTheory.Paper17.l2NormSq z.2 / ↑q))
    ((DPTheory.Paper17.gaussianVecMeasure 0 1).prod (DPTheory.Paper17.gaussianVecMeasure 0 1))
```

### `DPTheory.Paper17.householderMat` (`def`, L18556)

```lean
def DPTheory.Paper17.householderMat :
{d : ℕ} → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ
:=
fun {d} w =>
  if DPTheory.Paper17.l2NormSq w = 0 then 1
  else 1 - (2 / DPTheory.Paper17.l2NormSq w) • Matrix.of fun i j => w i * w j
```

### `DPTheory.Paper17.helmertHouseholder` (`def`, L19220)

```lean
def DPTheory.Paper17.helmertHouseholder :
(B : ℕ) → Matrix (Fin B) (Fin B) ℝ
:=
fun B =>
  if hB : 1 ≤ B then
    have e₀ := fun i => if i = ⟨0, hB⟩ then 1 else 0;
    have v := fun x => 1 / √↑B;
    DPTheory.Paper17.householderMat (e₀ - v)
  else 1
```

### `DPTheory.Paper17.smoothPrior1D` (`def`, L20438)

```lean
def DPTheory.Paper17.smoothPrior1D :
ℝ → (ℝ → ℝ) → MeasureTheory.Measure ℝ
:=
fun a p =>
  MeasureTheory.volume.withDensity fun t => ENNReal.ofReal (if t ∈ Set.Icc (-a) a then p t else 0)
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (341)

### `DPTheory.Paper17.stdNormalPDF_eq` (`theorem`, L188)

```lean
theorem DPTheory.Paper17.stdNormalPDF_eq :
∀ (x : ℝ), DPTheory.Paper17.stdNormalPDF x = (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)
```

### `DPTheory.Paper17.stdNormalPDF_pos` (`theorem`, L192)

```lean
theorem DPTheory.Paper17.stdNormalPDF_pos :
∀ (x : ℝ), 0 < DPTheory.Paper17.stdNormalPDF x
```

### `DPTheory.Paper17.stdNormalPDF_neg` (`theorem`, L195)

```lean
theorem DPTheory.Paper17.stdNormalPDF_neg :
∀ (x : ℝ), DPTheory.Paper17.stdNormalPDF (-x) = DPTheory.Paper17.stdNormalPDF x
```

### `DPTheory.Paper17.stdNormalPDF_continuous` (`theorem`, L198)

```lean
theorem DPTheory.Paper17.stdNormalPDF_continuous :
Continuous DPTheory.Paper17.stdNormalPDF
```

### `DPTheory.Paper17.stdNormalPDF_integrable` (`theorem`, L204)

```lean
theorem DPTheory.Paper17.stdNormalPDF_integrable :
MeasureTheory.Integrable DPTheory.Paper17.stdNormalPDF MeasureTheory.volume
```

### `DPTheory.Paper17.integral_stdNormalPDF` (`theorem`, L207)

```lean
theorem DPTheory.Paper17.integral_stdNormalPDF :
∫ (x : ℝ), DPTheory.Paper17.stdNormalPDF x = 1
```

### `DPTheory.Paper17.stdNormalCDF_eq_setIntegral` (`theorem`, L214)

```lean
theorem DPTheory.Paper17.stdNormalCDF_eq_setIntegral :
∀ (x : ℝ), DPTheory.Paper17.stdNormalCDF x = ∫ (t : ℝ) in Set.Iic x, DPTheory.Paper17.stdNormalPDF t
```

### `DPTheory.Paper17.stdNormalCDF_sub_eq_intervalIntegral` (`theorem`, L226)

```lean
theorem DPTheory.Paper17.stdNormalCDF_sub_eq_intervalIntegral :
∀ (a b : ℝ),
  DPTheory.Paper17.stdNormalCDF b - DPTheory.Paper17.stdNormalCDF a =
    ∫ (t : ℝ) in a..b, DPTheory.Paper17.stdNormalPDF t
```

### `DPTheory.Paper17.stdNormalCDF_nonneg` (`theorem`, L241)

```lean
theorem DPTheory.Paper17.stdNormalCDF_nonneg :
∀ (x : ℝ), 0 ≤ DPTheory.Paper17.stdNormalCDF x
```

### `DPTheory.Paper17.stdNormalCDF_le_one` (`theorem`, L244)

```lean
theorem DPTheory.Paper17.stdNormalCDF_le_one :
∀ (x : ℝ), DPTheory.Paper17.stdNormalCDF x ≤ 1
```

### `DPTheory.Paper17.stdNormalCDF_strictMono` (`theorem`, L251)

```lean
theorem DPTheory.Paper17.stdNormalCDF_strictMono :
StrictMono DPTheory.Paper17.stdNormalCDF
```

### `DPTheory.Paper17.stdNormalCDF_pos` (`theorem`, L265)

```lean
theorem DPTheory.Paper17.stdNormalCDF_pos :
∀ (x : ℝ), 0 < DPTheory.Paper17.stdNormalCDF x
```

### `DPTheory.Paper17.stdNormalCDF_lt_one` (`theorem`, L269)

```lean
theorem DPTheory.Paper17.stdNormalCDF_lt_one :
∀ (x : ℝ), DPTheory.Paper17.stdNormalCDF x < 1
```

### `DPTheory.Paper17.hasDerivAt_stdNormalCDF` (`theorem`, L273)

```lean
theorem DPTheory.Paper17.hasDerivAt_stdNormalCDF :
∀ (x : ℝ), HasDerivAt DPTheory.Paper17.stdNormalCDF (DPTheory.Paper17.stdNormalPDF x) x
```

### `DPTheory.Paper17.stdNormalCDF_continuous` (`theorem`, L285)

```lean
theorem DPTheory.Paper17.stdNormalCDF_continuous :
Continuous DPTheory.Paper17.stdNormalCDF
```

### `DPTheory.Paper17.stdNormalCDF_neg` (`theorem`, L288)

```lean
theorem DPTheory.Paper17.stdNormalCDF_neg :
∀ (x : ℝ), DPTheory.Paper17.stdNormalCDF (-x) = 1 - DPTheory.Paper17.stdNormalCDF x
```

### `DPTheory.Paper17.stdNormalCDF_zero` (`theorem`, L300)

```lean
theorem DPTheory.Paper17.stdNormalCDF_zero :
DPTheory.Paper17.stdNormalCDF 0 = 1 / 2
```

### `DPTheory.Paper17.stdNormalCDF_tendsto_atTop` (`theorem`, L305)

```lean
theorem DPTheory.Paper17.stdNormalCDF_tendsto_atTop :
Filter.Tendsto DPTheory.Paper17.stdNormalCDF Filter.atTop (nhds 1)
```

### `DPTheory.Paper17.stdNormalCDF_tendsto_atBot` (`theorem`, L327)

```lean
theorem DPTheory.Paper17.stdNormalCDF_tendsto_atBot :
Filter.Tendsto DPTheory.Paper17.stdNormalCDF Filter.atBot (nhds 0)
```

### `DPTheory.Paper17.stdNormalCDF_surjOn_Ioo` (`theorem`, L334)

```lean
theorem DPTheory.Paper17.stdNormalCDF_surjOn_Ioo :
Set.SurjOn DPTheory.Paper17.stdNormalCDF Set.univ (Set.Ioo 0 1)
```

### `DPTheory.Paper17.stdNormalCDF_stdNormalQuantile` (`theorem`, L359)

```lean
theorem DPTheory.Paper17.stdNormalCDF_stdNormalQuantile :
∀ {p : ℝ},
  p ∈ Set.Ioo 0 1 → DPTheory.Paper17.stdNormalCDF (DPTheory.Paper17.stdNormalQuantile p) = p
```

### `DPTheory.Paper17.stdNormalQuantile_stdNormalCDF` (`theorem`, L364)

```lean
theorem DPTheory.Paper17.stdNormalQuantile_stdNormalCDF :
∀ (x : ℝ), DPTheory.Paper17.stdNormalQuantile (DPTheory.Paper17.stdNormalCDF x) = x
```

### `DPTheory.Paper17.stdNormalQuantile_symm` (`theorem`, L368)

```lean
theorem DPTheory.Paper17.stdNormalQuantile_symm :
∀ {p : ℝ},
  p ∈ Set.Ioo 0 1 →
    DPTheory.Paper17.stdNormalQuantile (1 - p) = -DPTheory.Paper17.stdNormalQuantile p
```

### `DPTheory.Paper17.stdNormalQuantile_half` (`theorem`, L374)

```lean
theorem DPTheory.Paper17.stdNormalQuantile_half :
DPTheory.Paper17.stdNormalQuantile (1 / 2) = 0
```

### `DPTheory.Paper17.stdNormalQuantile_strictMonoOn` (`theorem`, L377)

```lean
theorem DPTheory.Paper17.stdNormalQuantile_strictMonoOn :
StrictMonoOn DPTheory.Paper17.stdNormalQuantile (Set.Ioo 0 1)
```

### `DPTheory.Paper17.coe_nnSq` (`theorem`, L388)

```lean
theorem DPTheory.Paper17.coe_nnSq :
∀ (σ : ℝ), ↑(DPTheory.Paper17.nnSq σ) = σ ^ 2
```

### `DPTheory.Paper17.nnSq_ne_zero` (`theorem`, L390)

```lean
theorem DPTheory.Paper17.nnSq_ne_zero :
∀ {σ : ℝ}, σ ≠ 0 → DPTheory.Paper17.nnSq σ ≠ 0
```

### `DPTheory.Paper17.gaussianReal_map_affine` (`theorem`, L395)

```lean
theorem DPTheory.Paper17.gaussianReal_map_affine :
∀ (μ : ℝ) (v : NNReal) (a b : ℝ),
  MeasureTheory.Measure.map (fun x => a * x + b) (ProbabilityTheory.gaussianReal μ v) =
    ProbabilityTheory.gaussianReal (a * μ + b) (DPTheory.Paper17.nnSq a * v)
```

### `DPTheory.Paper17.gaussianReal_Iic_eq_stdNormalCDF` (`theorem`, L403)

```lean
theorem DPTheory.Paper17.gaussianReal_Iic_eq_stdNormalCDF :
∀ (μ : ℝ) {v : NNReal},
  v ≠ 0 →
    ∀ (x : ℝ),
      ((ProbabilityTheory.gaussianReal μ v) (Set.Iic x)).toReal =
        DPTheory.Paper17.stdNormalCDF ((x - μ) / √↑v)
```

### `DPTheory.Paper17.tradeoffSet_nonempty'` (`theorem`, L425)

```lean
theorem DPTheory.Paper17.tradeoffSet_nonempty' :
∀ {β : Type u_1} [inst : MeasurableSpace β] (P Q : MeasureTheory.Measure β) {t : ℝ},
  0 ≤ t →
    {r |
        ∃ φ,
          Measurable φ ∧
            (∀ (x : β), 0 ≤ φ x ∧ φ x ≤ 1) ∧
              ∫ (x : β), φ x ∂P ≤ t ∧ r = 1 - ∫ (x : β), φ x ∂Q}.Nonempty
```

### `DPTheory.Paper17.tradeoffSet_bddBelow'` (`theorem`, L433)

```lean
theorem DPTheory.Paper17.tradeoffSet_bddBelow' :
∀ {β : Type u_1} [inst : MeasurableSpace β] (P Q : MeasureTheory.Measure β)
  [MeasureTheory.IsProbabilityMeasure Q] (t : ℝ),
  BddBelow
    {r |
      ∃ φ,
        Measurable φ ∧
          (∀ (x : β), 0 ≤ φ x ∧ φ x ≤ 1) ∧ ∫ (x : β), φ x ∂P ≤ t ∧ r = 1 - ∫ (x : β), φ x ∂Q}
```

### `DPTheory.Paper17.isValidTradeoff_gaussianTradeoff` (`theorem`, L452)

```lean
theorem DPTheory.Paper17.isValidTradeoff_gaussianTradeoff :
∀ (μ : ℝ), DPTheory.IsValidTradeoff (DPTheory.Paper17.gaussianTradeoff μ)
```

### `DPTheory.Paper17.tradeoffFn_eq_of_gaussian_llr` (`theorem`, L455)

```lean
theorem DPTheory.Paper17.tradeoffFn_eq_of_gaussian_llr :
∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] (P Q : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q] {μ : ℝ},
  0 < μ →
    ∀ {h : Ω → ℝ},
      Measurable h →
        MeasureTheory.Measure.map h Q = ProbabilityTheory.gaussianReal 0 1 →
          P.AbsolutelyContinuous Q →
            (P.rnDeriv Q =ᵐ[Q] fun ω => ENNReal.ofReal (Real.exp (μ * h ω - μ ^ 2 / 2))) →
              ∀ t ∈ Set.Ioo 0 1,
                DPTheory.tradeoffFn P Q t =
                  DPTheory.Paper17.stdNormalCDF (DPTheory.Paper17.stdNormalQuantile (1 - t) - μ)
```

### `DPTheory.Paper17.gaussianTradeoff_eq_cdf` (`theorem`, L606)

```lean
theorem DPTheory.Paper17.gaussianTradeoff_eq_cdf :
∀ {μ : ℝ},
  0 ≤ μ →
    ∀ {t : ℝ},
      t ∈ Set.Ioo 0 1 →
        DPTheory.Paper17.gaussianTradeoff μ t =
          DPTheory.Paper17.stdNormalCDF (DPTheory.Paper17.stdNormalQuantile (1 - t) - μ)
```

### `DPTheory.Paper17.gaussianTradeoff_zero_arg` (`theorem`, L625)

```lean
theorem DPTheory.Paper17.gaussianTradeoff_zero_arg :
∀ (μ : ℝ), DPTheory.Paper17.gaussianTradeoff μ 0 = 1
```

### `DPTheory.Paper17.gaussianTradeoff_one_arg` (`theorem`, L643)

```lean
theorem DPTheory.Paper17.gaussianTradeoff_one_arg :
∀ (μ : ℝ), DPTheory.Paper17.gaussianTradeoff μ 1 = 0
```

### `DPTheory.Paper17.gaussianTradeoff_one_sub_cdf` (`theorem`, L648)

```lean
theorem DPTheory.Paper17.gaussianTradeoff_one_sub_cdf :
∀ {μ : ℝ},
  0 ≤ μ →
    ∀ (x : ℝ),
      DPTheory.Paper17.gaussianTradeoff μ (1 - DPTheory.Paper17.stdNormalCDF x) =
        DPTheory.Paper17.stdNormalCDF (x - μ)
```

### `DPTheory.Paper17.gaussianTradeoff_antitone_mu` (`theorem`, L657)

```lean
theorem DPTheory.Paper17.gaussianTradeoff_antitone_mu :
∀ {μ₁ μ₂ : ℝ},
  0 ≤ μ₁ →
    μ₁ ≤ μ₂ →
      ∀ {t : ℝ},
        t ∈ Set.Icc 0 1 →
          DPTheory.Paper17.gaussianTradeoff μ₂ t ≤ DPTheory.Paper17.gaussianTradeoff μ₁ t
```

### `DPTheory.Paper17.gaussianTradeoff_symm` (`theorem`, L669)

```lean
theorem DPTheory.Paper17.gaussianTradeoff_symm :
∀ (μ t : ℝ),
  0 ≤ t →
    DPTheory.tradeoffFn (ProbabilityTheory.gaussianReal 0 1) (ProbabilityTheory.gaussianReal μ 1)
        t =
      DPTheory.Paper17.gaussianTradeoff μ t
```

### `DPTheory.Paper17.tradeoffFn_gaussianReal_eq` (`theorem`, L689)

```lean
theorem DPTheory.Paper17.tradeoffFn_gaussianReal_eq :
∀ (μ₁ μ₂ : ℝ) {v : NNReal},
  v ≠ 0 →
    ∀ {t : ℝ},
      0 ≤ t →
        DPTheory.tradeoffFn (ProbabilityTheory.gaussianReal μ₁ v)
            (ProbabilityTheory.gaussianReal μ₂ v) t =
          DPTheory.Paper17.gaussianTradeoff (|μ₁ - μ₂| / √↑v) t
```

### `DPTheory.Paper17.exp_div_one_add_exp_mem_Ioo` (`theorem`, L760)

```lean
theorem DPTheory.Paper17.exp_div_one_add_exp_mem_Ioo :
∀ (ε₀ : ℝ), Real.exp ε₀ / (1 + Real.exp ε₀) ∈ Set.Ioo 0 1
```

### `DPTheory.Paper17.pureDPToGDP_nonneg` (`theorem`, L767)

```lean
theorem DPTheory.Paper17.pureDPToGDP_nonneg :
∀ {ε₀ : ℝ}, 0 ≤ ε₀ → 0 ≤ DPTheory.Paper17.pureDPToGDP ε₀
```

### `DPTheory.Paper17.disk_in_square_gaussian` (`theorem`, L779)

```lean
theorem DPTheory.Paper17.disk_in_square_gaussian :
∀ {z : ℝ}, 0 ≤ z → 1 - Real.exp (-z ^ 2 / 2) ≤ (2 * DPTheory.Paper17.stdNormalCDF z - 1) ^ 2
```

### `DPTheory.Paper17.pureDPToGDP_le` (`theorem`, L892)

```lean
theorem DPTheory.Paper17.pureDPToGDP_le :
∀ {ε₀ : ℝ}, 0 ≤ ε₀ → DPTheory.Paper17.pureDPToGDP ε₀ ≤ √(Real.pi / 2) * ε₀
```

### `DPTheory.Paper17.gaussianTradeoff_le_epsDeltaSymTradeoff_iff` (`theorem`, L994)

```lean
theorem DPTheory.Paper17.gaussianTradeoff_le_epsDeltaSymTradeoff_iff :
∀ (ε₀ : ℝ) {μ : ℝ},
  0 ≤ μ →
    ((∀ t ∈ Set.Icc 0 1,
        DPTheory.Paper17.gaussianTradeoff μ t ≤ DPTheory.epsDeltaSymTradeoff ε₀ 0 t) ↔
      DPTheory.Paper17.pureDPToGDP ε₀ ≤ μ)
```

### `DPTheory.Paper17.ProbPureDP.toProbFDP_gaussian` (`theorem`, L1095)

```lean
theorem DPTheory.Paper17.ProbPureDP.toProbFDP_gaussian :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {M : α → MeasureTheory.Measure β}
  {Adj : α → α → Prop},
  (∀ (x y : α), Adj x y → Adj y x) →
    ∀ {ε₀ : ℝ},
      DPTheory.ProbPureDP M Adj ε₀ →
        DPTheory.ProbFDP M Adj
            (DPTheory.Paper17.gaussianTradeoff (DPTheory.Paper17.pureDPToGDP ε₀)) ∧
          DPTheory.ProbFDP M Adj (DPTheory.Paper17.gaussianTradeoff (√(Real.pi / 2) * ε₀))
```

### `DPTheory.Paper17.l2NormSq_nonneg` (`theorem`, L1135)

```lean
theorem DPTheory.Paper17.l2NormSq_nonneg :
∀ {m : ℕ} (v : Fin m → ℝ), 0 ≤ DPTheory.Paper17.l2NormSq v
```

### `DPTheory.Paper17.l2Norm_nonneg` (`theorem`, L1138)

```lean
theorem DPTheory.Paper17.l2Norm_nonneg :
∀ {m : ℕ} (v : Fin m → ℝ), 0 ≤ DPTheory.Paper17.l2Norm v
```

### `DPTheory.Paper17.l2Norm_sq` (`theorem`, L1141)

```lean
theorem DPTheory.Paper17.l2Norm_sq :
∀ {m : ℕ} (v : Fin m → ℝ), DPTheory.Paper17.l2Norm v ^ 2 = DPTheory.Paper17.l2NormSq v
```

### `DPTheory.Paper17.l2NormSq_zero` (`theorem`, L1144)

```lean
theorem DPTheory.Paper17.l2NormSq_zero :
∀ {m : ℕ}, DPTheory.Paper17.l2NormSq 0 = 0
```

### `DPTheory.Paper17.l2Norm_zero` (`theorem`, L1147)

```lean
theorem DPTheory.Paper17.l2Norm_zero :
∀ {m : ℕ}, DPTheory.Paper17.l2Norm 0 = 0
```

### `DPTheory.Paper17.l2NormSq_eq_zero_iff` (`theorem`, L1150)

```lean
theorem DPTheory.Paper17.l2NormSq_eq_zero_iff :
∀ {m : ℕ} (v : Fin m → ℝ), DPTheory.Paper17.l2NormSq v = 0 ↔ v = 0
```

### `DPTheory.Paper17.l2Norm_eq_zero_iff` (`theorem`, L1159)

```lean
theorem DPTheory.Paper17.l2Norm_eq_zero_iff :
∀ {m : ℕ} (v : Fin m → ℝ), DPTheory.Paper17.l2Norm v = 0 ↔ v = 0
```

### `DPTheory.Paper17.l2NormSq_smul` (`theorem`, L1162)

```lean
theorem DPTheory.Paper17.l2NormSq_smul :
∀ {m : ℕ} (a : ℝ) (v : Fin m → ℝ),
  (DPTheory.Paper17.l2NormSq fun j => a * v j) = a ^ 2 * DPTheory.Paper17.l2NormSq v
```

### `DPTheory.Paper17.l2Norm_smul` (`theorem`, L1168)

```lean
theorem DPTheory.Paper17.l2Norm_smul :
∀ {m : ℕ} (a : ℝ) (v : Fin m → ℝ),
  (DPTheory.Paper17.l2Norm fun j => a * v j) = |a| * DPTheory.Paper17.l2Norm v
```

### `DPTheory.Paper17.l2NormSq_neg` (`theorem`, L1173)

```lean
theorem DPTheory.Paper17.l2NormSq_neg :
∀ {m : ℕ} (v : Fin m → ℝ), DPTheory.Paper17.l2NormSq (-v) = DPTheory.Paper17.l2NormSq v
```

### `DPTheory.Paper17.dotProd_self` (`theorem`, L1176)

```lean
theorem DPTheory.Paper17.dotProd_self :
∀ {m : ℕ} (v : Fin m → ℝ), DPTheory.Paper17.dotProd v v = DPTheory.Paper17.l2NormSq v
```

### `DPTheory.Paper17.dotProd_comm` (`theorem`, L1180)

```lean
theorem DPTheory.Paper17.dotProd_comm :
∀ {m : ℕ} (u v : Fin m → ℝ), DPTheory.Paper17.dotProd u v = DPTheory.Paper17.dotProd v u
```

### `DPTheory.Paper17.dotProd_sq_le` (`theorem`, L1183)

```lean
theorem DPTheory.Paper17.dotProd_sq_le :
∀ {m : ℕ} (u v : Fin m → ℝ),
  DPTheory.Paper17.dotProd u v ^ 2 ≤ DPTheory.Paper17.l2NormSq u * DPTheory.Paper17.l2NormSq v
```

### `DPTheory.Paper17.abs_dotProd_le` (`theorem`, L1187)

```lean
theorem DPTheory.Paper17.abs_dotProd_le :
∀ {m : ℕ} (u v : Fin m → ℝ),
  |DPTheory.Paper17.dotProd u v| ≤ DPTheory.Paper17.l2Norm u * DPTheory.Paper17.l2Norm v
```

### `DPTheory.Paper17.l2Norm_add_le` (`theorem`, L1194)

```lean
theorem DPTheory.Paper17.l2Norm_add_le :
∀ {m : ℕ} (u v : Fin m → ℝ),
  DPTheory.Paper17.l2Norm (u + v) ≤ DPTheory.Paper17.l2Norm u + DPTheory.Paper17.l2Norm v
```

### `DPTheory.Paper17.l2Norm_sub_le` (`theorem`, L1211)

```lean
theorem DPTheory.Paper17.l2Norm_sub_le :
∀ {m : ℕ} (u v : Fin m → ℝ),
  DPTheory.Paper17.l2Norm (u - v) ≤ DPTheory.Paper17.l2Norm u + DPTheory.Paper17.l2Norm v
```

### `DPTheory.Paper17.l2Norm_clipL2_le` (`theorem`, L1222)

```lean
theorem DPTheory.Paper17.l2Norm_clipL2_le :
∀ {m : ℕ} {c : ℝ},
  0 ≤ c → ∀ (v : Fin m → ℝ), DPTheory.Paper17.l2Norm (DPTheory.Paper17.clipL2 c v) ≤ c
```

### `DPTheory.Paper17.constant_centering_addRemove_at_most_2x` (`theorem`, L1233)

```lean
theorem DPTheory.Paper17.constant_centering_addRemove_at_most_2x :
∀ (μ : ℝ), 1 / 2 ≤ max |0 - μ| |1 - μ|
```

### `DPTheory.Paper17.constant_centering_replace_zero_gain` (`theorem`, L1246)

```lean
theorem DPTheory.Paper17.constant_centering_replace_zero_gain :
∀ {X : Type u_1} (φ : X → ℝ) (μ : ℝ) (x x' : X), φ x - μ - (φ x' - μ) = φ x - φ x'
```

### `DPTheory.Paper17.coe_nnL2NormSq` (`theorem`, L1258)

```lean
theorem DPTheory.Paper17.coe_nnL2NormSq :
∀ {m : ℕ} (u : Fin m → ℝ), ↑(DPTheory.Paper17.nnL2NormSq u) = DPTheory.Paper17.l2NormSq u
```

### `DPTheory.Paper17.isProb_map` (`theorem`, L1260)

```lean
theorem DPTheory.Paper17.isProb_map :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace α] [inst_1 : MeasurableSpace β]
  {μ : MeasureTheory.Measure α} [MeasureTheory.IsProbabilityMeasure μ] {f : α → β},
  Measurable f → MeasureTheory.IsProbabilityMeasure (MeasureTheory.Measure.map f μ)
```

### `DPTheory.Paper17.filter_budget_telescoping` (`theorem`, L1266)

```lean
theorem DPTheory.Paper17.filter_budget_telescoping :
∀ {K : ℕ} {Γ : ℝ},
  0 ≤ Γ →
    ∀ (B : Fin (K + 1) → ℝ) (c : Fin K → ℝ),
      B 0 = Γ →
        (∀ (k : Fin K), 0 ≤ c k ∧ c k ≤ B k.castSucc) →
          (∀ (k : Fin K), B k.succ = √(B k.castSucc ^ 2 - c k ^ 2)) → ∑ k, c k ^ 2 ≤ Γ ^ 2
```

### `DPTheory.Paper17.pathwise_sensitivity_addRemove` (`theorem`, L1325)

```lean
theorem DPTheory.Paper17.pathwise_sensitivity_addRemove :
∀ {K m n : ℕ},
  0 < n →
    ∀ {Γ : ℝ} (Δ : Fin K → Fin m → ℝ) (c : Fin K → ℝ),
      (∀ (k : Fin K), DPTheory.Paper17.l2Norm (Δ k) ≤ c k / ↑n) →
        ∑ k, c k ^ 2 ≤ Γ ^ 2 → ∑ k, DPTheory.Paper17.l2NormSq (Δ k) ≤ (Γ / ↑n) ^ 2
```

### `DPTheory.Paper17.pathwise_sensitivity_replace` (`theorem`, L1345)

```lean
theorem DPTheory.Paper17.pathwise_sensitivity_replace :
∀ {K m n : ℕ},
  0 < n →
    ∀ {Γ : ℝ} (Δ : Fin K → Fin m → ℝ) (c₁ c₂ : Fin K → ℝ),
      (∀ (k : Fin K), DPTheory.Paper17.l2Norm (Δ k) ≤ (c₁ k + c₂ k) / ↑n) →
        ∑ k, c₁ k ^ 2 ≤ Γ ^ 2 →
          ∑ k, c₂ k ^ 2 ≤ Γ ^ 2 → ∑ k, DPTheory.Paper17.l2NormSq (Δ k) ≤ (2 * Γ / ↑n) ^ 2
```

### `DPTheory.Paper17.bandMF_norm_sq_eq` (`theorem`, L1400)

```lean
theorem DPTheory.Paper17.bandMF_norm_sq_eq :
∀ {K m b : ℕ} {C : Fin K → Fin K → ℝ} {Δ : Fin K → Fin m → ℝ},
  DPTheory.Paper17.IsBBandedLowerTri b C →
    DPTheory.Paper17.IsBMinSep b Δ →
      ∑ i, DPTheory.Paper17.l2NormSq (DPTheory.Paper17.matApply C Δ i) =
        ∑ j, DPTheory.Paper17.colNormSq C j * DPTheory.Paper17.l2NormSq (Δ j)
```

### `DPTheory.Paper17.bandMF_restrictedStrategyNorm_le` (`theorem`, L1442)

```lean
theorem DPTheory.Paper17.bandMF_restrictedStrategyNorm_le :
∀ {K m b : ℕ} {C : Fin K → Fin K → ℝ} {Δ : Fin K → Fin m → ℝ} {M : ℝ},
  DPTheory.Paper17.IsBBandedLowerTri b C →
    DPTheory.Paper17.IsBMinSep b Δ →
      (∀ (j : Fin K), DPTheory.Paper17.colNormSq C j ≤ M ^ 2) →
        ∑ i, DPTheory.Paper17.l2NormSq (DPTheory.Paper17.matApply C Δ i) ≤
          M ^ 2 * ∑ j, DPTheory.Paper17.l2NormSq (Δ j)
```

### `DPTheory.Paper17.bandMF_norm_attained` (`theorem`, L1453)

```lean
theorem DPTheory.Paper17.bandMF_norm_attained :
∀ {K m b : ℕ} (hm : 0 < m) (C : Fin K → Fin K → ℝ) (jStar : Fin K),
  have Δ := fun j r => if j = jStar ∧ r = ⟨0, hm⟩ then 1 else 0;
  DPTheory.Paper17.IsBMinSep b Δ ∧
    ∑ j, DPTheory.Paper17.l2NormSq (Δ j) = 1 ∧
      ∑ i, DPTheory.Paper17.l2NormSq (DPTheory.Paper17.matApply C Δ i) =
        DPTheory.Paper17.colNormSq C jStar
```

### `DPTheory.Paper17.bandMF_b2_example` (`theorem`, L1491)

```lean
theorem DPTheory.Paper17.bandMF_b2_example :
have C := fun i j => if ↑j ≤ ↑i then 1 else 0;
have Δ := fun j x => if j = 0 then 1 else 0;
DPTheory.Paper17.IsBBandedLowerTri 2 C ∧
  DPTheory.Paper17.IsBMinSep 2 Δ ∧
    √(∑ i, DPTheory.Paper17.l2NormSq (DPTheory.Paper17.matApply C Δ i)) = √2 ∧
      √(DPTheory.Paper17.colNormSq C 0) = √2 ∧ 1 < √2
```

### `DPTheory.Paper17.instIsProbabilityMeasureGaussianVecMeasure` (`theorem`, L1523)

```lean
theorem DPTheory.Paper17.instIsProbabilityMeasureGaussianVecMeasure :
∀ {m : ℕ} (μ : Fin m → ℝ) (v : NNReal),
  MeasureTheory.IsProbabilityMeasure (DPTheory.Paper17.gaussianVecMeasure μ v)
```

### `DPTheory.Paper17.gaussianVecMeasure_map_dotProd` (`theorem`, L1528)

```lean
theorem DPTheory.Paper17.gaussianVecMeasure_map_dotProd :
∀ {m : ℕ} (u μ : Fin m → ℝ) (v : NNReal),
  MeasureTheory.Measure.map (fun x => DPTheory.Paper17.dotProd u x)
      (DPTheory.Paper17.gaussianVecMeasure μ v) =
    ProbabilityTheory.gaussianReal (DPTheory.Paper17.dotProd u μ)
      (DPTheory.Paper17.nnL2NormSq u * v)
```

### `DPTheory.Paper17.lintegral_pi_prod` (`theorem`, L1574)

```lean
theorem DPTheory.Paper17.lintegral_pi_prod :
∀ {m : ℕ} {μ : Fin m → MeasureTheory.Measure ℝ}
  [∀ (j : Fin m), MeasureTheory.IsProbabilityMeasure (μ j)] (f : Fin m → ℝ → ENNReal),
  (∀ (j : Fin m), Measurable (f j)) →
    ∫⁻ (x : Fin m → ℝ), ∏ j, f j (x j) ∂MeasureTheory.Measure.pi μ = ∏ j, ∫⁻ (y : ℝ), f j y ∂μ j
```

### `DPTheory.Paper17.gaussianVecMeasure_ac_and_rnDeriv` (`theorem`, L1596)

```lean
theorem DPTheory.Paper17.gaussianVecMeasure_ac_and_rnDeriv :
∀ {m : ℕ} (μ₁ μ₂ : Fin m → ℝ) {v : NNReal},
  v ≠ 0 →
    (DPTheory.Paper17.gaussianVecMeasure μ₁ v).AbsolutelyContinuous
        (DPTheory.Paper17.gaussianVecMeasure μ₂ v) ∧
      (DPTheory.Paper17.gaussianVecMeasure μ₁ v).rnDeriv
          (DPTheory.Paper17.gaussianVecMeasure μ₂ v) =ᵐ[DPTheory.Paper17.gaussianVecMeasure μ₂ v]
        fun x =>
        ENNReal.ofReal
          (Real.exp
            (DPTheory.Paper17.dotProd (μ₁ - μ₂) (x - μ₂) / ↑v -
              DPTheory.Paper17.l2NormSq (μ₁ - μ₂) / (2 * ↑v)))
```

### `DPTheory.Paper17.tradeoffFn_gaussianVecMeasure_eq` (`theorem`, L1665)

```lean
theorem DPTheory.Paper17.tradeoffFn_gaussianVecMeasure_eq :
∀ {m : ℕ} (μ₁ μ₂ : Fin m → ℝ) {v : NNReal},
  v ≠ 0 →
    ∀ {t : ℝ},
      t ∈ Set.Icc 0 1 →
        DPTheory.tradeoffFn (DPTheory.Paper17.gaussianVecMeasure μ₁ v)
            (DPTheory.Paper17.gaussianVecMeasure μ₂ v) t =
          DPTheory.Paper17.gaussianTradeoff (DPTheory.Paper17.l2Norm (μ₁ - μ₂) / √↑v) t
```

### `DPTheory.Paper17.gaussianVecMech_probFDP` (`theorem`, L1757)

```lean
theorem DPTheory.Paper17.gaussianVecMech_probFDP :
∀ {α : Type u_1} {m : ℕ} {Adj : α → α → Prop} (q : α → Fin m → ℝ) {Δ σ : ℝ},
  0 ≤ Δ →
    0 < σ →
      (∀ (x y : α), Adj x y → DPTheory.Paper17.l2Norm (q y - q x) ≤ Δ) →
        DPTheory.ProbFDP
          (fun x => DPTheory.Paper17.gaussianVecMeasure (q x) (DPTheory.Paper17.nnSq σ)) Adj
          (DPTheory.Paper17.gaussianTradeoff (Δ / σ))
```

### `DPTheory.Paper17.measurable_prefixHist` (`theorem`, L1779)

```lean
theorem DPTheory.Paper17.measurable_prefixHist :
∀ {K : ℕ} (k : Fin K), Measurable (DPTheory.Paper17.prefixHist k)
```

### `DPTheory.Paper17.measurable_adaptiveGaussStep` (`theorem`, L1794)

```lean
theorem DPTheory.Paper17.measurable_adaptiveGaussStep :
∀ (σ : ℝ) (K : ℕ) (qLast : (Fin K → ℝ) → ℝ),
  Measurable qLast →
    Measurable fun h =>
      MeasureTheory.Measure.map (fun z => Fin.snoc h z)
        (ProbabilityTheory.gaussianReal (qLast h) (DPTheory.Paper17.nnSq σ))
```

### `DPTheory.Paper17.isProbabilityMeasure_adaptiveGaussKernel` (`theorem`, L1845)

```lean
theorem DPTheory.Paper17.isProbabilityMeasure_adaptiveGaussKernel :
∀ {α : Type u_1} (σ : ℝ) (K : ℕ) (q : (k : Fin K) → α → (Fin ↑k → ℝ) → ℝ),
  (∀ (k : Fin K) (x : α), Measurable (q k x)) →
    ∀ (x : α), MeasureTheory.IsProbabilityMeasure (DPTheory.Paper17.adaptiveGaussKernel σ K q x)
```

### `DPTheory.Paper17.adaptiveQuadVar_nonneg` (`theorem`, L1879)

```lean
theorem DPTheory.Paper17.adaptiveQuadVar_nonneg :
∀ {α : Type u_1} (σ : ℝ) (K : ℕ) (q : (k : Fin K) → α → (Fin ↑k → ℝ) → ℝ) (x y : α)
  (traj : Fin K → ℝ), 0 ≤ DPTheory.Paper17.adaptiveQuadVar σ K q x y traj
```

### `DPTheory.Paper17.prefixHist_finSnoc_castSucc` (`theorem`, L1884)

```lean
theorem DPTheory.Paper17.prefixHist_finSnoc_castSucc :
∀ {K : ℕ} (h : Fin K → ℝ) (z : ℝ) (k : Fin K),
  DPTheory.Paper17.prefixHist k.castSucc (Fin.snoc h z) = DPTheory.Paper17.prefixHist k h
```

### `DPTheory.Paper17.prefixHist_finSnoc_last` (`theorem`, L1889)

```lean
theorem DPTheory.Paper17.prefixHist_finSnoc_last :
∀ {K : ℕ} (h : Fin K → ℝ) (z : ℝ), DPTheory.Paper17.prefixHist (Fin.last K) (Fin.snoc h z) = h
```

### `DPTheory.Paper17.adaptiveGaussKernel_eq_withDensity` (`theorem`, L1894)

```lean
theorem DPTheory.Paper17.adaptiveGaussKernel_eq_withDensity :
∀ {α : Type u_1} {σ : ℝ},
  0 < σ →
    ∀ (K : ℕ) (q : (k : Fin K) → α → (Fin ↑k → ℝ) → ℝ),
      (∀ (k : Fin K) (z : α), Measurable (q k z)) →
        ∀ (x y : α),
          DPTheory.Paper17.adaptiveGaussKernel σ K q x =
            (DPTheory.Paper17.adaptiveGaussKernel σ K q y).withDensity fun traj =>
              ENNReal.ofReal
                (Real.exp
                  (DPTheory.Paper17.adaptiveMartingale σ K q x y traj -
                    DPTheory.Paper17.adaptiveQuadVar σ K q x y traj / 2))
```

### `DPTheory.Paper17.adaptiveGaussKernel_complex_martingale` (`theorem`, L2029)

```lean
theorem DPTheory.Paper17.adaptiveGaussKernel_complex_martingale :
∀ {α : Type u_1} {σ : ℝ},
  0 < σ →
    ∀ (K : ℕ) (q : (k : Fin K) → α → (Fin ↑k → ℝ) → ℝ),
      (∀ (k : Fin K) (z : α), Measurable (q k z)) →
        ∀ (x y : α) {μ : ℝ},
          (∀ (traj : Fin K → ℝ), DPTheory.Paper17.adaptiveQuadVar σ K q x y traj ≤ μ ^ 2) →
            ∀ (t : ℝ),
              ∫ (traj : Fin K → ℝ),
                  Complex.exp
                    (Complex.I * ↑t * ↑(DPTheory.Paper17.adaptiveMartingale σ K q x y traj) +
                      ↑(t ^ 2 / 2) *
                        ↑(DPTheory.Paper17.adaptiveQuadVar σ K q x y
                            traj)) ∂DPTheory.Paper17.adaptiveGaussKernel σ K q y =
                1
```

### `DPTheory.Paper17.theorem1_part1_adaptiveGaussFilter_probFDP` (`theorem`, L2282)

```lean
theorem DPTheory.Paper17.theorem1_part1_adaptiveGaussFilter_probFDP :
∀ {α : Type u_1} {Adj : α → α → Prop} {σ μ : ℝ},
  0 < σ →
    0 ≤ μ →
      ∀ (K : ℕ) (q : (k : Fin K) → α → (Fin ↑k → ℝ) → ℝ),
        (∀ (k : Fin K) (z : α), Measurable (q k z)) →
          (∀ (x y : α),
              Adj x y →
                ∀ (traj : Fin K → ℝ), DPTheory.Paper17.adaptiveQuadVar σ K q x y traj ≤ μ ^ 2) →
            DPTheory.ProbFDP (DPTheory.Paper17.adaptiveGaussKernel σ K q) Adj
              (DPTheory.Paper17.gaussianTradeoff μ)
```

### `DPTheory.Paper17.tradeoffFn_bind_ge_of_pointwise` (`theorem`, L2569)

```lean
theorem DPTheory.Paper17.tradeoffFn_bind_ge_of_pointwise :
∀ {Ω : Type u_1} {β : Type u_2} [inst : MeasurableSpace Ω] [inst_1 : MeasurableSpace β]
  (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
  {K₁ K₂ : Ω → MeasureTheory.Measure β},
  Measurable K₁ →
    Measurable K₂ →
      ∀ [∀ (w : Ω), MeasureTheory.IsProbabilityMeasure (K₁ w)]
        [∀ (w : Ω), MeasureTheory.IsProbabilityMeasure (K₂ w)] {f : ℝ → ℝ},
        DPTheory.IsValidTradeoff f →
          ContinuousOn f (Set.Icc 0 1) →
            (∀ (w : Ω), ∀ t ∈ Set.Icc 0 1, f t ≤ DPTheory.tradeoffFn (K₁ w) (K₂ w) t) →
              ∀ {t : ℝ}, t ∈ Set.Icc 0 1 → f t ≤ DPTheory.tradeoffFn (μ.bind K₁) (μ.bind K₂) t
```

### `DPTheory.Paper17.continuousOn_gaussianTradeoff` (`theorem`, L2670)

```lean
theorem DPTheory.Paper17.continuousOn_gaussianTradeoff :
∀ {μ : ℝ}, 0 ≤ μ → ContinuousOn (DPTheory.Paper17.gaussianTradeoff μ) (Set.Icc 0 1)
```

### `DPTheory.Paper17.ProbFDP.postprocess_map` (`theorem`, L2749)

```lean
theorem DPTheory.Paper17.ProbFDP.postprocess_map :
∀ {α : Type u_1} {β : Type u_2} {γ : Type u_3} [inst : MeasurableSpace β]
  [inst_1 : MeasurableSpace γ] {M : α → MeasureTheory.Measure β} {Adj : α → α → Prop} {f : ℝ → ℝ},
  DPTheory.ProbFDP M Adj f →
    ∀ {g : β → γ},
      Measurable g → DPTheory.ProbFDP (fun x => MeasureTheory.Measure.map g (M x)) Adj f
```

### `DPTheory.Paper17.ProbFDP.postprocess_bind` (`theorem`, L2757)

```lean
theorem DPTheory.Paper17.ProbFDP.postprocess_bind :
∀ {α : Type u_1} {β : Type u_2} {γ : Type u_3} [inst : MeasurableSpace β]
  [inst_1 : MeasurableSpace γ] {M : α → MeasureTheory.Measure β} {Adj : α → α → Prop} {f : ℝ → ℝ},
  DPTheory.ProbFDP M Adj f →
    ∀ {K : β → MeasureTheory.Measure γ},
      Measurable K →
        ∀ [∀ (b : β), MeasureTheory.IsProbabilityMeasure (K b)],
          DPTheory.ProbFDP (fun x => (M x).bind K) Adj f
```

### `DPTheory.Paper17.poisson_subsample_tradeoff_ge` (`theorem`, L2767)

```lean
theorem DPTheory.Paper17.poisson_subsample_tradeoff_ge :
∀ {β : Type u_1} [inst : MeasurableSpace β] (P Q : MeasureTheory.Measure β)
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q] {f : ℝ → ℝ},
  (∀ t ∈ Set.Icc 0 1, f t ≤ DPTheory.tradeoffFn Q P t) →
    ∀ {q : ℝ},
      q ∈ Set.Icc 0 1 →
        ∀ {t : ℝ},
          t ∈ Set.Icc 0 1 →
            q * f t + (1 - q) * (1 - t) ≤
              DPTheory.tradeoffFn Q (ENNReal.ofReal q • P + ENNReal.ofReal (1 - q) • Q) t
```

### `DPTheory.Paper17.theorem1_part3_sampleSplit_replace_probFDP` (`theorem`, L2811)

```lean
theorem DPTheory.Paper17.theorem1_part3_sampleSplit_replace_probFDP :
∀ {X : Type u_1} {W : Type u_2} {Y : Type u_3} [inst : DecidableEq X] [inst_1 : MeasurableSpace W]
  [inst_2 : MeasurableSpace Y] (n_sel n_inf : ℕ) (M_sel : (Fin n_sel → X) → MeasureTheory.Measure W)
  (M_inf : W → (Fin n_inf → X) → MeasureTheory.Measure Y),
  (∀ (d : Fin n_inf → X), Measurable fun w => M_inf w d) →
    ∀ {f : ℝ → ℝ},
      ContinuousOn f (Set.Icc 0 1) →
        DPTheory.ProbFDP M_sel DPTheory.HammingAdj f →
          (∀ (w : W), DPTheory.ProbFDP (M_inf w) DPTheory.HammingAdj f) →
            have splitSel := fun D i => D (Fin.castAdd n_inf i);
            have splitInf := fun D j => D (Fin.natAdd n_sel j);
            have M_joint := fun D => (M_sel (splitSel D)).bind fun w => M_inf w (splitInf D);
            DPTheory.ProbFDP M_joint DPTheory.HammingAdj f
```

### `DPTheory.Paper17.theorem1_part3_sampleSplit_addRemove_probFDP` (`theorem`, L2923)

```lean
theorem DPTheory.Paper17.theorem1_part3_sampleSplit_addRemove_probFDP :
∀ {X : Type u_1} {W : Type u_2} {Y : Type u_3} [inst : MeasurableSpace W]
  [inst_1 : MeasurableSpace Y] (inInf : X → Bool) (M_sel : Multiset X → MeasureTheory.Measure W)
  (M_inf : W → Multiset X → MeasureTheory.Measure Y),
  (∀ (d : Multiset X), Measurable fun w => M_inf w d) →
    ∀ {f : ℝ → ℝ},
      ContinuousOn f (Set.Icc 0 1) →
        DPTheory.ProbFDP M_sel DPTheory.AddRemoveAdj f →
          (∀ (w : W), DPTheory.ProbFDP (M_inf w) DPTheory.AddRemoveAdj f) →
            have splitSel := fun D => Multiset.filter (fun x => (!inInf x) = true) D;
            have splitInf := fun D => Multiset.filter (fun x => inInf x = true) D;
            have M_joint := fun D => (M_sel (splitSel D)).bind fun w => M_inf w (splitInf D);
            DPTheory.ProbFDP M_joint DPTheory.AddRemoveAdj f
```

### `DPTheory.Paper17.theorem1_part3_zeroEpsEnsemble_probFDP` (`theorem`, L2998)

```lean
theorem DPTheory.Paper17.theorem1_part3_zeroEpsEnsemble_probFDP :
∀ {α : Type u_1} {Y : Type u_2} {Z : Type u_3} [inst : MeasurableSpace Y]
  [inst_1 : MeasurableSpace Z] {M : α → MeasureTheory.Measure Y} {Adj : α → α → Prop} {f : ℝ → ℝ},
  DPTheory.ProbFDP M Adj f →
    ∀ (ensembleKernel : Y → MeasureTheory.Measure Z),
      Measurable ensembleKernel →
        ∀ [∀ (y : Y), MeasureTheory.IsProbabilityMeasure (ensembleKernel y)],
          DPTheory.ProbFDP (fun D => (M D).bind ensembleKernel) Adj f
```

### `DPTheory.Paper17.sampleVar_nonneg` (`theorem`, L3047)

```lean
theorem DPTheory.Paper17.sampleVar_nonneg :
∀ {B : ℕ}, 2 ≤ B → ∀ (g : Fin B → ℝ), 0 ≤ DPTheory.Paper17.sampleVar g
```

### `DPTheory.Paper17.quadForm_sBet_eq_sampleVar` (`theorem`, L3054)

```lean
theorem DPTheory.Paper17.quadForm_sBet_eq_sampleVar :
∀ {B p : ℕ} (θhat : Fin B → Fin p → ℝ) (c : Fin p → ℝ),
  DPTheory.Paper17.quadForm (DPTheory.Paper17.sBet θhat) c =
    DPTheory.Paper17.sampleVar fun b => DPTheory.Paper17.dotProd c (θhat b)
```

### `DPTheory.Paper17.sBet_shift_invariant` (`theorem`, L3092)

```lean
theorem DPTheory.Paper17.sBet_shift_invariant :
∀ {B p : ℕ},
  0 < B →
    ∀ (θhat : Fin B → Fin p → ℝ) (u : Fin p → ℝ),
      (DPTheory.Paper17.ensembleMean fun b => θhat b + u) = DPTheory.Paper17.ensembleMean θhat + u ∧
        (DPTheory.Paper17.sBet fun b => θhat b + u) = DPTheory.Paper17.sBet θhat
```

### `DPTheory.Paper17.studentPivot_smul_pos` (`theorem`, L3113)

```lean
theorem DPTheory.Paper17.studentPivot_smul_pos :
∀ {B p : ℕ},
  2 ≤ B →
    ∀ {a : ℝ},
      0 < a →
        ∀ (θhat : Fin B → Fin p → ℝ) (c : Fin p → ℝ),
          DPTheory.Paper17.studentPivot (fun b i => a * θhat b i) 0 c =
            DPTheory.Paper17.studentPivot θhat 0 c
```

### `DPTheory.Paper17.cov_U0_eq_Vtot_sub_SigmaPerp` (`theorem`, L3151)

```lean
theorem DPTheory.Paper17.cov_U0_eq_Vtot_sub_SigmaPerp :
∀ {p : ℕ} (V_samp_par SigmaPerp V_DP : Fin p → Fin p → ℝ),
  have V_samp := fun i j => V_samp_par i j + SigmaPerp i j;
  have V_tot := fun i j => V_samp i j + V_DP i j;
  ∀ (c : Fin p → ℝ),
    DPTheory.Paper17.quadForm (fun i j => V_samp_par i j + V_DP i j) c =
      DPTheory.Paper17.quadForm V_tot c - DPTheory.Paper17.quadForm SigmaPerp c
```

### `DPTheory.Paper17.h3_automatic_of_bounded_cond` (`theorem`, L3168)

```lean
theorem DPTheory.Paper17.h3_automatic_of_bounded_cond :
∀ {vOp lMin hErr : ℕ → ℝ} {K : ℝ},
  0 ≤ K →
    (∀ (n : ℕ), 0 < lMin n) →
      (∀ (n : ℕ), vOp n / lMin n ≤ K) →
        (∀ (n : ℕ), 0 ≤ vOp n) →
          Filter.Tendsto vOp Filter.atTop (nhds 0) →
            (∀ (n : ℕ), 0 ≤ hErr n) →
              Filter.Tendsto hErr Filter.atTop (nhds 0) →
                Filter.Tendsto (fun n => vOp n / √(lMin n)) Filter.atTop (nhds 0) ∧
                  Filter.Tendsto (fun n => hErr n * √(vOp n) / √(lMin n)) Filter.atTop (nhds 0)
```

### `DPTheory.Paper17.studentized_taylor_remainder_bound` (`theorem`, L3208)

```lean
theorem DPTheory.Paper17.studentized_taylor_remainder_bound :
∀ {remNorm C_inv hErr M dNorm lMin : ℝ},
  0 ≤ C_inv →
    0 < lMin →
      remNorm ≤ C_inv * (hErr * dNorm + M / 2 * dNorm ^ 2) →
        remNorm / √lMin ≤ C_inv * (hErr * dNorm / √lMin + M / 2 * dNorm ^ 2 / √lMin)
```

### `DPTheory.Paper17.instIsProbabilityMeasureIidStdNormal` (`theorem`, L3231)

```lean
theorem DPTheory.Paper17.instIsProbabilityMeasureIidStdNormal :
∀ (B : ℕ), MeasureTheory.IsProbabilityMeasure (DPTheory.Paper17.iidStdNormal B)
```

### `DPTheory.Paper17.instIsProbabilityMeasureJointLimitLaw` (`theorem`, L3238)

```lean
theorem DPTheory.Paper17.instIsProbabilityMeasureJointLimitLaw :
∀ (B : ℕ), MeasureTheory.IsProbabilityMeasure (DPTheory.Paper17.jointLimitLaw B)
```

### `DPTheory.Paper17.cochran_mean_var_indep` (`theorem`, L3241)

```lean
theorem DPTheory.Paper17.cochran_mean_var_indep :
∀ {B : ℕ} (hB : 0 < B),
  MeasureTheory.Measure.map (fun g => (DPTheory.Paper17.sampleMean g, DPTheory.Paper17.sampleVar g))
      (DPTheory.Paper17.iidStdNormal B) =
    (ProbabilityTheory.gaussianReal 0 (Nonneg.mk (1 / ↑B) ⋯)).prod
      (MeasureTheory.Measure.map DPTheory.Paper17.sampleVar (DPTheory.Paper17.iidStdNormal B))
```

### `DPTheory.Paper17.instIsProbabilityMeasureSampleVarLaw` (`theorem`, L3428)

```lean
theorem DPTheory.Paper17.instIsProbabilityMeasureSampleVarLaw :
∀ (B : ℕ), MeasureTheory.IsProbabilityMeasure (DPTheory.Paper17.sampleVarLaw B)
```

### `DPTheory.Paper17.nonCentralTMeasure_zero` (`theorem`, L3440)

```lean
theorem DPTheory.Paper17.nonCentralTMeasure_zero :
∀ (B : ℕ), DPTheory.Paper17.nonCentralTMeasure B 0 = DPTheory.Paper17.studentTMeasure B
```

### `DPTheory.Paper17.instIsProbabilityMeasureStudentT` (`theorem`, L3444)

```lean
theorem DPTheory.Paper17.instIsProbabilityMeasureStudentT :
∀ (B : ℕ), MeasureTheory.IsProbabilityMeasure (DPTheory.Paper17.studentTMeasure B)
```

### `DPTheory.Paper17.instIsProbabilityMeasureNonCentralT` (`theorem`, L3447)

```lean
theorem DPTheory.Paper17.instIsProbabilityMeasureNonCentralT :
∀ (B : ℕ) (ξ : ℝ), MeasureTheory.IsProbabilityMeasure (DPTheory.Paper17.nonCentralTMeasure B ξ)
```

### `DPTheory.Paper17.pivotScale_pos` (`theorem`, L3455)

```lean
theorem DPTheory.Paper17.pivotScale_pos :
∀ {B : ℕ}, 0 < B → ∀ {γ : ℝ}, 0 ≤ γ → 0 < DPTheory.Paper17.pivotScale B γ
```

### `DPTheory.Paper17.pivotScale_one` (`theorem`, L3460)

```lean
theorem DPTheory.Paper17.pivotScale_one :
∀ {B : ℕ}, 0 < B → DPTheory.Paper17.pivotScale B 1 = 1
```

### `DPTheory.Paper17.pivotScale_lt_one` (`theorem`, L3465)

```lean
theorem DPTheory.Paper17.pivotScale_lt_one :
∀ {B : ℕ}, 0 < B → ∀ {γ : ℝ}, 0 ≤ γ → γ < 1 → DPTheory.Paper17.pivotScale B γ < 1
```

### `DPTheory.Paper17.pivotScale_gt_one` (`theorem`, L3474)

```lean
theorem DPTheory.Paper17.pivotScale_gt_one :
∀ {B : ℕ}, 0 < B → ∀ {γ : ℝ}, 1 < γ → 1 < DPTheory.Paper17.pivotScale B γ
```

### `DPTheory.Paper17.ensemble_limit_pivot_law_eq` (`theorem`, L3482)

```lean
theorem DPTheory.Paper17.ensemble_limit_pivot_law_eq :
∀ {B : ℕ},
  2 ≤ B →
    ∀ {γ : ℝ},
      0 ≤ γ →
        ∀ (δ_nc : ℝ),
          have limitPivot := fun p =>
            (δ_nc + √γ * p.1 + DPTheory.Paper17.sampleMean p.2) /
              √((1 + 1 / ↑B) * DPTheory.Paper17.sampleVar p.2);
          have ξ := δ_nc / √(γ + 1 / ↑B);
          MeasureTheory.Measure.map limitPivot (DPTheory.Paper17.jointLimitLaw B) =
            MeasureTheory.Measure.map (fun x => DPTheory.Paper17.pivotScale B γ * x)
              (DPTheory.Paper17.nonCentralTMeasure B ξ)
```

### `DPTheory.Paper17.sampleVar_pos_ae` (`theorem`, L3629)

```lean
theorem DPTheory.Paper17.sampleVar_pos_ae :
∀ {B : ℕ},
  2 ≤ B → ∀ᵐ (g : Fin B → ℝ) ∂DPTheory.Paper17.iidStdNormal B, 0 < DPTheory.Paper17.sampleVar g
```

### `DPTheory.Paper17.sampleVarLaw_pos_ae` (`theorem`, L3675)

```lean
theorem DPTheory.Paper17.sampleVarLaw_pos_ae :
∀ {B : ℕ}, 2 ≤ B → ∀ᵐ (s : ℝ) ∂DPTheory.Paper17.sampleVarLaw B, 0 < s
```

### `DPTheory.Paper17.gaussianReal_abs_le` (`theorem`, L3685)

```lean
theorem DPTheory.Paper17.gaussianReal_abs_le :
∀ {c : ℝ},
  0 ≤ c →
    ((ProbabilityTheory.gaussianReal 0 1) (Set.Icc (-c) c)).toReal =
      2 * DPTheory.Paper17.stdNormalCDF c - 1
```

### `DPTheory.Paper17.gaussianReal_anderson_strict` (`theorem`, L3706)

```lean
theorem DPTheory.Paper17.gaussianReal_anderson_strict :
∀ {c ξ : ℝ},
  0 < c →
    ξ ≠ 0 →
      ((ProbabilityTheory.gaussianReal 0 1) (Set.Icc (-c - ξ) (c - ξ))).toReal <
        ((ProbabilityTheory.gaussianReal 0 1) (Set.Icc (-c) c)).toReal
```

### `DPTheory.Paper17.studentT_coverage_strictAnti_scale` (`theorem`, L3770)

```lean
theorem DPTheory.Paper17.studentT_coverage_strictAnti_scale :
∀ {B : ℕ},
  2 ≤ B →
    ∀ {q ρ₁ ρ₂ : ℝ},
      0 < q →
        0 < ρ₁ →
          ρ₁ < ρ₂ →
            ((MeasureTheory.Measure.map (fun x => ρ₂ * x) (DPTheory.Paper17.studentTMeasure B))
                  (Set.Icc (-q) q)).toReal <
              ((MeasureTheory.Measure.map (fun x => ρ₁ * x) (DPTheory.Paper17.studentTMeasure B))
                  (Set.Icc (-q) q)).toReal
```

### `DPTheory.Paper17.theorem2_part_a_exact_calibration_iff` (`theorem`, L3876)

```lean
theorem DPTheory.Paper17.theorem2_part_a_exact_calibration_iff :
∀ {B : ℕ},
  2 ≤ B →
    ∀ {lamPerp : ℝ},
      lamPerp ∈ Set.Icc 0 1 →
        (MeasureTheory.Measure.map (fun x => DPTheory.Paper17.pivotScale B (1 - lamPerp) * x)
              (DPTheory.Paper17.studentTMeasure B) =
            DPTheory.Paper17.studentTMeasure B ↔
          lamPerp = 0)
```

### `DPTheory.Paper17.theorem2_part_b_mechanism1_overcoverage` (`theorem`, L3898)

```lean
theorem DPTheory.Paper17.theorem2_part_b_mechanism1_overcoverage :
∀ {B : ℕ},
  2 ≤ B →
    ∀ {lamPerp q : ℝ},
      0 < lamPerp →
        lamPerp ≤ 1 →
          0 < q →
            DPTheory.Paper17.pivotScale B (1 - lamPerp) < 1 ∧
              ((DPTheory.Paper17.studentTMeasure B) (Set.Icc (-q) q)).toReal <
                ((MeasureTheory.Measure.map
                      (fun x => DPTheory.Paper17.pivotScale B (1 - lamPerp) * x)
                      (DPTheory.Paper17.studentTMeasure B))
                    (Set.Icc (-q) q)).toReal
```

### `DPTheory.Paper17.theorem2_part_b_Z_plus_U_model` (`theorem`, L3913)

```lean
theorem DPTheory.Paper17.theorem2_part_b_Z_plus_U_model :
(∀ (n_inf : ℕ),
    0 < n_inf →
      ∀ (r : ℝ),
        have V_samp := 2 / ↑n_inf;
        have SigmaPerp := 1 / ↑n_inf;
        have V_DP := r ^ 2 / ↑n_inf;
        SigmaPerp / (V_samp + V_DP) = 1 / (2 + r ^ 2)) ∧
  DPTheory.Paper17.pivotScale 20 (1 - 1 / 2) = √(11 / 21) ∧
    DPTheory.Paper17.pivotScale 20 (1 - 1 / 2) < 1 ∧
      ∀ (B : ℕ),
        2 ≤ B → Filter.Tendsto (fun n => 1 / ↑n / (2 / ↑n + ↑n ^ (-(1 / 2)))) Filter.atTop (nhds 0)
```

### `DPTheory.Paper17.theorem2_part_c_local_bias_undercoverage` (`theorem`, L3958)

```lean
theorem DPTheory.Paper17.theorem2_part_c_local_bias_undercoverage :
∀ {B : ℕ},
  2 ≤ B →
    ∀ {ξ q : ℝ},
      ξ ≠ 0 →
        0 < q →
          ((DPTheory.Paper17.nonCentralTMeasure B ξ) (Set.Icc (-q) q)).toReal <
            ((DPTheory.Paper17.studentTMeasure B) (Set.Icc (-q) q)).toReal
```

### `DPTheory.Paper17.theorem2_part_c_fixed_bias_collapse` (`theorem`, L4092)

```lean
theorem DPTheory.Paper17.theorem2_part_c_fixed_bias_collapse :
∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure P] {X D : ℕ → Ω → ℝ} {Δ q : ℝ},
  Δ ≠ 0 →
    0 < q →
      (∀ ε > 0, Filter.Tendsto (fun n => (P {ω | ε ≤ |X n ω - Δ|}).toReal) Filter.atTop (nhds 0)) →
        (∀ ε > 0, Filter.Tendsto (fun n => (P {ω | ε ≤ D n ω}).toReal) Filter.atTop (nhds 0)) →
          Filter.Tendsto (fun n => (P {ω | |X n ω| ≤ q * D n ω}).toReal) Filter.atTop (nhds 0)
```

### `DPTheory.Paper17.theorem2_part_d_mech3_conditioning_blowup` (`theorem`, L4131)

```lean
theorem DPTheory.Paper17.theorem2_part_d_mech3_conditioning_blowup :
have v1 := fun n => (↑n)⁻¹ + ↑n ^ (-(3 / 10));
have v2 := fun n => (↑n)⁻¹ + 4 * (↑n ^ 2)⁻¹;
Filter.Tendsto v1 Filter.atTop (nhds 0) ∧
  Filter.Tendsto (fun n => v1 n / √(v2 n)) Filter.atTop Filter.atTop
```

### `DPTheory.Paper17.theorem2_part_d_mech3_exact_root` (`theorem`, L4181)

```lean
theorem DPTheory.Paper17.theorem2_part_d_mech3_exact_root :
∀ (zBar uBar θ₁ θ₂ : ℝ), zBar - θ₁ = 0 ∧ uBar + θ₁ ^ 2 - θ₂ = 0 ↔ θ₁ = zBar ∧ θ₂ = uBar + zBar ^ 2
```

### `DPTheory.Paper17.theorem2_part_d_mech3_limit_ne_studentT` (`theorem`, L4199)

```lean
theorem DPTheory.Paper17.theorem2_part_d_mech3_limit_ne_studentT :
∀ {B : ℕ},
  2 ≤ B →
    (∀ᵐ (p : ℝ × (Fin B → ℝ)) ∂DPTheory.Paper17.jointLimitLaw B,
        0 < DPTheory.Paper17.mech3LimitPivot p) ∧
      (MeasureTheory.Measure.map DPTheory.Paper17.mech3LimitPivot
              (DPTheory.Paper17.jointLimitLaw B))
            (Set.Iic 0) =
          0 ∧
        (DPTheory.Paper17.studentTMeasure B) (Set.Iic 0) = ENNReal.ofReal (1 / 2) ∧
          MeasureTheory.Measure.map DPTheory.Paper17.mech3LimitPivot
              (DPTheory.Paper17.jointLimitLaw B) ≠
            DPTheory.Paper17.studentTMeasure B
```

### `DPTheory.Paper17.remark2_contrast_only_bias_insufficient` (`theorem`, L4344)

```lean
theorem DPTheory.Paper17.remark2_contrast_only_bias_insufficient :
Filter.Tendsto (fun n => (↑n ^ (-(1 / 8))) ^ 2 / √(↑n)⁻¹) Filter.atTop Filter.atTop
```

### `DPTheory.Paper17.remark3_slow_derivative_drift` (`theorem`, L4359)

```lean
theorem DPTheory.Paper17.remark3_slow_derivative_drift :
have v1 := fun n => ↑n ^ (-(3 / 5));
have v2 := fun n => (↑n)⁻¹ + 4 * (↑n ^ 2)⁻¹;
have drift := fun n => ↑n ^ (-(3 / 20));
Filter.Tendsto (fun n => v1 n / √(v2 n)) Filter.atTop (nhds 0) ∧
  Filter.Tendsto (fun n => drift n * √(v1 n) / √(v2 n)) Filter.atTop Filter.atTop
```

### `DPTheory.Paper17.integral_sq_stdNormal` (`theorem`, L4422)

```lean
theorem DPTheory.Paper17.integral_sq_stdNormal :
∫ (x : ℝ), x ^ 2 ∂ProbabilityTheory.gaussianReal 0 1 = 1
```

### `DPTheory.Paper17.integral_pow_four_stdNormal` (`theorem`, L4428)

```lean
theorem DPTheory.Paper17.integral_pow_four_stdNormal :
∫ (x : ℝ), x ^ 4 ∂ProbabilityTheory.gaussianReal 0 1 = 3
```

### `DPTheory.Paper17.theorem2_part_e_mechanism4_undercoverage` (`theorem`, L4476)

```lean
theorem DPTheory.Paper17.theorem2_part_e_mechanism4_undercoverage :
∀ {B : ℕ},
  2 ≤ B →
    ∀ {γ_cov q : ℝ},
      1 < γ_cov →
        0 < q →
          1 < DPTheory.Paper17.pivotScale B γ_cov ∧
            ((MeasureTheory.Measure.map (fun x => DPTheory.Paper17.pivotScale B γ_cov * x)
                    (DPTheory.Paper17.studentTMeasure B))
                  (Set.Icc (-q) q)).toReal <
              ((DPTheory.Paper17.studentTMeasure B) (Set.Icc (-q) q)).toReal
```

### `DPTheory.Paper17.theorem2_part_e_heteroskedastic_OLS` (`theorem`, L4490)

```lean
theorem DPTheory.Paper17.theorem2_part_e_heteroskedastic_OLS :
have P_het := (ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1);
have X := fun p => p.1;
have Y := fun p => p.1 * p.2;
have Xsyn := fun p => p.1;
have Ysyn := fun p => p.2;
(∫ (p : ℝ × ℝ), X p ∂P_het = 0 ∧
    ∫ (p : ℝ × ℝ), Y p ∂P_het = 0 ∧
      ∫ (p : ℝ × ℝ), X p ^ 2 ∂P_het = 1 ∧
        ∫ (p : ℝ × ℝ), X p * Y p ∂P_het = 0 ∧ ∫ (p : ℝ × ℝ), Y p ^ 2 ∂P_het = 1) ∧
  (∫ (p : ℝ × ℝ), (X p * Y p) ^ 2 ∂P_het = 3 ∧ ∫ (p : ℝ × ℝ), (Xsyn p * Ysyn p) ^ 2 ∂P_het = 1) ∧
    (∀ (r : ℝ), 1 < (3 + r ^ 2) / (1 + r ^ 2)) ∧
      DPTheory.Paper17.pivotScale 20 3 = √(61 / 21) ∧ 1 < DPTheory.Paper17.pivotScale 20 3
```

### `DPTheory.Paper17.prop1_part1_schur_minimizer` (`theorem`, L4550)

```lean
theorem DPTheory.Paper17.prop1_part1_schur_minimizer :
∀ {p r : ℕ} (G Ginv : Matrix (Fin r) (Fin r) ℝ) (C : Matrix (Fin p) (Fin r) ℝ)
  (M : Matrix (Fin p) (Fin p) ℝ),
  G.transpose = G →
    G * Ginv = 1 →
      Ginv * G = 1 →
        (∀ (v : Fin r → ℝ), 0 ≤ ∑ a, ∑ b, v a * G a b * v b) →
          DPTheory.Paper17.lsObjective G C M (C * Ginv) = (M - C * Ginv * C.transpose).trace ∧
            ∀ (A : Matrix (Fin p) (Fin r) ℝ),
              DPTheory.Paper17.lsObjective G C M (C * Ginv) ≤ DPTheory.Paper17.lsObjective G C M A
```

### `DPTheory.Paper17.prop1_part1_consistency` (`theorem`, L4610)

```lean
theorem DPTheory.Paper17.prop1_part1_consistency :
∀ {p r : ℕ} {Gn : ℕ → Matrix (Fin r) (Fin r) ℝ} {Cn : ℕ → Matrix (Fin p) (Fin r) ℝ}
  {Mn : ℕ → Matrix (Fin p) (Fin p) ℝ} {GP : Matrix (Fin r) (Fin r) ℝ}
  {CP : Matrix (Fin p) (Fin r) ℝ} {MP : Matrix (Fin p) (Fin p) ℝ},
  GP.det ≠ 0 →
    0 < MP.trace →
      Filter.Tendsto Gn Filter.atTop (nhds GP) →
        Filter.Tendsto Cn Filter.atTop (nhds CP) →
          Filter.Tendsto Mn Filter.atTop (nhds MP) →
            Filter.Tendsto
              (fun n => √((Mn n - Cn n * (Gn n)⁻¹ * (Cn n).transpose).trace / (Mn n).trace))
              Filter.atTop (nhds √((MP - CP * GP⁻¹ * CP.transpose).trace / MP.trace))
```

### `DPTheory.Paper17.prop1_part2_collapsed_Z_plus_U` (`theorem`, L4670)

```lean
theorem DPTheory.Paper17.prop1_part2_collapsed_Z_plus_U :
∀ (c₀ θbar z : ℝ), z + c₀ - θbar - ((c₀ - θbar) * 1 + 1 * z) = 0
```

### `DPTheory.Paper17.prop1_part2_heteroskedastic_OLS` (`theorem`, L4677)

```lean
theorem DPTheory.Paper17.prop1_part2_heteroskedastic_OLS :
∀ (x y : ℝ),
  have Φ := ![x, y, x ^ 2, x * y, y ^ 2];
  y - Φ 1 = 0 ∧ x * y - Φ 3 = 0
```

### `DPTheory.Paper17.gaussianReal_ac_and_rnDeriv_one` (`theorem`, L4695)

```lean
theorem DPTheory.Paper17.gaussianReal_ac_and_rnDeriv_one :
∀ (μ₁ μ₂ : ℝ),
  (ProbabilityTheory.gaussianReal μ₁ 1).AbsolutelyContinuous (ProbabilityTheory.gaussianReal μ₂ 1) ∧
    (ProbabilityTheory.gaussianReal μ₁ 1).rnDeriv
        (ProbabilityTheory.gaussianReal μ₂ 1) =ᵐ[ProbabilityTheory.gaussianReal μ₂ 1]
      fun x => ENNReal.ofReal (Real.exp ((μ₁ - μ₂) * (x - μ₂) - (μ₁ - μ₂) ^ 2 / 2))
```

### `DPTheory.Paper17.integrable_id_gaussianReal_one` (`theorem`, L4720)

```lean
theorem DPTheory.Paper17.integrable_id_gaussianReal_one :
∀ (μ : ℝ), MeasureTheory.Integrable (fun x => x) (ProbabilityTheory.gaussianReal μ 1)
```

### `DPTheory.Paper17.klDiv_gaussianReal_one` (`theorem`, L4735)

```lean
theorem DPTheory.Paper17.klDiv_gaussianReal_one :
∀ (μ₁ μ₂ : ℝ),
  InformationTheory.klDiv (ProbabilityTheory.gaussianReal μ₁ 1)
      (ProbabilityTheory.gaussianReal μ₂ 1) =
    ENNReal.ofReal ((μ₁ - μ₂) ^ 2 / 2)
```

### `DPTheory.Paper17.klDiv_gaussianVec_one` (`theorem`, L4806)

```lean
theorem DPTheory.Paper17.klDiv_gaussianVec_one :
∀ {d : ℕ} (μ₁ μ₂ : Fin d → ℝ),
  InformationTheory.klDiv (DPTheory.Paper17.gaussianVecMeasure μ₁ 1)
      (DPTheory.Paper17.gaussianVecMeasure μ₂ 1) =
    ENNReal.ofReal (DPTheory.Paper17.l2NormSq (μ₁ - μ₂) / 2)
```

### `DPTheory.Paper17.chiSqDiv_gaussianReal_one` (`theorem`, L4819)

```lean
theorem DPTheory.Paper17.chiSqDiv_gaussianReal_one :
∀ (μ : ℝ),
  DPTheory.chiSqDiv (ProbabilityTheory.gaussianReal μ 1) (ProbabilityTheory.gaussianReal 0 1) =
    ENNReal.ofReal (Real.exp (μ ^ 2) - 1)
```

### `DPTheory.Paper17.chiSqDiv_gaussianVec_one` (`theorem`, L4871)

```lean
theorem DPTheory.Paper17.chiSqDiv_gaussianVec_one :
∀ {d : ℕ} (μ₁ μ₂ : Fin d → ℝ),
  DPTheory.chiSqDiv (DPTheory.Paper17.gaussianVecMeasure μ₁ 1)
      (DPTheory.Paper17.gaussianVecMeasure μ₂ 1) =
    ENNReal.ofReal (Real.exp (DPTheory.Paper17.l2NormSq (μ₁ - μ₂)) - 1)
```

### `DPTheory.Paper17.ac_of_tradeoffFn_zero_ge_one` (`theorem`, L4935)

```lean
theorem DPTheory.Paper17.ac_of_tradeoffFn_zero_ge_one :
∀ {β : Type u_1} [inst : MeasurableSpace β] (P Q : MeasureTheory.Measure β)
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q],
  1 ≤ DPTheory.tradeoffFn P Q 0 → Q.AbsolutelyContinuous P
```

### `DPTheory.Paper17.lintegral_posPart_sub_eq_half_sq` (`theorem`, L4971)

```lean
theorem DPTheory.Paper17.lintegral_posPart_sub_eq_half_sq :
∀ {r : ℝ},
  0 ≤ r → ∫⁻ (γ : ℝ) in Set.Ioi 0, ENNReal.ofReal (max 0 (r - γ)) = ENNReal.ofReal (r ^ 2 / 2)
```

### `DPTheory.Paper17.hockeyStick_properties` (`theorem`, L5005)

```lean
theorem DPTheory.Paper17.hockeyStick_properties :
∀ {β : Type u_1} [inst : MeasurableSpace β] (P Q : MeasureTheory.Measure β)
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q],
  Q.AbsolutelyContinuous P →
    ∀ {γ : ℝ},
      0 < γ →
        have f := fun x => (Q.rnDeriv P x).toReal;
        have H := ∫ (x : β), max 0 (f x - γ) ∂P;
        0 ≤ H ∧
          MeasureTheory.Integrable (fun x => max 0 (f x - γ)) P ∧
            (∀ (s : Set β), MeasurableSet s → Q s ≤ ENNReal.ofReal γ * P s + ENNReal.ofReal H) ∧
              ∃ E, MeasurableSet E ∧ (Q E).toReal - γ * (P E).toReal = H
```

### `DPTheory.Paper17.lintegral_rnDeriv_sq_eq_hockeyStick` (`theorem`, L5072)

```lean
theorem DPTheory.Paper17.lintegral_rnDeriv_sq_eq_hockeyStick :
∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] (μ ν : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν],
  ∫⁻ (x : Ω), ENNReal.ofReal ((μ.rnDeriv ν x).toReal ^ 2 / 2) ∂ν =
    ∫⁻ (γ : ℝ) in Set.Ioi 0, ∫⁻ (x : Ω), ENNReal.ofReal (max 0 ((μ.rnDeriv ν x).toReal - γ)) ∂ν
```

### `DPTheory.Paper17.chiSqDiv_add_one_eq_two_mul_sq` (`theorem`, L5085)

```lean
theorem DPTheory.Paper17.chiSqDiv_add_one_eq_two_mul_sq :
∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] (μ ν : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν],
  μ.AbsolutelyContinuous ν →
    DPTheory.chiSqDiv μ ν + 1 = 2 * ∫⁻ (x : Ω), ENNReal.ofReal ((μ.rnDeriv ν x).toReal ^ 2 / 2) ∂ν
```

### `DPTheory.Paper17.chiSqDiv_le_of_tradeoffFn_ge` (`theorem`, L5119)

```lean
theorem DPTheory.Paper17.chiSqDiv_le_of_tradeoffFn_ge :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace α] [inst_1 : MeasurableSpace β]
  (P Q : MeasureTheory.Measure β) [MeasureTheory.IsProbabilityMeasure P]
  [MeasureTheory.IsProbabilityMeasure Q] (P₀ Q₀ : MeasureTheory.Measure α)
  [MeasureTheory.IsProbabilityMeasure P₀] [MeasureTheory.IsProbabilityMeasure Q₀],
  Q₀.AbsolutelyContinuous P₀ →
    (∀ t ∈ Set.Icc 0 1, DPTheory.tradeoffFn P₀ Q₀ t ≤ DPTheory.tradeoffFn P Q t) →
      DPTheory.chiSqDiv Q P ≤ DPTheory.chiSqDiv Q₀ P₀
```

### `DPTheory.Paper17.chiSqDiv_le_exp_sq_sub_one_of_gdp` (`theorem`, L5182)

```lean
theorem DPTheory.Paper17.chiSqDiv_le_exp_sq_sub_one_of_gdp :
∀ {β : Type u_1} [inst : MeasurableSpace β] (P Q : MeasureTheory.Measure β)
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q] {μ_DP : ℝ},
  (∀ t ∈ Set.Icc 0 1, DPTheory.Paper17.gaussianTradeoff μ_DP t ≤ DPTheory.tradeoffFn P Q t) →
    DPTheory.chiSqDiv Q P ≤ ENNReal.ofReal (Real.exp (μ_DP ^ 2) - 1)
```

### `DPTheory.Paper17.abs_integral_mul_le_sqrt_mul_sqrt` (`theorem`, L5204)

```lean
theorem DPTheory.Paper17.abs_integral_mul_le_sqrt_mul_sqrt :
∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω} {a b : Ω → ℝ},
  MeasureTheory.Integrable (fun x => a x ^ 2) ν →
    MeasureTheory.Integrable (fun x => b x ^ 2) ν →
      MeasureTheory.Integrable (fun x => a x * b x) ν →
        |∫ (x : Ω), a x * b x ∂ν| ≤ √(∫ (x : Ω), a x ^ 2 ∂ν) * √(∫ (x : Ω), b x ^ 2 ∂ν)
```

### `DPTheory.Paper17.abs_integral_sub_le_sqrt_chiSq` (`theorem`, L5282)

```lean
theorem DPTheory.Paper17.abs_integral_sub_le_sqrt_chiSq :
∀ {β : Type u_1} [inst : MeasurableSpace β] {μ ν : MeasureTheory.Measure β}
  [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν] {κ : ℝ},
  0 ≤ κ →
    DPTheory.chiSqDiv μ ν ≤ ENNReal.ofReal κ →
      ∀ {u : β → ℝ},
        Measurable u →
          MeasureTheory.Integrable (fun x => u x ^ 2) ν →
            MeasureTheory.Integrable u μ →
              |∫ (x : β), u x ∂μ - ∫ (x : β), u x ∂ν| ≤ √(∫ (x : β), u x ^ 2 ∂ν) * √κ
```

### `DPTheory.Paper17.lemma1_weight_optimization` (`theorem`, L5348)

```lean
theorem DPTheory.Paper17.lemma1_weight_optimization :
∀ {d n : ℕ} {κ : ℝ} {lam r J : Fin d → ℝ},
  0 ≤ κ →
    (∀ (j : Fin d), 0 < lam j) →
      (∀ (j : Fin d), 0 < r j) →
        (∀ (a : Fin d → ℝ),
            (∀ (j : Fin d), 0 ≤ a j) →
              ∑ j, a j * (1 - √(r j * J j)) ≤ ↑n * √(κ * ∑ j, a j ^ 2 * lam j * r j)) →
          ∑ j, max 0 (1 - √(r j * J j)) ^ 2 / (lam j * r j) ≤ ↑n ^ 2 * κ
```

### `DPTheory.Paper17.integral_sqrt_le_sqrt_integral` (`theorem`, L5388)

```lean
theorem DPTheory.Paper17.integral_sqrt_le_sqrt_integral :
∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure ν] {g : Ω → ℝ},
  (∀ (x : Ω), 0 ≤ g x) → MeasureTheory.Integrable g ν → ∫ (x : Ω), √(g x) ∂ν ≤ √(∫ (x : Ω), g x ∂ν)
```

### `DPTheory.Paper17.sq_integral_le_integral_sq` (`theorem`, L5409)

```lean
theorem DPTheory.Paper17.sq_integral_le_integral_sq :
∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure ν] {f : Ω → ℝ},
  MeasureTheory.Integrable f ν →
    MeasureTheory.Integrable (fun x => f x ^ 2) ν → (∫ (x : Ω), f x ∂ν) ^ 2 ≤ ∫ (x : Ω), f x ^ 2 ∂ν
```

### `DPTheory.Paper17.lemma1_fvt_chiSq_contraction` (`theorem`, L5421)

```lean
theorem DPTheory.Paper17.lemma1_fvt_chiSq_contraction :
∀ {X : Type u_1} {Ω_M : Type u_2} [inst : MeasurableSpace X] [inst_1 : DecidableEq X]
  [inst_2 : MeasurableSpace Ω_M] {n d : ℕ} (P : (Fin d → ℝ) → MeasureTheory.Measure X)
  [∀ (θ : Fin d → ℝ), MeasureTheory.IsProbabilityMeasure (P θ)]
  (π : MeasureTheory.Measure (Fin d → ℝ)) [MeasureTheory.IsProbabilityMeasure π]
  (M : (Fin n → X) → MeasureTheory.Measure Ω_M) {f : ℝ → ℝ},
  DPTheory.ProbFDP M DPTheory.HammingAdj f →
    ∀ {κ : ℝ},
      0 ≤ κ →
        (∀ (P₁ Q₁ : MeasureTheory.Measure Ω_M) [MeasureTheory.IsProbabilityMeasure P₁]
            [MeasureTheory.IsProbabilityMeasure Q₁],
            (∀ t ∈ Set.Icc 0 1, f t ≤ DPTheory.tradeoffFn P₁ Q₁ t) →
              DPTheory.chiSqDiv Q₁ P₁ ≤ ENNReal.ofReal κ) →
          ∀ (s : (Fin d → ℝ) → X → Fin d → ℝ) (ρ_pi : (Fin d → ℝ) → Fin d → ℝ)
            (θhat : Ω_M → Fin d → ℝ) (lam r J : Fin d → ℝ),
            (∀ (j : Fin d), 0 < lam j) →
              (∀ (j : Fin d), 0 < r j) →
                (∀ (j : Fin d), Measurable fun m => θhat m j) →
                  (∀ (D : Fin n → X) (j : Fin d),
                      MeasureTheory.Integrable (fun m => θhat m j) (M D)) →
                    (∀ (θ : Fin d → ℝ) (D : Fin n → X) (j : Fin d),
                        MeasureTheory.Integrable (fun m => (θhat m j - θ j) ^ 2) (M D)) →
                      (∀ (j : Fin d),
                          ∫ (θ : Fin d → ℝ),
                              ∫ (D : Fin n → X),
                                ∫ (m : Ω_M),
                                  (θhat m j - θ j) ^
                                    2 ∂M D ∂MeasureTheory.Measure.pi fun x => P θ ∂π =
                            r j) →
                        (∀ (j : Fin d), ∫ (θ : Fin d → ℝ), ρ_pi θ j ^ 2 ∂π = J j) →
                          (∀ (a : Fin d → ℝ),
                              ∑ i,
                                  ∫ (θ : Fin d → ℝ),
                                    ∫ (D : Fin n → X),
                                      ∫ (m : Ω_M),
                                        ∑ j,
                                          a j * (θhat m j - θ j) *
                                            s θ (D i)
                                              j ∂M D ∂MeasureTheory.Measure.pi fun x => P θ ∂π =
                                ∑ j, a j +
                                  ∑ j,
                                    a j *
                                      ∫ (θ : Fin d → ℝ),
                                        (∫ (D : Fin n → X),
                                            ∫ (m : Ω_M),
                                              θhat m j -
                                                θ j ∂M D ∂MeasureTheory.Measure.pi fun x => P θ) *
                                          ρ_pi θ j ∂π) →
                            (∀ (j : Fin d),
                                (∀ (θ : Fin d → ℝ),
                                    MeasureTheory.Integrable
                                      (fun D => ∫ (m : Ω_M), θhat m j - θ j ∂M D)
                                      (MeasureTheory.Measure.pi fun x => P θ)) ∧
                                  (∀ (θ : Fin d → ℝ),
                                      MeasureTheory.Integrable
                                        (fun D => ∫ (m : Ω_M), (θhat m j - θ j) ^ 2 ∂M D)
                                        (MeasureTheory.Measure.pi fun x => P θ)) ∧
                                    MeasureTheory.Integrable
                                        (fun θ =>
                                          (∫ (D : Fin n → X),
                                              ∫ (m : Ω_M),
                                                θhat m j -
                                                  θ j ∂M D ∂MeasureTheory.Measure.pi fun x => P θ) ^
                                            2)
                                        π ∧
                                      MeasureTheory.Integrable (fun θ => ρ_pi θ j ^ 2) π ∧
                                        MeasureTheory.Integrable
                                            (fun θ =>
                                              (∫ (D : Fin n → X),
                                                  ∫ (m : Ω_M),
                                                    θhat m j -
                                                      θ
                                                        j ∂M
                                                      D ∂MeasureTheory.Measure.pi fun x => P θ) *
                                                ρ_pi θ j)
                                            π ∧
                                          MeasureTheory.Integrable
                                            (fun θ =>
                                              ∫ (D : Fin n → X),
                                                ∫ (m : Ω_M),
                                                  (θhat m j - θ j) ^
                                                    2 ∂M D ∂MeasureTheory.Measure.pi fun x => P θ)
                                            π) →
                              (∀ (i : Fin n) (a θ : Fin d → ℝ),
                                  (∀ (D : Fin n → X),
                                      MeasureTheory.Integrable
                                        (fun x' =>
                                          ∫ (m : Ω_M),
                                            ∑ j,
                                              a j * (θhat m j - θ j) *
                                                s θ (D i) j ∂M (Function.update D i x'))
                                        (P θ)) ∧
                                    (∀ (D : Fin n → X),
                                        MeasureTheory.Integrable
                                          (fun x' =>
                                            ∫ (m : Ω_M),
                                              (∑ j, a j * (θhat m j - θ j) * s θ (D i) j) ^
                                                2 ∂M (Function.update D i x'))
                                          (P θ)) ∧
                                      MeasureTheory.Integrable
                                          (fun D =>
                                            ∫ (m : Ω_M),
                                              ∑ j, a j * (θhat m j - θ j) * s θ (D i) j ∂M D)
                                          (MeasureTheory.Measure.pi fun x => P θ) ∧
                                        MeasureTheory.Integrable
                                            (fun D =>
                                              ∫ (x' : X),
                                                ∫ (m : Ω_M),
                                                  ∑ j,
                                                    a j * (θhat m j - θ j) *
                                                      s θ (D i) j ∂M (Function.update D i x') ∂P θ)
                                            (MeasureTheory.Measure.pi fun x => P θ) ∧
                                          MeasureTheory.Integrable
                                              (fun D =>
                                                ∫ (x' : X),
                                                  √(∫ (m : Ω_M),
                                                      (∑ j, a j * (θhat m j - θ j) * s θ (D i) j) ^
                                                        2 ∂M (Function.update D i x')) ∂P θ)
                                              (MeasureTheory.Measure.pi fun x => P θ) ∧
                                            MeasureTheory.Integrable
                                              (fun D =>
                                                ∫ (x' : X),
                                                  ∫ (m : Ω_M),
                                                    (∑ j, a j * (θhat m j - θ j) * s θ (D i) j) ^
                                                      2 ∂M (Function.update D i x') ∂P θ)
                                              (MeasureTheory.Measure.pi fun x => P θ)) →
                                (∀ (i : Fin n) (a : Fin d → ℝ),
                                    MeasureTheory.Integrable
                                        (fun θ =>
                                          ∫ (D : Fin n → X),
                                            ∫ (m : Ω_M),
                                              ∑ j,
                                                a j * (θhat m j - θ j) *
                                                  s θ (D i)
                                                    j ∂M D ∂MeasureTheory.Measure.pi fun x => P θ)
                                        π ∧
                                      MeasureTheory.Integrable
                                          (fun θ =>
                                            ∫ (D : Fin n → X),
                                              ∫ (x' : X),
                                                √(∫ (m : Ω_M),
                                                    (∑ j, a j * (θhat m j - θ j) * s θ (D i) j) ^
                                                      2 ∂M
                                                      (Function.update D i
                                                        x')) ∂P
                                                  θ ∂MeasureTheory.Measure.pi fun x => P θ)
                                          π ∧
                                        MeasureTheory.Integrable
                                          (fun θ =>
                                            ∫ (D : Fin n → X),
                                              ∫ (x' : X),
                                                ∫ (m : Ω_M),
                                                  (∑ j, a j * (θhat m j - θ j) * s θ (D i) j) ^
                                                    2 ∂M
                                                    (Function.update D i
                                                      x') ∂P
                                                  θ ∂MeasureTheory.Measure.pi fun x => P θ)
                                          π) →
                                  (∀ (i : Fin n) (a θ : Fin d → ℝ),
                                      (∫ (D : Fin n → X),
                                          ∫ (x' : X),
                                            ∫ (m : Ω_M),
                                              ∑ j,
                                                a j * (θhat m j - θ j) *
                                                  s θ (D i)
                                                    j ∂M
                                                (Function.update D i
                                                  x') ∂P θ ∂MeasureTheory.Measure.pi fun x => P θ) =
                                        0) →
                                    (∀ (i : Fin n) (a θ : Fin d → ℝ),
                                        (∫ (D : Fin n → X),
                                            ∫ (x' : X),
                                              ∫ (m : Ω_M),
                                                (∑ j, a j * (θhat m j - θ j) * s θ (D i) j) ^
                                                  2 ∂M
                                                  (Function.update D i
                                                    x') ∂P
                                                θ ∂MeasureTheory.Measure.pi fun x => P θ) ≤
                                          ∑ j,
                                            a j ^ 2 * lam j *
                                              ∫ (D : Fin n → X),
                                                ∫ (m : Ω_M),
                                                  (θhat m j - θ j) ^
                                                    2 ∂M D ∂MeasureTheory.Measure.pi fun x => P θ) →
                                      ∑ j, max 0 (1 - √(r j * J j)) ^ 2 / (lam j * r j) ≤ ↑n ^ 2 * κ
```

### `DPTheory.Paper17.classical_van_trees_of_cs` (`theorem`, L5698)

```lean
theorem DPTheory.Paper17.classical_van_trees_of_cs :
∀ {r n_lam J : ℝ}, 0 ≤ r → 0 < n_lam + J → 1 ≤ √r * √(n_lam + J) → (n_lam + J)⁻¹ ≤ r
```

### `DPTheory.Paper17.cosinePriorDensity_nonneg` (`theorem`, L5721)

```lean
theorem DPTheory.Paper17.cosinePriorDensity_nonneg :
∀ {a : ℝ}, 0 < a → ∀ (u : ℝ), 0 ≤ DPTheory.Paper17.cosinePriorDensity a u
```

### `DPTheory.Paper17.cosinePriorDensity_endpoints` (`theorem`, L5727)

```lean
theorem DPTheory.Paper17.cosinePriorDensity_endpoints :
∀ {a : ℝ},
  0 < a →
    DPTheory.Paper17.cosinePriorDensity a (-a) = 0 ∧ DPTheory.Paper17.cosinePriorDensity a a = 0
```

### `DPTheory.Paper17.cosinePriorDensity_integral_eq_one` (`theorem`, L5738)

```lean
theorem DPTheory.Paper17.cosinePriorDensity_integral_eq_one :
∀ {a : ℝ}, 0 < a → ∫ (u : ℝ) in -a..a, 1 / a * Real.cos (Real.pi * u / (2 * a)) ^ 2 = 1
```

### `DPTheory.Paper17.cosinePrior_fisherInfo_eq` (`theorem`, L5772)

```lean
theorem DPTheory.Paper17.cosinePrior_fisherInfo_eq :
∀ {a : ℝ},
  0 < a →
    ∫ (u : ℝ) in -a..a, Real.pi ^ 2 / a ^ 3 * Real.sin (Real.pi * u / (2 * a)) ^ 2 =
      Real.pi ^ 2 / a ^ 2
```

### `DPTheory.Paper17.cosinePrior_ibp` (`theorem`, L5809)

```lean
theorem DPTheory.Paper17.cosinePrior_ibp :
∀ {a : ℝ},
  0 < a →
    ∀ {h h' : ℝ → ℝ},
      (∀ u ∈ Set.uIcc (-a) a, HasDerivAt h (h' u) u) →
        ContinuousOn h' (Set.uIcc (-a) a) →
          ∫ (u : ℝ) in -a..a, h' u * (1 / a * Real.cos (Real.pi * u / (2 * a)) ^ 2) =
            -∫ (u : ℝ) in -a..a,
                h u *
                  (-(Real.pi / a ^ 2) * Real.cos (Real.pi * u / (2 * a)) *
                    Real.sin (Real.pi * u / (2 * a)))
```

### `DPTheory.Paper17.abs_dotProd_le_l2Norm_mul` (`theorem`, L5880)

```lean
theorem DPTheory.Paper17.abs_dotProd_le_l2Norm_mul :
∀ {d : ℕ} (u v : Fin d → ℝ),
  |DPTheory.Paper17.dotProd u v| ≤ DPTheory.Paper17.l2Norm u * DPTheory.Paper17.l2Norm v
```

### `DPTheory.Paper17.l2Norm_sub_eq_norm_neg` (`theorem`, L5896)

```lean
theorem DPTheory.Paper17.l2Norm_sub_eq_norm_neg :
∀ {d : ℕ} (u : Fin d → ℝ), DPTheory.Paper17.l2Norm (-u) = DPTheory.Paper17.l2Norm u
```

### `DPTheory.Paper17.integral_dotProd_eq` (`theorem`, L5900)

```lean
theorem DPTheory.Paper17.integral_dotProd_eq :
∀ {d : ℕ} {P : MeasureTheory.Measure (Fin d → ℝ)},
  (∀ (j : Fin d), MeasureTheory.Integrable (fun x => x j) P) →
    ∀ (u : Fin d → ℝ),
      ∫ (x : Fin d → ℝ), DPTheory.Paper17.dotProd u x ∂P =
        DPTheory.Paper17.dotProd u (DPTheory.Paper17.meanVec P)
```

### `DPTheory.Paper17.ipmLin_eq_l2Norm_mean_diff` (`theorem`, L5907)

```lean
theorem DPTheory.Paper17.ipmLin_eq_l2Norm_mean_diff :
∀ {d : ℕ} {P Q : MeasureTheory.Measure (Fin d → ℝ)},
  (∀ (j : Fin d), MeasureTheory.Integrable (fun x => x j) P) →
    (∀ (j : Fin d), MeasureTheory.Integrable (fun x => x j) Q) →
      DPTheory.Paper17.ipmLin P Q =
        DPTheory.Paper17.l2Norm (DPTheory.Paper17.meanVec P - DPTheory.Paper17.meanVec Q)
```

### `DPTheory.Paper17.ipmLin_le_wasserstein1` (`theorem`, L5960)

```lean
theorem DPTheory.Paper17.ipmLin_le_wasserstein1 :
∀ {d : ℕ} {P Q : MeasureTheory.Measure (Fin d → ℝ)} [MeasureTheory.IsProbabilityMeasure P]
  [MeasureTheory.IsProbabilityMeasure Q],
  (∀ (j : Fin d), MeasureTheory.Integrable (fun x => x j) P) →
    (∀ (j : Fin d), MeasureTheory.Integrable (fun x => x j) Q) →
      MeasureTheory.Integrable (fun x => DPTheory.Paper17.l2Norm x) P →
        MeasureTheory.Integrable (fun x => DPTheory.Paper17.l2Norm x) Q →
          DPTheory.Paper17.ipmLin P Q ≤ DPTheory.Paper17.wasserstein1 P Q
```

### `DPTheory.Paper17.gaussianVecMeasure_one_coord_integrable` (`theorem`, L6020)

```lean
theorem DPTheory.Paper17.gaussianVecMeasure_one_coord_integrable :
∀ {d : ℕ} (μ : Fin d → ℝ) (j : Fin d),
  MeasureTheory.Integrable (fun x => x j) (DPTheory.Paper17.gaussianVecMeasure μ 1) ∧
    ∫ (x : Fin d → ℝ), x j ∂DPTheory.Paper17.gaussianVecMeasure μ 1 = μ j
```

### `DPTheory.Paper17.gaussianVecMeasure_one_meanVec` (`theorem`, L6046)

```lean
theorem DPTheory.Paper17.gaussianVecMeasure_one_meanVec :
∀ {d : ℕ} (μ : Fin d → ℝ), DPTheory.Paper17.meanVec (DPTheory.Paper17.gaussianVecMeasure μ 1) = μ
```

### `DPTheory.Paper17.gaussianVecMeasure_one_l2Norm_integrable` (`theorem`, L6050)

```lean
theorem DPTheory.Paper17.gaussianVecMeasure_one_l2Norm_integrable :
∀ {d : ℕ} (μ : Fin d → ℝ),
  MeasureTheory.Integrable (fun x => DPTheory.Paper17.l2Norm x)
    (DPTheory.Paper17.gaussianVecMeasure μ 1)
```

### `DPTheory.Paper17.gaussianVecMeasure_one_translate` (`theorem`, L6066)

```lean
theorem DPTheory.Paper17.gaussianVecMeasure_one_translate :
∀ {d : ℕ} (μ₁ μ₂ : Fin d → ℝ),
  DPTheory.Paper17.gaussianVecMeasure μ₁ 1 =
    MeasureTheory.Measure.map (fun x => x + (μ₁ - μ₂)) (DPTheory.Paper17.gaussianVecMeasure μ₂ 1)
```

### `DPTheory.Paper17.wasserstein1_gaussianVec_one` (`theorem`, L6088)

```lean
theorem DPTheory.Paper17.wasserstein1_gaussianVec_one :
∀ {d : ℕ} (μ₁ μ₂ : Fin d → ℝ),
  DPTheory.Paper17.wasserstein1 (DPTheory.Paper17.gaussianVecMeasure μ₁ 1)
      (DPTheory.Paper17.gaussianVecMeasure μ₂ 1) =
    DPTheory.Paper17.l2Norm (μ₁ - μ₂)
```

### `DPTheory.Paper17.theorem3_part1_minimax_W1_lower_bound` (`theorem`, L6136)

```lean
theorem DPTheory.Paper17.theorem3_part1_minimax_W1_lower_bound :
∀ {d n : ℕ},
  1 ≤ d →
    1 ≤ n →
      ∀ {R_W μ_DP : ℝ},
        0 < R_W →
          0 < μ_DP →
            ∀ {r : Fin d → ℝ},
              (∀ (j : Fin d), 0 < r j) →
                (∀ (j : Fin d), (↑n + Real.pi ^ 2 * ↑d / R_W ^ 2)⁻¹ ≤ r j) →
                  ∑ j, max 0 (1 - √(r j * (Real.pi ^ 2 * ↑d / R_W ^ 2))) ^ 2 / r j ≤
                      ↑n ^ 2 * (Real.exp (μ_DP ^ 2) - 1) →
                    1 / (2 * Real.pi) *
                        min R_W (√(↑d / ↑n) + ↑d / (↑n * √(Real.exp (μ_DP ^ 2) - 1))) ≤
                      √(∑ j, r j)
```

### `DPTheory.Paper17.gaussian_max_exp_bound` (`theorem`, L6331)

```lean
theorem DPTheory.Paper17.gaussian_max_exp_bound :
∀ {M : ℕ} (hM : 1 ≤ M),
  ∫ (g : Fin M → ℝ), Finset.univ.sup' ⋯ g ∂DPTheory.Paper17.iidStdNormal M ≤ √(2 * Real.log ↑M)
```

### `DPTheory.Paper17.isProbabilityMeasure_staticReweightMeasure` (`theorem`, L6480)

```lean
theorem DPTheory.Paper17.isProbabilityMeasure_staticReweightMeasure :
∀ {M d : ℕ} (z : Fin M → Fin d → ℝ) {w : Fin M → ℝ},
  (∀ (j : Fin M), 0 ≤ w j) →
    ∑ j, w j = 1 → MeasureTheory.IsProbabilityMeasure (DPTheory.Paper17.staticReweightMeasure z w)
```

### `DPTheory.Paper17.staticReweightMeasure_coord_integrable` (`theorem`, L6494)

```lean
theorem DPTheory.Paper17.staticReweightMeasure_coord_integrable :
∀ {M d : ℕ} (z : Fin M → Fin d → ℝ) {w : Fin M → ℝ},
  (∀ (j : Fin M), 0 ≤ w j) →
    ∀ (k : Fin d),
      MeasureTheory.Integrable (fun x => x k) (DPTheory.Paper17.staticReweightMeasure z w) ∧
        ∫ (x : Fin d → ℝ), x k ∂DPTheory.Paper17.staticReweightMeasure z w = ∑ j, w j * z j k
```

### `DPTheory.Paper17.theorem3_part2_static_reweighting_barrier` (`theorem`, L6508)

```lean
theorem DPTheory.Paper17.theorem3_part2_static_reweighting_barrier :
∀ {M d : ℕ},
  1 ≤ M →
    ∀ {μ : Fin d → ℝ},
      μ ≠ 0 →
        ∀ (w : (Fin M → Fin d → ℝ) → Fin M → ℝ),
          (∀ (z : Fin M → Fin d → ℝ) (j : Fin M), 0 ≤ w z j) →
            (∀ (z : Fin M → Fin d → ℝ), ∑ j, w z j = 1) →
              MeasureTheory.Integrable
                  (fun z =>
                    DPTheory.Paper17.ipmLin (DPTheory.Paper17.gaussianVecMeasure μ 1)
                      (DPTheory.Paper17.staticReweightMeasure z (w z)))
                  (MeasureTheory.Measure.pi fun x => DPTheory.Paper17.gaussianVecMeasure 0 1) →
                InformationTheory.klDiv (DPTheory.Paper17.gaussianVecMeasure μ 1)
                      (DPTheory.Paper17.gaussianVecMeasure 0 1) =
                    ENNReal.ofReal (DPTheory.Paper17.l2NormSq μ / 2) ∧
                  DPTheory.chiSqDiv (DPTheory.Paper17.gaussianVecMeasure μ 1)
                        (DPTheory.Paper17.gaussianVecMeasure 0 1) =
                      ENNReal.ofReal (Real.exp (DPTheory.Paper17.l2NormSq μ) - 1) ∧
                    (DPTheory.Paper17.l2Norm μ - √(2 * Real.log ↑M) ≤
                        ∫ (z : Fin M → Fin d → ℝ),
                          DPTheory.Paper17.ipmLin (DPTheory.Paper17.gaussianVecMeasure μ 1)
                            (DPTheory.Paper17.staticReweightMeasure z
                              (w
                                z)) ∂MeasureTheory.Measure.pi fun x =>
                            DPTheory.Paper17.gaussianVecMeasure 0 1) ∧
                      ((∫ (z : Fin M → Fin d → ℝ),
                            DPTheory.Paper17.ipmLin (DPTheory.Paper17.gaussianVecMeasure μ 1)
                              (DPTheory.Paper17.staticReweightMeasure z
                                (w
                                  z)) ∂MeasureTheory.Measure.pi fun x =>
                              DPTheory.Paper17.gaussianVecMeasure 0 1) ≤
                          DPTheory.Paper17.l2Norm μ / 2 →
                        Real.exp (DPTheory.Paper17.l2NormSq μ / 8) ≤ ↑M ∧
                          Real.exp
                              ((InformationTheory.klDiv (DPTheory.Paper17.gaussianVecMeasure μ 1)
                                    (DPTheory.Paper17.gaussianVecMeasure 0 1)).toReal /
                                4) ≤
                            ↑M)
```

### `DPTheory.Paper17.gronwall_ode_transport_bound` (`theorem`, L6687)

```lean
theorem DPTheory.Paper17.gronwall_ode_transport_bound :
∀ {d : ℕ} {L_v : ℝ},
  0 ≤ L_v →
    ∀ (Z Zstar : ℝ → Fin d → ℝ) (vhat vstar : (Fin d → ℝ) → ℝ → Fin d → ℝ),
      Z 0 = Zstar 0 →
        (∀ t ∈ Set.Icc 0 1, ∀ (j : Fin d), HasDerivAt (fun s => Z s j) (vhat (Z t) t j) t) →
          (∀ t ∈ Set.Icc 0 1,
              ∀ (j : Fin d), HasDerivAt (fun s => Zstar s j) (vstar (Zstar t) t j) t) →
            (∀ t ∈ Set.Icc 0 1,
                ∀ (x y : Fin d → ℝ),
                  DPTheory.Paper17.l2Norm (vhat x t - vhat y t) ≤
                    L_v * DPTheory.Paper17.l2Norm (x - y)) →
              ContinuousOn (fun t => DPTheory.Paper17.l2Norm (vhat (Zstar t) t - vstar (Zstar t) t))
                  (Set.Icc 0 1) →
                (∀ (j : Fin d), ContinuousOn (fun t => vhat (Z t) t j) (Set.Icc 0 1)) →
                  (∀ (j : Fin d), ContinuousOn (fun t => vstar (Zstar t) t j) (Set.Icc 0 1)) →
                    DPTheory.Paper17.l2Norm (Z 1 - Zstar 1) ≤
                      Real.exp L_v *
                        √(∫ (t : ℝ) in 0..1,
                            DPTheory.Paper17.l2NormSq (vhat (Zstar t) t - vstar (Zstar t) t))
```

### `DPTheory.Paper17.flow_matching_pythagorean` (`theorem`, L6868)

```lean
theorem DPTheory.Paper17.flow_matching_pythagorean :
∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) {d : ℕ}
  (vθ vstar target : Ω → Fin d → ℝ),
  MeasureTheory.Integrable (fun ω => DPTheory.Paper17.l2NormSq (vθ ω - vstar ω)) P →
    MeasureTheory.Integrable (fun ω => DPTheory.Paper17.l2NormSq (vstar ω - target ω)) P →
      MeasureTheory.Integrable
          (fun ω => DPTheory.Paper17.dotProd (vθ ω - vstar ω) (vstar ω - target ω)) P →
        ∫ (ω : Ω), DPTheory.Paper17.dotProd (vθ ω - vstar ω) (vstar ω - target ω) ∂P = 0 →
          ∫ (ω : Ω), DPTheory.Paper17.l2NormSq (vθ ω - target ω) ∂P =
            ∫ (ω : Ω), DPTheory.Paper17.l2NormSq (vθ ω - vstar ω) ∂P +
              ∫ (ω : Ω), DPTheory.Paper17.l2NormSq (vstar ω - target ω) ∂P
```

### `DPTheory.Paper17.privateMeanMech_probFDP` (`theorem`, L6902)

```lean
theorem DPTheory.Paper17.privateMeanMech_probFDP :
∀ {n d : ℕ},
  1 ≤ n →
    ∀ {C μ_DP : ℝ},
      0 < C →
        0 < μ_DP →
          DPTheory.ProbFDP (DPTheory.Paper17.privateMeanMech C μ_DP) DPTheory.HammingAdj
            (DPTheory.Paper17.gaussianTradeoff μ_DP)
```

### `DPTheory.Paper17.theorem3_part3_particles_ipm_upper` (`theorem`, L6975)

```lean
theorem DPTheory.Paper17.theorem3_part3_particles_ipm_upper :
∀ {M d : ℕ},
  1 ≤ M →
    ∀ (μ μhat : Fin d → ℝ),
      DPTheory.Paper17.wasserstein1 (DPTheory.Paper17.gaussianVecMeasure μhat 1)
            (DPTheory.Paper17.gaussianVecMeasure μ 1) =
          DPTheory.Paper17.l2Norm (μhat - μ) ∧
        DPTheory.chiSqDiv (DPTheory.Paper17.gaussianVecMeasure μ 1)
              (DPTheory.Paper17.gaussianVecMeasure μhat 1) =
            ENNReal.ofReal (Real.exp (DPTheory.Paper17.l2NormSq (μ - μhat)) - 1) ∧
          (∫ (z : Fin M → Fin d → ℝ),
              DPTheory.Paper17.ipmLin (DPTheory.Paper17.gaussianVecMeasure μ 1)
                (DPTheory.Paper17.transportedCloud z
                  μhat) ∂MeasureTheory.Measure.pi fun x =>
                DPTheory.Paper17.gaussianVecMeasure 0 1) ≤
            √(↑d / ↑M) + DPTheory.Paper17.l2Norm (μhat - μ)
```

### `DPTheory.Paper17.remark4_discrete_W1_ball_lower_bound` (`theorem`, L7132)

```lean
theorem DPTheory.Paper17.remark4_discrete_W1_ball_lower_bound :
∀ {M d : ℕ},
  1 ≤ M →
    ∀ (Qstar : MeasureTheory.Measure (Fin d → ℝ)) [MeasureTheory.IsProbabilityMeasure Qstar],
      MeasureTheory.Integrable (fun x => DPTheory.Paper17.l2Norm x) Qstar →
        ∀ (a : Fin M → Fin d → ℝ) {w : Fin M → ℝ},
          (∀ (j : Fin M), 0 ≤ w j) →
            ∑ j, w j = 1 →
              ∀ {r : ℝ},
                0 < r →
                  r * (1 - ∑ j, (Qstar {x | DPTheory.Paper17.l2Norm (x - a j) < r}).toReal) ≤
                    DPTheory.Paper17.wasserstein1 Qstar (DPTheory.Paper17.staticReweightMeasure a w)
```

### `DPTheory.Paper17.example1_d100_separation` (`theorem`, L7299)

```lean
theorem DPTheory.Paper17.example1_d100_separation :
have μ := fun x => 1;
DPTheory.Paper17.l2Norm μ = 10 ∧
  InformationTheory.klDiv (DPTheory.Paper17.gaussianVecMeasure μ 1)
        (DPTheory.Paper17.gaussianVecMeasure 0 1) =
      ENNReal.ofReal 50 ∧
    DPTheory.chiSqDiv (DPTheory.Paper17.gaussianVecMeasure μ 1)
          (DPTheory.Paper17.gaussianVecMeasure 0 1) =
        ENNReal.ofReal (Real.exp 100 - 1) ∧
      (∀ (M : ℕ),
          1 ≤ M →
            ∀ (w : (Fin M → Fin 100 → ℝ) → Fin M → ℝ),
              (∀ (z : Fin M → Fin 100 → ℝ) (j : Fin M), 0 ≤ w z j) →
                (∀ (z : Fin M → Fin 100 → ℝ), ∑ j, w z j = 1) →
                  MeasureTheory.Integrable
                      (fun z =>
                        DPTheory.Paper17.ipmLin (DPTheory.Paper17.gaussianVecMeasure μ 1)
                          (DPTheory.Paper17.staticReweightMeasure z (w z)))
                      (MeasureTheory.Measure.pi fun x => DPTheory.Paper17.gaussianVecMeasure 0 1) →
                    (∫ (z : Fin M → Fin 100 → ℝ),
                          DPTheory.Paper17.ipmLin (DPTheory.Paper17.gaussianVecMeasure μ 1)
                            (DPTheory.Paper17.staticReweightMeasure z
                              (w
                                z)) ∂MeasureTheory.Measure.pi fun x =>
                            DPTheory.Paper17.gaussianVecMeasure 0 1) ≤
                        5 →
                      Real.exp (25 / 2) ≤ ↑M) ∧
        ∀ (μhat : Fin 100 → ℝ),
          (∫ (z : Fin 10000 → Fin 100 → ℝ),
              DPTheory.Paper17.ipmLin (DPTheory.Paper17.gaussianVecMeasure μ 1)
                (DPTheory.Paper17.transportedCloud z
                  μhat) ∂MeasureTheory.Measure.pi fun x =>
                DPTheory.Paper17.gaussianVecMeasure 0 1) ≤
            1 / 10 + DPTheory.Paper17.l2Norm (μhat - μ)
```

### `DPTheory.Paper17.bandMF_replace_norm_sq_le` (`theorem`, L7865)

```lean
theorem DPTheory.Paper17.bandMF_replace_norm_sq_le :
∀ {K m b n : ℕ} {C : Fin K → Fin K → ℝ} {Δ₁ Δ₂ : Fin K → Fin m → ℝ} {M Γ : ℝ},
  0 < n →
    DPTheory.Paper17.IsBBandedLowerTri b C →
      (∀ (j : Fin K), DPTheory.Paper17.colNormSq C j ≤ M ^ 2) →
        DPTheory.Paper17.IsBMinSep b Δ₁ →
          DPTheory.Paper17.IsBMinSep b Δ₂ →
            ∑ j, DPTheory.Paper17.l2NormSq (Δ₁ j) ≤ (Γ / ↑n) ^ 2 →
              ∑ j, DPTheory.Paper17.l2NormSq (Δ₂ j) ≤ (Γ / ↑n) ^ 2 →
                ∑ i,
                    DPTheory.Paper17.l2NormSq
                      (DPTheory.Paper17.matApply C (fun j r => Δ₁ j r - Δ₂ j r) i) ≤
                  (2 * M * Γ / ↑n) ^ 2
```

### `DPTheory.Paper17.roundHist_prefixHist` (`theorem`, L7934)

```lean
theorem DPTheory.Paper17.roundHist_prefixHist :
∀ {K m : ℕ} (hm : 0 < m) (idx : Fin (K * m)) (j : Fin K)
  (hj : ↑j ≤ ↑(DPTheory.Paper17.flatRound hm idx)) (traj : Fin (K * m) → ℝ),
  DPTheory.Paper17.roundHist hm j hj (DPTheory.Paper17.prefixHist idx traj) =
    DPTheory.Paper17.fullRoundHist j traj
```

### `DPTheory.Paper17.l2Norm_clippedRecordContrib_le` (`theorem`, L7948)

```lean
theorem DPTheory.Paper17.l2Norm_clippedRecordContrib_le :
∀ {X : Type u_1} {K m : ℕ} (φ pred : (k : Fin K) → X → (Fin (↑k * m) → ℝ) → Fin m → ℝ)
  (c : (k : Fin K) → X → (Fin (↑k * m) → ℝ) → ℝ)
  (part : (k : Fin K) → X → (Fin (↑k * m) → ℝ) → Bool) {k : Fin K} {x : X} {h : Fin (↑k * m) → ℝ},
  0 ≤ c k x h →
    DPTheory.Paper17.l2Norm (DPTheory.Paper17.clippedRecordContrib φ pred c part k x h) ≤ c k x h
```

### `DPTheory.Paper17.sum_fin_mul_eq_double_sum` (`theorem`, L7979)

```lean
theorem DPTheory.Paper17.sum_fin_mul_eq_double_sum :
∀ {K m : ℕ} (hm : 0 < m) (f : Fin K → Fin m → ℝ),
  ∑ idx, f (DPTheory.Paper17.flatRound hm idx) (DPTheory.Paper17.flatCoord hm idx) = ∑ k, ∑ r, f k r
```

### `DPTheory.Paper17.theorem1_part1_firewall_addRemove_probFDP` (`theorem`, L8000)

```lean
theorem DPTheory.Paper17.theorem1_part1_firewall_addRemove_probFDP :
∀ {X : Type u_1} {K m b n : ℕ} (hm : 0 < m),
  0 < n →
    ∀ {σ Γ M : ℝ},
      0 < σ →
        0 ≤ Γ →
          0 ≤ M →
            ∀ (C : Fin K → Fin K → ℝ),
              DPTheory.Paper17.IsBBandedLowerTri b C →
                (∀ (j : Fin K), DPTheory.Paper17.colNormSq C j ≤ M ^ 2) →
                  ∀ (φ pred : (k : Fin K) → X → (Fin (↑k * m) → ℝ) → Fin m → ℝ)
                    (c : (k : Fin K) → X → (Fin (↑k * m) → ℝ) → ℝ)
                    (part : (k : Fin K) → X → (Fin (↑k * m) → ℝ) → Bool)
                    (B : Fin (K + 1) → X → (Fin (K * m) → ℝ) → ℝ),
                    (∀ (x : X) (traj : Fin (K * m) → ℝ), B 0 x traj = Γ) →
                      (∀ (k : Fin K) (x : X) (traj : Fin (K * m) → ℝ),
                          0 ≤ c k x (DPTheory.Paper17.fullRoundHist k traj) ∧
                            c k x (DPTheory.Paper17.fullRoundHist k traj) ≤ B k.castSucc x traj) →
                        (∀ (k : Fin K) (x : X) (traj : Fin (K * m) → ℝ),
                            B k.succ x traj =
                              √(B k.castSucc x traj ^ 2 -
                                  c k x (DPTheory.Paper17.fullRoundHist k traj) ^ 2)) →
                          (∀ (x : X) (traj : Fin (K * m) → ℝ),
                              DPTheory.Paper17.IsBMinSep b fun k =>
                                DPTheory.Paper17.clippedRecordContrib φ pred c part k x
                                  (DPTheory.Paper17.fullRoundHist k traj)) →
                            (∀ (k : Fin K) (x : X) (r : Fin m),
                                Measurable fun h =>
                                  DPTheory.Paper17.clippedRecordContrib φ pred c part k x h r) →
                              have v := fun k D h r =>
                                (Multiset.map
                                      (fun x =>
                                        DPTheory.Paper17.clippedRecordContrib φ pred c part k x h r)
                                      D).sum /
                                  ↑n;
                              DPTheory.ProbFDP (DPTheory.Paper17.firewallMeasureKernel hm σ C v)
                                DPTheory.AddRemoveAdj
                                (DPTheory.Paper17.gaussianTradeoff (M * Γ / (↑n * σ)))
```

### `DPTheory.Paper17.theorem1_part1_firewall_replace_probFDP` (`theorem`, L8153)

```lean
theorem DPTheory.Paper17.theorem1_part1_firewall_replace_probFDP :
∀ {X : Type u_1} [inst : DecidableEq X] {K m b n : ℕ} (hm : 0 < m),
  0 < n →
    ∀ {σ Γ M : ℝ},
      0 < σ →
        0 ≤ Γ →
          0 ≤ M →
            ∀ (C : Fin K → Fin K → ℝ),
              DPTheory.Paper17.IsBBandedLowerTri b C →
                (∀ (j : Fin K), DPTheory.Paper17.colNormSq C j ≤ M ^ 2) →
                  ∀ (φ pred : (k : Fin K) → X → (Fin (↑k * m) → ℝ) → Fin m → ℝ)
                    (c : (k : Fin K) → X → (Fin (↑k * m) → ℝ) → ℝ)
                    (part : (k : Fin K) → X → (Fin (↑k * m) → ℝ) → Bool)
                    (B : Fin (K + 1) → X → (Fin (K * m) → ℝ) → ℝ),
                    (∀ (x : X) (traj : Fin (K * m) → ℝ), B 0 x traj = Γ) →
                      (∀ (k : Fin K) (x : X) (traj : Fin (K * m) → ℝ),
                          0 ≤ c k x (DPTheory.Paper17.fullRoundHist k traj) ∧
                            c k x (DPTheory.Paper17.fullRoundHist k traj) ≤ B k.castSucc x traj) →
                        (∀ (k : Fin K) (x : X) (traj : Fin (K * m) → ℝ),
                            B k.succ x traj =
                              √(B k.castSucc x traj ^ 2 -
                                  c k x (DPTheory.Paper17.fullRoundHist k traj) ^ 2)) →
                          (∀ (x : X) (traj : Fin (K * m) → ℝ),
                              DPTheory.Paper17.IsBMinSep b fun k =>
                                DPTheory.Paper17.clippedRecordContrib φ pred c part k x
                                  (DPTheory.Paper17.fullRoundHist k traj)) →
                            (∀ (k : Fin K) (x : X) (r : Fin m),
                                Measurable fun h =>
                                  DPTheory.Paper17.clippedRecordContrib φ pred c part k x h r) →
                              have v := fun k D h r =>
                                (∑ i,
                                    DPTheory.Paper17.clippedRecordContrib φ pred c part k (D i) h
                                      r) /
                                  ↑n;
                              DPTheory.ProbFDP (DPTheory.Paper17.firewallMeasureKernel hm σ C v)
                                DPTheory.HammingAdj
                                (DPTheory.Paper17.gaussianTradeoff (2 * M * Γ / (↑n * σ)))
```

### `DPTheory.Paper17.instIsProbabilityMeasureCanonicalP` (`theorem`, L8292)

```lean
theorem DPTheory.Paper17.instIsProbabilityMeasureCanonicalP :
MeasureTheory.IsProbabilityMeasure DPTheory.Paper17.canonicalP
```

### `DPTheory.Paper17.canonicalInv_mem_Icc` (`theorem`, L8306)

```lean
theorem DPTheory.Paper17.canonicalInv_mem_Icc :
∀ {f : ℝ → ℝ},
  f 1 = 0 → ∀ {u : ℝ}, u ∈ Set.Icc 0 1 → DPTheory.Paper17.canonicalInv f u ∈ Set.Icc 0 1
```

### `DPTheory.Paper17.lt_canonicalInv_iff` (`theorem`, L8314)

```lean
theorem DPTheory.Paper17.lt_canonicalInv_iff :
∀ {f : ℝ → ℝ},
  DPTheory.IsValidTradeoff f →
    ContinuousOn f (Set.Icc 0 1) →
      f 1 = 0 →
        ∀ {u : ℝ},
          u ∈ Set.Icc 0 1 →
            ∀ {t : ℝ}, t ∈ Set.Icc 0 1 → (t < DPTheory.Paper17.canonicalInv f u ↔ u < f t)
```

### `DPTheory.Paper17.measurable_canonicalInv` (`theorem`, L8354)

```lean
theorem DPTheory.Paper17.measurable_canonicalInv :
∀ {f : ℝ → ℝ},
  DPTheory.IsValidTradeoff f →
    ContinuousOn f (Set.Icc 0 1) → f 1 = 0 → Measurable (DPTheory.Paper17.canonicalInv f)
```

### `DPTheory.Paper17.isProbabilityMeasure_canonicalQ` (`theorem`, L8391)

```lean
theorem DPTheory.Paper17.isProbabilityMeasure_canonicalQ :
∀ {f : ℝ → ℝ},
  DPTheory.IsValidTradeoff f →
    ContinuousOn f (Set.Icc 0 1) →
      f 1 = 0 → MeasureTheory.IsProbabilityMeasure (DPTheory.Paper17.canonicalQ f)
```

### `DPTheory.Paper17.canonicalQ_Ioi` (`theorem`, L8396)

```lean
theorem DPTheory.Paper17.canonicalQ_Ioi :
∀ {f : ℝ → ℝ},
  DPTheory.IsValidTradeoff f →
    ContinuousOn f (Set.Icc 0 1) →
      f 1 = 0 →
        ∀ {t : ℝ},
          t ∈ Set.Icc 0 1 → (DPTheory.Paper17.canonicalQ f) (Set.Ioi t) = ENNReal.ofReal (f t)
```

### `DPTheory.Paper17.canonicalInv_eval_eq` (`theorem`, L8415)

```lean
theorem DPTheory.Paper17.canonicalInv_eval_eq :
∀ {f : ℝ → ℝ},
  DPTheory.IsValidTradeoff f →
    ContinuousOn f (Set.Icc 0 1) →
      f 1 = 0 → ∀ {u : ℝ}, 0 ≤ u → u ≤ f 0 → f (DPTheory.Paper17.canonicalInv f u) = u
```

### `DPTheory.Paper17.canonicalQ_singleton_eq_zero` (`theorem`, L8454)

```lean
theorem DPTheory.Paper17.canonicalQ_singleton_eq_zero :
∀ {f : ℝ → ℝ},
  DPTheory.IsValidTradeoff f →
    ContinuousOn f (Set.Icc 0 1) →
      f 1 = 0 → ∀ {t : ℝ}, t ∈ Set.Ioc 0 1 → (DPTheory.Paper17.canonicalQ f) {t} = 0
```

### `DPTheory.Paper17.canonicalQ_Ici_of_pos` (`theorem`, L8477)

```lean
theorem DPTheory.Paper17.canonicalQ_Ici_of_pos :
∀ {f : ℝ → ℝ},
  DPTheory.IsValidTradeoff f →
    ContinuousOn f (Set.Icc 0 1) →
      f 1 = 0 →
        ∀ {t : ℝ},
          t ∈ Set.Ioc 0 1 → (DPTheory.Paper17.canonicalQ f) (Set.Ici t) = ENNReal.ofReal (f t)
```

### `DPTheory.Paper17.canonicalQ_Icc_zero` (`theorem`, L8488)

```lean
theorem DPTheory.Paper17.canonicalQ_Icc_zero :
∀ {f : ℝ → ℝ},
  DPTheory.IsValidTradeoff f →
    ContinuousOn f (Set.Icc 0 1) →
      f 1 = 0 →
        ∀ {t : ℝ},
          t ∈ Set.Icc 0 1 → (DPTheory.Paper17.canonicalQ f) (Set.Iic t) = ENNReal.ofReal (1 - f t)
```

### `DPTheory.Paper17.tradeoffFn_canonicalPair_eq` (`theorem`, L8499)

```lean
theorem DPTheory.Paper17.tradeoffFn_canonicalPair_eq :
∀ {f : ℝ → ℝ},
  DPTheory.IsValidTradeoff f →
    ContinuousOn f (Set.Icc 0 1) →
      f 1 = 0 →
        ∀ {α : ℝ},
          α ∈ Set.Icc 0 1 →
            DPTheory.tradeoffFn DPTheory.Paper17.canonicalP (DPTheory.Paper17.canonicalQ f) α = f α
```

### `DPTheory.Paper17.isValidTradeoff_tensorTradeoff` (`theorem`, L8939)

```lean
theorem DPTheory.Paper17.isValidTradeoff_tensorTradeoff :
∀ {f₁ f₂ : ℝ → ℝ},
  DPTheory.IsValidTradeoff f₁ →
    ContinuousOn f₁ (Set.Icc 0 1) →
      f₁ 1 = 0 →
        DPTheory.IsValidTradeoff f₂ →
          ContinuousOn f₂ (Set.Icc 0 1) →
            f₂ 1 = 0 → DPTheory.IsValidTradeoff (DPTheory.Paper17.tensorTradeoff f₁ f₂)
```

### `DPTheory.Paper17.measurable_map_prodMk` (`theorem`, L8947)

```lean
theorem DPTheory.Paper17.measurable_map_prodMk :
∀ {Ω₁ : Type u_1} {Ω₂ : Type u_2} [inst : MeasurableSpace Ω₁] [inst_1 : MeasurableSpace Ω₂]
  {K : Ω₁ → MeasureTheory.Measure Ω₂},
  Measurable K →
    ∀ [∀ (x : Ω₁), MeasureTheory.IsProbabilityMeasure (K x)],
      Measurable fun x => MeasureTheory.Measure.map (fun y => (x, y)) (K x)
```

### `DPTheory.Paper17.tradeoffFn_compProd_ge_tensor` (`theorem`, L9023)

```lean
theorem DPTheory.Paper17.tradeoffFn_compProd_ge_tensor :
∀ {Ω₁ : Type u_1} {Ω₂ : Type u_2} [inst : MeasurableSpace Ω₁] [inst_1 : MeasurableSpace Ω₂]
  (P₁ Q₁ : MeasureTheory.Measure Ω₁) [MeasureTheory.IsProbabilityMeasure P₁]
  [MeasureTheory.IsProbabilityMeasure Q₁] {K₁ K₂ : Ω₁ → MeasureTheory.Measure Ω₂},
  Measurable K₁ →
    Measurable K₂ →
      ∀ [∀ (x : Ω₁), MeasureTheory.IsProbabilityMeasure (K₁ x)]
        [∀ (x : Ω₁), MeasureTheory.IsProbabilityMeasure (K₂ x)] {f₁ f₂ : ℝ → ℝ},
        DPTheory.IsValidTradeoff f₁ →
          ContinuousOn f₁ (Set.Icc 0 1) →
            f₁ 1 = 0 →
              DPTheory.IsValidTradeoff f₂ →
                ContinuousOn f₂ (Set.Icc 0 1) →
                  f₂ 1 = 0 →
                    (∀ t ∈ Set.Icc 0 1, f₁ t ≤ DPTheory.tradeoffFn P₁ Q₁ t) →
                      (∀ (x : Ω₁), ∀ t ∈ Set.Icc 0 1, f₂ t ≤ DPTheory.tradeoffFn (K₁ x) (K₂ x) t) →
                        ∀ {α : ℝ},
                          α ∈ Set.Icc 0 1 →
                            have J₁ :=
                              P₁.bind fun x => MeasureTheory.Measure.map (fun y => (x, y)) (K₁ x);
                            have J₂ :=
                              Q₁.bind fun x => MeasureTheory.Measure.map (fun y => (x, y)) (K₂ x);
                            DPTheory.Paper17.tensorTradeoff f₁ f₂ α ≤ DPTheory.tradeoffFn J₁ J₂ α
```

### `DPTheory.Paper17.ProbFDP.adaptive_compProd` (`theorem`, L9549)

```lean
theorem DPTheory.Paper17.ProbFDP.adaptive_compProd :
∀ {α : Type u_1} {W : Type u_2} {Y : Type u_3} [inst : MeasurableSpace W]
  [inst_1 : MeasurableSpace Y] {M₁ : α → MeasureTheory.Measure W}
  {M₂ : α → W → MeasureTheory.Measure Y} {Adj : α → α → Prop} {f₁ f₂ : ℝ → ℝ},
  DPTheory.ProbFDP M₁ Adj f₁ →
    ContinuousOn f₁ (Set.Icc 0 1) →
      f₁ 1 = 0 →
        (∀ (D : α), Measurable (M₂ D)) →
          DPTheory.IsValidTradeoff f₂ →
            (∀ (w : W), DPTheory.ProbFDP (fun D => M₂ D w) Adj f₂) →
              ContinuousOn f₂ (Set.Icc 0 1) →
                f₂ 1 = 0 →
                  DPTheory.ProbFDP
                    (fun D =>
                      (M₁ D).bind fun w => MeasureTheory.Measure.map (fun y => (w, y)) (M₂ D w))
                    Adj (DPTheory.Paper17.tensorTradeoff f₁ f₂)
```

### `DPTheory.Paper17.poisson_subsample_both_orientations` (`theorem`, L9592)

```lean
theorem DPTheory.Paper17.poisson_subsample_both_orientations :
∀ {β : Type u_1} [inst : MeasurableSpace β] (P Q : MeasureTheory.Measure β)
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q] {f : ℝ → ℝ},
  DPTheory.IsValidTradeoff f →
    (∀ t ∈ Set.Icc 0 1, f t ≤ DPTheory.tradeoffFn Q P t) →
      ∀ {q qbar : ℝ},
        0 ≤ q →
          q ≤ qbar →
            qbar ≤ 1 →
              have Mq := ENNReal.ofReal q • P + ENNReal.ofReal (1 - q) • Q;
              have fq := fun u => qbar * f u + (1 - qbar) * (1 - u);
              (∀ t ∈ Set.Icc 0 1, fq t ≤ DPTheory.tradeoffFn Q Mq t) ∧
                ∀ t ∈ Set.Icc 0 1,
                  sInf {u | u ∈ Set.Icc 0 1 ∧ fq u ≤ t} ≤ DPTheory.tradeoffFn Mq Q t
```

### `DPTheory.Paper17.theorem1_part1_interleaved_blackwell_probFDP` (`theorem`, L9667)

```lean
theorem DPTheory.Paper17.theorem1_part1_interleaved_blackwell_probFDP :
∀ {α : Type u_1} {Ω_sel : Type u_2} {Ω_meas : Type u_3} {Ω_out : Type u_4}
  [inst : MeasurableSpace Ω_sel] [inst_1 : MeasurableSpace Ω_meas] [inst_2 : MeasurableSpace Ω_out]
  {Adj : α → α → Prop} (M_sel : α → MeasureTheory.Measure Ω_sel)
  (M_meas : α → Ω_sel → MeasureTheory.Measure Ω_meas),
  (∀ (D : α), Measurable (M_meas D)) →
    ∀ {f_sel : ℝ → ℝ},
      DPTheory.ProbFDP M_sel Adj f_sel →
        ContinuousOn f_sel (Set.Icc 0 1) →
          f_sel 1 = 0 →
            ∀ {μ : ℝ},
              0 ≤ μ →
                (∀ (ω : Ω_sel),
                    DPTheory.ProbFDP (fun D => M_meas D ω) Adj
                      (DPTheory.Paper17.gaussianTradeoff μ)) →
                  ∀ (interleavePost : Ω_sel × Ω_meas → MeasureTheory.Measure Ω_out),
                    Measurable interleavePost →
                      ∀
                        [∀ (p : Ω_sel × Ω_meas),
                            MeasureTheory.IsProbabilityMeasure (interleavePost p)],
                        have M_joint := fun D =>
                          (M_sel D).bind fun ω =>
                            MeasureTheory.Measure.map (fun y => (ω, y)) (M_meas D ω);
                        DPTheory.ProbFDP (fun D => (M_joint D).bind interleavePost) Adj
                          (DPTheory.Paper17.tensorTradeoff f_sel
                            (DPTheory.Paper17.gaussianTradeoff μ))
```

### `DPTheory.Paper17.instIsProbabilityMeasureUniformFintype` (`theorem`, L9712)

```lean
theorem DPTheory.Paper17.instIsProbabilityMeasureUniformFintype :
∀ (α : Type u_1) [inst : Fintype α] [inst_1 : Nonempty α] [inst_2 : MeasurableSpace α]
  [MeasurableSingletonClass α],
  MeasureTheory.IsProbabilityMeasure (DPTheory.Paper17.uniformFintypeMeasure α)
```

### `DPTheory.Paper17.theorem1_part3_fixedSplit_joint_replace_probFDP` (`theorem`, L9732)

```lean
theorem DPTheory.Paper17.theorem1_part3_fixedSplit_joint_replace_probFDP :
∀ {X : Type u_1} {W : Type u_2} {Y : Type u_3} [inst : DecidableEq X] [inst_1 : MeasurableSpace W]
  [inst_2 : MeasurableSpace Y] (n_sel n_inf : ℕ) (π : Equiv.Perm (Fin (n_sel + n_inf)))
  (M_sel : (Fin n_sel → X) → MeasureTheory.Measure W)
  (M_inf : W → (Fin n_inf → X) → MeasureTheory.Measure Y),
  (∀ (d : Fin n_inf → X), Measurable fun w => M_inf w d) →
    ∀ {f : ℝ → ℝ},
      ContinuousOn f (Set.Icc 0 1) →
        DPTheory.ProbFDP M_sel DPTheory.HammingAdj f →
          (∀ (w : W), DPTheory.ProbFDP (M_inf w) DPTheory.HammingAdj f) →
            have M_joint := fun D =>
              (M_sel (DPTheory.Paper17.permSplitSel π D)).bind fun w =>
                MeasureTheory.Measure.map (fun y => (w, y))
                  (M_inf w (DPTheory.Paper17.permSplitInf π D));
            DPTheory.ProbFDP M_joint DPTheory.HammingAdj f
```

### `DPTheory.Paper17.theorem1_part3_randomPermSplit_replace_probFDP` (`theorem`, L9910)

```lean
theorem DPTheory.Paper17.theorem1_part3_randomPermSplit_replace_probFDP :
∀ {X : Type u_1} {W : Type u_2} {Y : Type u_3} [inst : DecidableEq X] [inst_1 : MeasurableSpace W]
  [inst_2 : MeasurableSpace Y] (n_sel n_inf : ℕ) (M_sel : (Fin n_sel → X) → MeasureTheory.Measure W)
  (M_inf : W → (Fin n_inf → X) → MeasureTheory.Measure Y),
  (∀ (d : Fin n_inf → X), Measurable fun w => M_inf w d) →
    ∀ {f : ℝ → ℝ},
      ContinuousOn f (Set.Icc 0 1) →
        DPTheory.ProbFDP M_sel DPTheory.HammingAdj f →
          (∀ (w : W), DPTheory.ProbFDP (M_inf w) DPTheory.HammingAdj f) →
            have μPerm := DPTheory.Paper17.uniformFintypeMeasure (Equiv.Perm (Fin (n_sel + n_inf)));
            have M_rand := fun D =>
              μPerm.bind fun π =>
                (M_sel (DPTheory.Paper17.permSplitSel π D)).bind fun w =>
                  MeasureTheory.Measure.map (fun y => (w, y))
                    (M_inf w (DPTheory.Paper17.permSplitInf π D));
            DPTheory.ProbFDP M_rand DPTheory.HammingAdj f
```

### `DPTheory.Paper17.isProbabilityMeasure_bernoulliBoolMeasure` (`theorem`, L9957)

```lean
theorem DPTheory.Paper17.isProbabilityMeasure_bernoulliBoolMeasure :
∀ {p : ℝ},
  p ∈ Set.Icc 0 1 → MeasureTheory.IsProbabilityMeasure (DPTheory.Paper17.bernoulliBoolMeasure p)
```

### `DPTheory.Paper17.isProbabilityMeasure_bernoulliSplitList` (`theorem`, L9975)

```lean
theorem DPTheory.Paper17.isProbabilityMeasure_bernoulliSplitList :
∀ {X : Type u_1} [inst : MeasurableSpace (Multiset X × Multiset X)]
  [DiscreteMeasurableSpace (Multiset X × Multiset X)] {p : ℝ},
  p ∈ Set.Icc 0 1 →
    ∀ (l : List X), MeasureTheory.IsProbabilityMeasure (DPTheory.Paper17.bernoulliSplitList p l)
```

### `DPTheory.Paper17.bernoulliSplitList_perm` (`theorem`, L9991)

```lean
theorem DPTheory.Paper17.bernoulliSplitList_perm :
∀ {X : Type u_1} [inst : MeasurableSpace (Multiset X × Multiset X)]
  [DiscreteMeasurableSpace (Multiset X × Multiset X)] {p : ℝ},
  p ∈ Set.Icc 0 1 →
    ∀ {l₁ l₂ : List X},
      l₁.Perm l₂ →
        DPTheory.Paper17.bernoulliSplitList p l₁ = DPTheory.Paper17.bernoulliSplitList p l₂
```

### `DPTheory.Paper17.bernoulliSplitMultiset_cons` (`theorem`, L10047)

```lean
theorem DPTheory.Paper17.bernoulliSplitMultiset_cons :
∀ {X : Type u_1} [inst : MeasurableSpace (Multiset X × Multiset X)]
  [inst_1 : DiscreteMeasurableSpace (Multiset X × Multiset X)] {p : ℝ} (hp : p ∈ Set.Icc 0 1)
  (a : X) (D : Multiset X),
  DPTheory.Paper17.bernoulliSplitMultiset hp (a ::ₘ D) =
    (DPTheory.Paper17.bernoulliBoolMeasure p).bind fun b =>
      MeasureTheory.Measure.map
        (fun st => if b = true then (st.1, a ::ₘ st.2) else (a ::ₘ st.1, st.2))
        (DPTheory.Paper17.bernoulliSplitMultiset hp D)
```

### `DPTheory.Paper17.isProbabilityMeasure_bernoulliSplitMultiset` (`theorem`, L10057)

```lean
theorem DPTheory.Paper17.isProbabilityMeasure_bernoulliSplitMultiset :
∀ {X : Type u_1} [inst : MeasurableSpace (Multiset X × Multiset X)]
  [inst_1 : DiscreteMeasurableSpace (Multiset X × Multiset X)] {p : ℝ} (hp : p ∈ Set.Icc 0 1)
  (D : Multiset X),
  MeasureTheory.IsProbabilityMeasure (DPTheory.Paper17.bernoulliSplitMultiset hp D)
```

### `DPTheory.Paper17.bernoulliSplitMultiset_duplicate_card_one` (`theorem`, L10064)

```lean
theorem DPTheory.Paper17.bernoulliSplitMultiset_duplicate_card_one :
∀ {X : Type u_1} (x : X) {p : ℝ} (hp : p ∈ Set.Icc 0 1),
  ((DPTheory.Paper17.bernoulliSplitMultiset hp (x ::ₘ x ::ₘ 0)) {st | st.2.card = 1}).toReal =
    2 * p * (1 - p)
```

### `DPTheory.Paper17.theorem1_part3_bernoulliSplit_addRemove_probFDP` (`theorem`, L10102)

```lean
theorem DPTheory.Paper17.theorem1_part3_bernoulliSplit_addRemove_probFDP :
∀ {X : Type u_1} {W : Type u_2} {Y : Type u_3} [inst : MeasurableSpace W]
  [inst_1 : MeasurableSpace Y] {p : ℝ} (hp : p ∈ Set.Icc 0 1)
  (M_sel : Multiset X → MeasureTheory.Measure W) (M_inf : W → Multiset X → MeasureTheory.Measure Y),
  (∀ (d : Multiset X), Measurable fun w => M_inf w d) →
    ∀ {f : ℝ → ℝ},
      ContinuousOn f (Set.Icc 0 1) →
        DPTheory.ProbFDP M_sel DPTheory.AddRemoveAdj f →
          (∀ (w : W), DPTheory.ProbFDP (M_inf w) DPTheory.AddRemoveAdj f) →
            have runSplit := fun st =>
              (M_sel st.1).bind fun w => MeasureTheory.Measure.map (fun y => (w, y)) (M_inf w st.2);
            have M_rand := fun D => (DPTheory.Paper17.bernoulliSplitMultiset hp D).bind runSplit;
            DPTheory.ProbFDP M_rand DPTheory.AddRemoveAdj f
```

### `DPTheory.Paper17.theorem1_part3_fixedPubSizeEnsemble_probFDP` (`theorem`, L10335)

```lean
theorem DPTheory.Paper17.theorem1_part3_fixedPubSizeEnsemble_probFDP :
∀ {α : Type u_1} {Y : Type u_2} {X_syn : Type u_3} [inst : MeasurableSpace Y]
  [inst_1 : MeasurableSpace X_syn] {M : α → MeasureTheory.Measure Y} {Adj : α → α → Prop}
  {f : ℝ → ℝ},
  DPTheory.ProbFDP M Adj f →
    ∀ (B n_pub : ℕ) (sampleTable : Y → MeasureTheory.Measure (Fin n_pub → X_syn)),
      (∀ (y : Y), MeasureTheory.IsProbabilityMeasure (sampleTable y)) →
        (Measurable fun y => MeasureTheory.Measure.pi fun x => sampleTable y) →
          DPTheory.ProbFDP
            (fun D => (M D).bind fun y => MeasureTheory.Measure.pi fun x => sampleTable y) Adj f
```

### `DPTheory.Paper17.mEstimator_studentized_linearization` (`theorem`, L10360)

```lean
theorem DPTheory.Paper17.mEstimator_studentized_linearization :
∀ {p : ℕ} (θhat θ₀ s R₂ : Fin p → ℝ) (H₀ H₀_inv Hhat : Matrix (Fin p) (Fin p) ℝ)
  {C_inv hErr M lMin : ℝ},
  0 ≤ C_inv →
    0 < lMin →
      H₀_inv * H₀ = 1 →
        s + Hhat.mulVec (θhat - θ₀) + R₂ = 0 →
          (∀ (v : Fin p → ℝ),
              DPTheory.Paper17.l2Norm (H₀_inv.mulVec v) ≤ C_inv * DPTheory.Paper17.l2Norm v) →
            DPTheory.Paper17.l2Norm ((Hhat - H₀).mulVec (θhat - θ₀)) ≤
                hErr * DPTheory.Paper17.l2Norm (θhat - θ₀) →
              DPTheory.Paper17.l2Norm R₂ ≤ M / 2 * DPTheory.Paper17.l2Norm (θhat - θ₀) ^ 2 →
                have d := θhat - θ₀;
                d - -H₀_inv.mulVec s = -H₀_inv.mulVec ((Hhat - H₀).mulVec d + R₂) ∧
                  DPTheory.Paper17.l2Norm (d - -H₀_inv.mulVec s) / √lMin ≤
                    C_inv *
                      (hErr * DPTheory.Paper17.l2Norm d / √lMin +
                        M / 2 * DPTheory.Paper17.l2Norm d ^ 2 / √lMin)
```

### `DPTheory.Paper17.orthogonal_score_decomposition_and_cov_splitting` (`theorem`, L10409)

```lean
theorem DPTheory.Paper17.orthogonal_score_decomposition_and_cov_splitting :
∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) {p r : ℕ}
  (ψ : Ω → Fin p → ℝ) (b : Ω → Fin r → ℝ) (G_inv : Matrix (Fin r) (Fin r) ℝ),
  (∀ (a c : Fin r), MeasureTheory.Integrable (fun ω => b ω a * b ω c) P) →
    (∀ (i : Fin p) (a : Fin r), MeasureTheory.Integrable (fun ω => ψ ω i * b ω a) P) →
      (∀ (i j : Fin p), MeasureTheory.Integrable (fun ω => ψ ω i * ψ ω j) P) →
        (G_inv * Matrix.of fun a c => ∫ (ω : Ω), b ω a * b ω c ∂P) = 1 →
          have C_P := Matrix.of fun i a => ∫ (ω : Ω), ψ ω i * b ω a ∂P;
          have A_star := C_P * G_inv;
          have ψ_par := fun ω => A_star.mulVec (b ω);
          have r_ψ := fun ω => ψ ω - ψ_par ω;
          have J_0 := Matrix.of fun i j => ∫ (ω : Ω), ψ ω i * ψ ω j ∂P;
          have J_par := Matrix.of fun i j => ∫ (ω : Ω), ψ_par ω i * ψ_par ω j ∂P;
          have J_perp := Matrix.of fun i j => ∫ (ω : Ω), r_ψ ω i * r_ψ ω j ∂P;
          (∀ (i j : Fin p), ∫ (ω : Ω), r_ψ ω i * ψ_par ω j ∂P = 0) ∧
            J_0 = J_par + J_perp ∧
              ∀ (H₀_inv V_DP : Matrix (Fin p) (Fin p) ℝ) (n_inf : ℝ),
                have V_samp_par := fun i j => (H₀_inv * J_par * H₀_inv.transpose) i j / n_inf;
                have SigmaPerp := fun i j => (H₀_inv * J_perp * H₀_inv.transpose) i j / n_inf;
                have V_samp := fun i j => (H₀_inv * J_0 * H₀_inv.transpose) i j / n_inf;
                have V_tot := fun i j => V_samp i j + V_DP i j;
                (∀ (i j : Fin p), V_samp i j = V_samp_par i j + SigmaPerp i j) ∧
                  ∀ (c : Fin p → ℝ),
                    DPTheory.Paper17.quadForm (fun i j => V_samp_par i j + V_DP i j) c =
                      DPTheory.Paper17.quadForm V_tot c - DPTheory.Paper17.quadForm SigmaPerp c
```

### `DPTheory.Paper17.instIsProbabilityMeasureRademacher` (`theorem`, L10536)

```lean
theorem DPTheory.Paper17.instIsProbabilityMeasureRademacher :
MeasureTheory.IsProbabilityMeasure DPTheory.Paper17.rademacherMeasure
```

### `DPTheory.Paper17.instIsProbabilityMeasureFairSignLaw` (`theorem`, L10546)

```lean
theorem DPTheory.Paper17.instIsProbabilityMeasureFairSignLaw :
MeasureTheory.IsProbabilityMeasure DPTheory.Paper17.fairSignLaw
```

### `DPTheory.Paper17.fairSign_Z_plus_U_exact_moments` (`theorem`, L10549)

```lean
theorem DPTheory.Paper17.fairSign_Z_plus_U_exact_moments :
∫ (p : ℝ × ℝ), p.1 + p.2 ∂DPTheory.Paper17.fairSignLaw = 0 ∧
  ∫ (p : ℝ × ℝ), p.1 ^ 2 ∂DPTheory.Paper17.fairSignLaw = 1 ∧
    ∫ (p : ℝ × ℝ), p.2 ^ 2 ∂DPTheory.Paper17.fairSignLaw = 1 ∧
      ∫ (p : ℝ × ℝ), p.1 * p.2 ∂DPTheory.Paper17.fairSignLaw = 0 ∧
        ∫ (p : ℝ × ℝ), (p.1 + p.2) ^ 2 ∂DPTheory.Paper17.fairSignLaw = 2 ∧
          (Matrix.of fun a c =>
                ∫ (p : ℝ × ℝ), ![1, p.1] a * ![1, p.1] c ∂DPTheory.Paper17.fairSignLaw) =
              1 ∧
            (Matrix.of fun x a =>
                ∫ (p : ℝ × ℝ), (p.1 + p.2) * ![1, p.1] a ∂DPTheory.Paper17.fairSignLaw) =
              !![0, 1]
```

### `DPTheory.Paper17.studentPivot_gaussian_limit_eq` (`theorem`, L10630)

```lean
theorem DPTheory.Paper17.studentPivot_gaussian_limit_eq :
∀ {B p : ℕ},
  2 ≤ B →
    ∀ {γ s_syn : ℝ},
      0 ≤ γ →
        0 < s_syn →
          ∀ (δ_nc : ℝ) (θ₀ c : Fin p → ℝ) (θhat : ℝ × (Fin B → ℝ) → Fin B → Fin p → ℝ),
            (∀ (q : ℝ × (Fin B → ℝ)) (b : Fin B),
                DPTheory.Paper17.dotProd c (θhat q b - θ₀) = s_syn * (δ_nc + √γ * q.1 + q.2 b)) →
              (∀ (q : ℝ × (Fin B → ℝ)),
                  DPTheory.Paper17.studentPivot (θhat q) θ₀ c =
                    (δ_nc + √γ * q.1 + DPTheory.Paper17.sampleMean q.2) /
                      √((1 + 1 / ↑B) * DPTheory.Paper17.sampleVar q.2)) ∧
                MeasureTheory.Measure.map (fun q => DPTheory.Paper17.studentPivot (θhat q) θ₀ c)
                    (DPTheory.Paper17.jointLimitLaw B) =
                  MeasureTheory.Measure.map (fun x => DPTheory.Paper17.pivotScale B γ * x)
                    (DPTheory.Paper17.nonCentralTMeasure B (δ_nc / √(γ + 1 / ↑B)))
```

### `DPTheory.Paper17.hotellingF_affine_invariance` (`theorem`, L10727)

```lean
theorem DPTheory.Paper17.hotellingF_affine_invariance :
∀ {B p : ℕ},
  0 < B →
    ∀ (A : Matrix (Fin p) (Fin p) ℝ),
      IsUnit A.det →
        ∀ (θhat : Fin B → Fin p → ℝ) (θ₀ : Fin p → ℝ),
          IsUnit (Matrix.of (DPTheory.Paper17.sBet θhat)).det →
            have θtrans := fun b => θ₀ + A.mulVec (θhat b - θ₀);
            DPTheory.Paper17.hotellingT2 θtrans θ₀ = DPTheory.Paper17.hotellingT2 θhat θ₀ ∧
              DPTheory.Paper17.hotellingF θtrans θ₀ = DPTheory.Paper17.hotellingF θhat θ₀
```

### `DPTheory.Paper17.theorem2_part_a_hotelling_F_reduction` (`theorem`, L10838)

```lean
theorem DPTheory.Paper17.theorem2_part_a_hotelling_F_reduction :
∀ {B : ℕ},
  2 ≤ B →
    ∀ (θhat : Fin B → Fin 1 → ℝ) (θ₀ : Fin 1 → ℝ),
      0 < DPTheory.Paper17.sBet θhat 0 0 →
        DPTheory.Paper17.hotellingF θhat θ₀ = (DPTheory.Paper17.studentPivot θhat θ₀ fun x => 1) ^ 2
```

### `DPTheory.Paper17.lsObjectiveQ_eq_trace_expand` (`theorem`, L10900)

```lean
theorem DPTheory.Paper17.lsObjectiveQ_eq_trace_expand :
∀ {X : Type u_1} [inst : MeasurableSpace X] {p r : ℕ} (Q : MeasureTheory.Measure X)
  (ψ : X → Fin p → ℝ) (b : X → Fin r → ℝ),
  (∀ (a c : Fin r), MeasureTheory.Integrable (fun x => b x a * b x c) Q) →
    (∀ (i : Fin p) (a : Fin r), MeasureTheory.Integrable (fun x => ψ x i * b x a) Q) →
      (∀ (i j : Fin p), MeasureTheory.Integrable (fun x => ψ x i * ψ x j) Q) →
        ∀ (A : Matrix (Fin p) (Fin r) ℝ),
          DPTheory.Paper17.lsObjectiveQ Q ψ b A =
            (DPTheory.Paper17.scoreMat Q ψ).trace -
                2 * (A * (DPTheory.Paper17.crossMat Q ψ b).transpose).trace +
              (A * DPTheory.Paper17.gramMat Q b * A.transpose).trace
```

### `DPTheory.Paper17.rhoUnrep_eq_schur` (`theorem`, L10986)

```lean
theorem DPTheory.Paper17.rhoUnrep_eq_schur :
∀ {X : Type u_1} [inst : MeasurableSpace X] {p r : ℕ} (Q : MeasureTheory.Measure X)
  (ψ : X → Fin p → ℝ) (b : X → Fin r → ℝ),
  (∀ (a c : Fin r), MeasureTheory.Integrable (fun x => b x a * b x c) Q) →
    (∀ (i : Fin p) (a : Fin r), MeasureTheory.Integrable (fun x => ψ x i * b x a) Q) →
      (∀ (i j : Fin p), MeasureTheory.Integrable (fun x => ψ x i * ψ x j) Q) →
        IsUnit (DPTheory.Paper17.gramMat Q b).det →
          have G := DPTheory.Paper17.gramMat Q b;
          have C := DPTheory.Paper17.crossMat Q ψ b;
          have M := DPTheory.Paper17.scoreMat Q ψ;
          have Astar := C * G⁻¹;
          (∀ (A : Matrix (Fin p) (Fin r) ℝ),
              DPTheory.Paper17.lsObjectiveQ Q ψ b Astar ≤ DPTheory.Paper17.lsObjectiveQ Q ψ b A) ∧
            DPTheory.Paper17.lsObjectiveQ Q ψ b Astar = (M - C * G⁻¹ * C.transpose).trace ∧
              0 ≤ (M - C * G⁻¹ * C.transpose).trace ∧
                (M - C * G⁻¹ * C.transpose).trace ≤ M.trace ∧
                  (0 < M.trace →
                    DPTheory.Paper17.rhoUnrep Q ψ b =
                        √((M - C * G⁻¹ * C.transpose).trace / M.trace) ∧
                      DPTheory.Paper17.rhoUnrep Q ψ b ∈ Set.Icc 0 1)
```

### `DPTheory.Paper17.tendstoInProb_comp_continuousAt` (`theorem`, L11164)

```lean
theorem DPTheory.Paper17.tendstoInProb_comp_continuousAt :
∀ {Ω : Type u_1} {E : Type u_2} {F : Type u_3} [inst : MeasurableSpace Ω]
  [inst_1 : PseudoMetricSpace E] [inst_2 : PseudoMetricSpace F] {μ : MeasureTheory.Measure Ω}
  {X : ℕ → Ω → E} {x₀ : E} {f : E → F},
  DPTheory.Paper17.TendstoInProb μ X x₀ →
    ContinuousAt f x₀ → DPTheory.Paper17.TendstoInProb μ (fun n ω => f (X n ω)) (f x₀)
```

### `DPTheory.Paper17.tendstoInProb_prodMk` (`theorem`, L11182)

```lean
theorem DPTheory.Paper17.tendstoInProb_prodMk :
∀ {Ω : Type u_1} {E : Type u_2} {F : Type u_3} [inst : MeasurableSpace Ω]
  [inst_1 : PseudoMetricSpace E] [inst_2 : PseudoMetricSpace F] {μ : MeasureTheory.Measure Ω}
  {X : ℕ → Ω → E} {Y : ℕ → Ω → F} {x₀ : E} {y₀ : F},
  DPTheory.Paper17.TendstoInProb μ X x₀ →
    DPTheory.Paper17.TendstoInProb μ Y y₀ →
      DPTheory.Paper17.TendstoInProb μ (fun n ω => (X n ω, Y n ω)) (x₀, y₀)
```

### `DPTheory.Paper17.tendstoInProb_table_of_entries` (`theorem`, L11199)

```lean
theorem DPTheory.Paper17.tendstoInProb_table_of_entries :
∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] {m k : ℕ} {μ : MeasureTheory.Measure Ω}
  {A : ℕ → Ω → Fin m → Fin k → ℝ} {A₀ : Fin m → Fin k → ℝ},
  (∀ (i : Fin m) (j : Fin k), DPTheory.Paper17.TendstoInProb μ (fun n ω => A n ω i j) (A₀ i j)) →
    DPTheory.Paper17.TendstoInProb μ A A₀
```

### `DPTheory.Paper17.prop1_part1_consistency_in_prob` (`theorem`, L11229)

```lean
theorem DPTheory.Paper17.prop1_part1_consistency_in_prob :
∀ {Ω : Type u_1} {X : Type u_2} {Θ : Type u_3} [inst : MeasurableSpace Ω]
  [inst_1 : MeasurableSpace X] {p r : ℕ} (μ : MeasureTheory.Measure Ω) (P : MeasureTheory.Measure X)
  (Q : ℕ → Ω → MeasureTheory.Measure X) (θhat : ℕ → Ω → Θ) (θ₀ : Θ) (ψ : X → Θ → Fin p → ℝ)
  (b : X → Fin r → ℝ),
  (∀ (a c : Fin r), MeasureTheory.Integrable (fun x => b x a * b x c) P) →
    (∀ (i : Fin p) (a : Fin r), MeasureTheory.Integrable (fun x => ψ x θ₀ i * b x a) P) →
      (∀ (i j : Fin p), MeasureTheory.Integrable (fun x => ψ x θ₀ i * ψ x θ₀ j) P) →
        (∀ (n : ℕ) (ω : Ω) (a c : Fin r),
            MeasureTheory.Integrable (fun x => b x a * b x c) (Q n ω)) →
          (∀ (n : ℕ) (ω : Ω) (i : Fin p) (a : Fin r),
              MeasureTheory.Integrable (fun x => ψ x (θhat n ω) i * b x a) (Q n ω)) →
            (∀ (n : ℕ) (ω : Ω) (i j : Fin p),
                MeasureTheory.Integrable (fun x => ψ x (θhat n ω) i * ψ x (θhat n ω) j) (Q n ω)) →
              IsUnit (DPTheory.Paper17.gramMat P b).det →
                0 < (DPTheory.Paper17.scoreMat P fun x => ψ x θ₀).trace →
                  (∀ (a c : Fin r),
                      DPTheory.Paper17.TendstoInProb μ
                        (fun n ω => DPTheory.Paper17.gramMat (Q n ω) b a c)
                        (DPTheory.Paper17.gramMat P b a c)) →
                    (∀ (i : Fin p) (a : Fin r),
                        DPTheory.Paper17.TendstoInProb μ
                          (fun n ω =>
                            DPTheory.Paper17.crossMat (Q n ω) (fun x => ψ x (θhat n ω)) b i a)
                          (DPTheory.Paper17.crossMat P (fun x => ψ x θ₀) b i a)) →
                      (∀ (i j : Fin p),
                          DPTheory.Paper17.TendstoInProb μ
                            (fun n ω =>
                              DPTheory.Paper17.scoreMat (Q n ω) (fun x => ψ x (θhat n ω)) i j)
                            (DPTheory.Paper17.scoreMat P (fun x => ψ x θ₀) i j)) →
                        DPTheory.Paper17.TendstoInProb μ
                            (fun n ω =>
                              DPTheory.Paper17.rhoUnrep (Q n ω) (fun x => ψ x (θhat n ω)) b)
                            (DPTheory.Paper17.rhoUnrep P (fun x => ψ x θ₀) b) ∧
                          DPTheory.Paper17.rhoUnrep P (fun x => ψ x θ₀) b =
                            √(((DPTheory.Paper17.scoreMat P fun x => ψ x θ₀) -
                                    DPTheory.Paper17.crossMat P (fun x => ψ x θ₀) b *
                                        (DPTheory.Paper17.gramMat P b)⁻¹ *
                                      (DPTheory.Paper17.crossMat P (fun x => ψ x θ₀)
                                          b).transpose).trace /
                                (DPTheory.Paper17.scoreMat P fun x => ψ x θ₀).trace)
```

### `DPTheory.Paper17.isProbabilityMeasure_radMeasure` (`theorem`, L11516)

```lean
theorem DPTheory.Paper17.isProbabilityMeasure_radMeasure :
MeasureTheory.IsProbabilityMeasure DPTheory.Paper17.radMeasure
```

### `DPTheory.Paper17.isProbabilityMeasure_kurt3Measure` (`theorem`, L11529)

```lean
theorem DPTheory.Paper17.isProbabilityMeasure_kurt3Measure :
MeasureTheory.IsProbabilityMeasure DPTheory.Paper17.kurt3Measure
```

### `DPTheory.Paper17.prop1_part2_collapsed_Z_plus_U_model` (`theorem`, L11539)

```lean
theorem DPTheory.Paper17.prop1_part2_collapsed_Z_plus_U_model :
have P_ZU := DPTheory.Paper17.radMeasure.prod DPTheory.Paper17.radMeasure;
have Q_out := MeasureTheory.Measure.map (fun z => (z, 0)) DPTheory.Paper17.radMeasure;
have ψ := fun p x => p.1 + p.2;
have b := fun p i => if i = 0 then 1 else p.1;
MeasureTheory.IsProbabilityMeasure P_ZU ∧
  MeasureTheory.IsProbabilityMeasure Q_out ∧
    (DPTheory.Paper17.scoreMat Q_out ψ).trace = 1 ∧
      DPTheory.Paper17.rhoUnrep Q_out ψ b = 0 ∧
        (DPTheory.Paper17.scoreMat P_ZU ψ).trace = 2 ∧
          (DPTheory.Paper17.scoreMat P_ZU ψ -
                  DPTheory.Paper17.crossMat P_ZU ψ b * (DPTheory.Paper17.gramMat P_ZU b)⁻¹ *
                    (DPTheory.Paper17.crossMat P_ZU ψ b).transpose).trace =
              1 ∧
            DPTheory.Paper17.rhoUnrep P_ZU ψ b = √(1 / 2)
```

### `DPTheory.Paper17.prop1_part2_heteroskedastic_OLS_model` (`theorem`, L11654)

```lean
theorem DPTheory.Paper17.prop1_part2_heteroskedastic_OLS_model :
have P_het :=
  MeasureTheory.Measure.map (fun p => (p.1, p.2 * p.1))
    (DPTheory.Paper17.kurt3Measure.prod DPTheory.Paper17.radMeasure);
have Q_syn := DPTheory.Paper17.kurt3Measure.prod DPTheory.Paper17.radMeasure;
have ψ := fun p i => if i = 0 then p.2 else p.1 * p.2;
MeasureTheory.IsProbabilityMeasure P_het ∧
  MeasureTheory.IsProbabilityMeasure Q_syn ∧
    ∫ (p : ℝ × ℝ), p.1 ∂P_het = 0 ∧
      ∫ (p : ℝ × ℝ), p.1 ^ 2 ∂P_het = 1 ∧
        ∫ (p : ℝ × ℝ), p.2 ∂P_het = 0 ∧
          ∫ (p : ℝ × ℝ), p.2 ^ 2 ∂P_het = 1 ∧
            ∫ (p : ℝ × ℝ), p.1 * p.2 ∂P_het = 0 ∧
              ∫ (p : ℝ × ℝ), p.1 ∂Q_syn = 0 ∧
                ∫ (p : ℝ × ℝ), p.1 ^ 2 ∂Q_syn = 1 ∧
                  ∫ (p : ℝ × ℝ), p.2 ∂Q_syn = 0 ∧
                    ∫ (p : ℝ × ℝ), p.2 ^ 2 ∂Q_syn = 1 ∧
                      ∫ (p : ℝ × ℝ), p.1 * p.2 ∂Q_syn = 0 ∧
                        (DPTheory.Paper17.scoreMat P_het ψ).trace = 4 ∧
                          DPTheory.Paper17.rhoUnrep P_het ψ ψ = 0 ∧
                            (DPTheory.Paper17.scoreMat Q_syn ψ).trace = 2 ∧
                              DPTheory.Paper17.rhoUnrep Q_syn ψ ψ = 0 ∧
                                DPTheory.Paper17.scoreMat P_het ψ 1 1 = 3 ∧
                                  DPTheory.Paper17.scoreMat Q_syn ψ 1 1 = 1
```

### `DPTheory.Paper17.measurable_cosinePriorDensity` (`theorem`, L11809)

```lean
theorem DPTheory.Paper17.measurable_cosinePriorDensity :
∀ (a : ℝ), Measurable (DPTheory.Paper17.cosinePriorDensity a)
```

### `DPTheory.Paper17.isProbabilityMeasure_cosinePriorMeasure` (`theorem`, L11813)

```lean
theorem DPTheory.Paper17.isProbabilityMeasure_cosinePriorMeasure :
∀ {a : ℝ}, 0 < a → MeasureTheory.IsProbabilityMeasure (DPTheory.Paper17.cosinePriorMeasure a)
```

### `DPTheory.Paper17.cosinePriorMeasure_integral_eq` (`theorem`, L11832)

```lean
theorem DPTheory.Paper17.cosinePriorMeasure_integral_eq :
∀ {a : ℝ},
  0 < a →
    ∀ (g : ℝ → ℝ),
      ∫ (u : ℝ), g u ∂DPTheory.Paper17.cosinePriorMeasure a =
        ∫ (u : ℝ) in -a..a, g u * (1 / a * Real.cos (Real.pi * u / (2 * a)) ^ 2)
```

### `DPTheory.Paper17.cosinePriorMeasure_ae_Ioo` (`theorem`, L11847)

```lean
theorem DPTheory.Paper17.cosinePriorMeasure_ae_Ioo :
∀ {a : ℝ}, 0 < a → ∀ᵐ (u : ℝ) ∂DPTheory.Paper17.cosinePriorMeasure a, u ∈ Set.Ioo (-a) a
```

### `DPTheory.Paper17.cosinePrior_score_eq_neg_deriv_div` (`theorem`, L11871)

```lean
theorem DPTheory.Paper17.cosinePrior_score_eq_neg_deriv_div :
∀ {a u : ℝ},
  0 < a →
    u ∈ Set.Ioo (-a) a →
      0 < DPTheory.Paper17.cosinePriorDensity a u ∧
        HasDerivAt (DPTheory.Paper17.cosinePriorDensity a)
            (-(Real.pi / a ^ 2) * Real.cos (Real.pi * u / (2 * a)) *
              Real.sin (Real.pi * u / (2 * a)))
            u ∧
          DPTheory.Paper17.cosinePriorScore a u =
            -deriv (DPTheory.Paper17.cosinePriorDensity a) u /
              DPTheory.Paper17.cosinePriorDensity a u
```

### `DPTheory.Paper17.measurable_cosinePriorScore` (`theorem`, L11923)

```lean
theorem DPTheory.Paper17.measurable_cosinePriorScore :
∀ (a : ℝ), Measurable (DPTheory.Paper17.cosinePriorScore a)
```

### `DPTheory.Paper17.cosinePrior_fisherInfo_from_score` (`theorem`, L11930)

```lean
theorem DPTheory.Paper17.cosinePrior_fisherInfo_from_score :
∀ {a : ℝ},
  0 < a →
    MeasureTheory.Integrable (fun u => DPTheory.Paper17.cosinePriorScore a u ^ 2)
        (DPTheory.Paper17.cosinePriorMeasure a) ∧
      ∫ (u : ℝ), DPTheory.Paper17.cosinePriorScore a u ^ 2 ∂DPTheory.Paper17.cosinePriorMeasure a =
        Real.pi ^ 2 / a ^ 2
```

### `DPTheory.Paper17.cosinePriorMeasure_ibp` (`theorem`, L11993)

```lean
theorem DPTheory.Paper17.cosinePriorMeasure_ibp :
∀ {a : ℝ},
  0 < a →
    ∀ {h h' : ℝ → ℝ},
      (∀ u ∈ Set.Icc (-a) a, HasDerivAt h (h' u) u) →
        ContinuousOn h' (Set.Icc (-a) a) →
          ∫ (u : ℝ), h' u ∂DPTheory.Paper17.cosinePriorMeasure a =
            ∫ (u : ℝ),
              h u * DPTheory.Paper17.cosinePriorScore a u ∂DPTheory.Paper17.cosinePriorMeasure a
```

### `DPTheory.Paper17.lemma1_ghost_zero_of_score_mean_zero` (`theorem`, L12025)

```lean
theorem DPTheory.Paper17.lemma1_ghost_zero_of_score_mean_zero :
∀ {X : Type u_1} {Ω_M : Type u_2} [inst : MeasurableSpace X] [inst_1 : MeasurableSpace Ω_M]
  {m d : ℕ} (P : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure P]
  (M : (Fin (m + 1) → X) → MeasureTheory.Measure Ω_M) (s : X → Fin d → ℝ) (θhat : Ω_M → Fin d → ℝ)
  (θ a : Fin d → ℝ) (i : Fin (m + 1)),
  (∀ (j : Fin d), ∫ (x : X), s x j ∂P = 0) →
    (∀ (D : Fin (m + 1) → X) (j : Fin d),
        MeasureTheory.Integrable (fun m_out => θhat m_out j - θ j) (M D)) →
      (∀ (D_minus : Fin m → X) (j : Fin d),
          MeasureTheory.Integrable
            (fun x' => ∫ (m_out : Ω_M), θhat m_out j - θ j ∂M (i.insertNth x' D_minus)) P) →
        (∀ (j : Fin d),
            MeasureTheory.Integrable
              (fun p =>
                (a j * ∫ (x' : X), ∫ (m_out : Ω_M), θhat m_out j - θ j ∂M (i.insertNth x' p.2) ∂P) *
                  s p.1 j)
              (P.prod (MeasureTheory.Measure.pi fun x => P))) →
          (∫ (D : Fin (m + 1) → X),
              ∫ (x' : X),
                ∫ (m_out : Ω_M),
                  ∑ j,
                    a j * (θhat m_out j - θ j) *
                      s (D i)
                        j ∂M (Function.update D i x') ∂P ∂MeasureTheory.Measure.pi fun x => P) =
            0
```

### `DPTheory.Paper17.lemma1_ghost_sq_of_fisher_bound` (`theorem`, L12088)

```lean
theorem DPTheory.Paper17.lemma1_ghost_sq_of_fisher_bound :
∀ {X : Type u_1} {Ω_M : Type u_2} [inst : MeasurableSpace X] [inst_1 : MeasurableSpace Ω_M]
  {m d : ℕ} (P : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure P]
  (M : (Fin (m + 1) → X) → MeasureTheory.Measure Ω_M)
  [∀ (D : Fin (m + 1) → X), MeasureTheory.IsProbabilityMeasure (M D)] (s : X → Fin d → ℝ)
  (θhat : Ω_M → Fin d → ℝ) (θ a lam : Fin d → ℝ) (i : Fin (m + 1)),
  (∀ (v : Fin d → ℝ), ∫ (x : X), (∑ j, v j * s x j) ^ 2 ∂P ≤ ∑ j, v j ^ 2 * lam j) →
    (∀ (D_minus : Fin m → X),
        MeasureTheory.Integrable
          (fun q =>
            ∫ (m_out : Ω_M),
              (∑ j, a j * (θhat m_out j - θ j) * s q.1 j) ^ 2 ∂M (i.insertNth q.2 D_minus))
          (P.prod P)) →
      (∀ (D_minus : Fin m → X) (x' : X),
          MeasureTheory.Integrable (fun q => (∑ j, a j * (θhat q.2 j - θ j) * s q.1 j) ^ 2)
            (P.prod (M (i.insertNth x' D_minus)))) →
        MeasureTheory.Integrable
            (fun p =>
              ∫ (x' : X),
                ∫ (m_out : Ω_M),
                  (∑ j, a j * (θhat m_out j - θ j) * s p.1 j) ^ 2 ∂M (i.insertNth x' p.2) ∂P)
            (P.prod (MeasureTheory.Measure.pi fun x => P)) →
          MeasureTheory.Integrable
              (fun D => ∫ (m_out : Ω_M), ∑ j, a j ^ 2 * lam j * (θhat m_out j - θ j) ^ 2 ∂M D)
              (MeasureTheory.Measure.pi fun x => P) →
            (∀ (D : Fin (m + 1) → X),
                MeasureTheory.Integrable
                  (fun m_out => ∑ j, a j ^ 2 * lam j * (θhat m_out j - θ j) ^ 2) (M D)) →
              (∀ (D_minus : Fin m → X),
                  MeasureTheory.Integrable
                    (fun x' =>
                      ∫ (m_out : Ω_M),
                        ∑ j, a j ^ 2 * lam j * (θhat m_out j - θ j) ^ 2 ∂M (i.insertNth x' D_minus))
                    P) →
                (∫ (D : Fin (m + 1) → X),
                    ∫ (x' : X),
                      ∫ (m_out : Ω_M),
                        (∑ j, a j * (θhat m_out j - θ j) * s (D i) j) ^
                          2 ∂M (Function.update D i x') ∂P ∂MeasureTheory.Measure.pi fun x => P) ≤
                  ∫ (D : Fin (m + 1) → X),
                    ∫ (m_out : Ω_M),
                      ∑ j,
                        a j ^ 2 * lam j *
                          (θhat m_out j - θ j) ^ 2 ∂M D ∂MeasureTheory.Measure.pi fun x => P
```

### `DPTheory.Paper17.hasDerivAt_gaussianPDFReal_mean` (`theorem`, L12192)

```lean
theorem DPTheory.Paper17.hasDerivAt_gaussianPDFReal_mean :
∀ (x u : ℝ),
  HasDerivAt (fun t => ProbabilityTheory.gaussianPDFReal t 1 x)
    ((x - u) * ProbabilityTheory.gaussianPDFReal u 1 x) u
```

### `DPTheory.Paper17.gaussianPDFReal_one_le_dom` (`theorem`, L12208)

```lean
theorem DPTheory.Paper17.gaussianPDFReal_one_le_dom :
∀ {U u : ℝ},
  |u| ≤ U →
    ∀ (x : ℝ),
      ProbabilityTheory.gaussianPDFReal u 1 x ≤
        √2 * Real.exp (U ^ 2 / 2) * ProbabilityTheory.gaussianPDFReal 0 2 x
```

### `DPTheory.Paper17.lintegral_fin_prod_pi` (`theorem`, L12235)

```lean
theorem DPTheory.Paper17.lintegral_fin_prod_pi :
∀ {α : Type u_1} [inst : MeasurableSpace α] {m : ℕ} (μ : Fin m → MeasureTheory.Measure α)
  [∀ (i : Fin m), MeasureTheory.SigmaFinite (μ i)] (f : Fin m → α → ENNReal),
  (∀ (i : Fin m), Measurable (f i)) →
    ∫⁻ (x : Fin m → α), ∏ i, f i (x i) ∂MeasureTheory.Measure.pi μ = ∏ i, ∫⁻ (t : α), f i t ∂μ i
```

### `DPTheory.Paper17.gaussianVecMeasure_eq_withDensity` (`theorem`, L12263)

```lean
theorem DPTheory.Paper17.gaussianVecMeasure_eq_withDensity :
∀ {d : ℕ} (θ : Fin d → ℝ),
  DPTheory.Paper17.gaussianVecMeasure θ 1 =
    (MeasureTheory.Measure.pi fun x => MeasureTheory.volume).withDensity fun x =>
      ∏ k, ProbabilityTheory.gaussianPDF (θ k) 1 (x k)
```

### `DPTheory.Paper17.integral_gaussianVecMeasure_eq_volume` (`theorem`, L12289)

```lean
theorem DPTheory.Paper17.integral_gaussianVecMeasure_eq_volume :
∀ {d : ℕ} (θ : Fin d → ℝ) (g : (Fin d → ℝ) → ℝ),
  ∫ (x : Fin d → ℝ), g x ∂DPTheory.Paper17.gaussianVecMeasure θ 1 =
    ∫ (x : Fin d → ℝ),
      g x *
        ∏ k,
          ProbabilityTheory.gaussianPDFReal (θ k) 1
            (x k) ∂MeasureTheory.Measure.pi fun x => MeasureTheory.volume
```

### `DPTheory.Paper17.gaussianSampleMeasure_eq_withDensity` (`theorem`, L12306)

```lean
theorem DPTheory.Paper17.gaussianSampleMeasure_eq_withDensity :
∀ {n d : ℕ} (θ : Fin d → ℝ),
  (MeasureTheory.Measure.pi fun x => DPTheory.Paper17.gaussianVecMeasure θ 1) =
    (MeasureTheory.Measure.pi fun x =>
          MeasureTheory.Measure.pi fun x => MeasureTheory.volume).withDensity
      fun D => ∏ i, ∏ k, ProbabilityTheory.gaussianPDF (θ k) 1 (D i k)
```

### `DPTheory.Paper17.integral_gaussianSampleMeasure_eq_volume` (`theorem`, L12331)

```lean
theorem DPTheory.Paper17.integral_gaussianSampleMeasure_eq_volume :
∀ {n d : ℕ} (θ : Fin d → ℝ) (g : (Fin n → Fin d → ℝ) → ℝ),
  (∫ (D : Fin n → Fin d → ℝ),
      g D ∂MeasureTheory.Measure.pi fun x => DPTheory.Paper17.gaussianVecMeasure θ 1) =
    ∫ (D : Fin n → Fin d → ℝ),
      g D *
        ∏ i,
          ∏ k,
            ProbabilityTheory.gaussianPDFReal (θ k) 1
              (D i
                k) ∂MeasureTheory.Measure.pi fun x =>
        MeasureTheory.Measure.pi fun x => MeasureTheory.volume
```

### `DPTheory.Paper17.gaussianSample_hasDerivAt_and_continuous_deriv` (`theorem`, L12356)

```lean
theorem DPTheory.Paper17.gaussianSample_hasDerivAt_and_continuous_deriv :
∀ {n d : ℕ} (θ : Fin d → ℝ) (j : Fin d) (f : (Fin n → Fin d → ℝ) → ℝ),
  Measurable f →
    ∀ {B : ℝ},
      0 ≤ B →
        (∀ (D : Fin n → Fin d → ℝ), |f D| ≤ B) →
          have F := fun u =>
            ∫ (D : Fin n → Fin d → ℝ),
              f
                D ∂MeasureTheory.Measure.pi fun x =>
                DPTheory.Paper17.gaussianVecMeasure (Function.update θ j u) 1;
          have F' := fun u =>
            ∫ (D : Fin n → Fin d → ℝ),
              f D *
                ∑ i,
                  (D i j -
                    u) ∂MeasureTheory.Measure.pi fun x =>
                DPTheory.Paper17.gaussianVecMeasure (Function.update θ j u) 1;
          (∀ (u : ℝ), HasDerivAt F (F' u) u) ∧ Continuous F'
```

### `DPTheory.Paper17.gaussianVec_score_moments` (`theorem`, L12648)

```lean
theorem DPTheory.Paper17.gaussianVec_score_moments :
∀ {n d : ℕ} (θ : Fin d → ℝ),
  (∀ (j : Fin d), ∫ (x : Fin d → ℝ), x j - θ j ∂DPTheory.Paper17.gaussianVecMeasure θ 1 = 0) ∧
    (∀ (v : Fin d → ℝ),
        ∫ (x : Fin d → ℝ), (∑ j, v j * (x j - θ j)) ^ 2 ∂DPTheory.Paper17.gaussianVecMeasure θ 1 =
          ∑ j, v j ^ 2) ∧
      (∀ (j : Fin d),
          (∫ (D : Fin n → Fin d → ℝ),
              (∑ i, (D i j - θ j)) ^
                2 ∂MeasureTheory.Measure.pi fun x => DPTheory.Paper17.gaussianVecMeasure θ 1) =
            ↑n) ∧
        ∀ (j : Fin d),
          (∫ (D : Fin n → Fin d → ℝ),
              ∑ i,
                (D i j -
                  θ j) ∂MeasureTheory.Measure.pi fun x => DPTheory.Paper17.gaussianVecMeasure θ 1) =
            0
```

### `DPTheory.Paper17.integrable_eval_pi` (`theorem`, L12820)

```lean
theorem DPTheory.Paper17.integrable_eval_pi :
∀ {ι : Type u_1} {α : Type u_2} [inst : Fintype ι] [inst_1 : MeasurableSpace α]
  (μ : ι → MeasureTheory.Measure α) [∀ (i : ι), MeasureTheory.IsProbabilityMeasure (μ i)] (i : ι)
  (f : α → ℝ),
  MeasureTheory.Integrable f (μ i) →
    MeasureTheory.Integrable (fun x => f (x i)) (MeasureTheory.Measure.pi μ)
```

### `DPTheory.Paper17.integrable_mul_eval_pi` (`theorem`, L12826)

```lean
theorem DPTheory.Paper17.integrable_mul_eval_pi :
∀ {m : ℕ} {α : Type u_1} [inst : MeasurableSpace α] (μ : Fin (m + 1) → MeasureTheory.Measure α)
  [∀ (i : Fin (m + 1)), MeasureTheory.IsProbabilityMeasure (μ i)] {i i' : Fin (m + 1)},
  i ≠ i' →
    ∀ (f g : α → ℝ),
      MeasureTheory.Integrable f (μ i) →
        MeasureTheory.Integrable g (μ i') →
          MeasureTheory.Integrable (fun x => f (x i) * g (x i')) (MeasureTheory.Measure.pi μ)
```

### `DPTheory.Paper17.gaussianSample_score_integrable` (`theorem`, L12839)

```lean
theorem DPTheory.Paper17.gaussianSample_score_integrable :
∀ {n d : ℕ} (θ : Fin d → ℝ),
  (∀ (j : Fin d),
      MeasureTheory.Integrable (fun x => x j - θ j) (DPTheory.Paper17.gaussianVecMeasure θ 1)) ∧
    (∀ (j : Fin d),
        MeasureTheory.Integrable (fun x => (x j - θ j) ^ 2)
          (DPTheory.Paper17.gaussianVecMeasure θ 1)) ∧
      (∀ (j : Fin d),
          MeasureTheory.Integrable (fun D => ∑ i, (D i j - θ j))
            (MeasureTheory.Measure.pi fun x => DPTheory.Paper17.gaussianVecMeasure θ 1)) ∧
        ∀ (j : Fin d),
          MeasureTheory.Integrable (fun D => (∑ i, (D i j - θ j)) ^ 2)
            (MeasureTheory.Measure.pi fun x => DPTheory.Paper17.gaussianVecMeasure θ 1)
```

### `DPTheory.Paper17.measurable_integral_of_bounded` (`theorem`, L12879)

```lean
theorem DPTheory.Paper17.measurable_integral_of_bounded :
∀ {α : Type u_1} {Ω_M : Type u_2} [inst : MeasurableSpace α] [inst_1 : MeasurableSpace Ω_M]
  {M : α → MeasureTheory.Measure Ω_M},
  Measurable M →
    (∀ (D : α), MeasureTheory.IsProbabilityMeasure (M D)) →
      ∀ {g : Ω_M → ℝ},
        Measurable g →
          ∀ {B : ℝ}, (∀ (m : Ω_M), |g m| ≤ B) → Measurable fun D => ∫ (m : Ω_M), g m ∂M D
```

### `DPTheory.Paper17.theorem3_part1_clamped_vanTrees` (`theorem`, L12901)

```lean
theorem DPTheory.Paper17.theorem3_part1_clamped_vanTrees :
∀ {m_d m_n : ℕ} {a : ℝ},
  0 < a →
    ∀ {Ω_M : Type u_1} [inst : MeasurableSpace Ω_M]
      (M : (Fin (m_n + 1) → Fin (m_d + 1) → ℝ) → MeasureTheory.Measure Ω_M),
      Measurable M →
        (∀ (D : Fin (m_n + 1) → Fin (m_d + 1) → ℝ), MeasureTheory.IsProbabilityMeasure (M D)) →
          ∀ (θhat : Ω_M → Fin (m_d + 1) → ℝ),
            (∀ (j : Fin (m_d + 1)), Measurable fun m => θhat m j) →
              (∀ (m : Ω_M) (j : Fin (m_d + 1)), |θhat m j| ≤ a) →
                have prior :=
                  MeasureTheory.Measure.pi fun x => DPTheory.Paper17.cosinePriorMeasure a;
                have Pn := fun θ =>
                  MeasureTheory.Measure.pi fun x => DPTheory.Paper17.gaussianVecMeasure θ 1;
                have r := fun j =>
                  ∫ (θ : Fin (m_d + 1) → ℝ),
                    ∫ (D : Fin (m_n + 1) → Fin (m_d + 1) → ℝ),
                      ∫ (m : Ω_M), (θhat m j - θ j) ^ 2 ∂M D ∂Pn θ ∂prior;
                (∀ (j : Fin (m_d + 1)), (↑(m_n + 1) + Real.pi ^ 2 / a ^ 2)⁻¹ ≤ r j) ∧
                  (∀ (j : Fin (m_d + 1)),
                      ∫ (θ : Fin (m_d + 1) → ℝ),
                          DPTheory.Paper17.cosinePriorScore a (θ j) ^ 2 ∂prior =
                        Real.pi ^ 2 / a ^ 2) ∧
                    (∀ (w : Fin (m_d + 1) → ℝ),
                        ∑ i,
                            ∫ (θ : Fin (m_d + 1) → ℝ),
                              ∫ (D : Fin (m_n + 1) → Fin (m_d + 1) → ℝ),
                                ∫ (m : Ω_M),
                                  ∑ j, w j * (θhat m j - θ j) * (D i j - θ j) ∂M D ∂Pn θ ∂prior =
                          ∑ j, w j +
                            ∑ j,
                              w j *
                                ∫ (θ : Fin (m_d + 1) → ℝ),
                                  (∫ (D : Fin (m_n + 1) → Fin (m_d + 1) → ℝ),
                                      ∫ (m : Ω_M), θhat m j - θ j ∂M D ∂Pn θ) *
                                    DPTheory.Paper17.cosinePriorScore a (θ j) ∂prior) ∧
                      (∀ (j : Fin (m_d + 1)),
                          (∀ (θ : Fin (m_d + 1) → ℝ),
                              MeasureTheory.Integrable (fun D => ∫ (m : Ω_M), θhat m j - θ j ∂M D)
                                (Pn θ)) ∧
                            (∀ (θ : Fin (m_d + 1) → ℝ),
                                MeasureTheory.Integrable
                                  (fun D => ∫ (m : Ω_M), (θhat m j - θ j) ^ 2 ∂M D) (Pn θ)) ∧
                              MeasureTheory.Integrable
                                  (fun θ =>
                                    (∫ (D : Fin (m_n + 1) → Fin (m_d + 1) → ℝ),
                                        ∫ (m : Ω_M), θhat m j - θ j ∂M D ∂Pn θ) ^
                                      2)
                                  prior ∧
                                MeasureTheory.Integrable
                                    (fun θ => DPTheory.Paper17.cosinePriorScore a (θ j) ^ 2) prior ∧
                                  MeasureTheory.Integrable
                                      (fun θ =>
                                        (∫ (D : Fin (m_n + 1) → Fin (m_d + 1) → ℝ),
                                            ∫ (m : Ω_M), θhat m j - θ j ∂M D ∂Pn θ) *
                                          DPTheory.Paper17.cosinePriorScore a (θ j))
                                      prior ∧
                                    MeasureTheory.Integrable
                                      (fun θ =>
                                        ∫ (D : Fin (m_n + 1) → Fin (m_d + 1) → ℝ),
                                          ∫ (m : Ω_M), (θhat m j - θ j) ^ 2 ∂M D ∂Pn θ)
                                      prior) ∧
                        ∀ (i : Fin (m_n + 1)) (w : Fin (m_d + 1) → ℝ),
                          MeasureTheory.Integrable
                            (fun θ =>
                              ∫ (D : Fin (m_n + 1) → Fin (m_d + 1) → ℝ),
                                ∫ (m : Ω_M), ∑ j, w j * (θhat m j - θ j) * (D i j - θ j) ∂M D ∂Pn θ)
                            prior
```

### `DPTheory.Paper17.theorem3_part1_clamped_fvt` (`theorem`, L13570)

```lean
theorem DPTheory.Paper17.theorem3_part1_clamped_fvt :
∀ {m_d m_n : ℕ} {a μ_DP : ℝ},
  0 < a →
    ∀ {Ω_M : Type u_1} [inst : MeasurableSpace Ω_M]
      (M : (Fin (m_n + 1) → Fin (m_d + 1) → ℝ) → MeasureTheory.Measure Ω_M),
      Measurable M →
        DPTheory.ProbFDP M DPTheory.HammingAdj (DPTheory.Paper17.gaussianTradeoff μ_DP) →
          ∀ (θhat : Ω_M → Fin (m_d + 1) → ℝ),
            (∀ (j : Fin (m_d + 1)), Measurable fun m => θhat m j) →
              (∀ (m : Ω_M) (j : Fin (m_d + 1)), |θhat m j| ≤ a) →
                have prior :=
                  MeasureTheory.Measure.pi fun x => DPTheory.Paper17.cosinePriorMeasure a;
                have Pn := fun θ =>
                  MeasureTheory.Measure.pi fun x => DPTheory.Paper17.gaussianVecMeasure θ 1;
                have r := fun j =>
                  ∫ (θ : Fin (m_d + 1) → ℝ),
                    ∫ (D : Fin (m_n + 1) → Fin (m_d + 1) → ℝ),
                      ∫ (m : Ω_M), (θhat m j - θ j) ^ 2 ∂M D ∂Pn θ ∂prior;
                ∑ j, max 0 (1 - √(r j * (Real.pi ^ 2 / a ^ 2))) ^ 2 / (1 * r j) ≤
                  ↑(m_n + 1) ^ 2 * (Real.exp (μ_DP ^ 2) - 1)
```

### `DPTheory.Paper17.theorem3_part1_minimax_W1_end_to_end` (`theorem`, L14289)

```lean
theorem DPTheory.Paper17.theorem3_part1_minimax_W1_end_to_end :
∀ {d n : ℕ},
  1 ≤ d →
    1 ≤ n →
      ∀ {R_W μ_DP : ℝ},
        0 < R_W →
          0 < μ_DP →
            ∀ {Ω_M : Type u_1} [inst : MeasurableSpace Ω_M]
              (M : (Fin n → Fin d → ℝ) → MeasureTheory.Measure Ω_M),
              Measurable M →
                DPTheory.ProbFDP M DPTheory.HammingAdj (DPTheory.Paper17.gaussianTradeoff μ_DP) →
                  ∀ (synthLaw : Ω_M → MeasureTheory.Measure (Fin d → ℝ)),
                    (∀ (m : Ω_M), MeasureTheory.IsProbabilityMeasure (synthLaw m)) →
                      (∀ (m : Ω_M) (j : Fin d),
                          MeasureTheory.Integrable (fun x => x j) (synthLaw m)) →
                        (∀ (j : Fin d),
                            Measurable fun m => DPTheory.Paper17.meanVec (synthLaw m) j) →
                          ENNReal.ofReal
                              ((1 / (2 * Real.pi) *
                                  min R_W (√(↑d / ↑n) + ↑d / (↑n * √(Real.exp (μ_DP ^ 2) - 1)))) ^
                                2) ≤
                            DPTheory.Paper17.minimaxW1Risk M synthLaw R_W
```

### `DPTheory.Paper17.gronwall_ode_W1_coupling_bound` (`theorem`, L14530)

```lean
theorem DPTheory.Paper17.gronwall_ode_W1_coupling_bound :
∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] {d : ℕ} (P : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure P] (Z1 Zstar1 : Ω → Fin d → ℝ),
  Measurable Z1 →
    Measurable Zstar1 →
      ∀ {L_v : ℝ} (errSq : Ω → ℝ),
        (∀ (ω : Ω), 0 ≤ errSq ω) →
          MeasureTheory.Integrable errSq P →
            (∀ (ω : Ω), DPTheory.Paper17.l2Norm (Z1 ω - Zstar1 ω) ≤ Real.exp L_v * √(errSq ω)) →
              DPTheory.Paper17.wasserstein1 (MeasureTheory.Measure.map Z1 P)
                  (MeasureTheory.Measure.map Zstar1 P) ≤
                Real.exp L_v * √(∫ (ω : Ω), errSq ω ∂P)
```

### `DPTheory.Paper17.flow_matching_pythagorean_condExp` (`theorem`, L14609)

```lean
theorem DPTheory.Paper17.flow_matching_pythagorean_condExp :
∀ {Ω : Type u_1} {m m0 : MeasurableSpace Ω} {d : ℕ},
  m ≤ m0 →
    ∀ (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
      (v target : Ω → Fin d → ℝ),
      (∀ (j : Fin d), MeasureTheory.StronglyMeasurable fun ω => v ω j) →
        (∀ (j : Fin d), MeasureTheory.Integrable (fun ω => target ω j) P) →
          (∀ (j : Fin d), MeasureTheory.Integrable (fun ω => v ω j ^ 2) P) →
            (∀ (j : Fin d), MeasureTheory.Integrable (fun ω => target ω j ^ 2) P) →
              (∀ (j : Fin d), MeasureTheory.Integrable (fun ω => v ω j * target ω j) P) →
                (∀ (j : Fin d),
                    MeasureTheory.Integrable (fun ω => v ω j * P[fun ω' => target ω' j | m] ω) P) →
                  (∀ (j : Fin d),
                      MeasureTheory.Integrable
                        (fun ω => P[fun ω' => target ω' j | m] ω * target ω j) P) →
                    (∀ (j : Fin d),
                        MeasureTheory.Integrable (fun ω => P[fun ω' => target ω' j | m] ω ^ 2) P) →
                      have vstar := fun ω j => P[fun ω' => target ω' j | m] ω;
                      ∫ (ω : Ω), DPTheory.Paper17.dotProd (v ω - vstar ω) (vstar ω - target ω) ∂P =
                          0 ∧
                        ∫ (ω : Ω), DPTheory.Paper17.l2NormSq (v ω - target ω) ∂P =
                          ∫ (ω : Ω), DPTheory.Paper17.l2NormSq (v ω - vstar ω) ∂P +
                            ∫ (ω : Ω), DPTheory.Paper17.l2NormSq (vstar ω - target ω) ∂P
```

### `DPTheory.Paper17.gaussianReal_exp_sq_div_four` (`theorem`, L14690)

```lean
theorem DPTheory.Paper17.gaussianReal_exp_sq_div_four :
MeasureTheory.Integrable (fun z => Real.exp (z ^ 2 / 4)) (ProbabilityTheory.gaussianReal 0 1) ∧
  ∫ (z : ℝ), Real.exp (z ^ 2 / 4) ∂ProbabilityTheory.gaussianReal 0 1 = √2
```

### `DPTheory.Paper17.gaussianVecMeasure_map_add` (`theorem`, L14726)

```lean
theorem DPTheory.Paper17.gaussianVecMeasure_map_add :
∀ {d : ℕ} (μ a : Fin d → ℝ) (v : NNReal),
  DPTheory.Paper17.gaussianVecMeasure (μ + a) v =
    MeasureTheory.Measure.map (fun z => z + a) (DPTheory.Paper17.gaussianVecMeasure μ v)
```

### `DPTheory.Paper17.gaussianVec_exp_normSq_div_four` (`theorem`, L14743)

```lean
theorem DPTheory.Paper17.gaussianVec_exp_normSq_div_four :
∀ (d : ℕ),
  MeasureTheory.Integrable (fun z => Real.exp (DPTheory.Paper17.l2NormSq z / 4))
      (DPTheory.Paper17.gaussianVecMeasure 0 1) ∧
    ∫ (z : Fin d → ℝ),
        Real.exp (DPTheory.Paper17.l2NormSq z / 4) ∂DPTheory.Paper17.gaussianVecMeasure 0 1 =
      √2 ^ d
```

### `DPTheory.Paper17.gaussianVec_clip_tail_bound` (`theorem`, L14760)

```lean
theorem DPTheory.Paper17.gaussianVec_clip_tail_bound :
∀ {d : ℕ} (μ : Fin d → ℝ) {R_W t C : ℝ},
  DPTheory.Paper17.l2Norm μ ≤ R_W →
    0 < t →
      R_W + t ≤ C →
        MeasureTheory.Integrable
            (fun x => DPTheory.Paper17.l2Norm (DPTheory.Paper17.clipL2 C x - x))
            (DPTheory.Paper17.gaussianVecMeasure μ 1) ∧
          ∫ (x : Fin d → ℝ),
              DPTheory.Paper17.l2Norm
                (DPTheory.Paper17.clipL2 C x - x) ∂DPTheory.Paper17.gaussianVecMeasure μ 1 ≤
            2 / t * Real.exp (-t ^ 2 / 4) * √2 ^ d
```

### `DPTheory.Paper17.p17_integrable_eval_pi` (`theorem`, L14853)

```lean
theorem DPTheory.Paper17.p17_integrable_eval_pi :
∀ {ι : Type u_1} {α : Type u_2} [inst : Fintype ι] [inst_1 : MeasurableSpace α]
  (μ : ι → MeasureTheory.Measure α) [∀ (i : ι), MeasureTheory.IsProbabilityMeasure (μ i)] (i : ι)
  (f : α → ℝ),
  MeasureTheory.Integrable f (μ i) →
    MeasureTheory.Integrable (fun x => f (x i)) (MeasureTheory.Measure.pi μ)
```

### `DPTheory.Paper17.gaussianVecMeasure_zero_l2Norm_le` (`theorem`, L14859)

```lean
theorem DPTheory.Paper17.gaussianVecMeasure_zero_l2Norm_le :
∀ (d : ℕ) {σ : ℝ},
  0 ≤ σ →
    MeasureTheory.Integrable (fun η => DPTheory.Paper17.l2Norm η)
        (DPTheory.Paper17.gaussianVecMeasure 0 (DPTheory.Paper17.nnSq σ)) ∧
      ∫ (η : Fin d → ℝ),
          DPTheory.Paper17.l2Norm
            η ∂DPTheory.Paper17.gaussianVecMeasure 0 (DPTheory.Paper17.nnSq σ) ≤
        σ * √↑d
```

### `DPTheory.Paper17.p17_rawBar_sq_int` (`theorem`, L14908)

```lean
theorem DPTheory.Paper17.p17_rawBar_sq_int :
∀ {n d : ℕ},
  1 ≤ n →
    ∀ (μ : Fin d → ℝ),
      MeasureTheory.Integrable
          (fun D => DPTheory.Paper17.l2NormSq ((fun j => (∑ i, D i j) / ↑n) - μ))
          (MeasureTheory.Measure.pi fun x => DPTheory.Paper17.gaussianVecMeasure μ 1) ∧
        (∫ (D : Fin n → Fin d → ℝ),
            DPTheory.Paper17.l2NormSq
              ((fun j => (∑ i, D i j) / ↑n) -
                μ) ∂MeasureTheory.Measure.pi fun x => DPTheory.Paper17.gaussianVecMeasure μ 1) =
          ↑d / ↑n
```

### `DPTheory.Paper17.privateMeanMech_joint_expected_l2_error` (`theorem`, L15020)

```lean
theorem DPTheory.Paper17.privateMeanMech_joint_expected_l2_error :
∀ {n d : ℕ},
  1 ≤ n →
    ∀ (μ : Fin d → ℝ) {R_W t C μ_DP : ℝ},
      DPTheory.Paper17.l2Norm μ ≤ R_W →
        0 < t →
          R_W + t ≤ C →
            0 < μ_DP →
              (∫ (D : Fin n → Fin d → ℝ),
                  ∫ (μhat : Fin d → ℝ),
                    DPTheory.Paper17.l2Norm
                      (μhat -
                        μ) ∂DPTheory.Paper17.privateMeanMech C μ_DP
                      D ∂MeasureTheory.Measure.pi fun x =>
                    DPTheory.Paper17.gaussianVecMeasure μ 1) ≤
                √(↑d / ↑n) + 2 * C / (↑n * μ_DP) * √↑d + 2 / t * Real.exp (-t ^ 2 / 4) * √2 ^ d
```

### `DPTheory.Paper17.theorem3_part3_joint_private_transport_ipm_upper` (`theorem`, L15162)

```lean
theorem DPTheory.Paper17.theorem3_part3_joint_private_transport_ipm_upper :
∀ {n M d : ℕ},
  1 ≤ n →
    1 ≤ M →
      ∀ (μ : Fin d → ℝ) {R_W t C μ_DP : ℝ},
        DPTheory.Paper17.l2Norm μ ≤ R_W →
          0 < t →
            R_W + t ≤ C →
              0 < μ_DP →
                (∫ (D : Fin n → Fin d → ℝ),
                    ∫ (μhat : Fin d → ℝ),
                      ∫ (z : Fin M → Fin d → ℝ),
                        DPTheory.Paper17.ipmLin (DPTheory.Paper17.gaussianVecMeasure μ 1)
                          (DPTheory.Paper17.transportedCloud z
                            μhat) ∂MeasureTheory.Measure.pi fun x =>
                          DPTheory.Paper17.gaussianVecMeasure 0
                            1 ∂DPTheory.Paper17.privateMeanMech C μ_DP
                        D ∂MeasureTheory.Measure.pi fun x =>
                      DPTheory.Paper17.gaussianVecMeasure μ 1) ≤
                  √(↑d / ↑M) + √(↑d / ↑n) + 2 * C / (↑n * μ_DP) * √↑d +
                    2 / t * Real.exp (-t ^ 2 / 4) * √2 ^ d
```

### `DPTheory.Paper17.theorem3_part3_joint_private_transport_ipm_integrable` (`theorem`, L15338)

```lean
theorem DPTheory.Paper17.theorem3_part3_joint_private_transport_ipm_integrable :
∀ {n M d : ℕ},
  1 ≤ n →
    1 ≤ M →
      ∀ (μ : Fin d → ℝ) {R_W t C μ_DP : ℝ},
        DPTheory.Paper17.l2Norm μ ≤ R_W →
          0 < t →
            R_W + t ≤ C →
              0 < μ_DP →
                (∀ (μhat : Fin d → ℝ),
                    MeasureTheory.Integrable
                      (fun z =>
                        DPTheory.Paper17.ipmLin (DPTheory.Paper17.gaussianVecMeasure μ 1)
                          (DPTheory.Paper17.transportedCloud z μhat))
                      (MeasureTheory.Measure.pi fun x => DPTheory.Paper17.gaussianVecMeasure 0 1)) ∧
                  (∀ (D : Fin n → Fin d → ℝ),
                      MeasureTheory.Integrable
                        (fun μhat =>
                          ∫ (z : Fin M → Fin d → ℝ),
                            DPTheory.Paper17.ipmLin (DPTheory.Paper17.gaussianVecMeasure μ 1)
                              (DPTheory.Paper17.transportedCloud z
                                μhat) ∂MeasureTheory.Measure.pi fun x =>
                              DPTheory.Paper17.gaussianVecMeasure 0 1)
                        (DPTheory.Paper17.privateMeanMech C μ_DP D)) ∧
                    MeasureTheory.Integrable
                      (fun D =>
                        ∫ (μhat : Fin d → ℝ),
                          ∫ (z : Fin M → Fin d → ℝ),
                            DPTheory.Paper17.ipmLin (DPTheory.Paper17.gaussianVecMeasure μ 1)
                              (DPTheory.Paper17.transportedCloud z
                                μhat) ∂MeasureTheory.Measure.pi fun x =>
                              DPTheory.Paper17.gaussianVecMeasure 0
                                1 ∂DPTheory.Paper17.privateMeanMech C μ_DP D)
                      (MeasureTheory.Measure.pi fun x => DPTheory.Paper17.gaussianVecMeasure μ 1)
```

### `DPTheory.Paper17.example1_d100_num_bound` (`theorem`, L15513)

```lean
theorem DPTheory.Paper17.example1_d100_num_bound :
∀ {n M d : ℕ},
  n = 10000 →
    M = 10000 →
      d = 100 →
        √(↑d / ↑M) + √(↑d / ↑n) + 2 * 40 / (↑n * 1) * √↑d +
            2 / 30 * Real.exp (-30 ^ 2 / 4) * √2 ^ d <
          3 / 10
```

### `DPTheory.Paper17.example1_d100_joint_separation_aux` (`theorem`, L15550)

```lean
theorem DPTheory.Paper17.example1_d100_joint_separation_aux :
∀ {n M d : ℕ},
  n = 10000 →
    M = 10000 →
      d = 100 →
        ∀ (μ : Fin d → ℝ),
          DPTheory.Paper17.l2Norm μ ≤ 10 →
            (∫ (D : Fin n → Fin d → ℝ),
                ∫ (μhat : Fin d → ℝ),
                  ∫ (z : Fin M → Fin d → ℝ),
                    DPTheory.Paper17.ipmLin (DPTheory.Paper17.gaussianVecMeasure μ 1)
                      (DPTheory.Paper17.transportedCloud z
                        μhat) ∂MeasureTheory.Measure.pi fun x =>
                      DPTheory.Paper17.gaussianVecMeasure 0
                        1 ∂DPTheory.Paper17.privateMeanMech 40 1
                    D ∂MeasureTheory.Measure.pi fun x => DPTheory.Paper17.gaussianVecMeasure μ 1) <
              3 / 10
```

### `DPTheory.Paper17.example1_d100_joint_separation` (`theorem`, L15560)

```lean
theorem DPTheory.Paper17.example1_d100_joint_separation :
∀ (μ : Fin 100 → ℝ),
  DPTheory.Paper17.l2Norm μ ≤ 10 →
    (∫ (D : Fin 10000 → Fin 100 → ℝ),
        ∫ (μhat : Fin 100 → ℝ),
          ∫ (z : Fin 10000 → Fin 100 → ℝ),
            DPTheory.Paper17.ipmLin (DPTheory.Paper17.gaussianVecMeasure μ 1)
              (DPTheory.Paper17.transportedCloud z
                μhat) ∂MeasureTheory.Measure.pi fun x =>
              DPTheory.Paper17.gaussianVecMeasure 0
                1 ∂DPTheory.Paper17.privateMeanMech 40 1
            D ∂MeasureTheory.Measure.pi fun x => DPTheory.Paper17.gaussianVecMeasure μ 1) <
      3 / 10
```

### `DPTheory.Paper17.HasFiniteFirstMoment.coord_integrable` (`theorem`, L15583)

```lean
theorem DPTheory.Paper17.HasFiniteFirstMoment.coord_integrable :
∀ {d : ℕ} {P : MeasureTheory.Measure (Fin d → ℝ)},
  DPTheory.Paper17.HasFiniteFirstMoment P → ∀ (j : Fin d), MeasureTheory.Integrable (fun x => x j) P
```

### `DPTheory.Paper17.wasserstein1_wellDefined_of_hasFiniteFirstMoment` (`theorem`, L15593)

```lean
theorem DPTheory.Paper17.wasserstein1_wellDefined_of_hasFiniteFirstMoment :
∀ {d : ℕ} (P Q : MeasureTheory.Measure (Fin d → ℝ)),
  DPTheory.Paper17.HasFiniteFirstMoment P →
    DPTheory.Paper17.HasFiniteFirstMoment Q →
      have S :=
        {v |
          ∃ g,
            (∀ (x y : Fin d → ℝ), |g x - g y| ≤ DPTheory.Paper17.l2Norm (x - y)) ∧
              MeasureTheory.Integrable g P ∧
                MeasureTheory.Integrable g Q ∧
                  v = ∫ (x : Fin d → ℝ), g x ∂P - ∫ (x : Fin d → ℝ), g x ∂Q};
      S.Nonempty ∧
        BddAbove S ∧
          0 ≤ DPTheory.Paper17.wasserstein1 P Q ∧
            DPTheory.Paper17.wasserstein1 P Q ≤
                ∫ (x : Fin d → ℝ), DPTheory.Paper17.l2Norm x ∂P +
                  ∫ (x : Fin d → ℝ), DPTheory.Paper17.l2Norm x ∂Q ∧
              DPTheory.Paper17.wasserstein1 P P = 0 ∧
                DPTheory.Paper17.wasserstein1 P Q = DPTheory.Paper17.wasserstein1 Q P
```

### `DPTheory.Paper17.studentPivot_abs_le_iff_of_pos` (`theorem`, L15659)

```lean
theorem DPTheory.Paper17.studentPivot_abs_le_iff_of_pos :
∀ {B p : ℕ},
  0 < B →
    ∀ (θhat : Fin B → Fin p → ℝ) (θ₀ c : Fin p → ℝ) {q : ℝ},
      0 < DPTheory.Paper17.quadForm (DPTheory.Paper17.sBet θhat) c →
        (|DPTheory.Paper17.studentPivot θhat θ₀ c| ≤ q ↔
          |DPTheory.Paper17.dotProd c (DPTheory.Paper17.ensembleMean θhat - θ₀)| ≤
            q * √((1 + 1 / ↑B) * DPTheory.Paper17.quadForm (DPTheory.Paper17.sBet θhat) c))
```

### `DPTheory.Paper17.theorem2_part_c_fixed_bias_pivot_collapse_div` (`theorem`, L15675)

```lean
theorem DPTheory.Paper17.theorem2_part_c_fixed_bias_pivot_collapse_div :
∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure μ] (X D : ℕ → Ω → ℝ) {c₀ : ℝ},
  0 < c₀ →
    (∀ (n : ℕ), ∀ᵐ (ω : Ω) ∂μ, 0 < D n ω) →
      (∀ ε > 0, Filter.Tendsto (fun n => μ {ω | ε < |D n ω|}) Filter.atTop (nhds 0)) →
        Filter.Tendsto (fun n => μ {ω | |X n ω| < c₀ / 2}) Filter.atTop (nhds 0) →
          ∀ {q : ℝ},
            0 < q → Filter.Tendsto (fun n => μ {ω | |X n ω / D n ω| ≤ q}) Filter.atTop (nhds 0)
```

### `DPTheory.Paper17.theorem3_part2_randomized_static_reweighting_barrier` (`theorem`, L15724)

```lean
theorem DPTheory.Paper17.theorem3_part2_randomized_static_reweighting_barrier :
∀ {Ω_ξ : Type u_1} {X : Type u_2} [inst : MeasurableSpace Ω_ξ] [inst_1 : MeasurableSpace X] {M : ℕ}
  (ν : MeasureTheory.Measure Ω_ξ) [MeasureTheory.IsProbabilityMeasure ν]
  (Q₀ : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure Q₀]
  (w : Ω_ξ → (Fin M → X) → Fin M → ℝ),
  (∀ (ξ : Ω_ξ) (z : Fin M → X) (j : Fin M), 0 ≤ w ξ z j) →
    (∀ (ξ : Ω_ξ) (z : Fin M → X), ∑ j, w ξ z j = 1) →
      ∀ {E : Set X},
        MeasurableSet E →
          ∫ (ξ : Ω_ξ),
              ∫ (z : Fin M → X),
                ∑ j,
                  w ξ z j *
                    E.indicator (fun x => 1) (z j) ∂MeasureTheory.Measure.pi fun x => Q₀ ∂ν ≤
            1 - (1 - (Q₀ E).toReal) ^ M
```

### `DPTheory.Paper17.wasserstein2_gaussianVec_one` (`theorem`, L15799)

```lean
theorem DPTheory.Paper17.wasserstein2_gaussianVec_one :
∀ {d : ℕ} (μ : Fin d → ℝ),
  DPTheory.Paper17.wasserstein2 (DPTheory.Paper17.gaussianVecMeasure μ 1)
      (DPTheory.Paper17.gaussianVecMeasure 0 1) =
    DPTheory.Paper17.l2Norm μ
```

### `DPTheory.Paper17.remark4_gaussian_centered_ball_le` (`theorem`, L15882)

```lean
theorem DPTheory.Paper17.remark4_gaussian_centered_ball_le :
∀ {d : ℕ} (μ a : Fin d → ℝ) {r : ℝ},
  0 ≤ r →
    (DPTheory.Paper17.gaussianVecMeasure μ 1) {x | DPTheory.Paper17.l2Norm (x - a) ≤ r} ≤
      (DPTheory.Paper17.gaussianVecMeasure 0 1) {x | DPTheory.Paper17.l2Norm x ≤ r}
```

### `DPTheory.Paper17.gaussianReal_laplace_sq` (`theorem`, L16021)

```lean
theorem DPTheory.Paper17.gaussianReal_laplace_sq :
∀ {t : ℝ},
  0 < t →
    MeasureTheory.Integrable (fun z => Real.exp (-t * z ^ 2)) (ProbabilityTheory.gaussianReal 0 1) ∧
      ∫ (z : ℝ), Real.exp (-t * z ^ 2) ∂ProbabilityTheory.gaussianReal 0 1 = (√(1 + 2 * t))⁻¹
```

### `DPTheory.Paper17.remark4_gaussian_chiSq_chernoff` (`theorem`, L16067)

```lean
theorem DPTheory.Paper17.remark4_gaussian_chiSq_chernoff :
∀ {d : ℕ} (μ a : Fin d → ℝ) {r t : ℝ},
  0 ≤ r →
    0 < t →
      ((DPTheory.Paper17.gaussianVecMeasure μ 1) {x | DPTheory.Paper17.l2Norm (x - a) ≤ r}).toReal ≤
        Real.exp (t * r ^ 2) * (√(1 + 2 * t))⁻¹ ^ d
```

### `DPTheory.Paper17.remark4_d100_numerical_floor` (`theorem`, L16118)

```lean
theorem DPTheory.Paper17.remark4_d100_numerical_floor :
∀ (μ a : Fin 100 → ℝ),
  58 / 10 <
      6 *
        (1 -
          270000 *
            ((DPTheory.Paper17.gaussianVecMeasure μ 1)
                {x | DPTheory.Paper17.l2Norm (x - a) ≤ 6}).toReal) ∧
    48 / 10 <
      5 *
        (1 -
          ↑(10 ^ 12) *
            ((DPTheory.Paper17.gaussianVecMeasure μ 1)
                {x | DPTheory.Paper17.l2Norm (x - a) ≤ 5}).toReal)
```

### `DPTheory.Paper17.erratum_lemma1_square_before_pospart_false` (`theorem`, L16432)

```lean
theorem DPTheory.Paper17.erratum_lemma1_square_before_pospart_false :
have r := 4;
have J := 1;
have lam := 1;
have κ := 0;
max 0 (1 - √(r * J)) ^ 2 / (lam * r) = 0 ∧
  max 0 (1 - √(r * J)) ^ 2 / (lam * r) ≤ 1 ^ 2 * κ ∧
    (1 - √(r * J)) ^ 2 / (lam * r) = 1 / 4 ∧ 1 ^ 2 * κ < (1 - √(r * J)) ^ 2 / (lam * r)
```

### `DPTheory.Paper17.erratum_ipmLin_does_not_imply_wasserstein1` (`theorem`, L16452)

```lean
theorem DPTheory.Paper17.erratum_ipmLin_does_not_imply_wasserstein1 :
have μ := fun x => 1;
have P := DPTheory.Paper17.gaussianVecMeasure μ 1;
have Q := MeasureTheory.Measure.dirac μ;
DPTheory.Paper17.ipmLin P Q = 0 ∧ 1 / 2 < DPTheory.Paper17.wasserstein1 P Q
```

### `DPTheory.Paper17.theorem3_part3_localized_chiSq_prob_bound` (`theorem`, L16625)

```lean
theorem DPTheory.Paper17.theorem3_part3_localized_chiSq_prob_bound :
∀ {n d : ℕ},
  1 ≤ n →
    ∀ (μ : Fin d → ℝ) {R_W t C μ_DP η : ℝ},
      DPTheory.Paper17.l2Norm μ ≤ R_W →
        0 < t →
          R_W + t ≤ C →
            0 < μ_DP →
              0 < η →
                have Pn :=
                  MeasureTheory.Measure.pi fun x => DPTheory.Paper17.gaussianVecMeasure μ 1;
                have rη := √(Real.log (1 + η));
                ∫⁻ (D : Fin n → Fin d → ℝ),
                    (DPTheory.Paper17.privateMeanMech C μ_DP D)
                      {μhat |
                        ENNReal.ofReal η ≤
                          DPTheory.chiSqDiv (DPTheory.Paper17.gaussianVecMeasure μ 1)
                            (DPTheory.Paper17.gaussianVecMeasure μhat 1)} ∂Pn ≤
                  ENNReal.ofReal
                    ((√(↑d / ↑n) + 2 * C / (↑n * μ_DP) * √↑d +
                        2 / t * Real.exp (-t ^ 2 / 4) * √2 ^ d) /
                      rη)
```

### `DPTheory.Paper17.tradeoffFn_one_eq_zero` (`theorem`, L16963)

```lean
theorem DPTheory.Paper17.tradeoffFn_one_eq_zero :
∀ {β : Type u_1} [inst : MeasurableSpace β] (P Q : MeasureTheory.Measure β)
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q],
  DPTheory.tradeoffFn P Q 1 = 0
```

### `DPTheory.Paper17.continuousOn_tradeoffFn` (`theorem`, L16976)

```lean
theorem DPTheory.Paper17.continuousOn_tradeoffFn :
∀ {β : Type u_1} [inst : MeasurableSpace β] (P Q : MeasureTheory.Measure β)
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q],
  ContinuousOn (DPTheory.tradeoffFn P Q) (Set.Icc 0 1)
```

### `DPTheory.Paper17.tensorTradeoff_one_eq_zero` (`theorem`, L17138)

```lean
theorem DPTheory.Paper17.tensorTradeoff_one_eq_zero :
∀ {f₁ f₂ : ℝ → ℝ},
  DPTheory.IsValidTradeoff f₁ →
    ContinuousOn f₁ (Set.Icc 0 1) →
      f₁ 1 = 0 →
        DPTheory.IsValidTradeoff f₂ →
          ContinuousOn f₂ (Set.Icc 0 1) → f₂ 1 = 0 → DPTheory.Paper17.tensorTradeoff f₁ f₂ 1 = 0
```

### `DPTheory.Paper17.continuousOn_tensorTradeoff` (`theorem`, L17146)

```lean
theorem DPTheory.Paper17.continuousOn_tensorTradeoff :
∀ {f₁ f₂ : ℝ → ℝ},
  DPTheory.IsValidTradeoff f₁ →
    ContinuousOn f₁ (Set.Icc 0 1) →
      f₁ 1 = 0 →
        DPTheory.IsValidTradeoff f₂ →
          ContinuousOn f₂ (Set.Icc 0 1) →
            f₂ 1 = 0 → ContinuousOn (DPTheory.Paper17.tensorTradeoff f₁ f₂) (Set.Icc 0 1)
```

### `DPTheory.Paper17.tensorList_regular` (`theorem`, L17154)

```lean
theorem DPTheory.Paper17.tensorList_regular :
∀ (fs : List (ℝ → ℝ)),
  (∀ f ∈ fs, DPTheory.IsValidTradeoff f ∧ ContinuousOn f (Set.Icc 0 1) ∧ f 1 = 0) →
    DPTheory.IsValidTradeoff (DPTheory.Paper17.tensorList fs) ∧
      ContinuousOn (DPTheory.Paper17.tensorList fs) (Set.Icc 0 1) ∧
        DPTheory.Paper17.tensorList fs 1 = 0
```

### `DPTheory.Paper17.measurable_finSnoc` (`theorem`, L17185)

```lean
theorem DPTheory.Paper17.measurable_finSnoc :
∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] (K : ℕ), Measurable fun p => Fin.snoc p.1 p.2
```

### `DPTheory.Paper17.measurable_finCons` (`theorem`, L17197)

```lean
theorem DPTheory.Paper17.measurable_finCons :
∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] (K : ℕ), Measurable fun p => Fin.cons p.1 p.2
```

### `DPTheory.Paper17.tradeoffFn_map_ge` (`theorem`, L17209)

```lean
theorem DPTheory.Paper17.tradeoffFn_map_ge :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace α] [inst_1 : MeasurableSpace β]
  (P Q : MeasureTheory.Measure α) [MeasureTheory.IsProbabilityMeasure P]
  [MeasureTheory.IsProbabilityMeasure Q] {g : α → β},
  Measurable g →
    ∀ (t : ℝ),
      DPTheory.tradeoffFn P Q t ≤
        DPTheory.tradeoffFn (MeasureTheory.Measure.map g P) (MeasureTheory.Measure.map g Q) t
```

### `DPTheory.Paper17.isProbabilityMeasure_adaptiveTranscript` (`theorem`, L17238)

```lean
theorem DPTheory.Paper17.isProbabilityMeasure_adaptiveTranscript :
∀ {α : Type u_1} {Ω : Type u_2} [inst : MeasurableSpace Ω] (K : ℕ)
  (M_step : (k : Fin K) → α → (Fin ↑k → Ω) → MeasureTheory.Measure Ω),
  (∀ (k : Fin K) (D : α), Measurable (M_step k D)) →
    (∀ (k : Fin K) (D : α) (h : Fin ↑k → Ω), MeasureTheory.IsProbabilityMeasure (M_step k D h)) →
      ∀ (D : α), MeasureTheory.IsProbabilityMeasure (DPTheory.Paper17.adaptiveTranscript K M_step D)
```

### `DPTheory.Paper17.ProbFDP.adaptive_compProd_list` (`theorem`, L17264)

```lean
theorem DPTheory.Paper17.ProbFDP.adaptive_compProd_list :
∀ {α : Type u_1} {Ω : Type u_2} [inst : MeasurableSpace Ω] {Adj : α → α → Prop} (K : ℕ)
  (M_step : (k : Fin K) → α → (Fin ↑k → Ω) → MeasureTheory.Measure Ω) (f : Fin K → ℝ → ℝ),
  (∀ (k : Fin K) (D : α), Measurable (M_step k D)) →
    (∀ (k : Fin K), DPTheory.IsValidTradeoff (f k)) →
      (∀ (k : Fin K) (h : Fin ↑k → Ω), DPTheory.ProbFDP (fun D => M_step k D h) Adj (f k)) →
        (∀ (k : Fin K), ContinuousOn (f k) (Set.Icc 0 1)) →
          (∀ (k : Fin K), f k 1 = 0) →
            DPTheory.ProbFDP (DPTheory.Paper17.adaptiveTranscript K M_step) Adj
              (DPTheory.Paper17.tensorList (List.ofFn f))
```

### `DPTheory.Paper17.poissonSubsampleRaw_props` (`theorem`, L17521)

```lean
theorem DPTheory.Paper17.poissonSubsampleRaw_props :
∀ {q : ℝ},
  q ∈ Set.Icc 0 1 →
    ∀ {f : ℝ → ℝ},
      DPTheory.IsValidTradeoff f →
        ContinuousOn f (Set.Icc 0 1) →
          f 1 = 0 →
            AntitoneOn (DPTheory.Paper17.poissonSubsampleRaw q f) (Set.Icc 0 1) ∧
              ContinuousOn (DPTheory.Paper17.poissonSubsampleRaw q f) (Set.Icc 0 1) ∧
                DPTheory.Paper17.poissonSubsampleRaw q f 1 = 0 ∧
                  ∀ t ∈ Set.Icc 0 1,
                    0 ≤ DPTheory.Paper17.poissonSubsampleRaw q f t ∧
                      DPTheory.Paper17.poissonSubsampleRaw q f t ≤ 1 - t
```

### `DPTheory.Paper17.poissonSubsampleRawInv_props` (`theorem`, L17539)

```lean
theorem DPTheory.Paper17.poissonSubsampleRawInv_props :
∀ {q : ℝ},
  q ∈ Set.Icc 0 1 →
    ∀ {f : ℝ → ℝ},
      DPTheory.IsValidTradeoff f →
        ContinuousOn f (Set.Icc 0 1) →
          f 1 = 0 →
            (∀ t ∈ Set.Icc 0 1,
                0 ≤ DPTheory.Paper17.poissonSubsampleRawInv q f t ∧
                  DPTheory.Paper17.poissonSubsampleRawInv q f t ≤ 1 - t) ∧
              ∀ u ∈ Set.Icc 0 1,
                ∀ v ∈ Set.Icc 0 1,
                  min (DPTheory.Paper17.poissonSubsampleRaw q f u)
                        (DPTheory.Paper17.poissonSubsampleRawInv q f u) ≤
                      v ↔
                    min (DPTheory.Paper17.poissonSubsampleRaw q f v)
                        (DPTheory.Paper17.poissonSubsampleRawInv q f v) ≤
                      u
```

### `DPTheory.Paper17.poissonSubsampleCurve_properties` (`theorem`, L17581)

```lean
theorem DPTheory.Paper17.poissonSubsampleCurve_properties :
∀ {q : ℝ},
  q ∈ Set.Icc 0 1 →
    ∀ {f : ℝ → ℝ},
      DPTheory.IsValidTradeoff f →
        ContinuousOn f (Set.Icc 0 1) →
          f 1 = 0 →
            DPTheory.IsValidTradeoff (DPTheory.Paper17.poissonSubsampleCurve q f) ∧
              ContinuousOn (DPTheory.Paper17.poissonSubsampleCurve q f) (Set.Icc 0 1) ∧
                DPTheory.Paper17.poissonSubsampleCurve q f 1 = 0 ∧
                  (∀ t ∈ Set.Icc 0 1,
                      DPTheory.Paper17.poissonSubsampleCurve q f t ≤
                        min (DPTheory.Paper17.poissonSubsampleRaw q f t)
                          (DPTheory.Paper17.poissonSubsampleRawInv q f t)) ∧
                    ∀ α ∈ Set.Icc 0 1,
                      ∀ β ∈ Set.Icc 0 1,
                        DPTheory.Paper17.poissonSubsampleCurve q f α ≤ β ↔
                          DPTheory.Paper17.poissonSubsampleCurve q f β ≤ α
```

### `DPTheory.Paper17.poissonSubsampleCurve_le_both_orientations` (`theorem`, L17711)

```lean
theorem DPTheory.Paper17.poissonSubsampleCurve_le_both_orientations :
∀ {β : Type u_1} [inst : MeasurableSpace β] (P Q : MeasureTheory.Measure β)
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q] {f : ℝ → ℝ},
  DPTheory.IsValidTradeoff f →
    ContinuousOn f (Set.Icc 0 1) →
      f 1 = 0 →
        (∀ t ∈ Set.Icc 0 1, f t ≤ DPTheory.tradeoffFn Q P t) →
          ∀ {q qbar : ℝ},
            0 ≤ q →
              q ≤ qbar →
                qbar ≤ 1 →
                  have Mq := ENNReal.ofReal q • P + ENNReal.ofReal (1 - q) • Q;
                  (∀ t ∈ Set.Icc 0 1,
                      DPTheory.Paper17.poissonSubsampleCurve qbar f t ≤
                        DPTheory.tradeoffFn Q Mq t) ∧
                    ∀ t ∈ Set.Icc 0 1,
                      DPTheory.Paper17.poissonSubsampleCurve qbar f t ≤ DPTheory.tradeoffFn Mq Q t
```

### `DPTheory.Paper17.theorem1_part1_poisson_subsampled_iterated_probFDP` (`theorem`, L17728)

```lean
theorem DPTheory.Paper17.theorem1_part1_poisson_subsampled_iterated_probFDP :
∀ {X : Type u_1} {K m : ℕ} {n σ : ℝ},
  0 < n →
    0 < σ →
      ∀ (qbar cbar : Fin K → ℝ) (hqbar : ∀ (k : Fin K), qbar k ∈ Set.Icc 0 1),
        (∀ (k : Fin K), 0 ≤ cbar k) →
          ∀ (q : (k : Fin K) → (Fin ↑k → Fin m → ℝ) → ℝ)
            (hq_le : ∀ (k : Fin K) (h : Fin ↑k → Fin m → ℝ), 0 ≤ q k h ∧ q k h ≤ qbar k)
            (φ : (k : Fin K) → X → (Fin ↑k → Fin m → ℝ) → Fin m → ℝ),
            (∀ (k : Fin K) (x : X) (h : Fin ↑k → Fin m → ℝ),
                DPTheory.Paper17.l2Norm (φ k x h) ≤ cbar k) →
              (∀ (k : Fin K) (D : Multiset X),
                  Measurable fun h =>
                    (DPTheory.Paper17.bernoulliSplitMultiset ⋯ D).bind fun st =>
                      DPTheory.Paper17.gaussianVecMeasure
                        (fun r => (Multiset.map (fun x => φ k x h r) st.2).sum / n)
                        (DPTheory.Paper17.nnSq σ)) →
                have roundStep := fun k D h =>
                  (DPTheory.Paper17.bernoulliSplitMultiset ⋯ D).bind fun st =>
                    DPTheory.Paper17.gaussianVecMeasure
                      (fun r => (Multiset.map (fun x => φ k x h r) st.2).sum / n)
                      (DPTheory.Paper17.nnSq σ);
                DPTheory.ProbFDP (DPTheory.Paper17.adaptiveTranscript K roundStep)
                  DPTheory.AddRemoveAdj
                  (DPTheory.Paper17.tensorList
                    (List.ofFn fun k =>
                      DPTheory.Paper17.poissonSubsampleCurve (qbar k)
                        (DPTheory.Paper17.gaussianTradeoff (cbar k / (n * σ)))))
```

### `DPTheory.Paper17.theorem1_part1_alternating_adaptive_probFDP` (`theorem`, L17903)

```lean
theorem DPTheory.Paper17.theorem1_part1_alternating_adaptive_probFDP :
∀ {α : Type u_1} {Ω_sel : Type u_2} {Ω_meas : Type u_3} [inst : MeasurableSpace Ω_sel]
  [inst_1 : MeasurableSpace Ω_meas] {Adj : α → α → Prop} (K : ℕ)
  (Select : (k : Fin K) → α → (Fin ↑k → Ω_sel × Ω_meas) → MeasureTheory.Measure Ω_sel)
  (Meas : (k : Fin K) → α → (Fin ↑k → Ω_sel × Ω_meas) → Ω_sel → MeasureTheory.Measure Ω_meas)
  (f_sel f_meas : Fin K → ℝ → ℝ),
  (∀ (k : Fin K) (D : α), Measurable (Select k D)) →
    (∀ (k : Fin K) (D : α), Measurable fun p => Meas k D p.1 p.2) →
      (∀ (k : Fin K), DPTheory.IsValidTradeoff (f_sel k)) →
        (∀ (k : Fin K), ContinuousOn (f_sel k) (Set.Icc 0 1)) →
          (∀ (k : Fin K), f_sel k 1 = 0) →
            (∀ (k : Fin K), DPTheory.IsValidTradeoff (f_meas k)) →
              (∀ (k : Fin K), ContinuousOn (f_meas k) (Set.Icc 0 1)) →
                (∀ (k : Fin K), f_meas k 1 = 0) →
                  (∀ (k : Fin K) (h : Fin ↑k → Ω_sel × Ω_meas),
                      DPTheory.ProbFDP (fun D => Select k D h) Adj (f_sel k)) →
                    (∀ (k : Fin K) (h : Fin ↑k → Ω_sel × Ω_meas) (s : Ω_sel),
                        DPTheory.ProbFDP (fun D => Meas k D h s) Adj (f_meas k)) →
                      DPTheory.ProbFDP (DPTheory.Paper17.alternatingTranscript K Select Meas) Adj
                        (DPTheory.Paper17.tensorList
                          (List.ofFn fun k => DPTheory.Paper17.tensorTradeoff (f_sel k) (f_meas k)))
```

### `DPTheory.Paper17.tradeoffFn_pi_canonical_ge_tensorList` (`theorem`, L17989)

```lean
theorem DPTheory.Paper17.tradeoffFn_pi_canonical_ge_tensorList :
∀ (K : ℕ) (f : Fin K → ℝ → ℝ),
  (∀ (k : Fin K), DPTheory.IsValidTradeoff (f k)) →
    (∀ (k : Fin K), ContinuousOn (f k) (Set.Icc 0 1)) →
      (∀ (k : Fin K), f k 1 = 0) →
        ∀ t ∈ Set.Icc 0 1,
          DPTheory.Paper17.tensorList (List.ofFn f) t ≤
            DPTheory.tradeoffFn (MeasureTheory.Measure.pi fun x => DPTheory.Paper17.canonicalP)
              (MeasureTheory.Measure.pi fun k => DPTheory.Paper17.canonicalQ (f k)) t
```

### `DPTheory.Paper17.alternatingTranscript_eq_bind_latentSim` (`theorem`, L18078)

```lean
theorem DPTheory.Paper17.alternatingTranscript_eq_bind_latentSim :
∀ {α : Type u_1} {Ω_sel : Type u_2} {Ω_meas : Type u_3} [inst : MeasurableSpace Ω_sel]
  [inst_1 : MeasurableSpace Ω_meas] (K : ℕ)
  (Select : (k : Fin K) → α → (Fin ↑k → Ω_sel × Ω_meas) → MeasureTheory.Measure Ω_sel)
  (Sim : (k : Fin K) → (Fin ↑k → Ω_sel × Ω_meas) → ℝ → MeasureTheory.Measure Ω_sel)
  (Meas : (k : Fin K) → α → (Fin ↑k → Ω_sel × Ω_meas) → Ω_sel → MeasureTheory.Measure Ω_meas)
  (ν : Fin K → MeasureTheory.Measure ℝ) [∀ (k : Fin K), MeasureTheory.IsProbabilityMeasure (ν k)]
  (D : α),
  (∀ (k : Fin K), Measurable fun p => Sim k p.1 p.2) →
    (∀ (k : Fin K) (h : Fin ↑k → Ω_sel × Ω_meas) (w : ℝ),
        MeasureTheory.IsProbabilityMeasure (Sim k h w)) →
      (∀ (k : Fin K), Measurable fun p => Meas k D p.1 p.2) →
        (∀ (k : Fin K) (h : Fin ↑k → Ω_sel × Ω_meas) (s : Ω_sel),
            MeasureTheory.IsProbabilityMeasure (Meas k D h s)) →
          (∀ (k : Fin K) (h : Fin ↑k → Ω_sel × Ω_meas), Select k D h = (ν k).bind (Sim k h)) →
            Measurable (DPTheory.Paper17.latentSimTranscript K Sim Meas D) ∧
              (∀ (ω : Fin K → ℝ),
                  MeasureTheory.IsProbabilityMeasure
                    (DPTheory.Paper17.latentSimTranscript K Sim Meas D ω)) ∧
                DPTheory.Paper17.alternatingTranscript K Select Meas D =
                  (MeasureTheory.Measure.pi ν).bind
                    (DPTheory.Paper17.latentSimTranscript K Sim Meas D)
```

### `DPTheory.Paper17.theorem1_part1_alternating_blackwell_reduction` (`theorem`, L18272)

```lean
theorem DPTheory.Paper17.theorem1_part1_alternating_blackwell_reduction :
∀ {α : Type u_1} {Ω_sel : Type u_2} {Ω_meas : Type u_3} [inst : MeasurableSpace Ω_sel]
  [inst_1 : MeasurableSpace Ω_meas] (K : ℕ)
  (Select : (k : Fin K) → α → (Fin ↑k → Ω_sel × Ω_meas) → MeasureTheory.Measure Ω_sel)
  (Sim : (k : Fin K) → (Fin ↑k → Ω_sel × Ω_meas) → ℝ → MeasureTheory.Measure Ω_sel)
  (Meas : (k : Fin K) → α → (Fin ↑k → Ω_sel × Ω_meas) → Ω_sel → MeasureTheory.Measure Ω_meas)
  (f_sel : Fin K → ℝ → ℝ) (f_meas : ℝ → ℝ) (D D' : α),
  (∀ (k : Fin K), DPTheory.IsValidTradeoff (f_sel k)) →
    (∀ (k : Fin K), ContinuousOn (f_sel k) (Set.Icc 0 1)) →
      (∀ (k : Fin K), f_sel k 1 = 0) →
        DPTheory.IsValidTradeoff f_meas →
          ContinuousOn f_meas (Set.Icc 0 1) →
            f_meas 1 = 0 →
              (∀ (k : Fin K), Measurable fun p => Sim k p.1 p.2) →
                (∀ (k : Fin K) (h : Fin ↑k → Ω_sel × Ω_meas) (w : ℝ),
                    MeasureTheory.IsProbabilityMeasure (Sim k h w)) →
                  (∀ (k : Fin K), Measurable fun p => Meas k D p.1 p.2) →
                    (∀ (k : Fin K), Measurable fun p => Meas k D' p.1 p.2) →
                      (∀ (k : Fin K) (h : Fin ↑k → Ω_sel × Ω_meas) (s : Ω_sel),
                          MeasureTheory.IsProbabilityMeasure (Meas k D h s)) →
                        (∀ (k : Fin K) (h : Fin ↑k → Ω_sel × Ω_meas) (s : Ω_sel),
                            MeasureTheory.IsProbabilityMeasure (Meas k D' h s)) →
                          (∀ (k : Fin K) (h : Fin ↑k → Ω_sel × Ω_meas),
                              Select k D h =
                                (DPTheory.Paper17.canonicalQ (f_sel k)).bind (Sim k h)) →
                            (∀ (k : Fin K) (h : Fin ↑k → Ω_sel × Ω_meas),
                                Select k D' h = DPTheory.Paper17.canonicalP.bind (Sim k h)) →
                              (∀ (ω : Fin K → ℝ),
                                  ∀ t ∈ Set.Icc 0 1,
                                    f_meas t ≤
                                      DPTheory.tradeoffFn
                                        (DPTheory.Paper17.latentSimTranscript K Sim Meas D' ω)
                                        (DPTheory.Paper17.latentSimTranscript K Sim Meas D ω) t) →
                                ∀ t ∈ Set.Icc 0 1,
                                  DPTheory.Paper17.tensorTradeoff
                                      (DPTheory.Paper17.tensorList (List.ofFn f_sel)) f_meas t ≤
                                    DPTheory.tradeoffFn
                                      (DPTheory.Paper17.alternatingTranscript K Select Meas D')
                                      (DPTheory.Paper17.alternatingTranscript K Select Meas D) t
```

### `DPTheory.Paper17.mEstimator_root_taylor_linearization` (`theorem`, L18364)

```lean
theorem DPTheory.Paper17.mEstimator_root_taylor_linearization :
∀ {p : ℕ} (Ψ : (Fin p → ℝ) → Fin p → ℝ) (JΨ : (Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ)
  (θhat θ₀ : Fin p → ℝ) (H₀ H₀_inv : Matrix (Fin p) (Fin p) ℝ) {C_inv hErr M lMin : ℝ},
  0 ≤ C_inv →
    0 ≤ M →
      0 < lMin →
        H₀_inv * H₀ = 1 →
          Ψ θhat = 0 →
            (∀ (j : Fin p),
                ∀ t ∈ Set.uIcc 0 1,
                  HasDerivAt (fun s => Ψ (θ₀ + s • (θhat - θ₀)) j)
                    ((JΨ (θ₀ + t • (θhat - θ₀))).mulVec (θhat - θ₀) j) t) →
              (∀ (j : Fin p),
                  ContinuousOn (fun t => (JΨ (θ₀ + t • (θhat - θ₀))).mulVec (θhat - θ₀) j)
                    (Set.uIcc 0 1)) →
                (∀ t ∈ Set.Icc 0 1,
                    DPTheory.Paper17.l2Norm
                        ((JΨ (θ₀ + t • (θhat - θ₀)) - JΨ θ₀).mulVec (θhat - θ₀)) ≤
                      M * t * DPTheory.Paper17.l2Norm (θhat - θ₀) ^ 2) →
                  (∀ (v : Fin p → ℝ),
                      DPTheory.Paper17.l2Norm (H₀_inv.mulVec v) ≤
                        C_inv * DPTheory.Paper17.l2Norm v) →
                    DPTheory.Paper17.l2Norm ((JΨ θ₀ - H₀).mulVec (θhat - θ₀)) ≤
                        hErr * DPTheory.Paper17.l2Norm (θhat - θ₀) →
                      have d := θhat - θ₀;
                      have R₂ := Ψ θhat - Ψ θ₀ - (JΨ θ₀).mulVec d;
                      DPTheory.Paper17.l2Norm R₂ ≤ M / 2 * DPTheory.Paper17.l2Norm d ^ 2 ∧
                        d - -H₀_inv.mulVec (Ψ θ₀) = -H₀_inv.mulVec ((JΨ θ₀ - H₀).mulVec d + R₂) ∧
                          DPTheory.Paper17.l2Norm (d - -H₀_inv.mulVec (Ψ θ₀)) / √lMin ≤
                            C_inv *
                              (hErr * DPTheory.Paper17.l2Norm d / √lMin +
                                M / 2 * DPTheory.Paper17.l2Norm d ^ 2 / √lMin)
```

### `DPTheory.Paper17.gaussianVecMeasure_map_orthogonal` (`theorem`, L18485)

```lean
theorem DPTheory.Paper17.gaussianVecMeasure_map_orthogonal :
∀ {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ),
  Q * Q.transpose = 1 →
    MeasureTheory.Measure.map (fun x => Q.mulVec x) (DPTheory.Paper17.gaussianVecMeasure 0 1) =
      DPTheory.Paper17.gaussianVecMeasure 0 1
```

### `DPTheory.Paper17.householderMat_symm_ortho` (`theorem`, L18561)

```lean
theorem DPTheory.Paper17.householderMat_symm_ortho :
∀ {d : ℕ} (w : Fin d → ℝ),
  (DPTheory.Paper17.householderMat w).transpose = DPTheory.Paper17.householderMat w ∧
    DPTheory.Paper17.householderMat w * (DPTheory.Paper17.householderMat w).transpose = 1
```

### `DPTheory.Paper17.householderMat_mulVec_eq` (`theorem`, L18602)

```lean
theorem DPTheory.Paper17.householderMat_mulVec_eq :
∀ {d : ℕ} {u v : Fin d → ℝ},
  DPTheory.Paper17.l2NormSq u = DPTheory.Paper17.l2NormSq v →
    (DPTheory.Paper17.householderMat (u - v)).mulVec u = v
```

### `DPTheory.Paper17.symm_idempotent_quadForm_law` (`theorem`, L18639)

```lean
theorem DPTheory.Paper17.symm_idempotent_quadForm_law :
∀ {N k : ℕ} (P : Matrix (Fin N) (Fin N) ℝ),
  P.transpose = P →
    P * P = P →
      P.trace = ↑k →
        MeasureTheory.Measure.map (fun v => DPTheory.Paper17.dotProd v (P.mulVec v))
            (DPTheory.Paper17.gaussianVecMeasure 0 1) =
          MeasureTheory.Measure.map DPTheory.Paper17.l2NormSq
            (DPTheory.Paper17.gaussianVecMeasure 0 1)
```

### `DPTheory.Paper17.gram_schur_inv_zero_zero` (`theorem`, L18789)

```lean
theorem DPTheory.Paper17.gram_schur_inv_zero_zero :
∀ {N m : ℕ} (V : Matrix (Fin N) (Fin (m + 1)) ℝ),
  IsUnit (V.transpose * V).det →
    IsUnit ((V.submatrix id Fin.succ).transpose * V.submatrix id Fin.succ).det →
      have v₀ := fun i => V i 0;
      have V₁ := V.submatrix id Fin.succ;
      have P := V₁ * (V₁.transpose * V₁)⁻¹ * V₁.transpose;
      DPTheory.Paper17.dotProd v₀ ((1 - P).mulVec v₀) * (V.transpose * V)⁻¹ 0 0 = 1
```

### `DPTheory.Paper17.gaussianVecMeasure_l2NormSq_pos_ae` (`theorem`, L18853)

```lean
theorem DPTheory.Paper17.gaussianVecMeasure_l2NormSq_pos_ae :
∀ {k : ℕ},
  1 ≤ k →
    ∀ᵐ (z : Fin k → ℝ) ∂DPTheory.Paper17.gaussianVecMeasure 0 1, 0 < DPTheory.Paper17.l2NormSq z
```

### `DPTheory.Paper17.measurePreserving_pi_comp` (`theorem`, L18877)

```lean
theorem DPTheory.Paper17.measurePreserving_pi_comp :
∀ {ι : Type u_1} {α : Type u_2} {β : Type u_3} [inst : Fintype ι] [inst_1 : MeasurableSpace α]
  [inst_2 : MeasurableSpace β] {μ : ι → MeasureTheory.Measure α} {ν : ι → MeasureTheory.Measure β}
  [∀ (i : ι), MeasureTheory.SigmaFinite (μ i)] [∀ (i : ι), MeasureTheory.SigmaFinite (ν i)]
  {f : ι → α → β},
  (∀ (i : ι), MeasureTheory.MeasurePreserving (f i) (μ i) (ν i)) →
    MeasureTheory.MeasurePreserving (fun x i => f i (x i)) (MeasureTheory.Measure.pi μ)
      (MeasureTheory.Measure.pi ν)
```

### `DPTheory.Paper17.measurePreserving_prod_pi` (`theorem`, L18891)

```lean
theorem DPTheory.Paper17.measurePreserving_prod_pi :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace α] [inst_1 : MeasurableSpace β] (m : ℕ)
  (μ : Fin m → MeasureTheory.Measure α) (ν : Fin m → MeasureTheory.Measure β)
  [∀ (i : Fin m), MeasureTheory.IsProbabilityMeasure (μ i)]
  [∀ (i : Fin m), MeasureTheory.IsProbabilityMeasure (ν i)],
  MeasureTheory.MeasurePreserving (fun p i => (p.1 i, p.2 i))
    ((MeasureTheory.Measure.pi μ).prod (MeasureTheory.Measure.pi ν))
    (MeasureTheory.Measure.pi fun i => (μ i).prod (ν i))
```

### `DPTheory.Paper17.measurePreserving_transpose_pi` (`theorem`, L18946)

```lean
theorem DPTheory.Paper17.measurePreserving_transpose_pi :
∀ {α : Type u_1} [inst : MeasurableSpace α] (μ : MeasureTheory.Measure α)
  [MeasureTheory.IsProbabilityMeasure μ] (N m : ℕ),
  MeasureTheory.MeasurePreserving (fun M j i => M i j)
    (MeasureTheory.Measure.pi fun x => MeasureTheory.Measure.pi fun x => μ)
    (MeasureTheory.Measure.pi fun x => MeasureTheory.Measure.pi fun x => μ)
```

### `DPTheory.Paper17.gaussianMatrix_gram_isUnit_ae` (`theorem`, L18991)

```lean
theorem DPTheory.Paper17.gaussianMatrix_gram_isUnit_ae :
∀ (N m : ℕ),
  m ≤ N →
    ∀ᵐ (V :
      Fin N → Fin m → ℝ) ∂MeasureTheory.Measure.pi fun x => DPTheory.Paper17.gaussianVecMeasure 0 1,
      IsUnit ((Matrix.of V).transpose * Matrix.of V).det
```

### `DPTheory.Paper17.helmertHouseholder_props` (`theorem`, L19228)

```lean
theorem DPTheory.Paper17.helmertHouseholder_props :
∀ {B : ℕ} (hB : 1 ≤ B),
  (DPTheory.Paper17.helmertHouseholder B).transpose = DPTheory.Paper17.helmertHouseholder B ∧
    DPTheory.Paper17.helmertHouseholder B * (DPTheory.Paper17.helmertHouseholder B).transpose = 1 ∧
      ∀ (j : Fin B), DPTheory.Paper17.helmertHouseholder B ⟨0, hB⟩ j = 1 / √↑B
```

### `DPTheory.Paper17.sBet_isUnit_det_ae` (`theorem`, L19263)

```lean
theorem DPTheory.Paper17.sBet_isUnit_det_ae :
∀ {B p : ℕ},
  1 ≤ p →
    p < B →
      ∀ᵐ (W :
        Fin B →
          Fin p → ℝ) ∂MeasureTheory.Measure.pi fun x => DPTheory.Paper17.gaussianVecMeasure 0 1,
        IsUnit (Matrix.of (DPTheory.Paper17.sBet W)).det
```

### `DPTheory.Paper17.hotellingFLaw_eq_centralFMeasure` (`theorem`, L19355)

```lean
theorem DPTheory.Paper17.hotellingFLaw_eq_centralFMeasure :
∀ {B p : ℕ},
  1 ≤ p → p < B → DPTheory.Paper17.hotellingFLaw B p = DPTheory.Paper17.centralFMeasure p (B - p)
```

### `DPTheory.Paper17.theorem2_part_a_hotelling_F_exact_law` (`theorem`, L19863)

```lean
theorem DPTheory.Paper17.theorem2_part_a_hotelling_F_exact_law :
∀ {B p : ℕ},
  1 ≤ p →
    p < B →
      ∀ (A : Matrix (Fin p) (Fin p) ℝ),
        IsUnit A.det →
          ∀ (θ₀ : Fin p → ℝ),
            have P_GW :=
              (DPTheory.Paper17.gaussianVecMeasure 0 1).prod
                (MeasureTheory.Measure.pi fun x => DPTheory.Paper17.gaussianVecMeasure 0 1);
            (∀ᵐ (q : (Fin p → ℝ) × (Fin B → Fin p → ℝ)) ∂P_GW,
                IsUnit
                  (Matrix.of (DPTheory.Paper17.sBet fun b => θ₀ + A.mulVec (q.1 + q.2 b))).det) ∧
              MeasureTheory.Measure.map
                    (fun q => DPTheory.Paper17.hotellingF (fun b => θ₀ + A.mulVec (q.1 + q.2 b)) θ₀)
                    P_GW =
                  DPTheory.Paper17.hotellingFLaw B p ∧
                MeasureTheory.Measure.map
                    (fun q => DPTheory.Paper17.hotellingF (fun b => θ₀ + A.mulVec (q.1 + q.2 b)) θ₀)
                    P_GW =
                  DPTheory.Paper17.centralFMeasure p (B - p)
```

### `DPTheory.Paper17.tendstoInProb_integral_of_weak_ui` (`theorem`, L19979)

```lean
theorem DPTheory.Paper17.tendstoInProb_integral_of_weak_ui :
∀ {Ω : Type u_1} {X : Type u_2} {Θ : Type u_3} [inst : MeasurableSpace Ω]
  [inst_1 : MeasurableSpace X] [inst_2 : TopologicalSpace X] [OpensMeasurableSpace X]
  [inst_4 : TopologicalSpace Θ] (μ : MeasureTheory.Measure Ω) (P : MeasureTheory.Measure X)
  [MeasureTheory.IsProbabilityMeasure P] (Q : ℕ → Ω → MeasureTheory.Measure X)
  [∀ (n : ℕ) (ω : Ω), MeasureTheory.IsProbabilityMeasure (Q n ω)] (θhat : ℕ → Ω → Θ) (θ₀ : Θ)
  (f : X × Θ → ℝ),
  Continuous f →
    MeasureTheory.Integrable (fun x => f (x, θ₀)) P →
      (∀ (n : ℕ) (ω : Ω), MeasureTheory.Integrable (fun x => f (x, θhat n ω)) (Q n ω)) →
        (∀ (g : X × Θ → ℝ),
            Continuous g →
              (∃ B, ∀ (p : X × Θ), |g p| ≤ B) →
                DPTheory.Paper17.TendstoInProb μ (fun n ω => ∫ (x : X), g (x, θhat n ω) ∂Q n ω)
                  (∫ (x : X), g (x, θ₀) ∂P)) →
          (∀ ε > 0,
              ∃ K,
                0 < K ∧
                  ∫ (x : X), if K < |f (x, θ₀)| then |f (x, θ₀)| else 0 ∂P ≤ ε ∧
                    Filter.Tendsto
                      (fun n =>
                        μ
                          {ω |
                            ε <
                              ∫ (x : X),
                                if K < |f (x, θhat n ω)| then |f (x, θhat n ω)| else 0 ∂Q n ω})
                      Filter.atTop (nhds 0)) →
            DPTheory.Paper17.TendstoInProb μ (fun n ω => ∫ (x : X), f (x, θhat n ω) ∂Q n ω)
              (∫ (x : X), f (x, θ₀) ∂P)
```

### `DPTheory.Paper17.prop1_part1_consistency_of_weak_ui` (`theorem`, L20088)

```lean
theorem DPTheory.Paper17.prop1_part1_consistency_of_weak_ui :
∀ {Ω : Type u_1} {X : Type u_2} {Θ : Type u_3} [inst : MeasurableSpace Ω]
  [inst_1 : MeasurableSpace X] [inst_2 : TopologicalSpace X] [OpensMeasurableSpace X]
  [inst_4 : TopologicalSpace Θ] {p r : ℕ} (μ : MeasureTheory.Measure Ω)
  (P : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure P]
  (Q : ℕ → Ω → MeasureTheory.Measure X)
  [∀ (n : ℕ) (ω : Ω), MeasureTheory.IsProbabilityMeasure (Q n ω)] (θhat : ℕ → Ω → Θ) (θ₀ : Θ)
  (ψ : X → Θ → Fin p → ℝ) (b : X → Fin r → ℝ),
  (∀ (i : Fin p), Continuous fun q => ψ q.1 q.2 i) →
    (∀ (a : Fin r), Continuous fun x => b x a) →
      MeasureTheory.Integrable
          (fun x => DPTheory.Paper17.l2NormSq (ψ x θ₀) + DPTheory.Paper17.l2NormSq (b x)) P →
        (∀ (n : ℕ) (ω : Ω),
            MeasureTheory.Integrable
              (fun x =>
                DPTheory.Paper17.l2NormSq (ψ x (θhat n ω)) + DPTheory.Paper17.l2NormSq (b x))
              (Q n ω)) →
          (∀ (g : X × Θ → ℝ),
              Continuous g →
                (∃ B, ∀ (q : X × Θ), |g q| ≤ B) →
                  DPTheory.Paper17.TendstoInProb μ (fun n ω => ∫ (x : X), g (x, θhat n ω) ∂Q n ω)
                    (∫ (x : X), g (x, θ₀) ∂P)) →
            (∀ ε > 0,
                ∃ K,
                  0 < K ∧
                    ∫ (x : X),
                          if
                              K <
                                DPTheory.Paper17.l2NormSq (ψ x θ₀) +
                                  DPTheory.Paper17.l2NormSq (b x) then
                            DPTheory.Paper17.l2NormSq (ψ x θ₀) + DPTheory.Paper17.l2NormSq (b x)
                          else 0 ∂P ≤
                        ε ∧
                      Filter.Tendsto
                        (fun n =>
                          μ
                            {ω |
                              ε <
                                ∫ (x : X),
                                  if
                                      K <
                                        DPTheory.Paper17.l2NormSq (ψ x (θhat n ω)) +
                                          DPTheory.Paper17.l2NormSq (b x) then
                                    DPTheory.Paper17.l2NormSq (ψ x (θhat n ω)) +
                                      DPTheory.Paper17.l2NormSq (b x)
                                  else 0 ∂Q n ω})
                        Filter.atTop (nhds 0)) →
              IsUnit (DPTheory.Paper17.gramMat P b).det →
                0 < (DPTheory.Paper17.scoreMat P fun x => ψ x θ₀).trace →
                  DPTheory.Paper17.TendstoInProb μ
                      (fun n ω => DPTheory.Paper17.rhoUnrep (Q n ω) (fun x => ψ x (θhat n ω)) b)
                      (DPTheory.Paper17.rhoUnrep P (fun x => ψ x θ₀) b) ∧
                    DPTheory.Paper17.rhoUnrep P (fun x => ψ x θ₀) b =
                      √(((DPTheory.Paper17.scoreMat P fun x => ψ x θ₀) -
                              DPTheory.Paper17.crossMat P (fun x => ψ x θ₀) b *
                                  (DPTheory.Paper17.gramMat P b)⁻¹ *
                                (DPTheory.Paper17.crossMat P (fun x => ψ x θ₀) b).transpose).trace /
                          (DPTheory.Paper17.scoreMat P fun x => ψ x θ₀).trace)
```

### `DPTheory.Paper17.prop1_part1_consistency_of_weak_ui_prob` (`theorem`, L20254)

```lean
theorem DPTheory.Paper17.prop1_part1_consistency_of_weak_ui_prob :
∀ {Ω : Type u_1} {X : Type u_2} {Θ : Type u_3} [inst : MeasurableSpace Ω]
  [inst_1 : MeasurableSpace X] [inst_2 : TopologicalSpace X] [OpensMeasurableSpace X]
  [inst_4 : TopologicalSpace Θ] {p r : ℕ} (μ : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure μ] (P : MeasureTheory.Measure X)
  [MeasureTheory.IsProbabilityMeasure P] (Q : ℕ → Ω → MeasureTheory.Measure X)
  [∀ (n : ℕ) (ω : Ω), MeasureTheory.IsProbabilityMeasure (Q n ω)] (θhat : ℕ → Ω → Θ) (θ₀ : Θ)
  (ψ : X → Θ → Fin p → ℝ) (b : X → Fin r → ℝ),
  (∀ (i : Fin p), Continuous fun q => ψ q.1 q.2 i) →
    (∀ (a : Fin r), Continuous fun x => b x a) →
      MeasureTheory.Integrable
          (fun x => DPTheory.Paper17.l2NormSq (ψ x θ₀) + DPTheory.Paper17.l2NormSq (b x)) P →
        (∀ (n : ℕ) (ω : Ω),
            MeasureTheory.Integrable
              (fun x =>
                DPTheory.Paper17.l2NormSq (ψ x (θhat n ω)) + DPTheory.Paper17.l2NormSq (b x))
              (Q n ω)) →
          (∀ (g : X × Θ → ℝ),
              Continuous g →
                (∃ B, ∀ (q : X × Θ), |g q| ≤ B) →
                  DPTheory.Paper17.TendstoInProb μ (fun n ω => ∫ (x : X), g (x, θhat n ω) ∂Q n ω)
                    (∫ (x : X), g (x, θ₀) ∂P)) →
            (∀ ε > 0,
                ∃ K,
                  0 < K ∧
                    ∫ (x : X),
                          if
                              K <
                                DPTheory.Paper17.l2NormSq (ψ x θ₀) +
                                  DPTheory.Paper17.l2NormSq (b x) then
                            DPTheory.Paper17.l2NormSq (ψ x θ₀) + DPTheory.Paper17.l2NormSq (b x)
                          else 0 ∂P ≤
                        ε ∧
                      Filter.Tendsto
                        (fun n =>
                          μ
                            {ω |
                              ε <
                                ∫ (x : X),
                                  if
                                      K <
                                        DPTheory.Paper17.l2NormSq (ψ x (θhat n ω)) +
                                          DPTheory.Paper17.l2NormSq (b x) then
                                    DPTheory.Paper17.l2NormSq (ψ x (θhat n ω)) +
                                      DPTheory.Paper17.l2NormSq (b x)
                                  else 0 ∂Q n ω})
                        Filter.atTop (nhds 0)) →
              IsUnit (DPTheory.Paper17.gramMat P b).det →
                0 < (DPTheory.Paper17.scoreMat P fun x => ψ x θ₀).trace →
                  DPTheory.Paper17.TendstoInProb μ
                      (fun n ω => DPTheory.Paper17.rhoUnrep (Q n ω) (fun x => ψ x (θhat n ω)) b)
                      (DPTheory.Paper17.rhoUnrep P (fun x => ψ x θ₀) b) ∧
                    (∀ ε > 0,
                        Filter.Tendsto
                          (fun n =>
                            μ.real
                              {ω |
                                ε <
                                  dist
                                    (DPTheory.Paper17.rhoUnrep (Q n ω) (fun x => ψ x (θhat n ω)) b)
                                    (DPTheory.Paper17.rhoUnrep P (fun x => ψ x θ₀) b)})
                          Filter.atTop (nhds 0)) ∧
                      ((∀ (n : ℕ),
                            Measurable fun ω =>
                              DPTheory.Paper17.rhoUnrep (Q n ω) (fun x => ψ x (θhat n ω)) b) →
                          ∀ ε > 0,
                            ∀ (n : ℕ),
                              MeasurableSet
                                {ω |
                                  ε <
                                    dist
                                      (DPTheory.Paper17.rhoUnrep (Q n ω) (fun x => ψ x (θhat n ω))
                                        b)
                                      (DPTheory.Paper17.rhoUnrep P (fun x => ψ x θ₀) b)}) ∧
                        DPTheory.Paper17.rhoUnrep P (fun x => ψ x θ₀) b =
                          √(((DPTheory.Paper17.scoreMat P fun x => ψ x θ₀) -
                                  DPTheory.Paper17.crossMat P (fun x => ψ x θ₀) b *
                                      (DPTheory.Paper17.gramMat P b)⁻¹ *
                                    (DPTheory.Paper17.crossMat P (fun x => ψ x θ₀)
                                        b).transpose).trace /
                              (DPTheory.Paper17.scoreMat P fun x => ψ x θ₀).trace)
```

### `DPTheory.Paper17.prop1_part2_collapsed_Z_plus_U_model_bias` (`theorem`, L20317)

```lean
theorem DPTheory.Paper17.prop1_part2_collapsed_Z_plus_U_model_bias :
∀ (c₀ θbar : ℝ),
  have P_ZU := DPTheory.Paper17.radMeasure.prod DPTheory.Paper17.radMeasure;
  have Q_out := MeasureTheory.Measure.map (fun z => (z, c₀)) DPTheory.Paper17.radMeasure;
  have ψ := fun θ p x => p.1 + p.2 - θ;
  have b := fun p i => if i = 0 then 1 else p.1;
  MeasureTheory.IsProbabilityMeasure P_ZU ∧
    MeasureTheory.IsProbabilityMeasure Q_out ∧
      ∫ (p : ℝ × ℝ), p.1 + p.2 ∂Q_out = c₀ ∧
        ∫ (p : ℝ × ℝ), p.1 + p.2 ∂P_ZU = 0 ∧
          (DPTheory.Paper17.scoreMat Q_out (ψ θbar)).trace = 1 + (c₀ - θbar) ^ 2 ∧
            0 < (DPTheory.Paper17.scoreMat Q_out (ψ θbar)).trace ∧
              DPTheory.Paper17.rhoUnrep Q_out (ψ θbar) b = 0 ∧
                (DPTheory.Paper17.scoreMat P_ZU (ψ 0)).trace = 2 ∧
                  DPTheory.Paper17.rhoUnrep P_ZU (ψ 0) b = √(1 / 2)
```

### `DPTheory.Paper17.prop1_part2_heteroskedastic_OLS_augmented_basis` (`theorem`, L20390)

```lean
theorem DPTheory.Paper17.prop1_part2_heteroskedastic_OLS_augmented_basis :
have P_het :=
  MeasureTheory.Measure.map (fun p => (p.1, p.2 * p.1))
    (DPTheory.Paper17.kurt3Measure.prod DPTheory.Paper17.radMeasure);
have Q_syn := DPTheory.Paper17.kurt3Measure.prod DPTheory.Paper17.radMeasure;
have ψ := fun p i => if i = 0 then p.2 else p.1 * p.2;
have b_meas := fun p => ![1, p.1, p.2, p.1 ^ 2, p.1 * p.2, p.2 ^ 2];
MeasureTheory.IsProbabilityMeasure P_het ∧
  MeasureTheory.IsProbabilityMeasure Q_syn ∧
    (DPTheory.Paper17.scoreMat P_het ψ).trace = 4 ∧
      DPTheory.Paper17.rhoUnrep P_het ψ b_meas = 0 ∧
        (DPTheory.Paper17.scoreMat Q_syn ψ).trace = 2 ∧
          DPTheory.Paper17.rhoUnrep Q_syn ψ b_meas = 0 ∧
            DPTheory.Paper17.scoreMat P_het ψ 1 1 = 3 ∧ DPTheory.Paper17.scoreMat Q_syn ψ 1 1 = 1
```

### `DPTheory.Paper17.smoothPrior1D_isProb` (`theorem`, L20442)

```lean
theorem DPTheory.Paper17.smoothPrior1D_isProb :
∀ {a : ℝ},
  0 < a →
    ∀ {p : ℝ → ℝ},
      ContinuousOn p (Set.Icc (-a) a) →
        (∀ t ∈ Set.Icc (-a) a, 0 ≤ p t) →
          ∫ (t : ℝ) in -a..a, p t = 1 →
            MeasureTheory.IsProbabilityMeasure (DPTheory.Paper17.smoothPrior1D a p)
```

### `DPTheory.Paper17.smoothPrior1D_integral_eq` (`theorem`, L20468)

```lean
theorem DPTheory.Paper17.smoothPrior1D_integral_eq :
∀ {a : ℝ},
  0 < a →
    ∀ {p : ℝ → ℝ},
      ContinuousOn p (Set.Icc (-a) a) →
        (∀ t ∈ Set.Icc (-a) a, 0 ≤ p t) →
          ∀ (h : ℝ → ℝ),
            ∫ (t : ℝ), h t ∂DPTheory.Paper17.smoothPrior1D a p = ∫ (t : ℝ) in -a..a, h t * p t
```

### `DPTheory.Paper17.smoothPrior1D_ibp` (`theorem`, L20507)

```lean
theorem DPTheory.Paper17.smoothPrior1D_ibp :
∀ {a : ℝ},
  0 < a →
    ∀ {p p' : ℝ → ℝ},
      (∀ t ∈ Set.Icc (-a) a, HasDerivAt p (p' t) t) →
        ContinuousOn p' (Set.Icc (-a) a) →
          p (-a) = 0 ∧ p a = 0 →
            (∀ t ∈ Set.Ioo (-a) a, 0 < p t) →
              ∀ {g g' : ℝ → ℝ},
                (∀ t ∈ Set.Icc (-a) a, HasDerivAt g (g' t) t) →
                  IntervalIntegrable g' MeasureTheory.volume (-a) a →
                    have ρ := fun t => if t ∈ Set.Ioo (-a) a then -p' t / p t else 0;
                    ∫ (t : ℝ), g' t ∂DPTheory.Paper17.smoothPrior1D a p =
                      ∫ (t : ℝ), g t * ρ t ∂DPTheory.Paper17.smoothPrior1D a p
```

### `DPTheory.Paper17.lemma1_fvt_chiSq_contraction_of_smooth_family` (`theorem`, L20546)

```lean
theorem DPTheory.Paper17.lemma1_fvt_chiSq_contraction_of_smooth_family :
∀ {X : Type u_1} {Ω_M : Type u_2} [inst : MeasurableSpace X] [inst_1 : DecidableEq X]
  [inst_2 : MeasurableSpace Ω_M] {m d : ℕ} (P : (Fin d → ℝ) → MeasureTheory.Measure X)
  [∀ (θ : Fin d → ℝ), MeasureTheory.IsProbabilityMeasure (P θ)] (a : Fin d → ℝ),
  (∀ (j : Fin d), 0 < a j) →
    ∀ (π_dens π_dens' : Fin d → ℝ → ℝ),
      (∀ (j : Fin d), ∀ t ∈ Set.Icc (-a j) (a j), HasDerivAt (π_dens j) (π_dens' j t) t) →
        (∀ (j : Fin d), ContinuousOn (π_dens' j) (Set.Icc (-a j) (a j))) →
          (∀ (j : Fin d), π_dens j (-a j) = 0 ∧ π_dens j (a j) = 0) →
            (∀ (j : Fin d), ∀ t ∈ Set.Ioo (-a j) (a j), 0 < π_dens j t) →
              (∀ (j : Fin d), ∫ (t : ℝ) in -a j..a j, π_dens j t = 1) →
                ∀ (M : (Fin (m + 1) → X) → MeasureTheory.Measure Ω_M) {f : ℝ → ℝ},
                  DPTheory.ProbFDP M DPTheory.HammingAdj f →
                    ∀ {κ : ℝ},
                      0 ≤ κ →
                        (∀ (P₁ Q₁ : MeasureTheory.Measure Ω_M)
                            [MeasureTheory.IsProbabilityMeasure P₁]
                            [MeasureTheory.IsProbabilityMeasure Q₁],
                            (∀ t ∈ Set.Icc 0 1, f t ≤ DPTheory.tradeoffFn P₁ Q₁ t) →
                              DPTheory.chiSqDiv Q₁ P₁ ≤ ENNReal.ofReal κ) →
                          ∀ (s : (Fin d → ℝ) → X → Fin d → ℝ) (θhat : Ω_M → Fin d → ℝ)
                            (lam : Fin d → ℝ),
                            (∀ (j : Fin d), 0 < lam j) →
                              (∀ (j : Fin d), Measurable fun m_out => θhat m_out j) →
                                (∀ (D : Fin (m + 1) → X) (j : Fin d),
                                    MeasureTheory.Integrable (fun m_out => θhat m_out j) (M D)) →
                                  (∀ (θ : Fin d → ℝ) (D : Fin (m + 1) → X) (j : Fin d),
                                      MeasureTheory.Integrable
                                        (fun m_out => (θhat m_out j - θ j) ^ 2) (M D)) →
                                    (∀ (j : Fin d),
                                        0 <
                                          ∫ (θ : Fin d → ℝ),
                                            ∫ (D : Fin (m + 1) → X),
                                              ∫ (m_out : Ω_M),
                                                (θhat m_out j - θ j) ^
                                                  2 ∂M
                                                  D ∂MeasureTheory.Measure.pi fun x =>
                                                P
                                                  θ ∂MeasureTheory.Measure.pi fun k =>
                                              DPTheory.Paper17.smoothPrior1D (a k) (π_dens k)) →
                                      (∀ (θ : Fin d → ℝ) (j : Fin d), ∫ (x : X), s θ x j ∂P θ = 0) →
                                        (∀ (θ v : Fin d → ℝ),
                                            ∫ (x : X), (∑ j, v j * s θ x j) ^ 2 ∂P θ ≤
                                              ∑ j, v j ^ 2 * lam j) →
                                          (∀ (j : Fin d) (θ : Fin d → ℝ),
                                              ∀ t ∈ Set.Icc (-a j) (a j),
                                                have Pn := fun u =>
                                                  MeasureTheory.Measure.pi fun x => P u;
                                                HasDerivAt
                                                  (fun u =>
                                                    ∫ (D : Fin (m + 1) → X),
                                                      ∫ (m_out : Ω_M),
                                                        θhat m_out j -
                                                          u ∂M D ∂Pn (Function.update θ j u))
                                                  (∑ i,
                                                      ∫ (D : Fin (m + 1) → X),
                                                        ∫ (m_out : Ω_M),
                                                          (θhat m_out j - t) *
                                                            s (Function.update θ j t) (D i)
                                                              j ∂M D ∂Pn (Function.update θ j t) -
                                                    1)
                                                  t) →
                                            (∀ (j : Fin d) (θ : Fin d → ℝ),
                                                have Pn := fun u =>
                                                  MeasureTheory.Measure.pi fun x => P u;
                                                IntervalIntegrable
                                                  (fun t =>
                                                    ∑ i,
                                                        ∫ (D : Fin (m + 1) → X),
                                                          ∫ (m_out : Ω_M),
                                                            (θhat m_out j - t) *
                                                              s (Function.update θ j t) (D i)
                                                                j ∂M D ∂Pn (Function.update θ j t) -
                                                      1)
                                                  MeasureTheory.volume (-a j) (a j)) →
                                              (∀ (j : Fin d),
                                                  have prior :=
                                                    MeasureTheory.Measure.pi fun k =>
                                                      DPTheory.Paper17.smoothPrior1D (a k)
                                                        (π_dens k);
                                                  have ρ_pi := fun θ k =>
                                                    if θ k ∈ Set.Ioo (-a k) (a k) then
                                                      -π_dens' k (θ k) / π_dens k (θ k)
                                                    else 0;
                                                  (∀ (θ : Fin d → ℝ),
                                                      MeasureTheory.Integrable
                                                        (fun D =>
                                                          ∫ (m_out : Ω_M), θhat m_out j - θ j ∂M D)
                                                        (MeasureTheory.Measure.pi fun x => P θ)) ∧
                                                    (∀ (θ : Fin d → ℝ),
                                                        MeasureTheory.Integrable
                                                          (fun D =>
                                                            ∫ (m_out : Ω_M),
                                                              (θhat m_out j - θ j) ^ 2 ∂M D)
                                                          (MeasureTheory.Measure.pi fun x => P θ)) ∧
                                                      MeasureTheory.Integrable
                                                          (fun θ =>
                                                            (∫ (D : Fin (m + 1) → X),
                                                                ∫ (m_out : Ω_M),
                                                                  θhat m_out j -
                                                                    θ
                                                                      j ∂M
                                                                    D ∂MeasureTheory.Measure.pi
                                                                  fun x => P θ) ^
                                                              2)
                                                          prior ∧
                                                        MeasureTheory.Integrable
                                                            (fun θ => ρ_pi θ j ^ 2) prior ∧
                                                          MeasureTheory.Integrable
                                                              (fun θ =>
                                                                (∫ (D : Fin (m + 1) → X),
                                                                    ∫ (m_out : Ω_M),
                                                                      θhat m_out j -
                                                                        θ
                                                                          j ∂M
                                                                        D ∂MeasureTheory.Measure.pi
                                                                      fun x => P θ) *
                                                                  ρ_pi θ j)
                                                              prior ∧
                                                            MeasureTheory.Integrable
                                                              (fun θ =>
                                                                ∫ (D : Fin (m + 1) → X),
                                                                  ∫ (m_out : Ω_M),
                                                                    (θhat m_out j - θ j) ^
                                                                      2 ∂M
                                                                      D ∂MeasureTheory.Measure.pi
                                                                    fun x => P θ)
                                                              prior) →
                                                (∀ (j : Fin d) (i : Fin (m + 1)),
                                                    have prior :=
                                                      MeasureTheory.Measure.pi fun k =>
                                                        DPTheory.Paper17.smoothPrior1D (a k)
                                                          (π_dens k);
                                                    MeasureTheory.Integrable
                                                      (fun θ =>
                                                        ∫ (D : Fin (m + 1) → X),
                                                          ∫ (m_out : Ω_M),
                                                            (θhat m_out j - θ j) *
                                                              s θ (D i)
                                                                j ∂M
                                                              D ∂MeasureTheory.Measure.pi fun x =>
                                                            P θ)
                                                      prior) →
                                                  (∀ (i : Fin (m + 1)) (θ : Fin d → ℝ) (j : Fin d),
                                                      (∀ (D : Fin (m + 1) → X),
                                                          MeasureTheory.Integrable
                                                            (fun m_out =>
                                                              (θhat m_out j - θ j) * s θ (D i) j)
                                                            (M D)) ∧
                                                        MeasureTheory.Integrable
                                                          (fun D =>
                                                            ∫ (m_out : Ω_M),
                                                              (θhat m_out j - θ j) *
                                                                s θ (D i) j ∂M D)
                                                          (MeasureTheory.Measure.pi fun x => P θ)) →
                                                    (∀ (i : Fin (m + 1)) (w θ : Fin d → ℝ),
                                                        (∀ (D : Fin (m + 1) → X),
                                                            MeasureTheory.Integrable
                                                              (fun x' =>
                                                                ∫ (m_out : Ω_M),
                                                                  ∑ j,
                                                                    w j * (θhat m_out j - θ j) *
                                                                      s θ (D i)
                                                                        j ∂M
                                                                    (Function.update D i x'))
                                                              (P θ)) ∧
                                                          (∀ (D : Fin (m + 1) → X),
                                                              MeasureTheory.Integrable
                                                                (fun x' =>
                                                                  ∫ (m_out : Ω_M),
                                                                    (∑ j,
                                                                        w j * (θhat m_out j - θ j) *
                                                                          s θ (D i) j) ^
                                                                      2 ∂M (Function.update D i x'))
                                                                (P θ)) ∧
                                                            MeasureTheory.Integrable
                                                                (fun D =>
                                                                  ∫ (m_out : Ω_M),
                                                                    ∑ j,
                                                                      w j * (θhat m_out j - θ j) *
                                                                        s θ (D i) j ∂M D)
                                                                (MeasureTheory.Measure.pi fun x =>
                                                                  P θ) ∧
                                                              MeasureTheory.Integrable
                                                                  (fun D =>
                                                                    ∫ (x' : X),
                                                                      ∫ (m_out : Ω_M),
                                                                        ∑ j,
                                                                          w j *
                                                                              (θhat m_out j - θ j) *
                                                                            s θ (D i)
                                                                              j ∂M
                                                                          (Function.update D i
                                                                            x') ∂P θ)
                                                                  (MeasureTheory.Measure.pi fun x =>
                                                                    P θ) ∧
                                                                MeasureTheory.Integrable
                                                                    (fun D =>
                                                                      ∫ (x' : X),
                                                                        √(∫ (m_out : Ω_M),
                                                                            (∑ j,
                                                                                w j *
                                                                                    (θhat m_out j -
                                                                                      θ j) *
                                                                                  s θ (D i) j) ^
                                                                              2 ∂M ⋯) ∂P θ)
                                                                    (MeasureTheory.Measure.pi
                                                                      fun x => P θ) ∧
                                                                  MeasureTheory.Integrable
                                                                    (fun D =>
                                                                      ∫ (x' : X),
                                                                        ∫ (m_out : Ω_M),
                                                                          (∑ j,
                                                                              w j *
                                                                                  (θhat m_out j -
                                                                                    θ j) *
                                                                                s θ (D i) j) ^
                                                                            2 ∂M
                                                                            (Function.update D i
                                                                              x') ∂P θ)
                                                                    (MeasureTheory.Measure.pi
                                                                      fun x => P θ)) →
                                                      (∀ (i : Fin (m + 1)) (w : Fin d → ℝ),
                                                          have prior :=
                                                            MeasureTheory.Measure.pi fun k =>
                                                              DPTheory.Paper17.smoothPrior1D (a k)
                                                                (π_dens k);
                                                          MeasureTheory.Integrable
                                                              (fun θ =>
                                                                ∫ (D : Fin (m + 1) → X),
                                                                  ∫ (m_out : Ω_M),
                                                                    ∑ j,
                                                                      w j * (θhat m_out j - θ j) *
                                                                        s θ (D i)
                                                                          j ∂M
                                                                      D ∂MeasureTheory.Measure.pi
                                                                    fun x => P θ)
                                                              prior ∧
                                                            MeasureTheory.Integrable
                                                                (fun θ =>
                                                                  ∫ (D : Fin (m + 1) → X),
                                                                    ∫ (x' : X),
                                                                      √(∫ (m_out : Ω_M),
                                                                          (∑ j,
                                                                              w j *
                                                                                  (θhat m_out j -
                                                                                    θ j) *
                                                                                s θ (D i) j) ^
                                                                            2 ∂M
                                                                            ⋯) ∂P
                                                                        θ ∂MeasureTheory.Measure.pi
                                                                      fun x => P θ)
                                                                prior ∧
                                                              MeasureTheory.Integrable
                                                                (fun θ =>
                                                                  ∫ (D : Fin (m + 1) → X),
                                                                    ∫ (x' : X),
                                                                      ∫ (m_out : Ω_M),
                                                                        (∑ j,
                                                                            w j *
                                                                                (θhat m_out j -
                                                                                  θ j) *
                                                                              s θ (D i) j) ^
                                                                          2 ∂M
                                                                          (Function.update D i
                                                                            x') ∂P
                                                                        θ ∂MeasureTheory.Measure.pi
                                                                      fun x => P θ)
                                                                prior) →
                                                        (∀ (i : Fin (m + 1)) (w θ : Fin d → ℝ),
                                                            (∀ (D_minus : Fin m → X) (j : Fin d),
                                                                MeasureTheory.Integrable
                                                                  (fun x' =>
                                                                    ∫ (m_out : Ω_M),
                                                                      θhat m_out j -
                                                                        θ
                                                                          j ∂M
                                                                        (i.insertNth x' D_minus))
                                                                  (P θ)) ∧
                                                              ∀ (j : Fin d),
                                                                MeasureTheory.Integrable
                                                                  (fun p =>
                                                                    (w j *
                                                                        ∫ (x' : X),
                                                                          ∫ (m_out : Ω_M),
                                                                            θhat m_out j -
                                                                              θ j ∂M ⋯ ∂P θ) *
                                                                      s θ p.1 j)
                                                                  ((P θ).prod
                                                                    (MeasureTheory.Measure.pi
                                                                      fun x => P θ))) →
                                                          (∀ (i : Fin (m + 1)) (w θ : Fin d → ℝ),
                                                              (∀ (D_minus : Fin m → X),
                                                                  MeasureTheory.Integrable
                                                                    (fun q =>
                                                                      ∫ (m_out : Ω_M),
                                                                        (∑ j,
                                                                            w j *
                                                                                (θhat m_out j -
                                                                                  θ j) *
                                                                              s θ q.1 j) ^
                                                                          2 ∂M
                                                                          (i.insertNth q.2 D_minus))
                                                                    ((P θ).prod (P θ))) ∧
                                                                (∀ (D_minus : Fin m → X) (x' : X),
                                                                    MeasureTheory.Integrable
                                                                      (fun q =>
                                                                        (∑ j,
                                                                            w j *
                                                                                (θhat q.2 j - θ j) *
                                                                              s θ q.1 j) ^
                                                                          2)
                                                                      ((P θ).prod
                                                                        (M
                                                                          (i.insertNth x'
                                                                            D_minus)))) ∧
                                                                  MeasureTheory.Integrable
                                                                      (fun p =>
                                                                        ∫ (x' : X),
                                                                          ∫ (m_out : Ω_M),
                                                                            (∑ j,
                                                                                w j *
                                                                                    (θhat m_out j -
                                                                                      θ j) *
                                                                                  s θ p.1 j) ^
                                                                              2 ∂M ⋯ ∂P θ)
                                                                      ((P θ).prod
                                                                        (MeasureTheory.Measure.pi
                                                                          fun x => P θ)) ∧
                                                                    ∀ (D_minus : Fin m → X),
                                                                      MeasureTheory.Integrable
                                                                        (fun x' =>
                                                                          ∫ (m_out : Ω_M),
                                                                            ∑ j,
                                                                              w j ^ 2 * lam j *
                                                                                (θhat m_out j -
                                                                                    θ j) ^
                                                                                  2 ∂M ⋯)
                                                                        (P θ)) →
                                                            have prior :=
                                                              MeasureTheory.Measure.pi fun k =>
                                                                DPTheory.Paper17.smoothPrior1D (a k)
                                                                  (π_dens k);
                                                            have ρ_pi := fun θ k =>
                                                              if θ k ∈ Set.Ioo (-a k) (a k) then
                                                                -π_dens' k (θ k) / π_dens k (θ k)
                                                              else 0;
                                                            have r := fun j =>
                                                              ∫ (θ : Fin d → ℝ),
                                                                ∫ (D : Fin (m + 1) → X),
                                                                  ∫ (m_out : Ω_M),
                                                                    (θhat m_out j - θ j) ^
                                                                      2 ∂M
                                                                      D ∂MeasureTheory.Measure.pi
                                                                    fun x => P θ ∂prior;
                                                            have J := fun j =>
                                                              ∫ (θ : Fin d → ℝ),
                                                                ρ_pi θ j ^ 2 ∂prior;
                                                            ∑ j,
                                                                max 0 (1 - √(r j * J j)) ^ 2 /
                                                                  (lam j * r j) ≤
                                                              ↑(m + 1) ^ 2 * κ
```

### `DPTheory.Paper17.theorem3_part1_minimax_W1_bochner_expectation` (`theorem`, L20837)

```lean
theorem DPTheory.Paper17.theorem3_part1_minimax_W1_bochner_expectation :
∀ {d n : ℕ},
  1 ≤ d →
    1 ≤ n →
      ∀ {R_W μ_DP : ℝ},
        0 < R_W →
          0 < μ_DP →
            ∀ {Ω_M : Type u_1} [inst : MeasurableSpace Ω_M]
              (M : (Fin n → Fin d → ℝ) → MeasureTheory.Measure Ω_M),
              Measurable M →
                DPTheory.ProbFDP M DPTheory.HammingAdj (DPTheory.Paper17.gaussianTradeoff μ_DP) →
                  ∀ (synthLaw : Ω_M → MeasureTheory.Measure (Fin d → ℝ)),
                    (∀ (m : Ω_M), MeasureTheory.IsProbabilityMeasure (synthLaw m)) →
                      (∀ (m : Ω_M) (j : Fin d),
                          MeasureTheory.Integrable (fun x => x j) (synthLaw m)) →
                        (∀ (j : Fin d),
                            Measurable fun m => DPTheory.Paper17.meanVec (synthLaw m) j) →
                          (∀ (θ : Fin d → ℝ),
                              DPTheory.Paper17.l2Norm θ ≤ R_W →
                                ∀ (D : Fin n → Fin d → ℝ),
                                  MeasureTheory.Integrable
                                    (fun m =>
                                      DPTheory.Paper17.wasserstein1
                                          (DPTheory.Paper17.gaussianVecMeasure θ 1) (synthLaw m) ^
                                        2)
                                    (M D)) →
                            (∀ (θ : Fin d → ℝ),
                                DPTheory.Paper17.l2Norm θ ≤ R_W →
                                  MeasureTheory.Integrable
                                    (fun D =>
                                      ∫ (m : Ω_M),
                                        DPTheory.Paper17.wasserstein1
                                            (DPTheory.Paper17.gaussianVecMeasure θ 1) (synthLaw m) ^
                                          2 ∂M D)
                                    (MeasureTheory.Measure.pi fun x =>
                                      DPTheory.Paper17.gaussianVecMeasure θ 1)) →
                              have L :=
                                1 / (2 * Real.pi) *
                                  min R_W (√(↑d / ↑n) + ↑d / (↑n * √(Real.exp (μ_DP ^ 2) - 1)));
                              (∀ (θ : Fin d → ℝ),
                                  DPTheory.Paper17.l2Norm θ ≤ R_W →
                                    DPTheory.Paper17.expectedW1SqRisk M synthLaw θ =
                                      ENNReal.ofReal
                                        (∫ (D : Fin n → Fin d → ℝ),
                                          ∫ (m : Ω_M),
                                            DPTheory.Paper17.wasserstein1
                                                (DPTheory.Paper17.gaussianVecMeasure θ 1)
                                                (synthLaw m) ^
                                              2 ∂M
                                              D ∂MeasureTheory.Measure.pi fun x =>
                                            DPTheory.Paper17.gaussianVecMeasure θ 1)) ∧
                                (∀ ε > 0,
                                    ∃ θ,
                                      DPTheory.Paper17.l2Norm θ ≤ R_W ∧
                                        L ^ 2 - ε <
                                          ∫ (D : Fin n → Fin d → ℝ),
                                            ∫ (m : Ω_M),
                                              DPTheory.Paper17.wasserstein1
                                                  (DPTheory.Paper17.gaussianVecMeasure θ 1)
                                                  (synthLaw m) ^
                                                2 ∂M
                                                D ∂MeasureTheory.Measure.pi fun x =>
                                              DPTheory.Paper17.gaussianVecMeasure θ 1) ∧
                                  ∀ (B : ℝ),
                                    (∀ (θ : Fin d → ℝ),
                                        DPTheory.Paper17.l2Norm θ ≤ R_W →
                                          (∫ (D : Fin n → Fin d → ℝ),
                                              ∫ (m : Ω_M),
                                                DPTheory.Paper17.wasserstein1
                                                    (DPTheory.Paper17.gaussianVecMeasure θ 1)
                                                    (synthLaw m) ^
                                                  2 ∂M
                                                  D ∂MeasureTheory.Measure.pi fun x =>
                                                DPTheory.Paper17.gaussianVecMeasure θ 1) ≤
                                            B) →
                                      L ^ 2 ≤ B
```

### `DPTheory.Paper17.theorem3_part3_localized_chiSq_tendsto_zero` (`theorem`, L20921)

```lean
theorem DPTheory.Paper17.theorem3_part3_localized_chiSq_tendsto_zero :
∀ {d : ℕ} (μ : Fin d → ℝ) {R_W η : ℝ},
  DPTheory.Paper17.l2Norm μ ≤ R_W →
    0 < η →
      ∀ (n : ℕ → ℕ),
        (∀ (k : ℕ), 1 ≤ n k) →
          ∀ (t C μ_DP : ℕ → ℝ),
            (∀ (k : ℕ), 0 < t k) →
              (∀ (k : ℕ), R_W + t k ≤ C k) →
                (∀ (k : ℕ), 0 < μ_DP k) →
                  Filter.Tendsto (fun k => ↑d / ↑(n k)) Filter.atTop (nhds 0) →
                    Filter.Tendsto (fun k => 2 * C k / (↑(n k) * μ_DP k) * √↑d) Filter.atTop
                        (nhds 0) →
                      Filter.Tendsto t Filter.atTop Filter.atTop →
                        Filter.Tendsto
                          (fun k =>
                            ∫⁻ (D : Fin (n k) → Fin d → ℝ),
                              (DPTheory.Paper17.privateMeanMech (C k) (μ_DP k) D)
                                {μhat |
                                  ENNReal.ofReal η ≤
                                    DPTheory.chiSqDiv (DPTheory.Paper17.gaussianVecMeasure μ 1)
                                      (DPTheory.Paper17.gaussianVecMeasure μhat
                                        1)} ∂MeasureTheory.Measure.pi fun x =>
                                DPTheory.Paper17.gaussianVecMeasure μ 1)
                          Filter.atTop (nhds 0)
```

### `DPTheory.Paper17.theorem3_part3_localized_chiSq_tendsto_zero_logClip` (`theorem`, L20976)

```lean
theorem DPTheory.Paper17.theorem3_part3_localized_chiSq_tendsto_zero_logClip :
∀ {d : ℕ} (μ : Fin d → ℝ) {R_W μ_DP η : ℝ},
  DPTheory.Paper17.l2Norm μ ≤ R_W →
    0 < μ_DP →
      0 < η →
        have n := fun k => k + 2;
        have t := fun k => 2 * √(Real.log ↑(k + 2));
        have C := fun k => R_W + t k;
        Filter.Tendsto
          (fun k =>
            ∫⁻ (D : Fin (n k) → Fin d → ℝ),
              (DPTheory.Paper17.privateMeanMech (C k) μ_DP D)
                {μhat |
                  ENNReal.ofReal η ≤
                    DPTheory.chiSqDiv (DPTheory.Paper17.gaussianVecMeasure μ 1)
                      (DPTheory.Paper17.gaussianVecMeasure μhat
                        1)} ∂MeasureTheory.Measure.pi fun x =>
                DPTheory.Paper17.gaussianVecMeasure μ 1)
          Filter.atTop (nhds 0)
```

### `DPTheory.Paper17.example1_d100_same_M_ipm_separation` (`theorem`, L21048)

```lean
theorem DPTheory.Paper17.example1_d100_same_M_ipm_separation :
have μ := fun x => 1;
DPTheory.Paper17.l2Norm μ = 10 ∧
  (∫ (D : Fin 10000 → Fin 100 → ℝ),
        ∫ (μhat : Fin 100 → ℝ),
          ∫ (z : Fin 10000 → Fin 100 → ℝ),
            DPTheory.Paper17.ipmLin (DPTheory.Paper17.gaussianVecMeasure μ 1)
              (DPTheory.Paper17.transportedCloud z
                μhat) ∂MeasureTheory.Measure.pi fun x =>
              DPTheory.Paper17.gaussianVecMeasure 0
                1 ∂DPTheory.Paper17.privateMeanMech 40 1
            D ∂MeasureTheory.Measure.pi fun x => DPTheory.Paper17.gaussianVecMeasure μ 1) <
      3 / 10 ∧
    (∀ (w : (Fin 10000 → Fin 100 → ℝ) → Fin 10000 → ℝ),
        (∀ (z : Fin 10000 → Fin 100 → ℝ) (j : Fin 10000), 0 ≤ w z j) →
          (∀ (z : Fin 10000 → Fin 100 → ℝ), ∑ j, w z j = 1) →
            MeasureTheory.Integrable
                (fun z =>
                  DPTheory.Paper17.ipmLin (DPTheory.Paper17.gaussianVecMeasure μ 1)
                    (DPTheory.Paper17.staticReweightMeasure z (w z)))
                (MeasureTheory.Measure.pi fun x => DPTheory.Paper17.gaussianVecMeasure 0 1) →
              5 <
                ∫ (z : Fin 10000 → Fin 100 → ℝ),
                  DPTheory.Paper17.ipmLin (DPTheory.Paper17.gaussianVecMeasure μ 1)
                    (DPTheory.Paper17.staticReweightMeasure z
                      (w
                        z)) ∂MeasureTheory.Measure.pi fun x =>
                    DPTheory.Paper17.gaussianVecMeasure 0 1) ∧
      ∀ (M : ℕ),
        1 ≤ M →
          ∀ (w : (Fin M → Fin 100 → ℝ) → Fin M → ℝ),
            (∀ (z : Fin M → Fin 100 → ℝ) (j : Fin M), 0 ≤ w z j) →
              (∀ (z : Fin M → Fin 100 → ℝ), ∑ j, w z j = 1) →
                MeasureTheory.Integrable
                    (fun z =>
                      DPTheory.Paper17.ipmLin (DPTheory.Paper17.gaussianVecMeasure μ 1)
                        (DPTheory.Paper17.staticReweightMeasure z (w z)))
                    (MeasureTheory.Measure.pi fun x => DPTheory.Paper17.gaussianVecMeasure 0 1) →
                  (∫ (z : Fin M → Fin 100 → ℝ),
                        DPTheory.Paper17.ipmLin (DPTheory.Paper17.gaussianVecMeasure μ 1)
                          (DPTheory.Paper17.staticReweightMeasure z
                            (w
                              z)) ∂MeasureTheory.Measure.pi fun x =>
                          DPTheory.Paper17.gaussianVecMeasure 0 1) ≤
                      5 →
                    268000 < ↑M
```

### `DPTheory.Paper17.theorem3_part2_randomized_mean_ipm_barrier` (`theorem`, L21127)

```lean
theorem DPTheory.Paper17.theorem3_part2_randomized_mean_ipm_barrier :
∀ {Ω_ξ : Type u_1} [inst : MeasurableSpace Ω_ξ] (ν : MeasureTheory.Measure Ω_ξ)
  [MeasureTheory.IsProbabilityMeasure ν] {M d : ℕ},
  1 ≤ M →
    ∀ (μ : Fin d → ℝ),
      μ ≠ 0 →
        ∀ (w : Ω_ξ → (Fin M → Fin d → ℝ) → Fin M → ℝ),
          (∀ (ξ : Ω_ξ) (z : Fin M → Fin d → ℝ) (j : Fin M), 0 ≤ w ξ z j) →
            (∀ (ξ : Ω_ξ) (z : Fin M → Fin d → ℝ), ∑ j, w ξ z j = 1) →
              (∀ (ξ : Ω_ξ),
                  MeasureTheory.Integrable
                    (fun z =>
                      DPTheory.Paper17.ipmLin (DPTheory.Paper17.gaussianVecMeasure μ 1)
                        (DPTheory.Paper17.staticReweightMeasure z (w ξ z)))
                    (MeasureTheory.Measure.pi fun x => DPTheory.Paper17.gaussianVecMeasure 0 1)) →
                MeasureTheory.Integrable
                    (fun ξ =>
                      ∫ (z : Fin M → Fin d → ℝ),
                        DPTheory.Paper17.ipmLin (DPTheory.Paper17.gaussianVecMeasure μ 1)
                          (DPTheory.Paper17.staticReweightMeasure z
                            (w ξ
                              z)) ∂MeasureTheory.Measure.pi fun x =>
                          DPTheory.Paper17.gaussianVecMeasure 0 1)
                    ν →
                  DPTheory.Paper17.l2Norm μ - √(2 * Real.log ↑M) ≤
                      ∫ (ξ : Ω_ξ),
                        ∫ (z : Fin M → Fin d → ℝ),
                          DPTheory.Paper17.ipmLin (DPTheory.Paper17.gaussianVecMeasure μ 1)
                            (DPTheory.Paper17.staticReweightMeasure z
                              (w ξ
                                z)) ∂MeasureTheory.Measure.pi fun x =>
                            DPTheory.Paper17.gaussianVecMeasure 0 1 ∂ν ∧
                    (∫ (ξ : Ω_ξ),
                          ∫ (z : Fin M → Fin d → ℝ),
                            DPTheory.Paper17.ipmLin (DPTheory.Paper17.gaussianVecMeasure μ 1)
                              (DPTheory.Paper17.staticReweightMeasure z
                                (w ξ
                                  z)) ∂MeasureTheory.Measure.pi fun x =>
                              DPTheory.Paper17.gaussianVecMeasure 0 1 ∂ν ≤
                        DPTheory.Paper17.l2Norm μ / 2 →
                      Real.exp (DPTheory.Paper17.l2NormSq μ / 8) ≤ ↑M ∧
                        Real.exp
                            ((InformationTheory.klDiv (DPTheory.Paper17.gaussianVecMeasure μ 1)
                                  (DPTheory.Paper17.gaussianVecMeasure 0 1)).toReal /
                              4) ≤
                          ↑M)
```

### `DPTheory.Paper17.remark4_d100_arbitrary_cloud_W1_floors` (`theorem`, L21195)

```lean
theorem DPTheory.Paper17.remark4_d100_arbitrary_cloud_W1_floors :
∀ (μ : Fin 100 → ℝ),
  (∀ (a : Fin 270000 → Fin 100 → ℝ) (w : Fin 270000 → ℝ),
      (∀ (j : Fin 270000), 0 ≤ w j) →
        ∑ j, w j = 1 →
          58 / 10 <
            DPTheory.Paper17.wasserstein1 (DPTheory.Paper17.gaussianVecMeasure μ 1)
              (DPTheory.Paper17.staticReweightMeasure a w)) ∧
    ∀ (a : Fin (10 ^ 12) → Fin 100 → ℝ) (w : Fin (10 ^ 12) → ℝ),
      (∀ (j : Fin (10 ^ 12)), 0 ≤ w j) →
        ∑ j, w j = 1 →
          48 / 10 <
            DPTheory.Paper17.wasserstein1 (DPTheory.Paper17.gaussianVecMeasure μ 1)
              (DPTheory.Paper17.staticReweightMeasure a w)
```

### `DPTheory.Paper17.measurable_privateMeanMech` (`theorem`, L21265)

```lean
theorem DPTheory.Paper17.measurable_privateMeanMech :
∀ {n d : ℕ} {C μ_DP : ℝ}, Measurable (DPTheory.Paper17.privateMeanMech C μ_DP)
```

## 3. Compiled Non-Vacuity Witnesses (14)

### `DPTheory.Paper17.witness_theorem1_part1_adaptiveGaussFilter` (`theorem`, L7360)

```lean
theorem DPTheory.Paper17.witness_theorem1_part1_adaptiveGaussFilter :
have q := fun k D h =>
  if hk : ↑k = 0 then if D 0 = true then 1 else 0
  else if 0 ≤ h ⟨0, ⋯⟩ then if D 1 = true then 1 else 0 else -if D 1 = true then 1 else 0;
DPTheory.ProbFDP (DPTheory.Paper17.adaptiveGaussKernel 1 2 q) DPTheory.HammingAdj
  (DPTheory.Paper17.gaussianTradeoff √2)
```

### `DPTheory.Paper17.witness_theorem1_part1_bandMF` (`theorem`, L7392)

```lean
theorem DPTheory.Paper17.witness_theorem1_part1_bandMF :
have C := fun i j => if ↑j ≤ ↑i then 1 else 0;
have Δ := fun j x => if j = 0 then 1 else 0;
DPTheory.Paper17.IsBBandedLowerTri 2 C ∧
  DPTheory.Paper17.IsBMinSep 2 Δ ∧
    √(∑ i, DPTheory.Paper17.l2NormSq (DPTheory.Paper17.matApply C Δ i)) = √2 ∧
      √(DPTheory.Paper17.colNormSq C 0) = √2 ∧ 1 < √2
```

### `DPTheory.Paper17.witness_theorem1_part2_pureDPToGDP` (`theorem`, L7404)

```lean
theorem DPTheory.Paper17.witness_theorem1_part2_pureDPToGDP :
DPTheory.ProbFDP (fun x => ProbabilityTheory.gaussianReal 0 1) DPTheory.HammingAdj
    (DPTheory.Paper17.gaussianTradeoff (DPTheory.Paper17.pureDPToGDP 1)) ∧
  DPTheory.Paper17.pureDPToGDP 1 ≤ √(Real.pi / 2)
```

### `DPTheory.Paper17.witness_theorem1_part3_sampleSplit_and_zeroEpsEnsemble` (`theorem`, L7421)

```lean
theorem DPTheory.Paper17.witness_theorem1_part3_sampleSplit_and_zeroEpsEnsemble :
have M_sel := fun D => ProbabilityTheory.gaussianReal (if D 0 = true then 1 else 0) 1;
have M_inf := fun w D => ProbabilityTheory.gaussianReal (w + if D 0 = true then 1 else 0) 1;
have splitSel := fun D i => D (Fin.castAdd 1 i);
have splitInf := fun D j => D (Fin.natAdd 1 j);
have M_joint := fun D => (M_sel (splitSel D)).bind fun w => M_inf w (splitInf D);
have ensembleKernel := fun y => DPTheory.Paper17.gaussianVecMeasure (fun x => y) 1;
DPTheory.ProbFDP (fun D => (M_joint D).bind ensembleKernel) DPTheory.HammingAdj
  (DPTheory.Paper17.gaussianTradeoff 1)
```

### `DPTheory.Paper17.witness_theorem2_parts_a_b_c_d_e` (`theorem`, L7493)

```lean
theorem DPTheory.Paper17.witness_theorem2_parts_a_b_c_d_e :
MeasureTheory.Measure.map (fun x => DPTheory.Paper17.pivotScale 20 (1 - 0) * x)
      (DPTheory.Paper17.studentTMeasure 20) =
    DPTheory.Paper17.studentTMeasure 20 ∧
  ((DPTheory.Paper17.studentTMeasure 20) (Set.Icc (-2) 2)).toReal <
      ((MeasureTheory.Measure.map (fun x => DPTheory.Paper17.pivotScale 20 (1 - 1 / 2) * x)
            (DPTheory.Paper17.studentTMeasure 20))
          (Set.Icc (-2) 2)).toReal ∧
    ((DPTheory.Paper17.nonCentralTMeasure 20 1) (Set.Icc (-2) 2)).toReal <
        ((DPTheory.Paper17.studentTMeasure 20) (Set.Icc (-2) 2)).toReal ∧
      MeasureTheory.Measure.map DPTheory.Paper17.mech3LimitPivot
            (DPTheory.Paper17.jointLimitLaw 20) ≠
          DPTheory.Paper17.studentTMeasure 20 ∧
        ((MeasureTheory.Measure.map (fun x => DPTheory.Paper17.pivotScale 20 3 * x)
                (DPTheory.Paper17.studentTMeasure 20))
              (Set.Icc (-2) 2)).toReal <
          ((DPTheory.Paper17.studentTMeasure 20) (Set.Icc (-2) 2)).toReal
```

### `DPTheory.Paper17.witness_prop1_schur_and_consistency` (`theorem`, L7523)

```lean
theorem DPTheory.Paper17.witness_prop1_schur_and_consistency :
have G := 1;
have C := 1;
have M := 2 • 1;
DPTheory.Paper17.lsObjective G C M (C * G) = 1 ∧
  (∀ (A : Matrix (Fin 1) (Fin 1) ℝ), 1 ≤ DPTheory.Paper17.lsObjective G C M A) ∧
    Filter.Tendsto (fun x => √((M - C * G⁻¹ * C.transpose).trace / M.trace)) Filter.atTop
      (nhds √(1 / 2))
```

### `DPTheory.Paper17.witness_lemma1_fvt_chiSq_contraction` (`theorem`, L7551)

```lean
theorem DPTheory.Paper17.witness_lemma1_fvt_chiSq_contraction :
∑ _j, max 0 (1 - √(1 * 1)) ^ 2 / (1 * 1) ≤ ↑1 ^ 2 * 0
```

### `DPTheory.Paper17.witness_theorem3_part1_minimax_W1` (`theorem`, L7722)

```lean
theorem DPTheory.Paper17.witness_theorem3_part1_minimax_W1 :
1 / (2 * Real.pi) * min (2 * Real.pi) (√(1 / 1) + 1 / (1 * √(Real.exp (1 ^ 2) - 1))) ≤ √(∑ _j, 10)
```

### `DPTheory.Paper17.witness_theorem3_parts_2_3_and_example1` (`theorem`, L7746)

```lean
theorem DPTheory.Paper17.witness_theorem3_parts_2_3_and_example1 :
DPTheory.ProbFDP (DPTheory.Paper17.privateMeanMech 10 1) DPTheory.HammingAdj
    (DPTheory.Paper17.gaussianTradeoff 1) ∧
  (DPTheory.Paper17.l2Norm fun x => 1) = 10 ∧
    InformationTheory.klDiv (DPTheory.Paper17.gaussianVecMeasure (fun x => 1) 1)
          (DPTheory.Paper17.gaussianVecMeasure 0 1) =
        ENNReal.ofReal 50 ∧
      ∀ (μhat : Fin 100 → ℝ),
        (∫ (z : Fin 10000 → Fin 100 → ℝ),
            DPTheory.Paper17.ipmLin (DPTheory.Paper17.gaussianVecMeasure (fun x => 1) 1)
              (DPTheory.Paper17.transportedCloud z
                μhat) ∂MeasureTheory.Measure.pi fun x => DPTheory.Paper17.gaussianVecMeasure 0 1) ≤
          1 / 10 + DPTheory.Paper17.l2Norm (μhat - fun x => 1)
```

### `DPTheory.Paper17.witness_theorem1_part2_nonconstant_pureDP` (`theorem`, L16190)

```lean
theorem DPTheory.Paper17.witness_theorem1_part2_nonconstant_pureDP :
have e := Real.exp 1;
have p := e / (e + 1);
have M_RR := fun b =>
  ENNReal.ofReal p • MeasureTheory.Measure.dirac b +
    ENNReal.ofReal (1 - p) • MeasureTheory.Measure.dirac !b;
M_RR true ≠ M_RR false ∧
  DPTheory.ProbPureDP M_RR (fun x x_1 => True) 1 ∧
    DPTheory.ProbFDP M_RR (fun x x_1 => True)
      (DPTheory.Paper17.gaussianTradeoff (DPTheory.Paper17.pureDPToGDP 1))
```

### `DPTheory.Paper17.witness_lemma1_informative_contraction` (`theorem`, L16278)

```lean
theorem DPTheory.Paper17.witness_lemma1_informative_contraction :
have J := Real.pi ^ 2 / 10 ^ 2;
∃ r,
  0 < r ∧
    r < 1 ∧
      r * J < 1 / 4 ∧
        1 / 4 < max 0 (1 - √(r * J)) ^ 2 / r ∧
          max 0 (1 - √(r * J)) ^ 2 / r ≤ 100 ^ 2 * (Real.exp (1 ^ 2) - 1)
```

### `DPTheory.Paper17.witness_theorem1_part3_randomized_splits` (`theorem`, L16815)

```lean
theorem DPTheory.Paper17.witness_theorem1_part3_randomized_splits :
have M_sel_r := fun v =>
  MeasureTheory.Measure.map (fun x => decide (0 ≤ x))
    (ProbabilityTheory.gaussianReal (if v 0 = true then 1 else 0) 1);
have M_inf_r := fun w v =>
  ProbabilityTheory.gaussianReal ((if w = true then 1 else -1) * if v 0 = true then 1 else 0) 1;
have M_sel_a := fun s =>
  MeasureTheory.Measure.map (fun x => decide (0 ≤ x))
    (ProbabilityTheory.gaussianReal (↑(Multiset.count true s)) 1);
have M_inf_a := fun w s =>
  ProbabilityTheory.gaussianReal ((if w = true then 1 else -1) * ↑(Multiset.count true s)) 1;
have μPerm := DPTheory.Paper17.uniformFintypeMeasure (Equiv.Perm (Fin (1 + 1)));
have M_rand_r := fun D =>
  μPerm.bind fun π =>
    (M_sel_r (DPTheory.Paper17.permSplitSel π D)).bind fun w =>
      MeasureTheory.Measure.map (fun y => (w, y)) (M_inf_r w (DPTheory.Paper17.permSplitInf π D));
have M_rand_a := fun D =>
  (DPTheory.Paper17.bernoulliSplitMultiset ⋯ D).bind fun st =>
    (M_sel_a st.1).bind fun w => MeasureTheory.Measure.map (fun y => (w, y)) (M_inf_a w st.2);
DPTheory.ProbFDP M_rand_r DPTheory.HammingAdj (DPTheory.Paper17.gaussianTradeoff 1) ∧
  DPTheory.ProbFDP M_rand_a DPTheory.AddRemoveAdj (DPTheory.Paper17.gaussianTradeoff 1)
```

### `DPTheory.Paper17.witness_theorem3_part1_minimax_W1_end_to_end` (`theorem`, L16901)

```lean
theorem DPTheory.Paper17.witness_theorem3_part1_minimax_W1_end_to_end :
ENNReal.ofReal
    ((1 / (2 * Real.pi) * min 10 (√(100 / 10000) + 100 / (10000 * √(Real.exp (1 ^ 2) - 1)))) ^ 2) ≤
  DPTheory.Paper17.minimaxW1Risk (DPTheory.Paper17.privateMeanMech 40 1)
    (fun m => DPTheory.Paper17.gaussianVecMeasure m 1) 10
```

### `DPTheory.Paper17.witness_lemma1_clamped_privateMean_informative` (`theorem`, L21294)

```lean
theorem DPTheory.Paper17.witness_lemma1_clamped_privateMean_informative :
have M := DPTheory.Paper17.privateMeanMech 20 1;
have prior := MeasureTheory.Measure.pi fun x => DPTheory.Paper17.cosinePriorMeasure 10;
have Pn := fun θ => MeasureTheory.Measure.pi fun x => DPTheory.Paper17.gaussianVecMeasure θ 1;
have θhat := fun m j => max (-10) (min 10 (m j));
have r_actual :=
  ∫ (θ : Fin 1 → ℝ),
    ∫ (D : Fin 10000 → Fin 1 → ℝ), ∫ (m : Fin 1 → ℝ), (θhat m 0 - θ 0) ^ 2 ∂M D ∂Pn θ ∂prior;
have J := Real.pi ^ 2 / 10 ^ 2;
DPTheory.ProbFDP M DPTheory.HammingAdj (DPTheory.Paper17.gaussianTradeoff 1) ∧
  0 < r_actual ∧
    r_actual < 1 ∧
      r_actual * J < 1 / 4 ∧
        1 / 4 < max 0 (1 - √(r_actual * J)) ^ 2 / r_actual ∧
          max 0 (1 - √(r_actual * J)) ^ 2 / r_actual ≤ 10000 ^ 2 * (Real.exp (1 ^ 2) - 1)
```

## 4. Negative-Control / Anti-Gaming Theorems (11)

### `DPTheory.Paper17.prop1_part1_singular_gram_counterexample` (`theorem`, L4660)

```lean
theorem DPTheory.Paper17.prop1_part1_singular_gram_counterexample :
∀ {δ : ℝ}, δ ≠ 0 → (∀ (a₀ _a₁ : ℝ), 1 ≤ 1 + a₀ ^ 2) ∧ ∀ (ψ : ℝ), ψ - (0 * 1 + δ⁻¹ * (δ * ψ)) = 0
```

### `DPTheory.Paper17.negative_zero_measure_not_probFDP` (`theorem`, L7763)

```lean
theorem DPTheory.Paper17.negative_zero_measure_not_probFDP :
∀ (f : ℝ → ℝ), ¬DPTheory.ProbFDP (fun x => 0) DPTheory.HammingAdj f
```

### `DPTheory.Paper17.negative_zero_measure_not_probPureDP` (`theorem`, L7772)

```lean
theorem DPTheory.Paper17.negative_zero_measure_not_probPureDP :
∀ (ε : ℝ), ¬DPTheory.ProbPureDP (fun x => 0) DPTheory.HammingAdj ε
```

### `DPTheory.Paper17.negative_deterministic_not_probFDP_gaussian` (`theorem`, L7780)

```lean
theorem DPTheory.Paper17.negative_deterministic_not_probFDP_gaussian :
∀ {μ : ℝ},
  0 ≤ μ →
    ¬DPTheory.ProbFDP (fun D => MeasureTheory.Measure.dirac (D 0)) DPTheory.HammingAdj
        (DPTheory.Paper17.gaussianTradeoff μ)
```

### `DPTheory.Paper17.negative_addRemove_variable_size_fails_probFDP` (`theorem`, L7808)

```lean
theorem DPTheory.Paper17.negative_addRemove_variable_size_fails_probFDP :
∀ {μ : ℝ},
  0 ≤ μ →
    ¬DPTheory.ProbFDP (fun s => MeasureTheory.Measure.dirac s.card) DPTheory.AddRemoveAdj
        (DPTheory.Paper17.gaussianTradeoff μ)
```

### `DPTheory.Paper17.negative_naive_single_table_ci_undercoverage` (`theorem`, L7837)

```lean
theorem DPTheory.Paper17.negative_naive_single_table_ci_undercoverage :
∀ {q : ℝ},
  0 < q →
    ¬((DPTheory.Paper17.studentTMeasure 20) (Set.Icc (-q) q)).toReal ≤
        ((MeasureTheory.Measure.map (fun x => DPTheory.Paper17.pivotScale 20 3 * x)
              (DPTheory.Paper17.studentTMeasure 20))
            (Set.Icc (-q) q)).toReal
```

### `DPTheory.Paper17.negative_constant_centering_zero_replace_gain` (`theorem`, L7847)

```lean
theorem DPTheory.Paper17.negative_constant_centering_zero_replace_gain :
∀ (μ : ℝ), 1 - μ - (0 - μ) = 1 - 0
```

### `DPTheory.Paper17.prop1_part1_singular_gram_seq_counterexample` (`theorem`, L11383)

```lean
theorem DPTheory.Paper17.prop1_part1_singular_gram_seq_counterexample :
have ψ := fun p x => p.1;
have b := fun p x => p.2;
have Q := fun n =>
  MeasureTheory.Measure.map (fun z => (z, z / (↑n + 1))) (ProbabilityTheory.gaussianReal 0 1);
have P := MeasureTheory.Measure.map (fun z => (z, 0)) (ProbabilityTheory.gaussianReal 0 1);
(∀ (n : ℕ), MeasureTheory.IsProbabilityMeasure (Q n)) ∧
  MeasureTheory.IsProbabilityMeasure P ∧
    Filter.Tendsto (fun n => DPTheory.Paper17.gramMat (Q n) b 0 0) Filter.atTop
        (nhds (DPTheory.Paper17.gramMat P b 0 0)) ∧
      Filter.Tendsto (fun n => DPTheory.Paper17.crossMat (Q n) ψ b 0 0) Filter.atTop
          (nhds (DPTheory.Paper17.crossMat P ψ b 0 0)) ∧
        (∀ (n : ℕ), DPTheory.Paper17.scoreMat (Q n) ψ 0 0 = 1) ∧
          DPTheory.Paper17.scoreMat P ψ 0 0 = 1 ∧
            Filter.Tendsto (fun n => ∫ (z : ℝ), |z / (↑n + 1)| ∂ProbabilityTheory.gaussianReal 0 1)
                Filter.atTop (nhds 0) ∧
              (∀ (n : ℕ), DPTheory.Paper17.rhoUnrep (Q n) ψ b = 0) ∧
                DPTheory.Paper17.rhoUnrep P ψ b = 1
```

### `DPTheory.Paper17.negative_bernoulliSplit_shardSize_leaks_probFDP` (`theorem`, L16313)

```lean
theorem DPTheory.Paper17.negative_bernoulliSplit_shardSize_leaks_probFDP :
∀ (μ : ℝ),
  have P₀ := MeasureTheory.Measure.dirac 0;
  have P₁ := (1 / 2) • MeasureTheory.Measure.dirac 0 + (1 / 2) • MeasureTheory.Measure.dirac 1;
  DPTheory.tradeoffFn P₀ P₁ 0 ≤ 1 / 2 ∧ 1 / 2 < DPTheory.Paper17.gaussianTradeoff μ 0
```

### `DPTheory.Paper17.negative_single_table_ci_undercoverage` (`theorem`, L16355)

```lean
theorem DPTheory.Paper17.negative_single_table_ci_undercoverage :
∀ {v_samp v_DP q : ℝ} (hvs : 0 < v_samp) (hvdp : 0 < v_DP),
  0 < q →
    (ProbabilityTheory.gaussianReal 0 (Nonneg.mk (v_samp + v_DP) ⋯))
        (Set.Icc (-(q * √v_samp)) (q * √v_samp)) <
      (ProbabilityTheory.gaussianReal 0 (Nonneg.mk v_samp ⋯))
        (Set.Icc (-(q * √v_samp)) (q * √v_samp))
```

### `DPTheory.Paper17.negative_bernoulliSplitMultiset_shardSize_leaks_probFDP` (`theorem`, L21522)

```lean
theorem DPTheory.Paper17.negative_bernoulliSplitMultiset_shardSize_leaks_probFDP :
have hp := DPTheory.Paper17.witness_theorem1_part3_randomized_splits._proof_1;
have M_card := fun D =>
  MeasureTheory.Measure.map (fun st => st.2.card) (DPTheory.Paper17.bernoulliSplitMultiset hp D);
M_card 0 = MeasureTheory.Measure.dirac 0 ∧
  M_card (() ::ₘ 0) =
      (1 / 2) • MeasureTheory.Measure.dirac 0 + (1 / 2) • MeasureTheory.Measure.dirac 1 ∧
    ∀ (μ : ℝ), ¬DPTheory.ProbFDP M_card DPTheory.AddRemoveAdj (DPTheory.Paper17.gaussianTradeoff μ)
```

## 5. Index of Remaining Public Declarations (0)

_None._
