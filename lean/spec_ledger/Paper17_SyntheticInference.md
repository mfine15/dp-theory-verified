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
| Headline Transitive Local Defs Included | 52 / 52 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 14 |
| Negative-Control / Anti-Gaming Theorems | 11 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (86)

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

### `DPTheory.Paper17.smoothPrior1D` (`def`, L20438)

```lean
def DPTheory.Paper17.smoothPrior1D :
ℝ → (ℝ → ℝ) → MeasureTheory.Measure ℝ
:=
fun a p =>
  MeasureTheory.volume.withDensity fun t => ENNReal.ofReal (if t ∈ Set.Icc (-a) a then p t else 0)
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (24)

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

### `DPTheory.Paper17.theorem2_part_a_hotelling_F_reduction` (`theorem`, L10838)

```lean
theorem DPTheory.Paper17.theorem2_part_a_hotelling_F_reduction :
∀ {B : ℕ},
  2 ≤ B →
    ∀ (θhat : Fin B → Fin 1 → ℝ) (θ₀ : Fin 1 → ℝ),
      0 < DPTheory.Paper17.sBet θhat 0 0 →
        DPTheory.Paper17.hotellingF θhat θ₀ = (DPTheory.Paper17.studentPivot θhat θ₀ fun x => 1) ^ 2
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

## 5. Index of Remaining Public Declarations (323)

| Line | Kind | Declaration |
|---:|---|---|
| L184 | `def` | `DPTheory.Paper17.stdNormalPDF` |
| L188 | `theorem` | `DPTheory.Paper17.stdNormalPDF_eq` |
| L192 | `theorem` | `DPTheory.Paper17.stdNormalPDF_pos` |
| L195 | `theorem` | `DPTheory.Paper17.stdNormalPDF_neg` |
| L198 | `theorem` | `DPTheory.Paper17.stdNormalPDF_continuous` |
| L204 | `theorem` | `DPTheory.Paper17.stdNormalPDF_integrable` |
| L207 | `theorem` | `DPTheory.Paper17.integral_stdNormalPDF` |
| L214 | `theorem` | `DPTheory.Paper17.stdNormalCDF_eq_setIntegral` |
| L226 | `theorem` | `DPTheory.Paper17.stdNormalCDF_sub_eq_intervalIntegral` |
| L241 | `theorem` | `DPTheory.Paper17.stdNormalCDF_nonneg` |
| L244 | `theorem` | `DPTheory.Paper17.stdNormalCDF_le_one` |
| L251 | `theorem` | `DPTheory.Paper17.stdNormalCDF_strictMono` |
| L265 | `theorem` | `DPTheory.Paper17.stdNormalCDF_pos` |
| L269 | `theorem` | `DPTheory.Paper17.stdNormalCDF_lt_one` |
| L273 | `theorem` | `DPTheory.Paper17.hasDerivAt_stdNormalCDF` |
| L285 | `theorem` | `DPTheory.Paper17.stdNormalCDF_continuous` |
| L288 | `theorem` | `DPTheory.Paper17.stdNormalCDF_neg` |
| L300 | `theorem` | `DPTheory.Paper17.stdNormalCDF_zero` |
| L305 | `theorem` | `DPTheory.Paper17.stdNormalCDF_tendsto_atTop` |
| L327 | `theorem` | `DPTheory.Paper17.stdNormalCDF_tendsto_atBot` |
| L334 | `theorem` | `DPTheory.Paper17.stdNormalCDF_surjOn_Ioo` |
| L359 | `theorem` | `DPTheory.Paper17.stdNormalCDF_stdNormalQuantile` |
| L364 | `theorem` | `DPTheory.Paper17.stdNormalQuantile_stdNormalCDF` |
| L368 | `theorem` | `DPTheory.Paper17.stdNormalQuantile_symm` |
| L374 | `theorem` | `DPTheory.Paper17.stdNormalQuantile_half` |
| L377 | `theorem` | `DPTheory.Paper17.stdNormalQuantile_strictMonoOn` |
| L388 | `theorem` | `DPTheory.Paper17.coe_nnSq` |
| L390 | `theorem` | `DPTheory.Paper17.nnSq_ne_zero` |
| L395 | `theorem` | `DPTheory.Paper17.gaussianReal_map_affine` |
| L403 | `theorem` | `DPTheory.Paper17.gaussianReal_Iic_eq_stdNormalCDF` |
| L425 | `theorem` | `DPTheory.Paper17.tradeoffSet_nonempty'` |
| L433 | `theorem` | `DPTheory.Paper17.tradeoffSet_bddBelow'` |
| L452 | `theorem` | `DPTheory.Paper17.isValidTradeoff_gaussianTradeoff` |
| L455 | `theorem` | `DPTheory.Paper17.tradeoffFn_eq_of_gaussian_llr` |
| L606 | `theorem` | `DPTheory.Paper17.gaussianTradeoff_eq_cdf` |
| L625 | `theorem` | `DPTheory.Paper17.gaussianTradeoff_zero_arg` |
| L643 | `theorem` | `DPTheory.Paper17.gaussianTradeoff_one_arg` |
| L648 | `theorem` | `DPTheory.Paper17.gaussianTradeoff_one_sub_cdf` |
| L657 | `theorem` | `DPTheory.Paper17.gaussianTradeoff_antitone_mu` |
| L669 | `theorem` | `DPTheory.Paper17.gaussianTradeoff_symm` |
| L689 | `theorem` | `DPTheory.Paper17.tradeoffFn_gaussianReal_eq` |
| L760 | `theorem` | `DPTheory.Paper17.exp_div_one_add_exp_mem_Ioo` |
| L767 | `theorem` | `DPTheory.Paper17.pureDPToGDP_nonneg` |
| L779 | `theorem` | `DPTheory.Paper17.disk_in_square_gaussian` |
| L892 | `theorem` | `DPTheory.Paper17.pureDPToGDP_le` |
| L994 | `theorem` | `DPTheory.Paper17.gaussianTradeoff_le_epsDeltaSymTradeoff_iff` |
| L1095 | `theorem` | `DPTheory.Paper17.ProbPureDP.toProbFDP_gaussian` |
| L1135 | `theorem` | `DPTheory.Paper17.l2NormSq_nonneg` |
| L1138 | `theorem` | `DPTheory.Paper17.l2Norm_nonneg` |
| L1141 | `theorem` | `DPTheory.Paper17.l2Norm_sq` |
| L1144 | `theorem` | `DPTheory.Paper17.l2NormSq_zero` |
| L1147 | `theorem` | `DPTheory.Paper17.l2Norm_zero` |
| L1150 | `theorem` | `DPTheory.Paper17.l2NormSq_eq_zero_iff` |
| L1159 | `theorem` | `DPTheory.Paper17.l2Norm_eq_zero_iff` |
| L1162 | `theorem` | `DPTheory.Paper17.l2NormSq_smul` |
| L1168 | `theorem` | `DPTheory.Paper17.l2Norm_smul` |
| L1173 | `theorem` | `DPTheory.Paper17.l2NormSq_neg` |
| L1176 | `theorem` | `DPTheory.Paper17.dotProd_self` |
| L1180 | `theorem` | `DPTheory.Paper17.dotProd_comm` |
| L1183 | `theorem` | `DPTheory.Paper17.dotProd_sq_le` |
| L1187 | `theorem` | `DPTheory.Paper17.abs_dotProd_le` |
| L1194 | `theorem` | `DPTheory.Paper17.l2Norm_add_le` |
| L1211 | `theorem` | `DPTheory.Paper17.l2Norm_sub_le` |
| L1222 | `theorem` | `DPTheory.Paper17.l2Norm_clipL2_le` |
| L1233 | `theorem` | `DPTheory.Paper17.constant_centering_addRemove_at_most_2x` |
| L1246 | `theorem` | `DPTheory.Paper17.constant_centering_replace_zero_gain` |
| L1255 | `def` | `DPTheory.Paper17.nnL2NormSq` |
| L1258 | `theorem` | `DPTheory.Paper17.coe_nnL2NormSq` |
| L1260 | `theorem` | `DPTheory.Paper17.isProb_map` |
| L1266 | `theorem` | `DPTheory.Paper17.filter_budget_telescoping` |
| L1325 | `theorem` | `DPTheory.Paper17.pathwise_sensitivity_addRemove` |
| L1345 | `theorem` | `DPTheory.Paper17.pathwise_sensitivity_replace` |
| L1400 | `theorem` | `DPTheory.Paper17.bandMF_norm_sq_eq` |
| L1442 | `theorem` | `DPTheory.Paper17.bandMF_restrictedStrategyNorm_le` |
| L1453 | `theorem` | `DPTheory.Paper17.bandMF_norm_attained` |
| L1491 | `theorem` | `DPTheory.Paper17.bandMF_b2_example` |
| L1523 | `theorem` | `DPTheory.Paper17.instIsProbabilityMeasureGaussianVecMeasure` |
| L1528 | `theorem` | `DPTheory.Paper17.gaussianVecMeasure_map_dotProd` |
| L1574 | `theorem` | `DPTheory.Paper17.lintegral_pi_prod` |
| L1596 | `theorem` | `DPTheory.Paper17.gaussianVecMeasure_ac_and_rnDeriv` |
| L1665 | `theorem` | `DPTheory.Paper17.tradeoffFn_gaussianVecMeasure_eq` |
| L1757 | `theorem` | `DPTheory.Paper17.gaussianVecMech_probFDP` |
| L1779 | `theorem` | `DPTheory.Paper17.measurable_prefixHist` |
| L1794 | `theorem` | `DPTheory.Paper17.measurable_adaptiveGaussStep` |
| L1845 | `theorem` | `DPTheory.Paper17.isProbabilityMeasure_adaptiveGaussKernel` |
| L1867 | `def` | `DPTheory.Paper17.adaptiveMartingale` |
| L1879 | `theorem` | `DPTheory.Paper17.adaptiveQuadVar_nonneg` |
| L1884 | `theorem` | `DPTheory.Paper17.prefixHist_finSnoc_castSucc` |
| L1889 | `theorem` | `DPTheory.Paper17.prefixHist_finSnoc_last` |
| L1894 | `theorem` | `DPTheory.Paper17.adaptiveGaussKernel_eq_withDensity` |
| L2029 | `theorem` | `DPTheory.Paper17.adaptiveGaussKernel_complex_martingale` |
| L2569 | `theorem` | `DPTheory.Paper17.tradeoffFn_bind_ge_of_pointwise` |
| L2670 | `theorem` | `DPTheory.Paper17.continuousOn_gaussianTradeoff` |
| L2749 | `theorem` | `DPTheory.Paper17.ProbFDP.postprocess_map` |
| L2757 | `theorem` | `DPTheory.Paper17.ProbFDP.postprocess_bind` |
| L2767 | `theorem` | `DPTheory.Paper17.poisson_subsample_tradeoff_ge` |
| L3047 | `theorem` | `DPTheory.Paper17.sampleVar_nonneg` |
| L3054 | `theorem` | `DPTheory.Paper17.quadForm_sBet_eq_sampleVar` |
| L3092 | `theorem` | `DPTheory.Paper17.sBet_shift_invariant` |
| L3113 | `theorem` | `DPTheory.Paper17.studentPivot_smul_pos` |
| L3151 | `theorem` | `DPTheory.Paper17.cov_U0_eq_Vtot_sub_SigmaPerp` |
| L3168 | `theorem` | `DPTheory.Paper17.h3_automatic_of_bounded_cond` |
| L3208 | `theorem` | `DPTheory.Paper17.studentized_taylor_remainder_bound` |
| L3231 | `theorem` | `DPTheory.Paper17.instIsProbabilityMeasureIidStdNormal` |
| L3238 | `theorem` | `DPTheory.Paper17.instIsProbabilityMeasureJointLimitLaw` |
| L3241 | `theorem` | `DPTheory.Paper17.cochran_mean_var_indep` |
| L3428 | `theorem` | `DPTheory.Paper17.instIsProbabilityMeasureSampleVarLaw` |
| L3440 | `theorem` | `DPTheory.Paper17.nonCentralTMeasure_zero` |
| L3444 | `theorem` | `DPTheory.Paper17.instIsProbabilityMeasureStudentT` |
| L3447 | `theorem` | `DPTheory.Paper17.instIsProbabilityMeasureNonCentralT` |
| L3455 | `theorem` | `DPTheory.Paper17.pivotScale_pos` |
| L3460 | `theorem` | `DPTheory.Paper17.pivotScale_one` |
| L3465 | `theorem` | `DPTheory.Paper17.pivotScale_lt_one` |
| L3474 | `theorem` | `DPTheory.Paper17.pivotScale_gt_one` |
| L3482 | `theorem` | `DPTheory.Paper17.ensemble_limit_pivot_law_eq` |
| L3629 | `theorem` | `DPTheory.Paper17.sampleVar_pos_ae` |
| L3675 | `theorem` | `DPTheory.Paper17.sampleVarLaw_pos_ae` |
| L3685 | `theorem` | `DPTheory.Paper17.gaussianReal_abs_le` |
| L3706 | `theorem` | `DPTheory.Paper17.gaussianReal_anderson_strict` |
| L3770 | `theorem` | `DPTheory.Paper17.studentT_coverage_strictAnti_scale` |
| L3876 | `theorem` | `DPTheory.Paper17.theorem2_part_a_exact_calibration_iff` |
| L3898 | `theorem` | `DPTheory.Paper17.theorem2_part_b_mechanism1_overcoverage` |
| L3913 | `theorem` | `DPTheory.Paper17.theorem2_part_b_Z_plus_U_model` |
| L3958 | `theorem` | `DPTheory.Paper17.theorem2_part_c_local_bias_undercoverage` |
| L4092 | `theorem` | `DPTheory.Paper17.theorem2_part_c_fixed_bias_collapse` |
| L4131 | `theorem` | `DPTheory.Paper17.theorem2_part_d_mech3_conditioning_blowup` |
| L4181 | `theorem` | `DPTheory.Paper17.theorem2_part_d_mech3_exact_root` |
| L4199 | `theorem` | `DPTheory.Paper17.theorem2_part_d_mech3_limit_ne_studentT` |
| L4344 | `theorem` | `DPTheory.Paper17.remark2_contrast_only_bias_insufficient` |
| L4359 | `theorem` | `DPTheory.Paper17.remark3_slow_derivative_drift` |
| L4422 | `theorem` | `DPTheory.Paper17.integral_sq_stdNormal` |
| L4428 | `theorem` | `DPTheory.Paper17.integral_pow_four_stdNormal` |
| L4476 | `theorem` | `DPTheory.Paper17.theorem2_part_e_mechanism4_undercoverage` |
| L4490 | `theorem` | `DPTheory.Paper17.theorem2_part_e_heteroskedastic_OLS` |
| L4550 | `theorem` | `DPTheory.Paper17.prop1_part1_schur_minimizer` |
| L4610 | `theorem` | `DPTheory.Paper17.prop1_part1_consistency` |
| L4670 | `theorem` | `DPTheory.Paper17.prop1_part2_collapsed_Z_plus_U` |
| L4677 | `theorem` | `DPTheory.Paper17.prop1_part2_heteroskedastic_OLS` |
| L4695 | `theorem` | `DPTheory.Paper17.gaussianReal_ac_and_rnDeriv_one` |
| L4720 | `theorem` | `DPTheory.Paper17.integrable_id_gaussianReal_one` |
| L4735 | `theorem` | `DPTheory.Paper17.klDiv_gaussianReal_one` |
| L4806 | `theorem` | `DPTheory.Paper17.klDiv_gaussianVec_one` |
| L4819 | `theorem` | `DPTheory.Paper17.chiSqDiv_gaussianReal_one` |
| L4871 | `theorem` | `DPTheory.Paper17.chiSqDiv_gaussianVec_one` |
| L4935 | `theorem` | `DPTheory.Paper17.ac_of_tradeoffFn_zero_ge_one` |
| L4971 | `theorem` | `DPTheory.Paper17.lintegral_posPart_sub_eq_half_sq` |
| L5005 | `theorem` | `DPTheory.Paper17.hockeyStick_properties` |
| L5072 | `theorem` | `DPTheory.Paper17.lintegral_rnDeriv_sq_eq_hockeyStick` |
| L5085 | `theorem` | `DPTheory.Paper17.chiSqDiv_add_one_eq_two_mul_sq` |
| L5119 | `theorem` | `DPTheory.Paper17.chiSqDiv_le_of_tradeoffFn_ge` |
| L5182 | `theorem` | `DPTheory.Paper17.chiSqDiv_le_exp_sq_sub_one_of_gdp` |
| L5204 | `theorem` | `DPTheory.Paper17.abs_integral_mul_le_sqrt_mul_sqrt` |
| L5282 | `theorem` | `DPTheory.Paper17.abs_integral_sub_le_sqrt_chiSq` |
| L5348 | `theorem` | `DPTheory.Paper17.lemma1_weight_optimization` |
| L5388 | `theorem` | `DPTheory.Paper17.integral_sqrt_le_sqrt_integral` |
| L5409 | `theorem` | `DPTheory.Paper17.sq_integral_le_integral_sq` |
| L5698 | `theorem` | `DPTheory.Paper17.classical_van_trees_of_cs` |
| L5717 | `def` | `DPTheory.Paper17.cosinePriorScore` |
| L5721 | `theorem` | `DPTheory.Paper17.cosinePriorDensity_nonneg` |
| L5727 | `theorem` | `DPTheory.Paper17.cosinePriorDensity_endpoints` |
| L5738 | `theorem` | `DPTheory.Paper17.cosinePriorDensity_integral_eq_one` |
| L5772 | `theorem` | `DPTheory.Paper17.cosinePrior_fisherInfo_eq` |
| L5809 | `theorem` | `DPTheory.Paper17.cosinePrior_ibp` |
| L5880 | `theorem` | `DPTheory.Paper17.abs_dotProd_le_l2Norm_mul` |
| L5896 | `theorem` | `DPTheory.Paper17.l2Norm_sub_eq_norm_neg` |
| L5900 | `theorem` | `DPTheory.Paper17.integral_dotProd_eq` |
| L5907 | `theorem` | `DPTheory.Paper17.ipmLin_eq_l2Norm_mean_diff` |
| L5960 | `theorem` | `DPTheory.Paper17.ipmLin_le_wasserstein1` |
| L6020 | `theorem` | `DPTheory.Paper17.gaussianVecMeasure_one_coord_integrable` |
| L6046 | `theorem` | `DPTheory.Paper17.gaussianVecMeasure_one_meanVec` |
| L6050 | `theorem` | `DPTheory.Paper17.gaussianVecMeasure_one_l2Norm_integrable` |
| L6066 | `theorem` | `DPTheory.Paper17.gaussianVecMeasure_one_translate` |
| L6088 | `theorem` | `DPTheory.Paper17.wasserstein1_gaussianVec_one` |
| L6331 | `theorem` | `DPTheory.Paper17.gaussian_max_exp_bound` |
| L6480 | `theorem` | `DPTheory.Paper17.isProbabilityMeasure_staticReweightMeasure` |
| L6494 | `theorem` | `DPTheory.Paper17.staticReweightMeasure_coord_integrable` |
| L6687 | `theorem` | `DPTheory.Paper17.gronwall_ode_transport_bound` |
| L6868 | `theorem` | `DPTheory.Paper17.flow_matching_pythagorean` |
| L6902 | `theorem` | `DPTheory.Paper17.privateMeanMech_probFDP` |
| L6975 | `theorem` | `DPTheory.Paper17.theorem3_part3_particles_ipm_upper` |
| L7132 | `theorem` | `DPTheory.Paper17.remark4_discrete_W1_ball_lower_bound` |
| L7299 | `theorem` | `DPTheory.Paper17.example1_d100_separation` |
| L7865 | `theorem` | `DPTheory.Paper17.bandMF_replace_norm_sq_le` |
| L7934 | `theorem` | `DPTheory.Paper17.roundHist_prefixHist` |
| L7948 | `theorem` | `DPTheory.Paper17.l2Norm_clippedRecordContrib_le` |
| L7979 | `theorem` | `DPTheory.Paper17.sum_fin_mul_eq_double_sum` |
| L8292 | `theorem` | `DPTheory.Paper17.instIsProbabilityMeasureCanonicalP` |
| L8306 | `theorem` | `DPTheory.Paper17.canonicalInv_mem_Icc` |
| L8314 | `theorem` | `DPTheory.Paper17.lt_canonicalInv_iff` |
| L8354 | `theorem` | `DPTheory.Paper17.measurable_canonicalInv` |
| L8391 | `theorem` | `DPTheory.Paper17.isProbabilityMeasure_canonicalQ` |
| L8396 | `theorem` | `DPTheory.Paper17.canonicalQ_Ioi` |
| L8415 | `theorem` | `DPTheory.Paper17.canonicalInv_eval_eq` |
| L8454 | `theorem` | `DPTheory.Paper17.canonicalQ_singleton_eq_zero` |
| L8477 | `theorem` | `DPTheory.Paper17.canonicalQ_Ici_of_pos` |
| L8488 | `theorem` | `DPTheory.Paper17.canonicalQ_Icc_zero` |
| L8499 | `theorem` | `DPTheory.Paper17.tradeoffFn_canonicalPair_eq` |
| L8939 | `theorem` | `DPTheory.Paper17.isValidTradeoff_tensorTradeoff` |
| L8947 | `theorem` | `DPTheory.Paper17.measurable_map_prodMk` |
| L9023 | `theorem` | `DPTheory.Paper17.tradeoffFn_compProd_ge_tensor` |
| L9549 | `theorem` | `DPTheory.Paper17.ProbFDP.adaptive_compProd` |
| L9592 | `theorem` | `DPTheory.Paper17.poisson_subsample_both_orientations` |
| L9712 | `theorem` | `DPTheory.Paper17.instIsProbabilityMeasureUniformFintype` |
| L9957 | `theorem` | `DPTheory.Paper17.isProbabilityMeasure_bernoulliBoolMeasure` |
| L9975 | `theorem` | `DPTheory.Paper17.isProbabilityMeasure_bernoulliSplitList` |
| L9991 | `theorem` | `DPTheory.Paper17.bernoulliSplitList_perm` |
| L10047 | `theorem` | `DPTheory.Paper17.bernoulliSplitMultiset_cons` |
| L10057 | `theorem` | `DPTheory.Paper17.isProbabilityMeasure_bernoulliSplitMultiset` |
| L10064 | `theorem` | `DPTheory.Paper17.bernoulliSplitMultiset_duplicate_card_one` |
| L10360 | `theorem` | `DPTheory.Paper17.mEstimator_studentized_linearization` |
| L10409 | `theorem` | `DPTheory.Paper17.orthogonal_score_decomposition_and_cov_splitting` |
| L10536 | `theorem` | `DPTheory.Paper17.instIsProbabilityMeasureRademacher` |
| L10546 | `theorem` | `DPTheory.Paper17.instIsProbabilityMeasureFairSignLaw` |
| L10549 | `theorem` | `DPTheory.Paper17.fairSign_Z_plus_U_exact_moments` |
| L10630 | `theorem` | `DPTheory.Paper17.studentPivot_gaussian_limit_eq` |
| L10727 | `theorem` | `DPTheory.Paper17.hotellingF_affine_invariance` |
| L10900 | `theorem` | `DPTheory.Paper17.lsObjectiveQ_eq_trace_expand` |
| L10986 | `theorem` | `DPTheory.Paper17.rhoUnrep_eq_schur` |
| L11164 | `theorem` | `DPTheory.Paper17.tendstoInProb_comp_continuousAt` |
| L11182 | `theorem` | `DPTheory.Paper17.tendstoInProb_prodMk` |
| L11199 | `theorem` | `DPTheory.Paper17.tendstoInProb_table_of_entries` |
| L11229 | `theorem` | `DPTheory.Paper17.prop1_part1_consistency_in_prob` |
| L11516 | `theorem` | `DPTheory.Paper17.isProbabilityMeasure_radMeasure` |
| L11529 | `theorem` | `DPTheory.Paper17.isProbabilityMeasure_kurt3Measure` |
| L11539 | `theorem` | `DPTheory.Paper17.prop1_part2_collapsed_Z_plus_U_model` |
| L11654 | `theorem` | `DPTheory.Paper17.prop1_part2_heteroskedastic_OLS_model` |
| L11809 | `theorem` | `DPTheory.Paper17.measurable_cosinePriorDensity` |
| L11813 | `theorem` | `DPTheory.Paper17.isProbabilityMeasure_cosinePriorMeasure` |
| L11832 | `theorem` | `DPTheory.Paper17.cosinePriorMeasure_integral_eq` |
| L11847 | `theorem` | `DPTheory.Paper17.cosinePriorMeasure_ae_Ioo` |
| L11871 | `theorem` | `DPTheory.Paper17.cosinePrior_score_eq_neg_deriv_div` |
| L11923 | `theorem` | `DPTheory.Paper17.measurable_cosinePriorScore` |
| L11930 | `theorem` | `DPTheory.Paper17.cosinePrior_fisherInfo_from_score` |
| L11993 | `theorem` | `DPTheory.Paper17.cosinePriorMeasure_ibp` |
| L12025 | `theorem` | `DPTheory.Paper17.lemma1_ghost_zero_of_score_mean_zero` |
| L12088 | `theorem` | `DPTheory.Paper17.lemma1_ghost_sq_of_fisher_bound` |
| L12192 | `theorem` | `DPTheory.Paper17.hasDerivAt_gaussianPDFReal_mean` |
| L12208 | `theorem` | `DPTheory.Paper17.gaussianPDFReal_one_le_dom` |
| L12235 | `theorem` | `DPTheory.Paper17.lintegral_fin_prod_pi` |
| L12263 | `theorem` | `DPTheory.Paper17.gaussianVecMeasure_eq_withDensity` |
| L12289 | `theorem` | `DPTheory.Paper17.integral_gaussianVecMeasure_eq_volume` |
| L12306 | `theorem` | `DPTheory.Paper17.gaussianSampleMeasure_eq_withDensity` |
| L12331 | `theorem` | `DPTheory.Paper17.integral_gaussianSampleMeasure_eq_volume` |
| L12356 | `theorem` | `DPTheory.Paper17.gaussianSample_hasDerivAt_and_continuous_deriv` |
| L12648 | `theorem` | `DPTheory.Paper17.gaussianVec_score_moments` |
| L12820 | `theorem` | `DPTheory.Paper17.integrable_eval_pi` |
| L12826 | `theorem` | `DPTheory.Paper17.integrable_mul_eval_pi` |
| L12839 | `theorem` | `DPTheory.Paper17.gaussianSample_score_integrable` |
| L12879 | `theorem` | `DPTheory.Paper17.measurable_integral_of_bounded` |
| L12901 | `theorem` | `DPTheory.Paper17.theorem3_part1_clamped_vanTrees` |
| L13570 | `theorem` | `DPTheory.Paper17.theorem3_part1_clamped_fvt` |
| L14530 | `theorem` | `DPTheory.Paper17.gronwall_ode_W1_coupling_bound` |
| L14609 | `theorem` | `DPTheory.Paper17.flow_matching_pythagorean_condExp` |
| L14690 | `theorem` | `DPTheory.Paper17.gaussianReal_exp_sq_div_four` |
| L14726 | `theorem` | `DPTheory.Paper17.gaussianVecMeasure_map_add` |
| L14743 | `theorem` | `DPTheory.Paper17.gaussianVec_exp_normSq_div_four` |
| L14760 | `theorem` | `DPTheory.Paper17.gaussianVec_clip_tail_bound` |
| L14853 | `theorem` | `DPTheory.Paper17.p17_integrable_eval_pi` |
| L14859 | `theorem` | `DPTheory.Paper17.gaussianVecMeasure_zero_l2Norm_le` |
| L14908 | `theorem` | `DPTheory.Paper17.p17_rawBar_sq_int` |
| L15020 | `theorem` | `DPTheory.Paper17.privateMeanMech_joint_expected_l2_error` |
| L15162 | `theorem` | `DPTheory.Paper17.theorem3_part3_joint_private_transport_ipm_upper` |
| L15338 | `theorem` | `DPTheory.Paper17.theorem3_part3_joint_private_transport_ipm_integrable` |
| L15513 | `theorem` | `DPTheory.Paper17.example1_d100_num_bound` |
| L15550 | `theorem` | `DPTheory.Paper17.example1_d100_joint_separation_aux` |
| L15560 | `theorem` | `DPTheory.Paper17.example1_d100_joint_separation` |
| L15583 | `theorem` | `DPTheory.Paper17.HasFiniteFirstMoment.coord_integrable` |
| L15593 | `theorem` | `DPTheory.Paper17.wasserstein1_wellDefined_of_hasFiniteFirstMoment` |
| L15659 | `theorem` | `DPTheory.Paper17.studentPivot_abs_le_iff_of_pos` |
| L15675 | `theorem` | `DPTheory.Paper17.theorem2_part_c_fixed_bias_pivot_collapse_div` |
| L15799 | `theorem` | `DPTheory.Paper17.wasserstein2_gaussianVec_one` |
| L15882 | `theorem` | `DPTheory.Paper17.remark4_gaussian_centered_ball_le` |
| L16021 | `theorem` | `DPTheory.Paper17.gaussianReal_laplace_sq` |
| L16067 | `theorem` | `DPTheory.Paper17.remark4_gaussian_chiSq_chernoff` |
| L16118 | `theorem` | `DPTheory.Paper17.remark4_d100_numerical_floor` |
| L16432 | `theorem` | `DPTheory.Paper17.erratum_lemma1_square_before_pospart_false` |
| L16452 | `theorem` | `DPTheory.Paper17.erratum_ipmLin_does_not_imply_wasserstein1` |
| L16625 | `theorem` | `DPTheory.Paper17.theorem3_part3_localized_chiSq_prob_bound` |
| L16963 | `theorem` | `DPTheory.Paper17.tradeoffFn_one_eq_zero` |
| L16976 | `theorem` | `DPTheory.Paper17.continuousOn_tradeoffFn` |
| L17138 | `theorem` | `DPTheory.Paper17.tensorTradeoff_one_eq_zero` |
| L17146 | `theorem` | `DPTheory.Paper17.continuousOn_tensorTradeoff` |
| L17154 | `theorem` | `DPTheory.Paper17.tensorList_regular` |
| L17185 | `theorem` | `DPTheory.Paper17.measurable_finSnoc` |
| L17197 | `theorem` | `DPTheory.Paper17.measurable_finCons` |
| L17209 | `theorem` | `DPTheory.Paper17.tradeoffFn_map_ge` |
| L17238 | `theorem` | `DPTheory.Paper17.isProbabilityMeasure_adaptiveTranscript` |
| L17264 | `theorem` | `DPTheory.Paper17.ProbFDP.adaptive_compProd_list` |
| L17521 | `theorem` | `DPTheory.Paper17.poissonSubsampleRaw_props` |
| L17539 | `theorem` | `DPTheory.Paper17.poissonSubsampleRawInv_props` |
| L17581 | `theorem` | `DPTheory.Paper17.poissonSubsampleCurve_properties` |
| L17711 | `theorem` | `DPTheory.Paper17.poissonSubsampleCurve_le_both_orientations` |
| L17989 | `theorem` | `DPTheory.Paper17.tradeoffFn_pi_canonical_ge_tensorList` |
| L18078 | `theorem` | `DPTheory.Paper17.alternatingTranscript_eq_bind_latentSim` |
| L18364 | `theorem` | `DPTheory.Paper17.mEstimator_root_taylor_linearization` |
| L18485 | `theorem` | `DPTheory.Paper17.gaussianVecMeasure_map_orthogonal` |
| L18556 | `def` | `DPTheory.Paper17.householderMat` |
| L18561 | `theorem` | `DPTheory.Paper17.householderMat_symm_ortho` |
| L18602 | `theorem` | `DPTheory.Paper17.householderMat_mulVec_eq` |
| L18639 | `theorem` | `DPTheory.Paper17.symm_idempotent_quadForm_law` |
| L18789 | `theorem` | `DPTheory.Paper17.gram_schur_inv_zero_zero` |
| L18853 | `theorem` | `DPTheory.Paper17.gaussianVecMeasure_l2NormSq_pos_ae` |
| L18877 | `theorem` | `DPTheory.Paper17.measurePreserving_pi_comp` |
| L18891 | `theorem` | `DPTheory.Paper17.measurePreserving_prod_pi` |
| L18946 | `theorem` | `DPTheory.Paper17.measurePreserving_transpose_pi` |
| L18991 | `theorem` | `DPTheory.Paper17.gaussianMatrix_gram_isUnit_ae` |
| L19220 | `def` | `DPTheory.Paper17.helmertHouseholder` |
| L19228 | `theorem` | `DPTheory.Paper17.helmertHouseholder_props` |
| L19263 | `theorem` | `DPTheory.Paper17.sBet_isUnit_det_ae` |
| L19355 | `theorem` | `DPTheory.Paper17.hotellingFLaw_eq_centralFMeasure` |
| L19979 | `theorem` | `DPTheory.Paper17.tendstoInProb_integral_of_weak_ui` |
| L20088 | `theorem` | `DPTheory.Paper17.prop1_part1_consistency_of_weak_ui` |
| L20254 | `theorem` | `DPTheory.Paper17.prop1_part1_consistency_of_weak_ui_prob` |
| L20317 | `theorem` | `DPTheory.Paper17.prop1_part2_collapsed_Z_plus_U_model_bias` |
| L20390 | `theorem` | `DPTheory.Paper17.prop1_part2_heteroskedastic_OLS_augmented_basis` |
| L20442 | `theorem` | `DPTheory.Paper17.smoothPrior1D_isProb` |
| L20468 | `theorem` | `DPTheory.Paper17.smoothPrior1D_integral_eq` |
| L20507 | `theorem` | `DPTheory.Paper17.smoothPrior1D_ibp` |
| L20921 | `theorem` | `DPTheory.Paper17.theorem3_part3_localized_chiSq_tendsto_zero` |
| L20976 | `theorem` | `DPTheory.Paper17.theorem3_part3_localized_chiSq_tendsto_zero_logClip` |
| L21048 | `theorem` | `DPTheory.Paper17.example1_d100_same_M_ipm_separation` |
| L21195 | `theorem` | `DPTheory.Paper17.remark4_d100_arbitrary_cloud_W1_floors` |
| L21265 | `theorem` | `DPTheory.Paper17.measurable_privateMeanMech` |
