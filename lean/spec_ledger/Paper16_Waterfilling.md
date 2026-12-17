# Kernel SpecAudit Ledger: `Paper16_Waterfilling.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/Paper16_Waterfilling.lean` |
| Module | `DPTheory.Papers.Paper16_Waterfilling` |
| SHA-256 | `d94e3a702cda243b85d9f3b668702fc7957edc4473d7a8c837431737ea3f0b0e` |
| Line Count | 21,054 |
| Total Local Kernel Declarations | 1,212 |
| User-Visible Declarations | 496 (485 public, 11 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 0 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 129 / 129 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 10 |
| Negative-Control / Anti-Gaming Theorems | 6 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (132)

### `DPTheory.Paper16.SpectralModel` (`structure`, L173)

```lean
structure DPTheory.Paper16.SpectralModel : ℕ → ℕ → Type where
  .hd : ∀ {d n : ℕ} (self : DPTheory.Paper16.SpectralModel d n), 1 ≤ d
  .hn : ∀ {d n : ℕ} (self : DPTheory.Paper16.SpectralModel d n), 1 ≤ n
  .tauSq : {d n : ℕ} → DPTheory.Paper16.SpectralModel d n → Fin d → ℝ
  .lam : {d n : ℕ} → DPTheory.Paper16.SpectralModel d n → Fin d → ℝ
  .w : {d n : ℕ} → DPTheory.Paper16.SpectralModel d n → Fin d → ℝ
  .htauSq : ∀ {d n : ℕ} (self : DPTheory.Paper16.SpectralModel d n) (j : Fin d), 0 < self.tauSq j
  .hlam : ∀ {d n : ℕ} (self : DPTheory.Paper16.SpectralModel d n) (j : Fin d), 0 < self.lam j
  .hw : ∀ {d n : ℕ} (self : DPTheory.Paper16.SpectralModel d n) (j : Fin d), 0 < self.w j
```

### `DPTheory.Paper16.SpectralModel.tau` (`def`, L193)

```lean
def DPTheory.Paper16.SpectralModel.tau :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → Fin d → ℝ
:=
fun {d n} M j => √(M.tauSq j)
```

### `DPTheory.Paper16.SpectralModel.postVar` (`def`, L201)

```lean
def DPTheory.Paper16.SpectralModel.postVar :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → ℕ → Fin d → ℝ
:=
fun {d n} M k j => ((M.tauSq j)⁻¹ + ↑k * M.lam j)⁻¹
```

### `DPTheory.Paper16.SpectralModel.nonDPRisk` (`def`, L252)

```lean
def DPTheory.Paper16.SpectralModel.nonDPRisk :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → ℝ
:=
fun {d n} M => ∑ j, M.w j * M.postVar n j
```

### `DPTheory.Paper16.SpectralModel.priorRisk` (`def`, L255)

```lean
def DPTheory.Paper16.SpectralModel.priorRisk :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → ℝ
:=
fun {d n} M => ∑ j, M.w j * M.tauSq j
```

### `DPTheory.Paper16.SpectralModel.effSampleSize` (`def`, L268)

```lean
def DPTheory.Paper16.SpectralModel.effSampleSize :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → Fin d → ℝ → ℝ
:=
fun {d n} M j r => ((min r (M.tauSq j))⁻¹ - (M.tauSq j)⁻¹) / M.lam j
```

### `DPTheory.Paper16.SpectralModel.looSNR` (`def`, L272)

```lean
def DPTheory.Paper16.SpectralModel.looSNR :
ℕ → ℝ → ℝ
:=
fun n a => a / (↑n * (↑n - a))
```

### `DPTheory.Paper16.SpectralModel.effFromSNR` (`def`, L276)

```lean
def DPTheory.Paper16.SpectralModel.effFromSNR :
ℕ → ℝ → ℝ
:=
fun n q => ↑n ^ 2 * q / (1 + ↑n * q)
```

### `DPTheory.Paper16.SpectralModel.coordRisk` (`def`, L280)

```lean
def DPTheory.Paper16.SpectralModel.coordRisk :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → Fin d → ℝ → ℝ
:=
fun {d n} M j a => ((M.tauSq j)⁻¹ + M.lam j * a)⁻¹
```

### `DPTheory.Paper16.SpectralModel.weightedRisk` (`def`, L284)

```lean
def DPTheory.Paper16.SpectralModel.weightedRisk :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → (Fin d → ℝ) → ℝ
:=
fun {d n} M a => ∑ j, M.w j * M.coordRisk j (a j)
```

### `DPTheory.Paper16.gaussianVecMech` (`def`, L1367)

```lean
def DPTheory.Paper16.gaussianVecMech :
{α : Type u_1} →
  {k : ℕ} → (α → Fin k → ℝ) → (Fin k → NNReal) → α → MeasureTheory.Measure (Fin k → ℝ)
:=
fun {α} {k} q v x => MeasureTheory.Measure.pi fun j => ProbabilityTheory.gaussianReal (q x j) (v j)
```

### `DPTheory.Paper16.condMI` (`def`, L1432)

```lean
def DPTheory.Paper16.condMI :
{𝓨 : Type u_1} →
  {𝓩 : Type u_2} →
    {𝓜 : Type u_3} →
      [inst : MeasurableSpace 𝓨] →
        [inst_1 : MeasurableSpace 𝓩] →
          [inst_2 : MeasurableSpace 𝓜] →
            MeasureTheory.Measure 𝓨 →
              ProbabilityTheory.Kernel 𝓨 𝓩 → ProbabilityTheory.Kernel (𝓨 × 𝓩) 𝓜 → ENNReal
:=
fun {𝓨} {𝓩} {𝓜} [MeasurableSpace 𝓨] [MeasurableSpace 𝓩] [MeasurableSpace 𝓜] μY κZ κM =>
  have μYZZ' := (μY.compProd κZ).compProd (κZ.comap Prod.fst ⋯);
  have P_true := (μY.compProd κZ).compProd κM;
  have P_indep :=
    MeasureTheory.Measure.map (fun p => (p.1.1, p.2))
      (μYZZ'.compProd (κM.comap (fun p => (p.1.1, p.2)) ⋯));
  InformationTheory.klDiv P_true P_indep
```

### `DPTheory.Paper16.SpectralModel.priorMeasure` (`def`, L1961)

```lean
def DPTheory.Paper16.SpectralModel.priorMeasure :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → MeasureTheory.Measure (Fin d → ℝ)
:=
fun {d n} M =>
  MeasureTheory.Measure.pi fun j => ProbabilityTheory.gaussianReal 0 (M.tauSq j).toNNReal
```

### `DPTheory.Paper16.SpectralModel.sampleLaw` (`def`, L1970)

```lean
def DPTheory.Paper16.SpectralModel.sampleLaw :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → (Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ)
:=
fun {d n} M θ =>
  MeasureTheory.Measure.pi fun j => ProbabilityTheory.gaussianReal (θ j) (M.lam j)⁻¹.toNNReal
```

### `DPTheory.Paper16.SpectralModel.sampleKernel` (`def`, L2021)

```lean
def DPTheory.Paper16.SpectralModel.sampleKernel :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → ProbabilityTheory.Kernel (Fin d → ℝ) (Fin d → ℝ)
:=
fun {d n} M => { toFun := M.sampleLaw, measurable' := ⋯ }
```

### `DPTheory.Paper16.SpectralModel.datasetLaw` (`def`, L2030)

```lean
def DPTheory.Paper16.SpectralModel.datasetLaw :
{d n : ℕ} →
  DPTheory.Paper16.SpectralModel d n → (Fin d → ℝ) → MeasureTheory.Measure (Fin n → Fin d → ℝ)
:=
fun {d n} M θ => MeasureTheory.Measure.pi fun x => M.sampleLaw θ
```

### `DPTheory.Paper16.SpectralModel.datasetKernel` (`def`, L2047)

```lean
def DPTheory.Paper16.SpectralModel.datasetKernel :
{d n : ℕ} →
  DPTheory.Paper16.SpectralModel d n → ProbabilityTheory.Kernel (Fin d → ℝ) (Fin n → Fin d → ℝ)
:=
fun {d n} M => { toFun := M.datasetLaw, measurable' := ⋯ }
```

### `DPTheory.Paper16.SpectralModel.priorDatasetLaw` (`def`, L2056)

```lean
def DPTheory.Paper16.SpectralModel.priorDatasetLaw :
{d n : ℕ} →
  DPTheory.Paper16.SpectralModel d n → MeasureTheory.Measure ((Fin d → ℝ) × (Fin n → Fin d → ℝ))
:=
fun {d n} M => M.priorMeasure.compProd M.datasetKernel
```

### `DPTheory.Paper16.SpectralModel.jointLaw` (`def`, L2065)

```lean
def DPTheory.Paper16.SpectralModel.jointLaw :
{d n : ℕ} →
  DPTheory.Paper16.SpectralModel d n →
    {𝓜 : Type u_1} →
      [inst : MeasurableSpace 𝓜] →
        ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) 𝓜 →
          MeasureTheory.Measure (((Fin d → ℝ) × (Fin n → Fin d → ℝ)) × 𝓜)
:=
fun {d n} M {𝓜} [MeasurableSpace 𝓜] K => M.priorDatasetLaw.compProd (K.comap Prod.snd ⋯)
```

### `DPTheory.Paper16.SpectralModel.estimatorCoordRisk` (`def`, L2078)

```lean
def DPTheory.Paper16.SpectralModel.estimatorCoordRisk :
{d n : ℕ} →
  DPTheory.Paper16.SpectralModel d n →
    {𝓜 : Type u_1} →
      [inst : MeasurableSpace 𝓜] →
        ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) 𝓜 → (𝓜 → Fin d → ℝ) → Fin d → ℝ
:=
fun {d n} M {𝓜} [MeasurableSpace 𝓜] K θhat j =>
  ∫ (ω : ((Fin d → ℝ) × (Fin n → Fin d → ℝ)) × 𝓜), (θhat ω.2 j - ω.1.1 j) ^ 2 ∂M.jointLaw K
```

### `DPTheory.Paper16.SpectralModel.estimatorWeightedRisk` (`def`, L2087)

```lean
def DPTheory.Paper16.SpectralModel.estimatorWeightedRisk :
{d n : ℕ} →
  DPTheory.Paper16.SpectralModel d n →
    {𝓜 : Type u_1} →
      [inst : MeasurableSpace 𝓜] →
        ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) 𝓜 → (𝓜 → Fin d → ℝ) → ℝ
:=
fun {d n} M {𝓜} [MeasurableSpace 𝓜] K θhat => ∑ j, M.w j * M.estimatorCoordRisk K θhat j
```

### `DPTheory.Paper16.insertAt` (`def`, L2094)

```lean
def DPTheory.Paper16.insertAt :
{d n : ℕ} → (i : Fin n) → ({ k // k ≠ i } → Fin d → ℝ) → (Fin d → ℝ) → Fin n → Fin d → ℝ
:=
fun {d n} i D_minus x k => if h : k = i then x else D_minus ⟨k, h⟩
```

### `DPTheory.Paper16.SpectralModel.condLOOCMI` (`def`, L2120)

```lean
def DPTheory.Paper16.SpectralModel.condLOOCMI :
{d n : ℕ} →
  DPTheory.Paper16.SpectralModel d n →
    {𝓜 : Type u_1} →
      [inst : MeasurableSpace 𝓜] → ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) 𝓜 → Fin n → ENNReal
:=
fun {d n} M {𝓜} [MeasurableSpace 𝓜] K i =>
  have μY :=
    M.priorMeasure.compProd
      { toFun := fun θ => MeasureTheory.Measure.pi fun x => M.sampleLaw θ, measurable' := ⋯ };
  have κZ := M.sampleKernel.comap Prod.fst ⋯;
  have κM := K.comap (fun p => DPTheory.Paper16.insertAt i p.1.2 p.2) ⋯;
  DPTheory.Paper16.condMI μY κZ κM
```

### `DPTheory.Paper16.SpectralModel.InAvgCondCMI` (`def`, L2137)

```lean
def DPTheory.Paper16.SpectralModel.InAvgCondCMI :
{d n : ℕ} →
  DPTheory.Paper16.SpectralModel d n →
    {𝓜 : Type u_1} →
      [inst : MeasurableSpace 𝓜] → ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) 𝓜 → ℝ → Prop
:=
fun {d n} M {𝓜} [MeasurableSpace 𝓜] K ρ => ∑ i, M.condLOOCMI K i ≤ ENNReal.ofReal (↑n * ρ)
```

### `DPTheory.Paper16.SpectralModel.AdmissibleCondCMI` (`def`, L2148)

```lean
def DPTheory.Paper16.SpectralModel.AdmissibleCondCMI :
{d n : ℕ} →
  DPTheory.Paper16.SpectralModel d n →
    {𝓜 : Type u_1} →
      [inst : MeasurableSpace 𝓜] →
        ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) 𝓜 → (𝓜 → Fin d → ℝ) → ℝ → Prop
:=
fun {d n} M {𝓜} [MeasurableSpace 𝓜] K θhat ρ =>
  0 < ρ ∧
    ProbabilityTheory.IsMarkovKernel K ∧
      M.InAvgCondCMI K ρ ∧ ∀ (j : Fin d), MeasureTheory.MemLp (fun ω => θhat ω.2 j) 2 (M.jointLaw K)
```

### `DPTheory.Paper16.insertBlock` (`def`, L2159)

```lean
def DPTheory.Paper16.insertBlock :
{d n : ℕ} →
  (S : Finset (Fin n)) → ({ k // k ∉ S } → Fin d → ℝ) → (↥S → Fin d → ℝ) → Fin n → Fin d → ℝ
:=
fun {d n} S D_compl D_S k => if h : k ∈ S then D_S ⟨k, h⟩ else D_compl ⟨k, h⟩
```

### `DPTheory.Paper16.SpectralModel.groupSubsetCMI` (`def`, L2188)

```lean
def DPTheory.Paper16.SpectralModel.groupSubsetCMI :
{d n : ℕ} →
  DPTheory.Paper16.SpectralModel d n →
    {𝓜 : Type u_1} →
      [inst : MeasurableSpace 𝓜] →
        ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) 𝓜 → Finset (Fin n) → ENNReal
:=
fun {d n} M {𝓜} [MeasurableSpace 𝓜] K S =>
  let P_split :=
    MeasureTheory.Measure.map (fun D => (fun k => D ↑k, fun k => D ↑k))
      (MeasureTheory.Measure.map Prod.snd M.priorDatasetLaw);
  have κM := K.comap (fun p => DPTheory.Paper16.insertBlock S p.1 p.2) ⋯;
  DPTheory.Paper16.condMI P_split.fst P_split.condKernel κM
```

### `DPTheory.Paper16.phiCost` (`def`, L2274)

```lean
def DPTheory.Paper16.phiCost :
ℕ → ℝ → ℝ
:=
fun n a => 1 / 2 * Real.log (1 + a / (↑n * (↑n - a)))
```

### `DPTheory.Paper16.psiFactor` (`def`, L2282)

```lean
def DPTheory.Paper16.psiFactor :
ℕ → ℝ → ℝ
:=
fun n a => ↑n ^ 3 / ((↑n - a) * (↑n ^ 2 - (↑n - 1) * a))
```

### `DPTheory.Paper16.SpectralModel.kktB` (`def`, L2504)

```lean
def DPTheory.Paper16.SpectralModel.kktB :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → Fin d → ℝ
:=
fun {d n} M j => (M.tauSq j)⁻¹
```

### `DPTheory.Paper16.SpectralModel.kktS` (`def`, L2507)

```lean
def DPTheory.Paper16.SpectralModel.kktS :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → Fin d → ℝ
:=
fun {d n} M j => ↑n * ((M.tauSq j)⁻¹ + ↑n * M.lam j)
```

### `DPTheory.Paper16.SpectralModel.kktK` (`def`, L2511)

```lean
def DPTheory.Paper16.SpectralModel.kktK :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → ℝ → Fin d → ℝ
:=
fun {d n} M ν j => M.w j * M.lam j / ν
```

### `DPTheory.Paper16.SpectralModel.optSNR` (`def`, L2532)

```lean
def DPTheory.Paper16.SpectralModel.optSNR :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → ℝ → Fin d → ℝ
:=
fun {d n} M ν j =>
  have B := M.kktB j;
  have S := M.kktS j;
  have K := M.kktK ν j;
  if K ≤ B ^ 2 then 0 else (K - 2 * B * S + √(K * (K + 4 * S * (S - B)))) / (2 * S ^ 2)
```

### `DPTheory.Paper16.SpectralModel.optEffSample` (`def`, L2540)

```lean
def DPTheory.Paper16.SpectralModel.optEffSample :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → ℝ → Fin d → ℝ
:=
fun {d n} M ν j => DPTheory.Paper16.SpectralModel.effFromSNR n (M.optSNR ν j)
```

### `DPTheory.Paper16.SpectralModel.totalCostAt` (`def`, L2544)

```lean
def DPTheory.Paper16.SpectralModel.totalCostAt :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → ℝ → ℝ
:=
fun {d n} M ν => 1 / 2 * ∑ j, Real.log (1 + M.optSNR ν j)
```

### `DPTheory.Paper16.SpectralModel.maxWaterLevel` (`def`, L2778)

```lean
def DPTheory.Paper16.SpectralModel.maxWaterLevel :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → ℝ
:=
fun {d n} M => Finset.univ.sup' ⋯ fun j => M.w j * M.lam j * M.tauSq j ^ 2
```

### `DPTheory.Paper16.SpectralModel.exactWaterLevel` (`def`, L2942)

```lean
def DPTheory.Paper16.SpectralModel.exactWaterLevel :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → (ρ : ℝ) → 0 < ρ → ℝ
:=
fun {d n} M ρ hρ => Classical.choose ⋯
```

### `DPTheory.Paper16.SpectralModel.exactOptAlloc` (`def`, L2952)

```lean
def DPTheory.Paper16.SpectralModel.exactOptAlloc :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → (ρ : ℝ) → 0 < ρ → Fin d → ℝ
:=
fun {d n} M ρ hρ j => M.optEffSample (M.exactWaterLevel ρ hρ) j
```

### `DPTheory.Paper16.SpectralModel.exactFrontier` (`def`, L2956)

```lean
def DPTheory.Paper16.SpectralModel.exactFrontier :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → (ρ : ℝ) → 0 < ρ → ℝ
:=
fun {d n} M ρ hρ => M.weightedRisk (M.exactOptAlloc ρ hρ)
```

### `DPTheory.Paper16.SpectralModel.locCoordRiskAt` (`def`, L3088)

```lean
def DPTheory.Paper16.SpectralModel.locCoordRiskAt :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → ℝ → Fin d → ℝ
:=
fun {d n} M ν j => max (M.postVar n j) (min (M.tauSq j) √(ν / (M.w j * M.lam j)))
```

### `DPTheory.Paper16.SpectralModel.locAllocAt` (`def`, L3093)

```lean
def DPTheory.Paper16.SpectralModel.locAllocAt :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → ℝ → Fin d → ℝ
:=
fun {d n} M ν j => ((M.locCoordRiskAt ν j)⁻¹ - (M.tauSq j)⁻¹) / M.lam j
```

### `DPTheory.Paper16.SpectralModel.locBudgetAt` (`def`, L3126)

```lean
def DPTheory.Paper16.SpectralModel.locBudgetAt :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → ℝ → ℝ
:=
fun {d n} M ν => ∑ j, M.locAllocAt ν j
```

### `DPTheory.Paper16.SpectralModel.locWaterLevel` (`def`, L3201)

```lean
def DPTheory.Paper16.SpectralModel.locWaterLevel :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → (ρ : ℝ) → 0 < ρ → ℝ
:=
fun {d n} M ρ hρ => Classical.choose ⋯
```

### `DPTheory.Paper16.SpectralModel.locOptAlloc` (`def`, L3205)

```lean
def DPTheory.Paper16.SpectralModel.locOptAlloc :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → (ρ : ℝ) → 0 < ρ → Fin d → ℝ
:=
fun {d n} M ρ hρ j => M.locAllocAt (M.locWaterLevel ρ hρ) j
```

### `DPTheory.Paper16.SpectralModel.locFrontier` (`def`, L3209)

```lean
def DPTheory.Paper16.SpectralModel.locFrontier :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → (ρ : ℝ) → 0 < ρ → ℝ
:=
fun {d n} M ρ hρ => M.weightedRisk (M.locOptAlloc ρ hρ)
```

### `DPTheory.Paper16.SpectralModel.unitScalarModel` (`def`, L3419)

```lean
def DPTheory.Paper16.SpectralModel.unitScalarModel :
(n : ℕ) → 1 ≤ n → DPTheory.Paper16.SpectralModel 1 n
:=
fun n hn =>
  { hd := DPTheory.Paper16.SpectralModel.unitScalarModel._proof_1, hn := hn, tauSq := fun x => 1,
    lam := fun x => 1, w := fun x => 1,
    htauSq := DPTheory.Paper16.SpectralModel.unitScalarModel._proof_2,
    hlam := DPTheory.Paper16.SpectralModel.unitScalarModel._proof_2,
    hw := DPTheory.Paper16.SpectralModel.unitScalarModel._proof_2 }
```

### `DPTheory.Paper16.piKernel` (`def`, L3953)

```lean
def DPTheory.Paper16.piKernel :
{W : Type u_1} →
  [inst : MeasurableSpace W] →
    {d : ℕ} →
      {β : Type u_2} →
        [inst_1 : MeasurableSpace β] →
          (η : Fin d → ProbabilityTheory.Kernel W β) →
            [∀ (j : Fin d), ProbabilityTheory.IsMarkovKernel (η j)] →
              ProbabilityTheory.Kernel W (Fin d → β)
:=
fun {W} [MeasurableSpace W] {d} {β} [MeasurableSpace β] η
    [∀ (j : Fin d), ProbabilityTheory.IsMarkovKernel (η j)] =>
  { toFun := fun w => MeasureTheory.Measure.pi fun j => (η j) w, measurable' := ⋯ }
```

### `DPTheory.Paper16.sampleMean` (`def`, L4186)

```lean
def DPTheory.Paper16.sampleMean :
{d n : ℕ} → (Fin n → Fin d → ℝ) → Fin d → ℝ
:=
fun {d n} D j => (↑n)⁻¹ * ∑ i, D i j
```

### `DPTheory.Paper16.SpectralModel.fisherNoiseVar` (`def`, L4199)

```lean
def DPTheory.Paper16.SpectralModel.fisherNoiseVar :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → (Fin d → ℝ) → Fin d → ℝ
:=
fun {d n} M a j => if 0 < a j then (↑n - a j) / (↑n * M.lam j * a j) else 0
```

### `DPTheory.Paper16.SpectralModel.fisherGaussianCoordLaw` (`def`, L4213)

```lean
def DPTheory.Paper16.SpectralModel.fisherGaussianCoordLaw :
{d n : ℕ} →
  DPTheory.Paper16.SpectralModel d n →
    (Fin d → ℝ) → Fin d → (Fin n → Fin d → ℝ) → MeasureTheory.Measure ℝ
:=
fun {d n} M a j D =>
  if 0 < a j then
    ProbabilityTheory.gaussianReal (DPTheory.Paper16.sampleMean D j) (M.fisherNoiseVar a j).toNNReal
  else ProbabilityTheory.gaussianReal 0 0
```

### `DPTheory.Paper16.SpectralModel.fisherGaussianLaw` (`def`, L4235)

```lean
def DPTheory.Paper16.SpectralModel.fisherGaussianLaw :
{d n : ℕ} →
  DPTheory.Paper16.SpectralModel d n →
    (Fin d → ℝ) → (Fin n → Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ)
:=
fun {d n} M a D => MeasureTheory.Measure.pi fun j => M.fisherGaussianCoordLaw a j D
```

### `DPTheory.Paper16.SpectralModel.fisherGaussianKernel` (`def`, L4245)

```lean
def DPTheory.Paper16.SpectralModel.fisherGaussianKernel :
{d n : ℕ} →
  DPTheory.Paper16.SpectralModel d n →
    (Fin d → ℝ) → ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) (Fin d → ℝ)
:=
fun {d n} M a => { toFun := M.fisherGaussianLaw a, measurable' := ⋯ }
```

### `DPTheory.Paper16.SpectralModel.fisherBayesEstimator` (`def`, L4257)

```lean
def DPTheory.Paper16.SpectralModel.fisherBayesEstimator :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → (Fin d → ℝ) → (Fin d → ℝ) → Fin d → ℝ
:=
fun {d n} M a m j => M.lam j * a j / ((M.tauSq j)⁻¹ + M.lam j * a j) * m j
```

### `DPTheory.Paper16.SpectralModel.postMean` (`def`, L5277)

```lean
def DPTheory.Paper16.SpectralModel.postMean :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → (Fin n → Fin d → ℝ) → Fin d → ℝ
:=
fun {d n} M D j => ↑n * M.lam j * M.postVar n j * DPTheory.Paper16.sampleMean D j
```

### `DPTheory.Paper16.SpectralModel.fullPostKernel` (`def`, L5293)

```lean
def DPTheory.Paper16.SpectralModel.fullPostKernel :
{d n : ℕ} →
  DPTheory.Paper16.SpectralModel d n → ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) (Fin d → ℝ)
:=
fun {d n} M =>
  {
    toFun := fun D =>
      MeasureTheory.Measure.pi fun k =>
        ProbabilityTheory.gaussianReal (M.postMean D k) (M.postVar n k).toNNReal,
    measurable' := ⋯ }
```

### `DPTheory.Paper16.SpectralModel.bayesEstimator` (`def`, L5755)

```lean
def DPTheory.Paper16.SpectralModel.bayesEstimator :
{d n : ℕ} →
  DPTheory.Paper16.SpectralModel d n →
    {𝓜 : Type u_1} →
      [inst : MeasurableSpace 𝓜] →
        (K : ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) 𝓜) →
          [ProbabilityTheory.IsMarkovKernel K] → 𝓜 → Fin d → ℝ
:=
fun {d n} M {𝓜} [MeasurableSpace 𝓜] K [ProbabilityTheory.IsMarkovKernel K] m j =>
  ∫ (p : (Fin d → ℝ) × (Fin n → Fin d → ℝ)),
    p.1 j ∂(MeasureTheory.Measure.map Prod.swap (M.jointLaw K)).condKernel m
```

### `DPTheory.Paper16.SpectralModel.groupCost` (`def`, L7389)

```lean
def DPTheory.Paper16.SpectralModel.groupCost :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → ℕ → Fin d → ℝ → ℝ
:=
fun {d n} M b j a =>
  1 / 2 * Real.log (1 + ↑b * (1 + ↑b * M.lam j * M.postVar (n - b) j) * a / (↑n * (↑n - a)))
```

### `DPTheory.Paper16.SpectralModel.groupFrontierCost` (`def`, L7399)

```lean
def DPTheory.Paper16.SpectralModel.groupFrontierCost :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → ℕ → (Fin d → ℝ) → ℝ
:=
fun {d n} M b a => ∑ j, M.groupCost b j (a j)
```

### `DPTheory.Paper16.SpectralModel.avgGroupCMI` (`def`, L7403)

```lean
def DPTheory.Paper16.SpectralModel.avgGroupCMI :
{d n : ℕ} →
  DPTheory.Paper16.SpectralModel d n →
    {𝓜 : Type u_1} →
      [inst : MeasurableSpace 𝓜] → ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) 𝓜 → ℕ → ENNReal
:=
fun {d n} M {𝓜} [MeasurableSpace 𝓜] K b =>
  (↑(n.choose b))⁻¹ * ∑ S ∈ Finset.powersetCard b Finset.univ, M.groupSubsetCMI K S
```

### `DPTheory.Paper16.SpectralModel.subsetPostMean` (`def`, L7409)

```lean
def DPTheory.Paper16.SpectralModel.subsetPostMean :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → Finset (Fin n) → (Fin n → Fin d → ℝ) → Fin d → ℝ
:=
fun {d n} M S D j => M.lam j * M.postVar (n - S.card) j * ∑ i ∈ Sᶜ, D i j
```

### `DPTheory.Paper16.SpectralModel.blockInnovation` (`def`, L7414)

```lean
def DPTheory.Paper16.SpectralModel.blockInnovation :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → Finset (Fin n) → (Fin n → Fin d → ℝ) → Fin d → ℝ
:=
fun {d n} M S D j => ∑ i ∈ S, D i j - ↑S.card * M.subsetPostMean S D j
```

### `DPTheory.Paper16.SpectralModel.blockInnovVar` (`def`, L7419)

```lean
def DPTheory.Paper16.SpectralModel.blockInnovVar :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → ℕ → Fin d → ℝ
:=
fun {d n} M b j => ↑b * (1 + ↑b * M.lam j * M.postVar (n - b) j) / M.lam j
```

### `DPTheory.Paper16.SpectralModel.coordCondBlockKernel` (`def`, L7506)

```lean
def DPTheory.Paper16.SpectralModel.coordCondBlockKernel :
{d n : ℕ} →
  DPTheory.Paper16.SpectralModel d n →
    (S : Finset (Fin n)) → Fin d → ProbabilityTheory.Kernel ({ k // k ∉ S } → Fin d → ℝ) (↥S → ℝ)
:=
fun {d n} M S j =>
  have κPost :=
    {
      toFun := fun Dm =>
        ProbabilityTheory.gaussianReal (M.lam j * M.postVar (n - S.card) j * ∑ k, Dm k j)
          (M.postVar (n - S.card) j).toNNReal,
      measurable' := ⋯ };
  have κBlock :=
    {
      toFun := fun t =>
        MeasureTheory.Measure.pi fun x => ProbabilityTheory.gaussianReal t (M.lam j)⁻¹.toNNReal,
      measurable' := ⋯ };
  (κPost.compProd (κBlock.comap Prod.snd ⋯)).map Prod.snd
```

### `DPTheory.Paper16.SpectralModel.normalizedGroupBound` (`def`, L10395)

```lean
def DPTheory.Paper16.SpectralModel.normalizedGroupBound :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → (Fin d → ℝ) → ℝ → ℝ
:=
fun {d n} M a b =>
  1 / (2 * b ^ 2) *
    ∑ j,
      Real.log
        ((1 + b * (DPTheory.Paper16.SpectralModel.looSNR n (a j) - M.lam j * M.postVar n j)) /
          (1 - b * (M.lam j * M.postVar n j)))
```

### `DPTheory.Paper16.SpectralModel.prop2RateFn` (`def`, L11113)

```lean
def DPTheory.Paper16.SpectralModel.prop2RateFn :
ℝ → ℝ
:=
fun h => -(1 / 2) * Real.log (1 - h) + h ^ 4 / 32
```

### `DPTheory.Paper16.SpectralModel.prop2HMax` (`def`, L11165)

```lean
def DPTheory.Paper16.SpectralModel.prop2HMax :
ℝ → ℝ
:=
fun ρ => if hρ : 0 < ρ then Classical.choose ⋯ else 0
```

### `DPTheory.Paper16.gibbsPMF` (`def`, L12230)

```lean
def DPTheory.Paper16.gibbsPMF :
{n : ℕ} →
  {𝒳 : Type u_1} →
    {𝓤 : Type u_2} → [Fintype 𝓤] → [Nonempty 𝓤] → (𝒳 → 𝓤 → ℝ) → ℝ → (Fin n → 𝒳) → PMF 𝓤
:=
fun {n} {𝒳} {𝓤} [Fintype 𝓤] [Nonempty 𝓤] s η D =>
  DPTheory.boltzmannPMF (η / ↑n) (fun D u => ∑ i, s (D i) u) D
```

### `DPTheory.Paper16.stdNormalPDF` (`def`, L12460)

```lean
def DPTheory.Paper16.stdNormalPDF :
ℝ → ℝ
:=
fun z => (√(2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2)
```

### `DPTheory.Paper16.stdNormalCDF` (`def`, L12464)

```lean
def DPTheory.Paper16.stdNormalCDF :
ℝ → ℝ
:=
fun z => ((ProbabilityTheory.gaussianReal 0 1) (Set.Iic z)).toReal
```

### `DPTheory.Paper16.boxProj` (`def`, L12468)

```lean
def DPTheory.Paper16.boxProj :
ℝ → ℝ → ℝ → ℝ
:=
fun a b x => max a (min b x)
```

### `DPTheory.Paper16.clipBall` (`def`, L12471)

```lean
def DPTheory.Paper16.clipBall :
{m : ℕ} → ℝ → (Fin m → ℝ) → Fin m → ℝ
:=
fun {m} C z =>
  have r := √(∑ j, z j ^ 2);
  if r ≤ C then z else fun j => C / r * z j
```

### `DPTheory.Paper16.gaussianVecKernel` (`def`, L12690)

```lean
def DPTheory.Paper16.gaussianVecKernel :
{α : Type u_1} →
  {k : ℕ} →
    [inst : MeasurableSpace α] →
      (q : α → Fin k → ℝ) →
        (Fin k → NNReal) →
          (∀ (j : Fin k), Measurable fun x => q x j) → ProbabilityTheory.Kernel α (Fin k → ℝ)
:=
fun {α} {k} [MeasurableSpace α] q v hq =>
  { toFun := DPTheory.Paper16.gaussianVecMech q v, measurable' := ⋯ }
```

### `DPTheory.Paper16.SpectralModel.idealEffSize` (`def`, L13345)

```lean
def DPTheory.Paper16.SpectralModel.idealEffSize :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → (Fin d → ℝ) → Fin d → ℝ
:=
fun {d n} _M u j => ↑n * u j / (↑n + u j)
```

### `DPTheory.Paper16.SpectralModel.shrinkageWeight` (`def`, L13349)

```lean
def DPTheory.Paper16.SpectralModel.shrinkageWeight :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → (Fin d → ℝ) → Fin d → ℝ
:=
fun {d n} M u j =>
  have aid := M.idealEffSize u j;
  M.lam j * aid / ((M.tauSq j)⁻¹ + M.lam j * aid)
```

### `DPTheory.Paper16.SpectralModel.precondVec` (`def`, L13354)

```lean
def DPTheory.Paper16.SpectralModel.precondVec :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → Fin d → ℝ
:=
fun {d n} M u θ₀ x j => if 0 < u j then √(M.lam j * u j) * (x j - θ₀ j) else 0
```

### `DPTheory.Paper16.SpectralModel.stage2Query` (`def`, L13358)

```lean
def DPTheory.Paper16.SpectralModel.stage2Query :
{d n : ℕ} →
  DPTheory.Paper16.SpectralModel d n →
    (Fin d → ℝ) → (Fin d → ℝ) → ℝ → (Fin n → Fin d → ℝ) → Fin d → ℝ
:=
fun {d n} M u θ₀ C D j => (↑n)⁻¹ * ∑ i, DPTheory.Paper16.clipBall C (M.precondVec u θ₀ (D i)) j
```

### `DPTheory.Paper16.SpectralModel.stage2RawMech` (`def`, L13363)

```lean
def DPTheory.Paper16.SpectralModel.stage2RawMech :
{d n : ℕ} →
  DPTheory.Paper16.SpectralModel d n →
    (Fin d → ℝ) → (Fin d → ℝ) → ℝ → (Fin n → Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ)
:=
fun {d n} M u θ₀ C D => DPTheory.Paper16.gaussianVecMech (M.stage2Query u θ₀ C) (fun x => 1) D
```

### `DPTheory.Paper16.SpectralModel.stage2Postprocess` (`def`, L13368)

```lean
def DPTheory.Paper16.SpectralModel.stage2Postprocess :
{d n : ℕ} →
  DPTheory.Paper16.SpectralModel d n → (Fin d → ℝ) → (Fin d → ℝ) → ℝ → (Fin d → ℝ) → Fin d → ℝ
:=
fun {d n} M u θ₀ B z j =>
  if 0 < u j then
    DPTheory.Paper16.boxProj (-(B * √(M.tauSq j))) (B * √(M.tauSq j))
      (M.shrinkageWeight u j * (θ₀ j + (√(M.lam j * u j))⁻¹ * z j))
  else 0
```

### `DPTheory.Paper16.SpectralModel.wellClipFactor` (`def`, L14223)

```lean
def DPTheory.Paper16.SpectralModel.wellClipFactor :
ℕ → ℝ → ℝ
:=
fun n β₀ => (2 + 2 * √(2 * Real.log (2 * ↑n / β₀))) ^ 2
```

### `DPTheory.Paper16.SpectralModel.wellEffBudget` (`def`, L14237)

```lean
def DPTheory.Paper16.SpectralModel.wellEffBudget :
ℕ → ℝ → ℝ → ℝ
:=
fun n ρ β₀ => ρ / (4 * DPTheory.Paper16.SpectralModel.wellClipFactor n β₀)
```

### `DPTheory.Paper16.SpectralModel.stage2RawKernel` (`def`, L14246)

```lean
def DPTheory.Paper16.SpectralModel.stage2RawKernel :
{d n : ℕ} →
  DPTheory.Paper16.SpectralModel d n →
    (Fin d → ℝ) → (Fin d → ℝ) → ℝ → ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) (Fin d → ℝ)
:=
fun {d n} M u θ₀ C => { toFun := M.stage2RawMech u θ₀ C, measurable' := ⋯ }
```

### `DPTheory.Paper16.SpectralModel.stage2AdaptiveRawKernel` (`def`, L14275)

```lean
def DPTheory.Paper16.SpectralModel.stage2AdaptiveRawKernel :
{d n : ℕ} →
  DPTheory.Paper16.SpectralModel d n →
    {Ω : Type u_1} →
      [inst : MeasurableSpace Ω] →
        (Fin d → ℝ) →
          (θ₀_fn : Ω → Fin d → ℝ) →
            Measurable θ₀_fn → ℝ → ProbabilityTheory.Kernel ((Fin n → Fin d → ℝ) × Ω) (Fin d → ℝ)
:=
fun {d n} M {Ω} [MeasurableSpace Ω] u θ₀_fn hθ₀_m C =>
  DPTheory.Paper16.gaussianVecKernel (fun p => M.stage2Query u (θ₀_fn p.2) C p.1) (fun x => 1) ⋯
```

### `DPTheory.Paper16.SpectralModel.wellLocalizedKernel` (`def`, L14287)

```lean
def DPTheory.Paper16.SpectralModel.wellLocalizedKernel :
{d n : ℕ} →
  DPTheory.Paper16.SpectralModel d n →
    {ρ β₀ : ℝ} →
      0 < ρ → 0 < β₀ → β₀ < 1 → ℝ → ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) (Fin d → ℝ)
:=
fun {d n} M {ρ β₀} hρ hβ₀ hβ₁ B =>
  have u := M.locOptAlloc (DPTheory.Paper16.SpectralModel.wellEffBudget n ρ β₀) ⋯;
  have C := ↑n * √(ρ / 2);
  (M.stage2RawKernel u 0 C).map (M.stage2Postprocess u 0 B)
```

### `DPTheory.Paper16.SpectralModel.wellLocalizedAllocKernel` (`def`, L14548)

```lean
def DPTheory.Paper16.SpectralModel.wellLocalizedAllocKernel :
{d n : ℕ} →
  DPTheory.Paper16.SpectralModel d n →
    (Fin d → ℝ) → ℝ → ℝ → ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) (Fin d → ℝ)
:=
fun {d n} M u ρ B =>
  have C := ↑n * √(ρ / 2);
  (M.stage2RawKernel u 0 C).map (M.stage2Postprocess u 0 B)
```

### `DPTheory.Paper16.SpectralModel.wideAllSet` (`def`, L14767)

```lean
def DPTheory.Paper16.SpectralModel.wideAllSet :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → Finset (Fin d)
:=
fun {d n} M => {j | (M.lam j)⁻¹ < M.tauSq j}
```

### `DPTheory.Paper16.SpectralModel.KWide` (`def`, L14771)

```lean
def DPTheory.Paper16.SpectralModel.KWide :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → ℕ
:=
fun {d n} M => max 1 M.wideAllSet.card
```

### `DPTheory.Paper16.SpectralModel.twoStageClipFactor` (`def`, L14775)

```lean
def DPTheory.Paper16.SpectralModel.twoStageClipFactor :
ℕ → ℝ → ℝ
:=
fun n β₀ => (4 + 2 * √(2 * Real.log (2 * ↑n / β₀))) ^ 2
```

### `DPTheory.Paper16.SpectralModel.twoStageEffBudget` (`def`, L14789)

```lean
def DPTheory.Paper16.SpectralModel.twoStageEffBudget :
ℕ → ℝ → ℝ → ℝ
:=
fun n ρ β₀ => ρ / (8 * DPTheory.Paper16.SpectralModel.twoStageClipFactor n β₀)
```

### `DPTheory.Paper16.SpectralModel.wideActiveSet` (`def`, L14798)

```lean
def DPTheory.Paper16.SpectralModel.wideActiveSet :
{d n : ℕ} →
  DPTheory.Paper16.SpectralModel d n → {ρ β₀ : ℝ} → 0 < ρ → 0 < β₀ → β₀ < 1 → Finset (Fin d)
:=
fun {d n} M {ρ β₀} hρ hβ₀ hβ₁ =>
  have u := M.locOptAlloc (DPTheory.Paper16.SpectralModel.twoStageEffBudget n ρ β₀) ⋯;
  {j | 0 < u j ∧ (M.lam j)⁻¹ < M.tauSq j}
```

### `DPTheory.Paper16.SpectralModel.wideHalfBins` (`def`, L14804)

```lean
def DPTheory.Paper16.SpectralModel.wideHalfBins :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → ℝ → Fin d → ℕ
:=
fun {d n} M B j => max 2 ⌈B * √(M.tauSq j * M.lam j)⌉₊
```

### `DPTheory.Paper16.SpectralModel.totalHistBins` (`def`, L14808)

```lean
def DPTheory.Paper16.SpectralModel.totalHistBins :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → {ρ β₀ : ℝ} → 0 < ρ → 0 < β₀ → β₀ < 1 → ℝ → ℕ
:=
fun {d n} M {ρ β₀} hρ hβ₀ hβ₁ B => ∑ j ∈ M.wideActiveSet hρ hβ₀ hβ₁, 2 * M.wideHalfBins B j
```

### `DPTheory.Paper16.SpectralModel.binLeft` (`def`, L14813)

```lean
def DPTheory.Paper16.SpectralModel.binLeft :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → ℝ → Fin d → ℕ → ℝ
:=
fun {d n} M B j m => (↑m - ↑(M.wideHalfBins B j)) * (√(M.lam j))⁻¹
```

### `DPTheory.Paper16.SpectralModel.binCenter` (`def`, L14818)

```lean
def DPTheory.Paper16.SpectralModel.binCenter :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → ℝ → Fin d → ℕ → ℝ
:=
fun {d n} M B j m => (↑m - ↑(M.wideHalfBins B j) + 1 / 2) * (√(M.lam j))⁻¹
```

### `DPTheory.Paper16.SpectralModel.binInterval` (`def`, L14822)

```lean
def DPTheory.Paper16.SpectralModel.binInterval :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → ℝ → Fin d → ℕ → Set ℝ
:=
fun {d n} M B j m => Set.Ico (M.binLeft B j m) (M.binLeft B j m + (√(M.lam j))⁻¹)
```

### `DPTheory.Paper16.SpectralModel.histBinEquiv` (`def`, L14826)

```lean
def DPTheory.Paper16.SpectralModel.histBinEquiv :
{d n : ℕ} →
  (M : DPTheory.Paper16.SpectralModel d n) →
    {ρ β₀ : ℝ} →
      (hρ : 0 < ρ) →
        (hβ₀ : 0 < β₀) →
          (hβ₁ : β₀ < 1) →
            (B : ℝ) →
              (j : ↥(M.wideActiveSet hρ hβ₀ hβ₁)) × Fin (2 * M.wideHalfBins B ↑j) ≃
                Fin (M.totalHistBins hρ hβ₀ hβ₁ B)
:=
fun {d n} M {ρ β₀} hρ hβ₀ hβ₁ B => Fintype.equivFinOfCardEq ⋯
```

### `DPTheory.Paper16.SpectralModel.stage1HistQuery` (`def`, L14837)

```lean
def DPTheory.Paper16.SpectralModel.stage1HistQuery :
{d n : ℕ} →
  (M : DPTheory.Paper16.SpectralModel d n) →
    {ρ β₀ : ℝ} →
      (hρ : 0 < ρ) →
        (hβ₀ : 0 < β₀) →
          (hβ₁ : β₀ < 1) → (B : ℝ) → (Fin n → Fin d → ℝ) → Fin (M.totalHistBins hρ hβ₀ hβ₁ B) → ℝ
:=
fun {d n} M {ρ β₀} hρ hβ₀ hβ₁ B D idx =>
  have jm := (M.histBinEquiv hρ hβ₀ hβ₁ B).symm idx;
  ∑ i, if D i ↑jm.fst ∈ M.binInterval B ↑jm.fst ↑jm.snd then 1 else 0
```

### `DPTheory.Paper16.SpectralModel.stage1Decode` (`def`, L14942)

```lean
def DPTheory.Paper16.SpectralModel.stage1Decode :
{d n : ℕ} →
  (M : DPTheory.Paper16.SpectralModel d n) →
    {ρ β₀ : ℝ} →
      (hρ : 0 < ρ) →
        (hβ₀ : 0 < β₀) →
          (hβ₁ : β₀ < 1) → (B : ℝ) → (Fin (M.totalHistBins hρ hβ₀ hβ₁ B) → ℝ) → Fin d → ℝ
:=
fun {d n} M {ρ β₀} hρ hβ₀ hβ₁ B h j =>
  if hj : j ∈ M.wideActiveSet hρ hβ₀ hβ₁ then
    have hpos := ⋯;
    have score := fun m => h ((M.histBinEquiv hρ hβ₀ hβ₁ B) ⟨⟨j, hj⟩, m⟩);
    have best :=
      List.foldl (fun acc m => if score acc < score m then m else acc) ⟨0, hpos⟩
        (List.finRange (2 * M.wideHalfBins B j));
    M.binCenter B j ↑best
  else 0
```

### `DPTheory.Paper16.SpectralModel.stage1RawKernel` (`def`, L15032)

```lean
def DPTheory.Paper16.SpectralModel.stage1RawKernel :
{d n : ℕ} →
  (M : DPTheory.Paper16.SpectralModel d n) →
    {ρ β₀ : ℝ} →
      (hρ : 0 < ρ) →
        (hβ₀ : 0 < β₀) →
          (hβ₁ : β₀ < 1) →
            (B : ℝ) →
              NNReal →
                ProbabilityTheory.Kernel (Fin n → Fin d → ℝ)
                  (Fin (M.totalHistBins hρ hβ₀ hβ₁ B) → ℝ)
:=
fun {d n} M {ρ β₀} hρ hβ₀ hβ₁ B v1 =>
  { toFun := DPTheory.Paper16.gaussianVecMech (M.stage1HistQuery hρ hβ₀ hβ₁ B) fun x => v1,
    measurable' := ⋯ }
```

### `DPTheory.Paper16.SpectralModel.twoStageKernel` (`def`, L15048)

```lean
def DPTheory.Paper16.SpectralModel.twoStageKernel :
{d n : ℕ} →
  DPTheory.Paper16.SpectralModel d n →
    {ρ β₀ : ℝ} →
      0 < ρ → 0 < β₀ → β₀ < 1 → ℝ → ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) (Fin d → ℝ)
:=
fun {d n} M {ρ β₀} hρ hβ₀ hβ₁ B =>
  have hρ_eff := ⋯;
  have u := M.locOptAlloc (DPTheory.Paper16.SpectralModel.twoStageEffBudget n ρ β₀) hρ_eff;
  if _hk : (M.wideActiveSet hρ hβ₀ hβ₁).card = 0 then
    (M.stage2RawKernel u 0 (↑n * √(ρ / 2))).map (M.stage2Postprocess u 0 B)
  else
    have v1 := (2 * ↑(M.wideActiveSet hρ hβ₀ hβ₁).card / ρ).toNNReal;
    have κS1 := M.stage1RawKernel hρ hβ₀ hβ₁ B v1;
    have κS2 := M.stage2AdaptiveRawKernel u (M.stage1Decode hρ hβ₀ hβ₁ B) ⋯ (↑n * √ρ / 2);
    have post := fun q => M.stage2Postprocess u (M.stage1Decode hρ hβ₀ hβ₁ B q.1) B q.2;
    (κS1.compProd κS2).map post
```

### `DPTheory.Paper16.harmonicMean` (`def`, L16374)

```lean
def DPTheory.Paper16.harmonicMean :
{d : ℕ} → (Fin d → ℝ) → ℝ
:=
fun {d} lam => ((↑d)⁻¹ * ∑ j, (lam j)⁻¹)⁻¹
```

### `DPTheory.Paper16.SpectralModel.sphericalGaussianKernel` (`def`, L16391)

```lean
def DPTheory.Paper16.SpectralModel.sphericalGaussianKernel :
{d n : ℕ} →
  DPTheory.Paper16.SpectralModel d n → ℝ → ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) (Fin d → ℝ)
:=
fun {d n} _M ηSq =>
  DPTheory.Paper16.gaussianVecKernel DPTheory.Paper16.sampleMean (fun x => ηSq.toNNReal) ⋯
```

### `DPTheory.Paper16.SpectralModel.orthogMeasEquiv` (`def`, L16683)

```lean
def DPTheory.Paper16.SpectralModel.orthogMeasEquiv :
{d : ℕ} → (U : Matrix (Fin d) (Fin d) ℝ) → U.transpose * U = 1 → (Fin d → ℝ) ≃ᵐ (Fin d → ℝ)
:=
fun {d} U hU =>
  { toFun := U.mulVec, invFun := U.transpose.mulVec, left_inv := ⋯, right_inv := ⋯,
    measurable_toFun := ⋯, measurable_invFun := ⋯ }
```

### `DPTheory.Paper16.SpectralModel.rotatedCondLOOCMI` (`def`, L16816)

```lean
def DPTheory.Paper16.SpectralModel.rotatedCondLOOCMI :
{d n : ℕ} →
  DPTheory.Paper16.SpectralModel d n →
    (U : Matrix (Fin d) (Fin d) ℝ) →
      U.transpose * U = 1 →
        {𝓜 : Type u_1} →
          [inst : MeasurableSpace 𝓜] →
            ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) 𝓜 → Fin n → ENNReal
:=
fun {d n} M U hU {𝓜} [MeasurableSpace 𝓜] K i =>
  let eU := DPTheory.Paper16.SpectralModel.orthogMeasEquiv U hU;
  let eDminus := MeasurableEquiv.piCongrRight fun x => eU;
  have μY_base :=
    M.priorMeasure.compProd
      { toFun := fun θ => MeasureTheory.Measure.pi fun x => M.sampleLaw θ, measurable' := ⋯ };
  have μY_rot := MeasureTheory.Measure.map (⇑(eU.prodCongr eDminus)) μY_base;
  have κZ_rot := ((M.sampleKernel.comap Prod.fst ⋯).comap ⇑(eU.prodCongr eDminus).symm ⋯).map ⇑eU;
  have κM_rot := K.comap (fun p => DPTheory.Paper16.insertAt i p.1.2 p.2) ⋯;
  DPTheory.Paper16.condMI μY_rot κZ_rot κM_rot
```

### `DPTheory.Paper16.SpectralModel.RotatedInAvgCondCMI` (`def`, L16839)

```lean
def DPTheory.Paper16.SpectralModel.RotatedInAvgCondCMI :
{d n : ℕ} →
  DPTheory.Paper16.SpectralModel d n →
    (U : Matrix (Fin d) (Fin d) ℝ) →
      U.transpose * U = 1 →
        {𝓜 : Type u_1} →
          [inst : MeasurableSpace 𝓜] → ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) 𝓜 → ℝ → Prop
:=
fun {d n} M U hU {𝓜} [MeasurableSpace 𝓜] K ρ =>
  ∑ i, M.rotatedCondLOOCMI U hU K i ≤ ENNReal.ofReal (↑n * ρ)
```

### `DPTheory.Paper16.sparsePCAGibbsScore` (`def`, L16927)

```lean
def DPTheory.Paper16.sparsePCAGibbsScore :
{d : ℕ} → {𝒩₀ : Type u_1} → (𝒩₀ → Fin d → ℝ) → ℝ → (Fin d → ℝ) → 𝒩₀ → ℝ
:=
fun {d} {𝒩₀} embed B_tr x u => B_tr⁻¹ * min ((∑ j, embed u j * x j) ^ 2) B_tr
```

### `DPTheory.Paper16.sparsePCAGibbsPMF` (`def`, L16933)

```lean
def DPTheory.Paper16.sparsePCAGibbsPMF :
{d n : ℕ} →
  {𝒩₀ : Type u_1} →
    [Fintype 𝒩₀] → [Nonempty 𝒩₀] → (𝒩₀ → Fin d → ℝ) → ℝ → ℝ → (Fin n → Fin d → ℝ) → PMF 𝒩₀
:=
fun {d n} {𝒩₀} [Fintype 𝒩₀] [Nonempty 𝒩₀] embed B_tr ρ D =>
  DPTheory.Paper16.gibbsPMF (DPTheory.Paper16.sparsePCAGibbsScore embed B_tr) (↑n * √(2 * ρ)) D
```

### `DPTheory.Paper16.sparsePCADiagScore` (`def`, L16961)

```lean
def DPTheory.Paper16.sparsePCADiagScore :
{d : ℕ} → ℝ → (Fin d → ℝ) → Fin d → ℝ
:=
fun {d} B_diag x j => B_diag⁻¹ * min (x j ^ 2) B_diag
```

### `DPTheory.Paper16.SparsePCARemaining` (`abbrev`, L16966)

```lean
abbrev DPTheory.Paper16.SparsePCARemaining :
{d r : ℕ} → (Fin r → Fin d) → Type
:=
fun {d r} S => { j // j ∉ Finset.image S Finset.univ }
```

### `DPTheory.Paper16.sparsePCAPeelStepKernel` (`def`, L16982)

```lean
def DPTheory.Paper16.sparsePCAPeelStepKernel :
{d n₁ r : ℕ} →
  r < d → ℝ → ℝ → ProbabilityTheory.Kernel ((Fin n₁ → Fin d → ℝ) × (Fin r → Fin d)) (Fin d)
:=
fun {d n₁ r} hrd B_diag η_peel =>
  {
    toFun := fun p =>
      MeasureTheory.Measure.map Subtype.val
        (DPTheory.Paper16.gibbsPMF (fun x u => DPTheory.Paper16.sparsePCADiagScore B_diag x ↑u)
            η_peel p.1).toMeasure,
    measurable' := ⋯ }
```

### `DPTheory.Paper16.sparsePCAPeelKernel` (`def`, L17081)

```lean
def DPTheory.Paper16.sparsePCAPeelKernel :
{d n₁ : ℕ} → ℝ → ℝ → (k : ℕ) → k ≤ d → ProbabilityTheory.Kernel (Fin n₁ → Fin d → ℝ) (Fin k → Fin d)
:=
fun {d n₁} B_diag η_peel x x_1 =>
  Nat.brecOn (motive := fun x =>
    x ≤ d → ProbabilityTheory.Kernel (Fin n₁ → Fin d → ℝ) (Fin x → Fin d)) x
    (DPTheory.Paper16.sparsePCAPeelKernel._f B_diag η_peel) x_1
```

### `DPTheory.Paper16.sparsePCACovQuery` (`def`, L17224)

```lean
def DPTheory.Paper16.sparsePCACovQuery :
{d n₂ k : ℕ} → (Fin k → Fin d) → ℝ → (Fin n₂ → Fin d → ℝ) → Fin (k * k) → ℝ
:=
fun {d n₂ k} S R D₂ idx =>
  have ab := finProdFinEquiv.symm idx;
  (↑n₂)⁻¹ *
    ∑ i,
      DPTheory.Paper16.clipBall R (fun a => D₂ i (S a)) ab.1 *
        DPTheory.Paper16.clipBall R (fun a => D₂ i (S a)) ab.2
```

### `DPTheory.Paper16.sparsePCACovKernel` (`def`, L17309)

```lean
def DPTheory.Paper16.sparsePCACovKernel :
{d n₁ n₂ k : ℕ} →
  ℝ →
    NNReal →
      ProbabilityTheory.Kernel ((Fin (n₁ + n₂) → Fin d → ℝ) × (Fin k → Fin d)) (Fin (k * k) → ℝ)
:=
fun {d n₁ n₂ k} R σSq_W =>
  DPTheory.Paper16.gaussianVecKernel
    (fun p => DPTheory.Paper16.sparsePCACovQuery p.2 R fun i => p.1 (Fin.natAdd n₁ i))
    (fun x => σSq_W) ⋯
```

### `DPTheory.Paper16.sparsePCAPolyMech` (`def`, L17321)

```lean
def DPTheory.Paper16.sparsePCAPolyMech :
{d n₁ n₂ k : ℕ} →
  k ≤ d →
    ℝ →
      ℝ →
        ℝ →
          (Fin (n₁ + n₂) → Fin d → ℝ) →
            MeasureTheory.Measure ((Fin k → Fin d) × (Fin k → Fin k → ℝ))
:=
fun {d n₁ n₂ k} hkd B_diag R ρ D =>
  let split1 := fun X i => X (Fin.castAdd n₂ i);
  have η_peel := ↑n₁ * √(ρ / ↑k);
  have σSq_W := ((2 * R ^ 2 / ↑n₂) ^ 2 / ρ).toNNReal;
  have symm := fun v a b => (v (finProdFinEquiv (a, b)) + v (finProdFinEquiv (b, a))) / 2;
  have κS1 := (DPTheory.Paper16.sparsePCAPeelKernel B_diag η_peel k hkd).comap split1 ⋯;
  have κS2 := DPTheory.Paper16.sparsePCACovKernel R σSq_W;
  MeasureTheory.Measure.map (fun q => (q.1, symm q.2)) ((κS1.compProd κS2) D)
```

### `DPTheory.Paper16.SparseRecovery.mistake` (`def`, L17524)

```lean
def DPTheory.Paper16.SparseRecovery.mistake :
{d k : ℕ} → (Fin d → Prop) → (Fin d → Prop) → (Fin k → Fin d) → Prop
:=
fun {d k} H Z S => (∃ j, H j ∧ j ∉ Finset.image S Finset.univ) ∧ ∃ i, Z (S i)
```

### `DPTheory.Paper16.SparseRecovery.unitVec` (`def`, L17568)

```lean
def DPTheory.Paper16.SparseRecovery.unitVec :
{d : ℕ} → (Fin d → ℝ) → Prop
:=
fun {d} v => ∑ i, v i ^ 2 = 1
```

### `DPTheory.Paper16.SparseRecovery.loss` (`def`, L17570)

```lean
def DPTheory.Paper16.SparseRecovery.loss :
{d : ℕ} → (Fin d → ℝ) → (Fin d → ℝ) → ℝ
:=
fun {d} v w => ∑ i, ∑ j, (v i * v j - w i * w j) ^ 2
```

### `DPTheory.Paper16.SparseRecovery.code` (`def`, L17606)

```lean
def DPTheory.Paper16.SparseRecovery.code :
{k : ℕ} → ℝ → (Fin k → Fin k → ℝ) → Fin k → Fin k → ℤ
:=
fun {k} e A i j => ⌊A i j / e⌋
```

### `DPTheory.Paper16.SparseRecovery.fits` (`def`, L17611)

```lean
def DPTheory.Paper16.SparseRecovery.fits :
{d k : ℕ} → ℝ → ℝ → (Fin k → Fin d) → (Fin k → Fin k → ℤ) → (Fin d → ℝ) → Prop
:=
fun {d k} L e S C w =>
  DPTheory.Paper16.SparseRecovery.unitVec w ∧
    (∀ j ∉ Finset.image S Finset.univ, w j ^ 2 ≤ e ^ 2) ∧
      ∃ b ∈ Set.Icc L 1,
        ∀ (i j : Fin k), |(if i = j then 1 else 0) + b * (w (S i) * w (S j)) - ↑(C i j) * e| ≤ 4 * e
```

### `DPTheory.Paper16.SparseRecovery.chooseVec` (`def`, L17616)

```lean
def DPTheory.Paper16.SparseRecovery.chooseVec :
{d k : ℕ} → (Fin d → ℝ) → ℝ → ℝ → (Fin k → Fin d) → (Fin k → Fin k → ℤ) → Fin d → ℝ
:=
fun {d k} z L e S C =>
  if h : ∃ w, DPTheory.Paper16.SparseRecovery.fits L e S C w then h.choose else z
```

### `DPTheory.Paper16.SparseRecovery.decode` (`def`, L17620)

```lean
def DPTheory.Paper16.SparseRecovery.decode :
{d k : ℕ} → (Fin d → ℝ) → ℝ → ℝ → (Fin k → Fin d) × (Fin k → Fin k → ℝ) → Fin d → ℝ
:=
fun {d k} z L e q =>
  DPTheory.Paper16.SparseRecovery.chooseVec z L e q.1 (DPTheory.Paper16.SparseRecovery.code e q.2)
```

### `DPTheory.Paper16.SparseRecovery.avg` (`def`, L17687)

```lean
def DPTheory.Paper16.SparseRecovery.avg :
{n : ℕ} → {X : Type u_1} → (X → ℝ) → (Fin n → X) → ℝ
:=
fun {n} {X} f D => (↑n)⁻¹ * ∑ i, f (D i)
```

### `DPTheory.Paper16.SparseRecovery.target` (`def`, L17769)

```lean
def DPTheory.Paper16.SparseRecovery.target :
{d k : ℕ} → (Fin d → ℝ) → ℝ → (Fin k → Fin d) → Fin k → Fin k → ℝ
:=
fun {d k} v a S i j => (if i = j then 1 else 0) + a * (v (S i) * v (S j))
```

### `DPTheory.Paper16.SparseRecovery.energy` (`def`, L17842)

```lean
def DPTheory.Paper16.SparseRecovery.energy :
{d : ℕ} → (Fin d → ℝ) → ℝ
:=
fun {d} x => ∑ i, x i ^ 2
```

### `DPTheory.Paper16.SparseRecovery.Spiked` (`structure`, L17850)

```lean
structure DPTheory.Paper16.SparseRecovery.Spiked : {d : ℕ} → MeasureTheory.Measure (Fin d → ℝ) → (Fin d → ℝ) → ℝ → Prop where
  .second : ∀ {d : ℕ} {μ : MeasureTheory.Measure (Fin d → ℝ)} {v : Fin d → ℝ} {a : ℝ},
  DPTheory.Paper16.SparseRecovery.Spiked μ v a →
    ∀ (i j : Fin d), ∫ (x : Fin d → ℝ), x i * x j ∂μ = (if i = j then 1 else 0) + a * (v i * v j)
  .fourth_int : ∀ {d : ℕ} {μ : MeasureTheory.Measure (Fin d → ℝ)} {v : Fin d → ℝ} {a : ℝ},
  DPTheory.Paper16.SparseRecovery.Spiked μ v a →
    ∀ (i : Fin d), MeasureTheory.Integrable (fun x => x i ^ 4) μ
  .fourth : ∀ {d : ℕ} {μ : MeasureTheory.Measure (Fin d → ℝ)} {v : Fin d → ℝ} {a : ℝ},
  DPTheory.Paper16.SparseRecovery.Spiked μ v a → ∀ (i : Fin d), ∫ (x : Fin d → ℝ), x i ^ 4 ∂μ ≤ 12
```

### `DPTheory.Paper16.SparseRecovery.axis` (`def`, L18147)

```lean
def DPTheory.Paper16.SparseRecovery.axis :
{d : ℕ} → Fin d → Fin d → ℝ
:=
fun {d} j i => if i = j then 1 else 0
```

### `DPTheory.Paper16.SparseRecovery.axisLaw` (`def`, L18151)

```lean
def DPTheory.Paper16.SparseRecovery.axisLaw :
{d : ℕ} → Fin d → MeasureTheory.Measure (Fin d → ℝ)
:=
fun {d} j =>
  MeasureTheory.Measure.pi fun i =>
    ProbabilityTheory.gaussianReal 0 (1 + DPTheory.Paper16.SparseRecovery.axis j i ^ 2).toNNReal
```

### `DPTheory.Paper16.powerLawModel` (`def`, L18356)

```lean
def DPTheory.Paper16.powerLawModel :
(d n : ℕ) → 1 ≤ d → 1 ≤ n → ℝ → ℝ → DPTheory.Paper16.SpectralModel d n
:=
fun d n hd hn α β =>
  { hd := hd, hn := hn, tauSq := fun j => ↑(↑j + 1) ^ (α - β), lam := fun j => ↑(↑j + 1) ^ (-α),
    w := fun j => ↑(↑j + 1) ^ (-α), htauSq := ⋯, hlam := ⋯, hw := ⋯ }
```

### `DPTheory.Paper16.powerLawZeta` (`def`, L18377)

```lean
def DPTheory.Paper16.powerLawZeta :
ℕ → ℝ → ℝ
:=
fun d β => ∑ j, ↑(↑j + 1) ^ (-β)
```

### `DPTheory.Paper16.SpectralModel.truncIsoAlloc` (`def`, L19590)

```lean
def DPTheory.Paper16.SpectralModel.truncIsoAlloc :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → ℕ → ℝ → Fin d → ℝ
:=
fun {d n} M k ηSq j => if ↑j < k then ↑n / (1 + ↑n * M.lam j * ηSq) else 0
```

### `DPTheory.Paper16.CompiledWitnesses.unitModel1D` (`def`, L20322)

```lean
def DPTheory.Paper16.CompiledWitnesses.unitModel1D :
DPTheory.Paper16.SpectralModel 1 1
:=
{ hd := DPTheory.Paper16.SpectralModel.unitScalarModel._proof_1,
  hn := DPTheory.Paper16.SpectralModel.unitScalarModel._proof_1, tauSq := fun x => 1,
  lam := fun x => 1, w := fun x => 1,
  htauSq := DPTheory.Paper16.SpectralModel.unitScalarModel._proof_2,
  hlam := DPTheory.Paper16.SpectralModel.unitScalarModel._proof_2,
  hw := DPTheory.Paper16.SpectralModel.unitScalarModel._proof_2 }
```

### `DPTheory.Paper16.CompiledWitnesses.anisoModel2D` (`def`, L20333)

```lean
def DPTheory.Paper16.CompiledWitnesses.anisoModel2D :
DPTheory.Paper16.SpectralModel 2 2
:=
{ hd := DPTheory.Paper16.CompiledWitnesses.anisoModel2D._proof_2,
  hn := DPTheory.Paper16.CompiledWitnesses.anisoModel2D._proof_2, tauSq := fun x => 1,
  lam := fun j => if ↑j = 0 then 1 else 4, w := fun x => 1,
  htauSq := DPTheory.Paper16.CompiledWitnesses.anisoModel2D._proof_4, hlam := ⋯,
  hw := DPTheory.Paper16.CompiledWitnesses.anisoModel2D._proof_4 }
```

### `DPTheory.Paper16.CompiledWitnesses.wideModelActive1D` (`def`, L20526)

```lean
def DPTheory.Paper16.CompiledWitnesses.wideModelActive1D :
DPTheory.Paper16.SpectralModel 1 20000
:=
{ hd := DPTheory.Paper16.SpectralModel.unitScalarModel._proof_1,
  hn := DPTheory.Paper16.CompiledWitnesses.wideModelActive1D._proof_1, tauSq := fun x => 4,
  lam := fun x => 1, w := fun x => 1, htauSq := ⋯,
  hlam := DPTheory.Paper16.SpectralModel.unitScalarModel._proof_2,
  hw := DPTheory.Paper16.SpectralModel.unitScalarModel._proof_2 }
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (336)

### `DPTheory.Paper16.SpectralModel.d_pos` (`theorem`, L189)

```lean
theorem DPTheory.Paper16.SpectralModel.d_pos :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n), 0 < d
```

### `DPTheory.Paper16.SpectralModel.n_pos` (`theorem`, L190)

```lean
theorem DPTheory.Paper16.SpectralModel.n_pos :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n), 0 < n
```

### `DPTheory.Paper16.SpectralModel.n_real_pos` (`theorem`, L191)

```lean
theorem DPTheory.Paper16.SpectralModel.n_real_pos :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n), 0 < ↑n
```

### `DPTheory.Paper16.SpectralModel.tau_pos` (`theorem`, L196)

```lean
theorem DPTheory.Paper16.SpectralModel.tau_pos :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (j : Fin d), 0 < M.tau j
```

### `DPTheory.Paper16.SpectralModel.tau_sq` (`theorem`, L198)

```lean
theorem DPTheory.Paper16.SpectralModel.tau_sq :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (j : Fin d), M.tau j ^ 2 = M.tauSq j
```

### `DPTheory.Paper16.SpectralModel.postVar_pos` (`theorem`, L205)

```lean
theorem DPTheory.Paper16.SpectralModel.postVar_pos :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (k : ℕ) (j : Fin d), 0 < M.postVar k j
```

### `DPTheory.Paper16.SpectralModel.postVar_zero` (`theorem`, L211)

```lean
theorem DPTheory.Paper16.SpectralModel.postVar_zero :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (j : Fin d), M.postVar 0 j = M.tauSq j
```

### `DPTheory.Paper16.SpectralModel.postVar_le_tauSq` (`theorem`, L214)

```lean
theorem DPTheory.Paper16.SpectralModel.postVar_le_tauSq :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (k : ℕ) (j : Fin d), M.postVar k j ≤ M.tauSq j
```

### `DPTheory.Paper16.SpectralModel.postVar_lt_tauSq` (`theorem`, L223)

```lean
theorem DPTheory.Paper16.SpectralModel.postVar_lt_tauSq :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {k : ℕ},
  0 < k → ∀ (j : Fin d), M.postVar k j < M.tauSq j
```

### `DPTheory.Paper16.SpectralModel.precision_diff_identity` (`theorem`, L234)

```lean
theorem DPTheory.Paper16.SpectralModel.precision_diff_identity :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {b : ℕ},
  b ≤ n →
    ∀ (j : Fin d), 1 + ↑b * M.lam j * M.postVar (n - b) j = M.postVar (n - b) j / M.postVar n j
```

### `DPTheory.Paper16.SpectralModel.nonDPRisk_pos` (`theorem`, L258)

```lean
theorem DPTheory.Paper16.SpectralModel.nonDPRisk_pos :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n), 0 < M.nonDPRisk
```

### `DPTheory.Paper16.SpectralModel.priorRisk_pos` (`theorem`, L263)

```lean
theorem DPTheory.Paper16.SpectralModel.priorRisk_pos :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n), 0 < M.priorRisk
```

### `DPTheory.Paper16.SpectralModel.effSampleSize_nonneg` (`theorem`, L288)

```lean
theorem DPTheory.Paper16.SpectralModel.effSampleSize_nonneg :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (j : Fin d) {r : ℝ},
  0 < r → 0 ≤ M.effSampleSize j r
```

### `DPTheory.Paper16.SpectralModel.effSampleSize_lt_n` (`theorem`, L297)

```lean
theorem DPTheory.Paper16.SpectralModel.effSampleSize_lt_n :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (j : Fin d) {r : ℝ},
  M.postVar n j < r → M.effSampleSize j r < ↑n
```

### `DPTheory.Paper16.SpectralModel.coordRisk_effSampleSize` (`theorem`, L308)

```lean
theorem DPTheory.Paper16.SpectralModel.coordRisk_effSampleSize :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (j : Fin d) (r : ℝ),
  M.coordRisk j (M.effSampleSize j r) = min r (M.tauSq j)
```

### `DPTheory.Paper16.SpectralModel.effFromSNR_looSNR` (`theorem`, L314)

```lean
theorem DPTheory.Paper16.SpectralModel.effFromSNR_looSNR :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {a : ℝ},
  a < ↑n →
    DPTheory.Paper16.SpectralModel.effFromSNR n (DPTheory.Paper16.SpectralModel.looSNR n a) = a
```

### `DPTheory.Paper16.SpectralModel.looSNR_effFromSNR` (`theorem`, L322)

```lean
theorem DPTheory.Paper16.SpectralModel.looSNR_effFromSNR :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {q : ℝ},
  0 ≤ q →
    DPTheory.Paper16.SpectralModel.looSNR n (DPTheory.Paper16.SpectralModel.effFromSNR n q) = q
```

### `DPTheory.Paper16.SpectralModel.effFromSNR_lt_n` (`theorem`, L330)

```lean
theorem DPTheory.Paper16.SpectralModel.effFromSNR_lt_n :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {q : ℝ},
  0 ≤ q → DPTheory.Paper16.SpectralModel.effFromSNR n q < ↑n
```

### `DPTheory.Paper16.SpectralModel.effFromSNR_nonneg` (`theorem`, L338)

```lean
theorem DPTheory.Paper16.SpectralModel.effFromSNR_nonneg :
∀ {n : ℕ} {q : ℝ}, 0 ≤ q → 0 ≤ DPTheory.Paper16.SpectralModel.effFromSNR n q
```

### `DPTheory.Paper16.lemma1_zcdp_two_step_renyi` (`theorem`, L354)

```lean
theorem DPTheory.Paper16.lemma1_zcdp_two_step_renyi :
∀ {β : Type u_2} [inst : MeasurableSpace β] {P₀ P₁ P₂ : MeasureTheory.Measure β}
  [MeasureTheory.IsProbabilityMeasure P₀] [MeasureTheory.IsProbabilityMeasure P₁]
  [MeasureTheory.IsProbabilityMeasure P₂] {ρ₁ ρ₂ : ℝ},
  0 ≤ ρ₁ →
    0 ≤ ρ₂ →
      (∀ (a : ℝ), 1 < a → DPTheory.renyiDiv a P₀ P₁ ≤ ENNReal.ofReal (a * ρ₁)) →
        (∀ (b : ℝ), 1 < b → DPTheory.renyiDiv b P₁ P₂ ≤ ENNReal.ofReal (b * ρ₂)) →
          ∀ {r : ℝ}, 1 < r → DPTheory.renyiDiv r P₀ P₂ ≤ ENNReal.ofReal (r * (√ρ₁ + √ρ₂) ^ 2)
```

### `DPTheory.Paper16.lemma1_zcdp_group_renyi_chain` (`theorem`, L702)

```lean
theorem DPTheory.Paper16.lemma1_zcdp_group_renyi_chain :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {M : α → MeasureTheory.Measure β}
  {Adj : α → α → Prop} {ρ : ℝ},
  DPTheory.ProbZCDP M Adj ρ →
    ∀ {k : ℕ} {x y : α},
      DPTheory.AdjChain Adj k x y →
        ∀ {r : ℝ}, 1 < r → DPTheory.renyiDiv r (M x) (M y) ≤ ENNReal.ofReal (r * ↑k ^ 2 * ρ)
```

### `DPTheory.Paper16.lemma1_zcdp_group_renyi` (`theorem`, L736)

```lean
theorem DPTheory.Paper16.lemma1_zcdp_group_renyi :
∀ {β : Type u_2} [inst : MeasurableSpace β] {n : ℕ} {X : Type u_4} [inst_1 : DecidableEq X]
  {M : (Fin n → X) → MeasureTheory.Measure β} {ρ : ℝ},
  DPTheory.ProbZCDP M DPTheory.HammingAdj ρ →
    ∀ {k : ℕ} {x y : Fin n → X},
      DPTheory.HammingDist x y ≤ k →
        ∀ {r : ℝ}, 1 < r → DPTheory.renyiDiv r (M x) (M y) ≤ ENNReal.ofReal (r * ↑k ^ 2 * ρ)
```

### `DPTheory.Paper16.klDiv_le_renyiDiv` (`theorem`, L745)

```lean
theorem DPTheory.Paper16.klDiv_le_renyiDiv :
∀ {β : Type u_2} [inst : MeasurableSpace β] (μ ν : MeasureTheory.Measure β)
  [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν] {r : ℝ},
  1 < r → InformationTheory.klDiv μ ν ≤ DPTheory.renyiDiv r μ ν
```

### `DPTheory.Paper16.lemma1_zcdp_group_kl` (`theorem`, L880)

```lean
theorem DPTheory.Paper16.lemma1_zcdp_group_kl :
∀ {β : Type u_2} [inst : MeasurableSpace β] {n : ℕ} {X : Type u_4} [inst_1 : DecidableEq X]
  {M : (Fin n → X) → MeasureTheory.Measure β} {ρ : ℝ},
  DPTheory.ProbZCDP M DPTheory.HammingAdj ρ →
    ∀ {k : ℕ} {x y : Fin n → X},
      DPTheory.HammingDist x y ≤ k →
        InformationTheory.klDiv (M x) (M y) ≤ ENNReal.ofReal (↑k ^ 2 * ρ)
```

### `DPTheory.Paper16.renyiDiv_map_le` (`theorem`, L920)

```lean
theorem DPTheory.Paper16.renyiDiv_map_le :
∀ {β : Type u_2} {γ : Type u_3} [inst : MeasurableSpace β] [inst_1 : MeasurableSpace γ]
  (μ ν : MeasureTheory.Measure β) [MeasureTheory.IsProbabilityMeasure μ]
  [MeasureTheory.IsProbabilityMeasure ν] {r : ℝ},
  1 < r →
    ∀ {g : β → γ},
      Measurable g →
        DPTheory.renyiDiv r (MeasureTheory.Measure.map g μ) (MeasureTheory.Measure.map g ν) ≤
          DPTheory.renyiDiv r μ ν
```

### `DPTheory.Paper16.renyiDiv_map_equiv` (`theorem`, L1023)

```lean
theorem DPTheory.Paper16.renyiDiv_map_equiv :
∀ {β : Type u_2} {γ : Type u_3} [inst : MeasurableSpace β] [inst_1 : MeasurableSpace γ]
  (μ ν : MeasureTheory.Measure β) [MeasureTheory.IsProbabilityMeasure μ]
  [MeasureTheory.IsProbabilityMeasure ν] {r : ℝ},
  1 < r →
    ∀ (e : β ≃ᵐ γ),
      DPTheory.renyiDiv r (MeasureTheory.Measure.map (⇑e) μ) (MeasureTheory.Measure.map (⇑e) ν) =
        DPTheory.renyiDiv r μ ν
```

### `DPTheory.Paper16.lemma1_zcdp_postprocess_map` (`theorem`, L1039)

```lean
theorem DPTheory.Paper16.lemma1_zcdp_postprocess_map :
∀ {α : Type u_1} {β : Type u_2} {γ : Type u_3} [inst : MeasurableSpace β]
  [inst_1 : MeasurableSpace γ] {M : α → MeasureTheory.Measure β} {Adj : α → α → Prop} {ρ : ℝ},
  DPTheory.ProbZCDP M Adj ρ →
    ∀ {g : β → γ},
      Measurable g → DPTheory.ProbZCDP (fun x => MeasureTheory.Measure.map g (M x)) Adj ρ
```

### `DPTheory.Paper16.lemma1_zcdp_adaptive_comp` (`theorem`, L1051)

```lean
theorem DPTheory.Paper16.lemma1_zcdp_adaptive_comp :
∀ {α : Type u_1} {β : Type u_2} {γ : Type u_3} [inst : MeasurableSpace β]
  [inst_1 : MeasurableSpace γ] [MeasurableSpace.CountableOrCountablyGenerated β γ]
  {M₁ : α → MeasureTheory.Measure β} {K₂ : α → ProbabilityTheory.Kernel β γ}
  [∀ (x : α), ProbabilityTheory.IsMarkovKernel (K₂ x)] {Adj : α → α → Prop} {ρ₁ ρ₂ : ℝ},
  0 ≤ ρ₂ →
    DPTheory.ProbZCDP M₁ Adj ρ₁ →
      (∀ (b : β), DPTheory.ProbZCDP (fun x => (K₂ x) b) Adj ρ₂) →
        DPTheory.ProbZCDP (fun x => (M₁ x).compProd (K₂ x)) Adj (ρ₁ + ρ₂)
```

### `DPTheory.Paper16.one_le_toReal_lintegral_rnDeriv_rpow` (`theorem`, L1197)

```lean
theorem DPTheory.Paper16.one_le_toReal_lintegral_rnDeriv_rpow :
∀ {δ : Type u_4} [inst : MeasurableSpace δ] (μ ν : MeasureTheory.Measure δ)
  [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν] {r : ℝ},
  1 < r →
    μ.AbsolutelyContinuous ν →
      ∫⁻ (x : δ), μ.rnDeriv ν x ^ r ∂ν ≠ ⊤ → 1 ≤ (∫⁻ (x : δ), μ.rnDeriv ν x ^ r ∂ν).toReal
```

### `DPTheory.Paper16.renyiDiv_prod_eq_add` (`theorem`, L1230)

```lean
theorem DPTheory.Paper16.renyiDiv_prod_eq_add :
∀ {β : Type u_2} {γ : Type u_3} [inst : MeasurableSpace β] [inst_1 : MeasurableSpace γ]
  [MeasurableSpace.CountableOrCountablyGenerated β γ] (P₁ P₂ : MeasureTheory.Measure β)
  (Q₁ Q₂ : MeasureTheory.Measure γ) [MeasureTheory.IsProbabilityMeasure P₁]
  [MeasureTheory.IsProbabilityMeasure P₂] [MeasureTheory.IsProbabilityMeasure Q₁]
  [MeasureTheory.IsProbabilityMeasure Q₂] {r : ℝ},
  1 < r →
    P₁.AbsolutelyContinuous P₂ →
      Q₁.AbsolutelyContinuous Q₂ →
        ∫⁻ (b : β), P₁.rnDeriv P₂ b ^ r ∂P₂ ≠ ⊤ →
          ∫⁻ (c : γ), Q₁.rnDeriv Q₂ c ^ r ∂Q₂ ≠ ⊤ →
            DPTheory.renyiDiv r (P₁.prod Q₁) (P₂.prod Q₂) =
              DPTheory.renyiDiv r P₁ P₂ + DPTheory.renyiDiv r Q₁ Q₂
```

### `DPTheory.Paper16.renyiDiv_pi_gaussianReal` (`theorem`, L1291)

```lean
theorem DPTheory.Paper16.renyiDiv_pi_gaussianReal :
∀ {k : ℕ} {r : ℝ},
  1 < r →
    ∀ (μ₁ μ₂ : Fin k → ℝ) (v : Fin k → NNReal),
      (∀ (j : Fin k), v j ≠ 0) →
        DPTheory.renyiDiv r
            (MeasureTheory.Measure.pi fun j => ProbabilityTheory.gaussianReal (μ₁ j) (v j))
            (MeasureTheory.Measure.pi fun j => ProbabilityTheory.gaussianReal (μ₂ j) (v j)) =
          ENNReal.ofReal (r * ∑ j, (μ₁ j - μ₂ j) ^ 2 / (2 * ↑(v j)))
```

### `DPTheory.Paper16.instIsProbabilityMeasureGaussianVecMech` (`theorem`, L1372)

```lean
theorem DPTheory.Paper16.instIsProbabilityMeasureGaussianVecMech :
∀ {α : Type u_1} {k : ℕ} (q : α → Fin k → ℝ) (v : Fin k → NNReal) (x : α),
  MeasureTheory.IsProbabilityMeasure (DPTheory.Paper16.gaussianVecMech q v x)
```

### `DPTheory.Paper16.gaussianVecMech_probZCDP` (`theorem`, L1377)

```lean
theorem DPTheory.Paper16.gaussianVecMech_probZCDP :
∀ {α : Type u_1} {k : ℕ} {Adj : α → α → Prop} {q : α → Fin k → ℝ} {v : Fin k → NNReal},
  (∀ (j : Fin k), v j ≠ 0) →
    ∀ {ρ : ℝ},
      0 ≤ ρ →
        (∀ (x y : α), Adj x y → ∑ j, (q x j - q y j) ^ 2 / (2 * ↑(v j)) ≤ ρ) →
          DPTheory.ProbZCDP (DPTheory.Paper16.gaussianVecMech q v) Adj ρ
```

### `DPTheory.Paper16.klDiv_compProd_right_le` (`theorem`, L1397)

```lean
theorem DPTheory.Paper16.klDiv_compProd_right_le :
∀ {𝓧 : Type u_1} {𝓨 : Type u_2} [inst : MeasurableSpace 𝓧] [inst_1 : MeasurableSpace 𝓨]
  [MeasurableSpace.CountableOrCountablyGenerated 𝓧 𝓨] (μ : MeasureTheory.Measure 𝓧)
  [MeasureTheory.IsProbabilityMeasure μ] (κ₁ κ₂ : ProbabilityTheory.Kernel 𝓧 𝓨)
  [ProbabilityTheory.IsMarkovKernel κ₁] [ProbabilityTheory.IsMarkovKernel κ₂] {C : ENNReal},
  C ≠ ⊤ →
    (∀ (x : 𝓧), InformationTheory.klDiv (κ₁ x) (κ₂ x) ≤ C) →
      InformationTheory.klDiv (μ.compProd κ₁) (μ.compProd κ₂) ≤ C
```

### `DPTheory.Paper16.klDiv_map_equiv` (`theorem`, L1447)

```lean
theorem DPTheory.Paper16.klDiv_map_equiv :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace α] [inst_1 : MeasurableSpace β]
  (μ ν : MeasureTheory.Measure α) [MeasureTheory.IsFiniteMeasure μ]
  [MeasureTheory.IsFiniteMeasure ν] (e : α ≃ᵐ β),
  InformationTheory.klDiv (MeasureTheory.Measure.map (⇑e) μ) (MeasureTheory.Measure.map (⇑e) ν) =
    InformationTheory.klDiv μ ν
```

### `DPTheory.Paper16.compProd_map_equiv` (`theorem`, L1460)

```lean
theorem DPTheory.Paper16.compProd_map_equiv :
∀ {α : Type u_1} {β : Type u_2} {α' : Type u_3} {β' : Type u_4} [inst : MeasurableSpace α]
  [inst_1 : MeasurableSpace β] [inst_2 : MeasurableSpace α'] [inst_3 : MeasurableSpace β']
  (μ : MeasureTheory.Measure α) [MeasureTheory.IsProbabilityMeasure μ]
  (κ : ProbabilityTheory.Kernel α β) [ProbabilityTheory.IsMarkovKernel κ] (eα : α ≃ᵐ α')
  (eβ : β ≃ᵐ β'),
  (MeasureTheory.Measure.map (⇑eα) μ).compProd ((κ.comap ⇑eα.symm ⋯).map ⇑eβ) =
    MeasureTheory.Measure.map (⇑(eα.prodCongr eβ)) (μ.compProd κ)
```

### `DPTheory.Paper16.condMI_map_equiv` (`theorem`, L1480)

```lean
theorem DPTheory.Paper16.condMI_map_equiv :
∀ {𝓨 : Type u_1} {𝓩 : Type u_2} {𝓜 : Type u_3} {𝓨' : Type u_4} {𝓩' : Type u_5} {𝓜' : Type u_6}
  [inst : MeasurableSpace 𝓨] [inst_1 : MeasurableSpace 𝓩] [inst_2 : MeasurableSpace 𝓜]
  [inst_3 : MeasurableSpace 𝓨'] [inst_4 : MeasurableSpace 𝓩'] [inst_5 : MeasurableSpace 𝓜']
  (μY : MeasureTheory.Measure 𝓨) [MeasureTheory.IsProbabilityMeasure μY]
  (κZ : ProbabilityTheory.Kernel 𝓨 𝓩) [ProbabilityTheory.IsMarkovKernel κZ]
  (κM : ProbabilityTheory.Kernel (𝓨 × 𝓩) 𝓜) [ProbabilityTheory.IsMarkovKernel κM] (eY : 𝓨 ≃ᵐ 𝓨')
  (eZ : 𝓩 ≃ᵐ 𝓩') (eM : 𝓜 ≃ᵐ 𝓜'),
  DPTheory.Paper16.condMI (MeasureTheory.Measure.map (⇑eY) μY) ((κZ.comap ⇑eY.symm ⋯).map ⇑eZ)
      ((κM.comap ⇑(eY.symm.prodCongr eZ.symm) ⋯).map ⇑eM) =
    DPTheory.Paper16.condMI μY κZ κM
```

### `DPTheory.Paper16.condMI_le_of_klDiv_le` (`theorem`, L1554)

```lean
theorem DPTheory.Paper16.condMI_le_of_klDiv_le :
∀ {𝓨 : Type u_1} {𝓩 : Type u_2} {𝓜 : Type u_3} [inst : MeasurableSpace 𝓨]
  [inst_1 : MeasurableSpace 𝓩] [inst_2 : MeasurableSpace 𝓜]
  [MeasurableSpace.CountableOrCountablyGenerated ((𝓨 × 𝓩) × 𝓩) 𝓜] (μY : MeasureTheory.Measure 𝓨)
  [MeasureTheory.IsProbabilityMeasure μY] (κZ : ProbabilityTheory.Kernel 𝓨 𝓩)
  [ProbabilityTheory.IsMarkovKernel κZ] (κM : ProbabilityTheory.Kernel (𝓨 × 𝓩) 𝓜)
  [ProbabilityTheory.IsMarkovKernel κM] {C : ENNReal},
  C ≠ ⊤ →
    (∀ (y : 𝓨) (z z' : 𝓩), InformationTheory.klDiv (κM (y, z)) (κM (y, z')) ≤ C) →
      DPTheory.Paper16.condMI μY κZ κM ≤ C
```

### `DPTheory.Paper16.condMI_eq_klDiv_swap` (`theorem`, L1593)

```lean
theorem DPTheory.Paper16.condMI_eq_klDiv_swap :
∀ {𝓨 : Type u_1} {𝓩 : Type u_2} {𝓜 : Type u_3} [inst : MeasurableSpace 𝓨]
  [inst_1 : MeasurableSpace 𝓩] [inst_2 : MeasurableSpace 𝓜] (μY : MeasureTheory.Measure 𝓨)
  [MeasureTheory.IsProbabilityMeasure μY] (κZ : ProbabilityTheory.Kernel 𝓨 𝓩)
  [ProbabilityTheory.IsMarkovKernel κZ] (κM : ProbabilityTheory.Kernel (𝓨 × 𝓩) 𝓜)
  [ProbabilityTheory.IsMarkovKernel κM],
  DPTheory.Paper16.condMI μY κZ κM =
    InformationTheory.klDiv
      (MeasureTheory.Measure.map (fun p => ((p.1.1, p.2), p.1.2)) ((μY.compProd κZ).compProd κM))
      ((MeasureTheory.Measure.map (fun p => (p.1.1, p.2)) ((μY.compProd κZ).compProd κM)).compProd
        (κZ.comap Prod.fst ⋯))
```

### `DPTheory.Paper16.klDiv_gaussianReal_ge_quad` (`theorem`, L1733)

```lean
theorem DPTheory.Paper16.klDiv_gaussianReal_ge_quad :
∀ {𝓦 : Type u_1} [inst : MeasurableSpace 𝓦] (P : MeasureTheory.Measure (𝓦 × ℝ))
  [MeasureTheory.IsProbabilityMeasure P] {m u : 𝓦 → ℝ} (hm : Measurable m),
  Measurable u →
    ∀ {σSq v : ℝ},
      0 < σSq →
        0 < v →
          MeasureTheory.Integrable (fun p => (p.2 - m p.1) ^ 2) P →
            MeasureTheory.Integrable (fun p => u p.1 ^ 2) P →
              MeasureTheory.Integrable (fun p => (p.2 - m p.1) * u p.1) P →
                ENNReal.ofReal
                    (1 / 2 * Real.log (σSq / v) -
                        (∫ (p : 𝓦 × ℝ), (p.2 - m p.1 - u p.1) ^ 2 ∂P) / (2 * v) +
                      (∫ (p : 𝓦 × ℝ), (p.2 - m p.1) ^ 2 ∂P) / (2 * σSq)) ≤
                  InformationTheory.klDiv P
                    ((MeasureTheory.Measure.map Prod.fst P).compProd
                      { toFun := fun w => ProbabilityTheory.gaussianReal (m w) σSq.toNNReal,
                        measurable' := ⋯ })
```

### `DPTheory.Paper16.measurable_measure_pi` (`theorem`, L1924)

```lean
theorem DPTheory.Paper16.measurable_measure_pi :
∀ {α : Type u_1} {ι : Type u_2} {β : Type u_3} [inst : MeasurableSpace α] [inst_1 : Fintype ι]
  [inst_2 : MeasurableSpace β] (κ : ι → α → MeasureTheory.Measure β),
  (∀ (i : ι) (x : α), MeasureTheory.IsProbabilityMeasure (κ i x)) →
    (∀ (i : ι), Measurable (κ i)) → Measurable fun x => MeasureTheory.Measure.pi fun i => κ i x
```

### `DPTheory.Paper16.SpectralModel.instIsProbabilityMeasurePrior` (`theorem`, L1965)

```lean
theorem DPTheory.Paper16.SpectralModel.instIsProbabilityMeasurePrior :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n),
  MeasureTheory.IsProbabilityMeasure M.priorMeasure
```

### `DPTheory.Paper16.SpectralModel.instIsProbabilityMeasureSample` (`theorem`, L1975)

```lean
theorem DPTheory.Paper16.SpectralModel.instIsProbabilityMeasureSample :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (θ : Fin d → ℝ),
  MeasureTheory.IsProbabilityMeasure (M.sampleLaw θ)
```

### `DPTheory.Paper16.SpectralModel.measurable_sampleLaw` (`theorem`, L1980)

```lean
theorem DPTheory.Paper16.SpectralModel.measurable_sampleLaw :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n), Measurable M.sampleLaw
```

### `DPTheory.Paper16.SpectralModel.instIsMarkovKernelSample` (`theorem`, L2026)

```lean
theorem DPTheory.Paper16.SpectralModel.instIsMarkovKernelSample :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n),
  ProbabilityTheory.IsMarkovKernel M.sampleKernel
```

### `DPTheory.Paper16.SpectralModel.instIsProbabilityMeasureDataset` (`theorem`, L2035)

```lean
theorem DPTheory.Paper16.SpectralModel.instIsProbabilityMeasureDataset :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (θ : Fin d → ℝ),
  MeasureTheory.IsProbabilityMeasure (M.datasetLaw θ)
```

### `DPTheory.Paper16.SpectralModel.measurable_datasetLaw` (`theorem`, L2040)

```lean
theorem DPTheory.Paper16.SpectralModel.measurable_datasetLaw :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n), Measurable M.datasetLaw
```

### `DPTheory.Paper16.SpectralModel.instIsMarkovKernelDataset` (`theorem`, L2052)

```lean
theorem DPTheory.Paper16.SpectralModel.instIsMarkovKernelDataset :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n),
  ProbabilityTheory.IsMarkovKernel M.datasetKernel
```

### `DPTheory.Paper16.SpectralModel.instIsProbabilityMeasurePriorDataset` (`theorem`, L2061)

```lean
theorem DPTheory.Paper16.SpectralModel.instIsProbabilityMeasurePriorDataset :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n),
  MeasureTheory.IsProbabilityMeasure M.priorDatasetLaw
```

### `DPTheory.Paper16.SpectralModel.instIsProbabilityMeasureJoint` (`theorem`, L2072)

```lean
theorem DPTheory.Paper16.SpectralModel.instIsProbabilityMeasureJoint :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {𝓜 : Type u_1} [inst : MeasurableSpace 𝓜]
  (K : ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) 𝓜) [ProbabilityTheory.IsMarkovKernel K],
  MeasureTheory.IsProbabilityMeasure (M.jointLaw K)
```

### `DPTheory.Paper16.measurable_insertAt` (`theorem`, L2100)

```lean
theorem DPTheory.Paper16.measurable_insertAt :
∀ {d n : ℕ} (i : Fin n), Measurable fun p => DPTheory.Paper16.insertAt i p.1 p.2
```

### `DPTheory.Paper16.hammingDist_insertAt_le_one` (`theorem`, L2109)

```lean
theorem DPTheory.Paper16.hammingDist_insertAt_le_one :
∀ {d n : ℕ} (i : Fin n) (D_minus : { k // k ≠ i } → Fin d → ℝ) (x x' : Fin d → ℝ),
  DPTheory.HammingDist (DPTheory.Paper16.insertAt i D_minus x)
      (DPTheory.Paper16.insertAt i D_minus x') ≤
    1
```

### `DPTheory.Paper16.measurable_insertBlock` (`theorem`, L2166)

```lean
theorem DPTheory.Paper16.measurable_insertBlock :
∀ {d n : ℕ} (S : Finset (Fin n)), Measurable fun p => DPTheory.Paper16.insertBlock S p.1 p.2
```

### `DPTheory.Paper16.hammingDist_insertBlock_le_card` (`theorem`, L2175)

```lean
theorem DPTheory.Paper16.hammingDist_insertBlock_le_card :
∀ {d n : ℕ} (S : Finset (Fin n)) (D_compl : { k // k ∉ S } → Fin d → ℝ) (D_S D_S' : ↥S → Fin d → ℝ),
  DPTheory.HammingDist (DPTheory.Paper16.insertBlock S D_compl D_S)
      (DPTheory.Paper16.insertBlock S D_compl D_S') ≤
    S.card
```

### `DPTheory.Paper16.lemma1_zcdp_cond_cmi` (`theorem`, L2200)

```lean
theorem DPTheory.Paper16.lemma1_zcdp_cond_cmi :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {𝓜 : Type u_1} [inst : MeasurableSpace 𝓜]
  (K : ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) 𝓜) [ProbabilityTheory.IsMarkovKernel K] {ρ : ℝ},
  DPTheory.ProbZCDP (fun D => K D) DPTheory.HammingAdj ρ →
    ∀ (i : Fin n)
      [MeasurableSpace.CountableOrCountablyGenerated
          ((((Fin d → ℝ) × ({ k // k ≠ i } → Fin d → ℝ)) × (Fin d → ℝ)) × (Fin d → ℝ)) 𝓜],
      M.condLOOCMI K i ≤ ENNReal.ofReal ρ
```

### `DPTheory.Paper16.lemma1_zcdp_avg_cond_cmi` (`theorem`, L2223)

```lean
theorem DPTheory.Paper16.lemma1_zcdp_avg_cond_cmi :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {𝓜 : Type u_1} [inst : MeasurableSpace 𝓜]
  [∀ (i : Fin n),
      MeasurableSpace.CountableOrCountablyGenerated
        ((((Fin d → ℝ) × ({ k // k ≠ i } → Fin d → ℝ)) × (Fin d → ℝ)) × (Fin d → ℝ)) 𝓜]
  (K : ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) 𝓜) [ProbabilityTheory.IsMarkovKernel K] {ρ : ℝ},
  DPTheory.ProbZCDP (fun D => K D) DPTheory.HammingAdj ρ → M.InAvgCondCMI K ρ
```

### `DPTheory.Paper16.lemma1_zcdp_group_cmi` (`theorem`, L2239)

```lean
theorem DPTheory.Paper16.lemma1_zcdp_group_cmi :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {𝓜 : Type u_1} [inst : MeasurableSpace 𝓜]
  (K : ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) 𝓜) [ProbabilityTheory.IsMarkovKernel K] {ρ : ℝ},
  DPTheory.ProbZCDP (fun D => K D) DPTheory.HammingAdj ρ →
    ∀ (S : Finset (Fin n))
      [MeasurableSpace.CountableOrCountablyGenerated
          ((({ k // k ∉ S } → Fin d → ℝ) × (↥S → Fin d → ℝ)) × (↥S → Fin d → ℝ)) 𝓜],
      M.groupSubsetCMI K S ≤ ENNReal.ofReal (↑S.card ^ 2 * ρ)
```

### `DPTheory.Paper16.phiCost_zero` (`theorem`, L2286)

```lean
theorem DPTheory.Paper16.phiCost_zero :
∀ (n : ℕ), DPTheory.Paper16.phiCost n 0 = 0
```

### `DPTheory.Paper16.phiCost_eq_half_log_one_add_snr` (`theorem`, L2289)

```lean
theorem DPTheory.Paper16.phiCost_eq_half_log_one_add_snr :
∀ (n : ℕ) (a : ℝ),
  DPTheory.Paper16.phiCost n a = 1 / 2 * Real.log (1 + DPTheory.Paper16.SpectralModel.looSNR n a)
```

### `DPTheory.Paper16.denom_n2_pos` (`theorem`, L2292)

```lean
theorem DPTheory.Paper16.denom_n2_pos :
∀ {n : ℕ}, 1 ≤ n → ∀ {a : ℝ}, a < ↑n → 0 < ↑n ^ 2 - (↑n - 1) * a
```

### `DPTheory.Paper16.one_add_looSNR_pos` (`theorem`, L2297)

```lean
theorem DPTheory.Paper16.one_add_looSNR_pos :
∀ {n : ℕ}, 1 ≤ n → ∀ {a : ℝ}, 0 ≤ a → a < ↑n → 0 < 1 + a / (↑n * (↑n - a))
```

### `DPTheory.Paper16.phiCost_nonneg` (`theorem`, L2304)

```lean
theorem DPTheory.Paper16.phiCost_nonneg :
∀ {n : ℕ}, 1 ≤ n → ∀ {a : ℝ}, 0 ≤ a → a < ↑n → 0 ≤ DPTheory.Paper16.phiCost n a
```

### `DPTheory.Paper16.one_add_looSNR_eq` (`theorem`, L2313)

```lean
theorem DPTheory.Paper16.one_add_looSNR_eq :
∀ {n : ℕ},
  1 ≤ n → ∀ {a : ℝ}, a < ↑n → 1 + a / (↑n * (↑n - a)) = (↑n ^ 2 - (↑n - 1) * a) / (↑n * (↑n - a))
```

### `DPTheory.Paper16.hasDerivAt_phiCost` (`theorem`, L2321)

```lean
theorem DPTheory.Paper16.hasDerivAt_phiCost :
∀ {n : ℕ},
  1 ≤ n →
    ∀ {a : ℝ},
      0 ≤ a →
        a < ↑n →
          HasDerivAt (DPTheory.Paper16.phiCost n) (↑n / (2 * (↑n - a) * (↑n ^ 2 - (↑n - 1) * a))) a
```

### `DPTheory.Paper16.phiCost_deriv_strictMonoOn` (`theorem`, L2354)

```lean
theorem DPTheory.Paper16.phiCost_deriv_strictMonoOn :
∀ {n : ℕ},
  1 ≤ n → StrictMonoOn (fun a => ↑n / (2 * (↑n - a) * (↑n ^ 2 - (↑n - 1) * a))) (Set.Ico 0 ↑n)
```

### `DPTheory.Paper16.phiCost_strictMonoOn` (`theorem`, L2371)

```lean
theorem DPTheory.Paper16.phiCost_strictMonoOn :
∀ {n : ℕ}, 1 ≤ n → StrictMonoOn (DPTheory.Paper16.phiCost n) (Set.Ico 0 ↑n)
```

### `DPTheory.Paper16.phiCost_strict_subgrad` (`theorem`, L2387)

```lean
theorem DPTheory.Paper16.phiCost_strict_subgrad :
∀ {n : ℕ},
  1 ≤ n →
    ∀ {a a₀ : ℝ},
      a ∈ Set.Ico 0 ↑n →
        a₀ ∈ Set.Ico 0 ↑n →
          a ≠ a₀ →
            DPTheory.Paper16.phiCost n a₀ +
                ↑n / (2 * (↑n - a₀) * (↑n ^ 2 - (↑n - 1) * a₀)) * (a - a₀) <
              DPTheory.Paper16.phiCost n a
```

### `DPTheory.Paper16.phiCost_ge_linear` (`theorem`, L2430)

```lean
theorem DPTheory.Paper16.phiCost_ge_linear :
∀ {n : ℕ}, 1 ≤ n → ∀ {a : ℝ}, 0 ≤ a → a < ↑n → a / (2 * ↑n ^ 2) ≤ DPTheory.Paper16.phiCost n a
```

### `DPTheory.Paper16.psiFactor_eq_snr` (`theorem`, L2442)

```lean
theorem DPTheory.Paper16.psiFactor_eq_snr :
∀ {n : ℕ},
  1 ≤ n →
    ∀ {q : ℝ},
      0 ≤ q →
        DPTheory.Paper16.psiFactor n (DPTheory.Paper16.SpectralModel.effFromSNR n q) =
          (1 + ↑n * q) ^ 2 / (1 + q)
```

### `DPTheory.Paper16.psiFactor_ge_one` (`theorem`, L2457)

```lean
theorem DPTheory.Paper16.psiFactor_ge_one :
∀ {n : ℕ}, 1 ≤ n → ∀ {a : ℝ}, 0 ≤ a → a < ↑n → 1 ≤ DPTheory.Paper16.psiFactor n a
```

### `DPTheory.Paper16.phiCost_deriv_eq_psiFactor` (`theorem`, L2471)

```lean
theorem DPTheory.Paper16.phiCost_deriv_eq_psiFactor :
∀ {n : ℕ},
  1 ≤ n →
    ∀ {a : ℝ},
      ↑n / (2 * (↑n - a) * (↑n ^ 2 - (↑n - 1) * a)) = DPTheory.Paper16.psiFactor n a / (2 * ↑n ^ 2)
```

### `DPTheory.Paper16.coordRisk_strict_subgrad` (`theorem`, L2478)

```lean
theorem DPTheory.Paper16.coordRisk_strict_subgrad :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (j : Fin d) {a a₀ : ℝ},
  0 ≤ a →
    0 ≤ a₀ → a ≠ a₀ → M.coordRisk j a₀ - M.lam j * M.coordRisk j a₀ ^ 2 * (a - a₀) < M.coordRisk j a
```

### `DPTheory.Paper16.SpectralModel.kktB_pos` (`theorem`, L2515)

```lean
theorem DPTheory.Paper16.SpectralModel.kktB_pos :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (j : Fin d), 0 < M.kktB j
```

### `DPTheory.Paper16.SpectralModel.kktS_pos` (`theorem`, L2518)

```lean
theorem DPTheory.Paper16.SpectralModel.kktS_pos :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (j : Fin d), 0 < M.kktS j
```

### `DPTheory.Paper16.SpectralModel.kktS_gt_kktB` (`theorem`, L2525)

```lean
theorem DPTheory.Paper16.SpectralModel.kktS_gt_kktB :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (j : Fin d), M.kktB j < M.kktS j
```

### `DPTheory.Paper16.SpectralModel.optSNR_nonneg` (`theorem`, L2548)

```lean
theorem DPTheory.Paper16.SpectralModel.optSNR_nonneg :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {ν : ℝ},
  0 < ν → ∀ (j : Fin d), 0 ≤ M.optSNR ν j
```

### `DPTheory.Paper16.SpectralModel.optSNR_pos_iff` (`theorem`, L2573)

```lean
theorem DPTheory.Paper16.SpectralModel.optSNR_pos_iff :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {ν : ℝ},
  0 < ν → ∀ (j : Fin d), 0 < M.optSNR ν j ↔ M.kktB j ^ 2 < M.kktK ν j
```

### `DPTheory.Paper16.SpectralModel.optSNR_kkt_active_eq` (`theorem`, L2599)

```lean
theorem DPTheory.Paper16.SpectralModel.optSNR_kkt_active_eq :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {ν : ℝ},
  0 < ν →
    ∀ (j : Fin d),
      M.kktB j ^ 2 < M.kktK ν j →
        (M.kktB j + M.kktS j * M.optSNR ν j) ^ 2 / (1 + M.optSNR ν j) = M.kktK ν j ∧
          M.coordRisk j (M.optEffSample ν j) =
            √(ν * DPTheory.Paper16.psiFactor n (M.optEffSample ν j) / (M.w j * M.lam j))
```

### `DPTheory.Paper16.SpectralModel.optSNR_continuousOn` (`theorem`, L2668)

```lean
theorem DPTheory.Paper16.SpectralModel.optSNR_continuousOn :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (j : Fin d),
  ContinuousOn (fun ν => M.optSNR ν j) (Set.Ioi 0)
```

### `DPTheory.Paper16.SpectralModel.optSNR_antitoneOn` (`theorem`, L2717)

```lean
theorem DPTheory.Paper16.SpectralModel.optSNR_antitoneOn :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (j : Fin d),
  AntitoneOn (fun ν => M.optSNR ν j) (Set.Ioi 0)
```

### `DPTheory.Paper16.SpectralModel.optSNR_strictAnti_of_active` (`theorem`, L2757)

```lean
theorem DPTheory.Paper16.SpectralModel.optSNR_strictAnti_of_active :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (j : Fin d) {ν₁ ν₂ : ℝ},
  0 < ν₁ → ν₁ < ν₂ → M.kktB j ^ 2 < M.kktK ν₁ j → M.optSNR ν₂ j < M.optSNR ν₁ j
```

### `DPTheory.Paper16.SpectralModel.maxWaterLevel_pos` (`theorem`, L2782)

```lean
theorem DPTheory.Paper16.SpectralModel.maxWaterLevel_pos :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n), 0 < M.maxWaterLevel
```

### `DPTheory.Paper16.SpectralModel.totalCostAt_maxWaterLevel` (`theorem`, L2790)

```lean
theorem DPTheory.Paper16.SpectralModel.totalCostAt_maxWaterLevel :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n), M.totalCostAt M.maxWaterLevel = 0
```

### `DPTheory.Paper16.SpectralModel.theorem1_water_level_exists_unique` (`theorem`, L2810)

```lean
theorem DPTheory.Paper16.SpectralModel.theorem1_water_level_exists_unique :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {ρ : ℝ},
  0 < ρ → ∃! ν, 0 < ν ∧ ν < M.maxWaterLevel ∧ M.totalCostAt ν = ρ
```

### `DPTheory.Paper16.SpectralModel.exactWaterLevel_spec` (`theorem`, L2946)

```lean
theorem DPTheory.Paper16.SpectralModel.exactWaterLevel_spec :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {ρ : ℝ} (hρ : 0 < ρ),
  0 < M.exactWaterLevel ρ hρ ∧
    M.exactWaterLevel ρ hρ < M.maxWaterLevel ∧ M.totalCostAt (M.exactWaterLevel ρ hρ) = ρ
```

### `DPTheory.Paper16.SpectralModel.exactOptAlloc_mem` (`theorem`, L2960)

```lean
theorem DPTheory.Paper16.SpectralModel.exactOptAlloc_mem :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {ρ : ℝ} (hρ : 0 < ρ) (j : Fin d),
  M.exactOptAlloc ρ hρ j ∈ Set.Ico 0 ↑n
```

### `DPTheory.Paper16.SpectralModel.exactOptAlloc_budget_eq` (`theorem`, L2965)

```lean
theorem DPTheory.Paper16.SpectralModel.exactOptAlloc_budget_eq :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {ρ : ℝ} (hρ : 0 < ρ),
  ∑ j, DPTheory.Paper16.phiCost n (M.exactOptAlloc ρ hρ j) = ρ
```

### `DPTheory.Paper16.SpectralModel.theorem1_kkt_optimal` (`theorem`, L3042)

```lean
theorem DPTheory.Paper16.SpectralModel.theorem1_kkt_optimal :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {ρ : ℝ} (hρ : 0 < ρ) (a : Fin d → ℝ),
  (∀ (j : Fin d), a j ∈ Set.Ico 0 ↑n) →
    ∑ j, DPTheory.Paper16.phiCost n (a j) ≤ ρ → M.exactFrontier ρ hρ ≤ M.weightedRisk a
```

### `DPTheory.Paper16.SpectralModel.theorem1_kkt_strict_optimal` (`theorem`, L3065)

```lean
theorem DPTheory.Paper16.SpectralModel.theorem1_kkt_strict_optimal :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {ρ : ℝ} (hρ : 0 < ρ) (a : Fin d → ℝ),
  (∀ (j : Fin d), a j ∈ Set.Ico 0 ↑n) →
    ∑ j, DPTheory.Paper16.phiCost n (a j) ≤ ρ →
      a ≠ M.exactOptAlloc ρ hρ → M.exactFrontier ρ hρ < M.weightedRisk a
```

### `DPTheory.Paper16.SpectralModel.locCoordRiskAt_bounds` (`theorem`, L3097)

```lean
theorem DPTheory.Paper16.SpectralModel.locCoordRiskAt_bounds :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (ν : ℝ) (j : Fin d),
  M.postVar n j ≤ M.locCoordRiskAt ν j ∧ M.locCoordRiskAt ν j ≤ M.tauSq j
```

### `DPTheory.Paper16.SpectralModel.locCoordRiskAt_pos` (`theorem`, L3102)

```lean
theorem DPTheory.Paper16.SpectralModel.locCoordRiskAt_pos :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (ν : ℝ) (j : Fin d), 0 < M.locCoordRiskAt ν j
```

### `DPTheory.Paper16.SpectralModel.locAllocAt_mem` (`theorem`, L3106)

```lean
theorem DPTheory.Paper16.SpectralModel.locAllocAt_mem :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (ν : ℝ) (j : Fin d),
  M.locAllocAt ν j ∈ Set.Icc 0 ↑n
```

### `DPTheory.Paper16.SpectralModel.coordRisk_locAllocAt` (`theorem`, L3121)

```lean
theorem DPTheory.Paper16.SpectralModel.coordRisk_locAllocAt :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (ν : ℝ) (j : Fin d),
  M.coordRisk j (M.locAllocAt ν j) = M.locCoordRiskAt ν j
```

### `DPTheory.Paper16.SpectralModel.locBudgetAt_zero` (`theorem`, L3130)

```lean
theorem DPTheory.Paper16.SpectralModel.locBudgetAt_zero :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n), M.locBudgetAt 0 = ↑d * ↑n
```

### `DPTheory.Paper16.SpectralModel.locBudgetAt_maxWaterLevel` (`theorem`, L3142)

```lean
theorem DPTheory.Paper16.SpectralModel.locBudgetAt_maxWaterLevel :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n), M.locBudgetAt M.maxWaterLevel = 0
```

### `DPTheory.Paper16.SpectralModel.locBudgetAt_continuousOn` (`theorem`, L3160)

```lean
theorem DPTheory.Paper16.SpectralModel.locBudgetAt_continuousOn :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n), ContinuousOn M.locBudgetAt (Set.Ici 0)
```

### `DPTheory.Paper16.SpectralModel.locWaterLevel_exists` (`theorem`, L3184)

```lean
theorem DPTheory.Paper16.SpectralModel.locWaterLevel_exists :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {ρ : ℝ},
  0 < ρ →
    ∃ ν,
      0 ≤ ν ∧
        ν ≤ M.maxWaterLevel ∧
          (2 * ↑n ^ 2 * ρ < ↑d * ↑n ∧ M.locBudgetAt ν = 2 * ↑n ^ 2 * ρ ∨
            ↑d * ↑n ≤ 2 * ↑n ^ 2 * ρ ∧ ν = 0)
```

### `DPTheory.Paper16.SpectralModel.locOptAlloc_mem` (`theorem`, L3213)

```lean
theorem DPTheory.Paper16.SpectralModel.locOptAlloc_mem :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {ρ : ℝ} (hρ : 0 < ρ) (j : Fin d),
  M.locOptAlloc ρ hρ j ∈ Set.Icc 0 ↑n
```

### `DPTheory.Paper16.SpectralModel.locOptAlloc_sum_le` (`theorem`, L3217)

```lean
theorem DPTheory.Paper16.SpectralModel.locOptAlloc_sum_le :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {ρ : ℝ} (hρ : 0 < ρ),
  ∑ j, M.locOptAlloc ρ hρ j ≤ 2 * ↑n ^ 2 * ρ
```

### `DPTheory.Paper16.SpectralModel.locFrontier_optimal` (`theorem`, L3226)

```lean
theorem DPTheory.Paper16.SpectralModel.locFrontier_optimal :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {ρ : ℝ} (hρ : 0 < ρ) (a : Fin d → ℝ),
  (∀ (j : Fin d), a j ∈ Set.Icc 0 ↑n) →
    ∑ j, a j ≤ 2 * ↑n ^ 2 * ρ → M.locFrontier ρ hρ ≤ M.weightedRisk a
```

### `DPTheory.Paper16.SpectralModel.nonDPRisk_le_locFrontier` (`theorem`, L3298)

```lean
theorem DPTheory.Paper16.SpectralModel.nonDPRisk_le_locFrontier :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {ρ : ℝ} (hρ : 0 < ρ),
  M.nonDPRisk ≤ M.locFrontier ρ hρ
```

### `DPTheory.Paper16.SpectralModel.theorem1_linear_relaxation_sandwich` (`theorem`, L3305)

```lean
theorem DPTheory.Paper16.SpectralModel.theorem1_linear_relaxation_sandwich :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {ρ : ℝ} (hρ : 0 < ρ),
  M.locFrontier ρ hρ ≤ M.exactFrontier ρ hρ ∧
    M.exactFrontier ρ hρ ≤ M.locFrontier ρ hρ + M.nonDPRisk ∧
      M.locFrontier ρ hρ + M.nonDPRisk ≤ 2 * M.locFrontier ρ hρ
```

### `DPTheory.Paper16.SpectralModel.theorem1_factor_two_tight` (`theorem`, L3430)

```lean
theorem DPTheory.Paper16.SpectralModel.theorem1_factor_two_tight :
Filter.Tendsto
  (fun n =>
    if h : 1 ≤ n then
      have M := DPTheory.Paper16.SpectralModel.unitScalarModel n h;
      have hρ := ⋯;
      M.exactFrontier (1 / (2 * ↑n)) hρ / M.locFrontier (1 / (2 * ↑n)) hρ
    else 0)
  Filter.atTop (nhds 2)
```

### `DPTheory.Paper16.integral_sq_gaussianReal` (`theorem`, L3581)

```lean
theorem DPTheory.Paper16.integral_sq_gaussianReal :
∀ (m : ℝ) (v : NNReal), ∫ (x : ℝ), x ^ 2 ∂ProbabilityTheory.gaussianReal m v = m ^ 2 + ↑v
```

### `DPTheory.Paper16.integral_sub_sq_gaussianReal` (`theorem`, L3590)

```lean
theorem DPTheory.Paper16.integral_sub_sq_gaussianReal :
∀ (m c : ℝ) (v : NNReal),
  ∫ (x : ℝ), (x - c) ^ 2 ∂ProbabilityTheory.gaussianReal m v = (m - c) ^ 2 + ↑v
```

### `DPTheory.Paper16.integral_affine_sub_sq_gaussianReal` (`theorem`, L3609)

```lean
theorem DPTheory.Paper16.integral_affine_sub_sq_gaussianReal :
∀ (m a b : ℝ) (v : NNReal),
  ∫ (x : ℝ), (a * x - b) ^ 2 ∂ProbabilityTheory.gaussianReal m v = (a * m - b) ^ 2 + a ^ 2 * ↑v
```

### `DPTheory.Paper16.klDiv_gaussianReal_eq` (`theorem`, L3630)

```lean
theorem DPTheory.Paper16.klDiv_gaussianReal_eq :
∀ (m₁ m₂ : ℝ) {v₁ v₂ : NNReal},
  v₁ ≠ 0 →
    v₂ ≠ 0 →
      InformationTheory.klDiv (ProbabilityTheory.gaussianReal m₁ v₁)
          (ProbabilityTheory.gaussianReal m₂ v₂) =
        ENNReal.ofReal (1 / 2 * (↑v₁ / ↑v₂ - 1 - Real.log (↑v₁ / ↑v₂) + (m₁ - m₂) ^ 2 / ↑v₂))
```

### `DPTheory.Paper16.klDiv_map_measurableEquiv` (`theorem`, L3735)

```lean
theorem DPTheory.Paper16.klDiv_map_measurableEquiv :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace α] [inst_1 : MeasurableSpace β]
  (μ ν : MeasureTheory.Measure α) [MeasureTheory.IsFiniteMeasure μ]
  [MeasureTheory.IsFiniteMeasure ν] (e : α ≃ᵐ β),
  InformationTheory.klDiv (MeasureTheory.Measure.map (⇑e) μ) (MeasureTheory.Measure.map (⇑e) ν) =
    InformationTheory.klDiv μ ν
```

### `DPTheory.Paper16.klDiv_compProd_right_eq` (`theorem`, L3746)

```lean
theorem DPTheory.Paper16.klDiv_compProd_right_eq :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace α] [inst_1 : MeasurableSpace β]
  [MeasurableSpace.CountableOrCountablyGenerated α β] (μ : MeasureTheory.Measure α)
  [MeasureTheory.IsFiniteMeasure μ] (κ η : ProbabilityTheory.Kernel α β)
  [ProbabilityTheory.IsMarkovKernel κ] [ProbabilityTheory.IsMarkovKernel η],
  (∀ (x : α), (κ x).AbsolutelyContinuous (η x)) →
    InformationTheory.klDiv (μ.compProd κ) (μ.compProd η) =
      ∫⁻ (x : α), InformationTheory.klDiv (κ x) (η x) ∂μ
```

### `DPTheory.Paper16.gaussianChannel_marginal` (`theorem`, L3776)

```lean
theorem DPTheory.Paper16.gaussianChannel_marginal :
∀ (μZ c₀ c₁ : ℝ) (vZ vη : NNReal),
  ((ProbabilityTheory.gaussianReal μZ vZ).bind fun z =>
      ProbabilityTheory.gaussianReal (c₀ + c₁ * z) vη) =
    ProbabilityTheory.gaussianReal (c₀ + c₁ * μZ) (c₁ ^ 2 * ↑vZ + ↑vη).toNNReal
```

### `DPTheory.Paper16.gaussianReal_ac_gaussianReal` (`theorem`, L3821)

```lean
theorem DPTheory.Paper16.gaussianReal_ac_gaussianReal :
∀ (m₁ m₂ : ℝ) {v₁ v₂ : NNReal},
  v₁ ≠ 0 →
    v₂ ≠ 0 →
      (ProbabilityTheory.gaussianReal m₁ v₁).AbsolutelyContinuous
        (ProbabilityTheory.gaussianReal m₂ v₂)
```

### `DPTheory.Paper16.gaussianChannel_klDiv_eq` (`theorem`, L3830)

```lean
theorem DPTheory.Paper16.gaussianChannel_klDiv_eq :
∀ (μZ c₀ c₁ : ℝ) (vZ : NNReal) {vη : NNReal},
  vη ≠ 0 →
    have κ :=
      { toFun := fun z => ProbabilityTheory.gaussianReal (c₀ + c₁ * z) vη, measurable' := ⋯ };
    have vM := (c₁ ^ 2 * ↑vZ + ↑vη).toNNReal;
    InformationTheory.klDiv ((ProbabilityTheory.gaussianReal μZ vZ).compProd κ)
        ((ProbabilityTheory.gaussianReal μZ vZ).compProd
          (ProbabilityTheory.Kernel.const ℝ (ProbabilityTheory.gaussianReal (c₀ + c₁ * μZ) vM))) =
      ENNReal.ofReal (1 / 2 * Real.log (1 + c₁ ^ 2 * ↑vZ / ↑vη))
```

### `DPTheory.Paper16.klDiv_prod_decoupling` (`theorem`, L3897)

```lean
theorem DPTheory.Paper16.klDiv_prod_decoupling :
∀ {W : Type u_1} {β₁ : Type u_2} {β₂ : Type u_3} [inst : MeasurableSpace W]
  [inst_1 : MeasurableSpace β₁] [inst_2 : MeasurableSpace β₂] [StandardBorelSpace β₁] [Nonempty β₁]
  [StandardBorelSpace β₂] [Nonempty β₂] (μ : MeasureTheory.Measure (W × β₁ × β₂))
  [MeasureTheory.IsProbabilityMeasure μ] (κ₁ : ProbabilityTheory.Kernel W β₁)
  [ProbabilityTheory.IsMarkovKernel κ₁] (κ₂ : ProbabilityTheory.Kernel W β₂)
  [ProbabilityTheory.IsMarkovKernel κ₂],
  InformationTheory.klDiv (MeasureTheory.Measure.map (fun p => (p.1, p.2.1)) μ)
        (μ.fst.compProd κ₁) +
      InformationTheory.klDiv (MeasureTheory.Measure.map (fun p => (p.1, p.2.2)) μ)
        (μ.fst.compProd κ₂) ≤
    InformationTheory.klDiv μ (μ.fst.compProd (κ₁.prod κ₂))
```

### `DPTheory.Paper16.instIsMarkovKernelPiKernel` (`theorem`, L3962)

```lean
theorem DPTheory.Paper16.instIsMarkovKernelPiKernel :
∀ {W : Type u_1} [inst : MeasurableSpace W] {d : ℕ} {β : Type u_2} [inst_1 : MeasurableSpace β]
  (η : Fin d → ProbabilityTheory.Kernel W β)
  [inst_2 : ∀ (j : Fin d), ProbabilityTheory.IsMarkovKernel (η j)],
  ProbabilityTheory.IsMarkovKernel (DPTheory.Paper16.piKernel η)
```

### `DPTheory.Paper16.klDiv_pi_decoupling` (`theorem`, L3968)

```lean
theorem DPTheory.Paper16.klDiv_pi_decoupling :
∀ {W : Type u_1} {β : Type u_2} [inst : MeasurableSpace W] [inst_1 : MeasurableSpace β]
  [StandardBorelSpace β] [Nonempty β] {d : ℕ} (μ : MeasureTheory.Measure (W × (Fin d → β)))
  [MeasureTheory.IsProbabilityMeasure μ] (η : Fin d → ProbabilityTheory.Kernel W β)
  [inst_5 : ∀ (j : Fin d), ProbabilityTheory.IsMarkovKernel (η j)],
  ∑ j,
      InformationTheory.klDiv (MeasureTheory.Measure.map (fun p => (p.1, p.2 j)) μ)
        (μ.fst.compProd (η j)) ≤
    InformationTheory.klDiv μ (μ.fst.compProd (DPTheory.Paper16.piKernel η))
```

### `DPTheory.Paper16.lintegral_pi_prod` (`theorem`, L4037)

```lean
theorem DPTheory.Paper16.lintegral_pi_prod :
∀ {β : Type u_1} [inst : MeasurableSpace β] {d : ℕ} (μ : Fin d → MeasureTheory.Measure β)
  [∀ (j : Fin d), MeasureTheory.SigmaFinite (μ j)] (f : Fin d → β → ENNReal),
  (∀ (j : Fin d), Measurable (f j)) →
    ∫⁻ (z : Fin d → β), ∏ j, f j (z j) ∂MeasureTheory.Measure.pi μ = ∏ j, ∫⁻ (x : β), f j x ∂μ j
```

### `DPTheory.Paper16.integrable_finset_sum_real` (`theorem`, L4069)

```lean
theorem DPTheory.Paper16.integrable_finset_sum_real :
∀ {α : Type u_1} {ι : Type u_2} [inst : MeasurableSpace α] {μ : MeasureTheory.Measure α}
  (s : Finset ι) {f : ι → α → ℝ},
  (∀ i ∈ s, MeasureTheory.Integrable (f i) μ) → MeasureTheory.Integrable (fun x => ∑ i ∈ s, f i x) μ
```

### `DPTheory.Paper16.memLp_finset_sum_real` (`theorem`, L4083)

```lean
theorem DPTheory.Paper16.memLp_finset_sum_real :
∀ {α : Type u_1} {ι : Type u_2} [inst : MeasurableSpace α] {μ : MeasureTheory.Measure α}
  {p : ENNReal} (s : Finset ι) {f : ι → α → ℝ},
  (∀ i ∈ s, MeasureTheory.MemLp (f i) p μ) → MeasureTheory.MemLp (fun x => ∑ i ∈ s, f i x) p μ
```

### `DPTheory.Paper16.integrable_of_measurePreserving` (`theorem`, L4097)

```lean
theorem DPTheory.Paper16.integrable_of_measurePreserving :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace α] [inst_1 : MeasurableSpace β]
  {μ : MeasureTheory.Measure α} {ν : MeasureTheory.Measure β} {g : α → β} {f : β → ℝ},
  MeasureTheory.Integrable f ν →
    MeasureTheory.MeasurePreserving g μ ν → MeasureTheory.Integrable (fun x => f (g x)) μ
```

### `DPTheory.Paper16.measure_pi_map_eval` (`theorem`, L4105)

```lean
theorem DPTheory.Paper16.measure_pi_map_eval :
∀ {ι : Type u_1} {β : Type u_2} [inst : Fintype ι] [inst_1 : MeasurableSpace β]
  (μ : ι → MeasureTheory.Measure β) [∀ (i : ι), MeasureTheory.IsProbabilityMeasure (μ i)] (j : ι),
  MeasureTheory.Measure.map (fun f => f j) (MeasureTheory.Measure.pi μ) = μ j
```

### `DPTheory.Paper16.gaussianReal_pi_map_sum` (`theorem`, L4111)

```lean
theorem DPTheory.Paper16.gaussianReal_pi_map_sum :
∀ (m : ℝ) (v : NNReal) (n : ℕ),
  MeasureTheory.Measure.map (fun x => ∑ i, x i)
      (MeasureTheory.Measure.pi fun x => ProbabilityTheory.gaussianReal m v) =
    ProbabilityTheory.gaussianReal (↑n * m) (↑n * v)
```

### `DPTheory.Paper16.integral_sampleMean_affine_sq` (`theorem`, L4156)

```lean
theorem DPTheory.Paper16.integral_sampleMean_affine_sq :
∀ {n : ℕ},
  1 ≤ n →
    ∀ (m a b : ℝ) (v : NNReal),
      (∫ (x : Fin n → ℝ),
          (a * ((↑n)⁻¹ * ∑ i, x i) - b) ^
            2 ∂MeasureTheory.Measure.pi fun x => ProbabilityTheory.gaussianReal m v) =
        (a * m - b) ^ 2 + a ^ 2 * ↑v / ↑n
```

### `DPTheory.Paper16.measurable_sampleMean` (`theorem`, L4190)

```lean
theorem DPTheory.Paper16.measurable_sampleMean :
∀ {d n : ℕ} (j : Fin d), Measurable fun D => DPTheory.Paper16.sampleMean D j
```

### `DPTheory.Paper16.SpectralModel.fisherNoiseVar_pos` (`theorem`, L4204)

```lean
theorem DPTheory.Paper16.SpectralModel.fisherNoiseVar_pos :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {a : Fin d → ℝ} {j : Fin d},
  0 < a j → a j < ↑n → 0 < M.fisherNoiseVar a j
```

### `DPTheory.Paper16.SpectralModel.instIsProbabilityMeasureFisherCoord` (`theorem`, L4222)

```lean
theorem DPTheory.Paper16.SpectralModel.instIsProbabilityMeasureFisherCoord :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (a : Fin d → ℝ) (j : Fin d)
  (D : Fin n → Fin d → ℝ), MeasureTheory.IsProbabilityMeasure (M.fisherGaussianCoordLaw a j D)
```

### `DPTheory.Paper16.SpectralModel.measurable_fisherGaussianCoordLaw` (`theorem`, L4228)

```lean
theorem DPTheory.Paper16.SpectralModel.measurable_fisherGaussianCoordLaw :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (a : Fin d → ℝ) (j : Fin d),
  Measurable (M.fisherGaussianCoordLaw a j)
```

### `DPTheory.Paper16.SpectralModel.instIsProbabilityMeasureFisherLaw` (`theorem`, L4240)

```lean
theorem DPTheory.Paper16.SpectralModel.instIsProbabilityMeasureFisherLaw :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (a : Fin d → ℝ) (D : Fin n → Fin d → ℝ),
  MeasureTheory.IsProbabilityMeasure (M.fisherGaussianLaw a D)
```

### `DPTheory.Paper16.SpectralModel.instIsMarkovKernelFisher` (`theorem`, L4253)

```lean
theorem DPTheory.Paper16.SpectralModel.instIsMarkovKernelFisher :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (a : Fin d → ℝ),
  ProbabilityTheory.IsMarkovKernel (M.fisherGaussianKernel a)
```

### `DPTheory.Paper16.SpectralModel.measurable_fisherBayesEstimator` (`theorem`, L4263)

```lean
theorem DPTheory.Paper16.SpectralModel.measurable_fisherBayesEstimator :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (a : Fin d → ℝ),
  Measurable (M.fisherBayesEstimator a)
```

### `DPTheory.Paper16.SpectralModel.theorem1_attainability_mse` (`theorem`, L4267)

```lean
theorem DPTheory.Paper16.SpectralModel.theorem1_attainability_mse :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {a : Fin d → ℝ},
  (∀ (j : Fin d), a j ∈ Set.Ico 0 ↑n) →
    ∀ (j : Fin d),
      M.estimatorCoordRisk (M.fisherGaussianKernel a) (M.fisherBayesEstimator a) j =
        M.coordRisk j (a j)
```

### `DPTheory.Paper16.SpectralModel.condMI_eq_compProd_klDiv` (`theorem`, L4519)

```lean
theorem DPTheory.Paper16.SpectralModel.condMI_eq_compProd_klDiv :
∀ {𝓨 : Type u_1} {𝓩 : Type u_2} {𝓜 : Type u_3} [inst : MeasurableSpace 𝓨]
  [inst_1 : MeasurableSpace 𝓩] [inst_2 : MeasurableSpace 𝓜] (μY : MeasureTheory.Measure 𝓨)
  [MeasureTheory.IsProbabilityMeasure μY] (κZ : ProbabilityTheory.Kernel 𝓨 𝓩)
  [ProbabilityTheory.IsMarkovKernel κZ] (κM : ProbabilityTheory.Kernel (𝓨 × 𝓩) 𝓜)
  [ProbabilityTheory.IsMarkovKernel κM],
  DPTheory.Paper16.condMI μY κZ κM =
    InformationTheory.klDiv (μY.compProd (κZ.compProd κM))
      (μY.compProd (κZ.prod ((κZ.compProd κM).map Prod.snd)))
```

### `DPTheory.Paper16.SpectralModel.measure_prod_pi_ext` (`theorem`, L4589)

```lean
theorem DPTheory.Paper16.SpectralModel.measure_prod_pi_ext :
∀ {d : ℕ} (μ ν : MeasureTheory.Measure ((Fin d → ℝ) × (Fin d → ℝ)))
  [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.IsFiniteMeasure ν],
  (∀ (A B : Fin d → Set ℝ),
      (∀ (j : Fin d), MeasurableSet (A j)) →
        (∀ (j : Fin d), MeasurableSet (B j)) →
          μ (Set.univ.pi A ×ˢ Set.univ.pi B) = ν (Set.univ.pi A ×ˢ Set.univ.pi B)) →
    μ = ν
```

### `DPTheory.Paper16.SpectralModel.theorem1_attainability_cmi` (`theorem`, L4656)

```lean
theorem DPTheory.Paper16.SpectralModel.theorem1_attainability_cmi :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {a : Fin d → ℝ},
  (∀ (j : Fin d), a j ∈ Set.Ico 0 ↑n) →
    ∀ (i : Fin n),
      M.condLOOCMI (M.fisherGaussianKernel a) i =
        ENNReal.ofReal (∑ j, DPTheory.Paper16.phiCost n (a j))
```

### `DPTheory.Paper16.SpectralModel.theorem1_attainability_exactFrontier` (`theorem`, L4909)

```lean
theorem DPTheory.Paper16.SpectralModel.theorem1_attainability_exactFrontier :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {ρ : ℝ} (hρ : 0 < ρ),
  M.InAvgCondCMI (M.fisherGaussianKernel (M.exactOptAlloc ρ hρ)) ρ ∧
    M.estimatorWeightedRisk (M.fisherGaussianKernel (M.exactOptAlloc ρ hρ))
        (M.fisherBayesEstimator (M.exactOptAlloc ρ hρ)) =
      M.exactFrontier ρ hρ
```

### `DPTheory.Paper16.measure_pi_withDensity_volume` (`theorem`, L4935)

```lean
theorem DPTheory.Paper16.measure_pi_withDensity_volume :
∀ {k : ℕ} (g : Fin k → ℝ → ENNReal),
  (∀ (i : Fin k), Measurable (g i)) →
    ∀ [∀ (i : Fin k), MeasureTheory.IsProbabilityMeasure (MeasureTheory.volume.withDensity (g i))],
      (MeasureTheory.Measure.pi fun i => MeasureTheory.volume.withDensity (g i)) =
        (MeasureTheory.Measure.pi fun x => MeasureTheory.volume).withDensity fun x => ∏ i, g i (x i)
```

### `DPTheory.Paper16.gaussian_conjugate_pdf_factor` (`theorem`, L4966)

```lean
theorem DPTheory.Paper16.gaussian_conjugate_pdf_factor :
∀ {k : ℕ} {τSq lam : ℝ},
  0 < τSq →
    0 < lam →
      ∀ (θ : ℝ) (x : Fin k → ℝ),
        have vk := (τSq⁻¹ + ↑k * lam)⁻¹;
        have μk := lam * vk * ∑ i, x i;
        have Q := lam / 2 * ∑ i, x i ^ 2 - μk ^ 2 / (2 * vk);
        have C := √(vk / τSq) * (√(2 * Real.pi * lam⁻¹))⁻¹ ^ k * Real.exp (-Q);
        ProbabilityTheory.gaussianPDF 0 τSq.toNNReal θ *
            ∏ i, ProbabilityTheory.gaussianPDF θ lam⁻¹.toNNReal (x i) =
          ENNReal.ofReal C * ProbabilityTheory.gaussianPDF μk vk.toNNReal θ
```

### `DPTheory.Paper16.conjugate_gaussian_posterior_1d` (`theorem`, L5047)

```lean
theorem DPTheory.Paper16.conjugate_gaussian_posterior_1d :
∀ {k : ℕ} {τSq lam : ℝ},
  0 < τSq →
    0 < lam →
      have vk := (τSq⁻¹ + ↑k * lam)⁻¹;
      let μk := fun x => lam * vk * ∑ i, x i;
      have κData :=
        {
          toFun := fun θ =>
            MeasureTheory.Measure.pi fun x => ProbabilityTheory.gaussianReal θ lam⁻¹.toNNReal,
          measurable' := ⋯ };
      have P1D := (ProbabilityTheory.gaussianReal 0 τSq.toNNReal).compProd κData;
      have κPost :=
        { toFun := fun x => ProbabilityTheory.gaussianReal (μk x) vk.toNNReal, measurable' := ⋯ };
      MeasureTheory.Measure.map Prod.swap P1D = P1D.snd.compProd κPost
```

### `DPTheory.Paper16.measure_pi_transpose` (`theorem`, L5222)

```lean
theorem DPTheory.Paper16.measure_pi_transpose :
∀ {n d : ℕ} {β : Type u_1} [inst : MeasurableSpace β] (μ : Fin n → Fin d → MeasureTheory.Measure β)
  [∀ (i : Fin n) (k : Fin d), MeasureTheory.IsProbabilityMeasure (μ i k)],
  MeasureTheory.Measure.map (fun D k i => D i k)
      (MeasureTheory.Measure.pi fun i => MeasureTheory.Measure.pi fun k => μ i k) =
    MeasureTheory.Measure.pi fun k => MeasureTheory.Measure.pi fun i => μ i k
```

### `DPTheory.Paper16.SpectralModel.measurable_postMean` (`theorem`, L5282)

```lean
theorem DPTheory.Paper16.SpectralModel.measurable_postMean :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (j : Fin d), Measurable fun D => M.postMean D j
```

### `DPTheory.Paper16.SpectralModel.postMean_eq_sum` (`theorem`, L5286)

```lean
theorem DPTheory.Paper16.SpectralModel.postMean_eq_sum :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (D : Fin n → Fin d → ℝ) (j : Fin d),
  M.postMean D j = M.lam j * M.postVar n j * ∑ i, D i j
```

### `DPTheory.Paper16.SpectralModel.instIsMarkovKernelFullPost` (`theorem`, L5304)

```lean
theorem DPTheory.Paper16.SpectralModel.instIsMarkovKernelFullPost :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n),
  ProbabilityTheory.IsMarkovKernel M.fullPostKernel
```

### `DPTheory.Paper16.SpectralModel.priorDatasetLaw_swap_eq_posterior` (`theorem`, L5308)

```lean
theorem DPTheory.Paper16.SpectralModel.priorDatasetLaw_swap_eq_posterior :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n),
  MeasureTheory.Measure.map Prod.swap M.priorDatasetLaw =
    M.priorDatasetLaw.snd.compProd M.fullPostKernel
```

### `DPTheory.Paper16.SpectralModel.jointLaw_conjugate_orthog` (`theorem`, L5464)

```lean
theorem DPTheory.Paper16.SpectralModel.jointLaw_conjugate_orthog :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {𝓜 : Type u_1} [inst : MeasurableSpace 𝓜]
  (K : ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) 𝓜) [ProbabilityTheory.IsMarkovKernel K]
  (j : Fin d) {h : (Fin n → Fin d → ℝ) × 𝓜 → ℝ},
  MeasureTheory.MemLp (fun ω => h (ω.1.2, ω.2)) 2 (M.jointLaw K) →
    ∫ (ω : ((Fin d → ℝ) × (Fin n → Fin d → ℝ)) × 𝓜),
        h (ω.1.2, ω.2) * (ω.1.1 j - M.postMean ω.1.2 j) ∂M.jointLaw K =
      0
```

### `DPTheory.Paper16.SpectralModel.jointLaw_conjugate_pythag` (`theorem`, L5615)

```lean
theorem DPTheory.Paper16.SpectralModel.jointLaw_conjugate_pythag :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {𝓜 : Type u_1} [inst : MeasurableSpace 𝓜]
  (K : ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) 𝓜) [ProbabilityTheory.IsMarkovKernel K]
  (j : Fin d) {g : 𝓜 → ℝ},
  MeasureTheory.MemLp (fun ω => g ω.2) 2 (M.jointLaw K) →
    ∫ (ω : ((Fin d → ℝ) × (Fin n → Fin d → ℝ)) × 𝓜), (g ω.2 - ω.1.1 j) ^ 2 ∂M.jointLaw K =
      ∫ (ω : ((Fin d → ℝ) × (Fin n → Fin d → ℝ)) × 𝓜),
          (g ω.2 - M.postMean ω.1.2 j) ^ 2 ∂M.jointLaw K +
        M.postVar n j
```

### `DPTheory.Paper16.SpectralModel.measurable_bayesEstimator` (`theorem`, L5761)

```lean
theorem DPTheory.Paper16.SpectralModel.measurable_bayesEstimator :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {𝓜 : Type u_1} [inst : MeasurableSpace 𝓜]
  (K : ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) 𝓜)
  [inst_1 : ProbabilityTheory.IsMarkovKernel K], Measurable (M.bayesEstimator K)
```

### `DPTheory.Paper16.SpectralModel.theta_memLp_and_sq` (`theorem`, L5773)

```lean
theorem DPTheory.Paper16.SpectralModel.theta_memLp_and_sq :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {𝓜 : Type u_1} [inst : MeasurableSpace 𝓜]
  (K : ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) 𝓜) [ProbabilityTheory.IsMarkovKernel K]
  (j : Fin d),
  MeasureTheory.MemLp (fun ω => ω.1.1 j) 2 (M.jointLaw K) ∧
    ∫ (ω : ((Fin d → ℝ) × (Fin n → Fin d → ℝ)) × 𝓜), ω.1.1 j ^ 2 ∂M.jointLaw K = M.tauSq j
```

### `DPTheory.Paper16.SpectralModel.bayesEstimator_memLp_and_orthog` (`theorem`, L5797)

```lean
theorem DPTheory.Paper16.SpectralModel.bayesEstimator_memLp_and_orthog :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {𝓜 : Type u_1} [inst : MeasurableSpace 𝓜]
  (K : ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) 𝓜) [inst_1 : ProbabilityTheory.IsMarkovKernel K]
  (j : Fin d),
  MeasureTheory.MemLp (fun ω => M.bayesEstimator K ω.2 j) 2 (M.jointLaw K) ∧
    ∀ {g : 𝓜 → ℝ},
      MeasureTheory.MemLp (fun ω => g ω.2) 2 (M.jointLaw K) →
        ∫ (ω : ((Fin d → ℝ) × (Fin n → Fin d → ℝ)) × 𝓜),
            g ω.2 * (ω.1.1 j - M.bayesEstimator K ω.2 j) ∂M.jointLaw K =
          0
```

### `DPTheory.Paper16.SpectralModel.bayesEstimator_risk_identities` (`theorem`, L5905)

```lean
theorem DPTheory.Paper16.SpectralModel.bayesEstimator_risk_identities :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {𝓜 : Type u_1} [inst : MeasurableSpace 𝓜]
  (K : ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) 𝓜) [inst_1 : ProbabilityTheory.IsMarkovKernel K]
  (j : Fin d) {θhat : 𝓜 → Fin d → ℝ},
  MeasureTheory.MemLp (fun ω => θhat ω.2 j) 2 (M.jointLaw K) →
    have rtilde := M.estimatorCoordRisk K (M.bayesEstimator K) j;
    rtilde ≤ M.estimatorCoordRisk K θhat j ∧
      ∫ (ω : ((Fin d → ℝ) × (Fin n → Fin d → ℝ)) × 𝓜), M.bayesEstimator K ω.2 j ^ 2 ∂M.jointLaw K =
          ∫ (ω : ((Fin d → ℝ) × (Fin n → Fin d → ℝ)) × 𝓜),
            M.bayesEstimator K ω.2 j * ω.1.1 j ∂M.jointLaw K ∧
        ∫ (ω : ((Fin d → ℝ) × (Fin n → Fin d → ℝ)) × 𝓜),
              M.bayesEstimator K ω.2 j ^ 2 ∂M.jointLaw K =
            M.tauSq j - rtilde ∧
          M.postVar n j ≤ rtilde ∧ rtilde ≤ M.tauSq j
```

### `DPTheory.Paper16.SpectralModel.jointLaw_conjugate_stein` (`theorem`, L6007)

```lean
theorem DPTheory.Paper16.SpectralModel.jointLaw_conjugate_stein :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {𝓜 : Type u_1} [inst : MeasurableSpace 𝓜]
  (K : ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) 𝓜) [inst_1 : ProbabilityTheory.IsMarkovKernel K]
  (j : Fin d),
  ∫ (ω : ((Fin d → ℝ) × (Fin n → Fin d → ℝ)) × 𝓜),
      M.bayesEstimator K ω.2 j * ∑ i, (ω.1.2 i j - ω.1.1 j) ∂M.jointLaw K =
    (M.lam j * M.tauSq j)⁻¹ *
      ∫ (ω : ((Fin d → ℝ) × (Fin n → Fin d → ℝ)) × 𝓜),
        M.bayesEstimator K ω.2 j * ω.1.1 j ∂M.jointLaw K
```

### `DPTheory.Paper16.SpectralModel.jointLaw_noise_moments` (`theorem`, L6116)

```lean
theorem DPTheory.Paper16.SpectralModel.jointLaw_noise_moments :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {𝓜 : Type u_1} [inst : MeasurableSpace 𝓜]
  (K : ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) 𝓜) [ProbabilityTheory.IsMarkovKernel K]
  (j : Fin d) (i : Fin n),
  have Z := fun ω => ω.1.2 i j - ω.1.1 j;
  have Sminus := fun ω => ∑ k, (ω.1.2 (↑k) j - ω.1.1 j);
  MeasureTheory.MemLp Z 2 (M.jointLaw K) ∧
    MeasureTheory.MemLp Sminus 2 (M.jointLaw K) ∧
      ∫ (ω : ((Fin d → ℝ) × (Fin n → Fin d → ℝ)) × 𝓜), Z ω ^ 2 ∂M.jointLaw K = (M.lam j)⁻¹ ∧
        ∫ (ω : ((Fin d → ℝ) × (Fin n → Fin d → ℝ)) × 𝓜), Z ω * ω.1.1 j ∂M.jointLaw K = 0 ∧
          ∫ (ω : ((Fin d → ℝ) × (Fin n → Fin d → ℝ)) × 𝓜), Z ω * Sminus ω ∂M.jointLaw K = 0 ∧
            ∫ (ω : ((Fin d → ℝ) × (Fin n → Fin d → ℝ)) × 𝓜), ω.1.1 j * Sminus ω ∂M.jointLaw K = 0 ∧
              ∫ (ω : ((Fin d → ℝ) × (Fin n → Fin d → ℝ)) × 𝓜), Sminus ω ^ 2 ∂M.jointLaw K =
                (↑n - 1) * (M.lam j)⁻¹
```

### `DPTheory.Paper16.SpectralModel.condLOOCMI_ge_sum_coord_kl` (`theorem`, L6382)

```lean
theorem DPTheory.Paper16.SpectralModel.condLOOCMI_ge_sum_coord_kl :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {𝓜 : Type u_1} [inst : MeasurableSpace 𝓜]
  (K : ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) 𝓜) [ProbabilityTheory.IsMarkovKernel K]
  (i : Fin n),
  have splitW := fun ω => ((ω.1.1, fun k => ω.1.2 ↑k), ω.2);
  have ηCoord := fun j =>
    { toFun := fun w => ProbabilityTheory.gaussianReal (w.1.1 j) (M.lam j)⁻¹.toNNReal,
      measurable' := ⋯ };
  ∑ j,
      InformationTheory.klDiv
        (MeasureTheory.Measure.map (fun ω => (splitW ω, ω.1.2 i j)) (M.jointLaw K))
        ((MeasureTheory.Measure.map splitW (M.jointLaw K)).compProd (ηCoord j)) ≤
    M.condLOOCMI K i
```

### `DPTheory.Paper16.SpectralModel.theorem1_distortion_vector_converse` (`theorem`, L6531)

```lean
theorem DPTheory.Paper16.SpectralModel.theorem1_distortion_vector_converse :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {𝓜 : Type u_1} [inst : MeasurableSpace 𝓜]
  (K : ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) 𝓜) [ProbabilityTheory.IsMarkovKernel K]
  (θhat : 𝓜 → Fin d → ℝ),
  (∀ (j : Fin d), MeasureTheory.MemLp (fun ω => θhat ω.2 j) 2 (M.jointLaw K)) →
    ∀ {ρ : ℝ},
      0 < ρ →
        M.InAvgCondCMI K ρ →
          (∀ (j : Fin d), M.postVar n j < M.estimatorCoordRisk K θhat j) ∧
            (∀ (j : Fin d), M.effSampleSize j (M.estimatorCoordRisk K θhat j) ∈ Set.Ico 0 ↑n) ∧
              ∑ j, DPTheory.Paper16.phiCost n (M.effSampleSize j (M.estimatorCoordRisk K θhat j)) ≤
                ρ
```

### `DPTheory.Paper16.SpectralModel.theorem1_exact_converse` (`theorem`, L7179)

```lean
theorem DPTheory.Paper16.SpectralModel.theorem1_exact_converse :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {𝓜 : Type u_1} [inst : MeasurableSpace 𝓜]
  (K : ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) 𝓜) [ProbabilityTheory.IsMarkovKernel K]
  (θhat : 𝓜 → Fin d → ℝ),
  (∀ (j : Fin d), MeasureTheory.MemLp (fun ω => θhat ω.2 j) 2 (M.jointLaw K)) →
    ∀ {ρ : ℝ} (hρ : 0 < ρ),
      M.InAvgCondCMI K ρ → M.exactFrontier ρ hρ ≤ M.estimatorWeightedRisk K θhat
```

### `DPTheory.Paper16.SpectralModel.fisherBayesEstimator_memLp` (`theorem`, L7203)

```lean
theorem DPTheory.Paper16.SpectralModel.fisherBayesEstimator_memLp :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (a : Fin d → ℝ),
  (∀ (j : Fin d), a j ∈ Set.Ico 0 ↑n) →
    ∀ (j : Fin d),
      MeasureTheory.MemLp (fun ω => M.fisherBayesEstimator a ω.2 j) 2
        (M.jointLaw (M.fisherGaussianKernel a))
```

### `DPTheory.Paper16.SpectralModel.theorem1_exact_infimum` (`theorem`, L7227)

```lean
theorem DPTheory.Paper16.SpectralModel.theorem1_exact_infimum :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {ρ : ℝ} (hρ : 0 < ρ),
  (∀ {𝓜 : Type} [inst : MeasurableSpace 𝓜] (K : ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) 𝓜)
      [ProbabilityTheory.IsMarkovKernel K] (θhat : 𝓜 → Fin d → ℝ),
      (∀ (j : Fin d), MeasureTheory.MemLp (fun ω => θhat ω.2 j) 2 (M.jointLaw K)) →
        M.InAvgCondCMI K ρ → M.exactFrontier ρ hρ ≤ M.estimatorWeightedRisk K θhat) ∧
    M.InAvgCondCMI (M.fisherGaussianKernel (M.exactOptAlloc ρ hρ)) ρ ∧
      (∀ (j : Fin d),
          MeasureTheory.MemLp (fun ω => M.fisherBayesEstimator (M.exactOptAlloc ρ hρ) ω.2 j) 2
            (M.jointLaw (M.fisherGaussianKernel (M.exactOptAlloc ρ hρ)))) ∧
        M.estimatorWeightedRisk (M.fisherGaussianKernel (M.exactOptAlloc ρ hρ))
            (M.fisherBayesEstimator (M.exactOptAlloc ρ hρ)) =
          M.exactFrontier ρ hρ
```

### `DPTheory.Paper16.SpectralModel.theorem1_exact_infimum_admissible` (`theorem`, L7253)

```lean
theorem DPTheory.Paper16.SpectralModel.theorem1_exact_infimum_admissible :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {ρ : ℝ} (hρ : 0 < ρ),
  (∀ {𝓜 : Type} [inst : MeasurableSpace 𝓜] (K : ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) 𝓜)
      (θhat : 𝓜 → Fin d → ℝ),
      M.AdmissibleCondCMI K θhat ρ → M.exactFrontier ρ hρ ≤ M.estimatorWeightedRisk K θhat) ∧
    M.AdmissibleCondCMI (M.fisherGaussianKernel (M.exactOptAlloc ρ hρ))
        (M.fisherBayesEstimator (M.exactOptAlloc ρ hρ)) ρ ∧
      M.estimatorWeightedRisk (M.fisherGaussianKernel (M.exactOptAlloc ρ hρ))
          (M.fisherBayesEstimator (M.exactOptAlloc ρ hρ)) =
        M.exactFrontier ρ hρ
```

### `DPTheory.Paper16.condMI_congr_disintegration` (`theorem`, L7279)

```lean
theorem DPTheory.Paper16.condMI_congr_disintegration :
∀ {Y : Type u_1} {Z : Type u_2} {𝓜 : Type u_3} [inst : MeasurableSpace Y]
  [inst_1 : MeasurableSpace Z] [inst_2 : MeasurableSpace 𝓜] [inst_3 : StandardBorelSpace Z]
  [inst_4 : Nonempty Z] [MeasurableSpace.CountableOrCountablyGenerated Y Z]
  (ρ : MeasureTheory.Measure (Y × Z)) [inst_6 : MeasureTheory.IsProbabilityMeasure ρ]
  (κ : ProbabilityTheory.Kernel Y Z) [ProbabilityTheory.IsMarkovKernel κ],
  ρ = ρ.fst.compProd κ →
    ∀ (κM : ProbabilityTheory.Kernel (Y × Z) 𝓜) [ProbabilityTheory.IsMarkovKernel κM],
      DPTheory.Paper16.condMI ρ.fst ρ.condKernel κM = DPTheory.Paper16.condMI ρ.fst κ κM
```

### `DPTheory.Paper16.sum_powersetCard_sum_mem` (`theorem`, L7319)

```lean
theorem DPTheory.Paper16.sum_powersetCard_sum_mem :
∀ {n b : ℕ},
  1 ≤ b →
    b ≤ n →
      ∀ (f : Fin n → ℝ),
        ∑ S ∈ Finset.powersetCard b Finset.univ, ∑ i ∈ S, f i = ↑((n - 1).choose (b - 1)) * ∑ i, f i
```

### `DPTheory.Paper16.mul_choose_eq_choose_pred` (`theorem`, L7358)

```lean
theorem DPTheory.Paper16.mul_choose_eq_choose_pred :
∀ {n b : ℕ}, 1 ≤ b → b ≤ n → ↑b * ↑(n.choose b) = ↑n * ↑((n - 1).choose (b - 1))
```

### `DPTheory.Paper16.sum_powersetCard_sum_compl` (`theorem`, L7370)

```lean
theorem DPTheory.Paper16.sum_powersetCard_sum_compl :
∀ {n b : ℕ},
  1 ≤ b →
    b ≤ n →
      ∀ (f : Fin n → ℝ),
        ↑n * ∑ S ∈ Finset.powersetCard b Finset.univ, ∑ i ∈ Sᶜ, f i =
          ↑(n.choose b) * (↑n - ↑b) * ∑ i, f i
```

### `DPTheory.Paper16.SpectralModel.one_add_mul_postVar_eq` (`theorem`, L7424)

```lean
theorem DPTheory.Paper16.SpectralModel.one_add_mul_postVar_eq :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {b : ℕ},
  b ≤ n →
    ∀ (j : Fin d), 1 + ↑b * M.lam j * M.postVar (n - b) j = M.postVar (n - b) j / M.postVar n j
```

### `DPTheory.Paper16.SpectralModel.blockInnovVar_eq_sum` (`theorem`, L7440)

```lean
theorem DPTheory.Paper16.SpectralModel.blockInnovVar_eq_sum :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (b : ℕ) (j : Fin d),
  M.blockInnovVar b j = ↑b ^ 2 * M.postVar (n - b) j + ↑b / M.lam j
```

### `DPTheory.Paper16.SpectralModel.blockInnovVar_eq_ratio` (`theorem`, L7449)

```lean
theorem DPTheory.Paper16.SpectralModel.blockInnovVar_eq_ratio :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {b : ℕ},
  b ≤ n → ∀ (j : Fin d), M.blockInnovVar b j = ↑b * M.postVar (n - b) j / (M.lam j * M.postVar n j)
```

### `DPTheory.Paper16.SpectralModel.blockInnovVar_pos` (`theorem`, L7457)

```lean
theorem DPTheory.Paper16.SpectralModel.blockInnovVar_pos :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {b : ℕ},
  1 ≤ b → ∀ (j : Fin d), 0 < M.blockInnovVar b j
```

### `DPTheory.Paper16.SpectralModel.groupCost_zero` (`theorem`, L7465)

```lean
theorem DPTheory.Paper16.SpectralModel.groupCost_zero :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (b : ℕ) (j : Fin d), M.groupCost b j 0 = 0
```

### `DPTheory.Paper16.SpectralModel.groupCost_nonneg` (`theorem`, L7469)

```lean
theorem DPTheory.Paper16.SpectralModel.groupCost_nonneg :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (b : ℕ) (j : Fin d) {a : ℝ},
  0 ≤ a → a < ↑n → 0 ≤ M.groupCost b j a
```

### `DPTheory.Paper16.SpectralModel.groupCost_mono` (`theorem`, L7480)

```lean
theorem DPTheory.Paper16.SpectralModel.groupCost_mono :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (b : ℕ) (j : Fin d) {a₁ a₂ : ℝ},
  0 ≤ a₁ → a₁ ≤ a₂ → a₂ < ↑n → M.groupCost b j a₁ ≤ M.groupCost b j a₂
```

### `DPTheory.Paper16.SpectralModel.instIsMarkovKernelCoordCondBlock` (`theorem`, L7532)

```lean
theorem DPTheory.Paper16.SpectralModel.instIsMarkovKernelCoordCondBlock :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (S : Finset (Fin n)) (j : Fin d),
  ProbabilityTheory.IsMarkovKernel (M.coordCondBlockKernel S j)
```

### `DPTheory.Paper16.SpectralModel.coordCondBlockKernel_map_innovation` (`theorem`, L7556)

```lean
theorem DPTheory.Paper16.SpectralModel.coordCondBlockKernel_map_innovation :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (S : Finset (Fin n)),
  1 ≤ S.card →
    ∀ (j : Fin d) (Dm : { k // k ∉ S } → Fin d → ℝ),
      have μm := M.lam j * M.postVar (n - S.card) j * ∑ k, Dm k j;
      MeasureTheory.Measure.map (fun x => ∑ k, x k - ↑S.card * μm)
          ((M.coordCondBlockKernel S j) Dm) =
        ProbabilityTheory.gaussianReal 0 (M.blockInnovVar S.card j).toNNReal
```

### `DPTheory.Paper16.SpectralModel.groupBlock_disintegration` (`theorem`, L7666)

```lean
theorem DPTheory.Paper16.SpectralModel.groupBlock_disintegration :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (S : Finset (Fin n)),
  have fsplit := fun D => (fun k => D ↑k, fun k => D ↑k);
  have Psplit :=
    MeasureTheory.Measure.map fsplit (MeasureTheory.Measure.map Prod.snd M.priorDatasetLaw);
  have eTrans :=
    { toFun := fun x j k => x k j, invFun := fun y k j => y j k, left_inv := ⋯, right_inv := ⋯,
      measurable_toFun := ⋯, measurable_invFun := ⋯ };
  Psplit =
    Psplit.fst.compProd
      ((DPTheory.Paper16.piKernel fun j => M.coordCondBlockKernel S j).map ⇑eTrans.symm)
```

### `DPTheory.Paper16.SpectralModel.groupSubsetCMI_ge_sum_innov_kl` (`theorem`, L8212)

```lean
theorem DPTheory.Paper16.SpectralModel.groupSubsetCMI_ge_sum_innov_kl :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {𝓜 : Type u_1} [inst : MeasurableSpace 𝓜]
  (K : ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) 𝓜) [ProbabilityTheory.IsMarkovKernel K]
  (S : Finset (Fin n)),
  1 ≤ S.card →
    have splitM := fun ω => (fun k => ω.1.2 ↑k, ω.2);
    ∑ j,
        InformationTheory.klDiv
          (MeasureTheory.Measure.map (fun ω => (splitM ω, M.blockInnovation S ω.1.2 j))
            (M.jointLaw K))
          ((MeasureTheory.Measure.map splitM (M.jointLaw K)).prod
            (ProbabilityTheory.gaussianReal 0 (M.blockInnovVar S.card j).toNNReal)) ≤
      M.groupSubsetCMI K S
```

### `DPTheory.Paper16.SpectralModel.jointLaw_block_moments` (`theorem`, L8410)

```lean
theorem DPTheory.Paper16.SpectralModel.jointLaw_block_moments :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {𝓜 : Type u_1} [inst : MeasurableSpace 𝓜]
  (K : ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) 𝓜) [ProbabilityTheory.IsMarkovKernel K]
  (S : Finset (Fin n)),
  1 ≤ S.card →
    ∀ (j : Fin d),
      have W := fun ω => M.blockInnovation S ω.1.2 j;
      have muS := fun ω => M.subsetPostMean S ω.1.2 j;
      MeasureTheory.MemLp W 2 (M.jointLaw K) ∧
        MeasureTheory.MemLp muS 2 (M.jointLaw K) ∧
          ∫ (ω : ((Fin d → ℝ) × (Fin n → Fin d → ℝ)) × 𝓜), W ω ^ 2 ∂M.jointLaw K =
              M.blockInnovVar S.card j ∧
            ∫ (ω : ((Fin d → ℝ) × (Fin n → Fin d → ℝ)) × 𝓜), W ω * muS ω ∂M.jointLaw K = 0 ∧
              ∫ (ω : ((Fin d → ℝ) × (Fin n → Fin d → ℝ)) × 𝓜), muS ω ^ 2 ∂M.jointLaw K =
                M.tauSq j - M.postVar (n - S.card) j
```

### `DPTheory.Paper16.SpectralModel.theorem2_finite_group_cmi_strict_floor` (`theorem`, L8753)

```lean
theorem DPTheory.Paper16.SpectralModel.theorem2_finite_group_cmi_strict_floor :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {𝓜 : Type u_1} [inst : MeasurableSpace 𝓜]
  (K : ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) 𝓜) [ProbabilityTheory.IsMarkovKernel K]
  (θhat : 𝓜 → Fin d → ℝ),
  (∀ (j : Fin d), MeasureTheory.MemLp (fun ω => θhat ω.2 j) 2 (M.jointLaw K)) →
    ∀ {b : ℕ},
      1 ≤ b →
        b ≤ n →
          M.avgGroupCMI K b ≠ ⊤ →
            (∀ (j : Fin d), M.postVar n j < M.estimatorCoordRisk K θhat j) ∧
              ∀ (j : Fin d), M.effSampleSize j (M.estimatorCoordRisk K θhat j) ∈ Set.Ico 0 ↑n
```

### `DPTheory.Paper16.SpectralModel.theorem2_group_cmi_converse` (`theorem`, L8933)

```lean
theorem DPTheory.Paper16.SpectralModel.theorem2_group_cmi_converse :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {𝓜 : Type u_1} [inst : MeasurableSpace 𝓜]
  (K : ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) 𝓜) [ProbabilityTheory.IsMarkovKernel K]
  (θhat : 𝓜 → Fin d → ℝ),
  (∀ (j : Fin d), MeasureTheory.MemLp (fun ω => θhat ω.2 j) 2 (M.jointLaw K)) →
    ∀ {b : ℕ},
      1 ≤ b →
        b ≤ n →
          ENNReal.ofReal
              (M.groupFrontierCost b fun j => M.effSampleSize j (M.estimatorCoordRisk K θhat j)) ≤
            M.avgGroupCMI K b
```

### `DPTheory.Paper16.SpectralModel.theorem2_group_cmi_attainability` (`theorem`, L9611)

```lean
theorem DPTheory.Paper16.SpectralModel.theorem2_group_cmi_attainability :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (a : Fin d → ℝ),
  (∀ (j : Fin d), a j ∈ Set.Ico 0 ↑n) →
    ∀ (S : Finset (Fin n)),
      1 ≤ S.card →
        M.groupSubsetCMI (M.fisherGaussianKernel a) S =
          ENNReal.ofReal (M.groupFrontierCost S.card a)
```

### `DPTheory.Paper16.SpectralModel.theorem2_avg_group_cmi_attainability` (`theorem`, L10081)

```lean
theorem DPTheory.Paper16.SpectralModel.theorem2_avg_group_cmi_attainability :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (a : Fin d → ℝ),
  (∀ (j : Fin d), a j ∈ Set.Ico 0 ↑n) →
    ∀ {b : ℕ},
      1 ≤ b →
        b ≤ n →
          M.avgGroupCMI (M.fisherGaussianKernel a) b = ENNReal.ofReal (M.groupFrontierCost b a)
```

### `DPTheory.Paper16.SpectralModel.theorem2_simultaneous_all_subset_attainability` (`theorem`, L10098)

```lean
theorem DPTheory.Paper16.SpectralModel.theorem2_simultaneous_all_subset_attainability :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (a : Fin d → ℝ),
  (∀ (j : Fin d), a j ∈ Set.Ico 0 ↑n) →
    (∀ (j : Fin d),
        M.estimatorCoordRisk (M.fisherGaussianKernel a) (M.fisherBayesEstimator a) j =
          M.coordRisk j (a j)) ∧
      ∀ (b : ℕ),
        1 ≤ b →
          b ≤ n →
            M.avgGroupCMI (M.fisherGaussianKernel a) b = ENNReal.ofReal (M.groupFrontierCost b a) ∧
              ∀ (S : Finset (Fin n)),
                S.card = b →
                  M.groupSubsetCMI (M.fisherGaussianKernel a) S =
                    ENNReal.ofReal (M.groupFrontierCost b a)
```

### `DPTheory.Paper16.SpectralModel.corollary1_zcdp_group_hierarchy` (`theorem`, L10114)

```lean
theorem DPTheory.Paper16.SpectralModel.corollary1_zcdp_group_hierarchy :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {𝓜 : Type u_1} [inst : MeasurableSpace 𝓜]
  (K : ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) 𝓜) [ProbabilityTheory.IsMarkovKernel K] {ρ : ℝ},
  DPTheory.ProbZCDP (fun D => K D) DPTheory.HammingAdj ρ →
    ∀ (θhat : 𝓜 → Fin d → ℝ),
      (∀ (j : Fin d), MeasureTheory.MemLp (fun ω => θhat ω.2 j) 2 (M.jointLaw K)) →
        ∀ {b : ℕ},
          1 ≤ b →
            b ≤ n →
              ∀
                [∀ (S : Finset (Fin n)),
                    MeasurableSpace.CountableOrCountablyGenerated
                      ((({ k // k ∉ S } → Fin d → ℝ) × (↥S → Fin d → ℝ)) × (↥S → Fin d → ℝ)) 𝓜],
                ENNReal.ofReal
                      (M.groupFrontierCost b fun j =>
                        M.effSampleSize j (M.estimatorCoordRisk K θhat j)) ≤
                    M.avgGroupCMI K b ∧
                  M.avgGroupCMI K b ≤ ENNReal.ofReal (↑b ^ 2 * ρ)
```

### `DPTheory.Paper16.SpectralModel.corollary1_indirect_rd_identity` (`theorem`, L10147)

```lean
theorem DPTheory.Paper16.SpectralModel.corollary1_indirect_rd_identity :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (j : Fin d) {r : ℝ},
  M.postVar n j < r →
    have rbar := min r (M.tauSq j);
    have a := M.effSampleSize j r;
    1 + ↑n * (1 + ↑n * M.lam j * M.postVar 0 j) * a / (↑n * (↑n - a)) =
      (M.tauSq j - M.postVar n j) / (rbar - M.postVar n j)
```

### `DPTheory.Paper16.SpectralModel.corollary1_indirect_rd_floor` (`theorem`, L10184)

```lean
theorem DPTheory.Paper16.SpectralModel.corollary1_indirect_rd_floor :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {𝓜 : Type u_1} [inst : MeasurableSpace 𝓜]
  (K : ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) 𝓜) [ProbabilityTheory.IsMarkovKernel K] {ρ : ℝ},
  0 ≤ ρ →
    DPTheory.ProbZCDP (fun D => K D) DPTheory.HammingAdj ρ →
      ∀ (θhat : 𝓜 → Fin d → ℝ),
        (∀ (j : Fin d), MeasureTheory.MemLp (fun ω => θhat ω.2 j) 2 (M.jointLaw K)) →
          ∀
            [∀ (S : Finset (Fin n)),
                MeasurableSpace.CountableOrCountablyGenerated
                  ((({ k // k ∉ S } → Fin d → ℝ) × (↥S → Fin d → ℝ)) × (↥S → Fin d → ℝ)) 𝓜],
            (∀ (j : Fin d), M.postVar n j < M.estimatorCoordRisk K θhat j) ∧
              1 / 2 *
                  ∑ j,
                    Real.log
                      ((M.tauSq j - M.postVar n j) /
                        (min (M.estimatorCoordRisk K θhat j) (M.tauSq j) - M.postVar n j)) ≤
                ↑n ^ 2 * ρ
```

### `DPTheory.Paper16.SpectralModel.corollary1_strictly_dominates_classical_rd` (`theorem`, L10343)

```lean
theorem DPTheory.Paper16.SpectralModel.corollary1_strictly_dominates_classical_rd :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (r : Fin d → ℝ),
  (∀ (j : Fin d), M.postVar n j < r j) →
    (∃ j₀, min (r j₀) (M.tauSq j₀) < M.tauSq j₀) →
      1 / 2 * ∑ j, Real.log (M.tauSq j / min (r j) (M.tauSq j)) <
        1 / 2 *
          ∑ j, Real.log ((M.tauSq j - M.postVar n j) / (min (r j) (M.tauSq j) - M.postVar n j))
```

### `DPTheory.Paper16.SpectralModel.mul_lam_postVar_lt_inv_n` (`theorem`, L10404)

```lean
theorem DPTheory.Paper16.SpectralModel.mul_lam_postVar_lt_inv_n :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (j : Fin d), ↑n * (M.lam j * M.postVar n j) < 1
```

### `DPTheory.Paper16.SpectralModel.one_sub_b_lam_postVar_pos` (`theorem`, L10415)

```lean
theorem DPTheory.Paper16.SpectralModel.one_sub_b_lam_postVar_pos :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (j : Fin d) {b : ℝ},
  b ≤ ↑n → 0 < 1 - b * (M.lam j * M.postVar n j)
```

### `DPTheory.Paper16.SpectralModel.normalizedGroupBound_eq_nat` (`theorem`, L10424)

```lean
theorem DPTheory.Paper16.SpectralModel.normalizedGroupBound_eq_nat :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {b : ℕ},
  1 ≤ b →
    b ≤ n →
      ∀ {a : Fin d → ℝ},
        (∀ (j : Fin d), 0 ≤ a j) →
          (∀ (j : Fin d), a j < ↑n) → M.normalizedGroupBound a ↑b = M.groupFrontierCost b a / ↑b ^ 2
```

### `DPTheory.Paper16.SpectralModel.log_ratio_eq_integral` (`theorem`, L10467)

```lean
theorem DPTheory.Paper16.SpectralModel.log_ratio_eq_integral :
∀ {b s q : ℝ},
  0 < b →
    0 ≤ q →
      0 < 1 - b * s →
        1 / b ^ 2 * Real.log ((1 + b * (q - s)) / (1 - b * s)) =
          ∫ (x : ℝ) in -s..q - s, (b * (1 + b * x))⁻¹
```

### `DPTheory.Paper16.SpectralModel.inv_mul_linear_strictConvexOn` (`theorem`, L10502)

```lean
theorem DPTheory.Paper16.SpectralModel.inv_mul_linear_strictConvexOn :
∀ {x : ℝ} {n : ℕ},
  (∀ b ∈ Set.Icc 1 ↑n, 0 < 1 + b * x) → StrictConvexOn ℝ (Set.Icc 1 ↑n) fun b => (b * (1 + b * x))⁻¹
```

### `DPTheory.Paper16.SpectralModel.proposition1_endpoint_convex` (`theorem`, L10570)

```lean
theorem DPTheory.Paper16.SpectralModel.proposition1_endpoint_convex :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {a : Fin d → ℝ},
  (∀ (j : Fin d), 0 ≤ a j) →
    (∀ (j : Fin d), a j < ↑n) → ConvexOn ℝ (Set.Icc 1 ↑n) (M.normalizedGroupBound a)
```

### `DPTheory.Paper16.SpectralModel.proposition1_endpoint_strictConvex` (`theorem`, L10650)

```lean
theorem DPTheory.Paper16.SpectralModel.proposition1_endpoint_strictConvex :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {a : Fin d → ℝ},
  (∀ (j : Fin d), 0 ≤ a j) →
    (∀ (j : Fin d), a j < ↑n) →
      (∃ j₀, 0 < a j₀) → StrictConvexOn ℝ (Set.Icc 1 ↑n) (M.normalizedGroupBound a)
```

### `DPTheory.Paper16.SpectralModel.proposition1_endpoint_dominance` (`theorem`, L10778)

```lean
theorem DPTheory.Paper16.SpectralModel.proposition1_endpoint_dominance :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {a : Fin d → ℝ},
  (∀ (j : Fin d), 0 ≤ a j) →
    (∀ (j : Fin d), a j < ↑n) →
      ∀ {b : ℝ},
        1 ≤ b →
          b ≤ ↑n →
            M.normalizedGroupBound a b ≤
              max (M.normalizedGroupBound a 1) (M.normalizedGroupBound a ↑n)
```

### `DPTheory.Paper16.SpectralModel.proposition1_F1_strictly_dominates_cond_cmi` (`theorem`, L10811)

```lean
theorem DPTheory.Paper16.SpectralModel.proposition1_F1_strictly_dominates_cond_cmi :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {a : Fin d → ℝ},
  (∀ (j : Fin d), 0 ≤ a j) →
    (∀ (j : Fin d), a j < ↑n) →
      (∃ j₀, 0 < a j₀) → ∑ j, DPTheory.Paper16.phiCost n (a j) < M.normalizedGroupBound a 1
```

### `DPTheory.Paper16.SpectralModel.proposition1_linear_group_endpoint_dominance` (`theorem`, L10853)

```lean
theorem DPTheory.Paper16.SpectralModel.proposition1_linear_group_endpoint_dominance :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {a : Fin d → ℝ},
  (∀ (j : Fin d), 0 ≤ a j) →
    (∀ (j : Fin d), a j < ↑n) →
      ∀ {b : ℝ},
        1 ≤ b →
          b ≤ ↑n →
            b * M.normalizedGroupBound a b ≤
              max (1 * M.normalizedGroupBound a 1) (↑n * M.normalizedGroupBound a ↑n)
```

### `DPTheory.Paper16.SpectralModel.gaussianReal_fourth_moment` (`theorem`, L11006)

```lean
theorem DPTheory.Paper16.SpectralModel.gaussianReal_fourth_moment :
∫ (x : ℝ), x ^ 4 ∂ProbabilityTheory.gaussianReal 0 1 = 3
```

### `DPTheory.Paper16.SpectralModel.prop2RateFn_strictMonoOn` (`theorem`, L11116)

```lean
theorem DPTheory.Paper16.SpectralModel.prop2RateFn_strictMonoOn :
StrictMonoOn DPTheory.Paper16.SpectralModel.prop2RateFn (Set.Ico 0 1)
```

### `DPTheory.Paper16.SpectralModel.prop2_hMax_exists_unique` (`theorem`, L11128)

```lean
theorem DPTheory.Paper16.SpectralModel.prop2_hMax_exists_unique :
∀ {ρ : ℝ},
  0 < ρ →
    ∃! h, h ∈ Set.Ioo 0 (1 - Real.exp (-2 * ρ)) ∧ DPTheory.Paper16.SpectralModel.prop2RateFn h = ρ
```

### `DPTheory.Paper16.SpectralModel.prop2HMax_spec` (`theorem`, L11169)

```lean
theorem DPTheory.Paper16.SpectralModel.prop2HMax_spec :
∀ {ρ : ℝ},
  0 < ρ →
    DPTheory.Paper16.SpectralModel.prop2HMax ρ ∈ Set.Ioo 0 (1 - Real.exp (-2 * ρ)) ∧
      DPTheory.Paper16.SpectralModel.prop2RateFn (DPTheory.Paper16.SpectralModel.prop2HMax ρ) = ρ
```

### `DPTheory.Paper16.SpectralModel.scalar_priorDatasetLaw_map_Xtilde` (`theorem`, L11175)

```lean
theorem DPTheory.Paper16.SpectralModel.scalar_priorDatasetLaw_map_Xtilde :
∀ (M : DPTheory.Paper16.SpectralModel 1 1),
  have σX := √(M.tauSq 0 + (M.lam 0)⁻¹);
  MeasureTheory.Measure.map (fun p => p.2 0 0 / σX) M.priorDatasetLaw =
    ProbabilityTheory.gaussianReal 0 1
```

### `DPTheory.Paper16.SpectralModel.proposition2_symmetrized_kl_bound` (`theorem`, L11245)

```lean
theorem DPTheory.Paper16.SpectralModel.proposition2_symmetrized_kl_bound :
∀ (M : DPTheory.Paper16.SpectralModel 1 1) {𝓜 : Type u_1} [inst : MeasurableSpace 𝓜]
  [MeasurableSpace.CountablyGenerated 𝓜] (K : ProbabilityTheory.Kernel (Fin 1 → Fin 1 → ℝ) 𝓜)
  [ProbabilityTheory.IsMarkovKernel K] {ρ : ℝ},
  DPTheory.ProbZCDP (fun D => K D) DPTheory.HammingAdj ρ →
    have σX := √(M.tauSq 0 + (M.lam 0)⁻¹);
    have P := MeasureTheory.Measure.map (fun ω => (ω.1.2 0 0 / σX, ω.2)) (M.jointLaw K);
    have Q := P.fst.prod P.snd;
    InformationTheory.klDiv P Q + InformationTheory.klDiv Q P ≤ ENNReal.ofReal ρ
```

### `DPTheory.Paper16.SpectralModel.proposition2_n1_strict_looseness` (`theorem`, L11846)

```lean
theorem DPTheory.Paper16.SpectralModel.proposition2_n1_strict_looseness :
∀ (M : DPTheory.Paper16.SpectralModel 1 1) {𝓜 : Type u_1} [inst : MeasurableSpace 𝓜]
  [MeasurableSpace.CountablyGenerated 𝓜] (K : ProbabilityTheory.Kernel (Fin 1 → Fin 1 → ℝ) 𝓜)
  [inst_2 : ProbabilityTheory.IsMarkovKernel K] {ρ : ℝ},
  0 < ρ →
    DPTheory.ProbZCDP (fun D => K D) DPTheory.HammingAdj ρ →
      ∀ (θhat : 𝓜 → Fin 1 → ℝ),
        Measurable θhat →
          MeasureTheory.MemLp (fun ω => θhat ω.2 0) 2 (M.jointLaw K) →
            have σX := √(M.tauSq 0 + (M.lam 0)⁻¹);
            let P := MeasureTheory.Measure.map (fun ω => (ω.1.2 0 0 / σX, ω.2)) (M.jointLaw K);
            have H := fun m => ∫ (x : ℝ), x ∂(MeasureTheory.Measure.map Prod.swap P).condKernel m;
            have h := ∫ (m : 𝓜), H m ^ 2 ∂P.snd;
            0 ≤ h ∧
              h < 1 ∧
                -(1 / 2) * Real.log (1 - h) + h ^ 4 / 32 ≤ ρ ∧
                  h ≤ DPTheory.Paper16.SpectralModel.prop2HMax ρ ∧
                    M.tauSq 0 -
                          (M.tauSq 0 - M.postVar 1 0) * DPTheory.Paper16.SpectralModel.prop2HMax ρ ≤
                        M.estimatorCoordRisk K θhat 0 ∧
                      M.postVar 1 0 + (M.tauSq 0 - M.postVar 1 0) * Real.exp (-2 * ρ) <
                        M.tauSq 0 -
                          (M.tauSq 0 - M.postVar 1 0) * DPTheory.Paper16.SpectralModel.prop2HMax ρ
```

### `DPTheory.Paper16.gaussianReal_exp_sq_mgf` (`theorem`, L12035)

```lean
theorem DPTheory.Paper16.gaussianReal_exp_sq_mgf :
∀ {s : ℝ},
  2 * s < 1 →
    ∫⁻ (x : ℝ), ENNReal.ofReal (Real.exp (s * x ^ 2)) ∂ProbabilityTheory.gaussianReal 0 1 =
      ENNReal.ofReal (√(1 - 2 * s))⁻¹
```

### `DPTheory.Paper16.neg_half_log_one_sub_le` (`theorem`, L12065)

```lean
theorem DPTheory.Paper16.neg_half_log_one_sub_le :
∀ {u : ℝ}, 0 ≤ u → u < 1 → -(1 / 2) * Real.log (1 - u) - u / 2 ≤ u ^ 2 / (4 * (1 - u))
```

### `DPTheory.Paper16.lemmaA1_weighted_chi2_tail` (`theorem`, L12107)

```lean
theorem DPTheory.Paper16.lemmaA1_weighted_chi2_tail :
∀ {m : ℕ} (v : Fin m → ℝ),
  (∀ (j : Fin m), 0 ≤ v j) →
    0 < ∑ j, v j →
      ∀ {t : ℝ},
        0 < t →
          (MeasureTheory.Measure.pi fun x => ProbabilityTheory.gaussianReal 0 1)
              {g | (∑ j, v j) * (1 + √(2 * t)) ^ 2 ≤ ∑ j, v j * g j ^ 2} ≤
            ENNReal.ofReal (Real.exp (-t))
```

### `DPTheory.Paper16.lemmaA2_gibbs_probZCDP` (`theorem`, L12236)

```lean
theorem DPTheory.Paper16.lemmaA2_gibbs_probZCDP :
∀ {n : ℕ},
  0 < n →
    ∀ {𝒳 : Type u_1} {𝓤 : Type u_2} [inst : DecidableEq 𝒳] [inst_1 : Fintype 𝓤]
      [inst_2 : Nonempty 𝓤] [inst_3 : MeasurableSpace 𝓤] [DiscreteMeasurableSpace 𝓤]
      (s : 𝒳 → 𝓤 → ℝ),
      (∀ (x : 𝒳) (u : 𝓤), 0 ≤ s x u ∧ s x u ≤ 1) →
        ∀ {η : ℝ},
          0 < η →
            DPTheory.ProbZCDP (fun D => (DPTheory.Paper16.gibbsPMF s η D).toMeasure)
              DPTheory.HammingAdj (η ^ 2 / (2 * ↑n ^ 2))
```

### `DPTheory.Paper16.stdNormalPDF_pos` (`theorem`, L12476)

```lean
theorem DPTheory.Paper16.stdNormalPDF_pos :
∀ (z : ℝ), 0 < DPTheory.Paper16.stdNormalPDF z
```

### `DPTheory.Paper16.stdNormalPDF_eq_gaussianPDF_toReal` (`theorem`, L12479)

```lean
theorem DPTheory.Paper16.stdNormalPDF_eq_gaussianPDF_toReal :
∀ (z : ℝ), DPTheory.Paper16.stdNormalPDF z = (ProbabilityTheory.gaussianPDF 0 1 z).toReal
```

### `DPTheory.Paper16.one_sub_stdNormalCDF_eq` (`theorem`, L12485)

```lean
theorem DPTheory.Paper16.one_sub_stdNormalCDF_eq :
∀ (B : ℝ),
  1 - DPTheory.Paper16.stdNormalCDF B = ((ProbabilityTheory.gaussianReal 0 1) (Set.Ioi B)).toReal
```

### `DPTheory.Paper16.boxProj_mem` (`theorem`, L12492)

```lean
theorem DPTheory.Paper16.boxProj_mem :
∀ {a b x : ℝ}, a ≤ b → a ≤ DPTheory.Paper16.boxProj a b x ∧ DPTheory.Paper16.boxProj a b x ≤ b
```

### `DPTheory.Paper16.boxProj_abs_le` (`theorem`, L12496)

```lean
theorem DPTheory.Paper16.boxProj_abs_le :
∀ {r x : ℝ}, 0 ≤ r → |DPTheory.Paper16.boxProj (-r) r x| ≤ r
```

### `DPTheory.Paper16.boxProj_contraction` (`theorem`, L12500)

```lean
theorem DPTheory.Paper16.boxProj_contraction :
∀ {a b x y : ℝ}, a ≤ y → y ≤ b → |DPTheory.Paper16.boxProj a b x - y| ≤ |x - y|
```

### `DPTheory.Paper16.measurable_boxProj` (`theorem`, L12517)

```lean
theorem DPTheory.Paper16.measurable_boxProj :
∀ (a b : ℝ), Measurable (DPTheory.Paper16.boxProj a b)
```

### `DPTheory.Paper16.measurable_clipBall` (`theorem`, L12520)

```lean
theorem DPTheory.Paper16.measurable_clipBall :
∀ {m : ℕ} (C : ℝ), Measurable (DPTheory.Paper16.clipBall C)
```

### `DPTheory.Paper16.clipBall_norm_sq_le` (`theorem`, L12529)

```lean
theorem DPTheory.Paper16.clipBall_norm_sq_le :
∀ {m : ℕ} {C : ℝ}, 0 ≤ C → ∀ (z : Fin m → ℝ), ∑ j, DPTheory.Paper16.clipBall C z j ^ 2 ≤ C ^ 2
```

### `DPTheory.Paper16.clipBall_eq_self` (`theorem`, L12546)

```lean
theorem DPTheory.Paper16.clipBall_eq_self :
∀ {m : ℕ} {C : ℝ},
  0 ≤ C → ∀ {z : Fin m → ℝ}, ∑ j, z j ^ 2 ≤ C ^ 2 → DPTheory.Paper16.clipBall C z = z
```

### `DPTheory.Paper16.clipBall_sub_norm_sq_le` (`theorem`, L12555)

```lean
theorem DPTheory.Paper16.clipBall_sub_norm_sq_le :
∀ {m : ℕ} {C : ℝ},
  0 ≤ C →
    ∀ (z₁ z₂ : Fin m → ℝ),
      ∑ j, (DPTheory.Paper16.clipBall C z₁ j - DPTheory.Paper16.clipBall C z₂ j) ^ 2 ≤ 4 * C ^ 2
```

### `DPTheory.Paper16.gaussianReal_exp_mul_mgf` (`theorem`, L12567)

```lean
theorem DPTheory.Paper16.gaussianReal_exp_mul_mgf :
∀ (t : ℝ),
  ∫⁻ (x : ℝ), ENNReal.ofReal (Real.exp (t * x)) ∂ProbabilityTheory.gaussianReal 0 1 =
    ENNReal.ofReal (Real.exp (t ^ 2 / 2))
```

### `DPTheory.Paper16.gaussianReal_tail_ge_le_exp` (`theorem`, L12598)

```lean
theorem DPTheory.Paper16.gaussianReal_tail_ge_le_exp :
∀ {B : ℝ},
  0 ≤ B → (ProbabilityTheory.gaussianReal 0 1) {z | B ≤ z} ≤ ENNReal.ofReal (Real.exp (-B ^ 2 / 2))
```

### `DPTheory.Paper16.gaussianReal_abs_tail_le` (`theorem`, L12622)

```lean
theorem DPTheory.Paper16.gaussianReal_abs_tail_le :
∀ {v t : ℝ},
  0 < v →
    0 ≤ t →
      (ProbabilityTheory.gaussianReal 0 v.toNNReal) {z | t ≤ |z|} ≤
        ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * v)))
```

### `DPTheory.Paper16.measurable_gaussianReal_comp` (`theorem`, L12684)

```lean
theorem DPTheory.Paper16.measurable_gaussianReal_comp :
∀ {α : Type u_1} [inst : MeasurableSpace α] (f : α → ℝ),
  Measurable f → ∀ (v : NNReal), Measurable fun x => ProbabilityTheory.gaussianReal (f x) v
```

### `DPTheory.Paper16.gaussianVecKernel_isMarkov` (`theorem`, L12700)

```lean
theorem DPTheory.Paper16.gaussianVecKernel_isMarkov :
∀ {α : Type u_1} {k : ℕ} [inst : MeasurableSpace α] (q : α → Fin k → ℝ) (v : Fin k → NNReal)
  (hq : ∀ (j : Fin k), Measurable fun x => q x j),
  ProbabilityTheory.IsMarkovKernel (DPTheory.Paper16.gaussianVecKernel q v hq)
```

### `DPTheory.Paper16.gaussianReal_tail_sq_identities` (`theorem`, L12706)

```lean
theorem DPTheory.Paper16.gaussianReal_tail_sq_identities :
∀ {B : ℝ},
  0 < B →
    ∫ (z : ℝ) in Set.Ioi B, z ^ 2 ∂ProbabilityTheory.gaussianReal 0 1 =
        B * DPTheory.Paper16.stdNormalPDF B + (1 - DPTheory.Paper16.stdNormalCDF B) ∧
      ∫ (z : ℝ) in {z | B < |z|}, z ^ 2 ∂ProbabilityTheory.gaussianReal 0 1 =
          2 * (B * DPTheory.Paper16.stdNormalPDF B + (1 - DPTheory.Paper16.stdNormalCDF B)) ∧
        B * DPTheory.Paper16.stdNormalPDF B + (1 - DPTheory.Paper16.stdNormalCDF B) ≤
          (B + B⁻¹) / √(2 * Real.pi) * Real.exp (-B ^ 2 / 2)
```

### `DPTheory.Paper16.hoeffding_bernoulli_mgf` (`theorem`, L12897)

```lean
theorem DPTheory.Paper16.hoeffding_bernoulli_mgf :
∀ {p : ℝ}, 0 ≤ p → p ≤ 1 → ∀ (t : ℝ), 1 - p + p * Real.exp t ≤ Real.exp (t * p + t ^ 2 / 8)
```

### `DPTheory.Paper16.hoeffding_bernoulli_tail` (`theorem`, L12964)

```lean
theorem DPTheory.Paper16.hoeffding_bernoulli_tail :
∀ {n : ℕ} {α : Type u_1} [inst : MeasurableSpace α] (μ : MeasureTheory.Measure α)
  [MeasureTheory.IsProbabilityMeasure μ] {E : Set α},
  MeasurableSet E →
    ∀ {ε : ℝ},
      0 ≤ ε →
        have p := (μ E).toReal;
        (MeasureTheory.Measure.pi fun x => μ)
            {D | ε * ↑n ≤ |(∑ i, if D i ∈ E then 1 else 0) - ↑n * p|} ≤
          ENNReal.ofReal (2 * Real.exp (-2 * ↑n * ε ^ 2))
```

### `DPTheory.Paper16.stdNormalCDF_one_sub_zero_gt` (`theorem`, L13086)

```lean
theorem DPTheory.Paper16.stdNormalCDF_one_sub_zero_gt :
0.341 < DPTheory.Paper16.stdNormalCDF 1 - DPTheory.Paper16.stdNormalCDF 0
```

### `DPTheory.Paper16.stdNormalCDF_outer_lt` (`theorem`, L13215)

```lean
theorem DPTheory.Paper16.stdNormalCDF_outer_lt :
DPTheory.Paper16.stdNormalCDF 2.5 - DPTheory.Paper16.stdNormalCDF 1.5 < 65e-3
```

### `DPTheory.Paper16.SpectralModel.measurable_stage2Postprocess` (`theorem`, L13377)

```lean
theorem DPTheory.Paper16.SpectralModel.measurable_stage2Postprocess :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (u θ₀ : Fin d → ℝ) (B : ℝ),
  Measurable (M.stage2Postprocess u θ₀ B)
```

### `DPTheory.Paper16.SpectralModel.measurable_stage2Query` (`theorem`, L13387)

```lean
theorem DPTheory.Paper16.SpectralModel.measurable_stage2Query :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (u θ₀ : Fin d → ℝ) (C : ℝ),
  Measurable (M.stage2Query u θ₀ C)
```

### `DPTheory.Paper16.SpectralModel.stage2Query_l2_sens` (`theorem`, L13399)

```lean
theorem DPTheory.Paper16.SpectralModel.stage2Query_l2_sens :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (u θ₀ : Fin d → ℝ) {C : ℝ},
  0 ≤ C →
    ∀ {D D' : Fin n → Fin d → ℝ},
      DPTheory.HammingAdj D D' →
        ∑ j, (M.stage2Query u θ₀ C D j - M.stage2Query u θ₀ C D' j) ^ 2 ≤ (2 * C / ↑n) ^ 2
```

### `DPTheory.Paper16.SpectralModel.stage2RawMech_probZCDP` (`theorem`, L13432)

```lean
theorem DPTheory.Paper16.SpectralModel.stage2RawMech_probZCDP :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (u θ₀ : Fin d → ℝ) {C : ℝ},
  0 ≤ C → DPTheory.ProbZCDP (M.stage2RawMech u θ₀ C) DPTheory.HammingAdj (2 * C ^ 2 / ↑n ^ 2)
```

### `DPTheory.Paper16.SpectralModel.weightedRisk_idealEffSize_le` (`theorem`, L13446)

```lean
theorem DPTheory.Paper16.SpectralModel.weightedRisk_idealEffSize_le :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {u : Fin d → ℝ},
  (∀ (j : Fin d), 0 ≤ u j) → M.weightedRisk (M.idealEffSize u) ≤ M.weightedRisk u + M.nonDPRisk
```

### `DPTheory.Paper16.SpectralModel.measure_pi_map_coordwise` (`theorem`, L13495)

```lean
theorem DPTheory.Paper16.SpectralModel.measure_pi_map_coordwise :
∀ {ι : Type u_1} [inst : Fintype ι] {α : ι → Type u_2} {β : ι → Type u_3}
  [inst_1 : (i : ι) → MeasurableSpace (α i)] [inst_2 : (i : ι) → MeasurableSpace (β i)]
  (μ : (i : ι) → MeasureTheory.Measure (α i)) [∀ (i : ι), MeasureTheory.IsProbabilityMeasure (μ i)]
  (f : (i : ι) → α i → β i),
  (∀ (i : ι), Measurable (f i)) →
    MeasureTheory.Measure.map (fun x i => f i (x i)) (MeasureTheory.Measure.pi μ) =
      MeasureTheory.Measure.pi fun i => MeasureTheory.Measure.map (f i) (μ i)
```

### `DPTheory.Paper16.SpectralModel.datasetLaw_map_sampleMean` (`theorem`, L13514)

```lean
theorem DPTheory.Paper16.SpectralModel.datasetLaw_map_sampleMean :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (θ : Fin d → ℝ) (j : Fin d),
  MeasureTheory.Measure.map (fun D => DPTheory.Paper16.sampleMean D j) (M.datasetLaw θ) =
    ProbabilityTheory.gaussianReal (θ j) (↑n * M.lam j)⁻¹.toNNReal
```

### `DPTheory.Paper16.SpectralModel.idealEstimator_coord_mse` (`theorem`, L13592)

```lean
theorem DPTheory.Paper16.SpectralModel.idealEstimator_coord_mse :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {u : Fin d → ℝ},
  (∀ (j : Fin d), 0 ≤ u j) →
    ∀ (j : Fin d),
      ∫ (ω : ((Fin d → ℝ) × (Fin n → Fin d → ℝ)) × (Fin d → ℝ)),
          ((if 0 < u j then
                M.shrinkageWeight u j *
                  (DPTheory.Paper16.sampleMean ω.1.2 j + (√(M.lam j * u j))⁻¹ * ω.2 j)
              else 0) -
              ω.1.1 j) ^
            2 ∂M.priorDatasetLaw.prod
            (MeasureTheory.Measure.pi fun x => ProbabilityTheory.gaussianReal 0 1) =
        M.coordRisk j (M.idealEffSize u j)
```

### `DPTheory.Paper16.SpectralModel.stage2_three_event_risk_bound` (`theorem`, L13819)

```lean
theorem DPTheory.Paper16.SpectralModel.stage2_three_event_risk_bound :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {Ω_base : Type u_1}
  [inst : MeasurableSpace Ω_base] (P_base : MeasureTheory.Measure Ω_base)
  [MeasureTheory.IsProbabilityMeasure P_base] (proj : Ω_base → (Fin d → ℝ) × (Fin n → Fin d → ℝ)),
  Measurable proj →
    MeasureTheory.Measure.map proj P_base = M.priorDatasetLaw →
      ∀ (θ₀ : Ω_base → Fin d → ℝ),
        Measurable θ₀ →
          ∀ {u : Fin d → ℝ},
            (∀ (j : Fin d), 0 ≤ u j) →
              ∀ {C B β_bad : ℝ},
                0 ≤ C →
                  0 < B →
                    0 ≤ β_bad →
                      ∀ {E_good : Set Ω_base},
                        MeasurableSet E_good →
                          P_base E_goodᶜ ≤ ENNReal.ofReal β_bad →
                            (∀ b ∈ E_good,
                                ∀ (i : Fin n),
                                  ∑ j, M.precondVec u (θ₀ b) ((proj b).2 i) j ^ 2 ≤ C ^ 2) →
                              have Pξ :=
                                MeasureTheory.Measure.pi fun x =>
                                  ProbabilityTheory.gaussianReal 0 1;
                              have θhat := fun ω =>
                                M.stage2Postprocess u (θ₀ ω.1) B fun j =>
                                  M.stage2Query u (θ₀ ω.1) C (proj ω.1).2 j + ω.2 j;
                              ∑ j,
                                  M.w j *
                                    ∫ (ω : Ω_base × (Fin d → ℝ)),
                                      (θhat ω j - (proj ω.1).1 j) ^ 2 ∂P_base.prod Pξ ≤
                                M.weightedRisk u + M.nonDPRisk +
                                  (4 * B ^ 2 * β_bad +
                                      8 *
                                        (B * DPTheory.Paper16.stdNormalPDF B +
                                          (1 - DPTheory.Paper16.stdNormalCDF B))) *
                                    ∑ j, M.w j * M.tauSq j
```

### `DPTheory.Paper16.SpectralModel.wellClipFactor_pos` (`theorem`, L14227)

```lean
theorem DPTheory.Paper16.SpectralModel.wellClipFactor_pos :
∀ {n : ℕ},
  0 < n → ∀ {β₀ : ℝ}, 0 < β₀ → β₀ < 1 → 0 < DPTheory.Paper16.SpectralModel.wellClipFactor n β₀
```

### `DPTheory.Paper16.SpectralModel.wellEffBudget_pos` (`theorem`, L14241)

```lean
theorem DPTheory.Paper16.SpectralModel.wellEffBudget_pos :
∀ {n : ℕ},
  0 < n →
    ∀ {ρ β₀ : ℝ}, 0 < ρ → 0 < β₀ → β₀ < 1 → 0 < DPTheory.Paper16.SpectralModel.wellEffBudget n ρ β₀
```

### `DPTheory.Paper16.SpectralModel.stage2RawKernel_isMarkov` (`theorem`, L14256)

```lean
theorem DPTheory.Paper16.SpectralModel.stage2RawKernel_isMarkov :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (u θ₀ : Fin d → ℝ) (C : ℝ),
  ProbabilityTheory.IsMarkovKernel (M.stage2RawKernel u θ₀ C)
```

### `DPTheory.Paper16.SpectralModel.measurable_stage2Query_comp` (`theorem`, L14260)

```lean
theorem DPTheory.Paper16.SpectralModel.measurable_stage2Query_comp :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {Ω : Type u_1} [inst : MeasurableSpace Ω]
  (u : Fin d → ℝ) (θ₀_fn : Ω → Fin d → ℝ),
  Measurable θ₀_fn → ∀ (C : ℝ) (j : Fin d), Measurable fun p => M.stage2Query u (θ₀_fn p.2) C p.1 j
```

### `DPTheory.Paper16.SpectralModel.stage2AdaptiveRawKernel_isMarkov` (`theorem`, L14282)

```lean
theorem DPTheory.Paper16.SpectralModel.stage2AdaptiveRawKernel_isMarkov :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {Ω : Type u_1} [inst : MeasurableSpace Ω]
  (u : Fin d → ℝ) (θ₀_fn : Ω → Fin d → ℝ) (hθ₀_m : Measurable θ₀_fn) (C : ℝ),
  ProbabilityTheory.IsMarkovKernel (M.stage2AdaptiveRawKernel u θ₀_fn hθ₀_m C)
```

### `DPTheory.Paper16.SpectralModel.wellLocalizedKernel_isMarkov` (`theorem`, L14296)

```lean
theorem DPTheory.Paper16.SpectralModel.wellLocalizedKernel_isMarkov :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {ρ β₀ : ℝ} (hρ : 0 < ρ) (hβ₀ : 0 < β₀)
  (hβ₁ : β₀ < 1) (B : ℝ), ProbabilityTheory.IsMarkovKernel (M.wellLocalizedKernel hρ hβ₀ hβ₁ B)
```

### `DPTheory.Paper16.SpectralModel.theorem3_part1_probZCDP` (`theorem`, L14302)

```lean
theorem DPTheory.Paper16.SpectralModel.theorem3_part1_probZCDP :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {ρ β₀ : ℝ} (hρ : 0 < ρ) (hβ₀ : 0 < β₀)
  (hβ₁ : β₀ < 1) (B : ℝ),
  DPTheory.ProbZCDP (fun D => (M.wellLocalizedKernel hρ hβ₀ hβ₁ B) D) DPTheory.HammingAdj ρ
```

### `DPTheory.Paper16.SpectralModel.priorDatasetLaw_Eclip_tail` (`theorem`, L14324)

```lean
theorem DPTheory.Paper16.SpectralModel.priorDatasetLaw_Eclip_tail :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {u : Fin d → ℝ},
  (∀ (j : Fin d), 0 ≤ u j) →
    ∀ {β₀ : ℝ},
      0 < β₀ →
        β₀ < 1 →
          have S₁ := ∑ j, u j;
          have R_clip := √S₁ * (1 + √(2 * Real.log (2 * ↑n / β₀)));
          M.priorDatasetLaw
              {p |
                ∃ i,
                  R_clip ^ 2 <
                    ∑ j, (if 0 < u j then √(M.lam j * u j) * (p.2 i j - p.1 j) else 0) ^ 2} ≤
            ENNReal.ofReal (β₀ / 2)
```

### `DPTheory.Paper16.SpectralModel.priorDatasetLaw_Ewell_tail` (`theorem`, L14448)

```lean
theorem DPTheory.Paper16.SpectralModel.priorDatasetLaw_Ewell_tail :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {u : Fin d → ℝ},
  (∀ (j : Fin d), 0 ≤ u j) →
    ∀ {β₀ : ℝ},
      0 < β₀ →
        β₀ < 1 →
          have S₁ := ∑ j, u j;
          have R_well := √S₁ * (1 + √(2 * Real.log (2 / β₀)));
          M.priorDatasetLaw
              {p |
                R_well ^ 2 <
                  ∑ j,
                    (if 0 < u j ∧ M.tauSq j ≤ (M.lam j)⁻¹ then √(M.lam j * u j) * p.1 j else 0) ^
                      2} ≤
            ENNReal.ofReal (β₀ / 2)
```

### `DPTheory.Paper16.SpectralModel.wellLocalizedAllocKernel_isMarkov` (`theorem`, L14556)

```lean
theorem DPTheory.Paper16.SpectralModel.wellLocalizedAllocKernel_isMarkov :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (u : Fin d → ℝ) (ρ B : ℝ),
  ProbabilityTheory.IsMarkovKernel (M.wellLocalizedAllocKernel u ρ B)
```

### `DPTheory.Paper16.SpectralModel.theorem3_part1_alloc_probZCDP` (`theorem`, L14561)

```lean
theorem DPTheory.Paper16.SpectralModel.theorem3_part1_alloc_probZCDP :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (u : Fin d → ℝ) {ρ : ℝ},
  0 < ρ →
    ∀ (B : ℝ),
      DPTheory.ProbZCDP (fun D => (M.wellLocalizedAllocKernel u ρ B) D) DPTheory.HammingAdj ρ
```

### `DPTheory.Paper16.SpectralModel.theorem3_part1_alloc_risk_bound` (`theorem`, L14581)

```lean
theorem DPTheory.Paper16.SpectralModel.theorem3_part1_alloc_risk_bound :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {u : Fin d → ℝ} {ρ β₀ B : ℝ},
  0 < ρ →
    0 < β₀ →
      β₀ < 1 →
        2 ≤ B →
          (∀ (j : Fin d), 0 ≤ u j) →
            ∑ j, u j ≤ ↑n ^ 2 * ρ / (2 * DPTheory.Paper16.SpectralModel.wellClipFactor n β₀) →
              (∀ (j : Fin d), 0 < u j → M.tauSq j ≤ (M.lam j)⁻¹) →
                M.estimatorWeightedRisk (M.wellLocalizedAllocKernel u ρ B) id ≤
                  M.weightedRisk u + M.nonDPRisk +
                    (4 * B ^ 2 * β₀ +
                        8 *
                          (B * DPTheory.Paper16.stdNormalPDF B +
                            (1 - DPTheory.Paper16.stdNormalCDF B))) *
                      ∑ j, M.w j * M.tauSq j
```

### `DPTheory.Paper16.SpectralModel.theorem3_part1_risk_bound` (`theorem`, L14745)

```lean
theorem DPTheory.Paper16.SpectralModel.theorem3_part1_risk_bound :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {ρ β₀ B : ℝ} (hρ : 0 < ρ) (hβ₀ : 0 < β₀)
  (hβ₁ : β₀ < 1),
  2 ≤ B →
    (∀ (j : Fin d),
        0 < M.locOptAlloc (DPTheory.Paper16.SpectralModel.wellEffBudget n ρ β₀) ⋯ j →
          M.tauSq j ≤ (M.lam j)⁻¹) →
      M.estimatorWeightedRisk (M.wellLocalizedKernel hρ hβ₀ hβ₁ B) id ≤
        M.locFrontier (DPTheory.Paper16.SpectralModel.wellEffBudget n ρ β₀) ⋯ + M.nonDPRisk +
          (4 * B ^ 2 * β₀ +
              8 * (B * DPTheory.Paper16.stdNormalPDF B + (1 - DPTheory.Paper16.stdNormalCDF B))) *
            ∑ j, M.w j * M.tauSq j
```

### `DPTheory.Paper16.SpectralModel.twoStageClipFactor_pos` (`theorem`, L14779)

```lean
theorem DPTheory.Paper16.SpectralModel.twoStageClipFactor_pos :
∀ {n : ℕ},
  0 < n → ∀ {β₀ : ℝ}, 0 < β₀ → β₀ < 1 → 0 < DPTheory.Paper16.SpectralModel.twoStageClipFactor n β₀
```

### `DPTheory.Paper16.SpectralModel.twoStageEffBudget_pos` (`theorem`, L14793)

```lean
theorem DPTheory.Paper16.SpectralModel.twoStageEffBudget_pos :
∀ {n : ℕ},
  0 < n →
    ∀ {ρ β₀ : ℝ},
      0 < ρ → 0 < β₀ → β₀ < 1 → 0 < DPTheory.Paper16.SpectralModel.twoStageEffBudget n ρ β₀
```

### `DPTheory.Paper16.SpectralModel.measurable_stage1HistQuery` (`theorem`, L14845)

```lean
theorem DPTheory.Paper16.SpectralModel.measurable_stage1HistQuery :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {ρ β₀ : ℝ} (hρ : 0 < ρ) (hβ₀ : 0 < β₀)
  (hβ₁ : β₀ < 1) (B : ℝ), Measurable (M.stage1HistQuery hρ hβ₀ hβ₁ B)
```

### `DPTheory.Paper16.SpectralModel.stage1HistQuery_l2_sens` (`theorem`, L14860)

```lean
theorem DPTheory.Paper16.SpectralModel.stage1HistQuery_l2_sens :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {ρ β₀ : ℝ} (hρ : 0 < ρ) (hβ₀ : 0 < β₀)
  (hβ₁ : β₀ < 1) (B : ℝ) {D D' : Fin n → Fin d → ℝ},
  DPTheory.HammingAdj D D' →
    ∑ idx, (M.stage1HistQuery hρ hβ₀ hβ₁ B D idx - M.stage1HistQuery hρ hβ₀ hβ₁ B D' idx) ^ 2 ≤
      √(2 * ↑(M.wideActiveSet hρ hβ₀ hβ₁).card) ^ 2
```

### `DPTheory.Paper16.SpectralModel.stage1Decode_argmax_spec` (`theorem`, L14959)

```lean
theorem DPTheory.Paper16.SpectralModel.stage1Decode_argmax_spec :
∀ {m : ℕ} (hm : 0 < m) (score : Fin m → ℝ),
  have best :=
    List.foldl (fun acc k => if score acc < score k then k else acc) ⟨0, hm⟩ (List.finRange m);
  ∀ (k : Fin m), score k ≤ score best
```

### `DPTheory.Paper16.SpectralModel.measurable_stage1Decode` (`theorem`, L14985)

```lean
theorem DPTheory.Paper16.SpectralModel.measurable_stage1Decode :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {ρ β₀ : ℝ} (hρ : 0 < ρ) (hβ₀ : 0 < β₀)
  (hβ₁ : β₀ < 1) (B : ℝ), Measurable (M.stage1Decode hρ hβ₀ hβ₁ B)
```

### `DPTheory.Paper16.SpectralModel.stage1RawKernel_isMarkov` (`theorem`, L15043)

```lean
theorem DPTheory.Paper16.SpectralModel.stage1RawKernel_isMarkov :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {ρ β₀ : ℝ} (hρ : 0 < ρ) (hβ₀ : 0 < β₀)
  (hβ₁ : β₀ < 1) (B : ℝ) (v1 : NNReal),
  ProbabilityTheory.IsMarkovKernel (M.stage1RawKernel hρ hβ₀ hβ₁ B v1)
```

### `DPTheory.Paper16.SpectralModel.twoStageKernel_isMarkov` (`theorem`, L15066)

```lean
theorem DPTheory.Paper16.SpectralModel.twoStageKernel_isMarkov :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {ρ β₀ : ℝ} (hρ : 0 < ρ) (hβ₀ : 0 < β₀)
  (hβ₁ : β₀ < 1) (B : ℝ), ProbabilityTheory.IsMarkovKernel (M.twoStageKernel hρ hβ₀ hβ₁ B)
```

### `DPTheory.Paper16.SpectralModel.theorem3_part2_probZCDP` (`theorem`, L15085)

```lean
theorem DPTheory.Paper16.SpectralModel.theorem3_part2_probZCDP :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {ρ β₀ : ℝ} (hρ : 0 < ρ) (hβ₀ : 0 < β₀)
  (hβ₁ : β₀ < 1) (B : ℝ),
  DPTheory.ProbZCDP (fun D => (M.twoStageKernel hρ hβ₀ hβ₁ B) D) DPTheory.HammingAdj ρ
```

### `DPTheory.Paper16.SpectralModel.locFrontier_scaling_le` (`theorem`, L15164)

```lean
theorem DPTheory.Paper16.SpectralModel.locFrontier_scaling_le :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {ρ c : ℝ} (hρ : 0 < ρ) (hc : 1 ≤ c),
  M.locFrontier (ρ / c) ⋯ ≤ c * M.locFrontier ρ hρ
```

### `DPTheory.Paper16.SpectralModel.theorem3_part2_risk_bound` (`theorem`, L16008)

```lean
theorem DPTheory.Paper16.SpectralModel.theorem3_part2_risk_bound :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {ρ β₀ β₁ B : ℝ} (hρ : 0 < ρ) (hβ₀ : 0 < β₀)
  (hβ₀_lt : β₀ < 1 / 2),
  0 < β₁ →
    β₁ < 1 / 2 →
      2 ≤ B →
        (M.wideActiveSet hρ hβ₀ ⋯).card = 0 ∨
            79 * Real.log (4 * ↑(M.totalHistBins hρ hβ₀ ⋯ B) / β₁) ≤ ↑n ∧
              40 *
                  √(↑(M.wideActiveSet hρ hβ₀ ⋯).card / ρ *
                      Real.log (4 * ↑(M.totalHistBins hρ hβ₀ ⋯ B) / β₁)) ≤
                ↑n →
          have hβ₀1 := ⋯;
          have k_wide := (M.wideActiveSet hρ hβ₀ hβ₀1).card;
          have β_loc := if k_wide = 0 then 0 else 2 * ↑k_wide * Real.exp (-(B - 1) ^ 2 / 2) + β₁;
          M.estimatorWeightedRisk (M.twoStageKernel hρ hβ₀ hβ₀1 B) id ≤
            M.locFrontier (DPTheory.Paper16.SpectralModel.twoStageEffBudget n ρ β₀) ⋯ +
                M.nonDPRisk +
              (4 * B ^ 2 * (β_loc + β₀) +
                  8 *
                    (B * DPTheory.Paper16.stdNormalPDF B + (1 - DPTheory.Paper16.stdNormalCDF B))) *
                ∑ j, M.w j * M.tauSq j
```

### `DPTheory.Paper16.SpectralModel.theorem3_part2_noncircular_tuning` (`theorem`, L16200)

```lean
theorem DPTheory.Paper16.SpectralModel.theorem3_part2_noncircular_tuning :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {ρ δ_tol : ℝ} (hρ : 0 < ρ),
  0 < δ_tol →
    0 < ∑ j, M.w j * M.tauSq j →
      have γ := min 1 (δ_tol * M.locFrontier ρ hρ / ∑ j, M.w j * M.tauSq j);
      have L := Real.log (64 * ↑M.KWide / γ);
      have B := 2 + 2 * √(2 * L);
      have β₀ := γ / (16 * B ^ 2);
      have β₁ := β₀ / 2;
      0 < γ ∧
        γ ≤ 1 ∧
          2 ≤ B ∧
            0 < β₀ ∧
              β₀ < 1 / 2 ∧
                0 < β₁ ∧
                  β₁ < 1 / 2 ∧
                    ∀ k_wide ≤ M.KWide,
                      have β_loc :=
                        if k_wide = 0 then 0 else 2 * ↑k_wide * Real.exp (-(B - 1) ^ 2 / 2) + β₁;
                      (4 * B ^ 2 * (β_loc + β₀) +
                            8 *
                              (B * DPTheory.Paper16.stdNormalPDF B +
                                (1 - DPTheory.Paper16.stdNormalCDF B))) *
                          ∑ j, M.w j * M.tauSq j ≤
                        δ_tol * M.locFrontier ρ hρ
```

### `DPTheory.Paper16.harmonicMean_pos` (`theorem`, L16378)

```lean
theorem DPTheory.Paper16.harmonicMean_pos :
∀ {d : ℕ},
  0 < d → ∀ {lam : Fin d → ℝ}, (∀ (j : Fin d), 0 < lam j) → 0 < DPTheory.Paper16.harmonicMean lam
```

### `DPTheory.Paper16.SpectralModel.sphericalGaussianKernel_isMarkov` (`theorem`, L16399)

```lean
theorem DPTheory.Paper16.SpectralModel.sphericalGaussianKernel_isMarkov :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (ηSq : ℝ),
  ProbabilityTheory.IsMarkovKernel (M.sphericalGaussianKernel ηSq)
```

### `DPTheory.Paper16.SpectralModel.sphericalGaussianKernel_eq_fisher` (`theorem`, L16403)

```lean
theorem DPTheory.Paper16.SpectralModel.sphericalGaussianKernel_eq_fisher :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {ηSq : ℝ},
  0 < ηSq →
    have a := fun j => ↑n / (1 + ↑n * M.lam j * ηSq);
    (∀ (j : Fin d), 0 < a j ∧ a j < ↑n) ∧
      (∀ (j : Fin d), M.fisherNoiseVar a j = ηSq) ∧
        (∀ (j : Fin d),
            DPTheory.Paper16.SpectralModel.looSNR n (a j) = (↑n ^ 2 * M.lam j * ηSq)⁻¹) ∧
          M.sphericalGaussianKernel ηSq = M.fisherGaussianKernel a
```

### `DPTheory.Paper16.SpectralModel.log_one_add_ge_secant` (`theorem`, L16442)

```lean
theorem DPTheory.Paper16.SpectralModel.log_one_add_ge_secant :
∀ {ρ x : ℝ},
  0 < ρ → 0 ≤ x → x ≤ Real.exp (2 * ρ) - 1 → 2 * ρ / (Real.exp (2 * ρ) - 1) * x ≤ Real.log (1 + x)
```

### `DPTheory.Paper16.SpectralModel.theorem4_harmonic_mean_collapse` (`theorem`, L16464)

```lean
theorem DPTheory.Paper16.SpectralModel.theorem4_harmonic_mean_collapse :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {ρ : ℝ},
  0 < ρ →
    (∀ {ηSq : ℝ},
        0 < ηSq →
          M.InAvgCondCMI (M.sphericalGaussianKernel ηSq) ρ →
            ↑d / (↑n ^ 2 * (Real.exp (2 * ρ) - 1)) * (DPTheory.Paper16.harmonicMean M.lam)⁻¹ ≤
              ηSq) ∧
      (0 < d →
        M.InAvgCondCMI
          (M.sphericalGaussianKernel
            (↑d / (2 * ↑n ^ 2 * ρ) * (DPTheory.Paper16.harmonicMean M.lam)⁻¹))
          ρ)
```

### `DPTheory.Paper16.SpectralModel.sphericalGaussianKernel_pos_of_inAvgCondCMI` (`theorem`, L16569)

```lean
theorem DPTheory.Paper16.SpectralModel.sphericalGaussianKernel_pos_of_inAvgCondCMI :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {ρ ηSq : ℝ},
  0 < ρ → M.InAvgCondCMI (M.sphericalGaussianKernel ηSq) ρ → 0 < ηSq
```

### `DPTheory.Paper16.SpectralModel.orthog_mul_transpose` (`theorem`, L16660)

```lean
theorem DPTheory.Paper16.SpectralModel.orthog_mul_transpose :
∀ {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}, U.transpose * U = 1 → U * U.transpose = 1
```

### `DPTheory.Paper16.SpectralModel.orthog_abs_det` (`theorem`, L16665)

```lean
theorem DPTheory.Paper16.SpectralModel.orthog_abs_det :
∀ {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}, U.transpose * U = 1 → |U.det| = 1
```

### `DPTheory.Paper16.SpectralModel.orthog_sum_sq` (`theorem`, L16676)

```lean
theorem DPTheory.Paper16.SpectralModel.orthog_sum_sq :
∀ {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ},
  U.transpose * U = 1 → ∀ (x : Fin d → ℝ), ∑ j, U.mulVec x j ^ 2 = ∑ j, x j ^ 2
```

### `DPTheory.Paper16.SpectralModel.orthog_volume_map` (`theorem`, L16701)

```lean
theorem DPTheory.Paper16.SpectralModel.orthog_volume_map :
∀ {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ},
  U.transpose * U = 1 →
    MeasureTheory.Measure.map U.mulVec MeasureTheory.volume = MeasureTheory.volume
```

### `DPTheory.Paper16.SpectralModel.orthog_map_pi_gaussian` (`theorem`, L16714)

```lean
theorem DPTheory.Paper16.SpectralModel.orthog_map_pi_gaussian :
∀ {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ},
  U.transpose * U = 1 →
    ∀ (v : NNReal),
      MeasureTheory.Measure.map U.mulVec
          (MeasureTheory.Measure.pi fun x => ProbabilityTheory.gaussianReal 0 v) =
        MeasureTheory.Measure.pi fun x => ProbabilityTheory.gaussianReal 0 v
```

### `DPTheory.Paper16.SpectralModel.rotatedSphericalGaussian_eq` (`theorem`, L16777)

```lean
theorem DPTheory.Paper16.SpectralModel.rotatedSphericalGaussian_eq :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {U : Matrix (Fin d) (Fin d) ℝ},
  U.transpose * U = 1 →
    ∀ (ηSq : ℝ) (D : Fin n → Fin d → ℝ),
      ((M.sphericalGaussianKernel ηSq) fun i => U.mulVec (D i)) =
        MeasureTheory.Measure.map U.mulVec ((M.sphericalGaussianKernel ηSq) D)
```

### `DPTheory.Paper16.SpectralModel.rotatedCondLOOCMI_spherical_eq` (`theorem`, L16847)

```lean
theorem DPTheory.Paper16.SpectralModel.rotatedCondLOOCMI_spherical_eq :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (U : Matrix (Fin d) (Fin d) ℝ)
  (hU : U.transpose * U = 1) (ηSq : ℝ) (i : Fin n),
  M.rotatedCondLOOCMI U hU (M.sphericalGaussianKernel ηSq) i =
    M.condLOOCMI (M.sphericalGaussianKernel ηSq) i
```

### `DPTheory.Paper16.SpectralModel.theorem4_harmonic_mean_collapse_rotated` (`theorem`, L16897)

```lean
theorem DPTheory.Paper16.SpectralModel.theorem4_harmonic_mean_collapse_rotated :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (U : Matrix (Fin d) (Fin d) ℝ)
  (hU : U.transpose * U = 1) {ρ : ℝ},
  0 < ρ →
    (∀ {ηSq : ℝ},
        M.RotatedInAvgCondCMI U hU (M.sphericalGaussianKernel ηSq) ρ →
          0 < ηSq ∧
            ↑d / (↑n ^ 2 * (Real.exp (2 * ρ) - 1)) * (DPTheory.Paper16.harmonicMean M.lam)⁻¹ ≤
              ηSq) ∧
      M.RotatedInAvgCondCMI U hU
        (M.sphericalGaussianKernel
          (↑d / (2 * ↑n ^ 2 * ρ) * (DPTheory.Paper16.harmonicMean M.lam)⁻¹))
        ρ
```

### `DPTheory.Paper16.theorem4_sparsePCA_gibbs_probZCDP` (`theorem`, L16938)

```lean
theorem DPTheory.Paper16.theorem4_sparsePCA_gibbs_probZCDP :
∀ {d n : ℕ},
  0 < n →
    ∀ {𝒩₀ : Type u_1} [inst : Fintype 𝒩₀] [inst_1 : Nonempty 𝒩₀] [inst_2 : MeasurableSpace 𝒩₀]
      [DiscreteMeasurableSpace 𝒩₀] (embed : 𝒩₀ → Fin d → ℝ) {B_tr ρ : ℝ},
      0 < B_tr →
        0 < ρ →
          DPTheory.ProbZCDP (fun D => (DPTheory.Paper16.sparsePCAGibbsPMF embed B_tr ρ D).toMeasure)
            DPTheory.HammingAdj ρ
```

### `DPTheory.Paper16.sparsePCARemaining_nonempty` (`theorem`, L16971)

```lean
theorem DPTheory.Paper16.sparsePCARemaining_nonempty :
∀ {d r : ℕ}, r < d → ∀ (S : Fin r → Fin d), Nonempty (DPTheory.Paper16.SparsePCARemaining S)
```

### `DPTheory.Paper16.sparsePCAPeelStepKernel_apply` (`theorem`, L17038)

```lean
theorem DPTheory.Paper16.sparsePCAPeelStepKernel_apply :
∀ {d n₁ r : ℕ} (hrd : r < d) (B_diag η_peel : ℝ) (D : Fin n₁ → Fin d → ℝ) (S : Fin r → Fin d),
  (DPTheory.Paper16.sparsePCAPeelStepKernel hrd B_diag η_peel) (D, S) =
    MeasureTheory.Measure.map Subtype.val
      (DPTheory.Paper16.gibbsPMF (fun x u => DPTheory.Paper16.sparsePCADiagScore B_diag x ↑u) η_peel
          D).toMeasure
```

### `DPTheory.Paper16.sparsePCAPeelStepKernel_isMarkov` (`theorem`, L17045)

```lean
theorem DPTheory.Paper16.sparsePCAPeelStepKernel_isMarkov :
∀ {d n₁ r : ℕ} (hrd : r < d) (B_diag η_peel : ℝ),
  ProbabilityTheory.IsMarkovKernel (DPTheory.Paper16.sparsePCAPeelStepKernel hrd B_diag η_peel)
```

### `DPTheory.Paper16.sparsePCAPeelStepKernel_apply_mem_history` (`theorem`, L17052)

```lean
theorem DPTheory.Paper16.sparsePCAPeelStepKernel_apply_mem_history :
∀ {d n₁ r : ℕ} (hrd : r < d) (B_diag η_peel : ℝ) (D : Fin n₁ → Fin d → ℝ) (S : Fin r → Fin d)
  {j : Fin d},
  j ∈ Finset.image S Finset.univ →
    ((DPTheory.Paper16.sparsePCAPeelStepKernel hrd B_diag η_peel) (D, S)) {j} = 0
```

### `DPTheory.Paper16.sparsePCAPeelStepKernel_apply_notMem_history_pos` (`theorem`, L17065)

```lean
theorem DPTheory.Paper16.sparsePCAPeelStepKernel_apply_notMem_history_pos :
∀ {d n₁ r : ℕ} (hrd : r < d) (B_diag η_peel : ℝ) (D : Fin n₁ → Fin d → ℝ) (S : Fin r → Fin d)
  {j : Fin d},
  j ∉ Finset.image S Finset.univ →
    0 < ((DPTheory.Paper16.sparsePCAPeelStepKernel hrd B_diag η_peel) (D, S)) {j}
```

### `DPTheory.Paper16.sparsePCAPeelKernel_isMarkov` (`theorem`, L17092)

```lean
theorem DPTheory.Paper16.sparsePCAPeelKernel_isMarkov :
∀ {d n₁ : ℕ} (B_diag η_peel : ℝ) (k : ℕ) (hk : k ≤ d),
  ProbabilityTheory.IsMarkovKernel (DPTheory.Paper16.sparsePCAPeelKernel B_diag η_peel k hk)
```

### `DPTheory.Paper16.snoc_injective_of_notMem` (`theorem`, L17103)

```lean
theorem DPTheory.Paper16.snoc_injective_of_notMem :
∀ {d r : ℕ} {S : Fin r → Fin d},
  Function.Injective S →
    ∀ {j : Fin d}, j ∉ Finset.image S Finset.univ → Function.Injective (Fin.snoc S j)
```

### `DPTheory.Paper16.sparsePCAPeelKernel_injective_ae` (`theorem`, L17118)

```lean
theorem DPTheory.Paper16.sparsePCAPeelKernel_injective_ae :
∀ {d n₁ : ℕ} (B_diag η_peel : ℝ) (k : ℕ) (hk : k ≤ d) (D : Fin n₁ → Fin d → ℝ),
  ((DPTheory.Paper16.sparsePCAPeelKernel B_diag η_peel k hk) D) {S | Function.Injective S} = 1
```

### `DPTheory.Paper16.sparsePCAPeelKernel_probZCDP` (`theorem`, L17176)

```lean
theorem DPTheory.Paper16.sparsePCAPeelKernel_probZCDP :
∀ {d n₁ : ℕ},
  0 < n₁ →
    ∀ {B_diag η_peel : ℝ},
      0 < B_diag →
        0 < η_peel →
          ∀ (k : ℕ) (hk : k ≤ d),
            DPTheory.ProbZCDP (fun D => (DPTheory.Paper16.sparsePCAPeelKernel B_diag η_peel k hk) D)
              DPTheory.HammingAdj (↑k * (η_peel ^ 2 / (2 * ↑n₁ ^ 2)))
```

### `DPTheory.Paper16.sparsePCACovQuery_l2_sens` (`theorem`, L17233)

```lean
theorem DPTheory.Paper16.sparsePCACovQuery_l2_sens :
∀ {d n₂ k : ℕ},
  0 < n₂ →
    ∀ (S : Fin k → Fin d) {R : ℝ},
      0 ≤ R →
        ∀ {D₂ D₂' : Fin n₂ → Fin d → ℝ},
          DPTheory.HammingAdj D₂ D₂' →
            ∑ idx,
                (DPTheory.Paper16.sparsePCACovQuery S R D₂ idx -
                    DPTheory.Paper16.sparsePCACovQuery S R D₂' idx) ^
                  2 ≤
              (2 * R ^ 2 / ↑n₂) ^ 2
```

### `DPTheory.Paper16.measurable_sparsePCACovQuery_comp` (`theorem`, L17287)

```lean
theorem DPTheory.Paper16.measurable_sparsePCACovQuery_comp :
∀ {d n₁ n₂ k : ℕ} (R : ℝ) (idx : Fin (k * k)),
  Measurable fun p => DPTheory.Paper16.sparsePCACovQuery p.2 R (fun i => p.1 (Fin.natAdd n₁ i)) idx
```

### `DPTheory.Paper16.sparsePCACovKernel_isMarkov` (`theorem`, L17317)

```lean
theorem DPTheory.Paper16.sparsePCACovKernel_isMarkov :
∀ {d n₁ n₂ k : ℕ} (R : ℝ) (σSq_W : NNReal),
  ProbabilityTheory.IsMarkovKernel (DPTheory.Paper16.sparsePCACovKernel R σSq_W)
```

### `DPTheory.Paper16.theorem4_sparsePCA_poly_distinct_support` (`theorem`, L17339)

```lean
theorem DPTheory.Paper16.theorem4_sparsePCA_poly_distinct_support :
∀ {d n₁ n₂ k : ℕ} (hkd : k ≤ d) (B_diag R ρ : ℝ) (D : Fin (n₁ + n₂) → Fin d → ℝ),
  (DPTheory.Paper16.sparsePCAPolyMech hkd B_diag R ρ D) {q | Function.Injective q.1} = 1
```

### `DPTheory.Paper16.theorem4_sparsePCA_poly_probZCDP` (`theorem`, L17377)

```lean
theorem DPTheory.Paper16.theorem4_sparsePCA_poly_probZCDP :
∀ {d n₁ n₂ k : ℕ},
  0 < n₁ →
    0 < n₂ →
      0 < k →
        ∀ (hkd : k ≤ d) {B_diag R ρ : ℝ},
          0 < B_diag →
            0 < R →
              0 < ρ →
                DPTheory.ProbZCDP (DPTheory.Paper16.sparsePCAPolyMech hkd B_diag R ρ)
                  DPTheory.HammingAdj ρ
```

### `DPTheory.Paper16.SparseRecovery.finite_union_bound` (`theorem`, L17475)

```lean
theorem DPTheory.Paper16.SparseRecovery.finite_union_bound :
∀ {Ω : Type u_1} {ι : Type u_2} [inst : MeasurableSpace Ω] [inst_1 : Fintype ι]
  (μ : MeasureTheory.Measure Ω) (P : ι → Ω → Prop) {p : ℝ},
  0 ≤ p →
    (∀ (i : ι), μ {x | P i x} ≤ ENNReal.ofReal p) →
      μ {x | ∃ i, P i x} ≤ ENNReal.ofReal (↑(Fintype.card ι) * p)
```

### `DPTheory.Paper16.SparseRecovery.pay_exception` (`theorem`, L17483)

```lean
theorem DPTheory.Paper16.SparseRecovery.pay_exception :
∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure μ] (f : Ω → ENNReal) (E : Set Ω),
  MeasurableSet E →
    ∀ {p : ENNReal}, (∀ (x : Ω), f x ≤ 1) → (∀ x ∉ E, f x ≤ p) → ∫⁻ (x : Ω), f x ∂μ ≤ p + μ E
```

### `DPTheory.Paper16.SparseRecovery.gibbs_bad` (`theorem`, L17498)

```lean
theorem DPTheory.Paper16.SparseRecovery.gibbs_bad :
∀ {n : ℕ} {X : Type u_1} {U : Type u_2} [inst : Fintype U] [inst_1 : Nonempty U]
  [inst_2 : MeasurableSpace U] [DiscreteMeasurableSpace U] (s : X → U → ℝ) (η : ℝ) (D : Fin n → X)
  (E : Set U) (t : ℝ),
  (∀ u ∈ E, ∃ w, η / ↑n * ∑ i, s (D i) u ≤ η / ↑n * ∑ i, s (D i) w - t) →
    (DPTheory.Paper16.gibbsPMF s η D).toMeasure E ≤
      ENNReal.ofReal (↑(Fintype.card U) * Real.exp (-t))
```

### `DPTheory.Paper16.SparseRecovery.peel_error` (`theorem`, L17528)

```lean
theorem DPTheory.Paper16.SparseRecovery.peel_error :
∀ {d n : ℕ} (D : Fin n → Fin d → ℝ) (B η t : ℝ) (H Z : Fin d → Prop),
  (∀ (j l : Fin d),
      H j →
        Z l →
          η / ↑n * ∑ i, DPTheory.Paper16.sparsePCADiagScore B (D i) l ≤
            η / ↑n * ∑ i, DPTheory.Paper16.sparsePCADiagScore B (D i) j - t) →
    ∀ (r : ℕ) (hr : r ≤ d),
      ((DPTheory.Paper16.sparsePCAPeelKernel B η r hr) D)
          {S | DPTheory.Paper16.SparseRecovery.mistake H Z S} ≤
        ENNReal.ofReal (↑r * (↑d * Real.exp (-t)))
```

### `DPTheory.Paper16.SparseRecovery.unit_sq` (`theorem`, L17573)

```lean
theorem DPTheory.Paper16.SparseRecovery.unit_sq :
∀ {d : ℕ} {v : Fin d → ℝ}, DPTheory.Paper16.SparseRecovery.unitVec v → ∀ (i : Fin d), v i ^ 2 ≤ 1
```

### `DPTheory.Paper16.SparseRecovery.loss_identity` (`theorem`, L17576)

```lean
theorem DPTheory.Paper16.SparseRecovery.loss_identity :
∀ {d : ℕ} {v w : Fin d → ℝ},
  DPTheory.Paper16.SparseRecovery.unitVec v →
    DPTheory.Paper16.SparseRecovery.unitVec w →
      ∀ (a b : ℝ),
        ∑ i, ∑ j, (a * (v i * v j) - b * (w i * w j)) ^ 2 =
          a ^ 2 + b ^ 2 - 2 * a * b * (∑ i, v i * w i) ^ 2
```

### `DPTheory.Paper16.SparseRecovery.loss_eq` (`theorem`, L17586)

```lean
theorem DPTheory.Paper16.SparseRecovery.loss_eq :
∀ {d : ℕ} {v w : Fin d → ℝ},
  DPTheory.Paper16.SparseRecovery.unitVec v →
    DPTheory.Paper16.SparseRecovery.unitVec w →
      DPTheory.Paper16.SparseRecovery.loss v w = 2 - 2 * (∑ i, v i * w i) ^ 2
```

### `DPTheory.Paper16.SparseRecovery.loss_small` (`theorem`, L17590)

```lean
theorem DPTheory.Paper16.SparseRecovery.loss_small :
∀ {d : ℕ} {v w : Fin d → ℝ},
  DPTheory.Paper16.SparseRecovery.unitVec v →
    DPTheory.Paper16.SparseRecovery.unitVec w →
      ∀ {a b L e : ℝ},
        0 < L →
          L ≤ a →
            L ≤ b →
              ↑d ^ 2 * (8 * e) ^ 2 ≤ L ^ 2 / 8 →
                (∀ (i j : Fin d), |a * (v i * v j) - b * (w i * w j)| ≤ 8 * e) →
                  DPTheory.Paper16.SparseRecovery.loss v w ≤ 1 / 8
```

### `DPTheory.Paper16.SparseRecovery.decode_unit` (`theorem`, L17624)

```lean
theorem DPTheory.Paper16.SparseRecovery.decode_unit :
∀ {d k : ℕ} {z : Fin d → ℝ},
  DPTheory.Paper16.SparseRecovery.unitVec z →
    ∀ (L e : ℝ) (q : (Fin k → Fin d) × (Fin k → Fin k → ℝ)),
      DPTheory.Paper16.SparseRecovery.unitVec (DPTheory.Paper16.SparseRecovery.decode z L e q)
```

### `DPTheory.Paper16.SparseRecovery.measurable_decode` (`theorem`, L17631)

```lean
theorem DPTheory.Paper16.SparseRecovery.measurable_decode :
∀ {d k : ℕ} (z : Fin d → ℝ) (L e : ℝ), Measurable (DPTheory.Paper16.SparseRecovery.decode z L e)
```

### `DPTheory.Paper16.SparseRecovery.decode_good` (`theorem`, L17638)

```lean
theorem DPTheory.Paper16.SparseRecovery.decode_good :
∀ {d k : ℕ} {v z : Fin d → ℝ} {a L e : ℝ},
  DPTheory.Paper16.SparseRecovery.unitVec v →
    0 < L →
      a ∈ Set.Icc L 1 →
        0 < e →
          ↑d ^ 2 * (8 * e) ^ 2 ≤ L ^ 2 / 8 →
            ∀ (S : Fin k → Fin d) (A : Fin k → Fin k → ℝ),
              (∀ j ∉ Finset.image S Finset.univ, v j ^ 2 ≤ e ^ 2) →
                (∀ (i j : Fin k),
                    |(if i = j then 1 else 0) + a * (v (S i) * v (S j)) - A i j| ≤ 3 * e) →
                  DPTheory.Paper16.SparseRecovery.loss v
                      (DPTheory.Paper16.SparseRecovery.decode z L e (S, A)) ≤
                    1 / 8
```

### `DPTheory.Paper16.SparseRecovery.avg_tail` (`theorem`, L17690)

```lean
theorem DPTheory.Paper16.SparseRecovery.avg_tail :
∀ {n : ℕ} {X : Type u_1} [inst : MeasurableSpace X] (μ : MeasureTheory.Measure X)
  [MeasureTheory.IsProbabilityMeasure μ],
  0 < n →
    ∀ {f : X → ℝ},
      Measurable f →
        ∀ {B c t : ℝ},
          0 < t →
            (∀ (x : X), |f x| ≤ B) →
              |∫ (x : X), f x ∂μ - c| ≤ t →
                (MeasureTheory.Measure.pi fun x => μ)
                    {D | 2 * t < |DPTheory.Paper16.SparseRecovery.avg f D - c|} ≤
                  ENNReal.ofReal (B ^ 2 / ↑n / t ^ 2)
```

### `DPTheory.Paper16.SparseRecovery.support_ok` (`theorem`, L17734)

```lean
theorem DPTheory.Paper16.SparseRecovery.support_ok :
∀ {d k : ℕ} {v : Fin d → ℝ} (e : ℝ),
  {j | v j ≠ 0}.card ≤ k →
    ∀ (S : Fin k → Fin d),
      Function.Injective S →
        ¬DPTheory.Paper16.SparseRecovery.mistake (fun j => e ^ 2 < v j ^ 2) (fun l => v l = 0) S →
          ∀ j ∉ Finset.image S Finset.univ, v j ^ 2 ≤ e ^ 2
```

### `DPTheory.Paper16.SparseRecovery.noise_tail` (`theorem`, L17754)

```lean
theorem DPTheory.Paper16.SparseRecovery.noise_tail :
∀ {m : ℕ} (q : Fin m → ℝ) (s : NNReal) {e : ℝ},
  0 < e →
    (MeasureTheory.Measure.pi fun i => ProbabilityTheory.gaussianReal (q i) s)
        {x | ∃ i, e < |x i - q i|} ≤
      ENNReal.ofReal (↑m * (↑s / e ^ 2))
```

### `DPTheory.Paper16.SparseRecovery.poly_conditional` (`theorem`, L17772)

```lean
theorem DPTheory.Paper16.SparseRecovery.poly_conditional :
∀ {d k n m : ℕ} (hk : k ≤ d) {v z : Fin d → ℝ} {a L e B R ρ t : ℝ},
  DPTheory.Paper16.SparseRecovery.unitVec v →
    {j | v j ≠ 0}.card ≤ k →
      0 < L →
        a ∈ Set.Icc L 1 →
          0 < e →
            ↑d ^ 2 * (8 * e) ^ 2 ≤ L ^ 2 / 8 →
              ∀ (X : Fin n → Fin d → ℝ) (Y : Fin m → Fin d → ℝ),
                (∀ (j l : Fin d),
                    e ^ 2 < v j ^ 2 →
                      v l = 0 →
                        ↑n * √(ρ / ↑k) / ↑n * ∑ i, DPTheory.Paper16.sparsePCADiagScore B (X i) l ≤
                          ↑n * √(ρ / ↑k) / ↑n * ∑ i, DPTheory.Paper16.sparsePCADiagScore B (X i) j -
                            t) →
                  (∀ (S : Fin k → Fin d),
                      Function.Injective S →
                        ∀ (i j : Fin k),
                          |DPTheory.Paper16.sparsePCACovQuery S R Y (finProdFinEquiv (i, j)) -
                                DPTheory.Paper16.SparseRecovery.target v a S i j| ≤
                            2 * e) →
                    (DPTheory.Paper16.sparsePCAPolyMech hk B R ρ (Fin.append X Y))
                        {q |
                          1 / 8 <
                            DPTheory.Paper16.SparseRecovery.loss v
                              (DPTheory.Paper16.SparseRecovery.decode z L e q)} ≤
                      ENNReal.ofReal (↑(k * k) * ↑((2 * R ^ 2 / ↑m) ^ 2 / ρ).toNNReal / e ^ 2) +
                        ENNReal.ofReal (↑k * (↑d * Real.exp (-t)))
```

### `DPTheory.Paper16.SparseRecovery.product_bound` (`theorem`, L17844)

```lean
theorem DPTheory.Paper16.SparseRecovery.product_bound :
∀ {d : ℕ} (x : Fin d → ℝ) (i j : Fin d), |x i * x j| ≤ DPTheory.Paper16.SparseRecovery.energy x
```

### `DPTheory.Paper16.SparseRecovery.clipping_bias` (`theorem`, L17857)

```lean
theorem DPTheory.Paper16.SparseRecovery.clipping_bias :
∀ {d : ℕ} {μ : MeasureTheory.Measure (Fin d → ℝ)} [MeasureTheory.IsProbabilityMeasure μ]
  {v : Fin d → ℝ} {a B : ℝ},
  DPTheory.Paper16.SparseRecovery.Spiked μ v a →
    0 < B →
      ∀ (i j : Fin d) {f : (Fin d → ℝ) → ℝ},
        Measurable f →
          (∀ (x : Fin d → ℝ), |f x| ≤ B) →
            (∀ (x : Fin d → ℝ), DPTheory.Paper16.SparseRecovery.energy x ≤ B → f x = x i * x j) →
              |∫ (x : Fin d → ℝ), f x ∂μ - ((if i = j then 1 else 0) + a * (v i * v j))| ≤
                24 * ↑d ^ 2 / B
```

### `DPTheory.Paper16.SparseRecovery.family_tail` (`theorem`, L17895)

```lean
theorem DPTheory.Paper16.SparseRecovery.family_tail :
∀ {d n : ℕ} {U : Type u_1} [inst : Fintype U] {μ : MeasureTheory.Measure (Fin d → ℝ)}
  [MeasureTheory.IsProbabilityMeasure μ] {v : Fin d → ℝ} {a B t : ℝ},
  DPTheory.Paper16.SparseRecovery.Spiked μ v a →
    0 < B →
      0 < t →
        0 < n →
          24 * ↑d ^ 2 / B ≤ t →
            ∀ (f : U → (Fin d → ℝ) → ℝ) (i j : U → Fin d),
              (∀ (u : U), Measurable (f u)) →
                (∀ (u : U) (x : Fin d → ℝ), |f u x| ≤ B) →
                  (∀ (u : U) (x : Fin d → ℝ),
                      DPTheory.Paper16.SparseRecovery.energy x ≤ B → f u x = x (i u) * x (j u)) →
                    have E :=
                      {D |
                        ∃ u,
                          2 * t <
                            |DPTheory.Paper16.SparseRecovery.avg (f u) D -
                                ((if i u = j u then 1 else 0) + a * (v (i u) * v (j u)))|};
                    MeasurableSet E ∧
                      (MeasureTheory.Measure.pi fun x => μ) E ≤
                        ENNReal.ofReal (↑(Fintype.card U) * (B ^ 2 / ↑n / t ^ 2))
```

### `DPTheory.Paper16.SparseRecovery.risk_bound` (`theorem`, L17918)

```lean
theorem DPTheory.Paper16.SparseRecovery.risk_bound :
∀ {d : ℕ} {Ω : Type u_1} [inst : MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure P] {v : Fin d → ℝ},
  DPTheory.Paper16.SparseRecovery.unitVec v →
    ∀ (w : Ω → Fin d → ℝ),
      (∀ (x : Ω), DPTheory.Paper16.SparseRecovery.unitVec (w x)) →
        Measurable w →
          ∫⁻ (x : Ω), ENNReal.ofReal (DPTheory.Paper16.SparseRecovery.loss v (w x)) ∂P ≤
            ENNReal.ofReal (1 / 8) +
              2 * P {x | 1 / 8 < DPTheory.Paper16.SparseRecovery.loss v (w x)}
```

### `DPTheory.Paper16.SparseRecovery.integrate_risk` (`theorem`, L17941)

```lean
theorem DPTheory.Paper16.SparseRecovery.integrate_risk :
∀ {X : Type u_1} [inst : MeasurableSpace X] (μ : MeasureTheory.Measure X)
  [MeasureTheory.IsProbabilityMeasure μ] (f : X → ENNReal) (E : Set X),
  MeasurableSet E →
    ∀ {p : ℝ},
      μ E ≤ ENNReal.ofReal (1 / 64) →
        0 ≤ p →
          (∀ (x : X), f x ≤ 2) →
            (∀ x ∉ E, f x ≤ ENNReal.ofReal p) →
              ∫⁻ (x : X), f x ∂μ ≤ ENNReal.ofReal (p + 2 * (1 / 64))
```

### `DPTheory.Paper16.SparseRecovery.cov_tail` (`theorem`, L17965)

```lean
theorem DPTheory.Paper16.SparseRecovery.cov_tail :
∀ {d k m : ℕ} {μ : MeasureTheory.Measure (Fin d → ℝ)} [MeasureTheory.IsProbabilityMeasure μ]
  {v : Fin d → ℝ} {a R e : ℝ},
  DPTheory.Paper16.SparseRecovery.Spiked μ v a →
    0 < R →
      0 < e →
        0 < m →
          24 * ↑d ^ 2 / R ^ 2 ≤ e →
            ↑(d ^ k * (k * k)) * ((R ^ 2) ^ 2 / ↑m / e ^ 2) ≤ 1 / 64 →
              ∃ E,
                MeasurableSet E ∧
                  (MeasureTheory.Measure.pi fun x => μ) E ≤ ENNReal.ofReal (1 / 64) ∧
                    ∀ Y ∉ E,
                      ∀ (S : Fin k → Fin d),
                        Function.Injective S →
                          ∀ (i j : Fin k),
                            |DPTheory.Paper16.sparsePCACovQuery S R Y (finProdFinEquiv (i, j)) -
                                  DPTheory.Paper16.SparseRecovery.target v a S i j| ≤
                              2 * e
```

### `DPTheory.Paper16.SparseRecovery.diag_tail` (`theorem`, L18009)

```lean
theorem DPTheory.Paper16.SparseRecovery.diag_tail :
∀ {d n : ℕ} {μ : MeasureTheory.Measure (Fin d → ℝ)} [MeasureTheory.IsProbabilityMeasure μ]
  {v : Fin d → ℝ} {a L B δ e η t : ℝ},
  DPTheory.Paper16.SparseRecovery.Spiked μ v a →
    0 < B →
      0 < δ →
        0 < n →
          24 * ↑d ^ 2 / B ≤ δ →
            ↑d * (B ^ 2 / ↑n / δ ^ 2) ≤ 1 / 64 →
              L ≤ a →
                0 < L →
                  0 ≤ η →
                    t ≤ η * B⁻¹ * (L * e ^ 2 - 4 * δ) →
                      ∃ E,
                        MeasurableSet E ∧
                          (MeasureTheory.Measure.pi fun x => μ) E ≤ ENNReal.ofReal (1 / 64) ∧
                            ∀ X ∉ E,
                              ∀ (j l : Fin d),
                                e ^ 2 < v j ^ 2 →
                                  v l = 0 →
                                    η / ↑n * ∑ i, DPTheory.Paper16.sparsePCADiagScore B (X i) l ≤
                                      η / ↑n * ∑ i, DPTheory.Paper16.sparsePCADiagScore B (X i) j -
                                        t
```

### `DPTheory.Paper16.theorem4_sparsePCA_poly_projector_risk` (`theorem`, L18048)

```lean
theorem DPTheory.Paper16.theorem4_sparsePCA_poly_projector_risk :
∀ {d k n m : ℕ} (hk : k ≤ d),
  0 < k →
    0 < n →
      0 < m →
        ∀ {z : Fin d → ℝ},
          DPTheory.Paper16.SparseRecovery.unitVec z →
            ∀ {B R ρ L e δ t : ℝ},
              0 < B →
                0 < R →
                  0 < ρ →
                    0 < L →
                      0 < e →
                        0 < δ →
                          ↑d ^ 2 * (8 * e) ^ 2 ≤ L ^ 2 / 8 →
                            24 * ↑d ^ 2 / B ≤ δ →
                              24 * ↑d ^ 2 / R ^ 2 ≤ e →
                                ↑d * (B ^ 2 / ↑n / δ ^ 2) ≤ 1 / 64 →
                                  ↑(d ^ k * (k * k)) * ((R ^ 2) ^ 2 / ↑m / e ^ 2) ≤ 1 / 64 →
                                    t ≤ ↑n * √(ρ / ↑k) * B⁻¹ * (L * e ^ 2 - 4 * δ) →
                                      ↑k * (↑d * Real.exp (-t)) ≤ 1 / 64 →
                                        ↑(k * k) * ((2 * R ^ 2 / ↑m) ^ 2 / ρ) / e ^ 2 ≤ 1 / 64 →
                                          DPTheory.ProbZCDP
                                              (DPTheory.Paper16.sparsePCAPolyMech hk B R ρ)
                                              DPTheory.HammingAdj ρ ∧
                                            ∀ (v : Fin d → ℝ) (a : ℝ)
                                              (μ : MeasureTheory.Measure (Fin d → ℝ)),
                                              MeasureTheory.IsProbabilityMeasure μ →
                                                DPTheory.Paper16.SparseRecovery.unitVec v →
                                                  {j | v j ≠ 0}.card ≤ k →
                                                    a ∈ Set.Icc L 1 →
                                                      DPTheory.Paper16.SparseRecovery.Spiked μ v a →
                                                        (∫⁻ (X : Fin n → Fin d → ℝ),
                                                            ∫⁻ (Y : Fin m → Fin d → ℝ),
                                                              ∫⁻ (q :
                                                                (Fin k → Fin d) ×
                                                                  (Fin k → Fin k → ℝ)),
                                                                ENNReal.ofReal
                                                                  (DPTheory.Paper16.SparseRecovery.loss
                                                                    v
                                                                    (DPTheory.Paper16.SparseRecovery.decode
                                                                      z L e
                                                                      q)) ∂DPTheory.Paper16.sparsePCAPolyMech
                                                                  hk B R ρ
                                                                  (Fin.append X
                                                                    Y) ∂MeasureTheory.Measure.pi
                                                                fun x =>
                                                                μ ∂MeasureTheory.Measure.pi fun x =>
                                                              μ) ≤
                                                          ENNReal.ofReal (1 / 4)
```

### `DPTheory.Paper16.SparseRecovery.gaussian_fourth` (`theorem`, L18106)

```lean
theorem DPTheory.Paper16.SparseRecovery.gaussian_fourth :
∀ {X : Type u_1} [inst : MeasurableSpace X] {μ : MeasureTheory.Measure X} {f : X → ℝ},
  Measurable f →
    ∀ {s : NNReal},
      ↑s ≤ 2 →
        MeasureTheory.Measure.map f μ = ProbabilityTheory.gaussianReal 0 s →
          MeasureTheory.Integrable (fun x => f x ^ 4) μ ∧ ∫ (x : X), f x ^ 4 ∂μ ≤ 12
```

### `DPTheory.Paper16.SparseRecovery.spiked_of_gaussian` (`theorem`, L18133)

```lean
theorem DPTheory.Paper16.SparseRecovery.spiked_of_gaussian :
∀ {d : ℕ} {μ : MeasureTheory.Measure (Fin d → ℝ)} {v : Fin d → ℝ},
  DPTheory.Paper16.SparseRecovery.unitVec v →
    ∀ {a : ℝ},
      a ≤ 1 →
        (∀ (i j : Fin d),
            ∫ (x : Fin d → ℝ), x i * x j ∂μ = (if i = j then 1 else 0) + a * (v i * v j)) →
          (∀ (i : Fin d),
              MeasureTheory.Measure.map (fun x => x i) μ =
                ProbabilityTheory.gaussianReal 0 (1 + a * v i ^ 2).toNNReal) →
            DPTheory.Paper16.SparseRecovery.Spiked μ v a
```

### `DPTheory.Paper16.SparseRecovery.axis_unit` (`theorem`, L18149)

```lean
theorem DPTheory.Paper16.SparseRecovery.axis_unit :
∀ {d : ℕ} (j : Fin d),
  DPTheory.Paper16.SparseRecovery.unitVec (DPTheory.Paper16.SparseRecovery.axis j)
```

### `DPTheory.Paper16.SparseRecovery.instIsProbabilityMeasureForallFinRealAxisLaw` (`theorem`, L18154)

```lean
theorem DPTheory.Paper16.SparseRecovery.instIsProbabilityMeasureForallFinRealAxisLaw :
∀ {d : ℕ} (j : Fin d),
  MeasureTheory.IsProbabilityMeasure (DPTheory.Paper16.SparseRecovery.axisLaw j)
```

### `DPTheory.Paper16.SparseRecovery.axis_spiked` (`theorem`, L18157)

```lean
theorem DPTheory.Paper16.SparseRecovery.axis_spiked :
∀ {d : ℕ} (j : Fin d),
  DPTheory.Paper16.SparseRecovery.Spiked (DPTheory.Paper16.SparseRecovery.axisLaw j)
    (DPTheory.Paper16.SparseRecovery.axis j) 1
```

### `DPTheory.Paper16.SparseRecovery.truncated_gaussian` (`theorem`, L18235)

```lean
theorem DPTheory.Paper16.SparseRecovery.truncated_gaussian :
∀ {X : Type u_1} [inst : MeasurableSpace X] {μ : MeasureTheory.Measure X}
  [MeasureTheory.IsProbabilityMeasure μ] {f : X → ℝ},
  Measurable f →
    ∀ {s B : ℝ},
      0 < B →
        s ∈ Set.Icc 0 2 →
          MeasureTheory.Measure.map f μ = ProbabilityTheory.gaussianReal 0 s.toNNReal →
            |∫ (x : X), min (f x ^ 2) B ∂μ - s| ≤ 12 / B
```

### `DPTheory.Paper16.theorem4_sparsePCA_gibbs_projector_risk` (`theorem`, L18267)

```lean
theorem DPTheory.Paper16.theorem4_sparsePCA_gibbs_projector_risk :
∀ {d n k : ℕ} {U : Type u_1} [inst : Fintype U] [inst_1 : Nonempty U] [inst_2 : MeasurableSpace U]
  [DiscreteMeasurableSpace U] (embed : U → Fin d → ℝ),
  (∀ (u : U), DPTheory.Paper16.SparseRecovery.unitVec (embed u)) →
    (∀ (v : Fin d → ℝ),
        DPTheory.Paper16.SparseRecovery.unitVec v →
          {j | v j ≠ 0}.card ≤ k → ∃ u, 63 / 64 ≤ (∑ i, v i * embed u i) ^ 2) →
      ∀ {B ρ L δ t : ℝ},
        0 < n →
          0 < B →
            0 < ρ →
              0 < L →
                0 < δ →
                  12 / B ≤ δ →
                    ↑(Fintype.card U) * (B ^ 2 / ↑n / δ ^ 2) ≤ 1 / 64 →
                      t ≤ ↑n * √(2 * ρ) * B⁻¹ * (3 * L / 64 - 4 * δ) →
                        ↑(Fintype.card U) * Real.exp (-t) ≤ 1 / 64 →
                          DPTheory.ProbZCDP
                              (fun D => (DPTheory.Paper16.sparsePCAGibbsPMF embed B ρ D).toMeasure)
                              DPTheory.HammingAdj ρ ∧
                            ∀ (v : Fin d → ℝ) (a : ℝ) (μ : MeasureTheory.Measure (Fin d → ℝ)),
                              MeasureTheory.IsProbabilityMeasure μ →
                                DPTheory.Paper16.SparseRecovery.unitVec v →
                                  {j | v j ≠ 0}.card ≤ k →
                                    a ∈ Set.Icc L 1 →
                                      (∀ (u : U),
                                          MeasureTheory.Measure.map (fun x => ∑ i, embed u i * x i)
                                              μ =
                                            ProbabilityTheory.gaussianReal 0
                                              (1 + a * (∑ i, v i * embed u i) ^ 2).toNNReal) →
                                        (∫⁻ (D : Fin n → Fin d → ℝ),
                                            ∫⁻ (u : U),
                                              ENNReal.ofReal
                                                (DPTheory.Paper16.SparseRecovery.loss v
                                                  (embed
                                                    u)) ∂(DPTheory.Paper16.sparsePCAGibbsPMF embed B
                                                  ρ
                                                  D).toMeasure ∂MeasureTheory.Measure.pi fun x =>
                                              μ) ≤
                                          ENNReal.ofReal (1 / 4)
```

### `DPTheory.Paper16.powerLawModel_weighted_coordRisk` (`theorem`, L18381)

```lean
theorem DPTheory.Paper16.powerLawModel_weighted_coordRisk :
∀ {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (α β : ℝ) (j : Fin d) (a : ℝ),
  (DPTheory.Paper16.powerLawModel d n hd hn α β).w j *
      (DPTheory.Paper16.powerLawModel d n hd hn α β).coordRisk j a =
    (↑(↑j + 1) ^ β + a)⁻¹
```

### `DPTheory.Paper16.powerLawModel_weightedRisk` (`theorem`, L18399)

```lean
theorem DPTheory.Paper16.powerLawModel_weightedRisk :
∀ {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (α β : ℝ) (a : Fin d → ℝ),
  (DPTheory.Paper16.powerLawModel d n hd hn α β).weightedRisk a = ∑ j, (↑(↑j + 1) ^ β + a j)⁻¹
```

### `DPTheory.Paper16.powerLaw_tail_sum_le` (`theorem`, L18406)

```lean
theorem DPTheory.Paper16.powerLaw_tail_sum_le :
∀ {d k : ℕ},
  1 ≤ k → ∀ {β : ℝ}, 1 < β → ∑ j with k ≤ ↑j, ↑(↑j + 1) ^ (-β) ≤ (β - 1)⁻¹ * ↑k ^ (-(β - 1))
```

### `DPTheory.Paper16.theorem4_power_law_geom_mean_identity` (`theorem`, L18497)

```lean
theorem DPTheory.Paper16.theorem4_power_law_geom_mean_identity :
∀ {n : ℕ},
  1 ≤ n →
    ∀ {ρ α β : ℝ},
      0 < ρ →
        1 < α →
          1 < β →
            have S := ↑n ^ (-((β - 1) / β));
            have A₀ := ↑n ^ ((α + 1) / β) / (↑n ^ 2 * ρ);
            A₀ ^ ((β - 1) / (α + β)) * S ^ ((α + 1) / (α + β)) =
              (↑n * √ρ) ^ (-(2 * (β - 1) / (α + β)))
```

### `DPTheory.Paper16.theorem4_power_law_exponent_flattening` (`theorem`, L18528)

```lean
theorem DPTheory.Paper16.theorem4_power_law_exponent_flattening :
∀ {α β : ℝ},
  1 < β →
    β < α → 2 * (β - 1) / (α + β) < (β - 1) / β ∧ 2 * (β - 1) / (α + β) < 2 * (β - 1) / (β + 1)
```

### `DPTheory.Paper16.theorem4_power_law_nonDP` (`theorem`, L18543)

```lean
theorem DPTheory.Paper16.theorem4_power_law_nonDP :
∀ {d n : ℕ} (hd1 : 1 ≤ d) (hn : 1 ≤ n) {α β : ℝ},
  1 < β →
    ↑n ^ (1 / β) ≤ ↑d →
      1 / 4 * ↑n ^ (-((β - 1) / β)) ≤ (DPTheory.Paper16.powerLawModel d n hd1 hn α β).nonDPRisk ∧
        (DPTheory.Paper16.powerLawModel d n hd1 hn α β).nonDPRisk ≤
          (1 + (β - 1)⁻¹) * ↑n ^ (-((β - 1) / β))
```

### `DPTheory.Paper16.theorem4_power_law_wf` (`theorem`, L18703)

```lean
theorem DPTheory.Paper16.theorem4_power_law_wf :
∀ {d n : ℕ} (hd1 : 1 ≤ d) (hn : 1 ≤ n) {α β ρ : ℝ},
  1 < β →
    ∀ (hρ : 0 < ρ),
      ↑n ^ (1 / β) ≤ ↑d →
        2 ≤ (2 * ↑n ^ 2 * ρ) ^ (1 / (β + 1)) →
          (2 * ↑n ^ 2 * ρ) ^ (1 / (β + 1)) ≤ ↑n ^ (1 / β) →
            have M := DPTheory.Paper16.powerLawModel d n hd1 hn α β;
            have tStar := (2 * ↑n ^ 2 * ρ) ^ (1 / (β + 1));
            1 / 6 * tStar ^ (-(β - 1)) ≤ M.locFrontier ρ hρ ∧
              M.locFrontier ρ hρ ≤ M.exactFrontier ρ hρ ∧
                M.exactFrontier ρ hρ ≤ 2 * M.locFrontier ρ hρ ∧
                  M.locFrontier ρ hρ ≤ (1 + (β - 1)⁻¹) * tStar ^ (-(β - 1))
```

### `DPTheory.Paper16.theorem4_power_law_iso_upper` (`theorem`, L18930)

```lean
theorem DPTheory.Paper16.theorem4_power_law_iso_upper :
∀ {d n : ℕ} (hd1 : 1 ≤ d) (hn : 1 ≤ n) {α β ρ : ℝ},
  1 < α →
    1 < β →
      0 < ρ →
        1 ≤ min d ⌊(↑n * √ρ) ^ (2 / (α + β))⌋₊ →
          have M := DPTheory.Paper16.powerLawModel d n hd1 hn α β;
          have k := min d ⌊(↑n * √ρ) ^ (2 / (α + β))⌋₊;
          have ηSq := (2 * ↑n ^ 2 * ρ)⁻¹ * ∑ j with ↑j < k, ↑(↑j + 1) ^ α;
          have a_iso := fun j => if ↑j < k then ↑n / (1 + ↑n * M.lam j * ηSq) else 0;
          (∀ (j : Fin d), a_iso j ∈ Set.Ico 0 ↑n) ∧
            M.InAvgCondCMI (M.fisherGaussianKernel a_iso) ρ ∧
              M.weightedRisk a_iso ≤
                M.nonDPRisk + ((1 + (α - 1)⁻¹) / 2 + (β - 1)⁻¹) * ↑k ^ (-(β - 1))
```

### `DPTheory.Paper16.powerLawModel_priorRisk` (`theorem`, L19109)

```lean
theorem DPTheory.Paper16.powerLawModel_priorRisk :
∀ {d n : ℕ} (hd1 : 1 ≤ d) (hn : 1 ≤ n) (α β : ℝ),
  (DPTheory.Paper16.powerLawModel d n hd1 hn α β).priorRisk = DPTheory.Paper16.powerLawZeta d β
```

### `DPTheory.Paper16.powerLawModel_wellLocalized` (`theorem`, L19119)

```lean
theorem DPTheory.Paper16.powerLawModel_wellLocalized :
∀ {d n : ℕ} (hd1 : 1 ≤ d) (hn : 1 ≤ n) {α β : ℝ},
  0 ≤ β →
    ∀ (j : Fin d),
      (DPTheory.Paper16.powerLawModel d n hd1 hn α β).tauSq j ≤
        ((DPTheory.Paper16.powerLawModel d n hd1 hn α β).lam j)⁻¹
```

### `DPTheory.Paper16.powerLawZeta_bounds` (`theorem`, L19130)

```lean
theorem DPTheory.Paper16.powerLawZeta_bounds :
∀ {d : ℕ},
  1 ≤ d →
    ∀ {β : ℝ},
      1 < β →
        1 ≤ DPTheory.Paper16.powerLawZeta d β ∧ DPTheory.Paper16.powerLawZeta d β ≤ 1 + (β - 1)⁻¹
```

### `DPTheory.Paper16.powerLaw_sum_rpow_ge` (`theorem`, L19154)

```lean
theorem DPTheory.Paper16.powerLaw_sum_rpow_ge :
∀ {d k : ℕ}, k ≤ d → ∀ {α : ℝ}, 0 < α → (α + 1)⁻¹ * ↑k ^ (α + 1) ≤ ∑ j with ↑j < k, ↑(↑j + 1) ^ α
```

### `DPTheory.Paper16.rpow_weighted_geom_le_max` (`theorem`, L19205)

```lean
theorem DPTheory.Paper16.rpow_weighted_geom_le_max :
∀ {x y θ : ℝ}, 0 ≤ x → 0 ≤ y → 0 ≤ θ → θ ≤ 1 → x ^ θ * y ^ (1 - θ) ≤ max x y
```

### `DPTheory.Paper16.exp_two_sub_one_le_mul` (`theorem`, L19222)

```lean
theorem DPTheory.Paper16.exp_two_sub_one_le_mul :
∀ {ρ ρ_max : ℝ}, 0 < ρ → ρ ≤ ρ_max → Real.exp (2 * ρ) - 1 ≤ (Real.exp (2 * ρ_max) - 1) / ρ_max * ρ
```

### `DPTheory.Paper16.theorem4_power_law_wf_all_regimes` (`theorem`, L19356)

```lean
theorem DPTheory.Paper16.theorem4_power_law_wf_all_regimes :
∀ {d n : ℕ} (hd1 : 1 ≤ d) (hn : 1 ≤ n) {α β ρ : ℝ},
  1 < β →
    ∀ (hρ : 0 < ρ),
      ↑n ^ (1 / β) ≤ ↑d →
        have M := DPTheory.Paper16.powerLawModel d n hd1 hn α β;
        have R_wf :=
          min (DPTheory.Paper16.powerLawZeta d β)
            (↑n ^ (-((β - 1) / β)) + (↑n * √ρ) ^ (-(2 * (β - 1) / (β + 1))));
        have c_lo := min ((1 + 2 ^ (β + 1)) * (1 + (β - 1)⁻¹))⁻¹ (1 / 24);
        have c_hi := 2 ^ (β - 1) * (1 + (β - 1)⁻¹);
        0 < c_lo ∧
          c_lo * R_wf ≤ M.locFrontier ρ hρ ∧
            M.locFrontier ρ hρ ≤ M.exactFrontier ρ hρ ∧
              M.exactFrontier ρ hρ ≤ 2 * M.locFrontier ρ hρ ∧
                M.locFrontier ρ hρ ≤ c_hi * R_wf ∧
                  M.exactFrontier ρ hρ ≤ DPTheory.Paper16.powerLawZeta d β
```

### `DPTheory.Paper16.SpectralModel.truncIsoAlloc_fisherNoiseVar` (`theorem`, L19597)

```lean
theorem DPTheory.Paper16.SpectralModel.truncIsoAlloc_fisherNoiseVar :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {k : ℕ} {ηSq : ℝ},
  0 < ηSq → ∀ {j : Fin d}, ↑j < k → M.fisherNoiseVar (M.truncIsoAlloc k ηSq) j = ηSq
```

### `DPTheory.Paper16.theorem4_power_law_iso_lower` (`theorem`, L19743)

```lean
theorem DPTheory.Paper16.theorem4_power_law_iso_lower :
∀ {d n : ℕ} (hd1 : 1 ≤ d) (hn : 1 ≤ n) {α β ρ ρ_max : ℝ},
  1 < α →
    1 < β →
      0 < ρ →
        ρ ≤ ρ_max →
          ↑n ^ (1 / β) ≤ ↑d →
            ∀ k ≤ d,
              ∀ {ηSq : ℝ},
                0 < ηSq →
                  (DPTheory.Paper16.powerLawModel d n hd1 hn α β).InAvgCondCMI
                      ((DPTheory.Paper16.powerLawModel d n hd1 hn α β).fisherGaussianKernel
                        ((DPTheory.Paper16.powerLawModel d n hd1 hn α β).truncIsoAlloc k ηSq))
                      ρ →
                    have M := DPTheory.Paper16.powerLawModel d n hd1 hn α β;
                    have M_ρ := (Real.exp (2 * ρ_max) - 1) / ρ_max;
                    have c_η := ((α + 1) * M_ρ)⁻¹;
                    have c_iso_lo :=
                      1 / 2 * min (min (1 / 4) (2 ^ (-β))) (1 / 2 * min 1 c_η * 2 ^ (-(α + 1))) *
                        (1 + (β - 1)⁻¹)⁻¹;
                    have R_iso :=
                      min (DPTheory.Paper16.powerLawZeta d β)
                        (↑n ^ (-((β - 1) / β)) + (↑n * √ρ) ^ (-(2 * (β - 1) / (α + β))));
                    0 < c_iso_lo ∧ c_iso_lo * R_iso ≤ M.weightedRisk (M.truncIsoAlloc k ηSq)
```

### `DPTheory.Paper16.theorem4_power_law_iso_upper_all_regimes` (`theorem`, L20010)

```lean
theorem DPTheory.Paper16.theorem4_power_law_iso_upper_all_regimes :
∀ {d n : ℕ} (hd1 : 1 ≤ d) (hn : 1 ≤ n) {α β ρ : ℝ},
  1 < α →
    1 < β →
      0 < ρ →
        ↑n ^ (1 / β) ≤ ↑d →
          have M := DPTheory.Paper16.powerLawModel d n hd1 hn α β;
          have k := min d ⌊(↑n * √ρ) ^ (2 / (α + β))⌋₊;
          have ηSq := (2 * ↑n ^ 2 * ρ)⁻¹ * ∑ j with ↑j < k, ↑(↑j + 1) ^ α;
          have a_iso := M.truncIsoAlloc k ηSq;
          have C_iso_hi := 1 + (β - 1)⁻¹ + ((1 + (α - 1)⁻¹) / 2 + (β - 1)⁻¹) * 2 ^ (β - 1);
          have R_iso :=
            min (DPTheory.Paper16.powerLawZeta d β)
              (↑n ^ (-((β - 1) / β)) + (↑n * √ρ) ^ (-(2 * (β - 1) / (α + β))));
          (∀ (j : Fin d), a_iso j ∈ Set.Ico 0 ↑n) ∧
            M.InAvgCondCMI (M.fisherGaussianKernel a_iso) ρ ∧
              M.weightedRisk a_iso ≤ C_iso_hi * R_iso
```

### `DPTheory.Paper16.theorem4_power_law_iso_strict_zcdp` (`theorem`, L20134)

```lean
theorem DPTheory.Paper16.theorem4_power_law_iso_strict_zcdp :
∀ {d n : ℕ} (hd1 : 1 ≤ d) (hn : 1 ≤ n) {α β ρ β₀ B : ℝ},
  1 < α →
    1 < β →
      0 < ρ →
        0 < β₀ →
          β₀ < 1 →
            2 ≤ B →
              ↑n ^ (1 / β) ≤ ↑d →
                have M := DPTheory.Paper16.powerLawModel d n hd1 hn α β;
                have ρ_eff := DPTheory.Paper16.SpectralModel.wellEffBudget n ρ β₀;
                have k := min d ⌊(↑n * √ρ_eff) ^ (2 / (α + β))⌋₊;
                have ηSq_zcdp :=
                  2 * DPTheory.Paper16.SpectralModel.wellClipFactor n β₀ / (↑n ^ 2 * ρ) *
                    ∑ j with ↑j < k, ↑(↑j + 1) ^ α;
                have u_iso := fun j => if ↑j < k then (M.lam j * ηSq_zcdp)⁻¹ else 0;
                have C_iso_hi :=
                  2 * (1 + (β - 1)⁻¹) + ((1 + (α - 1)⁻¹) / 2 + (β - 1)⁻¹) * 2 ^ (β - 1);
                have R_iso_eff :=
                  min (DPTheory.Paper16.powerLawZeta d β)
                    (↑n ^ (-((β - 1) / β)) + (↑n * √ρ_eff) ^ (-(2 * (β - 1) / (α + β))));
                DPTheory.ProbZCDP (fun D => (M.wellLocalizedAllocKernel u_iso ρ B) D)
                    DPTheory.HammingAdj ρ ∧
                  M.estimatorWeightedRisk (M.wellLocalizedAllocKernel u_iso ρ B) id ≤
                    C_iso_hi * R_iso_eff +
                      (4 * B ^ 2 * β₀ +
                          8 *
                            (B * DPTheory.Paper16.stdNormalPDF B +
                              (1 - DPTheory.Paper16.stdNormalCDF B))) *
                        DPTheory.Paper16.powerLawZeta d β
```

### `DPTheory.Paper16.theorem4_harmonic_power_law_blowup` (`theorem`, L20250)

```lean
theorem DPTheory.Paper16.theorem4_harmonic_power_law_blowup :
∀ {d n k : ℕ} (hd1 : 1 ≤ d) (hn : 1 ≤ n),
  1 ≤ k →
    k ≤ d →
      ∀ {α β ρ : ℝ},
        0 < α →
          0 < ρ →
            have M := DPTheory.Paper16.powerLawModel d n hd1 hn α β;
            have η_full := ↑d / (2 * ↑n ^ 2 * ρ) * (DPTheory.Paper16.harmonicMean M.lam)⁻¹;
            have η_trunc := (2 * ↑n ^ 2 * ρ)⁻¹ * ∑ j with ↑j < k, ↑(↑j + 1) ^ α;
            (α + 1)⁻¹ * (↑d / ↑k) ^ (α + 1) ≤ η_full / η_trunc ∧
              η_full / η_trunc ≤ (α + 1) * (↑d / ↑k) ^ (α + 1)
```

## 3. Compiled Non-Vacuity Witnesses (10)

### `DPTheory.Paper16.witness_sparsePCA_projector_recovery` (`theorem`, L18194)

```lean
theorem DPTheory.Paper16.witness_sparsePCA_projector_recovery :
have n := 10 ^ 40;
have v := DPTheory.Paper16.SparseRecovery.axis 1;
have z := DPTheory.Paper16.SparseRecovery.axis 0;
have μ := DPTheory.Paper16.SparseRecovery.axisLaw 1;
have K :=
  DPTheory.Paper16.sparsePCAPolyMech DPTheory.Paper16.witness_sparsePCA_projector_recovery._proof_1
    20000000000 2048 2;
DPTheory.Paper16.SparseRecovery.Spiked μ v 1 ∧
  1 / 4 < DPTheory.Paper16.SparseRecovery.loss v z ∧
    DPTheory.ProbZCDP K DPTheory.HammingAdj 2 ∧
      (∫⁻ (X : Fin n → Fin 16 → ℝ),
          ∫⁻ (Y : Fin n → Fin 16 → ℝ),
            ∫⁻ (q : (Fin 2 → Fin 16) × (Fin 2 → Fin 2 → ℝ)),
              ENNReal.ofReal
                (DPTheory.Paper16.SparseRecovery.loss v
                  (DPTheory.Paper16.SparseRecovery.decode z 1 (1 / 512)
                    q)) ∂K
                (Fin.append X
                  Y) ∂MeasureTheory.Measure.pi fun x => μ ∂MeasureTheory.Measure.pi fun x => μ) ≤
        ENNReal.ofReal (1 / 4)
```

### `DPTheory.Paper16.CompiledWitnesses.witness_lemma1_zcdp_and_cmi` (`theorem`, L20346)

```lean
theorem DPTheory.Paper16.CompiledWitnesses.witness_lemma1_zcdp_and_cmi :
have K :=
  DPTheory.Paper16.CompiledWitnesses.anisoModel2D.wellLocalizedKernel
    DPTheory.Paper16.CompiledWitnesses.witness_lemma1_zcdp_and_cmi._proof_1
    DPTheory.Paper16.CompiledWitnesses.witness_lemma1_zcdp_and_cmi._proof_2
    DPTheory.Paper16.CompiledWitnesses.witness_lemma1_zcdp_and_cmi._proof_3 2;
DPTheory.ProbZCDP (fun D => K D) DPTheory.HammingAdj (1 / 2) ∧
  (∀ (D D' : Fin 2 → Fin 2 → ℝ),
      DPTheory.HammingDist D D' ≤ 2 →
        DPTheory.renyiDiv 2 (K D) (K D') ≤ ENNReal.ofReal (2 * ↑2 ^ 2 * (1 / 2)) ∧
          InformationTheory.klDiv (K D) (K D') ≤ ENNReal.ofReal (↑2 ^ 2 * (1 / 2))) ∧
    DPTheory.Paper16.CompiledWitnesses.anisoModel2D.InAvgCondCMI K (1 / 2) ∧
      DPTheory.Paper16.CompiledWitnesses.anisoModel2D.groupSubsetCMI K Finset.univ ≤
        ENNReal.ofReal (↑2 ^ 2 * (1 / 2))
```

### `DPTheory.Paper16.CompiledWitnesses.witness_theorem1_exact_waterfilling` (`theorem`, L20367)

```lean
theorem DPTheory.Paper16.CompiledWitnesses.witness_theorem1_exact_waterfilling :
have aStar := DPTheory.Paper16.CompiledWitnesses.anisoModel2D.exactOptAlloc 1 ⋯;
have KStar := DPTheory.Paper16.CompiledWitnesses.anisoModel2D.fisherGaussianKernel aStar;
have θStar := DPTheory.Paper16.CompiledWitnesses.anisoModel2D.fisherBayesEstimator aStar;
(∃! ν,
    0 < ν ∧
      ν < DPTheory.Paper16.CompiledWitnesses.anisoModel2D.maxWaterLevel ∧
        DPTheory.Paper16.CompiledWitnesses.anisoModel2D.totalCostAt ν = 1) ∧
  (DPTheory.Paper16.CompiledWitnesses.anisoModel2D.exactFrontier 1 ⋯ <
      DPTheory.Paper16.CompiledWitnesses.anisoModel2D.weightedRisk fun x => 0) ∧
    DPTheory.Paper16.CompiledWitnesses.anisoModel2D.locFrontier 1 ⋯ ≤
        DPTheory.Paper16.CompiledWitnesses.anisoModel2D.exactFrontier 1 ⋯ ∧
      DPTheory.Paper16.CompiledWitnesses.anisoModel2D.exactFrontier 1 ⋯ ≤
          2 * DPTheory.Paper16.CompiledWitnesses.anisoModel2D.locFrontier 1 ⋯ ∧
        ((∀ (j : Fin 2),
              DPTheory.Paper16.CompiledWitnesses.anisoModel2D.postVar 2 j <
                DPTheory.Paper16.CompiledWitnesses.anisoModel2D.estimatorCoordRisk KStar θStar j) ∧
            (∀ (j : Fin 2),
                DPTheory.Paper16.CompiledWitnesses.anisoModel2D.effSampleSize j
                    (DPTheory.Paper16.CompiledWitnesses.anisoModel2D.estimatorCoordRisk KStar θStar
                      j) ∈
                  Set.Ico 0 2) ∧
              ∑ j,
                  DPTheory.Paper16.phiCost 2
                    (DPTheory.Paper16.CompiledWitnesses.anisoModel2D.effSampleSize j
                      (DPTheory.Paper16.CompiledWitnesses.anisoModel2D.estimatorCoordRisk KStar
                        θStar j)) ≤
                1) ∧
          (∀ {𝓜 : Type} [inst : MeasurableSpace 𝓜]
              (K : ProbabilityTheory.Kernel (Fin 2 → Fin 2 → ℝ) 𝓜) (θhat : 𝓜 → Fin 2 → ℝ),
              DPTheory.Paper16.CompiledWitnesses.anisoModel2D.AdmissibleCondCMI K θhat 1 →
                DPTheory.Paper16.CompiledWitnesses.anisoModel2D.exactFrontier 1 ⋯ ≤
                  DPTheory.Paper16.CompiledWitnesses.anisoModel2D.estimatorWeightedRisk K θhat) ∧
            DPTheory.Paper16.CompiledWitnesses.anisoModel2D.AdmissibleCondCMI KStar θStar 1 ∧
              DPTheory.Paper16.CompiledWitnesses.anisoModel2D.estimatorWeightedRisk KStar θStar =
                DPTheory.Paper16.CompiledWitnesses.anisoModel2D.exactFrontier 1 ⋯
```

### `DPTheory.Paper16.CompiledWitnesses.witness_theorem2_and_corollary1` (`theorem`, L20401)

```lean
theorem DPTheory.Paper16.CompiledWitnesses.witness_theorem2_and_corollary1 :
have aHalf := fun x => 1 / 2;
have KFish := DPTheory.Paper16.CompiledWitnesses.anisoModel2D.fisherGaussianKernel aHalf;
have θFish := DPTheory.Paper16.CompiledWitnesses.anisoModel2D.fisherBayesEstimator aHalf;
have KUnit :=
  DPTheory.Paper16.CompiledWitnesses.unitModel1D.wellLocalizedKernel
    DPTheory.Paper16.CompiledWitnesses.witness_lemma1_zcdp_and_cmi._proof_1
    DPTheory.Paper16.CompiledWitnesses.witness_lemma1_zcdp_and_cmi._proof_2
    DPTheory.Paper16.CompiledWitnesses.witness_lemma1_zcdp_and_cmi._proof_3 2;
have θ₀ := fun x x_1 => 0;
DPTheory.Paper16.CompiledWitnesses.anisoModel2D.avgGroupCMI KFish 1 =
    ENNReal.ofReal (DPTheory.Paper16.CompiledWitnesses.anisoModel2D.groupFrontierCost 1 aHalf) ∧
  (∀ (j : Fin 2),
      DPTheory.Paper16.CompiledWitnesses.anisoModel2D.postVar 2 j <
        DPTheory.Paper16.CompiledWitnesses.anisoModel2D.estimatorCoordRisk KFish θFish j) ∧
    1 / 2 *
          ∑ j,
            Real.log
              (DPTheory.Paper16.CompiledWitnesses.anisoModel2D.tauSq j /
                min
                  (DPTheory.Paper16.CompiledWitnesses.anisoModel2D.estimatorCoordRisk KFish θFish j)
                  (DPTheory.Paper16.CompiledWitnesses.anisoModel2D.tauSq j)) <
        1 / 2 *
          ∑ j,
            Real.log
              ((DPTheory.Paper16.CompiledWitnesses.anisoModel2D.tauSq j -
                  DPTheory.Paper16.CompiledWitnesses.anisoModel2D.postVar 2 j) /
                (min
                    (DPTheory.Paper16.CompiledWitnesses.anisoModel2D.estimatorCoordRisk KFish θFish
                      j)
                    (DPTheory.Paper16.CompiledWitnesses.anisoModel2D.tauSq j) -
                  DPTheory.Paper16.CompiledWitnesses.anisoModel2D.postVar 2 j)) ∧
      DPTheory.Paper16.CompiledWitnesses.unitModel1D.postVar 1 0 <
          DPTheory.Paper16.CompiledWitnesses.unitModel1D.estimatorCoordRisk KUnit θ₀ 0 ∧
        1 / 2 *
            ∑ j,
              Real.log
                ((DPTheory.Paper16.CompiledWitnesses.unitModel1D.tauSq j -
                    DPTheory.Paper16.CompiledWitnesses.unitModel1D.postVar 1 j) /
                  (min
                      (DPTheory.Paper16.CompiledWitnesses.unitModel1D.estimatorCoordRisk KUnit θ₀ j)
                      (DPTheory.Paper16.CompiledWitnesses.unitModel1D.tauSq j) -
                    DPTheory.Paper16.CompiledWitnesses.unitModel1D.postVar 1 j)) ≤
          1 ^ 2 * (1 / 2)
```

### `DPTheory.Paper16.CompiledWitnesses.witness_propositions_1_and_2` (`theorem`, L20446)

```lean
theorem DPTheory.Paper16.CompiledWitnesses.witness_propositions_1_and_2 :
have K :=
  DPTheory.Paper16.CompiledWitnesses.unitModel1D.wellLocalizedKernel
    DPTheory.Paper16.CompiledWitnesses.witness_lemma1_zcdp_and_cmi._proof_1
    DPTheory.Paper16.CompiledWitnesses.witness_lemma1_zcdp_and_cmi._proof_2
    DPTheory.Paper16.CompiledWitnesses.witness_lemma1_zcdp_and_cmi._proof_3 2;
DPTheory.Paper16.CompiledWitnesses.anisoModel2D.normalizedGroupBound (fun x => 1 / 2) (3 / 2) ≤
    max (DPTheory.Paper16.CompiledWitnesses.anisoModel2D.normalizedGroupBound (fun x => 1 / 2) 1)
      (DPTheory.Paper16.CompiledWitnesses.anisoModel2D.normalizedGroupBound (fun x => 1 / 2) 2) ∧
  ∑ j, DPTheory.Paper16.phiCost 2 (1 / 2) <
      DPTheory.Paper16.CompiledWitnesses.anisoModel2D.normalizedGroupBound (fun x => 1 / 2) 1 ∧
    (∃! h,
        h ∈ Set.Ioo 0 (1 - Real.exp (-2 * (1 / 2))) ∧
          DPTheory.Paper16.SpectralModel.prop2RateFn h = 1 / 2) ∧
      DPTheory.Paper16.CompiledWitnesses.unitModel1D.postVar 1 0 +
            (DPTheory.Paper16.CompiledWitnesses.unitModel1D.tauSq 0 -
                DPTheory.Paper16.CompiledWitnesses.unitModel1D.postVar 1 0) *
              Real.exp (-2 * (1 / 2)) <
          DPTheory.Paper16.CompiledWitnesses.unitModel1D.tauSq 0 -
            (DPTheory.Paper16.CompiledWitnesses.unitModel1D.tauSq 0 -
                DPTheory.Paper16.CompiledWitnesses.unitModel1D.postVar 1 0) *
              DPTheory.Paper16.SpectralModel.prop2HMax (1 / 2) ∧
        DPTheory.Paper16.CompiledWitnesses.unitModel1D.tauSq 0 -
            (DPTheory.Paper16.CompiledWitnesses.unitModel1D.tauSq 0 -
                DPTheory.Paper16.CompiledWitnesses.unitModel1D.postVar 1 0) *
              DPTheory.Paper16.SpectralModel.prop2HMax (1 / 2) ≤
          DPTheory.Paper16.CompiledWitnesses.unitModel1D.estimatorCoordRisk K id 0
```

### `DPTheory.Paper16.CompiledWitnesses.witness_appendixA_lemmas` (`theorem`, L20505)

```lean
theorem DPTheory.Paper16.CompiledWitnesses.witness_appendixA_lemmas :
have s := fun x u => if u = 0 then min (x ^ 2) 1 else 1 - min (x ^ 2) 1;
(MeasureTheory.Measure.pi fun x => ProbabilityTheory.gaussianReal 0 1)
      {g | 2 * (1 + √(2 * 1)) ^ 2 ≤ ∑ j, 1 * g j ^ 2} ≤
    ENNReal.ofReal (Real.exp (-1)) ∧
  s 0 0 ≠ s 1 0 ∧
    DPTheory.ProbZCDP (fun D => (DPTheory.Paper16.gibbsPMF s 1 D).toMeasure) DPTheory.HammingAdj
      (1 ^ 2 / (2 * 2 ^ 2))
```

### `DPTheory.Paper16.CompiledWitnesses.witness_theorem3_strict_zcdp` (`theorem`, L20538)

```lean
theorem DPTheory.Paper16.CompiledWitnesses.witness_theorem3_strict_zcdp :
have hρ := DPTheory.Paper16.CompiledWitnesses.witness_lemma1_zcdp_and_cmi._proof_1;
have hβ₀ := DPTheory.Paper16.CompiledWitnesses.witness_lemma1_zcdp_and_cmi._proof_2;
have hβ₀1 := DPTheory.Paper16.CompiledWitnesses.witness_lemma1_zcdp_and_cmi._proof_3;
let ρWide := 8 * DPTheory.Paper16.SpectralModel.twoStageClipFactor 20000 (1 / 4);
have hρW := DPTheory.Paper16.CompiledWitnesses.witness_theorem3_strict_zcdp._proof_1;
DPTheory.ProbZCDP
    (fun D => (DPTheory.Paper16.CompiledWitnesses.unitModel1D.wellLocalizedKernel hρ hβ₀ hβ₀1 2) D)
    DPTheory.HammingAdj (1 / 2) ∧
  DPTheory.Paper16.CompiledWitnesses.unitModel1D.estimatorWeightedRisk
        (DPTheory.Paper16.CompiledWitnesses.unitModel1D.wellLocalizedKernel hρ hβ₀ hβ₀1 2) id ≤
      DPTheory.Paper16.CompiledWitnesses.unitModel1D.locFrontier
            (DPTheory.Paper16.SpectralModel.wellEffBudget 1 (1 / 2) (1 / 4)) ⋯ +
          DPTheory.Paper16.CompiledWitnesses.unitModel1D.nonDPRisk +
        (4 * 2 ^ 2 * (1 / 4) +
            8 * (2 * DPTheory.Paper16.stdNormalPDF 2 + (1 - DPTheory.Paper16.stdNormalCDF 2))) *
          ∑ j,
            DPTheory.Paper16.CompiledWitnesses.unitModel1D.w j *
              DPTheory.Paper16.CompiledWitnesses.unitModel1D.tauSq j ∧
    DPTheory.ProbZCDP
        (fun D => (DPTheory.Paper16.CompiledWitnesses.unitModel1D.twoStageKernel hρ hβ₀ hβ₀1 2) D)
        DPTheory.HammingAdj (1 / 2) ∧
      DPTheory.Paper16.CompiledWitnesses.unitModel1D.locFrontier (1 / 2 / 2)
            DPTheory.Paper16.CompiledWitnesses.witness_theorem3_strict_zcdp._proof_2 ≤
          2 * DPTheory.Paper16.CompiledWitnesses.unitModel1D.locFrontier (1 / 2) hρ ∧
        (DPTheory.Paper16.CompiledWitnesses.unitModel1D.wideActiveSet hρ hβ₀ hβ₀1).card = 0 ∧
          DPTheory.Paper16.CompiledWitnesses.unitModel1D.estimatorWeightedRisk
                (DPTheory.Paper16.CompiledWitnesses.unitModel1D.twoStageKernel hρ hβ₀ hβ₀1 2) id ≤
              DPTheory.Paper16.CompiledWitnesses.unitModel1D.locFrontier
                    (DPTheory.Paper16.SpectralModel.twoStageEffBudget 1 (1 / 2) (1 / 4)) ⋯ +
                  DPTheory.Paper16.CompiledWitnesses.unitModel1D.nonDPRisk +
                (4 * 2 ^ 2 * (0 + 1 / 4) +
                    8 *
                      (2 * DPTheory.Paper16.stdNormalPDF 2 +
                        (1 - DPTheory.Paper16.stdNormalCDF 2))) *
                  ∑ j,
                    DPTheory.Paper16.CompiledWitnesses.unitModel1D.w j *
                      DPTheory.Paper16.CompiledWitnesses.unitModel1D.tauSq j ∧
            DPTheory.ProbZCDP
                (fun D =>
                  (DPTheory.Paper16.CompiledWitnesses.wideModelActive1D.twoStageKernel hρW hβ₀ hβ₀1
                      2)
                    D)
                DPTheory.HammingAdj ρWide ∧
              (DPTheory.Paper16.CompiledWitnesses.wideModelActive1D.wideActiveSet hρW hβ₀
                      hβ₀1).card =
                  1 ∧
                DPTheory.Paper16.CompiledWitnesses.wideModelActive1D.totalHistBins hρW hβ₀ hβ₀1 2 =
                    8 ∧
                  DPTheory.Paper16.CompiledWitnesses.wideModelActive1D.estimatorWeightedRisk
                      (DPTheory.Paper16.CompiledWitnesses.wideModelActive1D.twoStageKernel hρW hβ₀
                        hβ₀1 2)
                      id ≤
                    DPTheory.Paper16.CompiledWitnesses.wideModelActive1D.locFrontier
                          (DPTheory.Paper16.SpectralModel.twoStageEffBudget 20000 ρWide (1 / 4)) ⋯ +
                        DPTheory.Paper16.CompiledWitnesses.wideModelActive1D.nonDPRisk +
                      (4 * 2 ^ 2 * (2 * 1 * Real.exp (-(2 - 1) ^ 2 / 2) + 1 / 4 + 1 / 4) +
                          8 *
                            (2 * DPTheory.Paper16.stdNormalPDF 2 +
                              (1 - DPTheory.Paper16.stdNormalCDF 2))) *
                        ∑ j,
                          DPTheory.Paper16.CompiledWitnesses.wideModelActive1D.w j *
                            DPTheory.Paper16.CompiledWitnesses.wideModelActive1D.tauSq j
```

### `DPTheory.Paper16.CompiledWitnesses.witness_theorem3_noncircular_tuning` (`theorem`, L20631)

```lean
theorem DPTheory.Paper16.CompiledWitnesses.witness_theorem3_noncircular_tuning :
have γ :=
  min 1
    (1 / 2 *
        DPTheory.Paper16.CompiledWitnesses.wideModelActive1D.locFrontier (1 / 2)
          DPTheory.Paper16.CompiledWitnesses.witness_lemma1_zcdp_and_cmi._proof_1 /
      ∑ j,
        DPTheory.Paper16.CompiledWitnesses.wideModelActive1D.w j *
          DPTheory.Paper16.CompiledWitnesses.wideModelActive1D.tauSq j);
have L := Real.log (64 * ↑DPTheory.Paper16.CompiledWitnesses.wideModelActive1D.KWide / γ);
have B := 2 + 2 * √(2 * L);
have β₀ := γ / (16 * B ^ 2);
have β₁ := β₀ / 2;
0 < γ ∧
  γ ≤ 1 ∧
    2 ≤ B ∧
      0 < β₀ ∧
        β₀ < 1 / 2 ∧
          0 < β₁ ∧
            β₁ < 1 / 2 ∧
              ∀ k_wide ≤ DPTheory.Paper16.CompiledWitnesses.wideModelActive1D.KWide,
                have β_loc :=
                  if k_wide = 0 then 0 else 2 * ↑k_wide * Real.exp (-(B - 1) ^ 2 / 2) + β₁;
                (4 * B ^ 2 * (β_loc + β₀) +
                      8 *
                        (B * DPTheory.Paper16.stdNormalPDF B +
                          (1 - DPTheory.Paper16.stdNormalCDF B))) *
                    ∑ j,
                      DPTheory.Paper16.CompiledWitnesses.wideModelActive1D.w j *
                        DPTheory.Paper16.CompiledWitnesses.wideModelActive1D.tauSq j ≤
                  1 / 2 *
                    DPTheory.Paper16.CompiledWitnesses.wideModelActive1D.locFrontier (1 / 2)
                      DPTheory.Paper16.CompiledWitnesses.witness_lemma1_zcdp_and_cmi._proof_1
```

### `DPTheory.Paper16.CompiledWitnesses.witness_sparsePCA_distinct_peeling` (`theorem`, L20652)

```lean
theorem DPTheory.Paper16.CompiledWitnesses.witness_sparsePCA_distinct_peeling :
∀ (D : Fin 2 → Fin 3 → ℝ) (j₀ : Fin 3) (B_diag η : ℝ),
  have S₁ := fun x => j₀;
  ((DPTheory.Paper16.sparsePCAPeelStepKernel
            DPTheory.Paper16.CompiledWitnesses.witness_sparsePCA_distinct_peeling._proof_2 B_diag η)
          (D, S₁))
        {j₀} =
      0 ∧
    (∀ (j : Fin 3),
        j ≠ j₀ →
          0 <
            ((DPTheory.Paper16.sparsePCAPeelStepKernel
                  DPTheory.Paper16.CompiledWitnesses.witness_sparsePCA_distinct_peeling._proof_2
                  B_diag η)
                (D, S₁))
              {j}) ∧
      ((DPTheory.Paper16.sparsePCAPeelKernel B_diag η 2
              DPTheory.Paper16.CompiledWitnesses.witness_sparsePCA_distinct_peeling._proof_4)
            D)
          {S | Function.Injective S} =
        1
```

### `DPTheory.Paper16.CompiledWitnesses.witness_theorem4_unknown_basis` (`theorem`, L20676)

```lean
theorem DPTheory.Paper16.CompiledWitnesses.witness_theorem4_unknown_basis :
let U90 := !![0, -1; 1, 0];
have hU90 := DPTheory.Paper16.CompiledWitnesses.witness_theorem4_unknown_basis._proof_1;
have Mpl :=
  DPTheory.Paper16.powerLawModel 4 16
    DPTheory.Paper16.CompiledWitnesses.witness_theorem4_unknown_basis._proof_3
    DPTheory.Paper16.CompiledWitnesses.witness_theorem4_unknown_basis._proof_5 3 2;
have ηFull := ↑4 / (2 * ↑16 ^ 2 * 1) * (DPTheory.Paper16.harmonicMean Mpl.lam)⁻¹;
have ηTrunc2 := (2 * ↑16 ^ 2 * 1)⁻¹ * ∑ j with ↑j < 2, ↑(↑j + 1) ^ 3;
have R_wf :=
  min (DPTheory.Paper16.powerLawZeta 4 2)
    (↑16 ^ (-((2 - 1) / 2)) + (↑16 * √1) ^ (-(2 * (2 - 1) / (2 + 1))));
have c_wf_lo := min ((1 + 2 ^ (2 + 1)) * (1 + (2 - 1)⁻¹))⁻¹ (1 / 24);
have c_wf_hi := 2 ^ (2 - 1) * (1 + (2 - 1)⁻¹);
have kIso := min 4 ⌊(↑16 * √1) ^ (2 / (3 + 2))⌋₊;
have ηIso := (2 * ↑16 ^ 2 * 1)⁻¹ * ∑ j with ↑j < kIso, ↑(↑j + 1) ^ 3;
have aIso := Mpl.truncIsoAlloc kIso ηIso;
have C_iso_hi := 1 + (2 - 1)⁻¹ + ((1 + (3 - 1)⁻¹) / 2 + (2 - 1)⁻¹) * 2 ^ (2 - 1);
have R_iso :=
  min (DPTheory.Paper16.powerLawZeta 4 2)
    (↑16 ^ (-((2 - 1) / 2)) + (↑16 * √1) ^ (-(2 * (2 - 1) / (3 + 2))));
have c_iso_lo :=
  1 / 2 *
      min (min (1 / 4) (2 ^ (-2)))
        (1 / 2 * min 1 ((3 + 1) * ((Real.exp (2 * 1) - 1) / 1))⁻¹ * 2 ^ (-(3 + 1))) *
    (1 + (2 - 1)⁻¹)⁻¹;
have L_well := DPTheory.Paper16.SpectralModel.wellClipFactor 16 (1 / 4);
have ρIsoZ := 4 * L_well;
have ρ_eff := DPTheory.Paper16.SpectralModel.wellEffBudget 16 ρIsoZ (1 / 4);
have kIsoZ := min 4 ⌊(↑16 * √ρ_eff) ^ (2 / (3 + 2))⌋₊;
have ηIsoZ :=
  2 * DPTheory.Paper16.SpectralModel.wellClipFactor 16 (1 / 4) / (↑16 ^ 2 * ρIsoZ) *
    ∑ j with ↑j < kIsoZ, ↑(↑j + 1) ^ 3;
have uIsoZ := fun j => if ↑j < kIsoZ then (Mpl.lam j * ηIsoZ)⁻¹ else 0;
have C_iso_zcdp := 2 * (1 + (2 - 1)⁻¹) + ((1 + (3 - 1)⁻¹) / 2 + (2 - 1)⁻¹) * 2 ^ (2 - 1);
have R_iso_eff :=
  min (DPTheory.Paper16.powerLawZeta 4 2)
    (↑16 ^ (-((2 - 1) / 2)) + (↑16 * √ρ_eff) ^ (-(2 * (2 - 1) / (3 + 2))));
(∀ {ηSq : ℝ},
    DPTheory.Paper16.CompiledWitnesses.anisoModel2D.RotatedInAvgCondCMI U90 hU90
        (DPTheory.Paper16.CompiledWitnesses.anisoModel2D.sphericalGaussianKernel ηSq) 1 →
      0 < ηSq ∧
        ↑2 / (↑2 ^ 2 * (Real.exp (2 * 1) - 1)) *
            (DPTheory.Paper16.harmonicMean DPTheory.Paper16.CompiledWitnesses.anisoModel2D.lam)⁻¹ ≤
          ηSq) ∧
  DPTheory.Paper16.CompiledWitnesses.anisoModel2D.RotatedInAvgCondCMI U90 hU90
      (DPTheory.Paper16.CompiledWitnesses.anisoModel2D.sphericalGaussianKernel
        (↑2 / (2 * ↑2 ^ 2 * 1) *
          (DPTheory.Paper16.harmonicMean DPTheory.Paper16.CompiledWitnesses.anisoModel2D.lam)⁻¹))
      1 ∧
    (3 + 1)⁻¹ * (↑4 / ↑2) ^ (3 + 1) ≤ ηFull / ηTrunc2 ∧
      ηFull / ηTrunc2 ≤ (3 + 1) * (↑4 / ↑2) ^ (3 + 1) ∧
        DPTheory.ProbZCDP
            (fun D =>
              (DPTheory.Paper16.sparsePCAGibbsPMF (fun u j => if ↑u = ↑j then 1 else 0) 1 1
                  D).toMeasure)
            DPTheory.HammingAdj 1 ∧
          DPTheory.ProbZCDP
              (DPTheory.Paper16.sparsePCAPolyMech
                DPTheory.Paper16.CompiledWitnesses.witness_sparsePCA_distinct_peeling._proof_4 1 1
                1)
              DPTheory.HammingAdj 1 ∧
            (∀ (D : Fin (2 + 2) → Fin 3 → ℝ),
                (DPTheory.Paper16.sparsePCAPolyMech
                      DPTheory.Paper16.CompiledWitnesses.witness_sparsePCA_distinct_peeling._proof_4
                      1 1 1 D)
                    {q | Function.Injective q.1} =
                  1) ∧
              2 * (2 - 1) / (3 + 2) < (2 - 1) / 2 ∧
                1 / 4 * ↑16 ^ (-((2 - 1) / 2)) ≤ Mpl.nonDPRisk ∧
                  Mpl.nonDPRisk ≤ (1 + (2 - 1)⁻¹) * ↑16 ^ (-((2 - 1) / 2)) ∧
                    c_wf_lo * R_wf ≤ Mpl.locFrontier 1 ⋯ ∧
                      Mpl.locFrontier 1 ⋯ ≤ Mpl.exactFrontier 1 ⋯ ∧
                        Mpl.exactFrontier 1 ⋯ ≤ 2 * Mpl.locFrontier 1 ⋯ ∧
                          Mpl.locFrontier 1 ⋯ ≤ c_wf_hi * R_wf ∧
                            Mpl.exactFrontier 1 ⋯ ≤ DPTheory.Paper16.powerLawZeta 4 2 ∧
                              1 ≤ kIso ∧
                                Mpl.InAvgCondCMI (Mpl.fisherGaussianKernel aIso) 1 ∧
                                  Mpl.weightedRisk aIso ≤ C_iso_hi * R_iso ∧
                                    c_iso_lo * R_iso ≤ Mpl.weightedRisk aIso ∧
                                      1 ≤ kIsoZ ∧
                                        DPTheory.ProbZCDP
                                            (fun D =>
                                              (Mpl.wellLocalizedAllocKernel uIsoZ ρIsoZ 2) D)
                                            DPTheory.HammingAdj ρIsoZ ∧
                                          Mpl.estimatorWeightedRisk
                                              (Mpl.wellLocalizedAllocKernel uIsoZ ρIsoZ 2) id ≤
                                            C_iso_zcdp * R_iso_eff +
                                              (4 * 2 ^ 2 * (1 / 4) +
                                                  8 *
                                                    (2 * DPTheory.Paper16.stdNormalPDF 2 +
                                                      (1 - DPTheory.Paper16.stdNormalCDF 2))) *
                                                DPTheory.Paper16.powerLawZeta 4 2
```

## 4. Negative-Control / Anti-Gaming Theorems (6)

### `DPTheory.Paper16.CompiledWitnesses.neg_ctrl_zero_measure_not_probZCDP` (`theorem`, L20818)

```lean
theorem DPTheory.Paper16.CompiledWitnesses.neg_ctrl_zero_measure_not_probZCDP :
∀ (ρ : ℝ), ¬DPTheory.ProbZCDP (fun x => 0) DPTheory.HammingAdj ρ
```

### `DPTheory.Paper16.CompiledWitnesses.neg_ctrl_identity_not_probZCDP` (`theorem`, L20827)

```lean
theorem DPTheory.Paper16.CompiledWitnesses.neg_ctrl_identity_not_probZCDP :
∀ (ρ : ℝ), ¬DPTheory.ProbZCDP (fun D => MeasureTheory.Measure.dirac (D 0 0)) DPTheory.HammingAdj ρ
```

### `DPTheory.Paper16.CompiledWitnesses.neg_ctrl_unclipped_fisher_not_probZCDP` (`theorem`, L20854)

```lean
theorem DPTheory.Paper16.CompiledWitnesses.neg_ctrl_unclipped_fisher_not_probZCDP :
∀ (ρ : ℝ),
  ¬DPTheory.ProbZCDP
      (fun D =>
        (DPTheory.Paper16.CompiledWitnesses.unitModel1D.fisherGaussianKernel fun x => 1 / 2) D)
      DPTheory.HammingAdj ρ
```

### `DPTheory.Paper16.CompiledWitnesses.neg_ctrl_suboptimal_alloc_strictly_worse` (`theorem`, L20891)

```lean
theorem DPTheory.Paper16.CompiledWitnesses.neg_ctrl_suboptimal_alloc_strictly_worse :
DPTheory.Paper16.CompiledWitnesses.anisoModel2D.exactFrontier 1 ⋯ <
  DPTheory.Paper16.CompiledWitnesses.anisoModel2D.weightedRisk fun x => 0
```

### `DPTheory.Paper16.CompiledWitnesses.neg_ctrl_classical_rd_vacuous_at_unit` (`theorem`, L20904)

```lean
theorem DPTheory.Paper16.CompiledWitnesses.neg_ctrl_classical_rd_vacuous_at_unit :
DPTheory.Paper16.CompiledWitnesses.unitModel1D.tauSq 0 * Real.exp (-2 * (1 / 2)) <
    DPTheory.Paper16.CompiledWitnesses.unitModel1D.postVar 1 0 ∧
  DPTheory.Paper16.CompiledWitnesses.unitModel1D.postVar 1 0 <
    DPTheory.Paper16.CompiledWitnesses.unitModel1D.postVar 1 0 +
      (DPTheory.Paper16.CompiledWitnesses.unitModel1D.tauSq 0 -
          DPTheory.Paper16.CompiledWitnesses.unitModel1D.postVar 1 0) *
        Real.exp (-2 * (1 / 2))
```

### `DPTheory.Paper16.CompiledWitnesses.neg_ctrl_admissible_rejects_zero_and_negative` (`theorem`, L20925)

```lean
theorem DPTheory.Paper16.CompiledWitnesses.neg_ctrl_admissible_rejects_zero_and_negative :
(∀ (ρ : ℝ),
    ¬DPTheory.Paper16.CompiledWitnesses.unitModel1D.AdmissibleCondCMI 0 (fun x x_1 => 0) ρ) ∧
  ¬DPTheory.Paper16.CompiledWitnesses.unitModel1D.AdmissibleCondCMI
      (DPTheory.Paper16.CompiledWitnesses.unitModel1D.fisherGaussianKernel fun x => 0)
      (fun x x_1 => 0) (-1)
```

## 5. Index of Remaining Public Declarations (1)

| Line | Kind | Declaration |
|---:|---|---|
| L17960 | `def` | `DPTheory.Paper16.SparseRecovery.clippedEntry` |
