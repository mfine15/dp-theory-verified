# Kernel SpecAudit Ledger: `Paper16_Waterfilling.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/Paper16_Waterfilling.lean` |
| Module | `DPTheory.Papers.Paper16_Waterfilling` |
| SHA-256 | `c0e9340ad1dba9a537da1ed542c3a75522ddb443bdf00d562a28d6f764bffd37` |
| Line Count | 20,136 |
| Total Local Kernel Declarations | 1,143 |
| User-Visible Declarations | 450 (439 public, 11 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 0 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 102 / 102 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 9 |
| Negative-Control / Anti-Gaming Theorems | 6 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (109)

### `DPTheory.Paper16.SpectralModel` (`structure`, L163)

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

### `DPTheory.Paper16.SpectralModel.postVar` (`def`, L191)

```lean
def DPTheory.Paper16.SpectralModel.postVar :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → ℕ → Fin d → ℝ
:=
fun {d n} M k j => ((M.tauSq j)⁻¹ + ↑k * M.lam j)⁻¹
```

### `DPTheory.Paper16.SpectralModel.nonDPRisk` (`def`, L242)

```lean
def DPTheory.Paper16.SpectralModel.nonDPRisk :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → ℝ
:=
fun {d n} M => ∑ j, M.w j * M.postVar n j
```

### `DPTheory.Paper16.SpectralModel.priorRisk` (`def`, L245)

```lean
def DPTheory.Paper16.SpectralModel.priorRisk :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → ℝ
:=
fun {d n} M => ∑ j, M.w j * M.tauSq j
```

### `DPTheory.Paper16.SpectralModel.effSampleSize` (`def`, L258)

```lean
def DPTheory.Paper16.SpectralModel.effSampleSize :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → Fin d → ℝ → ℝ
:=
fun {d n} M j r => ((min r (M.tauSq j))⁻¹ - (M.tauSq j)⁻¹) / M.lam j
```

### `DPTheory.Paper16.SpectralModel.looSNR` (`def`, L262)

```lean
def DPTheory.Paper16.SpectralModel.looSNR :
ℕ → ℝ → ℝ
:=
fun n a => a / (↑n * (↑n - a))
```

### `DPTheory.Paper16.SpectralModel.effFromSNR` (`def`, L266)

```lean
def DPTheory.Paper16.SpectralModel.effFromSNR :
ℕ → ℝ → ℝ
:=
fun n q => ↑n ^ 2 * q / (1 + ↑n * q)
```

### `DPTheory.Paper16.SpectralModel.coordRisk` (`def`, L270)

```lean
def DPTheory.Paper16.SpectralModel.coordRisk :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → Fin d → ℝ → ℝ
:=
fun {d n} M j a => ((M.tauSq j)⁻¹ + M.lam j * a)⁻¹
```

### `DPTheory.Paper16.SpectralModel.weightedRisk` (`def`, L274)

```lean
def DPTheory.Paper16.SpectralModel.weightedRisk :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → (Fin d → ℝ) → ℝ
:=
fun {d n} M a => ∑ j, M.w j * M.coordRisk j (a j)
```

### `DPTheory.Paper16.gaussianVecMech` (`def`, L1357)

```lean
def DPTheory.Paper16.gaussianVecMech :
{α : Type u_1} → {k : ℕ} → (α → Fin k → ℝ) → (Fin k → ℝ≥0) → α → MeasureTheory.Measure (Fin k → ℝ)
:=
fun {α} {k} q v x => MeasureTheory.Measure.pi fun j => ProbabilityTheory.gaussianReal (q x j) (v j)
```

### `DPTheory.Paper16.condMI` (`def`, L1422)

```lean
def DPTheory.Paper16.condMI :
{𝓨 : Type u_1} →
  {𝓩 : Type u_2} →
    {𝓜 : Type u_3} →
      [inst : MeasurableSpace 𝓨] →
        [inst_1 : MeasurableSpace 𝓩] →
          [inst_2 : MeasurableSpace 𝓜] →
            MeasureTheory.Measure 𝓨 →
              ProbabilityTheory.Kernel 𝓨 𝓩 → ProbabilityTheory.Kernel (𝓨 × 𝓩) 𝓜 → ℝ≥0∞
:=
fun {𝓨} {𝓩} {𝓜} [MeasurableSpace 𝓨] [MeasurableSpace 𝓩] [MeasurableSpace 𝓜] μY κZ κM =>
  have μYZZ' := μY ⊗ₘ κZ ⊗ₘ κZ.comap Prod.fst ⋯;
  have P_true := μY ⊗ₘ κZ ⊗ₘ κM;
  have P_indep :=
    MeasureTheory.Measure.map (fun p => (p.1.1, p.2)) (μYZZ' ⊗ₘ κM.comap (fun p => (p.1.1, p.2)) ⋯);
  InformationTheory.klDiv P_true P_indep
```

### `DPTheory.Paper16.SpectralModel.priorMeasure` (`def`, L1951)

```lean
def DPTheory.Paper16.SpectralModel.priorMeasure :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → MeasureTheory.Measure (Fin d → ℝ)
:=
fun {d n} M =>
  MeasureTheory.Measure.pi fun j => ProbabilityTheory.gaussianReal 0 (M.tauSq j).toNNReal
```

### `DPTheory.Paper16.SpectralModel.sampleLaw` (`def`, L1960)

```lean
def DPTheory.Paper16.SpectralModel.sampleLaw :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → (Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ)
:=
fun {d n} M θ =>
  MeasureTheory.Measure.pi fun j => ProbabilityTheory.gaussianReal (θ j) (M.lam j)⁻¹.toNNReal
```

### `DPTheory.Paper16.SpectralModel.sampleKernel` (`def`, L2011)

```lean
def DPTheory.Paper16.SpectralModel.sampleKernel :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → ProbabilityTheory.Kernel (Fin d → ℝ) (Fin d → ℝ)
:=
fun {d n} M => { toFun := M.sampleLaw, measurable' := ⋯ }
```

### `DPTheory.Paper16.SpectralModel.datasetLaw` (`def`, L2020)

```lean
def DPTheory.Paper16.SpectralModel.datasetLaw :
{d n : ℕ} →
  DPTheory.Paper16.SpectralModel d n → (Fin d → ℝ) → MeasureTheory.Measure (Fin n → Fin d → ℝ)
:=
fun {d n} M θ => MeasureTheory.Measure.pi fun x => M.sampleLaw θ
```

### `DPTheory.Paper16.SpectralModel.datasetKernel` (`def`, L2037)

```lean
def DPTheory.Paper16.SpectralModel.datasetKernel :
{d n : ℕ} →
  DPTheory.Paper16.SpectralModel d n → ProbabilityTheory.Kernel (Fin d → ℝ) (Fin n → Fin d → ℝ)
:=
fun {d n} M => { toFun := M.datasetLaw, measurable' := ⋯ }
```

### `DPTheory.Paper16.SpectralModel.priorDatasetLaw` (`def`, L2046)

```lean
def DPTheory.Paper16.SpectralModel.priorDatasetLaw :
{d n : ℕ} →
  DPTheory.Paper16.SpectralModel d n → MeasureTheory.Measure ((Fin d → ℝ) × (Fin n → Fin d → ℝ))
:=
fun {d n} M => M.priorMeasure ⊗ₘ M.datasetKernel
```

### `DPTheory.Paper16.SpectralModel.jointLaw` (`def`, L2055)

```lean
def DPTheory.Paper16.SpectralModel.jointLaw :
{d n : ℕ} →
  DPTheory.Paper16.SpectralModel d n →
    {𝓜 : Type u_1} →
      [inst : MeasurableSpace 𝓜] →
        ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) 𝓜 →
          MeasureTheory.Measure (((Fin d → ℝ) × (Fin n → Fin d → ℝ)) × 𝓜)
:=
fun {d n} M {𝓜} [MeasurableSpace 𝓜] K => M.priorDatasetLaw ⊗ₘ K.comap Prod.snd ⋯
```

### `DPTheory.Paper16.SpectralModel.estimatorCoordRisk` (`def`, L2068)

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

### `DPTheory.Paper16.SpectralModel.estimatorWeightedRisk` (`def`, L2077)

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

### `DPTheory.Paper16.insertAt` (`def`, L2084)

```lean
def DPTheory.Paper16.insertAt :
{d n : ℕ} → (i : Fin n) → ({ k // k ≠ i } → Fin d → ℝ) → (Fin d → ℝ) → Fin n → Fin d → ℝ
:=
fun {d n} i D_minus x k => if h : k = i then x else D_minus ⟨k, h⟩
```

### `DPTheory.Paper16.SpectralModel.condLOOCMI` (`def`, L2110)

```lean
def DPTheory.Paper16.SpectralModel.condLOOCMI :
{d n : ℕ} →
  DPTheory.Paper16.SpectralModel d n →
    {𝓜 : Type u_1} →
      [inst : MeasurableSpace 𝓜] → ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) 𝓜 → Fin n → ℝ≥0∞
:=
fun {d n} M {𝓜} [MeasurableSpace 𝓜] K i =>
  have μY :=
    M.priorMeasure ⊗ₘ
      { toFun := fun θ => MeasureTheory.Measure.pi fun x => M.sampleLaw θ, measurable' := ⋯ };
  have κZ := M.sampleKernel.comap Prod.fst ⋯;
  have κM := K.comap (fun p => DPTheory.Paper16.insertAt i p.1.2 p.2) ⋯;
  DPTheory.Paper16.condMI μY κZ κM
```

### `DPTheory.Paper16.SpectralModel.InAvgCondCMI` (`def`, L2127)

```lean
def DPTheory.Paper16.SpectralModel.InAvgCondCMI :
{d n : ℕ} →
  DPTheory.Paper16.SpectralModel d n →
    {𝓜 : Type u_1} →
      [inst : MeasurableSpace 𝓜] → ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) 𝓜 → ℝ → Prop
:=
fun {d n} M {𝓜} [MeasurableSpace 𝓜] K ρ => ∑ i, M.condLOOCMI K i ≤ ENNReal.ofReal (↑n * ρ)
```

### `DPTheory.Paper16.SpectralModel.AdmissibleCondCMI` (`def`, L2138)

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

### `DPTheory.Paper16.insertBlock` (`def`, L2149)

```lean
def DPTheory.Paper16.insertBlock :
{d n : ℕ} →
  (S : Finset (Fin n)) → ({ k // k ∉ S } → Fin d → ℝ) → (↥S → Fin d → ℝ) → Fin n → Fin d → ℝ
:=
fun {d n} S D_compl D_S k => if h : k ∈ S then D_S ⟨k, h⟩ else D_compl ⟨k, h⟩
```

### `DPTheory.Paper16.SpectralModel.groupSubsetCMI` (`def`, L2178)

```lean
def DPTheory.Paper16.SpectralModel.groupSubsetCMI :
{d n : ℕ} →
  DPTheory.Paper16.SpectralModel d n →
    {𝓜 : Type u_1} →
      [inst : MeasurableSpace 𝓜] →
        ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) 𝓜 → Finset (Fin n) → ℝ≥0∞
:=
fun {d n} M {𝓜} [MeasurableSpace 𝓜] K S =>
  let P_split :=
    MeasureTheory.Measure.map (fun D => (fun k => D ↑k, fun k => D ↑k))
      (MeasureTheory.Measure.map Prod.snd M.priorDatasetLaw);
  have κM := K.comap (fun p => DPTheory.Paper16.insertBlock S p.1 p.2) ⋯;
  DPTheory.Paper16.condMI P_split.fst P_split.condKernel κM
```

### `DPTheory.Paper16.phiCost` (`def`, L2264)

```lean
def DPTheory.Paper16.phiCost :
ℕ → ℝ → ℝ
:=
fun n a => 1 / 2 * Real.log (1 + a / (↑n * (↑n - a)))
```

### `DPTheory.Paper16.SpectralModel.kktB` (`def`, L2494)

```lean
def DPTheory.Paper16.SpectralModel.kktB :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → Fin d → ℝ
:=
fun {d n} M j => (M.tauSq j)⁻¹
```

### `DPTheory.Paper16.SpectralModel.kktS` (`def`, L2497)

```lean
def DPTheory.Paper16.SpectralModel.kktS :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → Fin d → ℝ
:=
fun {d n} M j => ↑n * ((M.tauSq j)⁻¹ + ↑n * M.lam j)
```

### `DPTheory.Paper16.SpectralModel.kktK` (`def`, L2501)

```lean
def DPTheory.Paper16.SpectralModel.kktK :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → ℝ → Fin d → ℝ
:=
fun {d n} M ν j => M.w j * M.lam j / ν
```

### `DPTheory.Paper16.SpectralModel.optSNR` (`def`, L2522)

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

### `DPTheory.Paper16.SpectralModel.optEffSample` (`def`, L2530)

```lean
def DPTheory.Paper16.SpectralModel.optEffSample :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → ℝ → Fin d → ℝ
:=
fun {d n} M ν j => DPTheory.Paper16.SpectralModel.effFromSNR n (M.optSNR ν j)
```

### `DPTheory.Paper16.SpectralModel.totalCostAt` (`def`, L2534)

```lean
def DPTheory.Paper16.SpectralModel.totalCostAt :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → ℝ → ℝ
:=
fun {d n} M ν => 1 / 2 * ∑ j, Real.log (1 + M.optSNR ν j)
```

### `DPTheory.Paper16.SpectralModel.maxWaterLevel` (`def`, L2768)

```lean
def DPTheory.Paper16.SpectralModel.maxWaterLevel :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → ℝ
:=
fun {d n} M => Finset.univ.sup' ⋯ fun j => M.w j * M.lam j * M.tauSq j ^ 2
```

### `DPTheory.Paper16.SpectralModel.exactWaterLevel` (`def`, L2932)

```lean
def DPTheory.Paper16.SpectralModel.exactWaterLevel :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → (ρ : ℝ) → 0 < ρ → ℝ
:=
fun {d n} M ρ hρ => Classical.choose ⋯
```

### `DPTheory.Paper16.SpectralModel.exactOptAlloc` (`def`, L2942)

```lean
def DPTheory.Paper16.SpectralModel.exactOptAlloc :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → (ρ : ℝ) → 0 < ρ → Fin d → ℝ
:=
fun {d n} M ρ hρ j => M.optEffSample (M.exactWaterLevel ρ hρ) j
```

### `DPTheory.Paper16.SpectralModel.exactFrontier` (`def`, L2946)

```lean
def DPTheory.Paper16.SpectralModel.exactFrontier :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → (ρ : ℝ) → 0 < ρ → ℝ
:=
fun {d n} M ρ hρ => M.weightedRisk (M.exactOptAlloc ρ hρ)
```

### `DPTheory.Paper16.SpectralModel.locCoordRiskAt` (`def`, L3078)

```lean
def DPTheory.Paper16.SpectralModel.locCoordRiskAt :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → ℝ → Fin d → ℝ
:=
fun {d n} M ν j => max (M.postVar n j) (min (M.tauSq j) √(ν / (M.w j * M.lam j)))
```

### `DPTheory.Paper16.SpectralModel.locAllocAt` (`def`, L3083)

```lean
def DPTheory.Paper16.SpectralModel.locAllocAt :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → ℝ → Fin d → ℝ
:=
fun {d n} M ν j => ((M.locCoordRiskAt ν j)⁻¹ - (M.tauSq j)⁻¹) / M.lam j
```

### `DPTheory.Paper16.SpectralModel.locBudgetAt` (`def`, L3116)

```lean
def DPTheory.Paper16.SpectralModel.locBudgetAt :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → ℝ → ℝ
:=
fun {d n} M ν => ∑ j, M.locAllocAt ν j
```

### `DPTheory.Paper16.SpectralModel.locWaterLevel` (`def`, L3191)

```lean
def DPTheory.Paper16.SpectralModel.locWaterLevel :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → (ρ : ℝ) → 0 < ρ → ℝ
:=
fun {d n} M ρ hρ => Classical.choose ⋯
```

### `DPTheory.Paper16.SpectralModel.locOptAlloc` (`def`, L3195)

```lean
def DPTheory.Paper16.SpectralModel.locOptAlloc :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → (ρ : ℝ) → 0 < ρ → Fin d → ℝ
:=
fun {d n} M ρ hρ j => M.locAllocAt (M.locWaterLevel ρ hρ) j
```

### `DPTheory.Paper16.SpectralModel.locFrontier` (`def`, L3199)

```lean
def DPTheory.Paper16.SpectralModel.locFrontier :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → (ρ : ℝ) → 0 < ρ → ℝ
:=
fun {d n} M ρ hρ => M.weightedRisk (M.locOptAlloc ρ hρ)
```

### `DPTheory.Paper16.sampleMean` (`def`, L4176)

```lean
def DPTheory.Paper16.sampleMean :
{d n : ℕ} → (Fin n → Fin d → ℝ) → Fin d → ℝ
:=
fun {d n} D j => (↑n)⁻¹ * ∑ i, D i j
```

### `DPTheory.Paper16.SpectralModel.fisherNoiseVar` (`def`, L4189)

```lean
def DPTheory.Paper16.SpectralModel.fisherNoiseVar :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → (Fin d → ℝ) → Fin d → ℝ
:=
fun {d n} M a j => if 0 < a j then (↑n - a j) / (↑n * M.lam j * a j) else 0
```

### `DPTheory.Paper16.SpectralModel.fisherGaussianCoordLaw` (`def`, L4203)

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

### `DPTheory.Paper16.SpectralModel.fisherGaussianLaw` (`def`, L4225)

```lean
def DPTheory.Paper16.SpectralModel.fisherGaussianLaw :
{d n : ℕ} →
  DPTheory.Paper16.SpectralModel d n →
    (Fin d → ℝ) → (Fin n → Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ)
:=
fun {d n} M a D => MeasureTheory.Measure.pi fun j => M.fisherGaussianCoordLaw a j D
```

### `DPTheory.Paper16.SpectralModel.fisherGaussianKernel` (`def`, L4235)

```lean
def DPTheory.Paper16.SpectralModel.fisherGaussianKernel :
{d n : ℕ} →
  DPTheory.Paper16.SpectralModel d n →
    (Fin d → ℝ) → ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) (Fin d → ℝ)
:=
fun {d n} M a => { toFun := M.fisherGaussianLaw a, measurable' := ⋯ }
```

### `DPTheory.Paper16.SpectralModel.fisherBayesEstimator` (`def`, L4247)

```lean
def DPTheory.Paper16.SpectralModel.fisherBayesEstimator :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → (Fin d → ℝ) → (Fin d → ℝ) → Fin d → ℝ
:=
fun {d n} M a m j => M.lam j * a j / ((M.tauSq j)⁻¹ + M.lam j * a j) * m j
```

### `DPTheory.Paper16.SpectralModel.bayesEstimator` (`def`, L5745)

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

### `DPTheory.Paper16.SpectralModel.groupCost` (`def`, L7379)

```lean
def DPTheory.Paper16.SpectralModel.groupCost :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → ℕ → Fin d → ℝ → ℝ
:=
fun {d n} M b j a =>
  1 / 2 * Real.log (1 + ↑b * (1 + ↑b * M.lam j * M.postVar (n - b) j) * a / (↑n * (↑n - a)))
```

### `DPTheory.Paper16.SpectralModel.groupFrontierCost` (`def`, L7389)

```lean
def DPTheory.Paper16.SpectralModel.groupFrontierCost :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → ℕ → (Fin d → ℝ) → ℝ
:=
fun {d n} M b a => ∑ j, M.groupCost b j (a j)
```

### `DPTheory.Paper16.SpectralModel.avgGroupCMI` (`def`, L7393)

```lean
def DPTheory.Paper16.SpectralModel.avgGroupCMI :
{d n : ℕ} →
  DPTheory.Paper16.SpectralModel d n →
    {𝓜 : Type u_1} →
      [inst : MeasurableSpace 𝓜] → ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) 𝓜 → ℕ → ℝ≥0∞
:=
fun {d n} M {𝓜} [MeasurableSpace 𝓜] K b =>
  (↑(n.choose b))⁻¹ * ∑ S ∈ Finset.powersetCard b Finset.univ, M.groupSubsetCMI K S
```

### `DPTheory.Paper16.SpectralModel.normalizedGroupBound` (`def`, L10369)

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

### `DPTheory.Paper16.SpectralModel.prop2RateFn` (`def`, L11087)

```lean
def DPTheory.Paper16.SpectralModel.prop2RateFn :
ℝ → ℝ
:=
fun h => -(1 / 2) * Real.log (1 - h) + h ^ 4 / 32
```

### `DPTheory.Paper16.SpectralModel.prop2HMax` (`def`, L11139)

```lean
def DPTheory.Paper16.SpectralModel.prop2HMax :
ℝ → ℝ
:=
fun ρ => if hρ : 0 < ρ then Classical.choose ⋯ else 0
```

### `DPTheory.Paper16.gibbsPMF` (`def`, L12204)

```lean
def DPTheory.Paper16.gibbsPMF :
{n : ℕ} →
  {𝒳 : Type u_1} →
    {𝓤 : Type u_2} → [Fintype 𝓤] → [Nonempty 𝓤] → (𝒳 → 𝓤 → ℝ) → ℝ → (Fin n → 𝒳) → PMF 𝓤
:=
fun {n} {𝒳} {𝓤} [Fintype 𝓤] [Nonempty 𝓤] s η D =>
  DPTheory.boltzmannPMF (η / ↑n) (fun D u => ∑ i, s (D i) u) D
```

### `DPTheory.Paper16.stdNormalPDF` (`def`, L12434)

```lean
def DPTheory.Paper16.stdNormalPDF :
ℝ → ℝ
:=
fun z => (√(2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2)
```

### `DPTheory.Paper16.stdNormalCDF` (`def`, L12438)

```lean
def DPTheory.Paper16.stdNormalCDF :
ℝ → ℝ
:=
fun z => ((ProbabilityTheory.gaussianReal 0 1) (Set.Iic z)).toReal
```

### `DPTheory.Paper16.boxProj` (`def`, L12442)

```lean
def DPTheory.Paper16.boxProj :
ℝ → ℝ → ℝ → ℝ
:=
fun a b x => max a (min b x)
```

### `DPTheory.Paper16.clipBall` (`def`, L12445)

```lean
def DPTheory.Paper16.clipBall :
{m : ℕ} → ℝ → (Fin m → ℝ) → Fin m → ℝ
:=
fun {m} C z =>
  have r := √(∑ j, z j ^ 2);
  if r ≤ C then z else fun j => C / r * z j
```

### `DPTheory.Paper16.gaussianVecKernel` (`def`, L12664)

```lean
def DPTheory.Paper16.gaussianVecKernel :
{α : Type u_1} →
  {k : ℕ} →
    [inst : MeasurableSpace α] →
      (q : α → Fin k → ℝ) →
        (Fin k → ℝ≥0) →
          (∀ (j : Fin k), Measurable fun x => q x j) → ProbabilityTheory.Kernel α (Fin k → ℝ)
:=
fun {α} {k} [MeasurableSpace α] q v hq =>
  { toFun := DPTheory.Paper16.gaussianVecMech q v, measurable' := ⋯ }
```

### `DPTheory.Paper16.SpectralModel.idealEffSize` (`def`, L13319)

```lean
def DPTheory.Paper16.SpectralModel.idealEffSize :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → (Fin d → ℝ) → Fin d → ℝ
:=
fun {d n} _M u j => ↑n * u j / (↑n + u j)
```

### `DPTheory.Paper16.SpectralModel.shrinkageWeight` (`def`, L13323)

```lean
def DPTheory.Paper16.SpectralModel.shrinkageWeight :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → (Fin d → ℝ) → Fin d → ℝ
:=
fun {d n} M u j =>
  have aid := M.idealEffSize u j;
  M.lam j * aid / ((M.tauSq j)⁻¹ + M.lam j * aid)
```

### `DPTheory.Paper16.SpectralModel.precondVec` (`def`, L13328)

```lean
def DPTheory.Paper16.SpectralModel.precondVec :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → Fin d → ℝ
:=
fun {d n} M u θ₀ x j => if 0 < u j then √(M.lam j * u j) * (x j - θ₀ j) else 0
```

### `DPTheory.Paper16.SpectralModel.stage2Query` (`def`, L13332)

```lean
def DPTheory.Paper16.SpectralModel.stage2Query :
{d n : ℕ} →
  DPTheory.Paper16.SpectralModel d n →
    (Fin d → ℝ) → (Fin d → ℝ) → ℝ → (Fin n → Fin d → ℝ) → Fin d → ℝ
:=
fun {d n} M u θ₀ C D j => (↑n)⁻¹ * ∑ i, DPTheory.Paper16.clipBall C (M.precondVec u θ₀ (D i)) j
```

### `DPTheory.Paper16.SpectralModel.stage2RawMech` (`def`, L13337)

```lean
def DPTheory.Paper16.SpectralModel.stage2RawMech :
{d n : ℕ} →
  DPTheory.Paper16.SpectralModel d n →
    (Fin d → ℝ) → (Fin d → ℝ) → ℝ → (Fin n → Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ)
:=
fun {d n} M u θ₀ C D => DPTheory.Paper16.gaussianVecMech (M.stage2Query u θ₀ C) (fun x => 1) D
```

### `DPTheory.Paper16.SpectralModel.stage2Postprocess` (`def`, L13342)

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

### `DPTheory.Paper16.SpectralModel.wellClipFactor` (`def`, L14197)

```lean
def DPTheory.Paper16.SpectralModel.wellClipFactor :
ℕ → ℝ → ℝ
:=
fun n β₀ => (2 + 2 * √(2 * Real.log (2 * ↑n / β₀))) ^ 2
```

### `DPTheory.Paper16.SpectralModel.wellEffBudget` (`def`, L14211)

```lean
def DPTheory.Paper16.SpectralModel.wellEffBudget :
ℕ → ℝ → ℝ → ℝ
:=
fun n ρ β₀ => ρ / (4 * DPTheory.Paper16.SpectralModel.wellClipFactor n β₀)
```

### `DPTheory.Paper16.SpectralModel.stage2RawKernel` (`def`, L14220)

```lean
def DPTheory.Paper16.SpectralModel.stage2RawKernel :
{d n : ℕ} →
  DPTheory.Paper16.SpectralModel d n →
    (Fin d → ℝ) → (Fin d → ℝ) → ℝ → ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) (Fin d → ℝ)
:=
fun {d n} M u θ₀ C => { toFun := M.stage2RawMech u θ₀ C, measurable' := ⋯ }
```

### `DPTheory.Paper16.SpectralModel.stage2AdaptiveRawKernel` (`def`, L14249)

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

### `DPTheory.Paper16.SpectralModel.wellLocalizedKernel` (`def`, L14261)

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

### `DPTheory.Paper16.SpectralModel.wellLocalizedAllocKernel` (`def`, L14522)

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

### `DPTheory.Paper16.SpectralModel.wideAllSet` (`def`, L14741)

```lean
def DPTheory.Paper16.SpectralModel.wideAllSet :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → Finset (Fin d)
:=
fun {d n} M => {j | (M.lam j)⁻¹ < M.tauSq j}
```

### `DPTheory.Paper16.SpectralModel.KWide` (`def`, L14745)

```lean
def DPTheory.Paper16.SpectralModel.KWide :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → ℕ
:=
fun {d n} M => max 1 #M.wideAllSet
```

### `DPTheory.Paper16.SpectralModel.twoStageClipFactor` (`def`, L14749)

```lean
def DPTheory.Paper16.SpectralModel.twoStageClipFactor :
ℕ → ℝ → ℝ
:=
fun n β₀ => (4 + 2 * √(2 * Real.log (2 * ↑n / β₀))) ^ 2
```

### `DPTheory.Paper16.SpectralModel.twoStageEffBudget` (`def`, L14763)

```lean
def DPTheory.Paper16.SpectralModel.twoStageEffBudget :
ℕ → ℝ → ℝ → ℝ
:=
fun n ρ β₀ => ρ / (8 * DPTheory.Paper16.SpectralModel.twoStageClipFactor n β₀)
```

### `DPTheory.Paper16.SpectralModel.wideActiveSet` (`def`, L14772)

```lean
def DPTheory.Paper16.SpectralModel.wideActiveSet :
{d n : ℕ} →
  DPTheory.Paper16.SpectralModel d n → {ρ β₀ : ℝ} → 0 < ρ → 0 < β₀ → β₀ < 1 → Finset (Fin d)
:=
fun {d n} M {ρ β₀} hρ hβ₀ hβ₁ =>
  have u := M.locOptAlloc (DPTheory.Paper16.SpectralModel.twoStageEffBudget n ρ β₀) ⋯;
  {j | 0 < u j ∧ (M.lam j)⁻¹ < M.tauSq j}
```

### `DPTheory.Paper16.SpectralModel.wideHalfBins` (`def`, L14778)

```lean
def DPTheory.Paper16.SpectralModel.wideHalfBins :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → ℝ → Fin d → ℕ
:=
fun {d n} M B j => max 2 ⌈B * √(M.tauSq j * M.lam j)⌉₊
```

### `DPTheory.Paper16.SpectralModel.totalHistBins` (`def`, L14782)

```lean
def DPTheory.Paper16.SpectralModel.totalHistBins :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → {ρ β₀ : ℝ} → 0 < ρ → 0 < β₀ → β₀ < 1 → ℝ → ℕ
:=
fun {d n} M {ρ β₀} hρ hβ₀ hβ₁ B => ∑ j ∈ M.wideActiveSet hρ hβ₀ hβ₁, 2 * M.wideHalfBins B j
```

### `DPTheory.Paper16.SpectralModel.binLeft` (`def`, L14787)

```lean
def DPTheory.Paper16.SpectralModel.binLeft :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → ℝ → Fin d → ℕ → ℝ
:=
fun {d n} M B j m => (↑m - ↑(M.wideHalfBins B j)) * (√(M.lam j))⁻¹
```

### `DPTheory.Paper16.SpectralModel.binCenter` (`def`, L14792)

```lean
def DPTheory.Paper16.SpectralModel.binCenter :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → ℝ → Fin d → ℕ → ℝ
:=
fun {d n} M B j m => (↑m - ↑(M.wideHalfBins B j) + 1 / 2) * (√(M.lam j))⁻¹
```

### `DPTheory.Paper16.SpectralModel.binInterval` (`def`, L14796)

```lean
def DPTheory.Paper16.SpectralModel.binInterval :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → ℝ → Fin d → ℕ → Set ℝ
:=
fun {d n} M B j m => Set.Ico (M.binLeft B j m) (M.binLeft B j m + (√(M.lam j))⁻¹)
```

### `DPTheory.Paper16.SpectralModel.histBinEquiv` (`def`, L14800)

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

### `DPTheory.Paper16.SpectralModel.stage1HistQuery` (`def`, L14811)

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

### `DPTheory.Paper16.SpectralModel.stage1Decode` (`def`, L14916)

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

### `DPTheory.Paper16.SpectralModel.stage1RawKernel` (`def`, L15006)

```lean
def DPTheory.Paper16.SpectralModel.stage1RawKernel :
{d n : ℕ} →
  (M : DPTheory.Paper16.SpectralModel d n) →
    {ρ β₀ : ℝ} →
      (hρ : 0 < ρ) →
        (hβ₀ : 0 < β₀) →
          (hβ₁ : β₀ < 1) →
            (B : ℝ) →
              ℝ≥0 →
                ProbabilityTheory.Kernel (Fin n → Fin d → ℝ)
                  (Fin (M.totalHistBins hρ hβ₀ hβ₁ B) → ℝ)
:=
fun {d n} M {ρ β₀} hρ hβ₀ hβ₁ B v1 =>
  { toFun := DPTheory.Paper16.gaussianVecMech (M.stage1HistQuery hρ hβ₀ hβ₁ B) fun x => v1,
    measurable' := ⋯ }
```

### `DPTheory.Paper16.SpectralModel.twoStageKernel` (`def`, L15022)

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
  if _hk : #(M.wideActiveSet hρ hβ₀ hβ₁) = 0 then
    (M.stage2RawKernel u 0 (↑n * √(ρ / 2))).map (M.stage2Postprocess u 0 B)
  else
    have v1 := (2 * ↑(#(M.wideActiveSet hρ hβ₀ hβ₁)) / ρ).toNNReal;
    have κS1 := M.stage1RawKernel hρ hβ₀ hβ₁ B v1;
    have κS2 := M.stage2AdaptiveRawKernel u (M.stage1Decode hρ hβ₀ hβ₁ B) ⋯ (↑n * √ρ / 2);
    have post := fun q => M.stage2Postprocess u (M.stage1Decode hρ hβ₀ hβ₁ B q.1) B q.2;
    (κS1 ⊗ₖ κS2).map post
```

### `DPTheory.Paper16.harmonicMean` (`def`, L16348)

```lean
def DPTheory.Paper16.harmonicMean :
{d : ℕ} → (Fin d → ℝ) → ℝ
:=
fun {d} lam => ((↑d)⁻¹ * ∑ j, (lam j)⁻¹)⁻¹
```

### `DPTheory.Paper16.SpectralModel.sphericalGaussianKernel` (`def`, L16365)

```lean
def DPTheory.Paper16.SpectralModel.sphericalGaussianKernel :
{d n : ℕ} →
  DPTheory.Paper16.SpectralModel d n → ℝ → ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) (Fin d → ℝ)
:=
fun {d n} _M ηSq =>
  DPTheory.Paper16.gaussianVecKernel DPTheory.Paper16.sampleMean (fun x => ηSq.toNNReal) ⋯
```

### `DPTheory.Paper16.SpectralModel.orthogMeasEquiv` (`def`, L16657)

```lean
def DPTheory.Paper16.SpectralModel.orthogMeasEquiv :
{d : ℕ} → (U : Matrix (Fin d) (Fin d) ℝ) → U.transpose * U = 1 → (Fin d → ℝ) ≃ᵐ (Fin d → ℝ)
:=
fun {d} U hU =>
  { toFun := U.mulVec, invFun := U.transpose.mulVec, left_inv := ⋯, right_inv := ⋯,
    measurable_toFun := ⋯, measurable_invFun := ⋯ }
```

### `DPTheory.Paper16.SpectralModel.rotatedCondLOOCMI` (`def`, L16790)

```lean
def DPTheory.Paper16.SpectralModel.rotatedCondLOOCMI :
{d n : ℕ} →
  DPTheory.Paper16.SpectralModel d n →
    (U : Matrix (Fin d) (Fin d) ℝ) →
      U.transpose * U = 1 →
        {𝓜 : Type u_1} →
          [inst : MeasurableSpace 𝓜] → ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) 𝓜 → Fin n → ℝ≥0∞
:=
fun {d n} M U hU {𝓜} [MeasurableSpace 𝓜] K i =>
  let eU := DPTheory.Paper16.SpectralModel.orthogMeasEquiv U hU;
  let eDminus := MeasurableEquiv.piCongrRight fun x => eU;
  have μY_base :=
    M.priorMeasure ⊗ₘ
      { toFun := fun θ => MeasureTheory.Measure.pi fun x => M.sampleLaw θ, measurable' := ⋯ };
  have μY_rot := MeasureTheory.Measure.map (⇑(eU.prodCongr eDminus)) μY_base;
  have κZ_rot := ((M.sampleKernel.comap Prod.fst ⋯).comap ⇑(eU.prodCongr eDminus).symm ⋯).map ⇑eU;
  have κM_rot := K.comap (fun p => DPTheory.Paper16.insertAt i p.1.2 p.2) ⋯;
  DPTheory.Paper16.condMI μY_rot κZ_rot κM_rot
```

### `DPTheory.Paper16.SpectralModel.RotatedInAvgCondCMI` (`def`, L16813)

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

### `DPTheory.Paper16.sparsePCAGibbsScore` (`def`, L16901)

```lean
def DPTheory.Paper16.sparsePCAGibbsScore :
{d : ℕ} → {𝒩₀ : Type u_1} → (𝒩₀ → Fin d → ℝ) → ℝ → (Fin d → ℝ) → 𝒩₀ → ℝ
:=
fun {d} {𝒩₀} embed B_tr x u => B_tr⁻¹ * min ((∑ j, embed u j * x j) ^ 2) B_tr
```

### `DPTheory.Paper16.sparsePCAGibbsPMF` (`def`, L16907)

```lean
def DPTheory.Paper16.sparsePCAGibbsPMF :
{d n : ℕ} →
  {𝒩₀ : Type u_1} →
    [Fintype 𝒩₀] → [Nonempty 𝒩₀] → (𝒩₀ → Fin d → ℝ) → ℝ → ℝ → (Fin n → Fin d → ℝ) → PMF 𝒩₀
:=
fun {d n} {𝒩₀} [Fintype 𝒩₀] [Nonempty 𝒩₀] embed B_tr ρ D =>
  DPTheory.Paper16.gibbsPMF (DPTheory.Paper16.sparsePCAGibbsScore embed B_tr) (↑n * √(2 * ρ)) D
```

### `DPTheory.Paper16.sparsePCADiagScore` (`def`, L16935)

```lean
def DPTheory.Paper16.sparsePCADiagScore :
{d : ℕ} → ℝ → (Fin d → ℝ) → Fin d → ℝ
:=
fun {d} B_diag x j => B_diag⁻¹ * min (x j ^ 2) B_diag
```

### `DPTheory.Paper16.SparsePCARemaining` (`abbrev`, L16940)

```lean
abbrev DPTheory.Paper16.SparsePCARemaining :
{d r : ℕ} → (Fin r → Fin d) → Type
:=
fun {d r} S => { j // j ∉ Finset.image S Finset.univ }
```

### `DPTheory.Paper16.sparsePCAPeelStepKernel` (`def`, L16956)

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

### `DPTheory.Paper16.sparsePCAPeelKernel` (`def`, L17055)

```lean
def DPTheory.Paper16.sparsePCAPeelKernel :
{d n₁ : ℕ} → ℝ → ℝ → (k : ℕ) → k ≤ d → ProbabilityTheory.Kernel (Fin n₁ → Fin d → ℝ) (Fin k → Fin d)
:=
fun {d n₁} B_diag η_peel x x_1 =>
  Nat.brecOn (motive := fun x =>
    x ≤ d → ProbabilityTheory.Kernel (Fin n₁ → Fin d → ℝ) (Fin x → Fin d)) x
    (DPTheory.Paper16.sparsePCAPeelKernel._f B_diag η_peel) x_1
```

### `DPTheory.Paper16.sparsePCACovQuery` (`def`, L17198)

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

### `DPTheory.Paper16.sparsePCACovKernel` (`def`, L17283)

```lean
def DPTheory.Paper16.sparsePCACovKernel :
{d n₁ n₂ k : ℕ} →
  ℝ →
    ℝ≥0 → ProbabilityTheory.Kernel ((Fin (n₁ + n₂) → Fin d → ℝ) × (Fin k → Fin d)) (Fin (k * k) → ℝ)
:=
fun {d n₁ n₂ k} R σSq_W =>
  DPTheory.Paper16.gaussianVecKernel
    (fun p => DPTheory.Paper16.sparsePCACovQuery p.2 R fun i => p.1 (Fin.natAdd n₁ i))
    (fun x => σSq_W) ⋯
```

### `DPTheory.Paper16.sparsePCAPolyMech` (`def`, L17295)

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
  MeasureTheory.Measure.map (fun q => (q.1, symm q.2)) ((κS1 ⊗ₖ κS2) D)
```

### `DPTheory.Paper16.powerLawModel` (`def`, L17444)

```lean
def DPTheory.Paper16.powerLawModel :
(d n : ℕ) → 1 ≤ d → 1 ≤ n → ℝ → ℝ → DPTheory.Paper16.SpectralModel d n
:=
fun d n hd hn α β =>
  { hd := hd, hn := hn, tauSq := fun j => ↑(↑j + 1) ^ (α - β), lam := fun j => ↑(↑j + 1) ^ (-α),
    w := fun j => ↑(↑j + 1) ^ (-α), htauSq := ⋯, hlam := ⋯, hw := ⋯ }
```

### `DPTheory.Paper16.powerLawZeta` (`def`, L17465)

```lean
def DPTheory.Paper16.powerLawZeta :
ℕ → ℝ → ℝ
:=
fun d β => ∑ j, ↑(↑j + 1) ^ (-β)
```

### `DPTheory.Paper16.SpectralModel.truncIsoAlloc` (`def`, L18678)

```lean
def DPTheory.Paper16.SpectralModel.truncIsoAlloc :
{d n : ℕ} → DPTheory.Paper16.SpectralModel d n → ℕ → ℝ → Fin d → ℝ
:=
fun {d n} M k ηSq j => if ↑j < k then ↑n / (1 + ↑n * M.lam j * ηSq) else 0
```

### `DPTheory.Paper16.CompiledWitnesses.unitModel1D` (`def`, L19410)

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

### `DPTheory.Paper16.CompiledWitnesses.anisoModel2D` (`def`, L19421)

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

### `DPTheory.Paper16.CompiledWitnesses.wideModelActive1D` (`def`, L19614)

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

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (24)

### `DPTheory.Paper16.SpectralModel.theorem1_distortion_vector_converse` (`theorem`, L6521)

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

### `DPTheory.Paper16.SpectralModel.theorem1_exact_infimum` (`theorem`, L7217)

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

### `DPTheory.Paper16.SpectralModel.theorem1_exact_infimum_admissible` (`theorem`, L7243)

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

### `DPTheory.Paper16.SpectralModel.theorem2_finite_group_cmi_strict_floor` (`theorem`, L8743)

```lean
theorem DPTheory.Paper16.SpectralModel.theorem2_finite_group_cmi_strict_floor :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {𝓜 : Type u_1} [inst : MeasurableSpace 𝓜]
  (K : ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) 𝓜) [ProbabilityTheory.IsMarkovKernel K]
  (θhat : 𝓜 → Fin d → ℝ),
  (∀ (j : Fin d), MeasureTheory.MemLp (fun ω => θhat ω.2 j) 2 (M.jointLaw K)) →
    ∀ {b : ℕ},
      1 ≤ b →
        b ≤ n →
          M.avgGroupCMI K b ≠ ∞ →
            (∀ (j : Fin d), M.postVar n j < M.estimatorCoordRisk K θhat j) ∧
              ∀ (j : Fin d), M.effSampleSize j (M.estimatorCoordRisk K θhat j) ∈ Set.Ico 0 ↑n
```

### `DPTheory.Paper16.SpectralModel.theorem2_group_cmi_converse` (`theorem`, L8923)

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

### `DPTheory.Paper16.SpectralModel.corollary1_zcdp_group_hierarchy` (`theorem`, L10088)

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

### `DPTheory.Paper16.SpectralModel.corollary1_indirect_rd_floor` (`theorem`, L10158)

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

### `DPTheory.Paper16.SpectralModel.proposition2_n1_strict_looseness` (`theorem`, L11820)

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

### `DPTheory.Paper16.SpectralModel.theorem3_part1_probZCDP` (`theorem`, L14276)

```lean
theorem DPTheory.Paper16.SpectralModel.theorem3_part1_probZCDP :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {ρ β₀ : ℝ} (hρ : 0 < ρ) (hβ₀ : 0 < β₀)
  (hβ₁ : β₀ < 1) (B : ℝ),
  DPTheory.ProbZCDP (fun D => (M.wellLocalizedKernel hρ hβ₀ hβ₁ B) D) DPTheory.HammingAdj ρ
```

### `DPTheory.Paper16.SpectralModel.theorem3_part1_alloc_probZCDP` (`theorem`, L14535)

```lean
theorem DPTheory.Paper16.SpectralModel.theorem3_part1_alloc_probZCDP :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) (u : Fin d → ℝ) {ρ : ℝ},
  0 < ρ →
    ∀ (B : ℝ),
      DPTheory.ProbZCDP (fun D => (M.wellLocalizedAllocKernel u ρ B) D) DPTheory.HammingAdj ρ
```

### `DPTheory.Paper16.SpectralModel.theorem3_part1_alloc_risk_bound` (`theorem`, L14555)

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

### `DPTheory.Paper16.SpectralModel.theorem3_part1_risk_bound` (`theorem`, L14719)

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

### `DPTheory.Paper16.SpectralModel.theorem3_part2_probZCDP` (`theorem`, L15059)

```lean
theorem DPTheory.Paper16.SpectralModel.theorem3_part2_probZCDP :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {ρ β₀ : ℝ} (hρ : 0 < ρ) (hβ₀ : 0 < β₀)
  (hβ₁ : β₀ < 1) (B : ℝ),
  DPTheory.ProbZCDP (fun D => (M.twoStageKernel hρ hβ₀ hβ₁ B) D) DPTheory.HammingAdj ρ
```

### `DPTheory.Paper16.SpectralModel.theorem3_part2_risk_bound` (`theorem`, L15982)

```lean
theorem DPTheory.Paper16.SpectralModel.theorem3_part2_risk_bound :
∀ {d n : ℕ} (M : DPTheory.Paper16.SpectralModel d n) {ρ β₀ β₁ B : ℝ} (hρ : 0 < ρ) (hβ₀ : 0 < β₀)
  (hβ₀_lt : β₀ < 1 / 2),
  0 < β₁ →
    β₁ < 1 / 2 →
      2 ≤ B →
        #(M.wideActiveSet hρ hβ₀ ⋯) = 0 ∨
            79 * Real.log (4 * ↑(M.totalHistBins hρ hβ₀ ⋯ B) / β₁) ≤ ↑n ∧
              40 *
                  √(↑(#(M.wideActiveSet hρ hβ₀ ⋯)) / ρ *
                      Real.log (4 * ↑(M.totalHistBins hρ hβ₀ ⋯ B) / β₁)) ≤
                ↑n →
          have hβ₀1 := ⋯;
          have k_wide := #(M.wideActiveSet hρ hβ₀ hβ₀1);
          have β_loc := if k_wide = 0 then 0 else 2 * ↑k_wide * Real.exp (-(B - 1) ^ 2 / 2) + β₁;
          M.estimatorWeightedRisk (M.twoStageKernel hρ hβ₀ hβ₀1 B) id ≤
            M.locFrontier (DPTheory.Paper16.SpectralModel.twoStageEffBudget n ρ β₀) ⋯ +
                M.nonDPRisk +
              (4 * B ^ 2 * (β_loc + β₀) +
                  8 *
                    (B * DPTheory.Paper16.stdNormalPDF B + (1 - DPTheory.Paper16.stdNormalCDF B))) *
                ∑ j, M.w j * M.tauSq j
```

### `DPTheory.Paper16.SpectralModel.theorem3_part2_noncircular_tuning` (`theorem`, L16174)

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

### `DPTheory.Paper16.SpectralModel.theorem4_harmonic_mean_collapse_rotated` (`theorem`, L16871)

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

### `DPTheory.Paper16.theorem4_sparsePCA_gibbs_probZCDP` (`theorem`, L16912)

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

### `DPTheory.Paper16.theorem4_sparsePCA_poly_probZCDP` (`theorem`, L17351)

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

### `DPTheory.Paper16.theorem4_power_law_wf` (`theorem`, L17791)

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

### `DPTheory.Paper16.theorem4_power_law_iso_upper` (`theorem`, L18018)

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

### `DPTheory.Paper16.theorem4_power_law_wf_all_regimes` (`theorem`, L18444)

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

### `DPTheory.Paper16.theorem4_power_law_iso_lower` (`theorem`, L18831)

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

### `DPTheory.Paper16.theorem4_power_law_iso_upper_all_regimes` (`theorem`, L19098)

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

### `DPTheory.Paper16.theorem4_power_law_iso_strict_zcdp` (`theorem`, L19222)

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

## 3. Compiled Non-Vacuity Witnesses (9)

### `DPTheory.Paper16.CompiledWitnesses.witness_lemma1_zcdp_and_cmi` (`theorem`, L19434)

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

### `DPTheory.Paper16.CompiledWitnesses.witness_theorem1_exact_waterfilling` (`theorem`, L19455)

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

### `DPTheory.Paper16.CompiledWitnesses.witness_theorem2_and_corollary1` (`theorem`, L19489)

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

### `DPTheory.Paper16.CompiledWitnesses.witness_propositions_1_and_2` (`theorem`, L19534)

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

### `DPTheory.Paper16.CompiledWitnesses.witness_appendixA_lemmas` (`theorem`, L19593)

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

### `DPTheory.Paper16.CompiledWitnesses.witness_theorem3_strict_zcdp` (`theorem`, L19626)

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
        #(DPTheory.Paper16.CompiledWitnesses.unitModel1D.wideActiveSet hρ hβ₀ hβ₀1) = 0 ∧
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
              #(DPTheory.Paper16.CompiledWitnesses.wideModelActive1D.wideActiveSet hρW hβ₀ hβ₀1) =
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

### `DPTheory.Paper16.CompiledWitnesses.witness_theorem3_noncircular_tuning` (`theorem`, L19719)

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

### `DPTheory.Paper16.CompiledWitnesses.witness_sparsePCA_distinct_peeling` (`theorem`, L19740)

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

### `DPTheory.Paper16.CompiledWitnesses.witness_theorem4_unknown_basis` (`theorem`, L19764)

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

### `DPTheory.Paper16.CompiledWitnesses.neg_ctrl_zero_measure_not_probZCDP` (`theorem`, L19906)

```lean
theorem DPTheory.Paper16.CompiledWitnesses.neg_ctrl_zero_measure_not_probZCDP :
∀ (ρ : ℝ), ¬DPTheory.ProbZCDP (fun x => 0) DPTheory.HammingAdj ρ
```

### `DPTheory.Paper16.CompiledWitnesses.neg_ctrl_identity_not_probZCDP` (`theorem`, L19915)

```lean
theorem DPTheory.Paper16.CompiledWitnesses.neg_ctrl_identity_not_probZCDP :
∀ (ρ : ℝ), ¬DPTheory.ProbZCDP (fun D => MeasureTheory.Measure.dirac (D 0 0)) DPTheory.HammingAdj ρ
```

### `DPTheory.Paper16.CompiledWitnesses.neg_ctrl_unclipped_fisher_not_probZCDP` (`theorem`, L19942)

```lean
theorem DPTheory.Paper16.CompiledWitnesses.neg_ctrl_unclipped_fisher_not_probZCDP :
∀ (ρ : ℝ),
  ¬DPTheory.ProbZCDP
      (fun D =>
        (DPTheory.Paper16.CompiledWitnesses.unitModel1D.fisherGaussianKernel fun x => 1 / 2) D)
      DPTheory.HammingAdj ρ
```

### `DPTheory.Paper16.CompiledWitnesses.neg_ctrl_suboptimal_alloc_strictly_worse` (`theorem`, L19979)

```lean
theorem DPTheory.Paper16.CompiledWitnesses.neg_ctrl_suboptimal_alloc_strictly_worse :
DPTheory.Paper16.CompiledWitnesses.anisoModel2D.exactFrontier 1 ⋯ <
  DPTheory.Paper16.CompiledWitnesses.anisoModel2D.weightedRisk fun x => 0
```

### `DPTheory.Paper16.CompiledWitnesses.neg_ctrl_classical_rd_vacuous_at_unit` (`theorem`, L19992)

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

### `DPTheory.Paper16.CompiledWitnesses.neg_ctrl_admissible_rejects_zero_and_negative` (`theorem`, L20013)

```lean
theorem DPTheory.Paper16.CompiledWitnesses.neg_ctrl_admissible_rejects_zero_and_negative :
(∀ (ρ : ℝ),
    ¬DPTheory.Paper16.CompiledWitnesses.unitModel1D.AdmissibleCondCMI 0 (fun x x_1 => 0) ρ) ∧
  ¬DPTheory.Paper16.CompiledWitnesses.unitModel1D.AdmissibleCondCMI
      (DPTheory.Paper16.CompiledWitnesses.unitModel1D.fisherGaussianKernel fun x => 0)
      (fun x x_1 => 0) (-1)
```

## 5. Index of Remaining Public Declarations (291)

| Line | Kind | Declaration |
|---:|---|---|
| L179 | `theorem` | `DPTheory.Paper16.SpectralModel.d_pos` |
| L180 | `theorem` | `DPTheory.Paper16.SpectralModel.n_pos` |
| L181 | `theorem` | `DPTheory.Paper16.SpectralModel.n_real_pos` |
| L183 | `def` | `DPTheory.Paper16.SpectralModel.tau` |
| L186 | `theorem` | `DPTheory.Paper16.SpectralModel.tau_pos` |
| L188 | `theorem` | `DPTheory.Paper16.SpectralModel.tau_sq` |
| L195 | `theorem` | `DPTheory.Paper16.SpectralModel.postVar_pos` |
| L201 | `theorem` | `DPTheory.Paper16.SpectralModel.postVar_zero` |
| L204 | `theorem` | `DPTheory.Paper16.SpectralModel.postVar_le_tauSq` |
| L213 | `theorem` | `DPTheory.Paper16.SpectralModel.postVar_lt_tauSq` |
| L224 | `theorem` | `DPTheory.Paper16.SpectralModel.precision_diff_identity` |
| L248 | `theorem` | `DPTheory.Paper16.SpectralModel.nonDPRisk_pos` |
| L253 | `theorem` | `DPTheory.Paper16.SpectralModel.priorRisk_pos` |
| L278 | `theorem` | `DPTheory.Paper16.SpectralModel.effSampleSize_nonneg` |
| L287 | `theorem` | `DPTheory.Paper16.SpectralModel.effSampleSize_lt_n` |
| L298 | `theorem` | `DPTheory.Paper16.SpectralModel.coordRisk_effSampleSize` |
| L304 | `theorem` | `DPTheory.Paper16.SpectralModel.effFromSNR_looSNR` |
| L312 | `theorem` | `DPTheory.Paper16.SpectralModel.looSNR_effFromSNR` |
| L320 | `theorem` | `DPTheory.Paper16.SpectralModel.effFromSNR_lt_n` |
| L328 | `theorem` | `DPTheory.Paper16.SpectralModel.effFromSNR_nonneg` |
| L344 | `theorem` | `DPTheory.Paper16.lemma1_zcdp_two_step_renyi` |
| L692 | `theorem` | `DPTheory.Paper16.lemma1_zcdp_group_renyi_chain` |
| L726 | `theorem` | `DPTheory.Paper16.lemma1_zcdp_group_renyi` |
| L735 | `theorem` | `DPTheory.Paper16.klDiv_le_renyiDiv` |
| L870 | `theorem` | `DPTheory.Paper16.lemma1_zcdp_group_kl` |
| L910 | `theorem` | `DPTheory.Paper16.renyiDiv_map_le` |
| L1013 | `theorem` | `DPTheory.Paper16.renyiDiv_map_equiv` |
| L1029 | `theorem` | `DPTheory.Paper16.lemma1_zcdp_postprocess_map` |
| L1041 | `theorem` | `DPTheory.Paper16.lemma1_zcdp_adaptive_comp` |
| L1187 | `theorem` | `DPTheory.Paper16.one_le_toReal_lintegral_rnDeriv_rpow` |
| L1220 | `theorem` | `DPTheory.Paper16.renyiDiv_prod_eq_add` |
| L1281 | `theorem` | `DPTheory.Paper16.renyiDiv_pi_gaussianReal` |
| L1362 | `theorem` | `DPTheory.Paper16.instIsProbabilityMeasureGaussianVecMech` |
| L1367 | `theorem` | `DPTheory.Paper16.gaussianVecMech_probZCDP` |
| L1387 | `theorem` | `DPTheory.Paper16.klDiv_compProd_right_le` |
| L1437 | `theorem` | `DPTheory.Paper16.klDiv_map_equiv` |
| L1450 | `theorem` | `DPTheory.Paper16.compProd_map_equiv` |
| L1470 | `theorem` | `DPTheory.Paper16.condMI_map_equiv` |
| L1544 | `theorem` | `DPTheory.Paper16.condMI_le_of_klDiv_le` |
| L1583 | `theorem` | `DPTheory.Paper16.condMI_eq_klDiv_swap` |
| L1723 | `theorem` | `DPTheory.Paper16.klDiv_gaussianReal_ge_quad` |
| L1914 | `theorem` | `DPTheory.Paper16.measurable_measure_pi` |
| L1955 | `theorem` | `DPTheory.Paper16.SpectralModel.instIsProbabilityMeasurePrior` |
| L1965 | `theorem` | `DPTheory.Paper16.SpectralModel.instIsProbabilityMeasureSample` |
| L1970 | `theorem` | `DPTheory.Paper16.SpectralModel.measurable_sampleLaw` |
| L2016 | `theorem` | `DPTheory.Paper16.SpectralModel.instIsMarkovKernelSample` |
| L2025 | `theorem` | `DPTheory.Paper16.SpectralModel.instIsProbabilityMeasureDataset` |
| L2030 | `theorem` | `DPTheory.Paper16.SpectralModel.measurable_datasetLaw` |
| L2042 | `theorem` | `DPTheory.Paper16.SpectralModel.instIsMarkovKernelDataset` |
| L2051 | `theorem` | `DPTheory.Paper16.SpectralModel.instIsProbabilityMeasurePriorDataset` |
| L2062 | `theorem` | `DPTheory.Paper16.SpectralModel.instIsProbabilityMeasureJoint` |
| L2090 | `theorem` | `DPTheory.Paper16.measurable_insertAt` |
| L2099 | `theorem` | `DPTheory.Paper16.hammingDist_insertAt_le_one` |
| L2156 | `theorem` | `DPTheory.Paper16.measurable_insertBlock` |
| L2165 | `theorem` | `DPTheory.Paper16.hammingDist_insertBlock_le_card` |
| L2190 | `theorem` | `DPTheory.Paper16.lemma1_zcdp_cond_cmi` |
| L2213 | `theorem` | `DPTheory.Paper16.lemma1_zcdp_avg_cond_cmi` |
| L2229 | `theorem` | `DPTheory.Paper16.lemma1_zcdp_group_cmi` |
| L2272 | `def` | `DPTheory.Paper16.psiFactor` |
| L2276 | `theorem` | `DPTheory.Paper16.phiCost_zero` |
| L2279 | `theorem` | `DPTheory.Paper16.phiCost_eq_half_log_one_add_snr` |
| L2282 | `theorem` | `DPTheory.Paper16.denom_n2_pos` |
| L2287 | `theorem` | `DPTheory.Paper16.one_add_looSNR_pos` |
| L2294 | `theorem` | `DPTheory.Paper16.phiCost_nonneg` |
| L2303 | `theorem` | `DPTheory.Paper16.one_add_looSNR_eq` |
| L2311 | `theorem` | `DPTheory.Paper16.hasDerivAt_phiCost` |
| L2344 | `theorem` | `DPTheory.Paper16.phiCost_deriv_strictMonoOn` |
| L2361 | `theorem` | `DPTheory.Paper16.phiCost_strictMonoOn` |
| L2377 | `theorem` | `DPTheory.Paper16.phiCost_strict_subgrad` |
| L2420 | `theorem` | `DPTheory.Paper16.phiCost_ge_linear` |
| L2432 | `theorem` | `DPTheory.Paper16.psiFactor_eq_snr` |
| L2447 | `theorem` | `DPTheory.Paper16.psiFactor_ge_one` |
| L2461 | `theorem` | `DPTheory.Paper16.phiCost_deriv_eq_psiFactor` |
| L2468 | `theorem` | `DPTheory.Paper16.coordRisk_strict_subgrad` |
| L2505 | `theorem` | `DPTheory.Paper16.SpectralModel.kktB_pos` |
| L2508 | `theorem` | `DPTheory.Paper16.SpectralModel.kktS_pos` |
| L2515 | `theorem` | `DPTheory.Paper16.SpectralModel.kktS_gt_kktB` |
| L2538 | `theorem` | `DPTheory.Paper16.SpectralModel.optSNR_nonneg` |
| L2563 | `theorem` | `DPTheory.Paper16.SpectralModel.optSNR_pos_iff` |
| L2589 | `theorem` | `DPTheory.Paper16.SpectralModel.optSNR_kkt_active_eq` |
| L2658 | `theorem` | `DPTheory.Paper16.SpectralModel.optSNR_continuousOn` |
| L2707 | `theorem` | `DPTheory.Paper16.SpectralModel.optSNR_antitoneOn` |
| L2747 | `theorem` | `DPTheory.Paper16.SpectralModel.optSNR_strictAnti_of_active` |
| L2772 | `theorem` | `DPTheory.Paper16.SpectralModel.maxWaterLevel_pos` |
| L2780 | `theorem` | `DPTheory.Paper16.SpectralModel.totalCostAt_maxWaterLevel` |
| L2800 | `theorem` | `DPTheory.Paper16.SpectralModel.theorem1_water_level_exists_unique` |
| L2936 | `theorem` | `DPTheory.Paper16.SpectralModel.exactWaterLevel_spec` |
| L2950 | `theorem` | `DPTheory.Paper16.SpectralModel.exactOptAlloc_mem` |
| L2955 | `theorem` | `DPTheory.Paper16.SpectralModel.exactOptAlloc_budget_eq` |
| L3032 | `theorem` | `DPTheory.Paper16.SpectralModel.theorem1_kkt_optimal` |
| L3055 | `theorem` | `DPTheory.Paper16.SpectralModel.theorem1_kkt_strict_optimal` |
| L3087 | `theorem` | `DPTheory.Paper16.SpectralModel.locCoordRiskAt_bounds` |
| L3092 | `theorem` | `DPTheory.Paper16.SpectralModel.locCoordRiskAt_pos` |
| L3096 | `theorem` | `DPTheory.Paper16.SpectralModel.locAllocAt_mem` |
| L3111 | `theorem` | `DPTheory.Paper16.SpectralModel.coordRisk_locAllocAt` |
| L3120 | `theorem` | `DPTheory.Paper16.SpectralModel.locBudgetAt_zero` |
| L3132 | `theorem` | `DPTheory.Paper16.SpectralModel.locBudgetAt_maxWaterLevel` |
| L3150 | `theorem` | `DPTheory.Paper16.SpectralModel.locBudgetAt_continuousOn` |
| L3174 | `theorem` | `DPTheory.Paper16.SpectralModel.locWaterLevel_exists` |
| L3203 | `theorem` | `DPTheory.Paper16.SpectralModel.locOptAlloc_mem` |
| L3207 | `theorem` | `DPTheory.Paper16.SpectralModel.locOptAlloc_sum_le` |
| L3216 | `theorem` | `DPTheory.Paper16.SpectralModel.locFrontier_optimal` |
| L3288 | `theorem` | `DPTheory.Paper16.SpectralModel.nonDPRisk_le_locFrontier` |
| L3295 | `theorem` | `DPTheory.Paper16.SpectralModel.theorem1_linear_relaxation_sandwich` |
| L3409 | `def` | `DPTheory.Paper16.SpectralModel.unitScalarModel` |
| L3420 | `theorem` | `DPTheory.Paper16.SpectralModel.theorem1_factor_two_tight` |
| L3571 | `theorem` | `DPTheory.Paper16.integral_sq_gaussianReal` |
| L3580 | `theorem` | `DPTheory.Paper16.integral_sub_sq_gaussianReal` |
| L3599 | `theorem` | `DPTheory.Paper16.integral_affine_sub_sq_gaussianReal` |
| L3620 | `theorem` | `DPTheory.Paper16.klDiv_gaussianReal_eq` |
| L3725 | `theorem` | `DPTheory.Paper16.klDiv_map_measurableEquiv` |
| L3736 | `theorem` | `DPTheory.Paper16.klDiv_compProd_right_eq` |
| L3766 | `theorem` | `DPTheory.Paper16.gaussianChannel_marginal` |
| L3811 | `theorem` | `DPTheory.Paper16.gaussianReal_ac_gaussianReal` |
| L3820 | `theorem` | `DPTheory.Paper16.gaussianChannel_klDiv_eq` |
| L3887 | `theorem` | `DPTheory.Paper16.klDiv_prod_decoupling` |
| L3943 | `def` | `DPTheory.Paper16.piKernel` |
| L3952 | `theorem` | `DPTheory.Paper16.instIsMarkovKernelPiKernel` |
| L3958 | `theorem` | `DPTheory.Paper16.klDiv_pi_decoupling` |
| L4027 | `theorem` | `DPTheory.Paper16.lintegral_pi_prod` |
| L4059 | `theorem` | `DPTheory.Paper16.integrable_finset_sum_real` |
| L4073 | `theorem` | `DPTheory.Paper16.memLp_finset_sum_real` |
| L4087 | `theorem` | `DPTheory.Paper16.integrable_of_measurePreserving` |
| L4095 | `theorem` | `DPTheory.Paper16.measure_pi_map_eval` |
| L4101 | `theorem` | `DPTheory.Paper16.gaussianReal_pi_map_sum` |
| L4146 | `theorem` | `DPTheory.Paper16.integral_sampleMean_affine_sq` |
| L4180 | `theorem` | `DPTheory.Paper16.measurable_sampleMean` |
| L4194 | `theorem` | `DPTheory.Paper16.SpectralModel.fisherNoiseVar_pos` |
| L4212 | `theorem` | `DPTheory.Paper16.SpectralModel.instIsProbabilityMeasureFisherCoord` |
| L4218 | `theorem` | `DPTheory.Paper16.SpectralModel.measurable_fisherGaussianCoordLaw` |
| L4230 | `theorem` | `DPTheory.Paper16.SpectralModel.instIsProbabilityMeasureFisherLaw` |
| L4243 | `theorem` | `DPTheory.Paper16.SpectralModel.instIsMarkovKernelFisher` |
| L4253 | `theorem` | `DPTheory.Paper16.SpectralModel.measurable_fisherBayesEstimator` |
| L4257 | `theorem` | `DPTheory.Paper16.SpectralModel.theorem1_attainability_mse` |
| L4509 | `theorem` | `DPTheory.Paper16.SpectralModel.condMI_eq_compProd_klDiv` |
| L4579 | `theorem` | `DPTheory.Paper16.SpectralModel.measure_prod_pi_ext` |
| L4646 | `theorem` | `DPTheory.Paper16.SpectralModel.theorem1_attainability_cmi` |
| L4899 | `theorem` | `DPTheory.Paper16.SpectralModel.theorem1_attainability_exactFrontier` |
| L4925 | `theorem` | `DPTheory.Paper16.measure_pi_withDensity_volume` |
| L4956 | `theorem` | `DPTheory.Paper16.gaussian_conjugate_pdf_factor` |
| L5037 | `theorem` | `DPTheory.Paper16.conjugate_gaussian_posterior_1d` |
| L5212 | `theorem` | `DPTheory.Paper16.measure_pi_transpose` |
| L5267 | `def` | `DPTheory.Paper16.SpectralModel.postMean` |
| L5272 | `theorem` | `DPTheory.Paper16.SpectralModel.measurable_postMean` |
| L5276 | `theorem` | `DPTheory.Paper16.SpectralModel.postMean_eq_sum` |
| L5283 | `def` | `DPTheory.Paper16.SpectralModel.fullPostKernel` |
| L5294 | `theorem` | `DPTheory.Paper16.SpectralModel.instIsMarkovKernelFullPost` |
| L5298 | `theorem` | `DPTheory.Paper16.SpectralModel.priorDatasetLaw_swap_eq_posterior` |
| L5454 | `theorem` | `DPTheory.Paper16.SpectralModel.jointLaw_conjugate_orthog` |
| L5605 | `theorem` | `DPTheory.Paper16.SpectralModel.jointLaw_conjugate_pythag` |
| L5751 | `theorem` | `DPTheory.Paper16.SpectralModel.measurable_bayesEstimator` |
| L5763 | `theorem` | `DPTheory.Paper16.SpectralModel.theta_memLp_and_sq` |
| L5787 | `theorem` | `DPTheory.Paper16.SpectralModel.bayesEstimator_memLp_and_orthog` |
| L5895 | `theorem` | `DPTheory.Paper16.SpectralModel.bayesEstimator_risk_identities` |
| L5997 | `theorem` | `DPTheory.Paper16.SpectralModel.jointLaw_conjugate_stein` |
| L6106 | `theorem` | `DPTheory.Paper16.SpectralModel.jointLaw_noise_moments` |
| L6372 | `theorem` | `DPTheory.Paper16.SpectralModel.condLOOCMI_ge_sum_coord_kl` |
| L7169 | `theorem` | `DPTheory.Paper16.SpectralModel.theorem1_exact_converse` |
| L7193 | `theorem` | `DPTheory.Paper16.SpectralModel.fisherBayesEstimator_memLp` |
| L7269 | `theorem` | `DPTheory.Paper16.condMI_congr_disintegration` |
| L7309 | `theorem` | `DPTheory.Paper16.sum_powersetCard_sum_mem` |
| L7348 | `theorem` | `DPTheory.Paper16.mul_choose_eq_choose_pred` |
| L7360 | `theorem` | `DPTheory.Paper16.sum_powersetCard_sum_compl` |
| L7399 | `def` | `DPTheory.Paper16.SpectralModel.subsetPostMean` |
| L7404 | `def` | `DPTheory.Paper16.SpectralModel.blockInnovation` |
| L7409 | `def` | `DPTheory.Paper16.SpectralModel.blockInnovVar` |
| L7414 | `theorem` | `DPTheory.Paper16.SpectralModel.one_add_mul_postVar_eq` |
| L7430 | `theorem` | `DPTheory.Paper16.SpectralModel.blockInnovVar_eq_sum` |
| L7439 | `theorem` | `DPTheory.Paper16.SpectralModel.blockInnovVar_eq_ratio` |
| L7447 | `theorem` | `DPTheory.Paper16.SpectralModel.blockInnovVar_pos` |
| L7455 | `theorem` | `DPTheory.Paper16.SpectralModel.groupCost_zero` |
| L7459 | `theorem` | `DPTheory.Paper16.SpectralModel.groupCost_nonneg` |
| L7470 | `theorem` | `DPTheory.Paper16.SpectralModel.groupCost_mono` |
| L7496 | `def` | `DPTheory.Paper16.SpectralModel.coordCondBlockKernel` |
| L7522 | `theorem` | `DPTheory.Paper16.SpectralModel.instIsMarkovKernelCoordCondBlock` |
| L7546 | `theorem` | `DPTheory.Paper16.SpectralModel.coordCondBlockKernel_map_innovation` |
| L7656 | `theorem` | `DPTheory.Paper16.SpectralModel.groupBlock_disintegration` |
| L8202 | `theorem` | `DPTheory.Paper16.SpectralModel.groupSubsetCMI_ge_sum_innov_kl` |
| L8400 | `theorem` | `DPTheory.Paper16.SpectralModel.jointLaw_block_moments` |
| L9601 | `theorem` | `DPTheory.Paper16.SpectralModel.theorem2_group_cmi_attainability` |
| L10071 | `theorem` | `DPTheory.Paper16.SpectralModel.theorem2_avg_group_cmi_attainability` |
| L10121 | `theorem` | `DPTheory.Paper16.SpectralModel.corollary1_indirect_rd_identity` |
| L10317 | `theorem` | `DPTheory.Paper16.SpectralModel.corollary1_strictly_dominates_classical_rd` |
| L10378 | `theorem` | `DPTheory.Paper16.SpectralModel.mul_lam_postVar_lt_inv_n` |
| L10389 | `theorem` | `DPTheory.Paper16.SpectralModel.one_sub_b_lam_postVar_pos` |
| L10398 | `theorem` | `DPTheory.Paper16.SpectralModel.normalizedGroupBound_eq_nat` |
| L10441 | `theorem` | `DPTheory.Paper16.SpectralModel.log_ratio_eq_integral` |
| L10476 | `theorem` | `DPTheory.Paper16.SpectralModel.inv_mul_linear_strictConvexOn` |
| L10544 | `theorem` | `DPTheory.Paper16.SpectralModel.proposition1_endpoint_convex` |
| L10624 | `theorem` | `DPTheory.Paper16.SpectralModel.proposition1_endpoint_strictConvex` |
| L10752 | `theorem` | `DPTheory.Paper16.SpectralModel.proposition1_endpoint_dominance` |
| L10785 | `theorem` | `DPTheory.Paper16.SpectralModel.proposition1_F1_strictly_dominates_cond_cmi` |
| L10827 | `theorem` | `DPTheory.Paper16.SpectralModel.proposition1_linear_group_endpoint_dominance` |
| L10980 | `theorem` | `DPTheory.Paper16.SpectralModel.gaussianReal_fourth_moment` |
| L11090 | `theorem` | `DPTheory.Paper16.SpectralModel.prop2RateFn_strictMonoOn` |
| L11102 | `theorem` | `DPTheory.Paper16.SpectralModel.prop2_hMax_exists_unique` |
| L11143 | `theorem` | `DPTheory.Paper16.SpectralModel.prop2HMax_spec` |
| L11149 | `theorem` | `DPTheory.Paper16.SpectralModel.scalar_priorDatasetLaw_map_Xtilde` |
| L11219 | `theorem` | `DPTheory.Paper16.SpectralModel.proposition2_symmetrized_kl_bound` |
| L12009 | `theorem` | `DPTheory.Paper16.gaussianReal_exp_sq_mgf` |
| L12039 | `theorem` | `DPTheory.Paper16.neg_half_log_one_sub_le` |
| L12081 | `theorem` | `DPTheory.Paper16.lemmaA1_weighted_chi2_tail` |
| L12210 | `theorem` | `DPTheory.Paper16.lemmaA2_gibbs_probZCDP` |
| L12450 | `theorem` | `DPTheory.Paper16.stdNormalPDF_pos` |
| L12453 | `theorem` | `DPTheory.Paper16.stdNormalPDF_eq_gaussianPDF_toReal` |
| L12459 | `theorem` | `DPTheory.Paper16.one_sub_stdNormalCDF_eq` |
| L12466 | `theorem` | `DPTheory.Paper16.boxProj_mem` |
| L12470 | `theorem` | `DPTheory.Paper16.boxProj_abs_le` |
| L12474 | `theorem` | `DPTheory.Paper16.boxProj_contraction` |
| L12491 | `theorem` | `DPTheory.Paper16.measurable_boxProj` |
| L12494 | `theorem` | `DPTheory.Paper16.measurable_clipBall` |
| L12503 | `theorem` | `DPTheory.Paper16.clipBall_norm_sq_le` |
| L12520 | `theorem` | `DPTheory.Paper16.clipBall_eq_self` |
| L12529 | `theorem` | `DPTheory.Paper16.clipBall_sub_norm_sq_le` |
| L12541 | `theorem` | `DPTheory.Paper16.gaussianReal_exp_mul_mgf` |
| L12572 | `theorem` | `DPTheory.Paper16.gaussianReal_tail_ge_le_exp` |
| L12596 | `theorem` | `DPTheory.Paper16.gaussianReal_abs_tail_le` |
| L12658 | `theorem` | `DPTheory.Paper16.measurable_gaussianReal_comp` |
| L12674 | `theorem` | `DPTheory.Paper16.gaussianVecKernel_isMarkov` |
| L12680 | `theorem` | `DPTheory.Paper16.gaussianReal_tail_sq_identities` |
| L12871 | `theorem` | `DPTheory.Paper16.hoeffding_bernoulli_mgf` |
| L12938 | `theorem` | `DPTheory.Paper16.hoeffding_bernoulli_tail` |
| L13060 | `theorem` | `DPTheory.Paper16.stdNormalCDF_one_sub_zero_gt` |
| L13189 | `theorem` | `DPTheory.Paper16.stdNormalCDF_outer_lt` |
| L13351 | `theorem` | `DPTheory.Paper16.SpectralModel.measurable_stage2Postprocess` |
| L13361 | `theorem` | `DPTheory.Paper16.SpectralModel.measurable_stage2Query` |
| L13373 | `theorem` | `DPTheory.Paper16.SpectralModel.stage2Query_l2_sens` |
| L13406 | `theorem` | `DPTheory.Paper16.SpectralModel.stage2RawMech_probZCDP` |
| L13420 | `theorem` | `DPTheory.Paper16.SpectralModel.weightedRisk_idealEffSize_le` |
| L13469 | `theorem` | `DPTheory.Paper16.SpectralModel.measure_pi_map_coordwise` |
| L13488 | `theorem` | `DPTheory.Paper16.SpectralModel.datasetLaw_map_sampleMean` |
| L13566 | `theorem` | `DPTheory.Paper16.SpectralModel.idealEstimator_coord_mse` |
| L13793 | `theorem` | `DPTheory.Paper16.SpectralModel.stage2_three_event_risk_bound` |
| L14201 | `theorem` | `DPTheory.Paper16.SpectralModel.wellClipFactor_pos` |
| L14215 | `theorem` | `DPTheory.Paper16.SpectralModel.wellEffBudget_pos` |
| L14230 | `theorem` | `DPTheory.Paper16.SpectralModel.stage2RawKernel_isMarkov` |
| L14234 | `theorem` | `DPTheory.Paper16.SpectralModel.measurable_stage2Query_comp` |
| L14256 | `theorem` | `DPTheory.Paper16.SpectralModel.stage2AdaptiveRawKernel_isMarkov` |
| L14270 | `theorem` | `DPTheory.Paper16.SpectralModel.wellLocalizedKernel_isMarkov` |
| L14298 | `theorem` | `DPTheory.Paper16.SpectralModel.priorDatasetLaw_Eclip_tail` |
| L14422 | `theorem` | `DPTheory.Paper16.SpectralModel.priorDatasetLaw_Ewell_tail` |
| L14530 | `theorem` | `DPTheory.Paper16.SpectralModel.wellLocalizedAllocKernel_isMarkov` |
| L14753 | `theorem` | `DPTheory.Paper16.SpectralModel.twoStageClipFactor_pos` |
| L14767 | `theorem` | `DPTheory.Paper16.SpectralModel.twoStageEffBudget_pos` |
| L14819 | `theorem` | `DPTheory.Paper16.SpectralModel.measurable_stage1HistQuery` |
| L14834 | `theorem` | `DPTheory.Paper16.SpectralModel.stage1HistQuery_l2_sens` |
| L14933 | `theorem` | `DPTheory.Paper16.SpectralModel.stage1Decode_argmax_spec` |
| L14959 | `theorem` | `DPTheory.Paper16.SpectralModel.measurable_stage1Decode` |
| L15017 | `theorem` | `DPTheory.Paper16.SpectralModel.stage1RawKernel_isMarkov` |
| L15040 | `theorem` | `DPTheory.Paper16.SpectralModel.twoStageKernel_isMarkov` |
| L15138 | `theorem` | `DPTheory.Paper16.SpectralModel.locFrontier_scaling_le` |
| L16352 | `theorem` | `DPTheory.Paper16.harmonicMean_pos` |
| L16373 | `theorem` | `DPTheory.Paper16.SpectralModel.sphericalGaussianKernel_isMarkov` |
| L16377 | `theorem` | `DPTheory.Paper16.SpectralModel.sphericalGaussianKernel_eq_fisher` |
| L16416 | `theorem` | `DPTheory.Paper16.SpectralModel.log_one_add_ge_secant` |
| L16438 | `theorem` | `DPTheory.Paper16.SpectralModel.theorem4_harmonic_mean_collapse` |
| L16543 | `theorem` | `DPTheory.Paper16.SpectralModel.sphericalGaussianKernel_pos_of_inAvgCondCMI` |
| L16634 | `theorem` | `DPTheory.Paper16.SpectralModel.orthog_mul_transpose` |
| L16639 | `theorem` | `DPTheory.Paper16.SpectralModel.orthog_abs_det` |
| L16650 | `theorem` | `DPTheory.Paper16.SpectralModel.orthog_sum_sq` |
| L16675 | `theorem` | `DPTheory.Paper16.SpectralModel.orthog_volume_map` |
| L16688 | `theorem` | `DPTheory.Paper16.SpectralModel.orthog_map_pi_gaussian` |
| L16751 | `theorem` | `DPTheory.Paper16.SpectralModel.rotatedSphericalGaussian_eq` |
| L16821 | `theorem` | `DPTheory.Paper16.SpectralModel.rotatedCondLOOCMI_spherical_eq` |
| L16945 | `theorem` | `DPTheory.Paper16.sparsePCARemaining_nonempty` |
| L17012 | `theorem` | `DPTheory.Paper16.sparsePCAPeelStepKernel_apply` |
| L17019 | `theorem` | `DPTheory.Paper16.sparsePCAPeelStepKernel_isMarkov` |
| L17026 | `theorem` | `DPTheory.Paper16.sparsePCAPeelStepKernel_apply_mem_history` |
| L17039 | `theorem` | `DPTheory.Paper16.sparsePCAPeelStepKernel_apply_notMem_history_pos` |
| L17066 | `theorem` | `DPTheory.Paper16.sparsePCAPeelKernel_isMarkov` |
| L17077 | `theorem` | `DPTheory.Paper16.snoc_injective_of_notMem` |
| L17092 | `theorem` | `DPTheory.Paper16.sparsePCAPeelKernel_injective_ae` |
| L17150 | `theorem` | `DPTheory.Paper16.sparsePCAPeelKernel_probZCDP` |
| L17207 | `theorem` | `DPTheory.Paper16.sparsePCACovQuery_l2_sens` |
| L17261 | `theorem` | `DPTheory.Paper16.measurable_sparsePCACovQuery_comp` |
| L17291 | `theorem` | `DPTheory.Paper16.sparsePCACovKernel_isMarkov` |
| L17313 | `theorem` | `DPTheory.Paper16.theorem4_sparsePCA_poly_distinct_support` |
| L17469 | `theorem` | `DPTheory.Paper16.powerLawModel_weighted_coordRisk` |
| L17487 | `theorem` | `DPTheory.Paper16.powerLawModel_weightedRisk` |
| L17494 | `theorem` | `DPTheory.Paper16.powerLaw_tail_sum_le` |
| L17585 | `theorem` | `DPTheory.Paper16.theorem4_power_law_geom_mean_identity` |
| L17616 | `theorem` | `DPTheory.Paper16.theorem4_power_law_exponent_flattening` |
| L17631 | `theorem` | `DPTheory.Paper16.theorem4_power_law_nonDP` |
| L18197 | `theorem` | `DPTheory.Paper16.powerLawModel_priorRisk` |
| L18207 | `theorem` | `DPTheory.Paper16.powerLawModel_wellLocalized` |
| L18218 | `theorem` | `DPTheory.Paper16.powerLawZeta_bounds` |
| L18242 | `theorem` | `DPTheory.Paper16.powerLaw_sum_rpow_ge` |
| L18293 | `theorem` | `DPTheory.Paper16.rpow_weighted_geom_le_max` |
| L18310 | `theorem` | `DPTheory.Paper16.exp_two_sub_one_le_mul` |
| L18685 | `theorem` | `DPTheory.Paper16.SpectralModel.truncIsoAlloc_fisherNoiseVar` |
| L19338 | `theorem` | `DPTheory.Paper16.theorem4_harmonic_power_law_blowup` |
