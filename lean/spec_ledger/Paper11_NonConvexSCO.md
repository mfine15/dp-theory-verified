# Kernel SpecAudit Ledger: `Paper11_NonConvexSCO.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/Paper11_NonConvexSCO.lean` |
| Module | `DPTheory.Papers.Paper11_NonConvexSCO` |
| SHA-256 | `09390ba1b0d6ca24cd46ee59dff6da9e88a781d7bc42e933710717bf20d63525` |
| Line Count | 17,325 |
| Total Local Kernel Declarations | 844 |
| User-Visible Declarations | 301 (296 public, 5 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 0 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 71 / 71 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 7 |
| Negative-Control / Anti-Gaming Theorems | 5 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (71)

### `DPTheory.Paper11.gaussianVecMech` (`def`, L540)

```lean
def DPTheory.Paper11.gaussianVecMech :
{α : Type u_1} → {d : ℕ} → (α → Fin d → ℝ) → NNReal → α → MeasureTheory.Measure (Fin d → ℝ)
:=
fun {α} {d} q v x => MeasureTheory.Measure.pi fun i => ProbabilityTheory.gaussianReal (q x i) v
```

### `DPTheory.Paper11.Vec` (`abbrev`, L1165)

```lean
abbrev DPTheory.Paper11.Vec :
ℕ → Type
:=
fun d => EuclideanSpace ℝ (Fin d)
```

### `DPTheory.Paper11.IndividualSmoothLip` (`structure`, L1168)

```lean
structure DPTheory.Paper11.IndividualSmoothLip : {d : ℕ} →
  {Z : Type u_1} →
    (DPTheory.Paper11.Vec d → Z → ℝ) →
      (DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d) → ℝ → ℝ → Prop where
  .grad_norm_le : ∀ {d : ℕ} {Z : Type u_1} {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β : ℝ},
  DPTheory.Paper11.IndividualSmoothLip f g L β → ∀ (z : Z) (w : DPTheory.Paper11.Vec d), ‖g w z‖ ≤ L
  .lip : ∀ {d : ℕ} {Z : Type u_1} {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β : ℝ},
  DPTheory.Paper11.IndividualSmoothLip f g L β →
    ∀ (z : Z) (w w' : DPTheory.Paper11.Vec d), |f w z - f w' z| ≤ L * ‖w - w'‖
  .grad_lip : ∀ {d : ℕ} {Z : Type u_1} {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β : ℝ},
  DPTheory.Paper11.IndividualSmoothLip f g L β →
    ∀ (z : Z) (w w' : DPTheory.Paper11.Vec d), ‖g w z - g w' z‖ ≤ β * ‖w - w'‖
  .descent : ∀ {d : ℕ} {Z : Type u_1} {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β : ℝ},
  DPTheory.Paper11.IndividualSmoothLip f g L β →
    ∀ (z : Z) (w w' : DPTheory.Paper11.Vec d),
      f w' z - f w z ≤ inner ℝ (g w z) (w' - w) + β / 2 * ‖w' - w‖ ^ 2
```

### `DPTheory.Paper11.empRisk` (`def`, L1178)

```lean
def DPTheory.Paper11.empRisk :
{d n : ℕ} →
  {Z : Type u_1} → (DPTheory.Paper11.Vec d → Z → ℝ) → (Fin n → Z) → DPTheory.Paper11.Vec d → ℝ
:=
fun {d n} {Z} f S w => 1 / ↑n * ∑ i, f w (S i)
```

### `DPTheory.Paper11.empGrad` (`def`, L1182)

```lean
def DPTheory.Paper11.empGrad :
{d n : ℕ} →
  {Z : Type u_1} →
    (DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d) →
      (Fin n → Z) → DPTheory.Paper11.Vec d → DPTheory.Paper11.Vec d
:=
fun {d n} {Z} g S w => (1 / ↑n) • ∑ i, g w (S i)
```

### `DPTheory.Paper11.popRisk` (`def`, L1187)

```lean
def DPTheory.Paper11.popRisk :
{d : ℕ} →
  {Z : Type u_1} →
    [inst : MeasurableSpace Z] →
      MeasureTheory.Measure Z → (DPTheory.Paper11.Vec d → Z → ℝ) → DPTheory.Paper11.Vec d → ℝ
:=
fun {d} {Z} [MeasurableSpace Z] P f w => ∫ (z : Z), f w z ∂P
```

### `DPTheory.Paper11.popGrad` (`def`, L1192)

```lean
def DPTheory.Paper11.popGrad :
{d : ℕ} →
  {Z : Type u_1} →
    [inst : MeasurableSpace Z] →
      MeasureTheory.Measure Z →
        (DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d) →
          DPTheory.Paper11.Vec d → DPTheory.Paper11.Vec d
:=
fun {d} {Z} [MeasurableSpace Z] P g w => ∫ (z : Z), g w z ∂P
```

### `DPTheory.Paper11.sampleLaw` (`def`, L1197)

```lean
def DPTheory.Paper11.sampleLaw :
(n : ℕ) →
  {Z : Type u_1} →
    [inst : MeasurableSpace Z] → MeasureTheory.Measure Z → MeasureTheory.Measure (Fin n → Z)
:=
fun n {Z} [MeasurableSpace Z] P => MeasureTheory.Measure.pi fun x => P
```

### `DPTheory.Paper11.jointSampleOutputLaw` (`def`, L1206)

```lean
def DPTheory.Paper11.jointSampleOutputLaw :
{n : ℕ} →
  {Z : Type u_1} →
    {Ω : Type u_2} →
      [inst : MeasurableSpace Z] →
        [inst_1 : MeasurableSpace Ω] →
          MeasureTheory.Measure Z →
            ProbabilityTheory.Kernel (Fin n → Z) Ω → MeasureTheory.Measure ((Fin n → Z) × Ω)
:=
fun {n} {Z} {Ω} [MeasurableSpace Z] [MeasurableSpace Ω] P κ =>
  (DPTheory.Paper11.sampleLaw n P).compProd κ
```

### `DPTheory.Paper11.outputMarginalLaw` (`def`, L1219)

```lean
def DPTheory.Paper11.outputMarginalLaw :
{n : ℕ} →
  {Z : Type u_1} →
    {Ω : Type u_2} →
      [inst : MeasurableSpace Z] →
        [inst_1 : MeasurableSpace Ω] →
          MeasureTheory.Measure Z → ProbabilityTheory.Kernel (Fin n → Z) Ω → MeasureTheory.Measure Ω
:=
fun {n} {Z} {Ω} [MeasurableSpace Z] [MeasurableSpace Ω] P κ =>
  MeasureTheory.Measure.map Prod.snd (DPTheory.Paper11.jointSampleOutputLaw P κ)
```

### `DPTheory.Paper11.prodSampleOutputLaw` (`def`, L1233)

```lean
def DPTheory.Paper11.prodSampleOutputLaw :
{n : ℕ} →
  {Z : Type u_1} →
    {Ω : Type u_2} →
      [inst : MeasurableSpace Z] →
        [inst_1 : MeasurableSpace Ω] →
          MeasureTheory.Measure Z →
            ProbabilityTheory.Kernel (Fin n → Z) Ω → MeasureTheory.Measure ((Fin n → Z) × Ω)
:=
fun {n} {Z} {Ω} [MeasurableSpace Z] [MeasurableSpace Ω] P κ =>
  (DPTheory.Paper11.sampleLaw n P).prod (DPTheory.Paper11.outputMarginalLaw P κ)
```

### `DPTheory.Paper11.normRiskDiff` (`def`, L2826)

```lean
def DPTheory.Paper11.normRiskDiff :
{d : ℕ} →
  (DPTheory.Paper11.Vec d → ℝ) →
    (DPTheory.Paper11.Vec d → ℝ) → DPTheory.Paper11.Vec d → DPTheory.Paper11.Vec d → ℝ
:=
fun {d} F F_S w₀ w => if w = w₀ then 0 else (F_S w₀ - F_S w - (F w₀ - F w)) / ‖w - w₀‖
```

### `DPTheory.Paper11.stdGaussianVec` (`def`, L4011)

```lean
def DPTheory.Paper11.stdGaussianVec :
(d : ℕ) → MeasureTheory.Measure (Fin d → ℝ)
:=
fun d => MeasureTheory.Measure.pi fun x => ProbabilityTheory.gaussianReal 0 1
```

### `DPTheory.Paper11.affineGaussianKernel` (`def`, L4041)

```lean
def DPTheory.Paper11.affineGaussianKernel :
{H : Type u_1} →
  [inst : MeasurableSpace H] →
    {d : ℕ} →
      (μ : H → Fin d → ℝ) →
        (σ : H → ℝ) → Measurable μ → Measurable σ → ProbabilityTheory.Kernel H (Fin d → ℝ)
:=
fun {H} [MeasurableSpace H] {d} μ σ hμ hσ =>
  {
    toFun := fun h =>
      MeasureTheory.Measure.map (fun z i => μ h i + σ h * z i) (DPTheory.Paper11.stdGaussianVec d),
    measurable' := ⋯ }
```

### `DPTheory.Paper11.vecToFin` (`abbrev`, L4076)

```lean
abbrev DPTheory.Paper11.vecToFin :
{d : ℕ} → DPTheory.Paper11.Vec d → Fin d → ℝ
:=
fun {d} v i => v.ofLp i
```

### `DPTheory.Paper11.finToVec` (`abbrev`, L4079)

```lean
abbrev DPTheory.Paper11.finToVec :
{d : ℕ} → (Fin d → ℝ) → DPTheory.Paper11.Vec d
:=
fun {d} v => (WithLp.equiv 2 (Fin d → ℝ)).symm v
```

### `DPTheory.Paper11.spiderRho` (`def`, L4267)

```lean
def DPTheory.Paper11.spiderRho :
ℝ → ℝ → ℝ
:=
fun ε δ => ε ^ 2 / (8 * Real.log (2 / δ))
```

### `DPTheory.Paper11.spiderM` (`def`, L4269)

```lean
def DPTheory.Paper11.spiderM :
ℝ → ℝ → ℝ → ℝ
:=
fun L β Δ => β * Δ / L ^ 2
```

### `DPTheory.Paper11.spiderX` (`def`, L4270)

```lean
def DPTheory.Paper11.spiderX :
ℕ → ℕ → ℝ
:=
fun d n => √↑d / ↑n
```

### `DPTheory.Paper11.spiderSqrtRhoPrime` (`def`, L4272)

```lean
def DPTheory.Paper11.spiderSqrtRhoPrime :
Bool → ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
:=
fun throttled d n L β Δ ε δ =>
  have ρ := DPTheory.Paper11.spiderRho ε δ;
  have m := DPTheory.Paper11.spiderM L β Δ;
  have x := DPTheory.Paper11.spiderX d n;
  if throttled = true then min (√ρ) (max (m ^ (1 / 5) * x ^ (2 / 5)) (x ^ (1 / 2))) else √ρ
```

### `DPTheory.Paper11.spiderU` (`def`, L4282)

```lean
def DPTheory.Paper11.spiderU :
ℝ → ℝ → ℝ
:=
fun x sqrtRho' => x / sqrtRho'
```

### `DPTheory.Paper11.spiderK` (`def`, L4283)

```lean
def DPTheory.Paper11.spiderK :
ℝ → ℝ → ℕ
:=
fun m u => max 1 ⌈(m / u) ^ (2 / 3)⌉₊
```

### `DPTheory.Paper11.spiderQ` (`def`, L4284)

```lean
def DPTheory.Paper11.spiderQ :
ℝ → ℕ → ℕ
:=
fun u K => ⌈1 / (u * √↑K)⌉₊
```

### `DPTheory.Paper11.spiderEta` (`def`, L4285)

```lean
def DPTheory.Paper11.spiderEta :
ℝ → ℕ → ℝ → ℕ → ℝ
:=
fun β q u K => 1 / (4 * β * ↑q * u * √↑K)
```

### `DPTheory.Paper11.spiderSigma1Sq` (`def`, L4287)

```lean
def DPTheory.Paper11.spiderSigma1Sq :
ℕ → ℝ → ℝ → ℕ → ℝ
:=
fun K L ρ' n => 4 * ↑K * L ^ 2 / (ρ' * ↑n ^ 2)
```

### `DPTheory.Paper11.spiderC2Sq` (`def`, L4289)

```lean
def DPTheory.Paper11.spiderC2Sq :
ℕ → ℕ → ℝ → ℝ → ℕ → ℝ
:=
fun K q β ρ' n => 4 * ↑K * (↑q - 1) * β ^ 2 / (ρ' * ↑n ^ 2)
```

### `DPTheory.Paper11.spiderIterate` (`def`, L4292)

```lean
def DPTheory.Paper11.spiderIterate :
{d t : ℕ} → ℝ → (Fin t → Fin d → ℝ) → DPTheory.Paper11.Vec d
:=
fun {d t} η h => DPTheory.Paper11.finToVec fun i => -η * ∑ j, h j i
```

### `DPTheory.Paper11.spiderRoundMean` (`def`, L4304)

```lean
def DPTheory.Paper11.spiderRoundMean :
{d n : ℕ} →
  {Z : Type u_1} →
    (DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d) →
      ℕ → ℝ → (t : ℕ) → (Fin n → Z) → (Fin t → Fin d → ℝ) → Fin d → ℝ
:=
fun {d n} {Z} g q η t S h =>
  match (motive := (t : ℕ) → (Fin t → Fin d → ℝ) → Fin d → ℝ) t, h with
  | 0, h =>
    DPTheory.Paper11.vecToFin (DPTheory.Paper11.empGrad g S (DPTheory.Paper11.spiderIterate η h))
  | t'.succ, h =>
    if (t' + 1) % q = 0 then
      DPTheory.Paper11.vecToFin (DPTheory.Paper11.empGrad g S (DPTheory.Paper11.spiderIterate η h))
    else
      have hprev := Fin.init h;
      have wcur := DPTheory.Paper11.spiderIterate η h;
      have wprev := DPTheory.Paper11.spiderIterate η hprev;
      fun i =>
      h (Fin.last t') i +
        ((DPTheory.Paper11.empGrad g S wcur).ofLp i - (DPTheory.Paper11.empGrad g S wprev).ofLp i)
```

### `DPTheory.Paper11.spiderRoundSigma` (`def`, L4323)

```lean
def DPTheory.Paper11.spiderRoundSigma :
{d : ℕ} → ℕ → ℝ → ℝ → ℝ → (t : ℕ) → (Fin t → Fin d → ℝ) → ℝ
:=
fun {d} q η σ₁ c₂ t h =>
  match t, h with
  | 0, h => σ₁
  | t'.succ, h =>
    if (t' + 1) % q = 0 then σ₁
    else
      have hprev := Fin.init h;
      have wcur := DPTheory.Paper11.spiderIterate η h;
      have wprev := DPTheory.Paper11.spiderIterate η hprev;
      c₂ * ‖wcur - wprev‖
```

### `DPTheory.Paper11.spiderStepKernel` (`def`, L4429)

```lean
def DPTheory.Paper11.spiderStepKernel :
{d n : ℕ} →
  {Z : Type u_1} →
    {f : DPTheory.Paper11.Vec d → Z → ℝ} →
      {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} →
        {L β : ℝ} →
          0 < n →
            DPTheory.Paper11.IndividualSmoothLip f g L β →
              ℕ →
                ℝ →
                  ℝ →
                    ℝ →
                      (t : ℕ) →
                        (Fin n → Z) → ProbabilityTheory.Kernel (Fin t → Fin d → ℝ) (Fin d → ℝ)
:=
fun {d n} {Z} {f} {g} {L β} hn hSL q η σ₁ c₂ t S =>
  DPTheory.Paper11.affineGaussianKernel (DPTheory.Paper11.spiderRoundMean g q η t S)
    (DPTheory.Paper11.spiderRoundSigma q η σ₁ c₂ t) ⋯ ⋯
```

### `DPTheory.Paper11.spiderTranscriptMech` (`def`, L4446)

```lean
def DPTheory.Paper11.spiderTranscriptMech :
{d n : ℕ} →
  {Z : Type u_1} →
    {f : DPTheory.Paper11.Vec d → Z → ℝ} →
      {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} →
        {L β : ℝ} →
          0 < n →
            DPTheory.Paper11.IndividualSmoothLip f g L β →
              (K q : ℕ) → ℝ → ℝ → ℝ → (Fin n → Z) → MeasureTheory.Measure (Fin (K * q) → Fin d → ℝ)
:=
fun {d n} {Z} {f} {g} {L β} hn hSL K q η σ₁ c₂ =>
  DPTheory.adaptivePi (DPTheory.Paper11.spiderStepKernel hn hSL q η σ₁ c₂) (K * q)
```

### `DPTheory.Paper11.spiderPrefix` (`def`, L5522)

```lean
def DPTheory.Paper11.spiderPrefix :
{β : Type u_1} → {T : ℕ} → (t : ℕ) → t ≤ T → (Fin T → β) → Fin t → β
:=
fun {β} {T} t ht h j => h ⟨↑j, ⋯⟩
```

### `DPTheory.Paper11.spiderIterateAt` (`def`, L5566)

```lean
def DPTheory.Paper11.spiderIterateAt :
{d T : ℕ} → ℝ → (t : ℕ) → t ≤ T → (Fin T → Fin d → ℝ) → DPTheory.Paper11.Vec d
:=
fun {d T} η t ht h => DPTheory.Paper11.spiderIterate η (DPTheory.Paper11.spiderPrefix t ht h)
```

### `DPTheory.Paper11.spiderErrorAt` (`def`, L5571)

```lean
def DPTheory.Paper11.spiderErrorAt :
{d n T : ℕ} →
  {Z : Type u_1} →
    (DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d) →
      ℝ → (Fin n → Z) → Fin T → (Fin T → Fin d → ℝ) → DPTheory.Paper11.Vec d
:=
fun {d n T} {Z} g η S t h =>
  DPTheory.Paper11.finToVec (h t) -
    DPTheory.Paper11.empGrad g S (DPTheory.Paper11.spiderIterateAt η ↑t ⋯ h)
```

### `DPTheory.Paper11.spiderUniformIdx` (`def`, L5950)

```lean
def DPTheory.Paper11.spiderUniformIdx :
(T : ℕ) → 0 < T → MeasureTheory.Measure (Fin T)
:=
fun T hT => (PMF.ofFintype (fun x => (↑T)⁻¹) ⋯).toMeasure
```

### `DPTheory.Paper11.spiderActiveOutputMech` (`def`, L5961)

```lean
def DPTheory.Paper11.spiderActiveOutputMech :
{d n : ℕ} →
  {Z : Type u_1} →
    {f : DPTheory.Paper11.Vec d → Z → ℝ} →
      {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} →
        {L β : ℝ} →
          0 < n →
            DPTheory.Paper11.IndividualSmoothLip f g L β →
              (K q : ℕ) →
                0 < K →
                  0 < q → ℝ → ℝ → ℝ → (Fin n → Z) → MeasureTheory.Measure (DPTheory.Paper11.Vec d)
:=
fun {d n} {Z} {f} {g} {L β} hn hSL K q hK hq η σ₁ c₂ S =>
  MeasureTheory.Measure.map (fun p => DPTheory.Paper11.spiderIterateAt η ↑p.2 ⋯ p.1)
    ((DPTheory.Paper11.spiderTranscriptMech hn hSL K q η σ₁ c₂ S).prod
      (DPTheory.Paper11.spiderUniformIdx (K * q) ⋯))
```

### `DPTheory.Paper11.spiderActiveEndpointMech` (`def`, L5972)

```lean
def DPTheory.Paper11.spiderActiveEndpointMech :
{d n : ℕ} →
  {Z : Type u_1} →
    {f : DPTheory.Paper11.Vec d → Z → ℝ} →
      {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} →
        {L β : ℝ} →
          0 < n →
            DPTheory.Paper11.IndividualSmoothLip f g L β →
              ℕ → ℕ → ℝ → ℝ → ℝ → (Fin n → Z) → MeasureTheory.Measure (DPTheory.Paper11.Vec d)
:=
fun {d n} {Z} {f} {g} {L β} hn hSL K q η σ₁ c₂ S =>
  MeasureTheory.Measure.map (DPTheory.Paper11.spiderIterate η)
    (DPTheory.Paper11.spiderTranscriptMech hn hSL K q η σ₁ c₂ S)
```

### `DPTheory.Paper11.spiderOutputMech` (`def`, L6002)

```lean
def DPTheory.Paper11.spiderOutputMech :
Bool →
  {d n : ℕ} →
    {Z : Type u_1} →
      {f : DPTheory.Paper11.Vec d → Z → ℝ} →
        {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} →
          {L β : ℝ} →
            {Δ ε δ : ℝ} →
              0 < n →
                DPTheory.Paper11.IndividualSmoothLip f g L β →
                  (Fin n → Z) → MeasureTheory.Measure (DPTheory.Paper11.Vec d)
:=
fun throttled {d n} {Z} {f} {g} {L β Δ ε δ} hn hSL S =>
  let m := DPTheory.Paper11.spiderM L β Δ;
  let x := DPTheory.Paper11.spiderX d n;
  let sr := DPTheory.Paper11.spiderSqrtRhoPrime throttled d n L β Δ ε δ;
  let u := DPTheory.Paper11.spiderU x sr;
  if h_exit : 1 ≤ u ∨ 1 ≤ m * u ^ 2 ∨ u ≤ 0 ∨ m ≤ 0 ∨ sr ≤ 0 then MeasureTheory.Measure.dirac 0
  else
    let K := DPTheory.Paper11.spiderK m u;
    let q := DPTheory.Paper11.spiderQ u K;
    have hK := ⋯;
    have hq := ⋯;
    have η := DPTheory.Paper11.spiderEta β q u K;
    have ρ' := sr ^ 2;
    have σ₁ := √(DPTheory.Paper11.spiderSigma1Sq K L ρ' n);
    have c₂ := √(DPTheory.Paper11.spiderC2Sq K q β ρ' n);
    DPTheory.Paper11.spiderActiveOutputMech hn hSL K q hK hq η σ₁ c₂ S
```

### `DPTheory.Paper11.spiderEndpointMech` (`def`, L6029)

```lean
def DPTheory.Paper11.spiderEndpointMech :
Bool →
  {d n : ℕ} →
    {Z : Type u_1} →
      {f : DPTheory.Paper11.Vec d → Z → ℝ} →
        {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} →
          {L β : ℝ} →
            {Δ ε δ : ℝ} →
              0 < n →
                DPTheory.Paper11.IndividualSmoothLip f g L β →
                  (Fin n → Z) → MeasureTheory.Measure (DPTheory.Paper11.Vec d)
:=
fun throttled {d n} {Z} {f} {g} {L β Δ ε δ} hn hSL S =>
  have m := DPTheory.Paper11.spiderM L β Δ;
  have x := DPTheory.Paper11.spiderX d n;
  have sr := DPTheory.Paper11.spiderSqrtRhoPrime throttled d n L β Δ ε δ;
  have u := DPTheory.Paper11.spiderU x sr;
  if _h_exit : 1 ≤ u ∨ 1 ≤ m * u ^ 2 ∨ u ≤ 0 ∨ m ≤ 0 ∨ sr ≤ 0 then MeasureTheory.Measure.dirac 0
  else
    have K := DPTheory.Paper11.spiderK m u;
    have q := DPTheory.Paper11.spiderQ u K;
    have η := DPTheory.Paper11.spiderEta β q u K;
    have ρ' := sr ^ 2;
    have σ₁ := √(DPTheory.Paper11.spiderSigma1Sq K L ρ' n);
    have c₂ := √(DPTheory.Paper11.spiderC2Sq K q β ρ' n);
    DPTheory.Paper11.spiderActiveEndpointMech hn hSL K q η σ₁ c₂ S
```

### `DPTheory.Paper11.spiderStepJointKernel` (`def`, L6562)

```lean
def DPTheory.Paper11.spiderStepJointKernel :
{d n : ℕ} →
  {Z : Type u_1} →
    [inst : MeasurableSpace Z] →
      {f : DPTheory.Paper11.Vec d → Z → ℝ} →
        {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} →
          {L β : ℝ} →
            0 < n →
              DPTheory.Paper11.IndividualSmoothLip f g L β →
                (∀ (w : DPTheory.Paper11.Vec d), Measurable (g w)) →
                  ℕ →
                    ℝ →
                      ℝ →
                        ℝ →
                          (t : ℕ) →
                            ProbabilityTheory.Kernel ((Fin n → Z) × (Fin t → Fin d → ℝ)) (Fin d → ℝ)
:=
fun {d n} {Z} [MeasurableSpace Z] {f} {g} {L β} hn hSL hg_meas q η σ₁ c₂ t =>
  DPTheory.Paper11.affineGaussianKernel (fun p => DPTheory.Paper11.spiderRoundMean g q η t p.1 p.2)
    (fun p => DPTheory.Paper11.spiderRoundSigma q η σ₁ c₂ t p.2) ⋯ ⋯
```

### `DPTheory.Paper11.spiderTranscriptKernelAux` (`def`, L6583)

```lean
def DPTheory.Paper11.spiderTranscriptKernelAux :
{d n : ℕ} →
  {Z : Type u_1} →
    [inst : MeasurableSpace Z] →
      {f : DPTheory.Paper11.Vec d → Z → ℝ} →
        {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} →
          {L β : ℝ} →
            0 < n →
              DPTheory.Paper11.IndividualSmoothLip f g L β →
                (∀ (w : DPTheory.Paper11.Vec d), Measurable (g w)) →
                  ℕ → ℝ → ℝ → ℝ → (t : ℕ) → ProbabilityTheory.Kernel (Fin n → Z) (Fin t → Fin d → ℝ)
:=
fun {d n} {Z} [MeasurableSpace Z] {f} {g} {L β} hn hSL hg_meas q η σ₁ c₂ x =>
  Nat.brecOn x (DPTheory.Paper11.spiderTranscriptKernelAux._f hn hSL hg_meas q η σ₁ c₂)
```

### `DPTheory.Paper11.spiderOutputKernel` (`def`, L6644)

```lean
def DPTheory.Paper11.spiderOutputKernel :
Bool →
  {d n : ℕ} →
    {Z : Type u_1} →
      [inst : MeasurableSpace Z] →
        {f : DPTheory.Paper11.Vec d → Z → ℝ} →
          {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} →
            {L β : ℝ} →
              {Δ ε δ : ℝ} →
                0 < n →
                  DPTheory.Paper11.IndividualSmoothLip f g L β →
                    (∀ (w : DPTheory.Paper11.Vec d), Measurable (g w)) →
                      ProbabilityTheory.Kernel (Fin n → Z) (DPTheory.Paper11.Vec d)
:=
fun throttled {d n} {Z} [MeasurableSpace Z] {f} {g} {L β Δ ε δ} hn hSL hg_meas =>
  let m := DPTheory.Paper11.spiderM L β Δ;
  let x := DPTheory.Paper11.spiderX d n;
  let sr := DPTheory.Paper11.spiderSqrtRhoPrime throttled d n L β Δ ε δ;
  let u := DPTheory.Paper11.spiderU x sr;
  if h_exit : 1 ≤ u ∨ 1 ≤ m * u ^ 2 ∨ u ≤ 0 ∨ m ≤ 0 ∨ sr ≤ 0 then
    ProbabilityTheory.Kernel.const (Fin n → Z) (MeasureTheory.Measure.dirac 0)
  else
    let K := DPTheory.Paper11.spiderK m u;
    let q := DPTheory.Paper11.spiderQ u K;
    have hK := ⋯;
    have hq := ⋯;
    have η := DPTheory.Paper11.spiderEta β q u K;
    have ρ' := sr ^ 2;
    have σ₁ := √(DPTheory.Paper11.spiderSigma1Sq K L ρ' n);
    have c₂ := √(DPTheory.Paper11.spiderC2Sq K q β ρ' n);
    ((DPTheory.Paper11.spiderTranscriptKernelAux hn hSL hg_meas q η σ₁ c₂ (K * q)).prod
          (ProbabilityTheory.Kernel.const (Fin n → Z)
            (DPTheory.Paper11.spiderUniformIdx (K * q) ⋯))).map
      fun p => DPTheory.Paper11.spiderIterateAt η ↑p.2 ⋯ p.1
```

### `DPTheory.Paper11.spiderEndpointKernel` (`def`, L6699)

```lean
def DPTheory.Paper11.spiderEndpointKernel :
Bool →
  {d n : ℕ} →
    {Z : Type u_1} →
      [inst : MeasurableSpace Z] →
        {f : DPTheory.Paper11.Vec d → Z → ℝ} →
          {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} →
            {L β : ℝ} →
              {Δ ε δ : ℝ} →
                0 < n →
                  DPTheory.Paper11.IndividualSmoothLip f g L β →
                    (∀ (w : DPTheory.Paper11.Vec d), Measurable (g w)) →
                      ProbabilityTheory.Kernel (Fin n → Z) (DPTheory.Paper11.Vec d)
:=
fun throttled {d n} {Z} [MeasurableSpace Z] {f} {g} {L β Δ ε δ} hn hSL hg_meas =>
  have m := DPTheory.Paper11.spiderM L β Δ;
  have x := DPTheory.Paper11.spiderX d n;
  have sr := DPTheory.Paper11.spiderSqrtRhoPrime throttled d n L β Δ ε δ;
  have u := DPTheory.Paper11.spiderU x sr;
  if _h_exit : 1 ≤ u ∨ 1 ≤ m * u ^ 2 ∨ u ≤ 0 ∨ m ≤ 0 ∨ sr ≤ 0 then
    ProbabilityTheory.Kernel.const (Fin n → Z) (MeasureTheory.Measure.dirac 0)
  else
    have K := DPTheory.Paper11.spiderK m u;
    have q := DPTheory.Paper11.spiderQ u K;
    have η := DPTheory.Paper11.spiderEta β q u K;
    have ρ' := sr ^ 2;
    have σ₁ := √(DPTheory.Paper11.spiderSigma1Sq K L ρ' n);
    have c₂ := √(DPTheory.Paper11.spiderC2Sq K q β ρ' n);
    (DPTheory.Paper11.spiderTranscriptKernelAux hn hSL hg_meas q η σ₁ c₂ (K * q)).map
      (DPTheory.Paper11.spiderIterate η)
```

### `DPTheory.Paper11.unifiedPublicSelector` (`def`, L7551)

```lean
def DPTheory.Paper11.unifiedPublicSelector :
{α : Type u_1} →
  {β : Type u_2} →
    [inst : MeasurableSpace β] →
      (α → MeasureTheory.Measure β) →
        (α → MeasureTheory.Measure β) →
          (α → MeasureTheory.Measure β) → ℝ → ℝ → ℝ → α → MeasureTheory.Measure β
:=
fun {α} {β} [MeasurableSpace β] M₁ M₂ M₃ B₁ B₂ B₃ =>
  if B₁ ≤ B₂ ∧ B₁ ≤ B₃ then M₁ else if B₂ ≤ B₃ then M₂ else M₃
```

### `DPTheory.Paper11.ballGradSup` (`def`, L7795)

```lean
def DPTheory.Paper11.ballGradSup :
{d n : ℕ} →
  {Z : Type u_1} →
    (DPTheory.Paper11.Vec d → DPTheory.Paper11.Vec d) →
      (DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d) → (Fin n → Z) → ℝ → ℝ
:=
fun {d n} {Z} gradF g S R =>
  sSup {r | ∃ w, ‖w‖ ≤ R ∧ r = ‖gradF w - DPTheory.Paper11.empGrad g S w‖}
```

### `DPTheory.Paper11.dyadicShell` (`def`, L8749)

```lean
def DPTheory.Paper11.dyadicShell :
{Ω : Type u_1} → {d : ℕ} → (Ω → DPTheory.Paper11.Vec d) → ℝ → ℕ → Set Ω
:=
fun {Ω} {d} W R₀ x =>
  match x with
  | 0 => {ω | ‖W ω‖ ≤ R₀}
  | j.succ => {ω | 2 ^ j * R₀ < ‖W ω‖ ∧ ‖W ω‖ ≤ 2 ^ (j + 1) * R₀}
```

### `DPTheory.Paper11.gradEvalRound` (`def`, L9702)

```lean
def DPTheory.Paper11.gradEvalRound :
ℕ → ℕ → ℕ → ℕ
:=
fun n q t => if t % q = 0 then n else n + n
```

### `DPTheory.Paper11.gradEvalCount` (`def`, L9705)

```lean
def DPTheory.Paper11.gradEvalCount :
ℕ → ℕ → ℕ → ℕ
:=
fun n K q => K * (q * n + (q - 1) * n)
```

### `DPTheory.Paper11.countedSpiderMean` (`def`, L9716)

```lean
def DPTheory.Paper11.countedSpiderMean :
{d n : ℕ} →
  {Z : Type u_1} →
    (DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d) →
      ℕ → ℝ → (t : ℕ) → (Fin n → Z) → (Fin t → Fin d → ℝ) → (Fin d → ℝ) × ℕ
:=
fun {d n} {Z} g q η t S h =>
  have batch := fun w => (DPTheory.Paper11.empGrad g S w, ∑ _i, 1);
  have cur := batch (DPTheory.Paper11.spiderIterate η h);
  match t, h with
  | 0, h => (DPTheory.Paper11.vecToFin cur.1, cur.2)
  | j.succ, h =>
    if (j + 1) % q = 0 then (DPTheory.Paper11.vecToFin cur.1, cur.2)
    else
      have prev := batch (DPTheory.Paper11.spiderIterate η (Fin.init h));
      (fun i => h (Fin.last j) i + (cur.1.ofLp i - prev.1.ofLp i), cur.2 + prev.2)
```

### `DPTheory.Paper11.spiderCountedOutput` (`def`, L9775)

```lean
def DPTheory.Paper11.spiderCountedOutput :
Bool →
  {d n : ℕ} →
    {Z : Type u_1} →
      {f : DPTheory.Paper11.Vec d → Z → ℝ} →
        {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} →
          {L β : ℝ} →
            {Δ ε δ : ℝ} →
              0 < n →
                DPTheory.Paper11.IndividualSmoothLip f g L β →
                  ((Fin n → Z) → MeasureTheory.Measure (DPTheory.Paper11.Vec d)) × ℕ
:=
fun throttled {d n} {Z} {f} {g} {L β Δ ε δ} hn hSL =>
  let m := DPTheory.Paper11.spiderM L β Δ;
  let x := DPTheory.Paper11.spiderX d n;
  let sr := DPTheory.Paper11.spiderSqrtRhoPrime throttled d n L β Δ ε δ;
  let u := DPTheory.Paper11.spiderU x sr;
  if h_exit : 1 ≤ u ∨ 1 ≤ m * u ^ 2 ∨ u ≤ 0 ∨ m ≤ 0 ∨ sr ≤ 0 then
    (fun x => MeasureTheory.Measure.dirac 0, 0)
  else
    let K := DPTheory.Paper11.spiderK m u;
    let q := DPTheory.Paper11.spiderQ u K;
    have hK := ⋯;
    have hq := ⋯;
    have η := DPTheory.Paper11.spiderEta β q u K;
    have ρ' := sr ^ 2;
    have σ₁ := √(DPTheory.Paper11.spiderSigma1Sq K L ρ' n);
    have c₂ := √(DPTheory.Paper11.spiderC2Sq K q β ρ' n);
    (DPTheory.Paper11.spiderActiveOutputMech hn hSL K q hK hq η σ₁ c₂,
      DPTheory.Paper11.gradEvalCount n K q)
```

### `DPTheory.Paper11.gradNormExpMechPMF` (`def`, L9981)

```lean
def DPTheory.Paper11.gradNormExpMechPMF :
{d n : ℕ} →
  {Z : Type u_1} →
    {Ω : Type u_2} →
      [Fintype Ω] →
        [Nonempty Ω] →
          (DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d) →
            (Ω → DPTheory.Paper11.Vec d) → ℝ → ℝ → (Fin n → Z) → PMF Ω
:=
fun {d n} {Z} {Ω} [Fintype Ω] [Nonempty Ω] g cand L ε' S =>
  DPTheory.expMechPMF (fun S ω => -‖DPTheory.Paper11.empGrad g S (cand ω)‖) (2 * L / ↑n) ε' S
```

### `DPTheory.Paper11.contExpPartition` (`def`, L10004)

```lean
def DPTheory.Paper11.contExpPartition :
{d n : ℕ} →
  {Z : Type u_1} →
    MeasureTheory.Measure (DPTheory.Paper11.Vec d) →
      (DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d) → ℝ → ℝ → (Fin n → Z) → ENNReal
:=
fun {d n} {Z} μ g L ε' S =>
  ∫⁻ (w : DPTheory.Paper11.Vec d),
    ENNReal.ofReal (Real.exp (-(ε' * ↑n / (4 * L)) * ‖DPTheory.Paper11.empGrad g S w‖)) ∂μ
```

### `DPTheory.Paper11.contExpMechBall` (`def`, L10012)

```lean
def DPTheory.Paper11.contExpMechBall :
{d n : ℕ} →
  {Z : Type u_1} →
    MeasureTheory.Measure (DPTheory.Paper11.Vec d) →
      (DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d) →
        ℝ → ℝ → (Fin n → Z) → MeasureTheory.Measure (DPTheory.Paper11.Vec d)
:=
fun {d n} {Z} μ g L ε' S =>
  μ.withDensity fun w =>
    ENNReal.ofReal (Real.exp (-(ε' * ↑n / (4 * L)) * ‖DPTheory.Paper11.empGrad g S w‖)) /
      DPTheory.Paper11.contExpPartition μ g L ε' S
```

### `DPTheory.Paper11.huberFunnel` (`def`, L10378)

```lean
def DPTheory.Paper11.huberFunnel :
{d : ℕ} → ℝ → ℝ → DPTheory.Paper11.Vec d → DPTheory.Paper11.Vec d → ℝ
:=
fun {d} L' r₀ c w => L' * (√(‖w - c‖ ^ 2 + r₀ ^ 2) - r₀)
```

### `DPTheory.Paper11.huberFunnelGrad` (`def`, L10382)

```lean
def DPTheory.Paper11.huberFunnelGrad :
{d : ℕ} → ℝ → ℝ → DPTheory.Paper11.Vec d → DPTheory.Paper11.Vec d → DPTheory.Paper11.Vec d
:=
fun {d} L' r₀ c w => (L' / √(‖w - c‖ ^ 2 + r₀ ^ 2)) • (w - c)
```

### `DPTheory.Paper11.biasedBernPMF` (`def`, L11040)

```lean
def DPTheory.Paper11.biasedBernPMF :
(γ : ℝ) → -1 ≤ γ → γ ≤ 1 → PMF Bool
:=
fun γ hγ_lo hγ_hi =>
  PMF.ofFintype (fun b => ENNReal.ofReal (if b = true then (1 + γ) / 2 else (1 - γ) / 2)) ⋯
```

### `DPTheory.Paper11.alg2ERM` (`def`, L11529)

```lean
def DPTheory.Paper11.alg2ERM :
{d n : ℕ} →
  {Z : Type u_1} →
    (DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d) →
      ℝ → ℝ → ℝ → ℝ → (Fin n → Z) → MeasureTheory.Measure (DPTheory.Paper11.Vec d)
:=
fun {d n} {Z} g L β Δ ε =>
  have r := 4 * L * ↑d / (β * ε * ↑n);
  have R := Δ * ε * ↑n / (2 * L * ↑d);
  DPTheory.Paper11.contExpMechBall (MeasureTheory.volume.restrict (Metric.closedBall 0 (R + r))) g L
    ε
```

### `DPTheory.Paper11.alg2SCO` (`def`, L11594)

```lean
def DPTheory.Paper11.alg2SCO :
{d n : ℕ} →
  {Z : Type u_1} →
    (DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d) →
      ℝ → ℝ → ℝ → ℝ → (Fin n → Z) → MeasureTheory.Measure (DPTheory.Paper11.Vec d)
:=
fun {d n} {Z} g L β Δ ε =>
  have ℓ₀ := Real.log (Real.exp 1 + β * Δ * ↑n / (L ^ 2 * ↑d));
  have ε' := min ε √(↑d * ℓ₀ / ↑n);
  DPTheory.Paper11.alg2ERM g L β Δ ε'
```

### `DPTheory.Paper11.contExpMechBallKernel` (`def`, L11602)

```lean
def DPTheory.Paper11.contExpMechBallKernel :
{d n : ℕ} →
  {Z : Type u_1} →
    [inst : MeasurableSpace Z] →
      (μ : MeasureTheory.Measure (DPTheory.Paper11.Vec d)) →
        [MeasureTheory.IsFiniteMeasure μ] →
          0 < μ Set.univ →
            {f : DPTheory.Paper11.Vec d → Z → ℝ} →
              {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} →
                {L β ε' : ℝ} →
                  0 < n →
                    0 < L →
                      0 ≤ ε' →
                        DPTheory.Paper11.IndividualSmoothLip f g L β →
                          (∀ (w : DPTheory.Paper11.Vec d), Measurable (g w)) →
                            ProbabilityTheory.Kernel (Fin n → Z) (DPTheory.Paper11.Vec d)
:=
fun {d n} {Z} [MeasurableSpace Z] μ [MeasureTheory.IsFiniteMeasure μ] hμ_pos {f} {g} {L β ε'} hn hL
    hε' hSL hg_meas =>
  { toFun := DPTheory.Paper11.contExpMechBall μ g L ε', measurable' := ⋯ }
```

### `DPTheory.Paper11.huberOptLoss` (`def`, L11889)

```lean
def DPTheory.Paper11.huberOptLoss :
{d : ℕ} → ℝ → ℝ → DPTheory.Paper11.Vec d → Option (DPTheory.Paper11.Vec d) → ℝ
:=
fun {d} L' r₀ w x =>
  match x with
  | none => 0
  | some c => DPTheory.Paper11.huberFunnel L' r₀ c w
```

### `DPTheory.Paper11.huberOptGrad` (`def`, L11896)

```lean
def DPTheory.Paper11.huberOptGrad :
{d : ℕ} → ℝ → ℝ → DPTheory.Paper11.Vec d → Option (DPTheory.Paper11.Vec d) → DPTheory.Paper11.Vec d
:=
fun {d} L' r₀ w x =>
  match x with
  | none => 0
  | some c => DPTheory.Paper11.huberFunnelGrad L' r₀ c w
```

### `DPTheory.Paper11.bernPMF` (`def`, L12496)

```lean
def DPTheory.Paper11.bernPMF :
(p : ℝ) → 0 ≤ p → p ≤ 1 → PMF Bool
:=
fun p hp0 hp1 => PMF.ofFintype (fun b => ENNReal.ofReal (if b = true then p else 1 - p)) ⋯
```

### `DPTheory.Paper11.huberWeakQuad` (`def`, L14668)

```lean
def DPTheory.Paper11.huberWeakQuad :
ℝ → ℝ → ℝ → ℝ
:=
fun L η₀ w =>
  have Rq := L / (2 * η₀);
  if |w| ≤ Rq then η₀ / 2 * w ^ 2 else L / 2 * (|w| - Rq / 2)
```

### `DPTheory.Paper11.huberWeakQuadDeriv` (`def`, L14673)

```lean
def DPTheory.Paper11.huberWeakQuadDeriv :
ℝ → ℝ → ℝ → ℝ
:=
fun L η₀ w =>
  have Rq := L / (2 * η₀);
  if w < -Rq then -(L / 2) else if Rq < w then L / 2 else η₀ * w
```

### `DPTheory.Paper11.objPertCosLoss` (`def`, L14678)

```lean
def DPTheory.Paper11.objPertCosLoss :
ℝ → ℝ → ℝ → ℝ → ℝ
:=
fun L β η₀ w =>
  have s := L / (2 * β);
  DPTheory.Paper11.huberWeakQuad L η₀ w + β * s ^ 2 / 2 * Real.cos (w / s)
```

### `DPTheory.Paper11.objPertEmpObj` (`def`, L15246)

```lean
def DPTheory.Paper11.objPertEmpObj :
{n : ℕ} → ℝ → ℝ → ℝ → (Fin n → Bool) → ℝ → ℝ
:=
fun {n} L β η₀ S w =>
  1 / ↑n *
    ∑ i,
      if S i = true then DPTheory.Paper11.objPertCosLoss L β η₀ w
      else DPTheory.Paper11.huberWeakQuad L η₀ w
```

### `DPTheory.Paper11.objPertMinVal` (`def`, L15250)

```lean
def DPTheory.Paper11.objPertMinVal :
(ℝ → ℝ) → ℝ → ℝ
:=
fun F b => sInf {y | ∀ (x : ℝ), F y + b * y ≤ F x + b * x}
```

### `DPTheory.Paper11.objPertSelect` (`def`, L15262)

```lean
def DPTheory.Paper11.objPertSelect :
{n : ℕ} → ℝ → ℝ → ℝ → (Fin n → Bool) → ℝ → ℝ ⊕ Unit
:=
fun {n} L β η₀ S b =>
  if |b| < L / 2 then
    Sum.inl (DPTheory.Paper11.objPertMinVal (DPTheory.Paper11.objPertEmpObj L β η₀ S) b)
  else Sum.inr ()
```

### `DPTheory.Paper11.objPertMech` (`def`, L15265)

```lean
def DPTheory.Paper11.objPertMech :
{n : ℕ} → ℝ → ℝ → ℝ → ℝ → (Fin n → Bool) → MeasureTheory.Measure (ℝ ⊕ Unit)
:=
fun {n} L β η₀ σ S =>
  MeasureTheory.Measure.map (DPTheory.Paper11.objPertSelect L β η₀ S)
    (ProbabilityTheory.gaussianReal 0 (Nonneg.mk (σ ^ 2) ⋯))
```

### `DPTheory.Paper11.bump1D` (`def`, L16099)

```lean
def DPTheory.Paper11.bump1D :
ℝ → ℝ → ℝ
:=
fun c t => if |t - c| < 1 then (1 - (t - c) ^ 2) ^ 2 else 0
```

### `DPTheory.Paper11.bump1DDeriv` (`def`, L16104)

```lean
def DPTheory.Paper11.bump1DDeriv :
ℝ → ℝ → ℝ
:=
fun c t => if |t - c| < 1 then -4 * (t - c) * (1 - (t - c) ^ 2) else 0
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (213)

### `DPTheory.Paper11.epsDeltaClose_of_renyiDiv_le` (`theorem`, L131)

```lean
theorem DPTheory.Paper11.epsDeltaClose_of_renyiDiv_le :
∀ {β : Type u_2} [inst : MeasurableSpace β] {μ ν : MeasureTheory.Measure β}
  [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν] {r c δ : ℝ},
  1 < r →
    0 ≤ c →
      0 < δ →
        DPTheory.renyiDiv r μ ν ≤ ENNReal.ofReal c →
          DPTheory.EpsDeltaClose μ ν (c + Real.log (1 / δ) / (r - 1)) δ
```

### `DPTheory.Paper11.probZCDP_to_probApproxDP` (`theorem`, L252)

```lean
theorem DPTheory.Paper11.probZCDP_to_probApproxDP :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {M : α → MeasureTheory.Measure β}
  {Adj : α → α → Prop} {ρ δ : ℝ},
  0 < ρ →
    0 < δ →
      δ < 1 →
        DPTheory.ProbZCDP M Adj ρ → DPTheory.ProbApproxDP M Adj (ρ + 2 * √(ρ * Real.log (1 / δ))) δ
```

### `DPTheory.Paper11.zcdp_rho_calibration` (`theorem`, L290)

```lean
theorem DPTheory.Paper11.zcdp_rho_calibration :
∀ {ε δ : ℝ},
  0 < ε →
    ε ≤ 1 →
      0 < δ →
        δ < 1 / 2 →
          have ρ := ε ^ 2 / (8 * Real.log (2 / δ));
          0 < ρ ∧ ρ < 1 ∧ ρ + 2 * √(ρ * Real.log (1 / δ)) < ε ∧ 1 / √ρ ≤ 4 * √(Real.log (1 / δ)) / ε
```

### `DPTheory.Paper11.probZCDP_to_probApproxDP_calibrated` (`theorem`, L362)

```lean
theorem DPTheory.Paper11.probZCDP_to_probApproxDP_calibrated :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {M : α → MeasureTheory.Measure β}
  {Adj : α → α → Prop} {ρ' ε δ : ℝ},
  0 < ε →
    ε ≤ 1 →
      0 < δ →
        δ < 1 / 2 →
          ρ' ≤ ε ^ 2 / (8 * Real.log (2 / δ)) →
            DPTheory.ProbZCDP M Adj ρ' → DPTheory.ProbApproxDP M Adj ε δ
```

### `DPTheory.Paper11.renyiDiv_pi_le_sum` (`theorem`, L428)

```lean
theorem DPTheory.Paper11.renyiDiv_pi_le_sum :
∀ {d : ℕ} {β : Fin d → Type u_4} [inst : (i : Fin d) → MeasurableSpace (β i)]
  {μ ν : (i : Fin d) → MeasureTheory.Measure (β i)}
  [∀ (i : Fin d), MeasureTheory.IsProbabilityMeasure (μ i)]
  [∀ (i : Fin d), MeasureTheory.IsProbabilityMeasure (ν i)] {r : ℝ},
  1 < r →
    ∀ {c : Fin d → ℝ},
      (∀ (i : Fin d), 0 ≤ c i) →
        (∀ (i : Fin d), DPTheory.renyiDiv r (μ i) (ν i) ≤ ENNReal.ofReal (c i)) →
          DPTheory.renyiDiv r (MeasureTheory.Measure.pi μ) (MeasureTheory.Measure.pi ν) ≤
            ENNReal.ofReal (∑ i, c i)
```

### `DPTheory.Paper11.instIsProbabilityMeasureGaussianVecMech` (`theorem`, L547)

```lean
theorem DPTheory.Paper11.instIsProbabilityMeasureGaussianVecMech :
∀ {α : Type u_1} {d : ℕ} (q : α → Fin d → ℝ) (v : NNReal) (x : α),
  MeasureTheory.IsProbabilityMeasure (DPTheory.Paper11.gaussianVecMech q v x)
```

### `DPTheory.Paper11.gaussianVecMech_probZCDP` (`theorem`, L551)

```lean
theorem DPTheory.Paper11.gaussianVecMech_probZCDP :
∀ {α : Type u_1} {d : ℕ} {Adj : α → α → Prop} {q : α → Fin d → ℝ} {Δ₂ ρ : ℝ},
  0 ≤ Δ₂ →
    0 < ρ →
      (∀ (x y : α), Adj x y → ∑ i, (q x i - q y i) ^ 2 ≤ Δ₂ ^ 2) →
        ∀ {v : NNReal},
          v ≠ 0 →
            Δ₂ ^ 2 / (2 * ρ) ≤ ↑v → DPTheory.ProbZCDP (DPTheory.Paper11.gaussianVecMech q v) Adj ρ
```

### `DPTheory.Paper11.const_probZCDP` (`theorem`, L579)

```lean
theorem DPTheory.Paper11.const_probZCDP :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {μ : MeasureTheory.Measure β}
  [MeasureTheory.IsProbabilityMeasure μ] {Adj : α → α → Prop} {ρ : ℝ},
  0 ≤ ρ → DPTheory.ProbZCDP (fun x => μ) Adj ρ
```

### `DPTheory.Paper11.renyiDiv_le_iff_moment_le` (`theorem`, L586)

```lean
theorem DPTheory.Paper11.renyiDiv_le_iff_moment_le :
∀ {β : Type u_2} [inst : MeasurableSpace β] {μ ν : MeasureTheory.Measure β}
  [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν] {r c : ℝ},
  1 < r →
    0 ≤ c →
      (DPTheory.renyiDiv r μ ν ≤ ENNReal.ofReal c ↔
        μ.AbsolutelyContinuous ν ∧
          ∫⁻ (x : β), μ.rnDeriv ν x ^ r ∂ν ≤ ENNReal.ofReal (Real.exp ((r - 1) * c)))
```

### `DPTheory.Paper11.renyiDiv_compProd_le` (`theorem`, L636)

```lean
theorem DPTheory.Paper11.renyiDiv_compProd_le :
∀ {β : Type u_2} {γ : Type u_3} [inst : MeasurableSpace β] [inst_1 : MeasurableSpace γ]
  [MeasurableSpace.CountableOrCountablyGenerated β γ] {μ₁ ν₁ : MeasureTheory.Measure β}
  [MeasureTheory.IsProbabilityMeasure μ₁] [MeasureTheory.IsProbabilityMeasure ν₁]
  {κ₁ κ₂ : ProbabilityTheory.Kernel β γ} [ProbabilityTheory.IsMarkovKernel κ₁]
  [ProbabilityTheory.IsMarkovKernel κ₂] {r c₁ c₂ : ℝ},
  1 < r →
    0 ≤ c₁ →
      0 ≤ c₂ →
        DPTheory.renyiDiv r μ₁ ν₁ ≤ ENNReal.ofReal c₁ →
          (∀ (b : β), DPTheory.renyiDiv r (κ₁ b) (κ₂ b) ≤ ENNReal.ofReal c₂) →
            DPTheory.renyiDiv r (μ₁.compProd κ₁) (ν₁.compProd κ₂) ≤ ENNReal.ofReal (c₁ + c₂)
```

### `DPTheory.Paper11.renyiDiv_map_le` (`theorem`, L696)

```lean
theorem DPTheory.Paper11.renyiDiv_map_le :
∀ {β : Type u_2} {γ : Type u_3} [inst : MeasurableSpace β] [inst_1 : MeasurableSpace γ] {r : ℝ},
  1 < r →
    ∀ (μ ν : MeasureTheory.Measure β) [MeasureTheory.IsProbabilityMeasure μ]
      [MeasureTheory.IsProbabilityMeasure ν] {f : β → γ},
      Measurable f →
        DPTheory.renyiDiv r (MeasureTheory.Measure.map f μ) (MeasureTheory.Measure.map f ν) ≤
          DPTheory.renyiDiv r μ ν
```

### `DPTheory.Paper11.probZCDP_postprocess_map` (`theorem`, L856)

```lean
theorem DPTheory.Paper11.probZCDP_postprocess_map :
∀ {α : Type u_1} {β : Type u_2} {γ : Type u_3} [inst : MeasurableSpace β]
  [inst_1 : MeasurableSpace γ] {M : α → MeasureTheory.Measure β} {Adj : α → α → Prop} {ρ : ℝ},
  DPTheory.ProbZCDP M Adj ρ →
    ∀ {f : β → γ},
      Measurable f → DPTheory.ProbZCDP (fun x => MeasureTheory.Measure.map f (M x)) Adj ρ
```

### `DPTheory.Paper11.probZCDP_adaptive_compProd` (`theorem`, L864)

```lean
theorem DPTheory.Paper11.probZCDP_adaptive_compProd :
∀ {α : Type u_1} {β : Type u_2} {γ : Type u_3} [inst : MeasurableSpace β]
  [inst_1 : MeasurableSpace γ] [MeasurableSpace.CountableOrCountablyGenerated β γ]
  {Adj : α → α → Prop} {M₁ : α → MeasureTheory.Measure β} {κ₂ : α → ProbabilityTheory.Kernel β γ}
  [∀ (x : α), ProbabilityTheory.IsMarkovKernel (κ₂ x)] {ρ₁ ρ₂ : ℝ},
  0 ≤ ρ₂ →
    DPTheory.ProbZCDP M₁ Adj ρ₁ →
      (∀ (b : β), DPTheory.ProbZCDP (fun x => (κ₂ x) b) Adj ρ₂) →
        DPTheory.ProbZCDP (fun x => (M₁ x).compProd (κ₂ x)) Adj (ρ₁ + ρ₂)
```

### `DPTheory.Paper11.probZCDP_adaptive_pi` (`theorem`, L880)

```lean
theorem DPTheory.Paper11.probZCDP_adaptive_pi :
∀ {α : Type u_1} {β : Type u_4} [inst : MeasurableSpace β] [MeasurableSpace.CountablyGenerated β]
  {Adj : α → α → Prop} {κ : (j : ℕ) → α → ProbabilityTheory.Kernel (Fin j → β) β}
  [∀ (j : ℕ) (x : α), ProbabilityTheory.IsMarkovKernel (κ j x)] {ρ : ℕ → ℝ},
  (∀ (j : ℕ), 0 ≤ ρ j) →
    (∀ (j : ℕ) (h : Fin j → β), DPTheory.ProbZCDP (fun x => (κ j x) h) Adj (ρ j)) →
      ∀ (k : ℕ), DPTheory.ProbZCDP (DPTheory.adaptivePi κ k) Adj (∑ j, ρ ↑j)
```

### `DPTheory.Paper11.klDiv_le_of_forall_renyiDiv_le` (`theorem`, L899)

```lean
theorem DPTheory.Paper11.klDiv_le_of_forall_renyiDiv_le :
∀ {β : Type u_2} [inst : MeasurableSpace β] {μ ν : MeasureTheory.Measure β}
  [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν] {ρ : ℝ},
  0 ≤ ρ →
    (∀ (r : ℝ), 1 < r → DPTheory.renyiDiv r μ ν ≤ ENNReal.ofReal (r * ρ)) →
      InformationTheory.klDiv μ ν ≤ ENNReal.ofReal ρ
```

### `DPTheory.Paper11.klDiv_le_of_probZCDP` (`theorem`, L1077)

```lean
theorem DPTheory.Paper11.klDiv_le_of_probZCDP :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {M : α → MeasureTheory.Measure β}
  {Adj : α → α → Prop} {ρ : ℝ},
  DPTheory.ProbZCDP M Adj ρ →
    ∀ {x y : α}, Adj x y → InformationTheory.klDiv (M x) (M y) ≤ ENNReal.ofReal ρ
```

### `DPTheory.Paper11.donsker_varadhan_ineq` (`theorem`, L1085)

```lean
theorem DPTheory.Paper11.donsker_varadhan_ineq :
∀ {β : Type u_2} [inst : MeasurableSpace β] (P Q : MeasureTheory.Measure β)
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q],
  InformationTheory.klDiv P Q ≠ ⊤ →
    ∀ {f : β → ℝ},
      Measurable f →
        MeasureTheory.Integrable f P →
          MeasureTheory.Integrable (fun x => Real.exp (f x)) Q →
            ∫ (x : β), f x ∂P ≤
              (InformationTheory.klDiv P Q).toReal + Real.log (∫ (x : β), Real.exp (f x) ∂Q)
```

### `DPTheory.Paper11.instIsProbabilityMeasureSampleLaw` (`theorem`, L1202)

```lean
theorem DPTheory.Paper11.instIsProbabilityMeasureSampleLaw :
∀ (n : ℕ) {Z : Type u_1} [inst : MeasurableSpace Z] (P : MeasureTheory.Measure Z)
  [MeasureTheory.IsProbabilityMeasure P],
  MeasureTheory.IsProbabilityMeasure (DPTheory.Paper11.sampleLaw n P)
```

### `DPTheory.Paper11.instIsProbabilityMeasureJointSampleOutputLaw` (`theorem`, L1212)

```lean
theorem DPTheory.Paper11.instIsProbabilityMeasureJointSampleOutputLaw :
∀ {n : ℕ} {Z : Type u_1} {Ω : Type u_2} [inst : MeasurableSpace Z] [inst_1 : MeasurableSpace Ω]
  (P : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure P]
  (κ : ProbabilityTheory.Kernel (Fin n → Z) Ω) [ProbabilityTheory.IsMarkovKernel κ],
  MeasureTheory.IsProbabilityMeasure (DPTheory.Paper11.jointSampleOutputLaw P κ)
```

### `DPTheory.Paper11.instIsProbabilityMeasureOutputMarginalLaw` (`theorem`, L1225)

```lean
theorem DPTheory.Paper11.instIsProbabilityMeasureOutputMarginalLaw :
∀ {n : ℕ} {Z : Type u_1} {Ω : Type u_2} [inst : MeasurableSpace Z] [inst_1 : MeasurableSpace Ω]
  (P : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure P]
  (κ : ProbabilityTheory.Kernel (Fin n → Z) Ω) [ProbabilityTheory.IsMarkovKernel κ],
  MeasureTheory.IsProbabilityMeasure (DPTheory.Paper11.outputMarginalLaw P κ)
```

### `DPTheory.Paper11.instIsProbabilityMeasureProdSampleOutputLaw` (`theorem`, L1239)

```lean
theorem DPTheory.Paper11.instIsProbabilityMeasureProdSampleOutputLaw :
∀ {n : ℕ} {Z : Type u_1} {Ω : Type u_2} [inst : MeasurableSpace Z] [inst_1 : MeasurableSpace Ω]
  (P : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure P]
  (κ : ProbabilityTheory.Kernel (Fin n → Z) Ω) [ProbabilityTheory.IsMarkovKernel κ],
  MeasureTheory.IsProbabilityMeasure (DPTheory.Paper11.prodSampleOutputLaw P κ)
```

### `DPTheory.Paper11.measurable_of_continuous_of_measurable` (`theorem`, L1246)

```lean
theorem DPTheory.Paper11.measurable_of_continuous_of_measurable :
∀ {X : Type u_1} {E : Type u_2} [inst : MeasurableSpace X] [inst_1 : MetricSpace E]
  [inst_2 : MeasurableSpace E] [BorelSpace E] {d : ℕ} (F : X → DPTheory.Paper11.Vec d → E),
  (∀ (x : X), Continuous (F x)) →
    (∀ (w : DPTheory.Paper11.Vec d), Measurable fun x => F x w) → Measurable fun p => F p.1 p.2
```

### `DPTheory.Paper11.popGrad_norm_le` (`theorem`, L1303)

```lean
theorem DPTheory.Paper11.popGrad_norm_le :
∀ {d : ℕ} {Z : Type u_1} [inst : MeasurableSpace Z] (P : MeasureTheory.Measure Z)
  [MeasureTheory.IsProbabilityMeasure P] {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β : ℝ},
  0 ≤ L →
    DPTheory.Paper11.IndividualSmoothLip f g L β →
      (∀ (w : DPTheory.Paper11.Vec d), Measurable (g w)) →
        ∀ (w : DPTheory.Paper11.Vec d), ‖DPTheory.Paper11.popGrad P g w‖ ≤ L
```

### `DPTheory.Paper11.popGrad_lip` (`theorem`, L1317)

```lean
theorem DPTheory.Paper11.popGrad_lip :
∀ {d : ℕ} {Z : Type u_1} [inst : MeasurableSpace Z] (P : MeasureTheory.Measure Z)
  [MeasureTheory.IsProbabilityMeasure P] {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β : ℝ},
  DPTheory.Paper11.IndividualSmoothLip f g L β →
    (∀ (w : DPTheory.Paper11.Vec d), Measurable (g w)) →
      ∀ (w w' : DPTheory.Paper11.Vec d),
        ‖DPTheory.Paper11.popGrad P g w - DPTheory.Paper11.popGrad P g w'‖ ≤ β * ‖w - w'‖
```

### `DPTheory.Paper11.popGrad_continuous` (`theorem`, L1335)

```lean
theorem DPTheory.Paper11.popGrad_continuous :
∀ {d : ℕ} {Z : Type u_1} [inst : MeasurableSpace Z] (P : MeasureTheory.Measure Z)
  [MeasureTheory.IsProbabilityMeasure P] {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β : ℝ},
  DPTheory.Paper11.IndividualSmoothLip f g L β →
    (∀ (w : DPTheory.Paper11.Vec d), Measurable (g w)) → Continuous (DPTheory.Paper11.popGrad P g)
```

### `DPTheory.Paper11.popRisk_lip` (`theorem`, L1351)

```lean
theorem DPTheory.Paper11.popRisk_lip :
∀ {d : ℕ} {Z : Type u_1} [inst : MeasurableSpace Z] (P : MeasureTheory.Measure Z)
  [MeasureTheory.IsProbabilityMeasure P] {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β : ℝ},
  DPTheory.Paper11.IndividualSmoothLip f g L β →
    (∀ (w : DPTheory.Paper11.Vec d), Measurable (f w)) →
      MeasureTheory.Integrable (f 0) P →
        ∀ (w w' : DPTheory.Paper11.Vec d),
          |DPTheory.Paper11.popRisk P f w - DPTheory.Paper11.popRisk P f w'| ≤ L * ‖w - w'‖
```

### `DPTheory.Paper11.popRisk_continuous` (`theorem`, L1372)

```lean
theorem DPTheory.Paper11.popRisk_continuous :
∀ {d : ℕ} {Z : Type u_1} [inst : MeasurableSpace Z] (P : MeasureTheory.Measure Z)
  [MeasureTheory.IsProbabilityMeasure P] {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β : ℝ},
  DPTheory.Paper11.IndividualSmoothLip f g L β →
    (∀ (w : DPTheory.Paper11.Vec d), Measurable (f w)) →
      MeasureTheory.Integrable (f 0) P → Continuous (DPTheory.Paper11.popRisk P f)
```

### `DPTheory.Paper11.popRisk_hasFDerivAt` (`theorem`, L1388)

```lean
theorem DPTheory.Paper11.popRisk_hasFDerivAt :
∀ {d : ℕ} {Z : Type u_1} [inst : MeasurableSpace Z] (P : MeasureTheory.Measure Z)
  [MeasureTheory.IsProbabilityMeasure P] {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β : ℝ},
  0 ≤ L →
    DPTheory.Paper11.IndividualSmoothLip f g L β →
      (∀ (w : DPTheory.Paper11.Vec d), Measurable (f w)) →
        MeasureTheory.Integrable (f 0) P →
          (∀ (w : DPTheory.Paper11.Vec d), Measurable (g w)) →
            (∀ (w : DPTheory.Paper11.Vec d) (z : Z),
                HasFDerivAt (fun y => f y z) ((innerSL ℝ) (g w z)) w) →
              ∀ (w : DPTheory.Paper11.Vec d),
                HasFDerivAt (DPTheory.Paper11.popRisk P f)
                  ((innerSL ℝ) (DPTheory.Paper11.popGrad P g w)) w
```

### `DPTheory.Paper11.empGrad_norm_le` (`theorem`, L1423)

```lean
theorem DPTheory.Paper11.empGrad_norm_le :
∀ {d n : ℕ} {Z : Type u_1} {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β : ℝ},
  0 ≤ L →
    0 < n →
      DPTheory.Paper11.IndividualSmoothLip f g L β →
        ∀ (S : Fin n → Z) (w : DPTheory.Paper11.Vec d), ‖DPTheory.Paper11.empGrad g S w‖ ≤ L
```

### `DPTheory.Paper11.empGrad_lip` (`theorem`, L1439)

```lean
theorem DPTheory.Paper11.empGrad_lip :
∀ {d n : ℕ} {Z : Type u_1} {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β : ℝ},
  0 < n →
    DPTheory.Paper11.IndividualSmoothLip f g L β →
      ∀ (S : Fin n → Z) (w w' : DPTheory.Paper11.Vec d),
        ‖DPTheory.Paper11.empGrad g S w - DPTheory.Paper11.empGrad g S w'‖ ≤ β * ‖w - w'‖
```

### `DPTheory.Paper11.empGrad_continuous` (`theorem`, L1455)

```lean
theorem DPTheory.Paper11.empGrad_continuous :
∀ {d n : ℕ} {Z : Type u_1} {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β : ℝ},
  0 < n →
    DPTheory.Paper11.IndividualSmoothLip f g L β →
      ∀ (S : Fin n → Z), Continuous (DPTheory.Paper11.empGrad g S)
```

### `DPTheory.Paper11.empRisk_descent` (`theorem`, L1468)

```lean
theorem DPTheory.Paper11.empRisk_descent :
∀ {d n : ℕ} {Z : Type u_1} {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β : ℝ},
  0 < n →
    DPTheory.Paper11.IndividualSmoothLip f g L β →
      ∀ (S : Fin n → Z) (w w' : DPTheory.Paper11.Vec d),
        DPTheory.Paper11.empRisk f S w' - DPTheory.Paper11.empRisk f S w ≤
          inner ℝ (DPTheory.Paper11.empGrad g S w) (w' - w) + β / 2 * ‖w' - w‖ ^ 2
```

### `DPTheory.Paper11.hammingAdj_exists_single_diff` (`theorem`, L1489)

```lean
theorem DPTheory.Paper11.hammingAdj_exists_single_diff :
∀ {n : ℕ} {Z : Type u_1} [inst : DecidableEq Z] {S S' : Fin n → Z},
  DPTheory.HammingAdj S S' → S = S' ∨ ∃ i₀, ∀ (j : Fin n), j ≠ i₀ → S j = S' j
```

### `DPTheory.Paper11.empGrad_sensitivity` (`theorem`, L1507)

```lean
theorem DPTheory.Paper11.empGrad_sensitivity :
∀ {d n : ℕ} {Z : Type u_1} [inst : DecidableEq Z] {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β : ℝ},
  0 ≤ L →
    0 < n →
      DPTheory.Paper11.IndividualSmoothLip f g L β →
        ∀ {S S' : Fin n → Z},
          DPTheory.HammingAdj S S' →
            ∀ (w : DPTheory.Paper11.Vec d),
              ‖DPTheory.Paper11.empGrad g S w - DPTheory.Paper11.empGrad g S' w‖ ≤ 2 * L / ↑n
```

### `DPTheory.Paper11.empGradDiff_sensitivity` (`theorem`, L1534)

```lean
theorem DPTheory.Paper11.empGradDiff_sensitivity :
∀ {d n : ℕ} {Z : Type u_1} [inst : DecidableEq Z] {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β : ℝ},
  0 ≤ β →
    0 < n →
      DPTheory.Paper11.IndividualSmoothLip f g L β →
        ∀ {S S' : Fin n → Z},
          DPTheory.HammingAdj S S' →
            ∀ (w w' : DPTheory.Paper11.Vec d),
              ‖DPTheory.Paper11.empGrad g S w' - DPTheory.Paper11.empGrad g S w -
                    (DPTheory.Paper11.empGrad g S' w' - DPTheory.Paper11.empGrad g S' w)‖ ≤
                2 * β / ↑n * ‖w' - w‖
```

### `DPTheory.Paper11.kl_convex_second_arg_fin` (`theorem`, L1571)

```lean
theorem DPTheory.Paper11.kl_convex_second_arg_fin :
∀ {ι : Type u_1} {Ω : Type u_2} [inst : Fintype ι] [inst_1 : Fintype Ω] {p : Ω → ℝ} {w : ι → ℝ}
  {q : ι → Ω → ℝ},
  (∀ (ω : Ω), 0 ≤ p ω) →
    (∀ (k : ι), 0 ≤ w k) →
      ∑ k, w k = 1 →
        (∀ (k : ι) (ω : Ω), 0 ≤ q k ω) →
          (∀ (k : ι) (ω : Ω), q k ω = 0 → p ω = 0) →
            (∑ ω, if p ω = 0 then 0 else p ω * Real.log (p ω / ∑ k, w k * q k ω)) ≤
              ∑ k, w k * ∑ ω, if p ω = 0 then 0 else p ω * Real.log (p ω / q k ω)
```

### `DPTheory.Paper11.klDiv_compProd_right_le` (`theorem`, L1636)

```lean
theorem DPTheory.Paper11.klDiv_compProd_right_le :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace α] [inst_1 : MeasurableSpace β]
  [MeasurableSpace.CountableOrCountablyGenerated α β] (μ : MeasureTheory.Measure α)
  [MeasureTheory.IsProbabilityMeasure μ] (κ₁ κ₂ : ProbabilityTheory.Kernel α β)
  [ProbabilityTheory.IsMarkovKernel κ₁] [ProbabilityTheory.IsMarkovKernel κ₂] {c : ℝ},
  0 ≤ c →
    (∀ (a : α), InformationTheory.klDiv (κ₁ a) (κ₂ a) ≤ ENNReal.ofReal c) →
      InformationTheory.klDiv (μ.compProd κ₁) (μ.compProd κ₂) ≤ ENNReal.ofReal c
```

### `DPTheory.Paper11.fact1_klDiv_joint_prod` (`theorem`, L1683)

```lean
theorem DPTheory.Paper11.fact1_klDiv_joint_prod :
∀ {n : ℕ} {Z : Type u_1} {Ω : Type u_2} [inst : DecidableEq Z] [inst_1 : MeasurableSpace Z]
  [StandardBorelSpace Z] [inst_3 : MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω]
  (P : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure P]
  (κ : ProbabilityTheory.Kernel (Fin n → Z) Ω) [ProbabilityTheory.IsMarkovKernel κ] {ρ' : ℝ},
  0 ≤ ρ' →
    (∀ (S S' : Fin n → Z),
        DPTheory.HammingAdj S S' → InformationTheory.klDiv (κ S) (κ S') ≤ ENNReal.ofReal ρ') →
      InformationTheory.klDiv (DPTheory.Paper11.jointSampleOutputLaw P κ)
          (DPTheory.Paper11.prodSampleOutputLaw P κ) ≤
        ENNReal.ofReal (↑n * ρ')
```

### `DPTheory.Paper11.fact1_zcdp_mutual_info` (`theorem`, L1968)

```lean
theorem DPTheory.Paper11.fact1_zcdp_mutual_info :
∀ {n : ℕ} {Z : Type u_1} {Ω : Type u_2} [inst : DecidableEq Z] [inst_1 : MeasurableSpace Z]
  [StandardBorelSpace Z] [inst_3 : MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω]
  (P : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure P]
  (κ : ProbabilityTheory.Kernel (Fin n → Z) Ω) [ProbabilityTheory.IsMarkovKernel κ] {ρ' : ℝ},
  DPTheory.ProbZCDP (fun S => κ S) DPTheory.HammingAdj ρ' →
    InformationTheory.klDiv (DPTheory.Paper11.jointSampleOutputLaw P κ)
          (DPTheory.Paper11.prodSampleOutputLaw P κ) ≠
        ⊤ ∧
      InformationTheory.klDiv (DPTheory.Paper11.jointSampleOutputLaw P κ)
            (DPTheory.Paper11.prodSampleOutputLaw P κ) ≤
          ENNReal.ofReal (↑n * ρ') ∧
        (InformationTheory.klDiv (DPTheory.Paper11.jointSampleOutputLaw P κ)
              (DPTheory.Paper11.prodSampleOutputLaw P κ)).toReal ≤
          ↑n * ρ'
```

### `DPTheory.Paper11.fact1_zcdp_mutual_info_fin` (`theorem`, L1992)

```lean
theorem DPTheory.Paper11.fact1_zcdp_mutual_info_fin :
∀ {n : ℕ} {Z : Type u_1} {Ω : Type u_2} [inst : DecidableEq Z] [inst_1 : Fintype Z]
  [inst_2 : Fintype Ω] [inst_3 : MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (P : PMF Z)
  (M : (Fin n → Z) → PMF Ω) {ρ' : ℝ},
  DPTheory.ProbZCDP (fun S => (M S).toMeasure) DPTheory.HammingAdj ρ' →
    have pS := fun S => ∏ i, (P (S i)).toReal;
    have pW := fun w => ∑ S, pS S * ((M S) w).toReal;
    have I_WS :=
      ∑ S,
        pS S *
          ∑ w,
            if ((M S) w).toReal = 0 then 0
            else ((M S) w).toReal * Real.log (((M S) w).toReal / pW w);
    I_WS ≤ ↑n * ρ'
```

### `DPTheory.Paper11.hilbert_avg_variance_bound` (`theorem`, L2602)

```lean
theorem DPTheory.Paper11.hilbert_avg_variance_bound :
∀ {d n : ℕ} {Ω : Type u_1} [inst : MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure P] {L : ℝ},
  0 ≤ L →
    0 < n →
      ∀ (X : Fin n → Ω → DPTheory.Paper11.Vec d) (μ : DPTheory.Paper11.Vec d),
        (∀ (i : Fin n), MeasureTheory.Integrable (X i) P) →
          (∀ (i : Fin n) (ω : Ω), ‖X i ω‖ ≤ L) →
            (∀ (i : Fin n), ∫ (ω : Ω), X i ω ∂P = μ) →
              (∀ (i j : Fin n), i ≠ j → ∫ (ω : Ω), inner ℝ (X i ω - μ) (X j ω - μ) ∂P = 0) →
                (∀ (i j : Fin n),
                    MeasureTheory.Integrable (fun ω => inner ℝ (X i ω - μ) (X j ω - μ)) P) →
                  ∫ (ω : Ω), ‖(1 / ↑n) • ∑ i, X i ω - μ‖ ^ 2 ∂P ≤ L ^ 2 / ↑n ∧
                    ∫ (ω : Ω), ‖(1 / ↑n) • ∑ i, X i ω - μ‖ ∂P ≤ L / √↑n
```

### `DPTheory.Paper11.lemma1a_bounded_diff` (`theorem`, L2725)

```lean
theorem DPTheory.Paper11.lemma1a_bounded_diff :
∀ {d n : ℕ} {Z : Type u_1} [inst : DecidableEq Z] {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β : ℝ},
  0 ≤ L →
    0 < n →
      DPTheory.Paper11.IndividualSmoothLip f g L β →
        ∀ (gradF : DPTheory.Paper11.Vec d → DPTheory.Paper11.Vec d) (w : DPTheory.Paper11.Vec d)
          {S S' : Fin n → Z},
          DPTheory.HammingAdj S S' →
            |‖gradF w - DPTheory.Paper11.empGrad g S w‖ -
                  ‖gradF w - DPTheory.Paper11.empGrad g S' w‖| ≤
              2 * L / ↑n
```

### `DPTheory.Paper11.lemma1a_gradient_generalization` (`theorem`, L2739)

```lean
theorem DPTheory.Paper11.lemma1a_gradient_generalization :
∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] (P_joint P_prod : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure P_joint] [MeasureTheory.IsProbabilityMeasure P_prod] {n : ℕ}
  {L ρ' : ℝ},
  0 < n →
    0 < L →
      0 ≤ ρ' →
        InformationTheory.klDiv P_joint P_prod ≤ ENNReal.ofReal (↑n * ρ') →
          ∀ {h : Ω → ℝ},
            Measurable h →
              MeasureTheory.Integrable h P_joint →
                (∀ (lam : ℝ),
                    0 ≤ lam →
                      MeasureTheory.Integrable (fun x => Real.exp (lam * (h x - L / √↑n))) P_prod) →
                  (∀ (lam : ℝ),
                      0 ≤ lam →
                        ∫ (x : Ω), Real.exp (lam * (h x - L / √↑n)) ∂P_prod ≤
                          Real.exp (lam ^ 2 * L ^ 2 / (2 * ↑n))) →
                    ∫ (x : Ω), h x ∂P_joint ≤ L / √↑n + √2 * L * √ρ'
```

### `DPTheory.Paper11.lemma1b_part_a_pointwise` (`theorem`, L2830)

```lean
theorem DPTheory.Paper11.lemma1b_part_a_pointwise :
∀ {d T : ℕ},
  0 < T →
    ∀ (F F_S : DPTheory.Paper11.Vec d → ℝ) (w : ℕ → DPTheory.Paper11.Vec d) {Δ η : ℝ},
      0 < η →
        F (w 0) - F (w T) ≤ Δ →
          F_S (w 0) - F_S (w T) ≤
            Δ + 1 / (4 * η) * ∑ t ∈ Finset.range T, ‖w (t + 1) - w t‖ ^ 2 +
              η * ↑T * DPTheory.Paper11.normRiskDiff F F_S (w 0) (w T) ^ 2
```

### `DPTheory.Paper11.lemma1b_slope_bounded` (`theorem`, L2903)

```lean
theorem DPTheory.Paper11.lemma1b_slope_bounded :
∀ {d : ℕ} {Z : Type u_1} {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β : ℝ},
  DPTheory.Paper11.IndividualSmoothLip f g L β →
    ∀ (w₀ w : DPTheory.Paper11.Vec d), w ≠ w₀ → ∀ (z : Z), |(f w₀ z - f w z) / ‖w - w₀‖| ≤ L
```

### `DPTheory.Paper11.normRiskDiff_abs_le` (`theorem`, L2912)

```lean
theorem DPTheory.Paper11.normRiskDiff_abs_le :
∀ {d n : ℕ} {Z : Type u_1} {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β : ℝ},
  0 ≤ L →
    0 < n →
      DPTheory.Paper11.IndividualSmoothLip f g L β →
        ∀ (F : DPTheory.Paper11.Vec d → ℝ),
          (∀ (w : DPTheory.Paper11.Vec d), |F 0 - F w| ≤ L * ‖w‖) →
            ∀ (S : Fin n → Z) (w : DPTheory.Paper11.Vec d),
              |DPTheory.Paper11.normRiskDiff F (DPTheory.Paper11.empRisk f S) 0 w| ≤ 2 * L
```

### `DPTheory.Paper11.lemma1b_part_b_second_moment` (`theorem`, L2941)

```lean
theorem DPTheory.Paper11.lemma1b_part_b_second_moment :
∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] (P_joint P_prod : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure P_joint] [MeasureTheory.IsProbabilityMeasure P_prod] {n : ℕ}
  {L ρ' : ℝ},
  0 < n →
    0 < L →
      0 ≤ ρ' →
        InformationTheory.klDiv P_joint P_prod ≤ ENNReal.ofReal (↑n * ρ') →
          ∀ {Y : Ω → ℝ},
            Measurable Y →
              MeasureTheory.Integrable (fun x => Y x ^ 2) P_joint →
                MeasureTheory.Integrable (fun x => Real.exp (3 * ↑n / (8 * L ^ 2) * Y x ^ 2))
                    P_prod →
                  ∫ (x : Ω), Real.exp (3 * ↑n / (8 * L ^ 2) * Y x ^ 2) ∂P_prod ≤ 2 →
                    ∫ (x : Ω), Y x ^ 2 ∂P_joint ≤ 8 * L ^ 2 / 3 * (ρ' + Real.log 2 / ↑n)
```

### `DPTheory.Paper11.lemma1b_gaussian_mgf_const` (`theorem`, L2981)

```lean
theorem DPTheory.Paper11.lemma1b_gaussian_mgf_const :
∀ {n : ℕ} {L : ℝ},
  0 < n →
    0 < L →
      have σ_Y := L / √↑n;
      have lam := 3 * ↑n / (8 * L ^ 2);
      1 / √(1 - 2 * lam * σ_Y ^ 2) = 2
```

### `DPTheory.Paper11.appendixA1_sharpened_second_moment` (`theorem`, L2998)

```lean
theorem DPTheory.Paper11.appendixA1_sharpened_second_moment :
∀ {n : ℕ} {L ρ' E_Y2 : ℝ},
  0 < n →
    0 < L →
      0 ≤ ρ' →
        (∀ (θ : ℝ),
            0 < θ → θ < 1 → E_Y2 ≤ 2 * L ^ 2 / θ * (ρ' + 1 / (2 * ↑n) * Real.log (1 / (1 - θ)))) →
          E_Y2 ≤ 2 * L ^ 2 * ρ' + L ^ 2 / ↑n * (1 + 2 * Real.log (2 + 2 * ↑n * ρ'))
```

### `DPTheory.Paper11.hilbert_avg_variance_bound_iid` (`theorem`, L3051)

```lean
theorem DPTheory.Paper11.hilbert_avg_variance_bound_iid :
∀ {d n : ℕ} {Z : Type u_1} [inst : MeasurableSpace Z] (P : MeasureTheory.Measure Z)
  [MeasureTheory.IsProbabilityMeasure P] {L : ℝ},
  0 ≤ L →
    0 < n →
      ∀ (g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d) (w : DPTheory.Paper11.Vec d),
        Measurable (g w) →
          (∀ (z : Z), ‖g w z‖ ≤ L) →
            ∫ (S : Fin n → Z),
                  ‖DPTheory.Paper11.empGrad g S w - DPTheory.Paper11.popGrad P g w‖ ^
                    2 ∂DPTheory.Paper11.sampleLaw n P ≤
                L ^ 2 / ↑n ∧
              ∫ (S : Fin n → Z),
                  ‖DPTheory.Paper11.empGrad g S w -
                      DPTheory.Paper11.popGrad P g w‖ ∂DPTheory.Paper11.sampleLaw n P ≤
                L / √↑n
```

### `DPTheory.Paper11.fact1_zcdp_klDiv_joint_prod_fin` (`theorem`, L3163)

```lean
theorem DPTheory.Paper11.fact1_zcdp_klDiv_joint_prod_fin :
∀ {n : ℕ} {Z : Type u_1} {Ω : Type u_2} [inst : DecidableEq Z] [inst_1 : Fintype Z] [Fintype Ω]
  [inst_3 : MeasurableSpace Z] [DiscreteMeasurableSpace Z] [inst_5 : MeasurableSpace Ω]
  [DiscreteMeasurableSpace Ω] (P : PMF Z) (M : (Fin n → Z) → PMF Ω) {ρ' : ℝ},
  DPTheory.ProbZCDP (fun S => (M S).toMeasure) DPTheory.HammingAdj ρ' →
    have pS_pmf := PMF.ofFintype (fun S => ∏ i, P (S i)) ⋯;
    have pJoint := pS_pmf.bind fun S => PMF.map (fun w => (S, w)) (M S);
    have pW := pS_pmf.bind M;
    have pProd := pS_pmf.bind fun S => PMF.map (fun w => (S, w)) pW;
    InformationTheory.klDiv pJoint.toMeasure pProd.toMeasure ≤ ENNReal.ofReal (↑n * ρ')
```

### `DPTheory.Paper11.mcdiarmid_hasSubgaussianMGF` (`theorem`, L3250)

```lean
theorem DPTheory.Paper11.mcdiarmid_hasSubgaussianMGF :
∀ {n : ℕ} {Z : Type u_1} [inst : MeasurableSpace Z] (P : MeasureTheory.Measure Z)
  [MeasureTheory.IsProbabilityMeasure P] (h : (Fin n → Z) → ℝ),
  Measurable h →
    ∀ {c : ℝ},
      0 ≤ c →
        (∀ (S : Fin n → Z) (i : Fin n) (z' : Z), |h S - h (Function.update S i z')| ≤ c) →
          ProbabilityTheory.HasSubgaussianMGF
            (fun S => h S - ∫ (S' : Fin n → Z), h S' ∂DPTheory.Paper11.sampleLaw n P)
            (Nonneg.mk (↑n * c ^ 2 / 4) ⋯) (DPTheory.Paper11.sampleLaw n P)
```

### `DPTheory.Paper11.integral_exp_sq_le_of_hasSubgaussianMGF` (`theorem`, L3467)

```lean
theorem DPTheory.Paper11.integral_exp_sq_le_of_hasSubgaussianMGF :
∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure μ] {X : Ω → ℝ} {c : NNReal},
  Measurable X →
    ProbabilityTheory.HasSubgaussianMGF X c μ →
      ∀ {lam : ℝ},
        0 ≤ lam →
          2 * lam * ↑c < 1 →
            MeasureTheory.Integrable (fun ω => Real.exp (lam * X ω ^ 2)) μ ∧
              ∫ (ω : Ω), Real.exp (lam * X ω ^ 2) ∂μ ≤ 1 / √(1 - 2 * lam * ↑c)
```

### `DPTheory.Paper11.normRiskDiff_hasSubgaussianMGF` (`theorem`, L3566)

```lean
theorem DPTheory.Paper11.normRiskDiff_hasSubgaussianMGF :
∀ {d n : ℕ} {Z : Type u_1} [inst : MeasurableSpace Z] (P : MeasureTheory.Measure Z)
  [MeasureTheory.IsProbabilityMeasure P] {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β : ℝ} (hn : 0 < n) (hL : 0 < L),
  DPTheory.Paper11.IndividualSmoothLip f g L β →
    (∀ (w : DPTheory.Paper11.Vec d), Measurable (f w)) →
      MeasureTheory.Integrable (f 0) P →
        ∀ (w : DPTheory.Paper11.Vec d),
          ProbabilityTheory.HasSubgaussianMGF
            (fun S =>
              DPTheory.Paper11.normRiskDiff (DPTheory.Paper11.popRisk P f)
                (DPTheory.Paper11.empRisk f S) 0 w)
            (Nonneg.mk (L ^ 2 / ↑n) ⋯) (DPTheory.Paper11.sampleLaw n P)
```

### `DPTheory.Paper11.lemma1a_learning_model` (`theorem`, L3677)

```lean
theorem DPTheory.Paper11.lemma1a_learning_model :
∀ {d n : ℕ} {Z : Type u_1} [inst : DecidableEq Z] [inst_1 : MeasurableSpace Z]
  [StandardBorelSpace Z] (P : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure P]
  (κ : ProbabilityTheory.Kernel (Fin n → Z) (DPTheory.Paper11.Vec d))
  [ProbabilityTheory.IsMarkovKernel κ] {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β ρ' : ℝ},
  0 < n →
    0 < L →
      0 ≤ ρ' →
        DPTheory.Paper11.IndividualSmoothLip f g L β →
          (∀ (w : DPTheory.Paper11.Vec d), Measurable (g w)) →
            (∀ (S S' : Fin n → Z),
                DPTheory.HammingAdj S S' →
                  InformationTheory.klDiv (κ S) (κ S') ≤ ENNReal.ofReal ρ') →
              ∫ (p : (Fin n → Z) × DPTheory.Paper11.Vec d),
                  ‖DPTheory.Paper11.popGrad P g p.2 -
                      DPTheory.Paper11.empGrad g p.1
                        p.2‖ ∂DPTheory.Paper11.jointSampleOutputLaw P κ ≤
                L / √↑n + √2 * L * √ρ'
```

### `DPTheory.Paper11.lemma1b_learning_model` (`theorem`, L3771)

```lean
theorem DPTheory.Paper11.lemma1b_learning_model :
∀ {d n : ℕ} {Z : Type u_1} [inst : DecidableEq Z] [inst_1 : MeasurableSpace Z]
  [StandardBorelSpace Z] (P : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure P]
  (κ_T : ProbabilityTheory.Kernel (Fin n → Z) (DPTheory.Paper11.Vec d))
  [ProbabilityTheory.IsMarkovKernel κ_T] {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β ρ' : ℝ},
  0 < n →
    0 < L →
      0 ≤ ρ' →
        DPTheory.Paper11.IndividualSmoothLip f g L β →
          (∀ (w : DPTheory.Paper11.Vec d), Measurable (f w)) →
            MeasureTheory.Integrable (f 0) P →
              (∀ (S S' : Fin n → Z),
                  DPTheory.HammingAdj S S' →
                    InformationTheory.klDiv (κ_T S) (κ_T S') ≤ ENNReal.ofReal ρ') →
                ∫ (p : (Fin n → Z) × DPTheory.Paper11.Vec d),
                    DPTheory.Paper11.normRiskDiff (DPTheory.Paper11.popRisk P f)
                        (DPTheory.Paper11.empRisk f p.1) 0 p.2 ^
                      2 ∂DPTheory.Paper11.jointSampleOutputLaw P κ_T ≤
                  8 * L ^ 2 / 3 * (ρ' + Real.log 2 / ↑n)
```

### `DPTheory.Paper11.appendixA1_learning_model` (`theorem`, L3872)

```lean
theorem DPTheory.Paper11.appendixA1_learning_model :
∀ {d n : ℕ} {Z : Type u_1} [inst : DecidableEq Z] [inst_1 : MeasurableSpace Z]
  [StandardBorelSpace Z] (P : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure P]
  (κ_T : ProbabilityTheory.Kernel (Fin n → Z) (DPTheory.Paper11.Vec d))
  [ProbabilityTheory.IsMarkovKernel κ_T] {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β ρ' : ℝ},
  0 < n →
    0 < L →
      0 ≤ ρ' →
        DPTheory.Paper11.IndividualSmoothLip f g L β →
          (∀ (w : DPTheory.Paper11.Vec d), Measurable (f w)) →
            MeasureTheory.Integrable (f 0) P →
              (∀ (S S' : Fin n → Z),
                  DPTheory.HammingAdj S S' →
                    InformationTheory.klDiv (κ_T S) (κ_T S') ≤ ENNReal.ofReal ρ') →
                ∫ (p : (Fin n → Z) × DPTheory.Paper11.Vec d),
                    DPTheory.Paper11.normRiskDiff (DPTheory.Paper11.popRisk P f)
                        (DPTheory.Paper11.empRisk f p.1) 0 p.2 ^
                      2 ∂DPTheory.Paper11.jointSampleOutputLaw P κ_T ≤
                  2 * L ^ 2 * ρ' + L ^ 2 / ↑n * (1 + 2 * Real.log (2 + 2 * ↑n * ρ'))
```

### `DPTheory.Paper11.instIsProbabilityMeasureStdGaussianVec` (`theorem`, L4015)

```lean
theorem DPTheory.Paper11.instIsProbabilityMeasureStdGaussianVec :
∀ (d : ℕ), MeasureTheory.IsProbabilityMeasure (DPTheory.Paper11.stdGaussianVec d)
```

### `DPTheory.Paper11.stdGaussianVec_map_affine` (`theorem`, L4019)

```lean
theorem DPTheory.Paper11.stdGaussianVec_map_affine :
∀ {d : ℕ} (μ : Fin d → ℝ) (σ : ℝ),
  MeasureTheory.Measure.map (fun z i => μ i + σ * z i) (DPTheory.Paper11.stdGaussianVec d) =
    MeasureTheory.Measure.pi fun i => ProbabilityTheory.gaussianReal (μ i) (Nonneg.mk (σ ^ 2) ⋯)
```

### `DPTheory.Paper11.instIsMarkovKernelAffineGaussianKernel` (`theorem`, L4065)

```lean
theorem DPTheory.Paper11.instIsMarkovKernelAffineGaussianKernel :
∀ {H : Type u_1} [inst : MeasurableSpace H] {d : ℕ} (μ : H → Fin d → ℝ) (σ : H → ℝ)
  (hμ : Measurable μ) (hσ : Measurable σ),
  ProbabilityTheory.IsMarkovKernel (DPTheory.Paper11.affineGaussianKernel μ σ hμ hσ)
```

### `DPTheory.Paper11.finToVec_norm_sq` (`theorem`, L4082)

```lean
theorem DPTheory.Paper11.finToVec_norm_sq :
∀ {d : ℕ} (v : Fin d → ℝ), ‖DPTheory.Paper11.finToVec v‖ ^ 2 = ∑ i, v i ^ 2
```

### `DPTheory.Paper11.vec_norm_sq_eq_sum` (`theorem`, L4088)

```lean
theorem DPTheory.Paper11.vec_norm_sq_eq_sum :
∀ {d : ℕ} (v : DPTheory.Paper11.Vec d), ‖v‖ ^ 2 = ∑ i, v.ofLp i ^ 2
```

### `DPTheory.Paper11.stdGaussianVec_coord_integrable` (`theorem`, L4096)

```lean
theorem DPTheory.Paper11.stdGaussianVec_coord_integrable :
∀ {d : ℕ} (i : Fin d), MeasureTheory.Integrable (fun ξ => ξ i) (DPTheory.Paper11.stdGaussianVec d)
```

### `DPTheory.Paper11.stdGaussianVec_coord_sq_integrable` (`theorem`, L4103)

```lean
theorem DPTheory.Paper11.stdGaussianVec_coord_sq_integrable :
∀ {d : ℕ} (i : Fin d),
  MeasureTheory.Integrable (fun ξ => ξ i ^ 2) (DPTheory.Paper11.stdGaussianVec d)
```

### `DPTheory.Paper11.stdGaussianVec_coord_mean` (`theorem`, L4110)

```lean
theorem DPTheory.Paper11.stdGaussianVec_coord_mean :
∀ {d : ℕ} (i : Fin d), ∫ (ξ : Fin d → ℝ), ξ i ∂DPTheory.Paper11.stdGaussianVec d = 0
```

### `DPTheory.Paper11.stdGaussianVec_coord_sq` (`theorem`, L4119)

```lean
theorem DPTheory.Paper11.stdGaussianVec_coord_sq :
∀ {d : ℕ} (i : Fin d), ∫ (ξ : Fin d → ℝ), ξ i ^ 2 ∂DPTheory.Paper11.stdGaussianVec d = 1
```

### `DPTheory.Paper11.stdGaussianVec_norm_sq_integrable` (`theorem`, L4133)

```lean
theorem DPTheory.Paper11.stdGaussianVec_norm_sq_integrable :
∀ (d : ℕ),
  MeasureTheory.Integrable (fun ξ => ‖DPTheory.Paper11.finToVec ξ‖ ^ 2)
    (DPTheory.Paper11.stdGaussianVec d)
```

### `DPTheory.Paper11.stdGaussianVec_norm_sq` (`theorem`, L4139)

```lean
theorem DPTheory.Paper11.stdGaussianVec_norm_sq :
∀ (d : ℕ),
  ∫ (ξ : Fin d → ℝ), ‖DPTheory.Paper11.finToVec ξ‖ ^ 2 ∂DPTheory.Paper11.stdGaussianVec d = ↑d
```

### `DPTheory.Paper11.stdGaussianVec_norm_integrable` (`theorem`, L4146)

```lean
theorem DPTheory.Paper11.stdGaussianVec_norm_integrable :
∀ (d : ℕ),
  MeasureTheory.Integrable (fun ξ => ‖DPTheory.Paper11.finToVec ξ‖)
    (DPTheory.Paper11.stdGaussianVec d)
```

### `DPTheory.Paper11.stdGaussianVec_norm_le_sqrt_d` (`theorem`, L4155)

```lean
theorem DPTheory.Paper11.stdGaussianVec_norm_le_sqrt_d :
∀ (d : ℕ), ∫ (ξ : Fin d → ℝ), ‖DPTheory.Paper11.finToVec ξ‖ ∂DPTheory.Paper11.stdGaussianVec d ≤ √↑d
```

### `DPTheory.Paper11.affineGaussian_second_moment` (`theorem`, L4181)

```lean
theorem DPTheory.Paper11.affineGaussian_second_moment :
∀ {d : ℕ} (μ : Fin d → ℝ) (σ : ℝ) (a : DPTheory.Paper11.Vec d),
  have ν :=
    MeasureTheory.Measure.map (fun z i => μ i + σ * z i) (DPTheory.Paper11.stdGaussianVec d);
  MeasureTheory.Integrable (fun v => ‖DPTheory.Paper11.finToVec v‖ ^ 2) ν ∧
    MeasureTheory.Integrable
        (fun v => ‖a + (DPTheory.Paper11.finToVec v - DPTheory.Paper11.finToVec μ)‖ ^ 2) ν ∧
      ∫ (v : Fin d → ℝ), ‖a + (DPTheory.Paper11.finToVec v - DPTheory.Paper11.finToVec μ)‖ ^ 2 ∂ν =
        ‖a‖ ^ 2 + σ ^ 2 * ↑d
```

### `DPTheory.Paper11.spiderIterate_measurable` (`theorem`, L4297)

```lean
theorem DPTheory.Paper11.spiderIterate_measurable :
∀ {d t : ℕ} (η : ℝ), Measurable fun h i => -η * ∑ j, h j i
```

### `DPTheory.Paper11.spiderRoundSigma_measurable` (`theorem`, L4336)

```lean
theorem DPTheory.Paper11.spiderRoundSigma_measurable :
∀ {d : ℕ} (q : ℕ) (η σ₁ c₂ : ℝ) (t : ℕ), Measurable (DPTheory.Paper11.spiderRoundSigma q η σ₁ c₂ t)
```

### `DPTheory.Paper11.spiderRoundMean_measurable` (`theorem`, L4379)

```lean
theorem DPTheory.Paper11.spiderRoundMean_measurable :
∀ {d n : ℕ} {Z : Type u_1} {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β : ℝ},
  0 < n →
    DPTheory.Paper11.IndividualSmoothLip f g L β →
      ∀ (q : ℕ) (η : ℝ) (t : ℕ) (S : Fin n → Z),
        Measurable (DPTheory.Paper11.spiderRoundMean g q η t S)
```

### `DPTheory.Paper11.instIsMarkovKernelSpiderStep` (`theorem`, L4439)

```lean
theorem DPTheory.Paper11.instIsMarkovKernelSpiderStep :
∀ {d n : ℕ} {Z : Type u_1} {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β : ℝ} (hn : 0 < n)
  (hSL : DPTheory.Paper11.IndividualSmoothLip f g L β) (q : ℕ) (η σ₁ c₂ : ℝ) (t : ℕ)
  (S : Fin n → Z),
  ProbabilityTheory.IsMarkovKernel (DPTheory.Paper11.spiderStepKernel hn hSL q η σ₁ c₂ t S)
```

### `DPTheory.Paper11.instIsProbabilityMeasureSpiderTranscriptMech` (`theorem`, L4455)

```lean
theorem DPTheory.Paper11.instIsProbabilityMeasureSpiderTranscriptMech :
∀ {d n : ℕ} {Z : Type u_1} {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β : ℝ} (hn : 0 < n)
  (hSL : DPTheory.Paper11.IndividualSmoothLip f g L β) (K q : ℕ) (η σ₁ c₂ : ℝ) (S : Fin n → Z),
  MeasureTheory.IsProbabilityMeasure (DPTheory.Paper11.spiderTranscriptMech hn hSL K q η σ₁ c₂ S)
```

### `DPTheory.Paper11.spiderTranscriptMech_probZCDP` (`theorem`, L4462)

```lean
theorem DPTheory.Paper11.spiderTranscriptMech_probZCDP :
∀ {d n K q : ℕ} {Z : Type u_1} [inst : DecidableEq Z] {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β ρ' η : ℝ} (hn : 0 < n),
  0 < K →
    0 < q →
      0 < L →
        0 < β →
          0 < ρ' →
            ∀ (hSL : DPTheory.Paper11.IndividualSmoothLip f g L β),
              have σ₁ := √(DPTheory.Paper11.spiderSigma1Sq K L ρ' n);
              have c₂ := √(DPTheory.Paper11.spiderC2Sq K q β ρ' n);
              DPTheory.ProbZCDP (DPTheory.Paper11.spiderTranscriptMech hn hSL K q η σ₁ c₂)
                DPTheory.HammingAdj ρ'
```

### `DPTheory.Paper11.spiderTranscriptMech_probApproxDP` (`theorem`, L4673)

```lean
theorem DPTheory.Paper11.spiderTranscriptMech_probApproxDP :
∀ {d n K q : ℕ} {Z : Type u_1} [inst : DecidableEq Z] {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β ρ' ε δ η : ℝ} (hn : 0 < n),
  0 < K →
    0 < q →
      0 < L →
        0 < β →
          0 < ρ' →
            0 < ε →
              ε ≤ 1 →
                0 < δ →
                  δ < 1 / 2 →
                    ρ' ≤ DPTheory.Paper11.spiderRho ε δ →
                      ∀ (hSL : DPTheory.Paper11.IndividualSmoothLip f g L β),
                        have σ₁ := √(DPTheory.Paper11.spiderSigma1Sq K L ρ' n);
                        have c₂ := √(DPTheory.Paper11.spiderC2Sq K q β ρ' n);
                        DPTheory.ProbApproxDP
                          (DPTheory.Paper11.spiderTranscriptMech hn hSL K q η σ₁ c₂)
                          DPTheory.HammingAdj ε δ
```

### `DPTheory.Paper11.spider_iteration_bound` (`theorem`, L4687)

```lean
theorem DPTheory.Paper11.spider_iteration_bound :
∀ {d n : ℕ} {m u ρ' ε δ : ℝ},
  0 < d →
    0 < n →
      0 < m →
        0 < u →
          u < 1 →
            m * u ^ 2 < 1 →
              0 < ρ' →
                u = DPTheory.Paper11.spiderX d n / √ρ' →
                  0 < ε →
                    ε ≤ 1 →
                      0 < δ →
                        δ < 1 / 2 →
                          ρ' ≤ DPTheory.Paper11.spiderRho ε δ →
                            have K := DPTheory.Paper11.spiderK m u;
                            have q := DPTheory.Paper11.spiderQ u K;
                            0 < K ∧
                              0 < q ∧
                                ↑K < 2 / u ^ 2 ∧
                                  ↑(K * q) < 4 / u ^ 2 ∧
                                    4 / u ^ 2 = 4 * ρ' * ↑n ^ 2 / ↑d ∧
                                      4 * ρ' * ↑n ^ 2 / ↑d ≤
                                          ε ^ 2 * ↑n ^ 2 / (2 * ↑d * Real.log (2 / δ)) ∧
                                        ε ^ 2 * ↑n ^ 2 / (2 * ↑d * Real.log (2 / δ)) ≤
                                          ↑n ^ 2 / (2 * ↑d)
```

### `DPTheory.Paper11.spider_smoothness_step_identity` (`theorem`, L4790)

```lean
theorem DPTheory.Paper11.spider_smoothness_step_identity :
∀ {d : ℕ} {η : ℝ},
  0 < η →
    ∀ (g v : DPTheory.Paper11.Vec d),
      inner ℝ g (-(η • v)) = -(η / 2) * ‖g‖ ^ 2 - 1 / (2 * η) * ‖-(η • v)‖ ^ 2 + η / 2 * ‖v - g‖ ^ 2
```

### `DPTheory.Paper11.spider_step_coeff_nonpos` (`theorem`, L4804)

```lean
theorem DPTheory.Paper11.spider_step_coeff_nonpos :
∀ {K q : ℕ} {β u : ℝ},
  0 < K →
    0 < q →
      0 < β →
        0 < u →
          1 / (u * √↑K) ≤ ↑q →
            have η := DPTheory.Paper11.spiderEta β q u K;
            0 < η ∧
              η ≤ 1 / (4 * β) ∧
                2 * η * ↑K * (↑q - 1) ^ 2 * β ^ 2 * u ^ 2 + β / 2 + 1 / (4 * η) - 1 / (2 * η) ≤ 0
```

### `DPTheory.Paper11.spider_error_sum_bound` (`theorem`, L4847)

```lean
theorem DPTheory.Paper11.spider_error_sum_bound :
∀ {K q : ℕ} {L β u : ℝ},
  0 < q →
    ∀ (E_err E_step : ℕ → ℝ),
      (∀ (t : ℕ), 0 ≤ E_step t) →
        (∀ (k s : ℕ),
            k < K →
              s < q →
                E_err (k * q + s) ≤
                  4 * ↑K * L ^ 2 * u ^ 2 +
                    4 * ↑K * (↑q - 1) * β ^ 2 * u ^ 2 * ∑ j ∈ Finset.range s, E_step (k * q + j)) →
          ∑ t ∈ Finset.range (K * q), E_err t ≤
            4 * ↑K * ↑(K * q) * L ^ 2 * u ^ 2 +
              4 * ↑K * (↑q - 1) ^ 2 * β ^ 2 * u ^ 2 * ∑ t ∈ Finset.range (K * q), E_step t
```

### `DPTheory.Paper11.spider_master_empirical_bound` (`theorem`, L4934)

```lean
theorem DPTheory.Paper11.spider_master_empirical_bound :
∀ {K q : ℕ} {L β Δ u E_gradSq E_Y2 : ℝ},
  0 < L →
    0 < β →
      0 < Δ →
        0 < u →
          K = DPTheory.Paper11.spiderK (DPTheory.Paper11.spiderM L β Δ) u →
            q = DPTheory.Paper11.spiderQ u K →
              0 ≤ E_Y2 →
                0 ≤ E_gradSq →
                  ∀ (E_step_sum : ℝ),
                    0 ≤ E_step_sum →
                      (have η := DPTheory.Paper11.spiderEta β q u K;
                        have T := ↑(K * q);
                        η / 2 * T * E_gradSq ≤
                          Δ + 2 * η * ↑K * T * L ^ 2 * u ^ 2 + η * T * E_Y2 +
                            (2 * η * ↑K * (↑q - 1) ^ 2 * β ^ 2 * u ^ 2 + β / 2 + 1 / (4 * η) -
                                1 / (2 * η)) *
                              E_step_sum) →
                        have m := DPTheory.Paper11.spiderM L β Δ;
                        E_gradSq ≤ 8 * L ^ 2 * (m * u / √↑K) + 4 * ↑K * L ^ 2 * u ^ 2 + 2 * E_Y2 ∧
                          √E_gradSq ≤
                            4 * L * m ^ (1 / 3) * u ^ (2 / 3) + 2 * √3 * L * u + √(2 * E_Y2)
```

### `DPTheory.Paper11.spider_pop_tradeoff_rhoprime` (`theorem`, L5081)

```lean
theorem DPTheory.Paper11.spider_pop_tradeoff_rhoprime :
∀ {n : ℕ} {L m ρ' u E_emp E_gen E_Y2 E_pop : ℝ},
  0 < n →
    0 < L →
      0 < m →
        0 ≤ ρ' →
          0 < u →
            E_pop ≤ E_emp + E_gen →
              E_gen ≤ L / √↑n + √2 * L * √ρ' ∧
                    E_Y2 ≤ 8 * L ^ 2 / 3 * (ρ' + Real.log 2 / ↑n) ∧
                      E_emp ≤ 4 * L * m ^ (1 / 3) * u ^ (2 / 3) + 2 * √3 * L * u + √(2 * E_Y2) ∨
                  (1 ≤ u ∨ 1 ≤ m * u ^ 2) ∧ E_pop ≤ L →
                E_pop ≤ 3 * L / √↑n + 4 * L * √ρ' + 4 * L * m ^ (1 / 3) * u ^ (2 / 3) + 4 * L * u
```

### `DPTheory.Paper11.theorem1_throttled_explicit_rho` (`theorem`, L5160)

```lean
theorem DPTheory.Paper11.theorem1_throttled_explicit_rho :
∀ {n : ℕ} {L m x ρ E_pop : ℝ},
  0 < n →
    0 < L →
      0 < m →
        0 < x →
          0 < ρ →
            (have sqrtRho' := min (√ρ) (max (m ^ (1 / 5) * x ^ (2 / 5)) (x ^ (1 / 2)));
              have u := x / sqrtRho';
              E_pop ≤
                3 * L / √↑n + 4 * L * sqrtRho' + 4 * L * m ^ (1 / 3) * u ^ (2 / 3) + 4 * L * u) →
              E_pop ≤
                3 * L / √↑n + 12 * L * m ^ (1 / 5) * x ^ (2 / 5) + 12 * L * x ^ (1 / 2) +
                    4 * L * m ^ (1 / 3) * (x / √ρ) ^ (2 / 3) +
                  4 * L * (x / √ρ)
```

### `DPTheory.Paper11.theorem1_throttled_explicit_eps_delta` (`theorem`, L5253)

```lean
theorem DPTheory.Paper11.theorem1_throttled_explicit_eps_delta :
∀ {d n : ℕ} {L β Δ ε δ E_pop : ℝ},
  0 < d →
    0 < n →
      0 < L →
        0 < β →
          0 < Δ →
            0 < ε →
              ε ≤ 1 →
                0 < δ →
                  δ < 1 / 2 →
                    (have m := DPTheory.Paper11.spiderM L β Δ;
                      have x := DPTheory.Paper11.spiderX d n;
                      have ρ := DPTheory.Paper11.spiderRho ε δ;
                      E_pop ≤
                        3 * L / √↑n + 12 * L * m ^ (1 / 5) * x ^ (2 / 5) + 12 * L * x ^ (1 / 2) +
                            4 * L * m ^ (1 / 3) * (x / √ρ) ^ (2 / 3) +
                          4 * L * (x / √ρ)) →
                      E_pop ≤
                        3 * L / √↑n + 12 * (β * Δ) ^ (1 / 5) * L ^ (3 / 5) * (√↑d / ↑n) ^ (2 / 5) +
                              12 * L * (√↑d / ↑n) ^ (1 / 2) +
                            4 * 4 ^ (2 / 3) * (β * Δ * L) ^ (1 / 3) *
                              (√(↑d * Real.log (1 / δ)) / (ε * ↑n)) ^ (2 / 3) +
                          16 * L * (√(↑d * Real.log (1 / δ)) / (ε * ↑n))
```

### `DPTheory.Paper11.theorem1_floor_dominated` (`theorem`, L5338)

```lean
theorem DPTheory.Paper11.theorem1_floor_dominated :
∀ {L β Δ x : ℝ},
  0 < L →
    0 < β →
      0 < Δ →
        0 < x →
          x ^ (1 / 2) ≤ β * Δ / L ^ 2 →
            L * x ^ (1 / 2) ≤ (β * Δ) ^ (1 / 5) * L ^ (3 / 5) * x ^ (2 / 5)
```

### `DPTheory.Paper11.appendixA2_unfloored_throttle_blowup` (`theorem`, L5361)

```lean
theorem DPTheory.Paper11.appendixA2_unfloored_throttle_blowup :
∀ {n : ℕ},
  2 ≤ n →
    have x := √↑n / ↑n;
    have m := 1 / ↑n;
    have u_unfloored := x / (m ^ (1 / 5) * x ^ (2 / 5));
    have u_floored := x ^ (1 / 2);
    u_unfloored = ↑n ^ (-(1 / 10)) ∧ u_floored = ↑n ^ (-(1 / 4)) ∧ u_floored < u_unfloored
```

### `DPTheory.Paper11.appendixA3_quad_reg_geomean` (`theorem`, L5396)

```lean
theorem DPTheory.Paper11.appendixA3_quad_reg_geomean :
∀ {d n ε : ℝ},
  0 < d →
    0 < n →
      0 < ε →
        (d ^ (2 / 3) / (ε * n)) ^ (3 / 4) =
            (d / (ε * n)) ^ (1 / 4) * ((√d / (ε * n)) ^ (2 / 3)) ^ (3 / 4) ∧
          (d ^ (1 / 6) / √n) ^ (3 / 4) = √(d / n) ^ (1 / 4) * (n ^ (-(1 / 3))) ^ (3 / 4)
```

### `DPTheory.Paper11.appendixA3_quad_reg_min_over_D` (`theorem`, L5432)

```lean
theorem DPTheory.Paper11.appendixA3_quad_reg_min_over_D :
∀ {r₁ : ℝ},
  0 < r₁ →
    (∀ (D : ℝ), 0 < D → 4 * 2 ^ (1 / 4) / 3 ^ (3 / 4) * r₁ ^ (3 / 4) ≤ D ^ (1 / 3) * r₁ + 2 / D) ∧
      have Dstar := (6 / r₁) ^ (3 / 4);
      0 < Dstar ∧ Dstar ^ (1 / 3) * r₁ + 2 / Dstar = 4 * 2 ^ (1 / 4) / 3 ^ (3 / 4) * r₁ ^ (3 / 4)
```

### `DPTheory.Paper11.spiderPrefix_measurable` (`theorem`, L5526)

```lean
theorem DPTheory.Paper11.spiderPrefix_measurable :
∀ {β : Type u_1} [inst : MeasurableSpace β] {T t : ℕ} (ht : t ≤ T),
  Measurable (DPTheory.Paper11.spiderPrefix t ht)
```

### `DPTheory.Paper11.adaptivePi_map_prefix` (`theorem`, L5532)

```lean
theorem DPTheory.Paper11.adaptivePi_map_prefix :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β]
  (κ : (j : ℕ) → α → ProbabilityTheory.Kernel (Fin j → β) β)
  [∀ (j : ℕ) (x : α), ProbabilityTheory.IsMarkovKernel (κ j x)] (x : α) {T t : ℕ} (ht : t ≤ T),
  MeasureTheory.Measure.map (DPTheory.Paper11.spiderPrefix t ht) (DPTheory.adaptivePi κ T x) =
    DPTheory.adaptivePi κ t x
```

### `DPTheory.Paper11.spiderIterateAt_measurable` (`theorem`, L5577)

```lean
theorem DPTheory.Paper11.spiderIterateAt_measurable :
∀ {d T : ℕ} (η : ℝ) (t : ℕ) (ht : t ≤ T), Measurable (DPTheory.Paper11.spiderIterateAt η t ht)
```

### `DPTheory.Paper11.spiderErrorAt_measurable` (`theorem`, L5582)

```lean
theorem DPTheory.Paper11.spiderErrorAt_measurable :
∀ {d n T : ℕ} {Z : Type u_1} {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β : ℝ},
  0 < n →
    DPTheory.Paper11.IndividualSmoothLip f g L β →
      ∀ (η : ℝ) (S : Fin n → Z) (t : Fin T), Measurable (DPTheory.Paper11.spiderErrorAt g η S t)
```

### `DPTheory.Paper11.spiderIterateAt_succ_sub` (`theorem`, L5589)

```lean
theorem DPTheory.Paper11.spiderIterateAt_succ_sub :
∀ {d T : ℕ} (η : ℝ) (t : ℕ) (ht : t + 1 ≤ T) (h : Fin T → Fin d → ℝ),
  DPTheory.Paper11.spiderIterateAt η (t + 1) ht h - DPTheory.Paper11.spiderIterateAt η t ⋯ h =
    -(η • DPTheory.Paper11.finToVec (h ⟨t, ht⟩))
```

### `DPTheory.Paper11.spiderTranscriptMech_moments_rec` (`theorem`, L5601)

```lean
theorem DPTheory.Paper11.spiderTranscriptMech_moments_rec :
∀ {d n : ℕ} {Z : Type u_1} {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β : ℝ} (hn : 0 < n),
  0 ≤ L →
    ∀ (hSL : DPTheory.Paper11.IndividualSmoothLip f g L β) (q : ℕ) (η σ₁ c₂ : ℝ) (S : Fin n → Z)
      (T : ℕ),
      (∀ (t : Fin T),
          MeasureTheory.Integrable (fun h => ‖DPTheory.Paper11.finToVec (h t)‖ ^ 2)
            (DPTheory.adaptivePi (DPTheory.Paper11.spiderStepKernel hn hSL q η σ₁ c₂) T S)) ∧
        (∀ (t : Fin T),
            MeasureTheory.Integrable (fun h => ‖DPTheory.Paper11.spiderErrorAt g η S t h‖ ^ 2)
              (DPTheory.adaptivePi (DPTheory.Paper11.spiderStepKernel hn hSL q η σ₁ c₂) T S)) ∧
          (∀ (t : Fin T),
              ↑t % q = 0 →
                ∫ (h : Fin T → Fin d → ℝ),
                    ‖DPTheory.Paper11.spiderErrorAt g η S t h‖ ^
                      2 ∂DPTheory.adaptivePi (DPTheory.Paper11.spiderStepKernel hn hSL q η σ₁ c₂) T
                      S =
                  σ₁ ^ 2 * ↑d) ∧
            ∀ (t' : ℕ) (ht' : t' + 1 < T),
              (t' + 1) % q ≠ 0 →
                ∫ (h : Fin T → Fin d → ℝ),
                    ‖DPTheory.Paper11.spiderErrorAt g η S ⟨t' + 1, ht'⟩ h‖ ^
                      2 ∂DPTheory.adaptivePi (DPTheory.Paper11.spiderStepKernel hn hSL q η σ₁ c₂) T
                      S =
                  ∫ (h : Fin T → Fin d → ℝ),
                      ‖DPTheory.Paper11.spiderErrorAt g η S ⟨t', ⋯⟩ h‖ ^
                        2 ∂DPTheory.adaptivePi (DPTheory.Paper11.spiderStepKernel hn hSL q η σ₁ c₂)
                        T S +
                    c₂ ^ 2 * ↑d *
                      ∫ (h : Fin T → Fin d → ℝ),
                        ‖DPTheory.Paper11.spiderIterateAt η (t' + 1) ⋯ h -
                              DPTheory.Paper11.spiderIterateAt η t' ⋯ h‖ ^
                          2 ∂DPTheory.adaptivePi
                          (DPTheory.Paper11.spiderStepKernel hn hSL q η σ₁ c₂) T S
```

### `DPTheory.Paper11.spiderTranscriptMech_error_variance_closed` (`theorem`, L5910)

```lean
theorem DPTheory.Paper11.spiderTranscriptMech_error_variance_closed :
∀ {d n K q : ℕ} {Z : Type u_1} {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β : ℝ} (hn : 0 < n),
  0 ≤ L →
    ∀ (hSL : DPTheory.Paper11.IndividualSmoothLip f g L β) (η σ₁ c₂ : ℝ) (S : Fin n → Z) {k s : ℕ}
      (hk : k < K) (hs : s < q),
      have hidx := ⋯;
      ∫ (h : Fin (K * q) → Fin d → ℝ),
          ‖DPTheory.Paper11.spiderErrorAt g η S ⟨k * q + s, hidx⟩ h‖ ^
            2 ∂DPTheory.Paper11.spiderTranscriptMech hn hSL K q η σ₁ c₂ S =
        σ₁ ^ 2 * ↑d +
          c₂ ^ 2 * ↑d *
            ∑ j,
              ∫ (h : Fin (K * q) → Fin d → ℝ),
                ‖DPTheory.Paper11.spiderIterateAt η (k * q + ↑j + 1) ⋯ h -
                      DPTheory.Paper11.spiderIterateAt η (k * q + ↑j) ⋯ h‖ ^
                  2 ∂DPTheory.Paper11.spiderTranscriptMech hn hSL K q η σ₁ c₂ S
```

### `DPTheory.Paper11.instIsProbabilityMeasureSpiderUniformIdx` (`theorem`, L5956)

```lean
theorem DPTheory.Paper11.instIsProbabilityMeasureSpiderUniformIdx :
∀ (T : ℕ) (hT : 0 < T), MeasureTheory.IsProbabilityMeasure (DPTheory.Paper11.spiderUniformIdx T hT)
```

### `DPTheory.Paper11.spiderActiveOutput_map_measurable` (`theorem`, L5979)

```lean
theorem DPTheory.Paper11.spiderActiveOutput_map_measurable :
∀ {d T : ℕ} (η : ℝ), Measurable fun p => DPTheory.Paper11.spiderIterateAt η ↑p.2 ⋯ p.1
```

### `DPTheory.Paper11.instIsProbabilityMeasureSpiderActiveOutputMech` (`theorem`, L5983)

```lean
theorem DPTheory.Paper11.instIsProbabilityMeasureSpiderActiveOutputMech :
∀ {d n : ℕ} {Z : Type u_1} {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β : ℝ} (hn : 0 < n)
  (hSL : DPTheory.Paper11.IndividualSmoothLip f g L β) (K q : ℕ) (hK : 0 < K) (hq : 0 < q)
  (η σ₁ c₂ : ℝ) (S : Fin n → Z),
  MeasureTheory.IsProbabilityMeasure
    (DPTheory.Paper11.spiderActiveOutputMech hn hSL K q hK hq η σ₁ c₂ S)
```

### `DPTheory.Paper11.instIsProbabilityMeasureSpiderActiveEndpointMech` (`theorem`, L5992)

```lean
theorem DPTheory.Paper11.instIsProbabilityMeasureSpiderActiveEndpointMech :
∀ {d n : ℕ} {Z : Type u_1} {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β : ℝ} (hn : 0 < n)
  (hSL : DPTheory.Paper11.IndividualSmoothLip f g L β) (K q : ℕ) (η σ₁ c₂ : ℝ) (S : Fin n → Z),
  MeasureTheory.IsProbabilityMeasure
    (DPTheory.Paper11.spiderActiveEndpointMech hn hSL K q η σ₁ c₂ S)
```

### `DPTheory.Paper11.spiderActiveOutputMech_probZCDP` (`theorem`, L6048)

```lean
theorem DPTheory.Paper11.spiderActiveOutputMech_probZCDP :
∀ {d n K q : ℕ} {Z : Type u_1} [inst : DecidableEq Z] {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β ρ' η : ℝ} (hn : 0 < n) (hK : 0 < K)
  (hq : 0 < q),
  0 < L →
    0 < β →
      0 < ρ' →
        ∀ (hSL : DPTheory.Paper11.IndividualSmoothLip f g L β),
          have σ₁ := √(DPTheory.Paper11.spiderSigma1Sq K L ρ' n);
          have c₂ := √(DPTheory.Paper11.spiderC2Sq K q β ρ' n);
          DPTheory.ProbZCDP (DPTheory.Paper11.spiderActiveOutputMech hn hSL K q hK hq η σ₁ c₂)
            DPTheory.HammingAdj ρ'
```

### `DPTheory.Paper11.spiderOutputMech_probZCDP_and_probApproxDP` (`theorem`, L6072)

```lean
theorem DPTheory.Paper11.spiderOutputMech_probZCDP_and_probApproxDP :
∀ (throttled : Bool) {d n : ℕ} {Z : Type u_1} [inst : DecidableEq Z]
  {f : DPTheory.Paper11.Vec d → Z → ℝ} {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d}
  {L β Δ ε δ : ℝ},
  0 < d →
    ∀ (hn : 0 < n),
      0 < L →
        0 < β →
          0 < Δ →
            0 < ε →
              ε ≤ 1 →
                0 < δ →
                  δ < 1 / 2 →
                    ∀ (hSL : DPTheory.Paper11.IndividualSmoothLip f g L β),
                      have ρ' := DPTheory.Paper11.spiderSqrtRhoPrime throttled d n L β Δ ε δ ^ 2;
                      DPTheory.ProbZCDP (DPTheory.Paper11.spiderOutputMech throttled hn hSL)
                          DPTheory.HammingAdj ρ' ∧
                        DPTheory.ProbApproxDP (DPTheory.Paper11.spiderOutputMech throttled hn hSL)
                          DPTheory.HammingAdj ε δ
```

### `DPTheory.Paper11.spiderEndpointMech_probZCDP_and_probApproxDP` (`theorem`, L6112)

```lean
theorem DPTheory.Paper11.spiderEndpointMech_probZCDP_and_probApproxDP :
∀ (throttled : Bool) {d n : ℕ} {Z : Type u_1} [inst : DecidableEq Z]
  {f : DPTheory.Paper11.Vec d → Z → ℝ} {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d}
  {L β Δ ε δ : ℝ},
  0 < d →
    ∀ (hn : 0 < n),
      0 < L →
        0 < β →
          0 < Δ →
            0 < ε →
              ε ≤ 1 →
                0 < δ →
                  δ < 1 / 2 →
                    ∀ (hSL : DPTheory.Paper11.IndividualSmoothLip f g L β),
                      have ρ' := DPTheory.Paper11.spiderSqrtRhoPrime throttled d n L β Δ ε δ ^ 2;
                      DPTheory.ProbZCDP (DPTheory.Paper11.spiderEndpointMech throttled hn hSL)
                          DPTheory.HammingAdj ρ' ∧
                        DPTheory.ProbApproxDP (DPTheory.Paper11.spiderEndpointMech throttled hn hSL)
                          DPTheory.HammingAdj ε δ
```

### `DPTheory.Paper11.spiderActiveOutputMech_integral_eq` (`theorem`, L6166)

```lean
theorem DPTheory.Paper11.spiderActiveOutputMech_integral_eq :
∀ {d n K q : ℕ} {Z : Type u_1} {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β : ℝ} (hn : 0 < n)
  (hSL : DPTheory.Paper11.IndividualSmoothLip f g L β) (hK : 0 < K) (hq : 0 < q) (η σ₁ c₂ : ℝ)
  (S : Fin n → Z) {φ : DPTheory.Paper11.Vec d → ℝ},
  Measurable φ →
    (∀ (t : Fin (K * q)),
        MeasureTheory.Integrable (fun h => φ (DPTheory.Paper11.spiderIterateAt η ↑t ⋯ h))
          (DPTheory.Paper11.spiderTranscriptMech hn hSL K q η σ₁ c₂ S)) →
      MeasureTheory.Integrable φ
          (DPTheory.Paper11.spiderActiveOutputMech hn hSL K q hK hq η σ₁ c₂ S) ∧
        ∫ (w : DPTheory.Paper11.Vec d),
            φ w ∂DPTheory.Paper11.spiderActiveOutputMech hn hSL K q hK hq η σ₁ c₂ S =
          1 / ↑(K * q) *
            ∑ t,
              ∫ (h : Fin (K * q) → Fin d → ℝ),
                φ
                  (DPTheory.Paper11.spiderIterateAt η ↑t ⋯
                    h) ∂DPTheory.Paper11.spiderTranscriptMech hn hSL K q η σ₁ c₂ S
```

### `DPTheory.Paper11.spiderActiveOutputMech_empirical_utility` (`theorem`, L6208)

```lean
theorem DPTheory.Paper11.spiderActiveOutputMech_empirical_utility :
∀ {d n : ℕ} {Z : Type u_1} {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β Δ ρ' : ℝ} (hd : 0 < d)
  (hn : 0 < n),
  0 < L →
    0 < β →
      0 < Δ →
        ∀ (hρ' : 0 < ρ') (hSL : DPTheory.Paper11.IndividualSmoothLip f g L β)
          (F : DPTheory.Paper11.Vec d → ℝ),
          Measurable F →
            (∀ (w : DPTheory.Paper11.Vec d), F 0 - F w ≤ Δ) →
              (∀ (w : DPTheory.Paper11.Vec d), |F 0 - F w| ≤ L * ‖w‖) →
                ∀ (S : Fin n → Z),
                  let m := DPTheory.Paper11.spiderM L β Δ;
                  let u := DPTheory.Paper11.spiderX d n / √ρ';
                  let K := DPTheory.Paper11.spiderK m u;
                  let q := DPTheory.Paper11.spiderQ u K;
                  have hK := ⋯;
                  have hq := ⋯;
                  have η := DPTheory.Paper11.spiderEta β q u K;
                  have σ₁ := √(DPTheory.Paper11.spiderSigma1Sq K L ρ' n);
                  have c₂ := √(DPTheory.Paper11.spiderC2Sq K q β ρ' n);
                  have outLaw := DPTheory.Paper11.spiderActiveOutputMech hn hSL K q hK hq η σ₁ c₂ S;
                  have endLaw := DPTheory.Paper11.spiderActiveEndpointMech hn hSL K q η σ₁ c₂ S;
                  ∫ (w : DPTheory.Paper11.Vec d), ‖DPTheory.Paper11.empGrad g S w‖ ^ 2 ∂outLaw ≤
                      8 * L ^ 2 * (m * u / √↑K) + 4 * ↑K * L ^ 2 * u ^ 2 +
                        2 *
                          ∫ (w : DPTheory.Paper11.Vec d),
                            DPTheory.Paper11.normRiskDiff F (DPTheory.Paper11.empRisk f S) 0 w ^
                              2 ∂endLaw ∧
                    ∫ (w : DPTheory.Paper11.Vec d), ‖DPTheory.Paper11.empGrad g S w‖ ∂outLaw ≤
                      4 * L * m ^ (1 / 3) * u ^ (2 / 3) + 2 * √3 * L * u +
                        √(2 *
                            ∫ (w : DPTheory.Paper11.Vec d),
                              DPTheory.Paper11.normRiskDiff F (DPTheory.Paper11.empRisk f S) 0 w ^
                                2 ∂endLaw)
```

### `DPTheory.Paper11.spiderRoundMean_joint_measurable` (`theorem`, L6523)

```lean
theorem DPTheory.Paper11.spiderRoundMean_joint_measurable :
∀ {d n : ℕ} {Z : Type u_1} [inst : MeasurableSpace Z] {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β : ℝ},
  0 < n →
    DPTheory.Paper11.IndividualSmoothLip f g L β →
      (∀ (w : DPTheory.Paper11.Vec d), Measurable (g w)) →
        ∀ (q : ℕ) (η : ℝ) (t : ℕ),
          Measurable fun p => DPTheory.Paper11.spiderRoundMean g q η t p.1 p.2
```

### `DPTheory.Paper11.instIsMarkovKernelSpiderStepJoint` (`theorem`, L6575)

```lean
theorem DPTheory.Paper11.instIsMarkovKernelSpiderStepJoint :
∀ {d n : ℕ} {Z : Type u_1} [inst : MeasurableSpace Z] {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β : ℝ} (hn : 0 < n)
  (hSL : DPTheory.Paper11.IndividualSmoothLip f g L β)
  (hg_meas : ∀ (w : DPTheory.Paper11.Vec d), Measurable (g w)) (q : ℕ) (η σ₁ c₂ : ℝ) (t : ℕ),
  ProbabilityTheory.IsMarkovKernel
    (DPTheory.Paper11.spiderStepJointKernel hn hSL hg_meas q η σ₁ c₂ t)
```

### `DPTheory.Paper11.spiderSnoc_measurable` (`theorem`, L6599)

```lean
theorem DPTheory.Paper11.spiderSnoc_measurable :
∀ {d t : ℕ}, Measurable fun p => Fin.snoc p.1 p.2
```

### `DPTheory.Paper11.instIsMarkovKernelSpiderTranscriptAux` (`theorem`, L6613)

```lean
theorem DPTheory.Paper11.instIsMarkovKernelSpiderTranscriptAux :
∀ {d n : ℕ} {Z : Type u_1} [inst : MeasurableSpace Z] {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β : ℝ} (hn : 0 < n)
  (hSL : DPTheory.Paper11.IndividualSmoothLip f g L β)
  (hg_meas : ∀ (w : DPTheory.Paper11.Vec d), Measurable (g w)) (q : ℕ) (η σ₁ c₂ : ℝ) (t : ℕ),
  ProbabilityTheory.IsMarkovKernel
    (DPTheory.Paper11.spiderTranscriptKernelAux hn hSL hg_meas q η σ₁ c₂ t)
```

### `DPTheory.Paper11.spiderTranscriptKernelAux_apply` (`theorem`, L6627)

```lean
theorem DPTheory.Paper11.spiderTranscriptKernelAux_apply :
∀ {d n : ℕ} {Z : Type u_1} [inst : MeasurableSpace Z] {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β : ℝ} (hn : 0 < n)
  (hSL : DPTheory.Paper11.IndividualSmoothLip f g L β)
  (hg_meas : ∀ (w : DPTheory.Paper11.Vec d), Measurable (g w)) (q : ℕ) (η σ₁ c₂ : ℝ) (t : ℕ)
  (S : Fin n → Z),
  (DPTheory.Paper11.spiderTranscriptKernelAux hn hSL hg_meas q η σ₁ c₂ t) S =
    DPTheory.adaptivePi (DPTheory.Paper11.spiderStepKernel hn hSL q η σ₁ c₂) t S
```

### `DPTheory.Paper11.spiderOutputKernel_apply` (`theorem`, L6672)

```lean
theorem DPTheory.Paper11.spiderOutputKernel_apply :
∀ (throttled : Bool) {d n : ℕ} {Z : Type u_1} [inst : MeasurableSpace Z]
  {f : DPTheory.Paper11.Vec d → Z → ℝ} {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d}
  {L β Δ ε δ : ℝ} (hn : 0 < n) (hSL : DPTheory.Paper11.IndividualSmoothLip f g L β)
  (hg_meas : ∀ (w : DPTheory.Paper11.Vec d), Measurable (g w)) (S : Fin n → Z),
  (DPTheory.Paper11.spiderOutputKernel throttled hn hSL hg_meas) S =
    DPTheory.Paper11.spiderOutputMech throttled hn hSL S
```

### `DPTheory.Paper11.instIsMarkovKernelSpiderOutput` (`theorem`, L6686)

```lean
theorem DPTheory.Paper11.instIsMarkovKernelSpiderOutput :
∀ (throttled : Bool) {d n : ℕ} {Z : Type u_1} [inst : MeasurableSpace Z]
  {f : DPTheory.Paper11.Vec d → Z → ℝ} {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d}
  {L β Δ ε δ : ℝ} (hn : 0 < n) (hSL : DPTheory.Paper11.IndividualSmoothLip f g L β)
  (hg_meas : ∀ (w : DPTheory.Paper11.Vec d), Measurable (g w)),
  ProbabilityTheory.IsMarkovKernel (DPTheory.Paper11.spiderOutputKernel throttled hn hSL hg_meas)
```

### `DPTheory.Paper11.spiderEndpointKernel_apply` (`theorem`, L6720)

```lean
theorem DPTheory.Paper11.spiderEndpointKernel_apply :
∀ (throttled : Bool) {d n : ℕ} {Z : Type u_1} [inst : MeasurableSpace Z]
  {f : DPTheory.Paper11.Vec d → Z → ℝ} {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d}
  {L β Δ ε δ : ℝ} (hn : 0 < n) (hSL : DPTheory.Paper11.IndividualSmoothLip f g L β)
  (hg_meas : ∀ (w : DPTheory.Paper11.Vec d), Measurable (g w)) (S : Fin n → Z),
  (DPTheory.Paper11.spiderEndpointKernel throttled hn hSL hg_meas) S =
    DPTheory.Paper11.spiderEndpointMech throttled hn hSL S
```

### `DPTheory.Paper11.instIsMarkovKernelSpiderEndpoint` (`theorem`, L6742)

```lean
theorem DPTheory.Paper11.instIsMarkovKernelSpiderEndpoint :
∀ (throttled : Bool) {d n : ℕ} {Z : Type u_1} [inst : MeasurableSpace Z]
  {f : DPTheory.Paper11.Vec d → Z → ℝ} {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d}
  {L β Δ ε δ : ℝ} (hn : 0 < n) (hSL : DPTheory.Paper11.IndividualSmoothLip f g L β)
  (hg_meas : ∀ (w : DPTheory.Paper11.Vec d), Measurable (g w)),
  ProbabilityTheory.IsMarkovKernel (DPTheory.Paper11.spiderEndpointKernel throttled hn hSL hg_meas)
```

### `DPTheory.Paper11.theorem1_throttled_population_rate` (`theorem`, L6764)

```lean
theorem DPTheory.Paper11.theorem1_throttled_population_rate :
∀ {d n : ℕ} {Z : Type u_1} [inst : DecidableEq Z] [inst_1 : MeasurableSpace Z]
  [StandardBorelSpace Z] (P : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure P]
  {f : DPTheory.Paper11.Vec d → Z → ℝ} {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d}
  {L β Δ ε δ : ℝ},
  0 < d →
    ∀ (hn : 0 < n),
      0 < L →
        0 < β →
          0 < Δ →
            0 < ε →
              ε ≤ 1 →
                0 < δ →
                  δ < 1 / 2 →
                    ∀ (hSL : DPTheory.Paper11.IndividualSmoothLip f g L β),
                      (∀ (w : DPTheory.Paper11.Vec d), Measurable (f w)) →
                        MeasureTheory.Integrable (f 0) P →
                          (∀ (w : DPTheory.Paper11.Vec d), Measurable (g w)) →
                            (∀ (w : DPTheory.Paper11.Vec d),
                                DPTheory.Paper11.popRisk P f 0 - DPTheory.Paper11.popRisk P f w ≤
                                  Δ) →
                              DPTheory.ProbApproxDP (DPTheory.Paper11.spiderOutputMech true hn hSL)
                                  DPTheory.HammingAdj ε δ ∧
                                ∫ (S : Fin n → Z),
                                    ∫ (w : DPTheory.Paper11.Vec d),
                                      ‖DPTheory.Paper11.popGrad P g
                                          w‖ ∂DPTheory.Paper11.spiderOutputMech true hn hSL
                                        S ∂DPTheory.Paper11.sampleLaw n P ≤
                                  3 * L / √↑n +
                                          12 * (β * Δ) ^ (1 / 5) * L ^ (3 / 5) *
                                            (√↑d / ↑n) ^ (2 / 5) +
                                        12 * L * (√↑d / ↑n) ^ (1 / 2) +
                                      4 * 4 ^ (2 / 3) * (β * Δ * L) ^ (1 / 3) *
                                        (√(↑d * Real.log (1 / δ)) / (ε * ↑n)) ^ (2 / 3) +
                                    16 * L * (√(↑d * Real.log (1 / δ)) / (ε * ↑n))
```

### `DPTheory.Paper11.peeled_eta_c2_cancel` (`theorem`, L7075)

```lean
theorem DPTheory.Paper11.peeled_eta_c2_cancel :
∀ {d n K q : ℕ} {β ρ : ℝ},
  0 < d →
    0 < n →
      0 < K →
        0 < q →
          0 < β →
            0 < ρ →
              have u := DPTheory.Paper11.spiderX d n / √ρ;
              have η := DPTheory.Paper11.spiderEta β q u K;
              have c2sq := DPTheory.Paper11.spiderC2Sq K q β ρ n;
              η ^ 2 * c2sq * ↑d = (↑q - 1) / (4 * ↑q ^ 2) ∧ η ^ 2 * c2sq * ↑d < 1 / (4 * ↑q)
```

### `DPTheory.Paper11.peeled_velocity_second_moment_induction` (`theorem`, L7105)

```lean
theorem DPTheory.Paper11.peeled_velocity_second_moment_induction :
∀ {q : ℕ},
  0 < q →
    ∀ {B γ : ℝ},
      0 ≤ B →
        0 ≤ γ →
          γ ≤ 1 / (4 * ↑q) →
            ∀ (E_v : ℕ → ℝ),
              (∀ s < q, E_v s ≤ 2 * B + 2 * γ * ∑ j ∈ Finset.range s, E_v j) →
                ∀ s < q, E_v s ≤ 4 * B
```

### `DPTheory.Paper11.peeled_iterate_radius_bound` (`theorem`, L7141)

```lean
theorem DPTheory.Paper11.peeled_iterate_radius_bound :
∀ {d n K q : ℕ} {L β ρ : ℝ},
  0 < d →
    0 < n →
      0 < K →
        0 < q →
          0 < L →
            0 < β →
              0 < ρ →
                ρ < 1 →
                  ↑K < 2 / (DPTheory.Paper11.spiderX d n / √ρ) ^ 2 →
                    have u := DPTheory.Paper11.spiderX d n / √ρ;
                    have η := DPTheory.Paper11.spiderEta β q u K;
                    have σ₁sq := DPTheory.Paper11.spiderSigma1Sq K L ρ n;
                    have T := ↑(K * q);
                    have R₀ := 6 * η * T * L;
                    4 * (L ^ 2 + σ₁sq * ↑d) < 36 * L ^ 2 ∧
                      β * R₀ * √↑n / L < 3 * √2 / 2 * (ρ * ↑n ^ (5 / 2) / ↑d) ∧
                        β * R₀ * √↑n / L < 3 * ↑n ^ (5 / 2)
```

### `DPTheory.Paper11.peeled_net_entropy_bound` (`theorem`, L7235)

```lean
theorem DPTheory.Paper11.peeled_net_entropy_bound :
∀ {d : ℕ},
  0 < d → ∀ {y : ℝ}, 0 ≤ y → ↑d * Real.log (1 + 2 * y) + 1 ≤ 2 * ↑d * Real.log (Real.exp 1 + y)
```

### `DPTheory.Paper11.peeled_ZR_moments` (`theorem`, L7257)

```lean
theorem DPTheory.Paper11.peeled_ZR_moments :
∀ {d n : ℕ} {L y s₀ E_Z2 E_Z4 : ℝ},
  0 < d →
    0 < n →
      0 < L →
        0 ≤ y →
          0 ≤ s₀ →
            s₀ ≤ ↑d * Real.log (1 + 2 * y) →
              0 ≤ E_Z2 →
                0 ≤ E_Z4 →
                  √E_Z2 ≤ 3 * (L / √↑n) + √(2 * (L / √↑n) ^ 2 * (s₀ + 1)) →
                    E_Z4 ^ (1 / 4) ≤ 3 * (L / √↑n) + (8 * (L / √↑n) ^ 4 * (s₀ + 1) ^ 2) ^ (1 / 4) →
                      √E_Z2 ≤ 5 * √2 * L * √(↑d * Real.log (Real.exp 1 + y) / ↑n) ∧
                        √E_Z4 ≤ 50 * L ^ 2 * ↑d * Real.log (Real.exp 1 + y) / ↑n
```

### `DPTheory.Paper11.peeled_shell_log_bound` (`theorem`, L7347)

```lean
theorem DPTheory.Paper11.peeled_shell_log_bound :
∀ {n j : ℕ},
  0 < n →
    ∀ {y₀ : ℝ},
      0 ≤ y₀ →
        y₀ < 3 * ↑n ^ (5 / 2) →
          Real.log (Real.exp 1 + 2 ^ j * y₀) ≤ (↑j + 3) * Real.log (Real.exp 1 * ↑n)
```

### `DPTheory.Paper11.peeled_dyadic_series_bounds` (`theorem`, L7392)

```lean
theorem DPTheory.Paper11.peeled_dyadic_series_bounds :
∀ (N : ℕ),
  ∑ j ∈ Finset.range N, (↑j + 4) / 2 ^ j ≤ 10 ∧ ∑ j ∈ Finset.range N, √(↑j + 4) / 2 ^ j ≤ 10
```

### `DPTheory.Paper11.peeled_normRiskDiff_le_ballSup` (`theorem`, L7425)

```lean
theorem DPTheory.Paper11.peeled_normRiskDiff_le_ballSup :
∀ {d : ℕ} (F F_S : DPTheory.Paper11.Vec d → ℝ)
  (gradF gradFS : DPTheory.Paper11.Vec d → DPTheory.Paper11.Vec d) (w : DPTheory.Paper11.Vec d)
  {Z_R : ℝ},
  0 ≤ Z_R →
    F_S 0 - F_S w - (F 0 - F w) = ∫ (t : ℝ) in 0..1, inner ℝ (gradF (t • w) - gradFS (t • w)) w →
      IntervalIntegrable (fun t => inner ℝ (gradF (t • w) - gradFS (t • w)) w) MeasureTheory.volume
          0 1 →
        (∀ t ∈ Set.Icc 0 1, ‖gradF (t • w) - gradFS (t • w)‖ ≤ Z_R) →
          |DPTheory.Paper11.normRiskDiff F F_S 0 w| ≤ Z_R
```

### `DPTheory.Paper11.theorem2_peeled_full_budget` (`theorem`, L7453)

```lean
theorem DPTheory.Paper11.theorem2_peeled_full_budget :
∀ {d n : ℕ} {L β Δ ε δ C_g C_y E_emp E_gen E_Y2 E_pop : ℝ},
  0 < d →
    0 < n →
      0 < L →
        0 < β →
          0 < Δ →
            0 < ε →
              ε ≤ 1 →
                0 < δ →
                  δ < 1 / 2 →
                    0 ≤ C_g →
                      0 ≤ C_y →
                        0 ≤ E_Y2 →
                          E_pop ≤ E_emp + E_gen →
                            E_gen ≤ C_g * L * √(↑d * Real.log (Real.exp 1 * ↑n) / ↑n) →
                              E_Y2 ≤ C_y * L ^ 2 * ↑d * Real.log (Real.exp 1 * ↑n) / ↑n →
                                (have m := DPTheory.Paper11.spiderM L β Δ;
                                  have u :=
                                    DPTheory.Paper11.spiderX d n /
                                      √(DPTheory.Paper11.spiderRho ε δ);
                                  E_emp ≤
                                    4 * L * m ^ (1 / 3) * u ^ (2 / 3) + 2 * √3 * L * u +
                                      √(2 * E_Y2)) →
                                  E_pop ≤
                                    (C_g + √(2 * C_y)) * L *
                                          √(↑d * Real.log (Real.exp 1 * ↑n) / ↑n) +
                                        4 * 4 ^ (2 / 3) * (β * Δ * L) ^ (1 / 3) *
                                          (√(↑d * Real.log (1 / δ)) / (ε * ↑n)) ^ (2 / 3) +
                                      8 * √3 * L * (√(↑d * Real.log (1 / δ)) / (ε * ↑n))
```

### `DPTheory.Paper11.corollary1_unified_regime_dominance` (`theorem`, L7529)

```lean
theorem DPTheory.Paper11.corollary1_unified_regime_dominance :
∀ {a b : ℝ},
  a / 2 + b < 1 →
    (a < 1 / 3 → (a - 1) / 2 < -(1 / 3) ∧ 2 / 3 * (a / 2 + b - 1) < 1 / 2 * (a / 2 + b - 1)) ∧
      (1 / 3 ≤ a →
          (2 - a) / 10 < b →
            (a - 2) / 5 < 1 / 2 * (a / 2 + b - 1) ∧
              2 / 3 * (a / 2 + b - 1) < 1 / 2 * (a / 2 + b - 1)) ∧
        (a ≤ 1 / 3 → (a - 1) / 2 ≤ (a - 2) / 5) ∧ (1 / 3 ≤ a → -(1 / 3) ≤ (a - 2) / 5)
```

### `DPTheory.Paper11.corollary1_public_selector` (`theorem`, L7558)

```lean
theorem DPTheory.Paper11.corollary1_public_selector :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {Adj : α → α → Prop} {ε δ : ℝ}
  (M₁ M₂ M₃ : α → MeasureTheory.Measure β),
  DPTheory.ProbApproxDP M₁ Adj ε δ →
    DPTheory.ProbApproxDP M₂ Adj ε δ →
      DPTheory.ProbApproxDP M₃ Adj ε δ →
        ∀ (risk : (α → MeasureTheory.Measure β) → ℝ) (B₁ B₂ B₃ : ℝ),
          risk M₁ ≤ B₁ →
            risk M₂ ≤ B₂ →
              risk M₃ ≤ B₃ →
                DPTheory.ProbApproxDP (DPTheory.Paper11.unifiedPublicSelector M₁ M₂ M₃ B₁ B₂ B₃) Adj
                    ε δ ∧
                  risk (DPTheory.Paper11.unifiedPublicSelector M₁ M₂ M₃ B₁ B₂ B₃) ≤
                    min B₁ (min B₂ B₃)
```

### `DPTheory.Paper11.spiderTranscriptMech_iterate_second_moment` (`theorem`, L7578)

```lean
theorem DPTheory.Paper11.spiderTranscriptMech_iterate_second_moment :
∀ {d n K q : ℕ} {Z : Type u_1} {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β ρ : ℝ},
  0 < d →
    ∀ (hn : 0 < n) (hK : 0 < K) (hq : 0 < q),
      0 < L →
        0 < β →
          0 < ρ →
            ↑K < 2 / (DPTheory.Paper11.spiderX d n / √ρ) ^ 2 →
              ∀ (hSL : DPTheory.Paper11.IndividualSmoothLip f g L β) (S : Fin n → Z),
                have u := DPTheory.Paper11.spiderX d n / √ρ;
                have η := DPTheory.Paper11.spiderEta β q u K;
                have σ₁ := √(DPTheory.Paper11.spiderSigma1Sq K L ρ n);
                have c₂ := √(DPTheory.Paper11.spiderC2Sq K q β ρ n);
                have R₀ := 6 * η * ↑(K * q) * L;
                (∀ (t : Fin (K * q)),
                    ∫ (h : Fin (K * q) → Fin d → ℝ),
                        ‖DPTheory.Paper11.finToVec (h t)‖ ^
                          2 ∂DPTheory.Paper11.spiderTranscriptMech hn hSL K q η σ₁ c₂ S ≤
                      36 * L ^ 2) ∧
                  (∀ (t : ℕ) (ht : t ≤ K * q),
                      MeasureTheory.Integrable
                          (fun h => ‖DPTheory.Paper11.spiderIterateAt η t ht h‖ ^ 2)
                          (DPTheory.Paper11.spiderTranscriptMech hn hSL K q η σ₁ c₂ S) ∧
                        ∫ (h : Fin (K * q) → Fin d → ℝ),
                            ‖DPTheory.Paper11.spiderIterateAt η t ht h‖ ^
                              2 ∂DPTheory.Paper11.spiderTranscriptMech hn hSL K q η σ₁ c₂ S ≤
                          R₀ ^ 2) ∧
                    ∫ (w : DPTheory.Paper11.Vec d),
                          ‖w‖ ^ 2 ∂DPTheory.Paper11.spiderActiveEndpointMech hn hSL K q η σ₁ c₂ S ≤
                        R₀ ^ 2 ∧
                      ∫ (w : DPTheory.Paper11.Vec d),
                          ‖w‖ ^
                            2 ∂DPTheory.Paper11.spiderActiveOutputMech hn hSL K q hK hq η σ₁ c₂ S ≤
                        R₀ ^ 2
```

### `DPTheory.Paper11.ballGradSup_bddAbove` (`theorem`, L7800)

```lean
theorem DPTheory.Paper11.ballGradSup_bddAbove :
∀ {d n : ℕ} {Z : Type u_1} {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β : ℝ},
  0 ≤ L →
    0 < n →
      DPTheory.Paper11.IndividualSmoothLip f g L β →
        ∀ (gradF : DPTheory.Paper11.Vec d → DPTheory.Paper11.Vec d),
          (∀ (w : DPTheory.Paper11.Vec d), ‖gradF w‖ ≤ L) →
            ∀ (S : Fin n → Z) (R : ℝ),
              BddAbove {r | ∃ w, ‖w‖ ≤ R ∧ r = ‖gradF w - DPTheory.Paper11.empGrad g S w‖}
```

### `DPTheory.Paper11.norm_grad_sub_le_ballGradSup` (`theorem`, L7809)

```lean
theorem DPTheory.Paper11.norm_grad_sub_le_ballGradSup :
∀ {d n : ℕ} {Z : Type u_1} {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β : ℝ},
  0 ≤ L →
    0 < n →
      DPTheory.Paper11.IndividualSmoothLip f g L β →
        ∀ (gradF : DPTheory.Paper11.Vec d → DPTheory.Paper11.Vec d),
          (∀ (w : DPTheory.Paper11.Vec d), ‖gradF w‖ ≤ L) →
            ∀ (S : Fin n → Z) {R : ℝ} {w : DPTheory.Paper11.Vec d},
              ‖w‖ ≤ R →
                ‖gradF w - DPTheory.Paper11.empGrad g S w‖ ≤
                  DPTheory.Paper11.ballGradSup gradF g S R
```

### `DPTheory.Paper11.ballGradSup_nonneg` (`theorem`, L7817)

```lean
theorem DPTheory.Paper11.ballGradSup_nonneg :
∀ {d n : ℕ} {Z : Type u_1} {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β : ℝ},
  0 ≤ L →
    0 < n →
      DPTheory.Paper11.IndividualSmoothLip f g L β →
        ∀ (gradF : DPTheory.Paper11.Vec d → DPTheory.Paper11.Vec d),
          (∀ (w : DPTheory.Paper11.Vec d), ‖gradF w‖ ≤ L) →
            ∀ (S : Fin n → Z) {R : ℝ}, 0 ≤ R → 0 ≤ DPTheory.Paper11.ballGradSup gradF g S R
```

### `DPTheory.Paper11.ballGradSup_le_net` (`theorem`, L7825)

```lean
theorem DPTheory.Paper11.ballGradSup_le_net :
∀ {d n : ℕ} {Z : Type u_1} {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β γ R : ℝ},
  0 ≤ L →
    0 ≤ β →
      0 ≤ γ →
        0 ≤ R →
          0 < n →
            DPTheory.Paper11.IndividualSmoothLip f g L β →
              ∀ (gradF : DPTheory.Paper11.Vec d → DPTheory.Paper11.Vec d),
                (∀ (w : DPTheory.Paper11.Vec d), ‖gradF w‖ ≤ L) →
                  (∀ (w w' : DPTheory.Paper11.Vec d), ‖gradF w - gradF w'‖ ≤ β * ‖w - w'‖) →
                    ∀ (S : Fin n → Z) (N : Finset (DPTheory.Paper11.Vec d)) (hN_ne : N.Nonempty),
                      (∀ (w : DPTheory.Paper11.Vec d), ‖w‖ ≤ R → ∃ w' ∈ N, ‖w - w'‖ ≤ γ) →
                        DPTheory.Paper11.ballGradSup gradF g S R ≤
                          2 * β * γ + L / √↑n +
                            N.sup' hN_ne fun w' =>
                              max 0 (‖gradF w' - DPTheory.Paper11.empGrad g S w'‖ - L / √↑n)
```

### `DPTheory.Paper11.exists_euclidean_net` (`theorem`, L7864)

```lean
theorem DPTheory.Paper11.exists_euclidean_net :
∀ {d : ℕ},
  0 < d →
    ∀ {R γ : ℝ},
      0 ≤ R →
        0 < γ →
          ∃ N,
            N.Nonempty ∧
              (∀ (w : DPTheory.Paper11.Vec d), ‖w‖ ≤ R → ∃ w' ∈ N, ‖w - w'‖ ≤ γ) ∧
                ↑N.card ≤ (1 + 2 * R / γ) ^ d
```

### `DPTheory.Paper11.max_subgaussian_moments_2_4` (`theorem`, L7981)

```lean
theorem DPTheory.Paper11.max_subgaussian_moments_2_4 :
∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure μ] {N : ℕ},
  1 ≤ N →
    ∀ {σ : ℝ},
      0 < σ →
        ∀ (M : Ω → ℝ),
          Measurable M →
            (∀ (ω : Ω), 0 ≤ M ω) →
              (∀ (t : ℝ),
                  0 < t → μ {ω | t ≤ M ω} ≤ ENNReal.ofReal (↑N * Real.exp (-t ^ 2 / (2 * σ ^ 2)))) →
                have s₀ := Real.log ↑N;
                MeasureTheory.Integrable (fun ω => M ω ^ 2) μ ∧
                  MeasureTheory.Integrable (fun ω => M ω ^ 4) μ ∧
                    ∫ (ω : Ω), M ω ^ 2 ∂μ ≤ 2 * σ ^ 2 * (s₀ + 1) ∧
                      ∫ (ω : Ω), M ω ^ 4 ∂μ ≤ 8 * σ ^ 4 * (s₀ + 1) ^ 2
```

### `DPTheory.Paper11.ballGradSup_measurable` (`theorem`, L8275)

```lean
theorem DPTheory.Paper11.ballGradSup_measurable :
∀ {d n : ℕ} {Z : Type u_1} [inst : MeasurableSpace Z] (P : MeasureTheory.Measure Z)
  [MeasureTheory.IsProbabilityMeasure P] {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β R : ℝ},
  0 ≤ L →
    0 < n →
      0 ≤ R →
        DPTheory.Paper11.IndividualSmoothLip f g L β →
          (∀ (w : DPTheory.Paper11.Vec d), Measurable (g w)) →
            (Measurable fun S =>
                DPTheory.Paper11.ballGradSup (DPTheory.Paper11.popGrad P g) g S R) ∧
              ∀ (S : Fin n → Z),
                DPTheory.Paper11.ballGradSup (DPTheory.Paper11.popGrad P g) g S R ≤ 2 * L
```

### `DPTheory.Paper11.ballGradSup_moments_uncond` (`theorem`, L8335)

```lean
theorem DPTheory.Paper11.ballGradSup_moments_uncond :
∀ {d n : ℕ} {Z : Type u_1} [inst : MeasurableSpace Z] (P : MeasureTheory.Measure Z)
  [MeasureTheory.IsProbabilityMeasure P] {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β R : ℝ},
  0 < d →
    0 < n →
      0 < L →
        0 < β →
          0 ≤ R →
            DPTheory.Paper11.IndividualSmoothLip f g L β →
              (∀ (w : DPTheory.Paper11.Vec d), Measurable (g w)) →
                have y := β * R * √↑n / L;
                have s₀ := ↑d * Real.log (1 + 2 * y);
                MeasureTheory.Integrable
                    (fun S => DPTheory.Paper11.ballGradSup (DPTheory.Paper11.popGrad P g) g S R)
                    (DPTheory.Paper11.sampleLaw n P) ∧
                  MeasureTheory.Integrable
                      (fun S =>
                        DPTheory.Paper11.ballGradSup (DPTheory.Paper11.popGrad P g) g S R ^ 2)
                      (DPTheory.Paper11.sampleLaw n P) ∧
                    MeasureTheory.Integrable
                        (fun S =>
                          DPTheory.Paper11.ballGradSup (DPTheory.Paper11.popGrad P g) g S R ^ 4)
                        (DPTheory.Paper11.sampleLaw n P) ∧
                      √(∫ (S : Fin n → Z),
                              DPTheory.Paper11.ballGradSup (DPTheory.Paper11.popGrad P g) g S R ^
                                2 ∂DPTheory.Paper11.sampleLaw n P) ≤
                          3 * (L / √↑n) + √(2 * (L / √↑n) ^ 2 * (s₀ + 1)) ∧
                        (∫ (S : Fin n → Z),
                              DPTheory.Paper11.ballGradSup (DPTheory.Paper11.popGrad P g) g S R ^
                                4 ∂DPTheory.Paper11.sampleLaw n P) ^
                            (1 / 4) ≤
                          3 * (L / √↑n) + (8 * (L / √↑n) ^ 4 * (s₀ + 1) ^ 2) ^ (1 / 4)
```

### `DPTheory.Paper11.segment_ftc_emp_pop` (`theorem`, L8698)

```lean
theorem DPTheory.Paper11.segment_ftc_emp_pop :
∀ {d n : ℕ} {Z : Type u_1} [inst : MeasurableSpace Z] (P : MeasureTheory.Measure Z)
  [MeasureTheory.IsProbabilityMeasure P] {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β : ℝ},
  0 < n →
    0 < L →
      DPTheory.Paper11.IndividualSmoothLip f g L β →
        (∀ (w : DPTheory.Paper11.Vec d), Measurable (f w)) →
          MeasureTheory.Integrable (f 0) P →
            (∀ (w : DPTheory.Paper11.Vec d), Measurable (g w)) →
              (∀ (w : DPTheory.Paper11.Vec d) (z : Z),
                  HasFDerivAt (fun y => f y z) ((innerSL ℝ) (g w z)) w) →
                ∀ (S : Fin n → Z) (w : DPTheory.Paper11.Vec d),
                  DPTheory.Paper11.empRisk f S 0 - DPTheory.Paper11.empRisk f S w -
                        (DPTheory.Paper11.popRisk P f 0 - DPTheory.Paper11.popRisk P f w) =
                      ∫ (t : ℝ) in 0..1,
                        inner ℝ
                          (DPTheory.Paper11.popGrad P g (t • w) -
                            DPTheory.Paper11.empGrad g S (t • w))
                          w ∧
                    IntervalIntegrable
                      (fun t =>
                        inner ℝ
                          (DPTheory.Paper11.popGrad P g (t • w) -
                            DPTheory.Paper11.empGrad g S (t • w))
                          w)
                      MeasureTheory.volume 0 1
```

### `DPTheory.Paper11.dyadicShell_measurable` (`theorem`, L8756)

```lean
theorem DPTheory.Paper11.dyadicShell_measurable :
∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] {d : ℕ} {W : Ω → DPTheory.Paper11.Vec d},
  Measurable W → ∀ (R₀ : ℝ) (j : ℕ), MeasurableSet (DPTheory.Paper11.dyadicShell W R₀ j)
```

### `DPTheory.Paper11.dyadicShell_pairwise_disjoint` (`theorem`, L8763)

```lean
theorem DPTheory.Paper11.dyadicShell_pairwise_disjoint :
∀ {Ω : Type u_1} {d : ℕ} (W : Ω → DPTheory.Paper11.Vec d) {R₀ : ℝ},
  0 < R₀ →
    Pairwise fun i j =>
      Disjoint (DPTheory.Paper11.dyadicShell W R₀ i) (DPTheory.Paper11.dyadicShell W R₀ j)
```

### `DPTheory.Paper11.dyadicShell_iUnion_eq_univ` (`theorem`, L8784)

```lean
theorem DPTheory.Paper11.dyadicShell_iUnion_eq_univ :
∀ {Ω : Type u_1} {d : ℕ} (W : Ω → DPTheory.Paper11.Vec d) {R₀ : ℝ},
  0 < R₀ → ⋃ j, DPTheory.Paper11.dyadicShell W R₀ j = Set.univ
```

### `DPTheory.Paper11.dyadicShell_markov_prob` (`theorem`, L8812)

```lean
theorem DPTheory.Paper11.dyadicShell_markov_prob :
∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] {d : ℕ} (μ : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure μ] {W : Ω → DPTheory.Paper11.Vec d},
  Measurable W →
    ∀ {R₀ : ℝ},
      0 < R₀ →
        MeasureTheory.Integrable (fun ω => ‖W ω‖ ^ 2) μ →
          ∫ (ω : Ω), ‖W ω‖ ^ 2 ∂μ ≤ R₀ ^ 2 →
            ∀ (j : ℕ), (μ (DPTheory.Paper11.dyadicShell W R₀ (j + 1))).toReal ≤ (1 / 4) ^ j
```

### `DPTheory.Paper11.peeled_dyadic_tsum_bounds` (`theorem`, L8843)

```lean
theorem DPTheory.Paper11.peeled_dyadic_tsum_bounds :
(Summable fun j => (↑j + 4) / 2 ^ j) ∧
  ∑' (j : ℕ), (↑j + 4) / 2 ^ j ≤ 10 ∧
    (Summable fun j => √(↑j + 4) / 2 ^ j) ∧ ∑' (j : ℕ), √(↑j + 4) / 2 ^ j ≤ 10
```

### `DPTheory.Paper11.setIntegral_le_sqrt_mul_sqrt_measure` (`theorem`, L8859)

```lean
theorem DPTheory.Paper11.setIntegral_le_sqrt_mul_sqrt_measure :
∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure μ] {A : Set Ω},
  MeasurableSet A →
    ∀ {f : Ω → ℝ},
      (∀ (ω : Ω), 0 ≤ f ω) →
        MeasureTheory.Integrable f μ →
          MeasureTheory.Integrable (fun ω => f ω ^ 2) μ →
            ∫ (ω : Ω) in A, f ω ∂μ ≤ √(∫ (ω : Ω), f ω ^ 2 ∂μ) * √(μ A).toReal
```

### `DPTheory.Paper11.peeled_shell_recombination` (`theorem`, L8921)

```lean
theorem DPTheory.Paper11.peeled_shell_recombination :
∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] {d n : ℕ} (μ : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure μ],
  0 < d →
    0 < n →
      ∀ {L R₀ : ℝ},
        0 < L →
          0 < R₀ →
            ∀ {W : Ω → DPTheory.Paper11.Vec d},
              Measurable W →
                MeasureTheory.Integrable (fun ω => ‖W ω‖ ^ 2) μ →
                  ∫ (ω : Ω), ‖W ω‖ ^ 2 ∂μ ≤ R₀ ^ 2 →
                    ∀ {X : Ω → ℝ},
                      Measurable X →
                        (∀ (ω : Ω), 0 ≤ X ω) →
                          MeasureTheory.Integrable X μ →
                            MeasureTheory.Integrable (fun ω => X ω ^ 2) μ →
                              ∀ (Z : ℕ → Ω → ℝ),
                                (∀ (j : ℕ) (ω : Ω), 0 ≤ Z j ω) →
                                  (∀ (j : ℕ), MeasureTheory.Integrable (Z j) μ) →
                                    (∀ (j : ℕ), MeasureTheory.Integrable (fun ω => Z j ω ^ 2) μ) →
                                      (∀ (j : ℕ), MeasureTheory.Integrable (fun ω => Z j ω ^ 4) μ) →
                                        (∀ (j : ℕ),
                                            ∀ ω ∈ DPTheory.Paper11.dyadicShell W R₀ j,
                                              X ω ≤ Z j ω) →
                                          (∀ (j : ℕ),
                                              √(∫ (ω : Ω), Z j ω ^ 2 ∂μ) ≤
                                                5 * √2 * L *
                                                  √(↑d * ((↑j + 3) * Real.log (Real.exp 1 * ↑n)) /
                                                      ↑n)) →
                                            (∀ (j : ℕ),
                                                √(∫ (ω : Ω), Z (j + 1) ω ^ 4 ∂μ) ≤
                                                  50 * L ^ 2 * ↑d *
                                                      ((↑j + 4) * Real.log (Real.exp 1 * ↑n)) /
                                                    ↑n) →
                                              ∫ (ω : Ω), X ω ∂μ ≤
                                                  5 * √2 * (√3 + 10) * L *
                                                    √(↑d * Real.log (Real.exp 1 * ↑n) / ↑n) ∧
                                                ∫ (ω : Ω), X ω ^ 2 ∂μ ≤
                                                  650 * L ^ 2 * ↑d * Real.log (Real.exp 1 * ↑n) / ↑n
```

### `DPTheory.Paper11.theorem2_peeled_full_budget_output` (`theorem`, L9132)

```lean
theorem DPTheory.Paper11.theorem2_peeled_full_budget_output :
∀ {d n : ℕ} {Z : Type u_1} [inst : DecidableEq Z] [inst_1 : MeasurableSpace Z]
  (P : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure P]
  {f : DPTheory.Paper11.Vec d → Z → ℝ} {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d}
  {L β Δ ε δ : ℝ},
  0 < d →
    ∀ (hn : 0 < n),
      0 < L →
        0 < β →
          0 < Δ →
            0 < ε →
              ε ≤ 1 →
                0 < δ →
                  δ < 1 / 2 →
                    ∀ (hSL : DPTheory.Paper11.IndividualSmoothLip f g L β),
                      (∀ (w : DPTheory.Paper11.Vec d), Measurable (f w)) →
                        MeasureTheory.Integrable (f 0) P →
                          (∀ (w : DPTheory.Paper11.Vec d), Measurable (g w)) →
                            (∀ (w : DPTheory.Paper11.Vec d) (z : Z),
                                HasFDerivAt (fun y => f y z) ((innerSL ℝ) (g w z)) w) →
                              (∀ (w : DPTheory.Paper11.Vec d),
                                  DPTheory.Paper11.popRisk P f 0 - DPTheory.Paper11.popRisk P f w ≤
                                    Δ) →
                                DPTheory.ProbApproxDP
                                    (DPTheory.Paper11.spiderOutputMech false hn hSL)
                                    DPTheory.HammingAdj ε δ ∧
                                  ∫ (S : Fin n → Z),
                                      ∫ (w : DPTheory.Paper11.Vec d),
                                        ‖DPTheory.Paper11.popGrad P g
                                            w‖ ∂DPTheory.Paper11.spiderOutputMech false hn hSL
                                          S ∂DPTheory.Paper11.sampleLaw n P ≤
                                    (5 * √2 * (√3 + 10) + √1300) * L *
                                          √(↑d * Real.log (Real.exp 1 * ↑n) / ↑n) +
                                        4 * 4 ^ (2 / 3) * (β * Δ * L) ^ (1 / 3) *
                                          (√(↑d * Real.log (1 / δ)) / (ε * ↑n)) ^ (2 / 3) +
                                      8 * √3 * L * (√(↑d * Real.log (1 / δ)) / (ε * ↑n))
```

### `DPTheory.Paper11.gradEvalCount_exact` (`theorem`, L9709)

```lean
theorem DPTheory.Paper11.gradEvalCount_exact :
∀ (n K q : ℕ), 0 < q → DPTheory.Paper11.gradEvalCount n K q = K * (n + (q - 1) * (n + n))
```

### `DPTheory.Paper11.countedSpiderMean_spec` (`theorem`, L9731)

```lean
theorem DPTheory.Paper11.countedSpiderMean_spec :
∀ {d n : ℕ} {Z : Type u_1} (g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d) (q : ℕ) (η : ℝ)
  (t : ℕ) (S : Fin n → Z) (h : Fin t → Fin d → ℝ),
  DPTheory.Paper11.countedSpiderMean g q η t S h =
    (DPTheory.Paper11.spiderRoundMean g q η t S h, DPTheory.Paper11.gradEvalRound n q t)
```

### `DPTheory.Paper11.gradEvalCount_sum` (`theorem`, L9742)

```lean
theorem DPTheory.Paper11.gradEvalCount_sum :
∀ (n K q : ℕ),
  ∑ t ∈ Finset.range (K * q), DPTheory.Paper11.gradEvalRound n q t =
    DPTheory.Paper11.gradEvalCount n K q
```

### `DPTheory.Paper11.gradEvalCount_transcript` (`theorem`, L9765)

```lean
theorem DPTheory.Paper11.gradEvalCount_transcript :
∀ {d n : ℕ} {Z : Type u_1} (g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d) (K q : ℕ)
  (η : ℝ) (S : Fin n → Z) (h : Fin (K * q) → Fin d → ℝ),
  ∑ t, (DPTheory.Paper11.countedSpiderMean g q η (↑t) S (DPTheory.Paper11.spiderPrefix ↑t ⋯ h)).2 =
    DPTheory.Paper11.gradEvalCount n K q
```

### `DPTheory.Paper11.spiderCountedOutput_spec` (`theorem`, L9801)

```lean
theorem DPTheory.Paper11.spiderCountedOutput_spec :
∀ (throttled : Bool) {d n : ℕ} {Z : Type u_1} {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β Δ ε δ : ℝ},
  0 < d →
    ∀ (hn : 0 < n),
      0 < ε →
        ε ≤ 1 →
          0 < δ →
            δ < 1 / 2 →
              ∀ (hSL : DPTheory.Paper11.IndividualSmoothLip f g L β),
                have run := DPTheory.Paper11.spiderCountedOutput throttled hn hSL;
                have m := DPTheory.Paper11.spiderM L β Δ;
                have sr := DPTheory.Paper11.spiderSqrtRhoPrime throttled d n L β Δ ε δ;
                have u := DPTheory.Paper11.spiderU (DPTheory.Paper11.spiderX d n) sr;
                have K := DPTheory.Paper11.spiderK m u;
                have q := DPTheory.Paper11.spiderQ u K;
                run.1 = DPTheory.Paper11.spiderOutputMech throttled hn hSL ∧
                  (run.2 =
                      if 1 ≤ u ∨ 1 ≤ m * u ^ 2 ∨ u ≤ 0 ∨ m ≤ 0 ∨ sr ≤ 0 then 0
                      else K * (n + (q - 1) * (n + n))) ∧
                    run.2 * d < n ^ 3
```

### `DPTheory.Paper11.theorem1_throttled_population_rate_counted` (`theorem`, L9863)

```lean
theorem DPTheory.Paper11.theorem1_throttled_population_rate_counted :
∀ {d n : ℕ} {Z : Type u_1} [inst : DecidableEq Z] [inst_1 : MeasurableSpace Z]
  [StandardBorelSpace Z] (P : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure P]
  {f : DPTheory.Paper11.Vec d → Z → ℝ} {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d}
  {L β Δ ε δ : ℝ},
  0 < d →
    ∀ (hn : 0 < n),
      0 < L →
        0 < β →
          0 < Δ →
            0 < ε →
              ε ≤ 1 →
                0 < δ →
                  δ < 1 / 2 →
                    ∀ (hSL : DPTheory.Paper11.IndividualSmoothLip f g L β),
                      (∀ (w : DPTheory.Paper11.Vec d), Measurable (f w)) →
                        MeasureTheory.Integrable (f 0) P →
                          (∀ (w : DPTheory.Paper11.Vec d), Measurable (g w)) →
                            (∀ (w : DPTheory.Paper11.Vec d),
                                DPTheory.Paper11.popRisk P f 0 - DPTheory.Paper11.popRisk P f w ≤
                                  Δ) →
                              have run := DPTheory.Paper11.spiderCountedOutput true hn hSL;
                              let m := DPTheory.Paper11.spiderM L β Δ;
                              let sr := DPTheory.Paper11.spiderSqrtRhoPrime true d n L β Δ ε δ;
                              let u := DPTheory.Paper11.spiderU (DPTheory.Paper11.spiderX d n) sr;
                              have K := DPTheory.Paper11.spiderK m u;
                              have q := DPTheory.Paper11.spiderQ u K;
                              run.1 = DPTheory.Paper11.spiderOutputMech true hn hSL ∧
                                (run.2 =
                                    if 1 ≤ u ∨ 1 ≤ m * u ^ 2 ∨ u ≤ 0 ∨ m ≤ 0 ∨ sr ≤ 0 then 0
                                    else K * (n + (q - 1) * (n + n))) ∧
                                  run.2 * d < n ^ 3 ∧
                                    DPTheory.ProbApproxDP run.1 DPTheory.HammingAdj ε δ ∧
                                      ∫ (S : Fin n → Z),
                                          ∫ (w : DPTheory.Paper11.Vec d),
                                            ‖DPTheory.Paper11.popGrad P g
                                                w‖ ∂run.1 S ∂DPTheory.Paper11.sampleLaw n P ≤
                                        3 * L / √↑n +
                                                12 * (β * Δ) ^ (1 / 5) * L ^ (3 / 5) *
                                                  (√↑d / ↑n) ^ (2 / 5) +
                                              12 * L * (√↑d / ↑n) ^ (1 / 2) +
                                            4 * 4 ^ (2 / 3) * (β * Δ * L) ^ (1 / 3) *
                                              (√(↑d * Real.log (1 / δ)) / (ε * ↑n)) ^ (2 / 3) +
                                          16 * L * (√(↑d * Real.log (1 / δ)) / (ε * ↑n))
```

### `DPTheory.Paper11.theorem2_peeled_full_budget_output_counted` (`theorem`, L9900)

```lean
theorem DPTheory.Paper11.theorem2_peeled_full_budget_output_counted :
∀ {d n : ℕ} {Z : Type u_1} [inst : DecidableEq Z] [inst_1 : MeasurableSpace Z]
  (P : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure P]
  {f : DPTheory.Paper11.Vec d → Z → ℝ} {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d}
  {L β Δ ε δ : ℝ},
  0 < d →
    ∀ (hn : 0 < n),
      0 < L →
        0 < β →
          0 < Δ →
            0 < ε →
              ε ≤ 1 →
                0 < δ →
                  δ < 1 / 2 →
                    ∀ (hSL : DPTheory.Paper11.IndividualSmoothLip f g L β),
                      (∀ (w : DPTheory.Paper11.Vec d), Measurable (f w)) →
                        MeasureTheory.Integrable (f 0) P →
                          (∀ (w : DPTheory.Paper11.Vec d), Measurable (g w)) →
                            (∀ (w : DPTheory.Paper11.Vec d) (z : Z),
                                HasFDerivAt (fun y => f y z) ((innerSL ℝ) (g w z)) w) →
                              (∀ (w : DPTheory.Paper11.Vec d),
                                  DPTheory.Paper11.popRisk P f 0 - DPTheory.Paper11.popRisk P f w ≤
                                    Δ) →
                                have run := DPTheory.Paper11.spiderCountedOutput false hn hSL;
                                let m := DPTheory.Paper11.spiderM L β Δ;
                                let sr := DPTheory.Paper11.spiderSqrtRhoPrime false d n L β Δ ε δ;
                                let u := DPTheory.Paper11.spiderU (DPTheory.Paper11.spiderX d n) sr;
                                have K := DPTheory.Paper11.spiderK m u;
                                have q := DPTheory.Paper11.spiderQ u K;
                                run.1 = DPTheory.Paper11.spiderOutputMech false hn hSL ∧
                                  (run.2 =
                                      if 1 ≤ u ∨ 1 ≤ m * u ^ 2 ∨ u ≤ 0 ∨ m ≤ 0 ∨ sr ≤ 0 then 0
                                      else K * (n + (q - 1) * (n + n))) ∧
                                    run.2 * d < n ^ 3 ∧
                                      DPTheory.ProbApproxDP run.1 DPTheory.HammingAdj ε δ ∧
                                        ∫ (S : Fin n → Z),
                                            ∫ (w : DPTheory.Paper11.Vec d),
                                              ‖DPTheory.Paper11.popGrad P g
                                                  w‖ ∂run.1 S ∂DPTheory.Paper11.sampleLaw n P ≤
                                          (5 * √2 * (√3 + 10) + √1300) * L *
                                                √(↑d * Real.log (Real.exp 1 * ↑n) / ↑n) +
                                              4 * 4 ^ (2 / 3) * (β * Δ * L) ^ (1 / 3) *
                                                (√(↑d * Real.log (1 / δ)) / (ε * ↑n)) ^ (2 / 3) +
                                            8 * √3 * L * (√(↑d * Real.log (1 / δ)) / (ε * ↑n))
```

### `DPTheory.Paper11.theorem3_quadratic_localization` (`theorem`, L9947)

```lean
theorem DPTheory.Paper11.theorem3_quadratic_localization :
∀ {d : ℕ} (F : DPTheory.Paper11.Vec d → ℝ) (gradF : DPTheory.Paper11.Vec d → DPTheory.Paper11.Vec d)
  {Δ R : ℝ},
  0 < Δ →
    0 < R →
      ∀ (wstar : DPTheory.Paper11.Vec d),
        F 0 - F wstar ≤ Δ →
          F wstar + 2 * Δ / R ^ 2 / 2 * ‖wstar‖ ^ 2 ≤ F 0 →
            gradF wstar + (2 * Δ / R ^ 2) • wstar = 0 → ‖wstar‖ ≤ R ∧ ‖gradF wstar‖ ≤ 2 * Δ / R
```

### `DPTheory.Paper11.gradNormExpMechPMF_probPureDP` (`theorem`, L9987)

```lean
theorem DPTheory.Paper11.gradNormExpMechPMF_probPureDP :
∀ {d n : ℕ} {Z : Type u_1} {Ω : Type u_2} [inst : DecidableEq Z] [inst_1 : Fintype Ω]
  [inst_2 : Nonempty Ω] [inst_3 : MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {f : DPTheory.Paper11.Vec d → Z → ℝ} {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d}
  {L β ε' : ℝ},
  0 < n →
    0 < L →
      0 ≤ ε' →
        DPTheory.Paper11.IndividualSmoothLip f g L β →
          ∀ (cand : Ω → DPTheory.Paper11.Vec d),
            DPTheory.ProbPureDP
              (fun S => (DPTheory.Paper11.gradNormExpMechPMF g cand L ε' S).toMeasure)
              DPTheory.HammingAdj ε'
```

### `DPTheory.Paper11.contExpPartition_pos_ne_top` (`theorem`, L10019)

```lean
theorem DPTheory.Paper11.contExpPartition_pos_ne_top :
∀ {d n : ℕ} {Z : Type u_1} (μ : MeasureTheory.Measure (DPTheory.Paper11.Vec d))
  [MeasureTheory.IsFiniteMeasure μ],
  0 < μ Set.univ →
    ∀ {f : DPTheory.Paper11.Vec d → Z → ℝ} {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d}
      {L β ε' : ℝ},
      0 < n →
        0 < L →
          0 ≤ ε' →
            DPTheory.Paper11.IndividualSmoothLip f g L β →
              ∀ (S : Fin n → Z),
                0 < DPTheory.Paper11.contExpPartition μ g L ε' S ∧
                  DPTheory.Paper11.contExpPartition μ g L ε' S ≠ ⊤
```

### `DPTheory.Paper11.contExpMechBall_probPureDP` (`theorem`, L10048)

```lean
theorem DPTheory.Paper11.contExpMechBall_probPureDP :
∀ {d n : ℕ} {Z : Type u_1} [inst : DecidableEq Z]
  (μ : MeasureTheory.Measure (DPTheory.Paper11.Vec d)) [MeasureTheory.IsFiniteMeasure μ],
  0 < μ Set.univ →
    ∀ {f : DPTheory.Paper11.Vec d → Z → ℝ} {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d}
      {L β ε' : ℝ},
      0 < n →
        0 < L →
          0 ≤ ε' →
            DPTheory.Paper11.IndividualSmoothLip f g L β →
              DPTheory.ProbPureDP (DPTheory.Paper11.contExpMechBall μ g L ε') DPTheory.HammingAdj ε'
```

### `DPTheory.Paper11.contExpMechBall_tail` (`theorem`, L10157)

```lean
theorem DPTheory.Paper11.contExpMechBall_tail :
∀ {d n : ℕ} {Z : Type u_1} (μ : MeasureTheory.Measure (DPTheory.Paper11.Vec d))
  [MeasureTheory.IsFiniteMeasure μ],
  0 < μ Set.univ →
    ∀ {f : DPTheory.Paper11.Vec d → Z → ℝ} {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d}
      {L β ε' R r G₀ t : ℝ},
      0 < n →
        0 < L →
          0 < ε' →
            0 < R →
              0 < r →
                0 ≤ t →
                  DPTheory.Paper11.IndividualSmoothLip f g L β →
                    ∀ (S : Fin n → Z) {B_good : Set (DPTheory.Paper11.Vec d)},
                      MeasurableSet B_good →
                        0 < μ B_good →
                          μ Set.univ ≤ ENNReal.ofReal (((R + r) / r) ^ d) * μ B_good →
                            (∀ w ∈ B_good, ‖DPTheory.Paper11.empGrad g S w‖ ≤ G₀) →
                              have thresh :=
                                G₀ + 4 * L / (ε' * ↑n) * (↑d * Real.log (1 + R / r) + t);
                              (DPTheory.Paper11.contExpMechBall μ g L ε' S)
                                  {w | thresh ≤ ‖DPTheory.Paper11.empGrad g S w‖} ≤
                                ENNReal.ofReal (Real.exp (-t))
```

### `DPTheory.Paper11.theorem3_upper_bounds_algebra` (`theorem`, L10249)

```lean
theorem DPTheory.Paper11.theorem3_upper_bounds_algebra :
∀ {d n : ℕ} {L β Δ ε : ℝ},
  0 < d →
    0 < n →
      0 < L →
        0 < β →
          0 < Δ →
            0 < ε →
              have ℓ₀ := Real.log (Real.exp 1 + β * Δ * ↑n / (L ^ 2 * ↑d));
              have ε' := min ε √(↑d * ℓ₀ / ↑n);
              have r := 4 * L * ↑d / (β * ε' * ↑n);
              have R := Δ * ε' * ↑n / (2 * L * ↑d);
              R / r = β * Δ * (ε' * ↑n) ^ 2 / (8 * L ^ 2 * ↑d ^ 2) ∧
                2 * Δ / R = 4 * L * ↑d / (ε' * ↑n) ∧
                  β * r = 4 * L * ↑d / (ε' * ↑n) ∧
                    2 * L / √↑n + L * ε' +
                        4 * L * ↑d / (ε' * ↑n) *
                          (Real.log (1 + β * Δ * (ε' * ↑n) ^ 2 / (8 * L ^ 2 * ↑d ^ 2)) + 3) ≤
                      23 * L * √(↑d * ℓ₀ / ↑n) +
                        4 * L * ↑d / (ε * ↑n) *
                          (Real.log (1 + β * Δ * (ε * ↑n) ^ 2 / (8 * L ^ 2 * ↑d ^ 2)) + 3)
```

### `DPTheory.Paper11.theorem3_erm_log_tightness` (`theorem`, L10360)

```lean
theorem DPTheory.Paper11.theorem3_erm_log_tightness :
∀ {A z : ℝ}, 1 ≤ A → 1 ≤ z → Real.log (Real.exp 1 + A * z ^ 2) ≤ 2 * Real.log (Real.exp 1 + A * z)
```

### `DPTheory.Paper11.huberFunnel_properties` (`theorem`, L10386)

```lean
theorem DPTheory.Paper11.huberFunnel_properties :
∀ {d : ℕ} {L' r₀ : ℝ},
  0 < L' →
    0 < r₀ →
      ∀ (c : DPTheory.Paper11.Vec d),
        (∀ (w : DPTheory.Paper11.Vec d), ‖DPTheory.Paper11.huberFunnelGrad L' r₀ c w‖ ≤ L') ∧
          (∀ (w w' : DPTheory.Paper11.Vec d),
              ‖DPTheory.Paper11.huberFunnelGrad L' r₀ c w -
                    DPTheory.Paper11.huberFunnelGrad L' r₀ c w'‖ ≤
                L' / r₀ * ‖w - w'‖) ∧
            DPTheory.Paper11.huberFunnel L' r₀ c 0 - DPTheory.Paper11.huberFunnel L' r₀ c c ≤
                L' * ‖c‖ ∧
              ∀ (w : DPTheory.Paper11.Vec d),
                r₀ ≤ ‖w - c‖ → L' / √2 ≤ ‖DPTheory.Paper11.huberFunnelGrad L' r₀ c w‖
```

### `DPTheory.Paper11.log_le_two_div_exp_sqrt` (`theorem`, L10472)

```lean
theorem DPTheory.Paper11.log_le_two_div_exp_sqrt :
∀ {t : ℝ}, 0 < t → Real.log t ≤ 2 / Real.exp 1 * √t
```

### `DPTheory.Paper11.theorem3_unified_packing_ineq` (`theorem`, L10480)

```lean
theorem DPTheory.Paper11.theorem3_unified_packing_ineq :
∀ {A z a : ℝ},
  1 ≤ A →
    0 < z →
      1 ≤ a →
        have p_a := min (1 / 8) (Real.log (4 + A * z) / (4 * a * z));
        0 < p_a ∧ p_a ≤ 1 / 8 ∧ 2 * a * p_a * z ≤ Real.log (A / (2 * p_a))
```

### `DPTheory.Paper11.theorem3_part3_erm_packing_lower_bound` (`theorem`, L10634)

```lean
theorem DPTheory.Paper11.theorem3_part3_erm_packing_lower_bound :
∀ {d n M : ℕ} {Z : Type u_1} [inst : DecidableEq Z],
  0 < d →
    16 ≤ n →
      0 < M →
        ∀ {L β Δ ε : ℝ},
          0 < L →
            0 < β →
              0 < Δ →
                0 < ε →
                  ε ≤ 1 →
                    ∀ {M_alg : (Fin n → Z) → MeasureTheory.Measure (DPTheory.Paper11.Vec d)},
                      DPTheory.ProbPureDP M_alg DPTheory.HammingAdj ε →
                        ∀ (S₀ : Fin n → Z) (S : Fin M → Fin n → Z)
                          (E : Fin M → Set (DPTheory.Paper11.Vec d)),
                          (∀ (j : Fin M), MeasurableSet (E j)) →
                            (Pairwise fun i j => Disjoint (E i) (E j)) →
                              (have L' := min L √(β * Δ);
                                have A := β * Δ / L' ^ 2;
                                have z := ε * ↑n / ↑d;
                                have p₁ := min (1 / 8) (Real.log (4 + A * z) / (4 * z));
                                have k := max 1 ⌊↑n * p₁⌋₊;
                                have p := ↑k / ↑n;
                                (A / (2 * p)) ^ d ≤ ↑M) →
                                (have L' := min L √(β * Δ);
                                  have A := β * Δ / L' ^ 2;
                                  have z := ε * ↑n / ↑d;
                                  have p₁ := min (1 / 8) (Real.log (4 + A * z) / (4 * z));
                                  have k := max 1 ⌊↑n * p₁⌋₊;
                                  ∀ (j : Fin M), DPTheory.HammingDist (S j) S₀ ≤ k) →
                                  have L' := min L √(β * Δ);
                                  have A := β * Δ / L' ^ 2;
                                  have z := ε * ↑n / ↑d;
                                  have p₁ := min (1 / 8) (Real.log (4 + A * z) / (4 * z));
                                  have k := max 1 ⌊↑n * p₁⌋₊;
                                  have p := ↑k / ↑n;
                                  p ≤ 1 / 8 ∧ p₁ / 2 ≤ p ∧ ∃ j, ((M_alg (S j)) (E j)).toReal ≤ 1 / 2
```

### `DPTheory.Paper11.theorem3_part3_erm_small_n_lower_bound` (`theorem`, L10810)

```lean
theorem DPTheory.Paper11.theorem3_part3_erm_small_n_lower_bound :
∀ {n : ℕ} {Z : Type u_1} [inst : DecidableEq Z] {ε : ℝ},
  ε ≤ 1 →
    ∀ {M_alg : (Fin n → Z) → MeasureTheory.Measure (DPTheory.Paper11.Vec 1)},
      DPTheory.ProbPureDP M_alg DPTheory.HammingAdj ε →
        ∀ {S₁ S₂ : Fin n → Z},
          DPTheory.HammingAdj S₁ S₂ →
            ∀ {E₁ E₂ : Set (DPTheory.Paper11.Vec 1)},
              MeasurableSet E₁ →
                MeasurableSet E₂ →
                  Disjoint E₁ E₂ → Real.exp (-1) ≤ ((M_alg S₁) E₁ᶜ).toReal + ((M_alg S₂) E₂ᶜ).toReal
```

### `DPTheory.Paper11.theorem3_part3_sco_packing_contradiction` (`theorem`, L10848)

```lean
theorem DPTheory.Paper11.theorem3_part3_sco_packing_contradiction :
∀ {d n M : ℕ},
  0 < d →
    0 < n →
      0 < M →
        ∀ {L β Δ ε : ℝ},
          0 < L →
            0 < β →
              0 < Δ →
                0 < ε →
                  ∀ (q : Fin M → ℝ),
                    ∑ j, q j ≤ 1 →
                      (have L' := min L √(β * Δ);
                        have A := β * Δ / L' ^ 2;
                        have z := ε * ↑n / ↑d;
                        have p₄ := min (1 / 8) (Real.log (4 + A * z) / (16 * z));
                        (A / (2 * p₄)) ^ d ≤ ↑M) →
                        have L' := min L √(β * Δ);
                        have A := β * Δ / L' ^ 2;
                        have z := ε * ↑n / ↑d;
                        have p₄ := min (1 / 8) (Real.log (4 + A * z) / (16 * z));
                        ∃ j, q j ≤ 1 / 2 * Real.exp (-4 * ε * p₄ * ↑n)
```

### `DPTheory.Paper11.theorem3_part3_huber_1d_separation` (`theorem`, L10927)

```lean
theorem DPTheory.Paper11.theorem3_part3_huber_1d_separation :
∀ {L' r₀ γ : ℝ},
  0 < L' →
    0 < r₀ →
      0 < γ →
        γ ≤ 1 / 2 →
          ∀ (w₁ : ℝ),
            have g_plus := (w₁ - r₀) / √((w₁ - r₀) ^ 2 + r₀ ^ 2);
            have g_minus := (w₁ + r₀) / √((w₁ + r₀) ^ 2 + r₀ ^ 2);
            have Fp' := L' / 4 * (g_plus + g_minus + γ * (g_plus - g_minus));
            have Fm' := L' / 4 * (g_plus + g_minus - γ * (g_plus - g_minus));
            L' * γ / (4 * √2) ≤ max |Fp'| |Fm'|
```

### `DPTheory.Paper11.theorem3_part3_statistical_le_cam` (`theorem`, L11050)

```lean
theorem DPTheory.Paper11.theorem3_part3_statistical_le_cam :
∀ {n : ℕ} (hn : 0 < n),
  let γ := 1 / (2 * √↑n);
  have hγ_lo := ⋯;
  have hγ_hi := ⋯;
  have P_plus := (DPTheory.Paper11.biasedBernPMF γ hγ_lo hγ_hi).toMeasure;
  have P_minus := (DPTheory.Paper11.biasedBernPMF (-γ) ⋯ ⋯).toMeasure;
  have Pn_plus := MeasureTheory.Measure.pi fun x => P_plus;
  have Pn_minus := MeasureTheory.Measure.pi fun x => P_minus;
  InformationTheory.klDiv Pn_plus Pn_minus ≤ ENNReal.ofReal (2 / 3) ∧
    ∀ {E : Set (Fin n → Bool)},
      MeasurableSet E → 1 - 1 / √3 ≤ (Pn_plus Eᶜ).toReal + (Pn_minus E).toReal
```

### `DPTheory.Paper11.corollary2_refutation_inequalities` (`theorem`, L11189)

```lean
theorem DPTheory.Paper11.corollary2_refutation_inequalities :
∀ {d n ε : ℝ},
  1 ≤ d →
    0 < n →
      0 < ε →
        (d < √(ε * n) →
            d / (ε * n) < (√d / (ε * n)) ^ (2 / 3) ∧
              (√d / (ε * n)) ^ (2 / 3) < (√d / (ε * n)) ^ (1 / 2)) ∧
          (ε < (n * d) ^ (-(1 / 4)) → √(d / n) < (√d / (ε * n)) ^ (2 / 3)) ∧
            (ε < d ^ (-(1 / 2)) → √(d / n) < (√d / (ε * n)) ^ (1 / 2))
```

### `DPTheory.Paper11.corollary2_combined_sco_refutation` (`theorem`, L11270)

```lean
theorem DPTheory.Paper11.corollary2_combined_sco_refutation :
∀ {d n ε : ℝ},
  1 ≤ d →
    0 < n →
      0 < ε →
        d < √(ε * n) →
          (ε < (n * d) ^ (-(1 / 4)) → max (√(d / n)) (d / (ε * n)) < (√d / (ε * n)) ^ (2 / 3)) ∧
            (ε < d ^ (-(1 / 2)) → max (√(d / n)) (d / (ε * n)) < (√d / (ε * n)) ^ (1 / 2))
```

### `DPTheory.Paper11.theorem3_quadratic_localization_exists` (`theorem`, L11288)

```lean
theorem DPTheory.Paper11.theorem3_quadratic_localization_exists :
∀ {d : ℕ} (F : DPTheory.Paper11.Vec d → ℝ) (gradF : DPTheory.Paper11.Vec d → DPTheory.Paper11.Vec d)
  {Δ R : ℝ},
  0 < Δ →
    0 < R →
      (∀ (w : DPTheory.Paper11.Vec d), HasFDerivAt F ((innerSL ℝ) (gradF w)) w) →
        (∀ (w : DPTheory.Paper11.Vec d), F 0 - F w ≤ Δ) →
          ∃ wstar, ‖wstar‖ ≤ R ∧ ‖gradF wstar‖ ≤ 2 * Δ / R
```

### `DPTheory.Paper11.closedBall_volume_ratio` (`theorem`, L11352)

```lean
theorem DPTheory.Paper11.closedBall_volume_ratio :
∀ {d : ℕ},
  0 < d →
    ∀ {R r : ℝ},
      0 < R →
        0 < r →
          ∀ {wstar : DPTheory.Paper11.Vec d},
            ‖wstar‖ ≤ R →
              have μ := MeasureTheory.volume.restrict (Metric.closedBall 0 (R + r));
              MeasureTheory.IsFiniteMeasure μ ∧
                0 < μ Set.univ ∧
                  0 < μ (Metric.closedBall wstar r) ∧
                    μ Set.univ ≤ ENNReal.ofReal (((R + r) / r) ^ d) * μ (Metric.closedBall wstar r)
```

### `DPTheory.Paper11.integral_le_of_exp_tail` (`theorem`, L11398)

```lean
theorem DPTheory.Paper11.integral_le_of_exp_tail :
∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] (ν : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure ν] {X : Ω → ℝ},
  Measurable X →
    (∀ (ω : Ω), 0 ≤ X ω) →
      MeasureTheory.Integrable X ν →
        ∀ {A B : ℝ},
          0 ≤ A →
            0 < B →
              (∀ (t : ℝ), 0 ≤ t → ν {ω | A + B * t ≤ X ω} ≤ ENNReal.ofReal (Real.exp (-t))) →
                ∫ (ω : Ω), X ω ∂ν ≤ A + B
```

### `DPTheory.Paper11.contExpMechBall_expected_grad_norm` (`theorem`, L11475)

```lean
theorem DPTheory.Paper11.contExpMechBall_expected_grad_norm :
∀ {d n : ℕ} {Z : Type u_1},
  0 < d →
    0 < n →
      ∀ {f : DPTheory.Paper11.Vec d → Z → ℝ}
        {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β ε' R r : ℝ},
        0 < L →
          0 < β →
            0 < ε' →
              0 < R →
                0 < r →
                  DPTheory.Paper11.IndividualSmoothLip f g L β →
                    ∀ (S : Fin n → Z) {wstar : DPTheory.Paper11.Vec d},
                      ‖wstar‖ ≤ R →
                        have μ := MeasureTheory.volume.restrict (Metric.closedBall 0 (R + r));
                        ∫ (w : DPTheory.Paper11.Vec d),
                            ‖DPTheory.Paper11.empGrad g S
                                w‖ ∂DPTheory.Paper11.contExpMechBall μ g L ε' S ≤
                          ‖DPTheory.Paper11.empGrad g S wstar‖ + β * r +
                            4 * L / (ε' * ↑n) * (↑d * Real.log (1 + R / r) + 1)
```

### `DPTheory.Paper11.theorem3_part1_erm_upper_bound` (`theorem`, L11537)

```lean
theorem DPTheory.Paper11.theorem3_part1_erm_upper_bound :
∀ {d n : ℕ} {Z : Type u_1} [inst : DecidableEq Z],
  0 < d →
    0 < n →
      ∀ {f : DPTheory.Paper11.Vec d → Z → ℝ}
        {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β Δ ε : ℝ},
        0 < L →
          0 < β →
            0 < Δ →
              0 < ε →
                DPTheory.Paper11.IndividualSmoothLip f g L β →
                  (∀ (z : Z) (w : DPTheory.Paper11.Vec d),
                      HasFDerivAt (fun y => f y z) ((innerSL ℝ) (g w z)) w) →
                    DPTheory.ProbPureDP (DPTheory.Paper11.alg2ERM g L β Δ ε) DPTheory.HammingAdj ε ∧
                      ∀ (S : Fin n → Z),
                        (∀ (w : DPTheory.Paper11.Vec d),
                            DPTheory.Paper11.empRisk f S 0 - DPTheory.Paper11.empRisk f S w ≤ Δ) →
                          ∫ (w : DPTheory.Paper11.Vec d),
                              ‖DPTheory.Paper11.empGrad g S
                                  w‖ ∂DPTheory.Paper11.alg2ERM g L β Δ ε S ≤
                            4 * L * ↑d / (ε * ↑n) *
                              (Real.log (1 + β * Δ * (ε * ↑n) ^ 2 / (8 * L ^ 2 * ↑d ^ 2)) + 3)
```

### `DPTheory.Paper11.contExpMechBallKernel_isMarkov` (`theorem`, L11635)

```lean
theorem DPTheory.Paper11.contExpMechBallKernel_isMarkov :
∀ {d n : ℕ} {Z : Type u_1} [DecidableEq Z] [inst : MeasurableSpace Z]
  (μ : MeasureTheory.Measure (DPTheory.Paper11.Vec d)) [inst_1 : MeasureTheory.IsFiniteMeasure μ]
  (hμ_pos : 0 < μ Set.univ) {f : DPTheory.Paper11.Vec d → Z → ℝ}
  {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β ε' : ℝ} (hn : 0 < n) (hL : 0 < L)
  (hε' : 0 ≤ ε') (hSL : DPTheory.Paper11.IndividualSmoothLip f g L β)
  (hg_meas : ∀ (w : DPTheory.Paper11.Vec d), Measurable (g w)),
  ProbabilityTheory.IsMarkovKernel
    (DPTheory.Paper11.contExpMechBallKernel μ hμ_pos hn hL hε' hSL hg_meas)
```

### `DPTheory.Paper11.theorem3_part2_sco_upper_bound` (`theorem`, L11643)

```lean
theorem DPTheory.Paper11.theorem3_part2_sco_upper_bound :
∀ {d n : ℕ} {Z : Type u_1} [inst : DecidableEq Z] [inst_1 : MeasurableSpace Z]
  [StandardBorelSpace Z] (P : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure P],
  0 < d →
    0 < n →
      ∀ {f : DPTheory.Paper11.Vec d → Z → ℝ}
        {g : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d} {L β Δ ε : ℝ},
        0 < L →
          0 < β →
            0 < Δ →
              0 < ε →
                DPTheory.Paper11.IndividualSmoothLip f g L β →
                  (∀ (w : DPTheory.Paper11.Vec d), Measurable (f w)) →
                    MeasureTheory.Integrable (f 0) P →
                      (∀ (w : DPTheory.Paper11.Vec d), Measurable (g w)) →
                        (∀ (w : DPTheory.Paper11.Vec d) (z : Z),
                            HasFDerivAt (fun y => f y z) ((innerSL ℝ) (g w z)) w) →
                          (∀ (w : DPTheory.Paper11.Vec d),
                              DPTheory.Paper11.popRisk P f 0 - DPTheory.Paper11.popRisk P f w ≤ Δ) →
                            have ℓ₀ := Real.log (Real.exp 1 + β * Δ * ↑n / (L ^ 2 * ↑d));
                            have ε' := min ε √(↑d * ℓ₀ / ↑n);
                            DPTheory.ProbPureDP (DPTheory.Paper11.alg2SCO g L β Δ ε)
                                DPTheory.HammingAdj ε' ∧
                              DPTheory.ProbPureDP (DPTheory.Paper11.alg2SCO g L β Δ ε)
                                  DPTheory.HammingAdj ε ∧
                                (∀ (S S' : Fin n → Z),
                                    DPTheory.HammingAdj S S' →
                                      InformationTheory.klDiv (DPTheory.Paper11.alg2SCO g L β Δ ε S)
                                          (DPTheory.Paper11.alg2SCO g L β Δ ε S') ≤
                                        ENNReal.ofReal (ε' ^ 2 / 2)) ∧
                                  ∫ (S : Fin n → Z),
                                      ∫ (w : DPTheory.Paper11.Vec d),
                                        ‖DPTheory.Paper11.popGrad P g
                                            w‖ ∂DPTheory.Paper11.alg2SCO g L β Δ ε
                                          S ∂DPTheory.Paper11.sampleLaw n P ≤
                                    23 * L * √(↑d * ℓ₀ / ↑n) +
                                      4 * L * ↑d / (ε * ↑n) *
                                        (Real.log
                                            (1 + β * Δ * (ε * ↑n) ^ 2 / (8 * L ^ 2 * ↑d ^ 2)) +
                                          3)
```

### `DPTheory.Paper11.huberFunnel_hasFDerivAt` (`theorem`, L11866)

```lean
theorem DPTheory.Paper11.huberFunnel_hasFDerivAt :
∀ {d : ℕ} {L' r₀ : ℝ},
  0 < r₀ →
    ∀ (c w : DPTheory.Paper11.Vec d),
      HasFDerivAt (DPTheory.Paper11.huberFunnel L' r₀ c)
        ((innerSL ℝ) (DPTheory.Paper11.huberFunnelGrad L' r₀ c w)) w
```

### `DPTheory.Paper11.huberOpt_smoothLip` (`theorem`, L11900)

```lean
theorem DPTheory.Paper11.huberOpt_smoothLip :
∀ {d : ℕ} {L β L' : ℝ},
  0 < β →
    0 < L' →
      L' ≤ L →
        have r₀ := L' / β;
        DPTheory.Paper11.IndividualSmoothLip (DPTheory.Paper11.huberOptLoss L' r₀)
            (DPTheory.Paper11.huberOptGrad L' r₀) L β ∧
          ∀ (z : Option (DPTheory.Paper11.Vec d)) (w : DPTheory.Paper11.Vec d),
            HasFDerivAt (fun y => DPTheory.Paper11.huberOptLoss L' r₀ y z)
              ((innerSL ℝ) (DPTheory.Paper11.huberOptGrad L' r₀ w z)) w
```

### `DPTheory.Paper11.exists_euclidean_packing` (`theorem`, L12020)

```lean
theorem DPTheory.Paper11.exists_euclidean_packing :
∀ {d : ℕ},
  0 < d →
    ∀ {R r₀ : ℝ},
      0 < R →
        0 < r₀ →
          ∃ M c,
            0 < M ∧
              (R / (2 * r₀)) ^ d ≤ ↑M ∧
                (∀ (j : Fin M), ‖c j‖ ≤ R) ∧ Pairwise fun i j => 2 * r₀ ≤ ‖c i - c j‖
```

### `DPTheory.Paper11.theorem3_part3_erm_lower_bound_ge16` (`theorem`, L12158)

```lean
theorem DPTheory.Paper11.theorem3_part3_erm_lower_bound_ge16 :
∀ {d n : ℕ},
  0 < d →
    16 ≤ n →
      ∀ {L β Δ ε : ℝ},
        0 < L →
          0 < β →
            0 < Δ →
              0 < ε →
                ε ≤ 1 →
                  have L' := min L √(β * Δ);
                  have r₀ := L' / β;
                  have A := β * Δ / L' ^ 2;
                  have z := ε * ↑n / ↑d;
                  have p₁ := min (1 / 8) (Real.log (4 + A * z) / (4 * z));
                  have f := DPTheory.Paper11.huberOptLoss L' r₀;
                  have g := DPTheory.Paper11.huberOptGrad L' r₀;
                  DPTheory.Paper11.IndividualSmoothLip f g L β ∧
                    ∃ M S,
                      0 < M ∧
                        (∀ (j : Fin M) (w : DPTheory.Paper11.Vec d),
                            DPTheory.Paper11.empRisk f (S j) 0 -
                                DPTheory.Paper11.empRisk f (S j) w ≤
                              Δ) ∧
                          ∀
                            (M_alg :
                              (Fin n → Option (DPTheory.Paper11.Vec d)) →
                                MeasureTheory.Measure (DPTheory.Paper11.Vec d)),
                            DPTheory.ProbPureDP M_alg DPTheory.HammingAdj ε →
                              ∃ j,
                                p₁ * L' / (4 * √2) ≤
                                  ∫ (w : DPTheory.Paper11.Vec d),
                                    ‖DPTheory.Paper11.empGrad g (S j) w‖ ∂M_alg (S j)
```

### `DPTheory.Paper11.theorem3_part3_erm_lower_bound_small_n` (`theorem`, L12319)

```lean
theorem DPTheory.Paper11.theorem3_part3_erm_lower_bound_small_n :
∀ {d n : ℕ},
  0 < d →
    0 < n →
      n < 16 →
        ∀ {L β Δ ε : ℝ},
          0 < L →
            0 < β →
              0 < Δ →
                0 < ε →
                  ε ≤ 1 →
                    have L' := min L √(β * Δ);
                    have r₀ := L' / β;
                    have f := DPTheory.Paper11.huberOptLoss L' r₀;
                    have g := DPTheory.Paper11.huberOptGrad L' r₀;
                    DPTheory.Paper11.IndividualSmoothLip f g L β ∧
                      ∃ S₁ S₂,
                        DPTheory.HammingAdj S₁ S₂ ∧
                          (∀ (w : DPTheory.Paper11.Vec d),
                              DPTheory.Paper11.empRisk f S₁ 0 - DPTheory.Paper11.empRisk f S₁ w ≤
                                Δ) ∧
                            (∀ (w : DPTheory.Paper11.Vec d),
                                DPTheory.Paper11.empRisk f S₂ 0 - DPTheory.Paper11.empRisk f S₂ w ≤
                                  Δ) ∧
                              ∀
                                (M_alg :
                                  (Fin n → Option (DPTheory.Paper11.Vec d)) →
                                    MeasureTheory.Measure (DPTheory.Paper11.Vec d)),
                                DPTheory.ProbPureDP M_alg DPTheory.HammingAdj ε →
                                  L' / (30 * √2 * Real.exp 1) ≤
                                    max
                                      (∫ (w : DPTheory.Paper11.Vec d),
                                        ‖DPTheory.Paper11.empGrad g S₁ w‖ ∂M_alg S₁)
                                      (∫ (w : DPTheory.Paper11.Vec d),
                                        ‖DPTheory.Paper11.empGrad g S₂ w‖ ∂M_alg S₂)
```

### `DPTheory.Paper11.theorem3_part3_sco_privacy_lower_bound` (`theorem`, L12503)

```lean
theorem DPTheory.Paper11.theorem3_part3_sco_privacy_lower_bound :
∀ {d n : ℕ} (hd : 0 < d) (hn : 0 < n) {L β Δ ε : ℝ} (hL : 0 < L) (hβ : 0 < β) (hΔ : 0 < Δ)
  (hε : 0 < ε),
  let L' := min L √(β * Δ);
  have r₀ := L' / β;
  let A := β * Δ / L' ^ 2;
  let z := ε * ↑n / ↑d;
  let p₄ := min (1 / 8) (Real.log (4 + A * z) / (16 * z));
  have f := DPTheory.Paper11.huberOptLoss L' r₀;
  have g := DPTheory.Paper11.huberOptGrad L' r₀;
  have hp4_0 := ⋯;
  have hp4_1 := ⋯;
  have Bp := MeasureTheory.Measure.pi fun x => (DPTheory.Paper11.bernPMF p₄ hp4_0 hp4_1).toMeasure;
  DPTheory.Paper11.IndividualSmoothLip f g L β ∧
    ∃ M c,
      0 < M ∧
        (∀ (j : Fin M) (w : DPTheory.Paper11.Vec d),
            p₄ * DPTheory.Paper11.huberFunnel L' r₀ (c j) 0 -
                p₄ * DPTheory.Paper11.huberFunnel L' r₀ (c j) w ≤
              Δ) ∧
          ∀
            (M_alg :
              (Fin n → Option (DPTheory.Paper11.Vec d)) →
                MeasureTheory.Measure (DPTheory.Paper11.Vec d)),
            DPTheory.ProbPureDP M_alg DPTheory.HammingAdj ε →
              ∃ j,
                have maskData := fun b i => if b i = true then some (c j) else none;
                p₄ * L' / (8 * √2) ≤
                  ∫ (b : Fin n → Bool),
                    ∫ (w : DPTheory.Paper11.Vec d),
                      ‖p₄ • DPTheory.Paper11.huberFunnelGrad L' r₀ (c j) w‖ ∂M_alg (maskData b) ∂Bp
```

### `DPTheory.Paper11.theorem3_part3_sco_privacy_lower_bound_sampleLaw` (`theorem`, L12760)

```lean
theorem DPTheory.Paper11.theorem3_part3_sco_privacy_lower_bound_sampleLaw :
∀ {d n : ℕ},
  0 < d →
    0 < n →
      ∀ {L β Δ ε : ℝ},
        0 < L →
          0 < β →
            0 < Δ →
              0 < ε →
                have L' := min L √(β * Δ);
                have r₀ := L' / β;
                have A := β * Δ / L' ^ 2;
                have z := ε * ↑n / ↑d;
                have p₄ := min (1 / 8) (Real.log (4 + A * z) / (16 * z));
                have f := fun w u =>
                  match u with
                  | Sum.inl c => DPTheory.Paper11.huberFunnel L' r₀ c w
                  | Sum.inr PUnit.unit => 0;
                have g := fun w u =>
                  match u with
                  | Sum.inl c => DPTheory.Paper11.huberFunnelGrad L' r₀ c w
                  | Sum.inr PUnit.unit => 0;
                DPTheory.Paper11.IndividualSmoothLip f g L β ∧
                  ∃ M P,
                    0 < M ∧
                      (∀ (j : Fin M), MeasureTheory.IsProbabilityMeasure (P j)) ∧
                        (∀ (j : Fin M) (w : DPTheory.Paper11.Vec d),
                            DPTheory.Paper11.popRisk (P j) f 0 -
                                DPTheory.Paper11.popRisk (P j) f w ≤
                              Δ) ∧
                          ∀
                            (M_alg :
                              (Fin n → DPTheory.Paper11.Vec d ⊕ Unit) →
                                MeasureTheory.Measure (DPTheory.Paper11.Vec d)),
                            DPTheory.ProbPureDP M_alg DPTheory.HammingAdj ε →
                              ∃ j,
                                p₄ * L' / (8 * √2) ≤
                                  ∫ (S : Fin n → DPTheory.Paper11.Vec d ⊕ Unit),
                                    ∫ (w : DPTheory.Paper11.Vec d),
                                      ‖DPTheory.Paper11.popGrad (P j) g
                                          w‖ ∂M_alg S ∂DPTheory.Paper11.sampleLaw n (P j)
```

### `DPTheory.Paper11.theorem3_part3_sco_statistical_lower_bound` (`theorem`, L12955)

```lean
theorem DPTheory.Paper11.theorem3_part3_sco_statistical_lower_bound :
∀ {d n : ℕ} (hd : 0 < d) (hn : 0 < n) {L β Δ : ℝ},
  0 < L →
    0 < β →
      0 < Δ →
        have L' := min L √(β * Δ);
        have r₀ := L' / β;
        let γ := 1 / (2 * √↑n);
        have hγ_lo := ⋯;
        have hγ_hi := ⋯;
        have P_plus := (DPTheory.Paper11.biasedBernPMF γ hγ_lo hγ_hi).toMeasure;
        have P_minus := (DPTheory.Paper11.biasedBernPMF (-γ) ⋯ ⋯).toMeasure;
        have Pn_plus := MeasureTheory.Measure.pi fun x => P_plus;
        have Pn_minus := MeasureTheory.Measure.pi fun x => P_minus;
        have e₁ := EuclideanSpace.single ⟨0, hd⟩ 1;
        have f := fun w b =>
          1 / 2 * DPTheory.Paper11.huberFunnel L' r₀ (if b = true then r₀ • e₁ else -r₀ • e₁) w;
        have g := fun w b =>
          (1 / 2) •
            DPTheory.Paper11.huberFunnelGrad L' r₀ (if b = true then r₀ • e₁ else -r₀ • e₁) w;
        DPTheory.Paper11.IndividualSmoothLip f g L β ∧
          (∀ (w : DPTheory.Paper11.Vec d),
              DPTheory.Paper11.popRisk P_plus f 0 - DPTheory.Paper11.popRisk P_plus f w ≤ Δ) ∧
            (∀ (w : DPTheory.Paper11.Vec d),
                DPTheory.Paper11.popRisk P_minus f 0 - DPTheory.Paper11.popRisk P_minus f w ≤ Δ) ∧
              ∀ (M_alg : (Fin n → Bool) → MeasureTheory.Measure (DPTheory.Paper11.Vec d)),
                (∀ (S : Fin n → Bool), MeasureTheory.IsProbabilityMeasure (M_alg S)) →
                  L' / (16 * √2 * √↑n) * (1 - 1 / √3) ≤
                    max
                      (∫ (S : Fin n → Bool),
                        ∫ (w : DPTheory.Paper11.Vec d),
                          ‖DPTheory.Paper11.popGrad P_plus g w‖ ∂M_alg S ∂Pn_plus)
                      (∫ (S : Fin n → Bool),
                        ∫ (w : DPTheory.Paper11.Vec d),
                          ‖DPTheory.Paper11.popGrad P_minus g w‖ ∂M_alg S ∂Pn_minus)
```

### `DPTheory.Paper11.theorem3_part3_sco_combined_lower_bound` (`theorem`, L13432)

```lean
theorem DPTheory.Paper11.theorem3_part3_sco_combined_lower_bound :
∀ {d n : ℕ},
  0 < d →
    0 < n →
      ∀ {L β Δ ε : ℝ},
        0 < L →
          0 < β →
            0 < Δ →
              0 < ε →
                ∀
                  (Alg :
                    (Z : Type) →
                      [DecidableEq Z] →
                        [MeasurableSpace Z] →
                          (Fin n → Z) → MeasureTheory.Measure (DPTheory.Paper11.Vec d)),
                  (∀ (Z : Type) [inst : DecidableEq Z] [inst_1 : MeasurableSpace Z],
                      DPTheory.ProbPureDP (Alg Z) DPTheory.HammingAdj ε) →
                    have L' := min L √(β * Δ);
                    have A := β * Δ / L' ^ 2;
                    have z := ε * ↑n / ↑d;
                    have p₄ := min (1 / 8) (Real.log (4 + A * z) / (16 * z));
                    have r_priv := p₄ * L' / (8 * √2);
                    have r_stat := L' / (16 * √2 * √↑n) * (1 - 1 / √3);
                    ∃ Z x x_1 P,
                      ∃ (_ : MeasureTheory.IsProbabilityMeasure P),
                        ∃ f g,
                          DPTheory.Paper11.IndividualSmoothLip f g L β ∧
                            (∀ (w : DPTheory.Paper11.Vec d),
                                DPTheory.Paper11.popRisk P f 0 - DPTheory.Paper11.popRisk P f w ≤
                                  Δ) ∧
                              max r_priv r_stat ≤
                                  ∫ (S : Fin n → Z),
                                    ∫ (w : DPTheory.Paper11.Vec d),
                                      ‖DPTheory.Paper11.popGrad P g
                                          w‖ ∂Alg Z S ∂DPTheory.Paper11.sampleLaw n P ∧
                                1 / 2 * (r_priv + r_stat) ≤
                                  ∫ (S : Fin n → Z),
                                    ∫ (w : DPTheory.Paper11.Vec d),
                                      ‖DPTheory.Paper11.popGrad P g
                                          w‖ ∂Alg Z S ∂DPTheory.Paper11.sampleLaw n P
```

### `DPTheory.Paper11.theorem3_part3_erm_minimax` (`theorem`, L13480)

```lean
theorem DPTheory.Paper11.theorem3_part3_erm_minimax :
∀ {d n : ℕ},
  0 < d →
    0 < n →
      ∀ {L β Δ ε : ℝ},
        0 < L →
          0 < β →
            0 < Δ →
              0 < ε →
                ε ≤ 1 →
                  have L' := min L √(β * Δ);
                  have A := β * Δ / L' ^ 2;
                  have z := ε * ↑n / ↑d;
                  have p₁ := min (1 / 8) (Real.log (4 + A * z) / (4 * z));
                  have rate := if 16 ≤ n then p₁ * L' / (4 * √2) else L' / (30 * √2 * Real.exp 1);
                  ∃ Z x f g,
                    DPTheory.Paper11.IndividualSmoothLip f g L β ∧
                      ∀ (Alg : (Fin n → Z) → MeasureTheory.Measure (DPTheory.Paper11.Vec d)),
                        DPTheory.ProbPureDP Alg DPTheory.HammingAdj ε →
                          ∃ S,
                            (∀ (w : DPTheory.Paper11.Vec d),
                                DPTheory.Paper11.empRisk f S 0 - DPTheory.Paper11.empRisk f S w ≤
                                  Δ) ∧
                              rate ≤
                                ∫ (w : DPTheory.Paper11.Vec d),
                                  ‖DPTheory.Paper11.empGrad g S w‖ ∂Alg S
```

### `DPTheory.Paper11.theorem3_part3_sco_minimax` (`theorem`, L13512)

```lean
theorem DPTheory.Paper11.theorem3_part3_sco_minimax :
∀ {d n : ℕ},
  0 < d →
    0 < n →
      ∀ {L β Δ ε : ℝ},
        0 < L →
          0 < β →
            0 < Δ →
              0 < ε →
                have L' := min L √(β * Δ);
                have A := β * Δ / L' ^ 2;
                have z := ε * ↑n / ↑d;
                have p₄ := min (1 / 8) (Real.log (4 + A * z) / (16 * z));
                have r_priv := p₄ * L' / (8 * √2);
                have r_stat := L' / (16 * √2 * √↑n) * (1 - 1 / √3);
                ∃ Z x x_1 f g,
                  DPTheory.Paper11.IndividualSmoothLip f g L β ∧
                    ∀ (Alg : (Fin n → Z) → MeasureTheory.Measure (DPTheory.Paper11.Vec d)),
                      DPTheory.ProbPureDP Alg DPTheory.HammingAdj ε →
                        ∃ P,
                          ∃ (_ : MeasureTheory.IsProbabilityMeasure P),
                            (∀ (w : DPTheory.Paper11.Vec d),
                                DPTheory.Paper11.popRisk P f 0 - DPTheory.Paper11.popRisk P f w ≤
                                  Δ) ∧
                              max r_priv r_stat ≤
                                  ∫ (S : Fin n → Z),
                                    ∫ (w : DPTheory.Paper11.Vec d),
                                      ‖DPTheory.Paper11.popGrad P g
                                          w‖ ∂Alg S ∂DPTheory.Paper11.sampleLaw n P ∧
                                1 / 2 * (r_priv + r_stat) ≤
                                  ∫ (S : Fin n → Z),
                                    ∫ (w : DPTheory.Paper11.Vec d),
                                      ‖DPTheory.Paper11.popGrad P g
                                          w‖ ∂Alg S ∂DPTheory.Paper11.sampleLaw n P
```

### `DPTheory.Paper11.prop1_no_needle_in_haystack` (`theorem`, L13559)

```lean
theorem DPTheory.Paper11.prop1_no_needle_in_haystack :
∀ {d M : ℕ} {α_in : Type u_1} {Adj : α_in → α_in → Prop},
  0 < M →
    ∀ (F₀ : DPTheory.Paper11.Vec d → ℝ) (grad_F0 : DPTheory.Paper11.Vec d → DPTheory.Paper11.Vec d)
      (grad_g : Fin M → DPTheory.Paper11.Vec d → DPTheory.Paper11.Vec d) {Δ α : ℝ},
      0 < Δ →
        0 < α →
          ∀ (w₀star : DPTheory.Paper11.Vec d),
            F₀ 0 - F₀ w₀star ≤ Δ →
              F₀ w₀star + α ^ 2 / (4 * Δ) * ‖w₀star‖ ^ 2 ≤ F₀ 0 →
                grad_F0 w₀star + (α ^ 2 / (2 * Δ)) • w₀star = 0 →
                  (Pairwise fun i j => Disjoint {w | grad_g i w ≠ 0} {w | grad_g j w ≠ 0}) →
                    DPTheory.ProbPureDP (fun x => MeasureTheory.Measure.dirac w₀star) Adj 0 ∧
                      ‖w₀star‖ ≤ 2 * Δ / α ∧
                        ‖grad_F0 w₀star‖ ≤ α ∧
                          M - 1 ≤ {j | ‖grad_F0 w₀star + grad_g j w₀star‖ ≤ α}.card
```

### `DPTheory.Paper11.locallyLipschitz_lipschitzOn_of_isCompact` (`theorem`, L13619)

```lean
theorem DPTheory.Paper11.locallyLipschitz_lipschitzOn_of_isCompact :
∀ {d : ℕ} (f : DPTheory.Paper11.Vec d → DPTheory.Paper11.Vec d),
  LocallyLipschitz f →
    ∀ {K : Set (DPTheory.Paper11.Vec d)},
      IsCompact K → ∃ β, 0 < β ∧ ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ β * ‖x - y‖
```

### `DPTheory.Paper11.prop1_no_needle_in_haystack_locally_lipschitz` (`theorem`, L13701)

```lean
theorem DPTheory.Paper11.prop1_no_needle_in_haystack_locally_lipschitz :
∀ {d M : ℕ} {α_in : Type u_1} {Adj : α_in → α_in → Prop},
  0 < M →
    ∀ (F₀ : DPTheory.Paper11.Vec d → ℝ) (grad_F0 : DPTheory.Paper11.Vec d → DPTheory.Paper11.Vec d)
      (g : Fin M → DPTheory.Paper11.Vec d → ℝ)
      (grad_g : Fin M → DPTheory.Paper11.Vec d → DPTheory.Paper11.Vec d) {Δ α : ℝ},
      0 < Δ →
        0 < α →
          (∀ (w : DPTheory.Paper11.Vec d), HasFDerivAt F₀ ((innerSL ℝ) (grad_F0 w)) w) →
            LocallyLipschitz grad_F0 →
              (∀ (w : DPTheory.Paper11.Vec d), F₀ 0 - F₀ w ≤ Δ) →
                (∀ (j : Fin M) (w : DPTheory.Paper11.Vec d),
                    HasFDerivAt (g j) ((innerSL ℝ) (grad_g j w)) w) →
                  (Pairwise fun i j => Disjoint {w | grad_g i w ≠ 0} {w | grad_g j w ≠ 0}) →
                    ∃ w₀star,
                      DPTheory.ProbPureDP (fun x => MeasureTheory.Measure.dirac w₀star) Adj 0 ∧
                        ‖w₀star‖ ≤ Δ / α ∧
                          ‖grad_F0 w₀star‖ ≤ α ∧
                            (∀ (j : Fin M),
                                HasFDerivAt (fun w => F₀ w + g j w)
                                  ((innerSL ℝ) (grad_F0 w₀star + grad_g j w₀star)) w₀star) ∧
                              M - 1 ≤ {j | ‖grad_F0 w₀star + grad_g j w₀star‖ ≤ α}.card
```

### `DPTheory.Paper11.prop1_no_needle_in_haystack_sharp` (`theorem`, L13961)

```lean
theorem DPTheory.Paper11.prop1_no_needle_in_haystack_sharp :
∀ {d M : ℕ} {α_in : Type u_1} {Adj : α_in → α_in → Prop},
  0 < M →
    ∀ (F₀ : DPTheory.Paper11.Vec d → ℝ) (grad_F0 : DPTheory.Paper11.Vec d → DPTheory.Paper11.Vec d)
      (g : Fin M → DPTheory.Paper11.Vec d → ℝ)
      (grad_g : Fin M → DPTheory.Paper11.Vec d → DPTheory.Paper11.Vec d) {β Δ α : ℝ},
      0 < β →
        0 < Δ →
          0 < α →
            (∀ (w : DPTheory.Paper11.Vec d), HasFDerivAt F₀ ((innerSL ℝ) (grad_F0 w)) w) →
              Continuous grad_F0 →
                (∀ (w w' : DPTheory.Paper11.Vec d),
                    F₀ w' - F₀ w ≤ inner ℝ (grad_F0 w) (w' - w) + β / 2 * ‖w' - w‖ ^ 2) →
                  (∀ (w : DPTheory.Paper11.Vec d), F₀ 0 - F₀ w ≤ Δ) →
                    (∀ (j : Fin M) (w : DPTheory.Paper11.Vec d),
                        HasFDerivAt (g j) ((innerSL ℝ) (grad_g j w)) w) →
                      (Pairwise fun i j => Disjoint {w | grad_g i w ≠ 0} {w | grad_g j w ≠ 0}) →
                        ∃ w₀star,
                          DPTheory.ProbPureDP (fun x => MeasureTheory.Measure.dirac w₀star) Adj 0 ∧
                            ‖w₀star‖ ≤ Δ / α ∧
                              ‖grad_F0 w₀star‖ ≤ α ∧
                                (∀ (j : Fin M),
                                    HasFDerivAt (fun w => F₀ w + g j w)
                                      ((innerSL ℝ) (grad_F0 w₀star + grad_g j w₀star)) w₀star) ∧
                                  M - 1 ≤ {j | ‖grad_F0 w₀star + grad_g j w₀star‖ ≤ α}.card
```

### `DPTheory.Paper11.prop2_linear_fingerprinting_collapse` (`theorem`, L14124)

```lean
theorem DPTheory.Paper11.prop2_linear_fingerprinting_collapse :
∀ {d k : ℕ} (A : (Fin k → ℝ) →ₗ[ℝ] DPTheory.Paper11.Vec d) {L γ : ℝ},
  0 ≤ L →
    0 ≤ γ →
      (∀ (z : Fin k → ℝ), (∀ (j : Fin k), z j = 1 ∨ z j = -1) → ‖A z‖ ≤ L) →
        ∀ (μ : Fin k → ℝ), (∀ (j : Fin k), |μ j| ≤ γ) → ‖A μ‖ ≤ L * γ
```

### `DPTheory.Paper11.prop2_linear_fingerprinting_diff` (`theorem`, L14234)

```lean
theorem DPTheory.Paper11.prop2_linear_fingerprinting_diff :
∀ {d k m : ℕ} (f₀ : DPTheory.Paper11.Vec d → ℝ)
  (g₀ : DPTheory.Paper11.Vec d → DPTheory.Paper11.Vec d),
  (∀ (w : DPTheory.Paper11.Vec d), HasFDerivAt f₀ ((innerSL ℝ) (g₀ w)) w) →
    ∀ (Φ : DPTheory.Paper11.Vec d → Fin k → ℝ)
      (gradΦ : Fin k → DPTheory.Paper11.Vec d → DPTheory.Paper11.Vec d),
      (∀ (j : Fin k) (w : DPTheory.Paper11.Vec d),
          HasFDerivAt (fun x => Φ x j) ((innerSL ℝ) (gradΦ j w)) w) →
        ∀ {L γ : ℝ},
          0 ≤ L →
            0 ≤ γ →
              (∀ (w : DPTheory.Paper11.Vec d) (z : Fin k → ℝ),
                  (∀ (j : Fin k), z j = 1 ∨ z j = -1) → ‖∑ j, z j • gradΦ j w‖ ≤ L) →
                ∀ (p : Fin m → ℝ) (Z : Fin m → Fin k → ℝ),
                  (∀ (j : Fin k), |∑ i, p i * Z i j| ≤ γ) →
                    ∀ (w : DPTheory.Paper11.Vec d),
                      have μ := fun j => ∑ i, p i * Z i j;
                      have F := fun x => f₀ x + ∑ i, p i * ∑ j, Z i j * Φ x j;
                      have gradF := g₀ w + ∑ j, μ j • gradΦ j w;
                      HasFDerivAt F ((innerSL ℝ) gradF) w ∧ ‖gradF - g₀ w‖ ≤ L * γ
```

### `DPTheory.Paper11.prop3_one_step_denoising_collapse` (`theorem`, L14297)

```lean
theorem DPTheory.Paper11.prop3_one_step_denoising_collapse :
∀ {d : ℕ} (P_U P_perp : DPTheory.Paper11.Vec d →ₗ[ℝ] DPTheory.Paper11.Vec d),
  (∀ (w : DPTheory.Paper11.Vec d), P_U w + P_perp w = w) →
    (∀ (w : DPTheory.Paper11.Vec d), P_U (P_U w) = P_U w) →
      (∀ (w : DPTheory.Paper11.Vec d), P_perp (P_perp w) = P_perp w) →
        (∀ (x y : DPTheory.Paper11.Vec d), inner ℝ (P_U x) (P_perp y) = 0) →
          (∀ (w : DPTheory.Paper11.Vec d), P_perp (P_U w) = 0) →
            (∀ (w : DPTheory.Paper11.Vec d), P_U (P_perp w) = 0) →
              ∀ (gradFU : DPTheory.Paper11.Vec d → DPTheory.Paper11.Vec d) {β β_U : ℝ},
                0 < β →
                  0 ≤ β_U →
                    β_U ≤ β →
                      (∀ (w : DPTheory.Paper11.Vec d), P_U (gradFU w) = gradFU w) →
                        (∀ (w w' : DPTheory.Paper11.Vec d),
                            ‖gradFU w' - gradFU w‖ ≤ β_U * ‖P_U (w' - w)‖) →
                          ∀ (w_T ξ : DPTheory.Paper11.Vec d),
                            have gradFS := fun w => gradFU w + β • P_perp w;
                            have w_final := w_T - (1 / β) • (gradFS w_T + ξ);
                            β • P_perp w_final = -P_perp ξ ∧
                              ‖gradFS w_final‖ ≤ (1 + β_U / β) * ‖gradFU w_T‖ + ‖ξ‖ ∧
                                ‖gradFS w_final‖ ≤ 2 * ‖gradFU w_T‖ + ‖ξ‖
```

### `DPTheory.Paper11.empGrad_add_shared_sensitivity` (`theorem`, L14378)

```lean
theorem DPTheory.Paper11.empGrad_add_shared_sensitivity :
∀ {d n : ℕ} {Z : Type u_1} [inst : DecidableEq Z]
  (g_U : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d)
  (shared : DPTheory.Paper11.Vec d → DPTheory.Paper11.Vec d) {L : ℝ},
  0 ≤ L →
    0 < n →
      (∀ (w : DPTheory.Paper11.Vec d) (z z' : Z), ‖g_U w z - g_U w z'‖ ≤ 2 * L) →
        ∀ {S S' : Fin n → Z},
          DPTheory.HammingAdj S S' →
            ∀ (w : DPTheory.Paper11.Vec d),
              ‖DPTheory.Paper11.empGrad g_U S w + shared w -
                    (DPTheory.Paper11.empGrad g_U S' w + shared w)‖ ≤
                2 * L / ↑n
```

### `DPTheory.Paper11.prop3_gradFS_continuous` (`theorem`, L14403)

```lean
theorem DPTheory.Paper11.prop3_gradFS_continuous :
∀ {d n : ℕ} {Z : Type u_1} (P_U P_perp : DPTheory.Paper11.Vec d →ₗ[ℝ] DPTheory.Paper11.Vec d)
  (g_U : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d) {β β_U : ℝ},
  0 ≤ β_U →
    (∀ (S : Fin n → Z) (w w' : DPTheory.Paper11.Vec d),
        ‖DPTheory.Paper11.empGrad g_U S w' - DPTheory.Paper11.empGrad g_U S w‖ ≤
          β_U * ‖P_U (w' - w)‖) →
      ∀ (S : Fin n → Z), Continuous fun w => DPTheory.Paper11.empGrad g_U S w + β • P_perp w
```

### `DPTheory.Paper11.prop3_gradFS_measurable` (`theorem`, L14429)

```lean
theorem DPTheory.Paper11.prop3_gradFS_measurable :
∀ {d n : ℕ} {Z : Type u_1} (P_U P_perp : DPTheory.Paper11.Vec d →ₗ[ℝ] DPTheory.Paper11.Vec d)
  (g_U : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d) {β β_U : ℝ},
  0 ≤ β_U →
    (∀ (S : Fin n → Z) (w w' : DPTheory.Paper11.Vec d),
        ‖DPTheory.Paper11.empGrad g_U S w' - DPTheory.Paper11.empGrad g_U S w‖ ≤
          β_U * ‖P_U (w' - w)‖) →
      ∀ (S : Fin n → Z),
        Measurable fun w =>
          (DPTheory.Paper11.empGrad g_U S (DPTheory.Paper11.finToVec w) +
              β • P_perp (DPTheory.Paper11.finToVec w)).ofLp
```

### `DPTheory.Paper11.prop3_inner_gaussian_bound` (`theorem`, L14441)

```lean
theorem DPTheory.Paper11.prop3_inner_gaussian_bound :
∀ {d : ℕ} (gradFS : DPTheory.Paper11.Vec d → DPTheory.Paper11.Vec d),
  Continuous gradFS →
    ∀ {β σ : ℝ},
      0 ≤ σ →
        ∀ (w : Fin d → ℝ) (A : ℝ),
          (∀ (z : Fin d → ℝ),
              ‖gradFS
                    (DPTheory.Paper11.finToVec
                      (w -
                        (1 / β) • fun i =>
                          (gradFS (DPTheory.Paper11.finToVec w)).ofLp i + σ * z i))‖ ≤
                A + σ * ‖DPTheory.Paper11.finToVec z‖) →
            have ν :=
              MeasureTheory.Measure.map
                (fun z i => (gradFS (DPTheory.Paper11.finToVec w)).ofLp i + σ * z i)
                (DPTheory.Paper11.stdGaussianVec d);
            MeasureTheory.Integrable
                (fun v => ‖gradFS (DPTheory.Paper11.finToVec (w - (1 / β) • v))‖) ν ∧
              ∫ (v : (i : Fin d) → (fun x => ℝ) i),
                  ‖gradFS (DPTheory.Paper11.finToVec (w - (1 / β) • v))‖ ∂ν ≤
                A + σ * √↑d
```

### `DPTheory.Paper11.prop3_compProd_step_bound` (`theorem`, L14477)

```lean
theorem DPTheory.Paper11.prop3_compProd_step_bound :
∀ {d : ℕ} (gradFS : DPTheory.Paper11.Vec d → DPTheory.Paper11.Vec d),
  Continuous gradFS →
    ∀ (ν_T : MeasureTheory.Measure (Fin d → ℝ)) [MeasureTheory.IsProbabilityMeasure ν_T]
      (K_S : ProbabilityTheory.Kernel (Fin d → ℝ) (Fin d → ℝ))
      [ProbabilityTheory.IsMarkovKernel K_S] (β : ℝ) (g_bound : (Fin d → ℝ) → ℝ),
      MeasureTheory.Integrable g_bound ν_T →
        (∀ (w : Fin d → ℝ),
            MeasureTheory.Integrable
              (fun v => ‖gradFS (DPTheory.Paper11.finToVec (w - (1 / β) • v))‖) (K_S w)) →
          (∀ (w : Fin d → ℝ),
              ∫ (v : Fin d → ℝ), ‖gradFS (DPTheory.Paper11.finToVec (w - (1 / β) • v))‖ ∂K_S w ≤
                g_bound w) →
            ∫ (w_fin : Fin d → ℝ),
                ‖gradFS
                    (DPTheory.Paper11.finToVec
                      w_fin)‖ ∂MeasureTheory.Measure.map (fun p => p.1 - (1 / β) • p.2)
                  (ν_T.compProd K_S) ≤
              ∫ (w : Fin d → ℝ), g_bound w ∂ν_T
```

### `DPTheory.Paper11.prop3_one_step_denoising_utility` (`theorem`, L14513)

```lean
theorem DPTheory.Paper11.prop3_one_step_denoising_utility :
∀ {d n : ℕ} {Z : Type u_1} (P_U P_perp : DPTheory.Paper11.Vec d →ₗ[ℝ] DPTheory.Paper11.Vec d),
  (∀ (w : DPTheory.Paper11.Vec d), P_U w + P_perp w = w) →
    (∀ (w : DPTheory.Paper11.Vec d), P_U (P_U w) = P_U w) →
      (∀ (w : DPTheory.Paper11.Vec d), P_perp (P_perp w) = P_perp w) →
        (∀ (x y : DPTheory.Paper11.Vec d), inner ℝ (P_U x) (P_perp y) = 0) →
          (∀ (w : DPTheory.Paper11.Vec d), P_perp (P_U w) = 0) →
            (∀ (w : DPTheory.Paper11.Vec d), P_U (P_perp w) = 0) →
              ∀ (g_U : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d) {β β_U σ : ℝ},
                0 < β →
                  ∀ (hβU_nn : 0 ≤ β_U),
                    β_U ≤ β →
                      0 ≤ σ →
                        (∀ (S : Fin n → Z) (w : DPTheory.Paper11.Vec d),
                            P_U (DPTheory.Paper11.empGrad g_U S w) =
                              DPTheory.Paper11.empGrad g_U S w) →
                          ∀
                            (hFU_smooth :
                              ∀ (S : Fin n → Z) (w w' : DPTheory.Paper11.Vec d),
                                ‖DPTheory.Paper11.empGrad g_U S w' -
                                      DPTheory.Paper11.empGrad g_U S w‖ ≤
                                  β_U * ‖P_U (w' - w)‖)
                            (S : Fin n → Z) (ν_T : MeasureTheory.Measure (Fin d → ℝ))
                            [MeasureTheory.IsProbabilityMeasure ν_T] {α_U : ℝ},
                            MeasureTheory.Integrable
                                (fun w =>
                                  ‖DPTheory.Paper11.empGrad g_U S (DPTheory.Paper11.finToVec w)‖)
                                ν_T →
                              ∫ (w : Fin d → ℝ),
                                    ‖DPTheory.Paper11.empGrad g_U S
                                        (DPTheory.Paper11.finToVec w)‖ ∂ν_T ≤
                                  α_U →
                                let gradFS := fun w =>
                                  DPTheory.Paper11.empGrad g_U S w + β • P_perp w;
                                have K_S :=
                                  DPTheory.Paper11.affineGaussianKernel
                                    (fun w => (gradFS (DPTheory.Paper11.finToVec w)).ofLp)
                                    (fun x => σ) ⋯ ⋯;
                                have ν_fin :=
                                  MeasureTheory.Measure.map (fun p => p.1 - (1 / β) • p.2)
                                    (ν_T.compProd K_S);
                                ∫ (w_fin : Fin d → ℝ),
                                    ‖gradFS (DPTheory.Paper11.finToVec w_fin)‖ ∂ν_fin ≤
                                  (1 + β_U / β) * α_U + σ * √↑d
```

### `DPTheory.Paper11.prop3_one_step_denoising_probZCDP` (`theorem`, L14572)

```lean
theorem DPTheory.Paper11.prop3_one_step_denoising_probZCDP :
∀ {d n : ℕ} {Z : Type u_1} [inst : DecidableEq Z]
  (P_U P_perp : DPTheory.Paper11.Vec d →ₗ[ℝ] DPTheory.Paper11.Vec d),
  (∀ (w : DPTheory.Paper11.Vec d), P_U w + P_perp w = w) →
    (∀ (w : DPTheory.Paper11.Vec d), P_U (P_U w) = P_U w) →
      (∀ (w : DPTheory.Paper11.Vec d), P_perp (P_perp w) = P_perp w) →
        (∀ (x y : DPTheory.Paper11.Vec d), inner ℝ (P_U x) (P_perp y) = 0) →
          (∀ (w : DPTheory.Paper11.Vec d), P_perp (P_U w) = 0) →
            (∀ (w : DPTheory.Paper11.Vec d), P_U (P_perp w) = 0) →
              ∀ (g_U : DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d) {L β β_U ρ : ℝ},
                0 < n →
                  0 < L →
                    0 < β →
                      ∀ (hβU_nn : 0 ≤ β_U),
                        β_U ≤ β →
                          0 < ρ →
                            (∀ (w : DPTheory.Paper11.Vec d) (z z' : Z),
                                ‖g_U w z - g_U w z'‖ ≤ 2 * L) →
                              (∀ (S : Fin n → Z) (w : DPTheory.Paper11.Vec d),
                                  P_U (DPTheory.Paper11.empGrad g_U S w) =
                                    DPTheory.Paper11.empGrad g_U S w) →
                                ∀
                                  (hFU_smooth :
                                    ∀ (S : Fin n → Z) (w w' : DPTheory.Paper11.Vec d),
                                      ‖DPTheory.Paper11.empGrad g_U S w' -
                                            DPTheory.Paper11.empGrad g_U S w‖ ≤
                                        β_U * ‖P_U (w' - w)‖)
                                  (M_T : (Fin n → Z) → MeasureTheory.Measure (Fin d → ℝ)),
                                  DPTheory.ProbZCDP M_T DPTheory.HammingAdj (ρ / 2) →
                                    let gradFS := fun S w =>
                                      DPTheory.Paper11.empGrad g_U S w + β • P_perp w;
                                    have σ := √(4 * L ^ 2 / (↑n ^ 2 * ρ));
                                    have K_grad := fun S =>
                                      DPTheory.Paper11.affineGaussianKernel
                                        (fun w => (gradFS S (DPTheory.Paper11.finToVec w)).ofLp)
                                        (fun x => σ) ⋯ ⋯;
                                    have M_final := fun S =>
                                      MeasureTheory.Measure.map (fun p => p.1 - (1 / β) • p.2)
                                        ((M_T S).compProd (K_grad S));
                                    DPTheory.ProbZCDP M_final DPTheory.HammingAdj ρ ∧
                                      ∀ (S : Fin n → Z) {α_U : ℝ},
                                        MeasureTheory.Integrable
                                            (fun w =>
                                              ‖DPTheory.Paper11.empGrad g_U S
                                                  (DPTheory.Paper11.finToVec w)‖)
                                            (M_T S) →
                                          ∫ (w : Fin d → ℝ),
                                                ‖DPTheory.Paper11.empGrad g_U S
                                                    (DPTheory.Paper11.finToVec w)‖ ∂M_T S ≤
                                              α_U →
                                            ∫ (w_fin : Fin d → ℝ),
                                                  ‖gradFS S
                                                      (DPTheory.Paper11.finToVec
                                                        w_fin)‖ ∂M_final S ≤
                                                (1 + β_U / β) * α_U + 2 * L * √↑d / (√ρ * ↑n) ∧
                                              ∫ (w_fin : Fin d → ℝ),
                                                  ‖gradFS S
                                                      (DPTheory.Paper11.finToVec
                                                        w_fin)‖ ∂M_final S ≤
                                                2 * α_U + 2 * L * √↑d / (√ρ * ↑n)
```

### `DPTheory.Paper11.prop4_objpert_loss_regularity` (`theorem`, L14684)

```lean
theorem DPTheory.Paper11.prop4_objpert_loss_regularity :
∀ {L β η₀ : ℝ},
  0 < L →
    0 < β →
      0 < η₀ →
        η₀ ≤ β / 2 →
          have s := L / (2 * β);
          have g0 := DPTheory.Paper11.huberWeakQuadDeriv L η₀;
          have gb := fun w => g0 w - β * s / 2 * Real.sin (w / s);
          (∀ (w : ℝ), |g0 w| ≤ L / 2) ∧
            (∀ (w w' : ℝ), |g0 w - g0 w'| ≤ η₀ * |w - w'|) ∧
              (∀ (w : ℝ), |gb w| ≤ L) ∧ ∀ (w w' : ℝ), |gb w - gb w'| ≤ β * |w - w'|
```

### `DPTheory.Paper11.prop4_objpert_step1_trough_elimination` (`theorem`, L14760)

```lean
theorem DPTheory.Paper11.prop4_objpert_step1_trough_elimination :
∀ {n : ℕ} {L β η₀ b w θ : ℝ} {k : ℤ},
  0 < n →
    0 < L →
      0 < β →
        0 < η₀ →
          -Real.pi ≤ θ →
            θ ≤ Real.pi →
              w / (L / (2 * β)) = 2 * Real.pi * ↑k + θ →
                |w| ≤ L / (2 * η₀) - 2 * Real.pi * (L / (2 * β)) →
                  (∀ (y : ℝ),
                      DPTheory.Paper11.huberWeakQuad L η₀ w +
                            β * (L / (2 * β)) ^ 2 / (2 * ↑n) * Real.cos (w / (L / (2 * β))) +
                          b * w ≤
                        DPTheory.Paper11.huberWeakQuad L η₀ y +
                            β * (L / (2 * β)) ^ 2 / (2 * ↑n) * Real.cos (y / (L / (2 * β))) +
                          b * y) →
                    Real.pi - |θ| ≤ Real.pi ^ 3 * (↑n * η₀ / β)
```

### `DPTheory.Paper11.huberWeakQuad_hasDerivAt` (`theorem`, L14990)

```lean
theorem DPTheory.Paper11.huberWeakQuad_hasDerivAt :
∀ {L η₀ : ℝ},
  0 < L →
    0 < η₀ →
      ∀ (w : ℝ),
        HasDerivAt (DPTheory.Paper11.huberWeakQuad L η₀)
          (DPTheory.Paper11.huberWeakQuadDeriv L η₀ w) w
```

### `DPTheory.Paper11.objPertCosLoss_hasDerivAt` (`theorem`, L15129)

```lean
theorem DPTheory.Paper11.objPertCosLoss_hasDerivAt :
∀ {L β η₀ : ℝ},
  0 < L →
    0 < β →
      0 < η₀ →
        ∀ (w : ℝ),
          have s := L / (2 * β);
          HasDerivAt (DPTheory.Paper11.objPertCosLoss L β η₀)
            (DPTheory.Paper11.huberWeakQuadDeriv L η₀ w - β * s / 2 * Real.sin (w / s)) w
```

### `DPTheory.Paper11.prop4_objpert_1d_smoothLip` (`theorem`, L15147)

```lean
theorem DPTheory.Paper11.prop4_objpert_1d_smoothLip :
∀ {L β η₀ : ℝ},
  0 < L →
    0 < β →
      0 < η₀ →
        η₀ ≤ β / 2 →
          have s := L / (2 * β);
          have f := fun w b =>
            if b = true then DPTheory.Paper11.objPertCosLoss L β η₀ (w.ofLp 0)
            else DPTheory.Paper11.huberWeakQuad L η₀ (w.ofLp 0);
          have g := fun w b =>
            DPTheory.Paper11.finToVec fun x =>
              if b = true then
                DPTheory.Paper11.huberWeakQuadDeriv L η₀ (w.ofLp 0) -
                  β * s / 2 * Real.sin (w.ofLp 0 / s)
              else DPTheory.Paper11.huberWeakQuadDeriv L η₀ (w.ofLp 0);
          DPTheory.Paper11.IndividualSmoothLip f g L β
```

### `DPTheory.Paper11.objPertSelect_properties` (`theorem`, L15270)

```lean
theorem DPTheory.Paper11.objPertSelect_properties :
∀ {n : ℕ},
  0 < n →
    ∀ {L β η₀ : ℝ},
      0 < L →
        0 < β →
          0 < η₀ →
            ∀ (S : Fin n → Bool),
              Measurable (DPTheory.Paper11.objPertSelect L β η₀ S) ∧
                ∀ (b : ℝ),
                  |b| < L / 2 →
                    ∀ (x : ℝ),
                      DPTheory.Paper11.objPertEmpObj L β η₀ S
                            (DPTheory.Paper11.objPertMinVal
                              (DPTheory.Paper11.objPertEmpObj L β η₀ S) b) +
                          b *
                            DPTheory.Paper11.objPertMinVal (DPTheory.Paper11.objPertEmpObj L β η₀ S)
                              b ≤
                        DPTheory.Paper11.objPertEmpObj L β η₀ S x + b * x
```

### `DPTheory.Paper11.prop4_gaussian_period_sum_bound` (`theorem`, L15427)

```lean
theorem DPTheory.Paper11.prop4_gaussian_period_sum_bound :
∀ {σ_w P δ_b : ℝ},
  0 < σ_w →
    0 < P →
      0 ≤ δ_b →
        δ_b ≤ P / 2 →
          have v := Nonneg.mk (σ_w ^ 2) ⋯;
          have B := ⋃ k, Set.Icc ((↑k + 1 / 2) * P - δ_b) ((↑k + 1 / 2) * P + δ_b);
          ((ProbabilityTheory.gaussianReal 0 v) B).toReal ≤
            2 * δ_b / P * (1 + 2 * P / (√(2 * Real.pi) * σ_w))
```

### `DPTheory.Paper11.prop4_objpert_ae_minimizer_spec` (`theorem`, L15628)

```lean
theorem DPTheory.Paper11.prop4_objpert_ae_minimizer_spec :
∀ {n : ℕ},
  0 < n →
    ∀ {L β η₀ σ : ℝ},
      0 < L →
        0 < β →
          0 < η₀ →
            0 < σ →
              ∀ (S : Fin n → Bool),
                have v_b := Nonneg.mk (σ ^ 2) ⋯;
                (ProbabilityTheory.gaussianReal 0 v_b) {b | |b| = L / 2} = 0 ∧
                  (∀ (b : ℝ),
                      L / 2 < |b| →
                        ¬∃ y,
                            ∀ (x : ℝ),
                              DPTheory.Paper11.objPertEmpObj L β η₀ S y + b * y ≤
                                DPTheory.Paper11.objPertEmpObj L β η₀ S x + b * x) ∧
                    ∀ᵐ (b : ℝ) ∂ProbabilityTheory.gaussianReal 0 v_b,
                      (∃ w,
                          DPTheory.Paper11.objPertSelect L β η₀ S b = Sum.inl w ∧
                            ∀ (x : ℝ),
                              DPTheory.Paper11.objPertEmpObj L β η₀ S w + b * w ≤
                                DPTheory.Paper11.objPertEmpObj L β η₀ S x + b * x) ↔
                        ∃ y,
                          ∀ (x : ℝ),
                            DPTheory.Paper11.objPertEmpObj L β η₀ S y + b * y ≤
                              DPTheory.Paper11.objPertEmpObj L β η₀ S x + b * x
```

### `DPTheory.Paper11.prop4_objpert_any_selector` (`theorem`, L15746)

```lean
theorem DPTheory.Paper11.prop4_objpert_any_selector :
∀ {n : ℕ},
  2 ≤ n →
    ∀ {L β σ τ : ℝ},
      0 < L →
        0 < β →
          0 < σ →
            0 < τ →
              τ < 1 →
                have v_b := Nonneg.mk (σ ^ 2) ⋯;
                have p_core :=
                  ((ProbabilityTheory.gaussianReal 0 v_b) (Set.Icc (-(L / 4)) (L / 4))).toReal;
                ∃ η₀ S S' E_opt,
                  0 < η₀ ∧
                    η₀ ≤ β / 2 ∧
                      DPTheory.HammingAdj S S' ∧
                        MeasurableSet E_opt ∧
                          ∀ (sel : (Fin n → Bool) → ℝ → ℝ ⊕ Unit),
                            (∀ (T : Fin n → Bool), Measurable (sel T)) →
                              (∀ (T : Fin n → Bool) (b w : ℝ),
                                  sel T b = Sum.inl w →
                                    ∀ (x : ℝ),
                                      DPTheory.Paper11.objPertEmpObj L β η₀ T w + b * w ≤
                                        DPTheory.Paper11.objPertEmpObj L β η₀ T x + b * x) →
                                (∀ (T : Fin n → Bool) (b w : ℝ),
                                    |b| < L / 2 →
                                      (∀ (x : ℝ),
                                          x ≠ w →
                                            DPTheory.Paper11.objPertEmpObj L β η₀ T w + b * w <
                                              DPTheory.Paper11.objPertEmpObj L β η₀ T x + b * x) →
                                        sel T b = Sum.inl w) →
                                  have M_sel := fun T =>
                                    MeasureTheory.Measure.map (sel T)
                                      (ProbabilityTheory.gaussianReal 0 v_b);
                                  (M_sel S') E_opt = 0 ∧
                                    p_core - τ ≤ ((M_sel S) E_opt).toReal ∧
                                      (τ < p_core →
                                        (∀ (ε : ℝ),
                                            ¬DPTheory.ProbPureDP M_sel DPTheory.HammingAdj ε) ∧
                                          ∀ (ε δ : ℝ),
                                            δ < p_core - τ →
                                              ¬DPTheory.ProbApproxDP M_sel DPTheory.HammingAdj ε δ)
```

### `DPTheory.Paper11.prop4_objpert_end_to_end` (`theorem`, L15985)

```lean
theorem DPTheory.Paper11.prop4_objpert_end_to_end :
∀ {n : ℕ},
  2 ≤ n →
    ∀ {L β σ τ : ℝ},
      0 < L →
        0 < β →
          0 < σ →
            0 < τ →
              τ < 1 →
                have v_b := Nonneg.mk (σ ^ 2) ⋯;
                have p_core :=
                  ((ProbabilityTheory.gaussianReal 0 v_b) (Set.Icc (-(L / 4)) (L / 4))).toReal;
                ∃ η₀ S S' E_opt,
                  0 < η₀ ∧
                    η₀ ≤ β / 2 ∧
                      DPTheory.HammingAdj S S' ∧
                        MeasurableSet E_opt ∧
                          (DPTheory.Paper11.objPertMech L β η₀ σ S') E_opt = 0 ∧
                            p_core - τ ≤ ((DPTheory.Paper11.objPertMech L β η₀ σ S) E_opt).toReal ∧
                              (τ < p_core →
                                (∀ (ε : ℝ),
                                    ¬DPTheory.ProbPureDP (DPTheory.Paper11.objPertMech L β η₀ σ)
                                        DPTheory.HammingAdj ε) ∧
                                  ∀ (ε δ : ℝ),
                                    δ < p_core - τ →
                                      ¬DPTheory.ProbApproxDP (DPTheory.Paper11.objPertMech L β η₀ σ)
                                          DPTheory.HammingAdj ε δ)
```

### `DPTheory.Paper11.gaussian_core_prob_gt_one_fifth` (`theorem`, L16040)

```lean
theorem DPTheory.Paper11.gaussian_core_prob_gt_one_fifth :
1 / 5 <
  ((ProbabilityTheory.gaussianReal 0 (Nonneg.mk ((1 / 4) ^ 2) ⋯))
      (Set.Icc (-(2 / 4)) (2 / 4))).toReal
```

### `DPTheory.Paper11.bump1D_hasDerivAt` (`theorem`, L16107)

```lean
theorem DPTheory.Paper11.bump1D_hasDerivAt :
∀ (c t : ℝ), HasDerivAt (DPTheory.Paper11.bump1D c) (DPTheory.Paper11.bump1DDeriv c t) t
```

## 3. Compiled Non-Vacuity Witnesses (7)

### `DPTheory.Paper11.witness_bool_huber_setup` (`theorem`, L16162)

```lean
theorem DPTheory.Paper11.witness_bool_huber_setup :
∀ (P : MeasureTheory.Measure Bool) [MeasureTheory.IsProbabilityMeasure P],
  have c₁ := DPTheory.Paper11.finToVec fun x => 1;
  have f := fun w b => DPTheory.Paper11.huberFunnel 1 1 (if b = true then c₁ else 0) w;
  have g := fun w b => DPTheory.Paper11.huberFunnelGrad 1 1 (if b = true then c₁ else 0) w;
  DPTheory.Paper11.IndividualSmoothLip f g 1 1 ∧
    (∀ (w : DPTheory.Paper11.Vec 1), Measurable (f w)) ∧
      MeasureTheory.Integrable (f 0) P ∧
        (∀ (w : DPTheory.Paper11.Vec 1), Measurable (g w)) ∧
          (∀ (w : DPTheory.Paper11.Vec 1) (b : Bool),
              HasFDerivAt (fun y => f y b) ((innerSL ℝ) (g w b)) w) ∧
            ∀ (w : DPTheory.Paper11.Vec 1),
              DPTheory.Paper11.popRisk P f 0 - DPTheory.Paper11.popRisk P f w ≤ 1
```

### `DPTheory.Paper11.witness_spider_privacy_and_iterations` (`theorem`, L16215)

```lean
theorem DPTheory.Paper11.witness_spider_privacy_and_iterations :
have hSL := ⋯;
let ρ_th := DPTheory.Paper11.spiderSqrtRhoPrime true 1 100 1 1 1 1 (1 / 10) ^ 2;
let u0 := DPTheory.Paper11.spiderX 1 100 / √ρ_th;
let K0 := DPTheory.Paper11.spiderK (DPTheory.Paper11.spiderM 1 1 1) u0;
let q0 := DPTheory.Paper11.spiderQ u0 K0;
let P_bool :=
  (DPTheory.Paper11.biasedBernPMF 0 DPTheory.Paper11.witness_spider_privacy_and_iterations._proof_2
      DPTheory.Paper11.witness_spider_privacy_and_iterations._proof_3).toMeasure;
have c₁ := DPTheory.Paper11.finToVec fun x => 1;
have g_b := fun w b => DPTheory.Paper11.huberFunnelGrad 1 1 (if b = true then c₁ else 0) w;
have hSL_b := ⋯;
1 / 100 < ρ_th ∧
  DPTheory.ProbZCDP
      (DPTheory.Paper11.spiderOutputMech true
        DPTheory.Paper11.witness_spider_privacy_and_iterations._proof_4 hSL)
      DPTheory.HammingAdj ρ_th ∧
    DPTheory.ProbApproxDP
        (DPTheory.Paper11.spiderOutputMech true
          DPTheory.Paper11.witness_spider_privacy_and_iterations._proof_4 hSL)
        DPTheory.HammingAdj 1 (1 / 10) ∧
      ↑(K0 * q0) < 4 / u0 ^ 2 ∧
        (∃ S,
            DPTheory.Paper11.empGrad (DPTheory.Paper11.huberOptGrad 1 (1 / 1)) S 0 ≠ 0 ∧
              ∫ (w : DPTheory.Paper11.Vec 1),
                  ‖DPTheory.Paper11.empGrad (DPTheory.Paper11.huberOptGrad 1 (1 / 1)) S
                      w‖ ∂DPTheory.Paper11.spiderActiveOutputMech
                    DPTheory.Paper11.witness_spider_privacy_and_iterations._proof_4 hSL K0 q0 ⋯ ⋯
                    (DPTheory.Paper11.spiderEta 1 q0 u0 K0)
                    (√(DPTheory.Paper11.spiderSigma1Sq K0 1 ρ_th 100))
                    (√(DPTheory.Paper11.spiderC2Sq K0 q0 1 ρ_th 100)) S ≤
                4 * 1 * DPTheory.Paper11.spiderM 1 1 1 ^ (1 / 3) * u0 ^ (2 / 3) + 2 * √3 * 1 * u0 +
                  √(2 *
                      ∫ (w : DPTheory.Paper11.Vec 1),
                        DPTheory.Paper11.normRiskDiff
                            (DPTheory.Paper11.huberFunnel 1 1
                              (DPTheory.Paper11.finToVec fun x => 1))
                            (DPTheory.Paper11.empRisk (DPTheory.Paper11.huberOptLoss 1 (1 / 1)) S) 0
                            w ^
                          2 ∂DPTheory.Paper11.spiderActiveEndpointMech
                          DPTheory.Paper11.witness_spider_privacy_and_iterations._proof_4 hSL K0 q0
                          (DPTheory.Paper11.spiderEta 1 q0 u0 K0)
                          (√(DPTheory.Paper11.spiderSigma1Sq K0 1 ρ_th 100))
                          (√(DPTheory.Paper11.spiderC2Sq K0 q0 1 ρ_th 100)) S)) ∧
          ∫ (S : Fin 100 → Bool),
              ∫ (w : DPTheory.Paper11.Vec 1),
                ‖DPTheory.Paper11.popGrad P_bool g_b
                    w‖ ∂DPTheory.Paper11.spiderOutputMech true
                  DPTheory.Paper11.witness_spider_privacy_and_iterations._proof_4 hSL_b
                  S ∂DPTheory.Paper11.sampleLaw 100 P_bool ≤
            3 * 1 / √100 + 12 * (1 * 1) ^ (1 / 5) * 1 ^ (3 / 5) * (√1 / 100) ^ (2 / 5) +
                  12 * 1 * (√1 / 100) ^ (1 / 2) +
                4 * 4 ^ (2 / 3) * (1 * 1 * 1) ^ (1 / 3) *
                  (√(1 * Real.log (1 / (1 / 10))) / (1 * 100)) ^ (2 / 3) +
              16 * 1 * (√(1 * Real.log (1 / (1 / 10))) / (1 * 100))
```

### `DPTheory.Paper11.witness_peeled_and_unified` (`theorem`, L16376)

```lean
theorem DPTheory.Paper11.witness_peeled_and_unified :
have hSL := ⋯;
have u := DPTheory.Paper11.spiderX 2 16 / √(1 / 4);
have η := DPTheory.Paper11.spiderEta 1 4 u 2;
have c2sq := DPTheory.Paper11.spiderC2Sq 2 4 1 (1 / 4) 16;
have R₀ := 6 * η * ↑(2 * 4) * 1;
have A := fun x => MeasureTheory.Measure.dirac 0;
have B := fun x => MeasureTheory.Measure.dirac 1;
have C := fun x => MeasureTheory.Measure.dirac 2;
let P_bool :=
  (DPTheory.Paper11.biasedBernPMF 0 DPTheory.Paper11.witness_spider_privacy_and_iterations._proof_2
      DPTheory.Paper11.witness_spider_privacy_and_iterations._proof_3).toMeasure;
have c₁ := DPTheory.Paper11.finToVec fun x => 1;
have g_b := fun w b => DPTheory.Paper11.huberFunnelGrad 1 1 (if b = true then c₁ else 0) w;
have hSL_b := ⋯;
η ^ 2 * c2sq * 2 = (4 - 1) / (4 * 4 ^ 2) ∧
  (∀ (S : Fin 16 → Option (DPTheory.Paper11.Vec 2)),
      ∫ (w : DPTheory.Paper11.Vec 2),
          ‖w‖ ^
            2 ∂DPTheory.Paper11.spiderActiveOutputMech
            DPTheory.Paper11.witness_peeled_and_unified._proof_1 hSL 2 4
            DPTheory.Paper11.witness_peeled_and_unified._proof_2
            DPTheory.Paper11.witness_peeled_and_unified._proof_3 η
            (√(DPTheory.Paper11.spiderSigma1Sq 2 1 (1 / 4) 16)) (√c2sq) S ≤
        R₀ ^ 2) ∧
    ∑ j ∈ Finset.range 4, (↑j + 4) / 2 ^ j ≤ 10 ∧
      (1 / 4 - 1) / 2 < -(1 / 3) ∧
        (1 / 2 - 2) / 5 < 1 / 2 * (1 / 2 / 2 + 1 / 4 - 1) ∧
          (DPTheory.Paper11.unifiedPublicSelector A B C 1 2 3 = A ∧
              DPTheory.Paper11.unifiedPublicSelector A B C 2 1 3 = B ∧
                DPTheory.Paper11.unifiedPublicSelector A B C 3 2 1 = C ∧
                  DPTheory.ProbApproxDP (DPTheory.Paper11.unifiedPublicSelector A B C 3 1 2)
                    (fun x x_1 => True) 1 (1 / 10)) ∧
            DPTheory.ProbApproxDP
                (DPTheory.Paper11.spiderOutputMech false
                  DPTheory.Paper11.witness_peeled_and_unified._proof_4 hSL_b)
                DPTheory.HammingAdj 1 (1 / 10) ∧
              ∫ (S : Fin 1 → Bool),
                  ∫ (w : DPTheory.Paper11.Vec 1),
                    ‖DPTheory.Paper11.popGrad P_bool g_b
                        w‖ ∂DPTheory.Paper11.spiderOutputMech false
                      DPTheory.Paper11.witness_peeled_and_unified._proof_4 hSL_b
                      S ∂DPTheory.Paper11.sampleLaw 1 P_bool ≤
                (5 * √2 * (√3 + 10) + √1300) * 1 * √(1 * Real.log (Real.exp 1 * 1) / 1) +
                    4 * 4 ^ (2 / 3) * (1 * 1 * 1) ^ (1 / 3) *
                      (√(1 * Real.log (1 / (1 / 10))) / (1 * 1)) ^ (2 / 3) +
                  8 * √3 * 1 * (√(1 * Real.log (1 / (1 / 10))) / (1 * 1))
```

### `DPTheory.Paper11.witness_pure_dp_and_corollary2` (`theorem`, L16467)

```lean
theorem DPTheory.Paper11.witness_pure_dp_and_corollary2 :
have P_bool :=
  (DPTheory.Paper11.biasedBernPMF 0 DPTheory.Paper11.witness_spider_privacy_and_iterations._proof_2
      DPTheory.Paper11.witness_spider_privacy_and_iterations._proof_3).toMeasure;
have c₁ := DPTheory.Paper11.finToVec fun x => 1;
have g_b := fun w b => DPTheory.Paper11.huberFunnelGrad 1 1 (if b = true then c₁ else 0) w;
have ℓ₀_s := Real.log (Real.exp 1 + 1 * 1 * 4 / (1 ^ 2 * 1));
have ε'_s := min 1 √(1 * ℓ₀_s / 4);
have f_sum := fun w u =>
  match u with
  | Sum.inl c => DPTheory.Paper11.huberFunnel 1 1 c w
  | Sum.inr PUnit.unit => 0;
have g_sum := fun w u =>
  match u with
  | Sum.inl c => DPTheory.Paper11.huberFunnelGrad 1 1 c w
  | Sum.inr PUnit.unit => 0;
have coinOut := fun S =>
  (PMF.map (fun t => if t = S 0 then 0 else EuclideanSpace.single 0 1)
      (DPTheory.Paper11.biasedBernPMF (1 / 2)
        DPTheory.Paper11.witness_pure_dp_and_corollary2._proof_3
        DPTheory.Paper11.witness_pure_dp_and_corollary2._proof_4)).toMeasure;
have P_plus :=
  (DPTheory.Paper11.biasedBernPMF (1 / 2) DPTheory.Paper11.witness_pure_dp_and_corollary2._proof_3
      DPTheory.Paper11.witness_pure_dp_and_corollary2._proof_4).toMeasure;
have P_minus :=
  (DPTheory.Paper11.biasedBernPMF (-(1 / 2))
      DPTheory.Paper11.witness_pure_dp_and_corollary2._proof_5
      DPTheory.Paper11.witness_pure_dp_and_corollary2._proof_6).toMeasure;
have f_stat := fun w b =>
  1 / 2 *
    DPTheory.Paper11.huberFunnel 1 1
      (if b = true then EuclideanSpace.single 0 1 else -EuclideanSpace.single 0 1) w;
have g_stat := fun w b =>
  (1 / 2) •
    DPTheory.Paper11.huberFunnelGrad 1 1
      (if b = true then EuclideanSpace.single 0 1 else -EuclideanSpace.single 0 1) w;
have combAlg := fun x x_1 x_2 x_3 =>
  (PMF.map (fun b => if b = true then c₁ else 0)
      (DPTheory.Paper11.biasedBernPMF 0
        DPTheory.Paper11.witness_spider_privacy_and_iterations._proof_2
        DPTheory.Paper11.witness_spider_privacy_and_iterations._proof_3)).toMeasure;
have p₄_c := min (1 / 8) (Real.log (4 + 1 * 16) / (16 * 16));
have r_priv_c := p₄_c * 1 / (8 * √2);
have r_stat_c := 1 / (16 * √2 * √16) * (1 - 1 / √3);
(∃ wstar, ‖wstar‖ ≤ 1 ∧ ‖DPTheory.Paper11.huberFunnelGrad 1 1 c₁ wstar‖ ≤ 2) ∧
  (DPTheory.ProbPureDP (DPTheory.Paper11.alg2ERM (DPTheory.Paper11.huberOptGrad 1 1) 1 1 1 1)
        DPTheory.HammingAdj 1 ∧
      ∀ (S : Fin 4 → Option (DPTheory.Paper11.Vec 1)),
        (∀ (w : DPTheory.Paper11.Vec 1),
            DPTheory.Paper11.empRisk (DPTheory.Paper11.huberOptLoss 1 1) S 0 -
                DPTheory.Paper11.empRisk (DPTheory.Paper11.huberOptLoss 1 1) S w ≤
              1) →
          ∫ (w : DPTheory.Paper11.Vec 1),
              ‖DPTheory.Paper11.empGrad (DPTheory.Paper11.huberOptGrad 1 1) S
                  w‖ ∂DPTheory.Paper11.alg2ERM (DPTheory.Paper11.huberOptGrad 1 1) 1 1 1 1 S ≤
            4 * 1 * 1 / (1 * 4) * (Real.log (1 + 1 * 1 * (1 * 4) ^ 2 / (8 * 1 ^ 2 * 1 ^ 2)) + 3)) ∧
    (DPTheory.ProbPureDP (DPTheory.Paper11.alg2SCO g_b 1 1 1 1) DPTheory.HammingAdj ε'_s ∧
        DPTheory.ProbPureDP (DPTheory.Paper11.alg2SCO g_b 1 1 1 1) DPTheory.HammingAdj 1 ∧
          (∀ (S S' : Fin 4 → Bool),
              DPTheory.HammingAdj S S' →
                InformationTheory.klDiv (DPTheory.Paper11.alg2SCO g_b 1 1 1 1 S)
                    (DPTheory.Paper11.alg2SCO g_b 1 1 1 1 S') ≤
                  ENNReal.ofReal (ε'_s ^ 2 / 2)) ∧
            ∫ (S : Fin 4 → Bool),
                ∫ (w : DPTheory.Paper11.Vec 1),
                  ‖DPTheory.Paper11.popGrad P_bool g_b
                      w‖ ∂DPTheory.Paper11.alg2SCO g_b 1 1 1 1
                    S ∂DPTheory.Paper11.sampleLaw 4 P_bool ≤
              23 * 1 * √(1 * ℓ₀_s / 4) +
                4 * 1 * 1 / (1 * 4) *
                  (Real.log (1 + 1 * 1 * (1 * 4) ^ 2 / (8 * 1 ^ 2 * 1 ^ 2)) + 3)) ∧
      (DPTheory.Paper11.IndividualSmoothLip (DPTheory.Paper11.huberOptLoss 1 1)
            (DPTheory.Paper11.huberOptGrad 1 1) 1 1 ∧
          ∃ S₀ S₁,
            DPTheory.HammingAdj S₀ S₁ ∧
              (∀ (w : DPTheory.Paper11.Vec 1),
                  DPTheory.Paper11.empRisk (DPTheory.Paper11.huberOptLoss 1 1) S₀ 0 -
                      DPTheory.Paper11.empRisk (DPTheory.Paper11.huberOptLoss 1 1) S₀ w ≤
                    1) ∧
                (∀ (w : DPTheory.Paper11.Vec 1),
                    DPTheory.Paper11.empRisk (DPTheory.Paper11.huberOptLoss 1 1) S₁ 0 -
                        DPTheory.Paper11.empRisk (DPTheory.Paper11.huberOptLoss 1 1) S₁ w ≤
                      1) ∧
                  ∀
                    (M_alg :
                      (Fin 4 → Option (DPTheory.Paper11.Vec 1)) →
                        MeasureTheory.Measure (DPTheory.Paper11.Vec 1)),
                    DPTheory.ProbPureDP M_alg DPTheory.HammingAdj 1 →
                      1 / (30 * √2 * Real.exp 1) ≤
                        max
                          (∫ (w : DPTheory.Paper11.Vec 1),
                            ‖DPTheory.Paper11.empGrad (DPTheory.Paper11.huberOptGrad 1 1) S₀
                                w‖ ∂M_alg S₀)
                          (∫ (w : DPTheory.Paper11.Vec 1),
                            ‖DPTheory.Paper11.empGrad (DPTheory.Paper11.huberOptGrad 1 1) S₁
                                w‖ ∂M_alg S₁)) ∧
        (∃ M S,
            0 < M ∧
              (∀ (j : Fin M) (w : DPTheory.Paper11.Vec 1),
                  DPTheory.Paper11.empRisk (DPTheory.Paper11.huberOptLoss 1 1) (S j) 0 -
                      DPTheory.Paper11.empRisk (DPTheory.Paper11.huberOptLoss 1 1) (S j) w ≤
                    1) ∧
                ∀
                  (M_alg :
                    (Fin 16 → Option (DPTheory.Paper11.Vec 1)) →
                      MeasureTheory.Measure (DPTheory.Paper11.Vec 1)),
                  DPTheory.ProbPureDP M_alg DPTheory.HammingAdj 1 →
                    ∃ j,
                      min (1 / 8) (Real.log (4 + 1 * 16) / (4 * 16)) * 1 / (4 * √2) ≤
                        ∫ (w : DPTheory.Paper11.Vec 1),
                          ‖DPTheory.Paper11.empGrad (DPTheory.Paper11.huberOptGrad 1 1) (S j)
                              w‖ ∂M_alg (S j)) ∧
          (DPTheory.Paper11.IndividualSmoothLip f_sum g_sum 1 1 ∧
              ∃ M P_fam,
                0 < M ∧
                  (∀ (j : Fin M), MeasureTheory.IsProbabilityMeasure (P_fam j)) ∧
                    (∀ (j : Fin M) (w : DPTheory.Paper11.Vec 1),
                        DPTheory.Paper11.popRisk (P_fam j) f_sum 0 -
                            DPTheory.Paper11.popRisk (P_fam j) f_sum w ≤
                          1) ∧
                      ∀
                        (M_alg :
                          (Fin 16 → DPTheory.Paper11.Vec 1 ⊕ Unit) →
                            MeasureTheory.Measure (DPTheory.Paper11.Vec 1)),
                        DPTheory.ProbPureDP M_alg DPTheory.HammingAdj 1 →
                          ∃ j,
                            min (1 / 8) (Real.log (4 + 1 * 16) / (16 * 16)) * 1 / (8 * √2) ≤
                              ∫ (S : Fin 16 → DPTheory.Paper11.Vec 1 ⊕ Unit),
                                ∫ (w : DPTheory.Paper11.Vec 1),
                                  ‖DPTheory.Paper11.popGrad (P_fam j) g_sum
                                      w‖ ∂M_alg S ∂DPTheory.Paper11.sampleLaw 16 (P_fam j)) ∧
            (DPTheory.Paper11.IndividualSmoothLip f_stat g_stat 1 1 ∧
                (∀ (w : DPTheory.Paper11.Vec 1),
                    DPTheory.Paper11.popRisk P_plus f_stat 0 -
                        DPTheory.Paper11.popRisk P_plus f_stat w ≤
                      1) ∧
                  (∀ (w : DPTheory.Paper11.Vec 1),
                      DPTheory.Paper11.popRisk P_minus f_stat 0 -
                          DPTheory.Paper11.popRisk P_minus f_stat w ≤
                        1) ∧
                    0 < 1 / (16 * √2) * (1 - 1 / √3) ∧
                      1 / (16 * √2) * (1 - 1 / √3) ≤
                        max
                          (∫ (S : Fin 1 → Bool),
                            ∫ (w : DPTheory.Paper11.Vec 1),
                              ‖DPTheory.Paper11.popGrad P_plus g_stat
                                  w‖ ∂coinOut S ∂DPTheory.Paper11.sampleLaw 1 P_plus)
                          (∫ (S : Fin 1 → Bool),
                            ∫ (w : DPTheory.Paper11.Vec 1),
                              ‖DPTheory.Paper11.popGrad P_minus g_stat
                                  w‖ ∂coinOut S ∂DPTheory.Paper11.sampleLaw 1 P_minus)) ∧
              (∃ Z x x_1 P,
                  ∃ (_ : MeasureTheory.IsProbabilityMeasure P),
                    ∃ f g,
                      DPTheory.Paper11.IndividualSmoothLip f g 1 1 ∧
                        (∀ (w : DPTheory.Paper11.Vec 1),
                            DPTheory.Paper11.popRisk P f 0 - DPTheory.Paper11.popRisk P f w ≤ 1) ∧
                          max r_priv_c r_stat_c ≤
                              ∫ (S : Fin 16 → Z),
                                ∫ (w : DPTheory.Paper11.Vec 1),
                                  ‖DPTheory.Paper11.popGrad P g
                                      w‖ ∂combAlg Z S ∂DPTheory.Paper11.sampleLaw 16 P ∧
                            1 / 2 * (r_priv_c + r_stat_c) ≤
                              ∫ (S : Fin 16 → Z),
                                ∫ (w : DPTheory.Paper11.Vec 1),
                                  ‖DPTheory.Paper11.popGrad P g
                                      w‖ ∂combAlg Z S ∂DPTheory.Paper11.sampleLaw 16 P) ∧
                max (√(2 / 10000)) (2 / (1 / 100 * 10000)) < (√2 / (1 / 100 * 10000)) ^ (2 / 3)
```

### `DPTheory.Paper11.witness_structural_barriers` (`theorem`, L16727)

```lean
theorem DPTheory.Paper11.witness_structural_barriers :
(∃ w₀star,
    DPTheory.ProbPureDP (fun x => MeasureTheory.Measure.dirac w₀star) (fun x x_1 => True) 0 ∧
      ‖w₀star‖ ≤ 1 ∧
        ‖DPTheory.Paper11.huberFunnelGrad 1 1 (DPTheory.Paper11.finToVec fun x => 1) w₀star‖ ≤ 1) ∧
  (∃ w₁star,
      DPTheory.ProbPureDP (fun x => MeasureTheory.Measure.dirac w₁star) (fun x x_1 => True) 0 ∧
        ‖w₁star‖ ≤ 1 ∧ ‖DPTheory.Paper11.finToVec fun x => 4 * w₁star.ofLp 0 ^ 3‖ ≤ 1) ∧
    ‖(5 / 8) •
              ((1 • DPTheory.Paper11.finToVec fun x => 1) +
                1 • DPTheory.Paper11.finToVec fun x => 1) +
            (3 / 8) •
              ((-1 • DPTheory.Paper11.finToVec fun x => 1) +
                -1 • DPTheory.Paper11.finToVec fun x => 1)‖ ≤
        2 * (1 / 4) ∧
      (∃ M_final gradFS,
          DPTheory.ProbZCDP M_final DPTheory.HammingAdj 1 ∧
            ∀ (S : Fin 2 → Bool),
              ∫ (w_fin : Fin 2 → ℝ), ‖gradFS S (DPTheory.Paper11.finToVec w_fin)‖ ∂M_final S ≤
                2 * 1 + 2 * 1 * √2 / (√1 * 2)) ∧
        ∃ η₀,
          0 < η₀ ∧
            η₀ ≤ 1 ∧
              DPTheory.Paper11.IndividualSmoothLip
                  (fun w b =>
                    if b = true then DPTheory.Paper11.objPertCosLoss 2 2 η₀ (w.ofLp 0)
                    else DPTheory.Paper11.huberWeakQuad 2 η₀ (w.ofLp 0))
                  (fun w b =>
                    DPTheory.Paper11.finToVec fun x =>
                      if b = true then
                        DPTheory.Paper11.huberWeakQuadDeriv 2 η₀ (w.ofLp 0) -
                          2 * (2 / (2 * 2)) / 2 * Real.sin (w.ofLp 0 / (2 / (2 * 2)))
                      else DPTheory.Paper11.huberWeakQuadDeriv 2 η₀ (w.ofLp 0))
                  2 2 ∧
                (∀ (ε : ℝ),
                    ¬DPTheory.ProbPureDP (DPTheory.Paper11.objPertMech 2 2 η₀ (1 / 4))
                        DPTheory.HammingAdj ε) ∧
                  ∀ (ε : ℝ),
                    ¬DPTheory.ProbApproxDP (DPTheory.Paper11.objPertMech 2 2 η₀ (1 / 4))
                        DPTheory.HammingAdj ε (1 / 10)
```

### `DPTheory.Paper11.witness_public_loss_minimax` (`theorem`, L17109)

```lean
theorem DPTheory.Paper11.witness_public_loss_minimax :
(∃ Z x f g,
    DPTheory.Paper11.IndividualSmoothLip f g 1 1 ∧
      ∀ (Alg : (Fin 1 → Z) → MeasureTheory.Measure (DPTheory.Paper11.Vec 1)),
        DPTheory.ProbPureDP Alg DPTheory.HammingAdj 1 →
          ∃ S,
            (∀ (w : DPTheory.Paper11.Vec 1),
                DPTheory.Paper11.empRisk f S 0 - DPTheory.Paper11.empRisk f S w ≤ 1) ∧
              1 / (30 * √2 * Real.exp 1) ≤
                ∫ (w : DPTheory.Paper11.Vec 1), ‖DPTheory.Paper11.empGrad g S w‖ ∂Alg S) ∧
  ∃ Z x x_1 f g,
    DPTheory.Paper11.IndividualSmoothLip f g 1 1 ∧
      ∀ (Alg : (Fin 1 → Z) → MeasureTheory.Measure (DPTheory.Paper11.Vec 1)),
        DPTheory.ProbPureDP Alg DPTheory.HammingAdj 1 →
          ∃ P,
            ∃ (_ : MeasureTheory.IsProbabilityMeasure P),
              (∀ (w : DPTheory.Paper11.Vec 1),
                  DPTheory.Paper11.popRisk P f 0 - DPTheory.Paper11.popRisk P f w ≤ 1) ∧
                1 / (16 * √2) * (1 - 1 / √3) ≤
                  ∫ (S : Fin 1 → Z),
                    ∫ (w : DPTheory.Paper11.Vec 1),
                      ‖DPTheory.Paper11.popGrad P g w‖ ∂Alg S ∂DPTheory.Paper11.sampleLaw 1 P
```

### `DPTheory.Paper11.witness_spider_counted_outputs` (`theorem`, L17137)

```lean
theorem DPTheory.Paper11.witness_spider_counted_outputs :
let P :=
  (DPTheory.Paper11.biasedBernPMF 0 DPTheory.Paper11.witness_spider_privacy_and_iterations._proof_2
      DPTheory.Paper11.witness_spider_privacy_and_iterations._proof_3).toMeasure;
have g := fun w b =>
  DPTheory.Paper11.huberFunnelGrad 1 1
    (if b = true then DPTheory.Paper11.finToVec fun x => 1 else 0) w;
have runs := fun b =>
  DPTheory.Paper11.spiderCountedOutput b
    DPTheory.Paper11.witness_spider_privacy_and_iterations._proof_4 ⋯;
have risk := fun b =>
  ∫ (S : Fin 100 → Bool),
    ∫ (w : DPTheory.Paper11.Vec 1),
      ‖DPTheory.Paper11.popGrad P g w‖ ∂(runs b).1 S ∂DPTheory.Paper11.sampleLaw 100 P;
(∀ (b : Bool),
    0 < (runs b).2 ∧
      (runs b).2 < 100 ^ 3 ∧ DPTheory.ProbApproxDP (runs b).1 DPTheory.HammingAdj 1 (1 / 10)) ∧
  risk true ≤
      3 * 1 / √↑100 + 12 * (1 * 1) ^ (1 / 5) * 1 ^ (3 / 5) * (√↑1 / ↑100) ^ (2 / 5) +
            12 * 1 * (√↑1 / ↑100) ^ (1 / 2) +
          4 * 4 ^ (2 / 3) * (1 * 1 * 1) ^ (1 / 3) *
            (√(↑1 * Real.log (1 / (1 / 10))) / (1 * ↑100)) ^ (2 / 3) +
        16 * 1 * (√(↑1 * Real.log (1 / (1 / 10))) / (1 * ↑100)) ∧
    risk false ≤
      (5 * √2 * (√3 + 10) + √1300) * 1 * √(↑1 * Real.log (Real.exp 1 * ↑100) / ↑100) +
          4 * 4 ^ (2 / 3) * (1 * 1 * 1) ^ (1 / 3) *
            (√(↑1 * Real.log (1 / (1 / 10))) / (1 * ↑100)) ^ (2 / 3) +
        8 * √3 * 1 * (√(↑1 * Real.log (1 / (1 / 10))) / (1 * ↑100))
```

## 4. Negative-Control / Anti-Gaming Theorems (5)

### `DPTheory.Paper11.prop4_objpert_unique_min_and_dp_failure` (`theorem`, L14912)

```lean
theorem DPTheory.Paper11.prop4_objpert_unique_min_and_dp_failure :
∀ {L η₀ b : ℝ},
  0 < L →
    0 < η₀ →
      |b| < L / 2 →
        have xstar := -b / η₀;
        ∀ (y : ℝ),
          y ≠ xstar →
            DPTheory.Paper11.huberWeakQuad L η₀ xstar + b * xstar <
              DPTheory.Paper11.huberWeakQuad L η₀ y + b * y
```

### `DPTheory.Paper11.prop4_support_separation_fails_dp` (`theorem`, L14964)

```lean
theorem DPTheory.Paper11.prop4_support_separation_fails_dp :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {M : α → MeasureTheory.Measure β}
  {Adj : α → α → Prop} {S S' : α},
  Adj S S' →
    ∀ {E : Set β},
      MeasurableSet E →
        (M S') E = 0 →
          ∀ {δ : ℝ},
            δ < ((M S) E).toReal →
              (M S) E ≠ ⊤ →
                ∀ (ε : ℝ),
                  ¬DPTheory.ProbApproxDP M Adj ε δ ∧
                    (0 < ((M S) E).toReal → ¬DPTheory.ProbPureDP M Adj ε)
```

### `DPTheory.Paper11.negcontrol_unnoised_empGrad_fails_all_dp` (`theorem`, L17038)

```lean
theorem DPTheory.Paper11.negcontrol_unnoised_empGrad_fails_all_dp :
have g := fun x b => if b = true then (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun x => 1 else 0;
have M := fun S => MeasureTheory.Measure.dirac (DPTheory.Paper11.empGrad g S 0);
(∀ (ε : ℝ), ¬DPTheory.ProbPureDP M DPTheory.HammingAdj ε) ∧
  (∀ (ε δ : ℝ), δ < 1 → ¬DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ) ∧
    ∀ (ρ : ℝ), ¬DPTheory.ProbZCDP M DPTheory.HammingAdj ρ
```

### `DPTheory.Paper11.negcontrol_unfloored_throttle_violates_floor` (`theorem`, L17085)

```lean
theorem DPTheory.Paper11.negcontrol_unfloored_throttle_violates_floor :
(√100 / 100) ^ (1 / 2) < √100 / 100 / ((1 / 100) ^ (1 / 5) * (√100 / 100) ^ (2 / 5))
```

### `DPTheory.Paper11.negcontrol_objpert_support_separation` (`theorem`, L17094)

```lean
theorem DPTheory.Paper11.negcontrol_objpert_support_separation :
∃ η₀,
  0 < η₀ ∧
    η₀ ≤ 1 ∧
      (∀ (ε : ℝ),
          ¬DPTheory.ProbPureDP (DPTheory.Paper11.objPertMech 2 2 η₀ (1 / 4)) DPTheory.HammingAdj
              ε) ∧
        ∀ (ε δ : ℝ),
          δ ≤ 1 / 10 →
            ¬DPTheory.ProbApproxDP (DPTheory.Paper11.objPertMech 2 2 η₀ (1 / 4)) DPTheory.HammingAdj
                ε δ
```

## 5. Index of Remaining Public Declarations (0)

_None._
