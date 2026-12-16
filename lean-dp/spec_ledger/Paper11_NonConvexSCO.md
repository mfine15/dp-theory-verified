# Kernel SpecAudit Ledger: `Paper11_NonConvexSCO.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/Paper11_NonConvexSCO.lean` |
| Module | `DPTheory.Papers.Paper11_NonConvexSCO` |
| SHA-256 | `6affd2889716088b0fea3890d9d76de59e488cb5e90533ed7a84637e5b05379b` |
| Line Count | 16,897 |
| Total Local Kernel Declarations | 819 |
| User-Visible Declarations | 286 (281 public, 5 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 0 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 48 / 48 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 5 |
| Negative-Control / Anti-Gaming Theorems | 5 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (63)

### `DPTheory.Paper11.gaussianVecMech` (`def`, L537)

```lean
def DPTheory.Paper11.gaussianVecMech :
{α : Type u_1} → {d : ℕ} → (α → Fin d → ℝ) → ℝ≥0 → α → MeasureTheory.Measure (Fin d → ℝ)
:=
fun {α} {d} q v x => MeasureTheory.Measure.pi fun i => ProbabilityTheory.gaussianReal (q x i) v
```

### `DPTheory.Paper11.Vec` (`abbrev`, L1162)

```lean
abbrev DPTheory.Paper11.Vec :
ℕ → Type
:=
fun d => EuclideanSpace ℝ (Fin d)
```

### `DPTheory.Paper11.IndividualSmoothLip` (`structure`, L1165)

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

### `DPTheory.Paper11.empRisk` (`def`, L1175)

```lean
def DPTheory.Paper11.empRisk :
{d n : ℕ} →
  {Z : Type u_1} → (DPTheory.Paper11.Vec d → Z → ℝ) → (Fin n → Z) → DPTheory.Paper11.Vec d → ℝ
:=
fun {d n} {Z} f S w => 1 / ↑n * ∑ i, f w (S i)
```

### `DPTheory.Paper11.empGrad` (`def`, L1179)

```lean
def DPTheory.Paper11.empGrad :
{d n : ℕ} →
  {Z : Type u_1} →
    (DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d) →
      (Fin n → Z) → DPTheory.Paper11.Vec d → DPTheory.Paper11.Vec d
:=
fun {d n} {Z} g S w => (1 / ↑n) • ∑ i, g w (S i)
```

### `DPTheory.Paper11.popRisk` (`def`, L1184)

```lean
def DPTheory.Paper11.popRisk :
{d : ℕ} →
  {Z : Type u_1} →
    [inst : MeasurableSpace Z] →
      MeasureTheory.Measure Z → (DPTheory.Paper11.Vec d → Z → ℝ) → DPTheory.Paper11.Vec d → ℝ
:=
fun {d} {Z} [MeasurableSpace Z] P f w => ∫ (z : Z), f w z ∂P
```

### `DPTheory.Paper11.popGrad` (`def`, L1189)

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

### `DPTheory.Paper11.sampleLaw` (`def`, L1194)

```lean
def DPTheory.Paper11.sampleLaw :
(n : ℕ) →
  {Z : Type u_1} →
    [inst : MeasurableSpace Z] → MeasureTheory.Measure Z → MeasureTheory.Measure (Fin n → Z)
:=
fun n {Z} [MeasurableSpace Z] P => MeasureTheory.Measure.pi fun x => P
```

### `DPTheory.Paper11.jointSampleOutputLaw` (`def`, L1203)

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
fun {n} {Z} {Ω} [MeasurableSpace Z] [MeasurableSpace Ω] P κ => DPTheory.Paper11.sampleLaw n P ⊗ₘ κ
```

### `DPTheory.Paper11.outputMarginalLaw` (`def`, L1216)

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

### `DPTheory.Paper11.prodSampleOutputLaw` (`def`, L1230)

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

### `DPTheory.Paper11.normRiskDiff` (`def`, L2823)

```lean
def DPTheory.Paper11.normRiskDiff :
{d : ℕ} →
  (DPTheory.Paper11.Vec d → ℝ) →
    (DPTheory.Paper11.Vec d → ℝ) → DPTheory.Paper11.Vec d → DPTheory.Paper11.Vec d → ℝ
:=
fun {d} F F_S w₀ w => if w = w₀ then 0 else (F_S w₀ - F_S w - (F w₀ - F w)) / ‖w - w₀‖
```

### `DPTheory.Paper11.stdGaussianVec` (`def`, L4008)

```lean
def DPTheory.Paper11.stdGaussianVec :
(d : ℕ) → MeasureTheory.Measure (Fin d → ℝ)
:=
fun d => MeasureTheory.Measure.pi fun x => ProbabilityTheory.gaussianReal 0 1
```

### `DPTheory.Paper11.affineGaussianKernel` (`def`, L4038)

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

### `DPTheory.Paper11.vecToFin` (`abbrev`, L4073)

```lean
abbrev DPTheory.Paper11.vecToFin :
{d : ℕ} → DPTheory.Paper11.Vec d → Fin d → ℝ
:=
fun {d} v i => v.ofLp i
```

### `DPTheory.Paper11.finToVec` (`abbrev`, L4076)

```lean
abbrev DPTheory.Paper11.finToVec :
{d : ℕ} → (Fin d → ℝ) → DPTheory.Paper11.Vec d
:=
fun {d} v => (WithLp.equiv 2 (Fin d → ℝ)).symm v
```

### `DPTheory.Paper11.spiderRho` (`def`, L4264)

```lean
def DPTheory.Paper11.spiderRho :
ℝ → ℝ → ℝ
:=
fun ε δ => ε ^ 2 / (8 * Real.log (2 / δ))
```

### `DPTheory.Paper11.spiderM` (`def`, L4266)

```lean
def DPTheory.Paper11.spiderM :
ℝ → ℝ → ℝ → ℝ
:=
fun L β Δ => β * Δ / L ^ 2
```

### `DPTheory.Paper11.spiderX` (`def`, L4267)

```lean
def DPTheory.Paper11.spiderX :
ℕ → ℕ → ℝ
:=
fun d n => √↑d / ↑n
```

### `DPTheory.Paper11.spiderSqrtRhoPrime` (`def`, L4269)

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

### `DPTheory.Paper11.spiderU` (`def`, L4279)

```lean
def DPTheory.Paper11.spiderU :
ℝ → ℝ → ℝ
:=
fun x sqrtRho' => x / sqrtRho'
```

### `DPTheory.Paper11.spiderK` (`def`, L4280)

```lean
def DPTheory.Paper11.spiderK :
ℝ → ℝ → ℕ
:=
fun m u => max 1 ⌈(m / u) ^ (2 / 3)⌉₊
```

### `DPTheory.Paper11.spiderQ` (`def`, L4281)

```lean
def DPTheory.Paper11.spiderQ :
ℝ → ℕ → ℕ
:=
fun u K => ⌈1 / (u * √↑K)⌉₊
```

### `DPTheory.Paper11.spiderEta` (`def`, L4282)

```lean
def DPTheory.Paper11.spiderEta :
ℝ → ℕ → ℝ → ℕ → ℝ
:=
fun β q u K => 1 / (4 * β * ↑q * u * √↑K)
```

### `DPTheory.Paper11.spiderSigma1Sq` (`def`, L4284)

```lean
def DPTheory.Paper11.spiderSigma1Sq :
ℕ → ℝ → ℝ → ℕ → ℝ
:=
fun K L ρ' n => 4 * ↑K * L ^ 2 / (ρ' * ↑n ^ 2)
```

### `DPTheory.Paper11.spiderC2Sq` (`def`, L4286)

```lean
def DPTheory.Paper11.spiderC2Sq :
ℕ → ℕ → ℝ → ℝ → ℕ → ℝ
:=
fun K q β ρ' n => 4 * ↑K * (↑q - 1) * β ^ 2 / (ρ' * ↑n ^ 2)
```

### `DPTheory.Paper11.spiderIterate` (`def`, L4289)

```lean
def DPTheory.Paper11.spiderIterate :
{d t : ℕ} → ℝ → (Fin t → Fin d → ℝ) → DPTheory.Paper11.Vec d
:=
fun {d t} η h => DPTheory.Paper11.finToVec fun i => -η * ∑ j, h j i
```

### `DPTheory.Paper11.spiderRoundMean` (`def`, L4301)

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

### `DPTheory.Paper11.spiderRoundSigma` (`def`, L4320)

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

### `DPTheory.Paper11.spiderStepKernel` (`def`, L4426)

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

### `DPTheory.Paper11.spiderTranscriptMech` (`def`, L4443)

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

### `DPTheory.Paper11.spiderPrefix` (`def`, L5519)

```lean
def DPTheory.Paper11.spiderPrefix :
{β : Type u_1} → {T : ℕ} → (t : ℕ) → t ≤ T → (Fin T → β) → Fin t → β
:=
fun {β} {T} t ht h j => h ⟨↑j, ⋯⟩
```

### `DPTheory.Paper11.spiderIterateAt` (`def`, L5563)

```lean
def DPTheory.Paper11.spiderIterateAt :
{d T : ℕ} → ℝ → (t : ℕ) → t ≤ T → (Fin T → Fin d → ℝ) → DPTheory.Paper11.Vec d
:=
fun {d T} η t ht h => DPTheory.Paper11.spiderIterate η (DPTheory.Paper11.spiderPrefix t ht h)
```

### `DPTheory.Paper11.spiderErrorAt` (`def`, L5568)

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

### `DPTheory.Paper11.spiderUniformIdx` (`def`, L5947)

```lean
def DPTheory.Paper11.spiderUniformIdx :
(T : ℕ) → 0 < T → MeasureTheory.Measure (Fin T)
:=
fun T hT => (PMF.ofFintype (fun x => (↑T)⁻¹) ⋯).toMeasure
```

### `DPTheory.Paper11.spiderActiveOutputMech` (`def`, L5958)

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

### `DPTheory.Paper11.spiderActiveEndpointMech` (`def`, L5969)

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

### `DPTheory.Paper11.spiderOutputMech` (`def`, L5999)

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

### `DPTheory.Paper11.spiderEndpointMech` (`def`, L6026)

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

### `DPTheory.Paper11.spiderStepJointKernel` (`def`, L6559)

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

### `DPTheory.Paper11.spiderTranscriptKernelAux` (`def`, L6580)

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

### `DPTheory.Paper11.spiderOutputKernel` (`def`, L6641)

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
    (DPTheory.Paper11.spiderTranscriptKernelAux hn hSL hg_meas q η σ₁ c₂ (K * q) ×ₖ
          ProbabilityTheory.Kernel.const (Fin n → Z)
            (DPTheory.Paper11.spiderUniformIdx (K * q) ⋯)).map
      fun p => DPTheory.Paper11.spiderIterateAt η ↑p.2 ⋯ p.1
```

### `DPTheory.Paper11.spiderEndpointKernel` (`def`, L6696)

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

### `DPTheory.Paper11.unifiedPublicSelector` (`def`, L7548)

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

### `DPTheory.Paper11.gradNormExpMechPMF` (`def`, L9738)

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

### `DPTheory.Paper11.contExpPartition` (`def`, L9761)

```lean
def DPTheory.Paper11.contExpPartition :
{d n : ℕ} →
  {Z : Type u_1} →
    MeasureTheory.Measure (DPTheory.Paper11.Vec d) →
      (DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d) → ℝ → ℝ → (Fin n → Z) → ℝ≥0∞
:=
fun {d n} {Z} μ g L ε' S =>
  ∫⁻ (w : DPTheory.Paper11.Vec d),
    ENNReal.ofReal (rexp (-(ε' * ↑n / (4 * L)) * ‖DPTheory.Paper11.empGrad g S w‖)) ∂μ
```

### `DPTheory.Paper11.contExpMechBall` (`def`, L9769)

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
    ENNReal.ofReal (rexp (-(ε' * ↑n / (4 * L)) * ‖DPTheory.Paper11.empGrad g S w‖)) /
      DPTheory.Paper11.contExpPartition μ g L ε' S
```

### `DPTheory.Paper11.huberFunnel` (`def`, L10135)

```lean
def DPTheory.Paper11.huberFunnel :
{d : ℕ} → ℝ → ℝ → DPTheory.Paper11.Vec d → DPTheory.Paper11.Vec d → ℝ
:=
fun {d} L' r₀ c w => L' * (√(‖w - c‖ ^ 2 + r₀ ^ 2) - r₀)
```

### `DPTheory.Paper11.huberFunnelGrad` (`def`, L10139)

```lean
def DPTheory.Paper11.huberFunnelGrad :
{d : ℕ} → ℝ → ℝ → DPTheory.Paper11.Vec d → DPTheory.Paper11.Vec d → DPTheory.Paper11.Vec d
:=
fun {d} L' r₀ c w => (L' / √(‖w - c‖ ^ 2 + r₀ ^ 2)) • (w - c)
```

### `DPTheory.Paper11.biasedBernPMF` (`def`, L10797)

```lean
def DPTheory.Paper11.biasedBernPMF :
(γ : ℝ) → -1 ≤ γ → γ ≤ 1 → PMF Bool
:=
fun γ hγ_lo hγ_hi =>
  PMF.ofFintype (fun b => ENNReal.ofReal (if b = true then (1 + γ) / 2 else (1 - γ) / 2)) ⋯
```

### `DPTheory.Paper11.alg2ERM` (`def`, L11286)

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
  DPTheory.Paper11.contExpMechBall (ℙ.restrict (Metric.closedBall 0 (R + r))) g L ε
```

### `DPTheory.Paper11.alg2SCO` (`def`, L11351)

```lean
def DPTheory.Paper11.alg2SCO :
{d n : ℕ} →
  {Z : Type u_1} →
    (DPTheory.Paper11.Vec d → Z → DPTheory.Paper11.Vec d) →
      ℝ → ℝ → ℝ → ℝ → (Fin n → Z) → MeasureTheory.Measure (DPTheory.Paper11.Vec d)
:=
fun {d n} {Z} g L β Δ ε =>
  have ℓ₀ := Real.log (rexp 1 + β * Δ * ↑n / (L ^ 2 * ↑d));
  have ε' := min ε √(↑d * ℓ₀ / ↑n);
  DPTheory.Paper11.alg2ERM g L β Δ ε'
```

### `DPTheory.Paper11.contExpMechBallKernel` (`def`, L11359)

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

### `DPTheory.Paper11.huberOptLoss` (`def`, L11646)

```lean
def DPTheory.Paper11.huberOptLoss :
{d : ℕ} → ℝ → ℝ → DPTheory.Paper11.Vec d → Option (DPTheory.Paper11.Vec d) → ℝ
:=
fun {d} L' r₀ w x =>
  match x with
  | none => 0
  | some c => DPTheory.Paper11.huberFunnel L' r₀ c w
```

### `DPTheory.Paper11.huberOptGrad` (`def`, L11653)

```lean
def DPTheory.Paper11.huberOptGrad :
{d : ℕ} → ℝ → ℝ → DPTheory.Paper11.Vec d → Option (DPTheory.Paper11.Vec d) → DPTheory.Paper11.Vec d
:=
fun {d} L' r₀ w x =>
  match x with
  | none => 0
  | some c => DPTheory.Paper11.huberFunnelGrad L' r₀ c w
```

### `DPTheory.Paper11.bernPMF` (`def`, L12253)

```lean
def DPTheory.Paper11.bernPMF :
(p : ℝ) → 0 ≤ p → p ≤ 1 → PMF Bool
:=
fun p hp0 hp1 => PMF.ofFintype (fun b => ENNReal.ofReal (if b = true then p else 1 - p)) ⋯
```

### `DPTheory.Paper11.huberWeakQuad` (`def`, L14356)

```lean
def DPTheory.Paper11.huberWeakQuad :
ℝ → ℝ → ℝ → ℝ
:=
fun L η₀ w =>
  have Rq := L / (2 * η₀);
  if |w| ≤ Rq then η₀ / 2 * w ^ 2 else L / 2 * (|w| - Rq / 2)
```

### `DPTheory.Paper11.huberWeakQuadDeriv` (`def`, L14361)

```lean
def DPTheory.Paper11.huberWeakQuadDeriv :
ℝ → ℝ → ℝ → ℝ
:=
fun L η₀ w =>
  have Rq := L / (2 * η₀);
  if w < -Rq then -(L / 2) else if Rq < w then L / 2 else η₀ * w
```

### `DPTheory.Paper11.objPertCosLoss` (`def`, L14366)

```lean
def DPTheory.Paper11.objPertCosLoss :
ℝ → ℝ → ℝ → ℝ → ℝ
:=
fun L β η₀ w =>
  have s := L / (2 * β);
  DPTheory.Paper11.huberWeakQuad L η₀ w + β * s ^ 2 / 2 * Real.cos (w / s)
```

### `DPTheory.Paper11.objPertEmpObj` (`def`, L14934)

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

### `DPTheory.Paper11.objPertMinVal` (`def`, L14938)

```lean
def DPTheory.Paper11.objPertMinVal :
(ℝ → ℝ) → ℝ → ℝ
:=
fun F b => sInf {y | ∀ (x : ℝ), F y + b * y ≤ F x + b * x}
```

### `DPTheory.Paper11.objPertSelect` (`def`, L14950)

```lean
def DPTheory.Paper11.objPertSelect :
{n : ℕ} → ℝ → ℝ → ℝ → (Fin n → Bool) → ℝ → ℝ ⊕ Unit
:=
fun {n} L β η₀ S b =>
  if |b| < L / 2 then
    Sum.inl (DPTheory.Paper11.objPertMinVal (DPTheory.Paper11.objPertEmpObj L β η₀ S) b)
  else Sum.inr ()
```

### `DPTheory.Paper11.objPertMech` (`def`, L14953)

```lean
def DPTheory.Paper11.objPertMech :
{n : ℕ} → ℝ → ℝ → ℝ → ℝ → (Fin n → Bool) → MeasureTheory.Measure (ℝ ⊕ Unit)
:=
fun {n} L β η₀ σ S =>
  MeasureTheory.Measure.map (DPTheory.Paper11.objPertSelect L β η₀ S)
    (ProbabilityTheory.gaussianReal 0 (Nonneg.mk (σ ^ 2) ⋯))
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (24)

### `DPTheory.Paper11.theorem1_throttled_explicit_eps_delta` (`theorem`, L5250)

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

### `DPTheory.Paper11.theorem1_throttled_population_rate` (`theorem`, L6761)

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

### `DPTheory.Paper11.theorem2_peeled_full_budget` (`theorem`, L7450)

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
                            E_gen ≤ C_g * L * √(↑d * Real.log (rexp 1 * ↑n) / ↑n) →
                              E_Y2 ≤ C_y * L ^ 2 * ↑d * Real.log (rexp 1 * ↑n) / ↑n →
                                (have m := DPTheory.Paper11.spiderM L β Δ;
                                  have u :=
                                    DPTheory.Paper11.spiderX d n /
                                      √(DPTheory.Paper11.spiderRho ε δ);
                                  E_emp ≤
                                    4 * L * m ^ (1 / 3) * u ^ (2 / 3) + 2 * √3 * L * u +
                                      √(2 * E_Y2)) →
                                  E_pop ≤
                                    (C_g + √(2 * C_y)) * L * √(↑d * Real.log (rexp 1 * ↑n) / ↑n) +
                                        4 * 4 ^ (2 / 3) * (β * Δ * L) ^ (1 / 3) *
                                          (√(↑d * Real.log (1 / δ)) / (ε * ↑n)) ^ (2 / 3) +
                                      8 * √3 * L * (√(↑d * Real.log (1 / δ)) / (ε * ↑n))
```

### `DPTheory.Paper11.corollary1_public_selector` (`theorem`, L7555)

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

### `DPTheory.Paper11.theorem2_peeled_full_budget_output` (`theorem`, L9129)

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
                                          √(↑d * Real.log (rexp 1 * ↑n) / ↑n) +
                                        4 * 4 ^ (2 / 3) * (β * Δ * L) ^ (1 / 3) *
                                          (√(↑d * Real.log (1 / δ)) / (ε * ↑n)) ^ (2 / 3) +
                                      8 * √3 * L * (√(↑d * Real.log (1 / δ)) / (ε * ↑n))
```

### `DPTheory.Paper11.theorem3_upper_bounds_algebra` (`theorem`, L10006)

```lean
theorem DPTheory.Paper11.theorem3_upper_bounds_algebra :
∀ {d n : ℕ} {L β Δ ε : ℝ},
  0 < d →
    0 < n →
      0 < L →
        0 < β →
          0 < Δ →
            0 < ε →
              have ℓ₀ := Real.log (rexp 1 + β * Δ * ↑n / (L ^ 2 * ↑d));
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

### `DPTheory.Paper11.theorem3_part3_erm_packing_lower_bound` (`theorem`, L10391)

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

### `DPTheory.Paper11.theorem3_part3_erm_small_n_lower_bound` (`theorem`, L10567)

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
                  Disjoint E₁ E₂ → rexp (-1) ≤ ((M_alg S₁) E₁ᶜ).toReal + ((M_alg S₂) E₂ᶜ).toReal
```

### `DPTheory.Paper11.theorem3_part3_sco_packing_contradiction` (`theorem`, L10605)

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
                        ∃ j, q j ≤ 1 / 2 * rexp (-4 * ε * p₄ * ↑n)
```

### `DPTheory.Paper11.theorem3_part3_huber_1d_separation` (`theorem`, L10684)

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

### `DPTheory.Paper11.theorem3_part1_erm_upper_bound` (`theorem`, L11294)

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

### `DPTheory.Paper11.theorem3_part2_sco_upper_bound` (`theorem`, L11400)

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
                            have ℓ₀ := Real.log (rexp 1 + β * Δ * ↑n / (L ^ 2 * ↑d));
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

### `DPTheory.Paper11.theorem3_part3_erm_lower_bound_ge16` (`theorem`, L11915)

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

### `DPTheory.Paper11.theorem3_part3_erm_lower_bound_small_n` (`theorem`, L12076)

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
                                  L' / (30 * √2 * rexp 1) ≤
                                    max
                                      (∫ (w : DPTheory.Paper11.Vec d),
                                        ‖DPTheory.Paper11.empGrad g S₁ w‖ ∂M_alg S₁)
                                      (∫ (w : DPTheory.Paper11.Vec d),
                                        ‖DPTheory.Paper11.empGrad g S₂ w‖ ∂M_alg S₂)
```

### `DPTheory.Paper11.theorem3_part3_sco_privacy_lower_bound` (`theorem`, L12260)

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

### `DPTheory.Paper11.theorem3_part3_sco_privacy_lower_bound_sampleLaw` (`theorem`, L12517)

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

### `DPTheory.Paper11.theorem3_part3_sco_statistical_lower_bound` (`theorem`, L12712)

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

### `DPTheory.Paper11.theorem3_part3_sco_combined_lower_bound` (`theorem`, L13189)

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

### `DPTheory.Paper11.prop1_no_needle_in_haystack` (`theorem`, L13247)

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

### `DPTheory.Paper11.prop1_no_needle_in_haystack_locally_lipschitz` (`theorem`, L13389)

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

### `DPTheory.Paper11.prop1_no_needle_in_haystack_sharp` (`theorem`, L13649)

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

### `DPTheory.Paper11.prop3_one_step_denoising_probZCDP` (`theorem`, L14260)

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
                                        (M_T S ⊗ₘ K_grad S);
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

### `DPTheory.Paper11.prop4_objpert_any_selector` (`theorem`, L15434)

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

### `DPTheory.Paper11.prop4_objpert_end_to_end` (`theorem`, L15673)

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

## 3. Compiled Non-Vacuity Witnesses (5)

### `DPTheory.Paper11.witness_bool_huber_setup` (`theorem`, L15850)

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

### `DPTheory.Paper11.witness_spider_privacy_and_iterations` (`theorem`, L15903)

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

### `DPTheory.Paper11.witness_peeled_and_unified` (`theorem`, L16064)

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
                (5 * √2 * (√3 + 10) + √1300) * 1 * √(1 * Real.log (rexp 1 * 1) / 1) +
                    4 * 4 ^ (2 / 3) * (1 * 1 * 1) ^ (1 / 3) *
                      (√(1 * Real.log (1 / (1 / 10))) / (1 * 1)) ^ (2 / 3) +
                  8 * √3 * 1 * (√(1 * Real.log (1 / (1 / 10))) / (1 * 1))
```

### `DPTheory.Paper11.witness_pure_dp_and_corollary2` (`theorem`, L16155)

```lean
theorem DPTheory.Paper11.witness_pure_dp_and_corollary2 :
have P_bool :=
  (DPTheory.Paper11.biasedBernPMF 0 DPTheory.Paper11.witness_spider_privacy_and_iterations._proof_2
      DPTheory.Paper11.witness_spider_privacy_and_iterations._proof_3).toMeasure;
have c₁ := DPTheory.Paper11.finToVec fun x => 1;
have g_b := fun w b => DPTheory.Paper11.huberFunnelGrad 1 1 (if b = true then c₁ else 0) w;
have ℓ₀_s := Real.log (rexp 1 + 1 * 1 * 4 / (1 ^ 2 * 1));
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
                      1 / (30 * √2 * rexp 1) ≤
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

### `DPTheory.Paper11.witness_structural_barriers` (`theorem`, L16415)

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

## 4. Negative-Control / Anti-Gaming Theorems (5)

### `DPTheory.Paper11.prop4_objpert_unique_min_and_dp_failure` (`theorem`, L14600)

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

### `DPTheory.Paper11.prop4_support_separation_fails_dp` (`theorem`, L14652)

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
              (M S) E ≠ ∞ →
                ∀ (ε : ℝ),
                  ¬DPTheory.ProbApproxDP M Adj ε δ ∧
                    (0 < ((M S) E).toReal → ¬DPTheory.ProbPureDP M Adj ε)
```

### `DPTheory.Paper11.negcontrol_unnoised_empGrad_fails_all_dp` (`theorem`, L16726)

```lean
theorem DPTheory.Paper11.negcontrol_unnoised_empGrad_fails_all_dp :
have g := fun x b => if b = true then (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun x => 1 else 0;
have M := fun S => MeasureTheory.Measure.dirac (DPTheory.Paper11.empGrad g S 0);
(∀ (ε : ℝ), ¬DPTheory.ProbPureDP M DPTheory.HammingAdj ε) ∧
  (∀ (ε δ : ℝ), δ < 1 → ¬DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ) ∧
    ∀ (ρ : ℝ), ¬DPTheory.ProbZCDP M DPTheory.HammingAdj ρ
```

### `DPTheory.Paper11.negcontrol_unfloored_throttle_violates_floor` (`theorem`, L16773)

```lean
theorem DPTheory.Paper11.negcontrol_unfloored_throttle_violates_floor :
(√100 / 100) ^ (1 / 2) < √100 / 100 / ((1 / 100) ^ (1 / 5) * (√100 / 100) ^ (2 / 5))
```

### `DPTheory.Paper11.negcontrol_objpert_support_separation` (`theorem`, L16782)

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

## 5. Index of Remaining Public Declarations (184)

| Line | Kind | Declaration |
|---:|---|---|
| L128 | `theorem` | `DPTheory.Paper11.epsDeltaClose_of_renyiDiv_le` |
| L249 | `theorem` | `DPTheory.Paper11.probZCDP_to_probApproxDP` |
| L287 | `theorem` | `DPTheory.Paper11.zcdp_rho_calibration` |
| L359 | `theorem` | `DPTheory.Paper11.probZCDP_to_probApproxDP_calibrated` |
| L425 | `theorem` | `DPTheory.Paper11.renyiDiv_pi_le_sum` |
| L544 | `theorem` | `DPTheory.Paper11.instIsProbabilityMeasureGaussianVecMech` |
| L548 | `theorem` | `DPTheory.Paper11.gaussianVecMech_probZCDP` |
| L576 | `theorem` | `DPTheory.Paper11.const_probZCDP` |
| L583 | `theorem` | `DPTheory.Paper11.renyiDiv_le_iff_moment_le` |
| L633 | `theorem` | `DPTheory.Paper11.renyiDiv_compProd_le` |
| L693 | `theorem` | `DPTheory.Paper11.renyiDiv_map_le` |
| L853 | `theorem` | `DPTheory.Paper11.probZCDP_postprocess_map` |
| L861 | `theorem` | `DPTheory.Paper11.probZCDP_adaptive_compProd` |
| L877 | `theorem` | `DPTheory.Paper11.probZCDP_adaptive_pi` |
| L896 | `theorem` | `DPTheory.Paper11.klDiv_le_of_forall_renyiDiv_le` |
| L1074 | `theorem` | `DPTheory.Paper11.klDiv_le_of_probZCDP` |
| L1082 | `theorem` | `DPTheory.Paper11.donsker_varadhan_ineq` |
| L1199 | `theorem` | `DPTheory.Paper11.instIsProbabilityMeasureSampleLaw` |
| L1209 | `theorem` | `DPTheory.Paper11.instIsProbabilityMeasureJointSampleOutputLaw` |
| L1222 | `theorem` | `DPTheory.Paper11.instIsProbabilityMeasureOutputMarginalLaw` |
| L1236 | `theorem` | `DPTheory.Paper11.instIsProbabilityMeasureProdSampleOutputLaw` |
| L1243 | `theorem` | `DPTheory.Paper11.measurable_of_continuous_of_measurable` |
| L1300 | `theorem` | `DPTheory.Paper11.popGrad_norm_le` |
| L1314 | `theorem` | `DPTheory.Paper11.popGrad_lip` |
| L1332 | `theorem` | `DPTheory.Paper11.popGrad_continuous` |
| L1348 | `theorem` | `DPTheory.Paper11.popRisk_lip` |
| L1369 | `theorem` | `DPTheory.Paper11.popRisk_continuous` |
| L1385 | `theorem` | `DPTheory.Paper11.popRisk_hasFDerivAt` |
| L1420 | `theorem` | `DPTheory.Paper11.empGrad_norm_le` |
| L1436 | `theorem` | `DPTheory.Paper11.empGrad_lip` |
| L1452 | `theorem` | `DPTheory.Paper11.empGrad_continuous` |
| L1465 | `theorem` | `DPTheory.Paper11.empRisk_descent` |
| L1486 | `theorem` | `DPTheory.Paper11.hammingAdj_exists_single_diff` |
| L1504 | `theorem` | `DPTheory.Paper11.empGrad_sensitivity` |
| L1531 | `theorem` | `DPTheory.Paper11.empGradDiff_sensitivity` |
| L1568 | `theorem` | `DPTheory.Paper11.kl_convex_second_arg_fin` |
| L1633 | `theorem` | `DPTheory.Paper11.klDiv_compProd_right_le` |
| L1680 | `theorem` | `DPTheory.Paper11.fact1_klDiv_joint_prod` |
| L1965 | `theorem` | `DPTheory.Paper11.fact1_zcdp_mutual_info` |
| L1989 | `theorem` | `DPTheory.Paper11.fact1_zcdp_mutual_info_fin` |
| L2599 | `theorem` | `DPTheory.Paper11.hilbert_avg_variance_bound` |
| L2722 | `theorem` | `DPTheory.Paper11.lemma1a_bounded_diff` |
| L2736 | `theorem` | `DPTheory.Paper11.lemma1a_gradient_generalization` |
| L2827 | `theorem` | `DPTheory.Paper11.lemma1b_part_a_pointwise` |
| L2900 | `theorem` | `DPTheory.Paper11.lemma1b_slope_bounded` |
| L2909 | `theorem` | `DPTheory.Paper11.normRiskDiff_abs_le` |
| L2938 | `theorem` | `DPTheory.Paper11.lemma1b_part_b_second_moment` |
| L2978 | `theorem` | `DPTheory.Paper11.lemma1b_gaussian_mgf_const` |
| L2995 | `theorem` | `DPTheory.Paper11.appendixA1_sharpened_second_moment` |
| L3048 | `theorem` | `DPTheory.Paper11.hilbert_avg_variance_bound_iid` |
| L3160 | `theorem` | `DPTheory.Paper11.fact1_zcdp_klDiv_joint_prod_fin` |
| L3247 | `theorem` | `DPTheory.Paper11.mcdiarmid_hasSubgaussianMGF` |
| L3464 | `theorem` | `DPTheory.Paper11.integral_exp_sq_le_of_hasSubgaussianMGF` |
| L3563 | `theorem` | `DPTheory.Paper11.normRiskDiff_hasSubgaussianMGF` |
| L3674 | `theorem` | `DPTheory.Paper11.lemma1a_learning_model` |
| L3768 | `theorem` | `DPTheory.Paper11.lemma1b_learning_model` |
| L3869 | `theorem` | `DPTheory.Paper11.appendixA1_learning_model` |
| L4012 | `theorem` | `DPTheory.Paper11.instIsProbabilityMeasureStdGaussianVec` |
| L4016 | `theorem` | `DPTheory.Paper11.stdGaussianVec_map_affine` |
| L4062 | `theorem` | `DPTheory.Paper11.instIsMarkovKernelAffineGaussianKernel` |
| L4079 | `theorem` | `DPTheory.Paper11.finToVec_norm_sq` |
| L4085 | `theorem` | `DPTheory.Paper11.vec_norm_sq_eq_sum` |
| L4093 | `theorem` | `DPTheory.Paper11.stdGaussianVec_coord_integrable` |
| L4100 | `theorem` | `DPTheory.Paper11.stdGaussianVec_coord_sq_integrable` |
| L4107 | `theorem` | `DPTheory.Paper11.stdGaussianVec_coord_mean` |
| L4116 | `theorem` | `DPTheory.Paper11.stdGaussianVec_coord_sq` |
| L4130 | `theorem` | `DPTheory.Paper11.stdGaussianVec_norm_sq_integrable` |
| L4136 | `theorem` | `DPTheory.Paper11.stdGaussianVec_norm_sq` |
| L4143 | `theorem` | `DPTheory.Paper11.stdGaussianVec_norm_integrable` |
| L4152 | `theorem` | `DPTheory.Paper11.stdGaussianVec_norm_le_sqrt_d` |
| L4178 | `theorem` | `DPTheory.Paper11.affineGaussian_second_moment` |
| L4294 | `theorem` | `DPTheory.Paper11.spiderIterate_measurable` |
| L4333 | `theorem` | `DPTheory.Paper11.spiderRoundSigma_measurable` |
| L4376 | `theorem` | `DPTheory.Paper11.spiderRoundMean_measurable` |
| L4436 | `theorem` | `DPTheory.Paper11.instIsMarkovKernelSpiderStep` |
| L4452 | `theorem` | `DPTheory.Paper11.instIsProbabilityMeasureSpiderTranscriptMech` |
| L4459 | `theorem` | `DPTheory.Paper11.spiderTranscriptMech_probZCDP` |
| L4670 | `theorem` | `DPTheory.Paper11.spiderTranscriptMech_probApproxDP` |
| L4684 | `theorem` | `DPTheory.Paper11.spider_iteration_bound` |
| L4787 | `theorem` | `DPTheory.Paper11.spider_smoothness_step_identity` |
| L4801 | `theorem` | `DPTheory.Paper11.spider_step_coeff_nonpos` |
| L4844 | `theorem` | `DPTheory.Paper11.spider_error_sum_bound` |
| L4931 | `theorem` | `DPTheory.Paper11.spider_master_empirical_bound` |
| L5078 | `theorem` | `DPTheory.Paper11.spider_pop_tradeoff_rhoprime` |
| L5157 | `theorem` | `DPTheory.Paper11.theorem1_throttled_explicit_rho` |
| L5335 | `theorem` | `DPTheory.Paper11.theorem1_floor_dominated` |
| L5358 | `theorem` | `DPTheory.Paper11.appendixA2_unfloored_throttle_blowup` |
| L5393 | `theorem` | `DPTheory.Paper11.appendixA3_quad_reg_geomean` |
| L5429 | `theorem` | `DPTheory.Paper11.appendixA3_quad_reg_min_over_D` |
| L5523 | `theorem` | `DPTheory.Paper11.spiderPrefix_measurable` |
| L5529 | `theorem` | `DPTheory.Paper11.adaptivePi_map_prefix` |
| L5574 | `theorem` | `DPTheory.Paper11.spiderIterateAt_measurable` |
| L5579 | `theorem` | `DPTheory.Paper11.spiderErrorAt_measurable` |
| L5586 | `theorem` | `DPTheory.Paper11.spiderIterateAt_succ_sub` |
| L5598 | `theorem` | `DPTheory.Paper11.spiderTranscriptMech_moments_rec` |
| L5907 | `theorem` | `DPTheory.Paper11.spiderTranscriptMech_error_variance_closed` |
| L5953 | `theorem` | `DPTheory.Paper11.instIsProbabilityMeasureSpiderUniformIdx` |
| L5976 | `theorem` | `DPTheory.Paper11.spiderActiveOutput_map_measurable` |
| L5980 | `theorem` | `DPTheory.Paper11.instIsProbabilityMeasureSpiderActiveOutputMech` |
| L5989 | `theorem` | `DPTheory.Paper11.instIsProbabilityMeasureSpiderActiveEndpointMech` |
| L6045 | `theorem` | `DPTheory.Paper11.spiderActiveOutputMech_probZCDP` |
| L6069 | `theorem` | `DPTheory.Paper11.spiderOutputMech_probZCDP_and_probApproxDP` |
| L6109 | `theorem` | `DPTheory.Paper11.spiderEndpointMech_probZCDP_and_probApproxDP` |
| L6163 | `theorem` | `DPTheory.Paper11.spiderActiveOutputMech_integral_eq` |
| L6205 | `theorem` | `DPTheory.Paper11.spiderActiveOutputMech_empirical_utility` |
| L6520 | `theorem` | `DPTheory.Paper11.spiderRoundMean_joint_measurable` |
| L6572 | `theorem` | `DPTheory.Paper11.instIsMarkovKernelSpiderStepJoint` |
| L6596 | `theorem` | `DPTheory.Paper11.spiderSnoc_measurable` |
| L6610 | `theorem` | `DPTheory.Paper11.instIsMarkovKernelSpiderTranscriptAux` |
| L6624 | `theorem` | `DPTheory.Paper11.spiderTranscriptKernelAux_apply` |
| L6669 | `theorem` | `DPTheory.Paper11.spiderOutputKernel_apply` |
| L6683 | `theorem` | `DPTheory.Paper11.instIsMarkovKernelSpiderOutput` |
| L6717 | `theorem` | `DPTheory.Paper11.spiderEndpointKernel_apply` |
| L6739 | `theorem` | `DPTheory.Paper11.instIsMarkovKernelSpiderEndpoint` |
| L7072 | `theorem` | `DPTheory.Paper11.peeled_eta_c2_cancel` |
| L7102 | `theorem` | `DPTheory.Paper11.peeled_velocity_second_moment_induction` |
| L7138 | `theorem` | `DPTheory.Paper11.peeled_iterate_radius_bound` |
| L7232 | `theorem` | `DPTheory.Paper11.peeled_net_entropy_bound` |
| L7254 | `theorem` | `DPTheory.Paper11.peeled_ZR_moments` |
| L7344 | `theorem` | `DPTheory.Paper11.peeled_shell_log_bound` |
| L7389 | `theorem` | `DPTheory.Paper11.peeled_dyadic_series_bounds` |
| L7422 | `theorem` | `DPTheory.Paper11.peeled_normRiskDiff_le_ballSup` |
| L7526 | `theorem` | `DPTheory.Paper11.corollary1_unified_regime_dominance` |
| L7575 | `theorem` | `DPTheory.Paper11.spiderTranscriptMech_iterate_second_moment` |
| L7792 | `def` | `DPTheory.Paper11.ballGradSup` |
| L7797 | `theorem` | `DPTheory.Paper11.ballGradSup_bddAbove` |
| L7806 | `theorem` | `DPTheory.Paper11.norm_grad_sub_le_ballGradSup` |
| L7814 | `theorem` | `DPTheory.Paper11.ballGradSup_nonneg` |
| L7822 | `theorem` | `DPTheory.Paper11.ballGradSup_le_net` |
| L7861 | `theorem` | `DPTheory.Paper11.exists_euclidean_net` |
| L7978 | `theorem` | `DPTheory.Paper11.max_subgaussian_moments_2_4` |
| L8272 | `theorem` | `DPTheory.Paper11.ballGradSup_measurable` |
| L8332 | `theorem` | `DPTheory.Paper11.ballGradSup_moments_uncond` |
| L8695 | `theorem` | `DPTheory.Paper11.segment_ftc_emp_pop` |
| L8746 | `def` | `DPTheory.Paper11.dyadicShell` |
| L8753 | `theorem` | `DPTheory.Paper11.dyadicShell_measurable` |
| L8760 | `theorem` | `DPTheory.Paper11.dyadicShell_pairwise_disjoint` |
| L8781 | `theorem` | `DPTheory.Paper11.dyadicShell_iUnion_eq_univ` |
| L8809 | `theorem` | `DPTheory.Paper11.dyadicShell_markov_prob` |
| L8840 | `theorem` | `DPTheory.Paper11.peeled_dyadic_tsum_bounds` |
| L8856 | `theorem` | `DPTheory.Paper11.setIntegral_le_sqrt_mul_sqrt_measure` |
| L8918 | `theorem` | `DPTheory.Paper11.peeled_shell_recombination` |
| L9704 | `theorem` | `DPTheory.Paper11.theorem3_quadratic_localization` |
| L9744 | `theorem` | `DPTheory.Paper11.gradNormExpMechPMF_probPureDP` |
| L9776 | `theorem` | `DPTheory.Paper11.contExpPartition_pos_ne_top` |
| L9805 | `theorem` | `DPTheory.Paper11.contExpMechBall_probPureDP` |
| L9914 | `theorem` | `DPTheory.Paper11.contExpMechBall_tail` |
| L10117 | `theorem` | `DPTheory.Paper11.theorem3_erm_log_tightness` |
| L10143 | `theorem` | `DPTheory.Paper11.huberFunnel_properties` |
| L10229 | `theorem` | `DPTheory.Paper11.log_le_two_div_exp_sqrt` |
| L10237 | `theorem` | `DPTheory.Paper11.theorem3_unified_packing_ineq` |
| L10807 | `theorem` | `DPTheory.Paper11.theorem3_part3_statistical_le_cam` |
| L10946 | `theorem` | `DPTheory.Paper11.corollary2_refutation_inequalities` |
| L11027 | `theorem` | `DPTheory.Paper11.corollary2_combined_sco_refutation` |
| L11045 | `theorem` | `DPTheory.Paper11.theorem3_quadratic_localization_exists` |
| L11109 | `theorem` | `DPTheory.Paper11.closedBall_volume_ratio` |
| L11155 | `theorem` | `DPTheory.Paper11.integral_le_of_exp_tail` |
| L11232 | `theorem` | `DPTheory.Paper11.contExpMechBall_expected_grad_norm` |
| L11392 | `theorem` | `DPTheory.Paper11.contExpMechBallKernel_isMarkov` |
| L11623 | `theorem` | `DPTheory.Paper11.huberFunnel_hasFDerivAt` |
| L11657 | `theorem` | `DPTheory.Paper11.huberOpt_smoothLip` |
| L11777 | `theorem` | `DPTheory.Paper11.exists_euclidean_packing` |
| L13307 | `theorem` | `DPTheory.Paper11.locallyLipschitz_lipschitzOn_of_isCompact` |
| L13812 | `theorem` | `DPTheory.Paper11.prop2_linear_fingerprinting_collapse` |
| L13922 | `theorem` | `DPTheory.Paper11.prop2_linear_fingerprinting_diff` |
| L13985 | `theorem` | `DPTheory.Paper11.prop3_one_step_denoising_collapse` |
| L14066 | `theorem` | `DPTheory.Paper11.empGrad_add_shared_sensitivity` |
| L14091 | `theorem` | `DPTheory.Paper11.prop3_gradFS_continuous` |
| L14117 | `theorem` | `DPTheory.Paper11.prop3_gradFS_measurable` |
| L14129 | `theorem` | `DPTheory.Paper11.prop3_inner_gaussian_bound` |
| L14165 | `theorem` | `DPTheory.Paper11.prop3_compProd_step_bound` |
| L14201 | `theorem` | `DPTheory.Paper11.prop3_one_step_denoising_utility` |
| L14372 | `theorem` | `DPTheory.Paper11.prop4_objpert_loss_regularity` |
| L14448 | `theorem` | `DPTheory.Paper11.prop4_objpert_step1_trough_elimination` |
| L14678 | `theorem` | `DPTheory.Paper11.huberWeakQuad_hasDerivAt` |
| L14817 | `theorem` | `DPTheory.Paper11.objPertCosLoss_hasDerivAt` |
| L14835 | `theorem` | `DPTheory.Paper11.prop4_objpert_1d_smoothLip` |
| L14958 | `theorem` | `DPTheory.Paper11.objPertSelect_properties` |
| L15115 | `theorem` | `DPTheory.Paper11.prop4_gaussian_period_sum_bound` |
| L15316 | `theorem` | `DPTheory.Paper11.prop4_objpert_ae_minimizer_spec` |
| L15728 | `theorem` | `DPTheory.Paper11.gaussian_core_prob_gt_one_fifth` |
| L15787 | `def` | `DPTheory.Paper11.bump1D` |
| L15792 | `def` | `DPTheory.Paper11.bump1DDeriv` |
| L15795 | `theorem` | `DPTheory.Paper11.bump1D_hasDerivAt` |
