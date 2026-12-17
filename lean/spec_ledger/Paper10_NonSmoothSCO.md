# Kernel SpecAudit Ledger: `Paper10_NonSmoothSCO.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/Paper10_NonSmoothSCO.lean` |
| Module | `DPTheory.Papers.Paper10_NonSmoothSCO` |
| SHA-256 | `1d63fb76f1100311a6912ab7703845b40c9fb310107d81a218401fc5cce05fba` |
| Line Count | 7,737 |
| Total Local Kernel Declarations | 764 |
| User-Visible Declarations | 258 (245 public, 13 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 1 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 56 / 56 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 10 |
| Negative-Control / Anti-Gaming Theorems | 6 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (58)

### `DPTheory.Paper10.prefixMap` (`def`, L1316)

```lean
def DPTheory.Paper10.prefixMap :
{β : Type u_1} → (k T : ℕ) → k ≤ T → (Fin T → β) → Fin k → β
:=
fun {β} k T hkT x i => x ⟨↑i, ⋯⟩
```

### `DPTheory.Paper10.bernoulliBool` (`def`, L1620)

```lean
def DPTheory.Paper10.bernoulliBool :
ℝ → MeasureTheory.Measure Bool
:=
fun q =>
  ENNReal.ofReal (1 - q) • MeasureTheory.Measure.dirac false +
    ENNReal.ofReal q • MeasureTheory.Measure.dirac true
```

### `DPTheory.Paper10.poissonSubsampledGaussianStep` (`def`, L1631)

```lean
def DPTheory.Paper10.poissonSubsampledGaussianStep :
(n : ℕ) → ℝ → NNReal → (Fin n → Bool) → MeasureTheory.Measure ℝ
:=
fun n q v S =>
  (MeasureTheory.Measure.pi fun x => DPTheory.Paper10.bernoulliBool q).bind fun mask =>
    ProbabilityTheory.gaussianReal (∑ i, if (mask i && S i) = true then 1 else 0) v
```

### `DPTheory.Paper10.poissonSubsampledGaussianMech` (`def`, L1639)

```lean
def DPTheory.Paper10.poissonSubsampledGaussianMech :
(n T : ℕ) → ℝ → ℝ → (Fin n → Bool) → MeasureTheory.Measure (Fin T → ℝ)
:=
fun n T q σ S =>
  MeasureTheory.Measure.pi fun x =>
    DPTheory.Paper10.poissonSubsampledGaussianStep n q (Nonneg.mk (σ ^ 2) ⋯) S
```

### `DPTheory.Paper10.IsSubgradientOn` (`def`, L1731)

```lean
def DPTheory.Paper10.IsSubgradientOn :
{E : Type u_1} →
  [inst : NormedAddCommGroup E] → [InnerProductSpace ℝ E] → (E → ℝ) → Set E → E → E → Prop
:=
fun {E} [NormedAddCommGroup E] [InnerProductSpace ℝ E] f W x g =>
  ∀ y ∈ W, f y ≥ f x + inner ℝ g (y - x)
```

### `DPTheory.Paper10.IsSubgradient` (`def`, L1735)

```lean
def DPTheory.Paper10.IsSubgradient :
{E : Type u_1} → [inst : NormedAddCommGroup E] → [InnerProductSpace ℝ E] → (E → ℝ) → E → E → Prop
:=
fun {E} [NormedAddCommGroup E] [InnerProductSpace ℝ E] f x g =>
  ∀ (y : E), f y ≥ f x + inner ℝ g (y - x)
```

### `DPTheory.Paper10.IsLipschitzOn` (`def`, L1739)

```lean
def DPTheory.Paper10.IsLipschitzOn :
{E : Type u_1} → [NormedAddCommGroup E] → (E → ℝ) → Set E → ℝ → Prop
:=
fun {E} [NormedAddCommGroup E] f W L => ∀ x ∈ W, ∀ y ∈ W, |f x - f y| ≤ L * ‖x - y‖
```

### `DPTheory.Paper10.IsStronglyConvexOn` (`def`, L1743)

```lean
def DPTheory.Paper10.IsStronglyConvexOn :
{E : Type u_1} →
  [inst : NormedAddCommGroup E] → [InnerProductSpace ℝ E] → (E → ℝ) → Set E → ℝ → Prop
:=
fun {E} [NormedAddCommGroup E] [InnerProductSpace ℝ E] f W μ =>
  Convex ℝ W ∧
    ∀ x ∈ W,
      ∀ y ∈ W,
        ∀ (a b : ℝ),
          0 ≤ a →
            0 ≤ b → a + b = 1 → f (a • x + b • y) ≤ a * f x + b * f y - μ / 2 * a * b * ‖x - y‖ ^ 2
```

### `DPTheory.Paper10.IsProxStep` (`def`, L1843)

```lean
def DPTheory.Paper10.IsProxStep :
{E : Type u_1} →
  [inst : NormedAddCommGroup E] → [InnerProductSpace ℝ E] → (E → ℝ) → ℝ → E → E → Prop
:=
fun {E} [NormedAddCommGroup E] [InnerProductSpace ℝ E] f η x y =>
  DPTheory.Paper10.IsSubgradient f y ((1 / η) • (x - y))
```

### `DPTheory.Paper10.projIcc` (`def`, L1996)

```lean
def DPTheory.Paper10.projIcc :
ℝ → ℝ → ℝ → ℝ
:=
fun a b x => max a (min b x)
```

### `DPTheory.Paper10.sgd1dIter` (`def`, L2161)

```lean
def DPTheory.Paper10.sgd1dIter :
{Z : Type u_1} → ℝ → ℝ → ℝ → (Z → ℝ → ℝ) → ℝ → {m : ℕ} → (Fin m → Z) → ℕ → ℝ
:=
fun {Z} a b η g x₀ {m} S x => Nat.brecOn x (DPTheory.Paper10.sgd1dIter._f a b η g x₀ S)
```

### `DPTheory.Paper10.sgd1dAvg` (`def`, L2171)

```lean
def DPTheory.Paper10.sgd1dAvg :
{Z : Type u_1} → ℝ → ℝ → ℝ → (Z → ℝ → ℝ) → ℝ → {m : ℕ} → (Fin m → Z) → ℝ
:=
fun {Z} a b η g x₀ {m} S =>
  if m = 0 then x₀ else 1 / ↑m * ∑ t, DPTheory.Paper10.sgd1dIter a b η g x₀ S (↑t + 1)
```

### `DPTheory.Paper10.sgd1dPreAvg` (`def`, L2179)

```lean
def DPTheory.Paper10.sgd1dPreAvg :
{Z : Type u_1} → ℝ → ℝ → ℝ → (Z → ℝ → ℝ) → ℝ → {m : ℕ} → (Fin m → Z) → ℝ
:=
fun {Z} a b η g x₀ {m} S =>
  if m = 0 then x₀ else 1 / ↑m * ∑ t, DPTheory.Paper10.sgd1dIter a b η g x₀ S ↑t
```

### `DPTheory.Paper10.projGaussianKernel` (`def`, L2731)

```lean
def DPTheory.Paper10.projGaussianKernel :
ℝ →
  ℝ →
    NNReal →
      {γ : Type u_1} →
        [inst : MeasurableSpace γ] → (q : γ → ℝ) → Measurable q → ProbabilityTheory.Kernel γ ℝ
:=
fun a b v {γ} [MeasurableSpace γ] q hq =>
  {
    toFun := fun h =>
      MeasureTheory.Measure.map (DPTheory.Paper10.projIcc a b)
        (ProbabilityTheory.gaussianReal (q h) v),
    measurable' := ⋯ }
```

### `DPTheory.Paper10.dyadicSliceIdx` (`def`, L2810)

```lean
def DPTheory.Paper10.dyadicSliceIdx :
{n k : ℕ} → 1 ≤ n → (j : Fin k) → Fin (n / 2 ^ (↑j + 1)) → Fin n
:=
fun {n k} hn j t => ⟨∑ i ∈ Finset.range ↑j, n / 2 ^ (i + 1) + ↑t, ⋯⟩
```

### `DPTheory.Paper10.prevIterate` (`def`, L2842)

```lean
def DPTheory.Paper10.prevIterate :
ℝ → ℝ → ℝ → (j : ℕ) → (Fin j → ℝ) → ℝ
:=
fun a b x₀ x x_1 =>
  match x, x_1 with
  | 0, x => DPTheory.Paper10.projIcc a b x₀
  | j'.succ, h => DPTheory.Paper10.projIcc a b (h ⟨j', ⋯⟩)
```

### `DPTheory.Paper10.phasedSGD1dPhaseKernel` (`def`, L2858)

```lean
def DPTheory.Paper10.phasedSGD1dPhaseKernel :
{Z : Type u_1} →
  ℝ →
    ℝ →
      ℝ →
        ℝ →
          ℝ →
            ℝ →
              ℝ →
                (g : Z → ℝ → ℝ) →
                  (∀ (z : Z), Measurable (g z)) →
                    (j m : ℕ) → (Fin m → Z) → ProbabilityTheory.Kernel (Fin j → ℝ) ℝ
:=
fun {Z} a b η L ε δ x₀ g hg j m S =>
  let η_j := 4 ^ (-↑j) * η;
  let σ_j := 4 * η_j * L * √(Real.log (2 / δ)) / ε;
  have v_j := Nonneg.mk (σ_j ^ 2) ⋯;
  DPTheory.Paper10.projGaussianKernel a b v_j
    (fun h => DPTheory.Paper10.sgd1dPreAvg a b η_j g (DPTheory.Paper10.prevIterate a b x₀ j h) S) ⋯
```

### `DPTheory.Paper10.phasedSGD1dTranscript` (`def`, L2880)

```lean
def DPTheory.Paper10.phasedSGD1dTranscript :
{Z : Type u_1} →
  {n : ℕ} →
    1 ≤ n →
      (k : ℕ) →
        ℝ →
          ℝ →
            ℝ →
              ℝ →
                ℝ →
                  ℝ →
                    ℝ →
                      (g : Z → ℝ → ℝ) →
                        (∀ (z : Z), Measurable (g z)) →
                          (Fin n → Z) → MeasureTheory.Measure (Fin k → ℝ)
:=
fun {Z} {n} hn k a b η L ε δ x₀ g hg S =>
  have κ := fun j D =>
    if hj : j < k then
      DPTheory.Paper10.phasedSGD1dPhaseKernel a b η L ε δ x₀ g hg j (n / 2 ^ (j + 1)) fun t =>
        D (DPTheory.Paper10.dyadicSliceIdx hn ⟨j, hj⟩ t)
    else
      ProbabilityTheory.Kernel.const (Fin j → ℝ)
        (MeasureTheory.Measure.dirac (DPTheory.Paper10.projIcc a b x₀));
  DPTheory.adaptivePi κ k S
```

### `DPTheory.Paper10.IID1d.Problem` (`structure`, L3495)

```lean
structure DPTheory.Paper10.IID1d.Problem : (Z : Type u_2) → [MeasurableSpace Z] → Type u_2 where
  .a : {Z : Type u_2} → [inst : MeasurableSpace Z] → DPTheory.Paper10.IID1d.Problem Z → ℝ
  .b : {Z : Type u_2} → [inst : MeasurableSpace Z] → DPTheory.Paper10.IID1d.Problem Z → ℝ
  .L : {Z : Type u_2} → [inst : MeasurableSpace Z] → DPTheory.Paper10.IID1d.Problem Z → ℝ
  .B : {Z : Type u_2} → [inst : MeasurableSpace Z] → DPTheory.Paper10.IID1d.Problem Z → ℝ
  .hab : ∀ {Z : Type u_2} [inst : MeasurableSpace Z] (self : DPTheory.Paper10.IID1d.Problem Z),
  self.a < self.b
  .hL : ∀ {Z : Type u_2} [inst : MeasurableSpace Z] (self : DPTheory.Paper10.IID1d.Problem Z), 0 < self.L
  .f : {Z : Type u_2} → [inst : MeasurableSpace Z] → DPTheory.Paper10.IID1d.Problem Z → Z → ℝ → ℝ
  .g : {Z : Type u_2} → [inst : MeasurableSpace Z] → DPTheory.Paper10.IID1d.Problem Z → Z → ℝ → ℝ
  .hf : ∀ {Z : Type u_2} [inst : MeasurableSpace Z] (self : DPTheory.Paper10.IID1d.Problem Z),
  Measurable (Function.uncurry self.f)
  .hg : ∀ {Z : Type u_2} [inst : MeasurableSpace Z] (self : DPTheory.Paper10.IID1d.Problem Z),
  Measurable (Function.uncurry self.g)
  .bound : ∀ {Z : Type u_2} [inst : MeasurableSpace Z] (self : DPTheory.Paper10.IID1d.Problem Z) (z : Z),
  ∀ x ∈ Set.Icc self.a self.b, |self.f z x| ≤ self.B
  .lip : ∀ {Z : Type u_2} [inst : MeasurableSpace Z] (self : DPTheory.Paper10.IID1d.Problem Z) (z : Z),
  DPTheory.Paper10.IsLipschitzOn (self.f z) (Set.Icc self.a self.b) self.L
  .convex : ∀ {Z : Type u_2} [inst : MeasurableSpace Z] (self : DPTheory.Paper10.IID1d.Problem Z) (z : Z),
  ConvexOn ℝ (Set.Icc self.a self.b) (self.f z)
  .sub : ∀ {Z : Type u_2} [inst : MeasurableSpace Z] (self : DPTheory.Paper10.IID1d.Problem Z) (z : Z),
  ∀ x ∈ Set.Icc self.a self.b,
    DPTheory.Paper10.IsSubgradientOn (self.f z) (Set.Icc self.a self.b) x (self.g z x)
  .slope : ∀ {Z : Type u_2} [inst : MeasurableSpace Z] (self : DPTheory.Paper10.IID1d.Problem Z) (z : Z),
  ∀ x ∈ Set.Icc self.a self.b, |self.g z x| ≤ self.L
```

### `DPTheory.Paper10.IID1d.Problem.pop` (`def`, L3517)

```lean
def DPTheory.Paper10.IID1d.Problem.pop :
{Z : Type u_1} →
  [inst : MeasurableSpace Z] → DPTheory.Paper10.IID1d.Problem Z → MeasureTheory.Measure Z → ℝ → ℝ
:=
fun {Z} [MeasurableSpace Z] D P x => ∫ (z : Z), D.f z x ∂P
```

### `DPTheory.Paper10.IID1d.Run` (`structure`, L3524)

```lean
structure DPTheory.Paper10.IID1d.Run : (Z : Type u_2) → [MeasurableSpace Z] → ℕ → Type u_2 where
  .toProblem : {Z : Type u_2} →
  [inst : MeasurableSpace Z] →
    {n : ℕ} → DPTheory.Paper10.IID1d.Run Z n → DPTheory.Paper10.IID1d.Problem Z
  .hn : ∀ {Z : Type u_2} [inst : MeasurableSpace Z] {n : ℕ} (self : DPTheory.Paper10.IID1d.Run Z n), 1 ≤ n
  .η : {Z : Type u_2} → [inst : MeasurableSpace Z] → {n : ℕ} → DPTheory.Paper10.IID1d.Run Z n → ℝ
  .ε : {Z : Type u_2} → [inst : MeasurableSpace Z] → {n : ℕ} → DPTheory.Paper10.IID1d.Run Z n → ℝ
  .δ : {Z : Type u_2} → [inst : MeasurableSpace Z] → {n : ℕ} → DPTheory.Paper10.IID1d.Run Z n → ℝ
  .x₀ : {Z : Type u_2} → [inst : MeasurableSpace Z] → {n : ℕ} → DPTheory.Paper10.IID1d.Run Z n → ℝ
  .hη : ∀ {Z : Type u_2} [inst : MeasurableSpace Z] {n : ℕ} (self : DPTheory.Paper10.IID1d.Run Z n),
  0 < self.η
  .hε : ∀ {Z : Type u_2} [inst : MeasurableSpace Z] {n : ℕ} (self : DPTheory.Paper10.IID1d.Run Z n),
  0 < self.ε
```

### `DPTheory.Paper10.IID1d.Run.size` (`abbrev`, L3536)

```lean
abbrev DPTheory.Paper10.IID1d.Run.size :
ℕ → ℕ → ℕ
:=
fun n j => n / 2 ^ (j + 1)
```

### `DPTheory.Paper10.IID1d.Run.State` (`abbrev`, L3537)

```lean
abbrev DPTheory.Paper10.IID1d.Run.State :
Type u_2 → ℕ → ℕ → Type (max u_2 0)
:=
fun Z n j => (Fin n → Z) × (Fin j → ℝ)
```

### `DPTheory.Paper10.IID1d.Run.idx` (`def`, L3538)

```lean
def DPTheory.Paper10.IID1d.Run.idx :
{Z : Type u_1} →
  [inst : MeasurableSpace Z] →
    {n : ℕ} → DPTheory.Paper10.IID1d.Run Z n → (j : ℕ) → Fin (n / 2 ^ (↑(Fin.last j) + 1)) → Fin n
:=
fun {Z} [MeasurableSpace Z] {n} d j => DPTheory.Paper10.dyadicSliceIdx ⋯ (Fin.last j)
```

### `DPTheory.Paper10.IID1d.Run.step` (`def`, L3539)

```lean
def DPTheory.Paper10.IID1d.Run.step :
{Z : Type u_1} → [inst : MeasurableSpace Z] → {n : ℕ} → DPTheory.Paper10.IID1d.Run Z n → ℕ → ℝ
:=
fun {Z} [MeasurableSpace Z] {n} d j => 4 ^ (-↑j) * d.η
```

### `DPTheory.Paper10.IID1d.Run.sd` (`def`, L3540)

```lean
def DPTheory.Paper10.IID1d.Run.sd :
{Z : Type u_1} → [inst : MeasurableSpace Z] → {n : ℕ} → DPTheory.Paper10.IID1d.Run Z n → ℕ → ℝ
:=
fun {Z} [MeasurableSpace Z] {n} d j => 4 * d.step j * d.L * √(Real.log (2 / d.δ)) / d.ε
```

### `DPTheory.Paper10.IID1d.Run.noiseVar` (`def`, L3541)

```lean
def DPTheory.Paper10.IID1d.Run.noiseVar :
{Z : Type u_1} → [inst : MeasurableSpace Z] → {n : ℕ} → DPTheory.Paper10.IID1d.Run Z n → ℕ → NNReal
:=
fun {Z} [MeasurableSpace Z] {n} d j => Nonneg.mk (d.sd j ^ 2) ⋯
```

### `DPTheory.Paper10.IID1d.Run.start` (`def`, L3542)

```lean
def DPTheory.Paper10.IID1d.Run.start :
{Z : Type u_1} →
  [inst : MeasurableSpace Z] →
    {n : ℕ} → DPTheory.Paper10.IID1d.Run Z n → (j : ℕ) → DPTheory.Paper10.IID1d.Run.State Z n j → ℝ
:=
fun {Z} [MeasurableSpace Z] {n} d j p => DPTheory.Paper10.prevIterate d.a d.b d.x₀ j p.2
```

### `DPTheory.Paper10.IID1d.Run.iter` (`def`, L3543)

```lean
def DPTheory.Paper10.IID1d.Run.iter :
{Z : Type u_1} →
  [inst : MeasurableSpace Z] →
    {n : ℕ} →
      DPTheory.Paper10.IID1d.Run Z n → (j : ℕ) → ℕ → DPTheory.Paper10.IID1d.Run.State Z n j → ℝ
:=
fun {Z} [MeasurableSpace Z] {n} d j t p =>
  DPTheory.Paper10.sgd1dIter d.a d.b (d.step j) d.g (d.start j p) (p.1 ∘ d.idx j) t
```

### `DPTheory.Paper10.IID1d.Run.avg` (`def`, L3545)

```lean
def DPTheory.Paper10.IID1d.Run.avg :
{Z : Type u_1} →
  [inst : MeasurableSpace Z] →
    {n : ℕ} → DPTheory.Paper10.IID1d.Run Z n → (j : ℕ) → DPTheory.Paper10.IID1d.Run.State Z n j → ℝ
:=
fun {Z} [MeasurableSpace Z] {n} d j p =>
  DPTheory.Paper10.sgd1dPreAvg d.a d.b (d.step j) d.g (d.start j p) (p.1 ∘ d.idx j)
```

### `DPTheory.Paper10.IID1d.Run.phase` (`def`, L3547)

```lean
def DPTheory.Paper10.IID1d.Run.phase :
{Z : Type u_1} →
  [inst : MeasurableSpace Z] →
    {n : ℕ} →
      DPTheory.Paper10.IID1d.Run Z n →
        (j : ℕ) → (Fin n → Z) → ProbabilityTheory.Kernel (Fin j → ℝ) ℝ
:=
fun {Z} [MeasurableSpace Z] {n} d j S =>
  DPTheory.Paper10.phasedSGD1dPhaseKernel d.a d.b d.η d.L d.ε d.δ d.x₀ d.g ⋯ j
    (n / 2 ^ (↑(Fin.last j) + 1)) (S ∘ d.idx j)
```

### `DPTheory.Paper10.IID1d.Run.history` (`def`, L3597)

```lean
def DPTheory.Paper10.IID1d.Run.history :
{Z : Type u_1} →
  [inst : MeasurableSpace Z] →
    {n : ℕ} →
      DPTheory.Paper10.IID1d.Run Z n → (j : ℕ) → ProbabilityTheory.Kernel (Fin n → Z) (Fin j → ℝ)
:=
fun {Z} [MeasurableSpace Z] {n} d j => { toFun := DPTheory.adaptivePi d.phase j, measurable' := ⋯ }
```

### `DPTheory.Paper10.IID1d.Run.joint` (`def`, L3601)

```lean
def DPTheory.Paper10.IID1d.Run.joint :
{Z : Type u_1} →
  [inst : MeasurableSpace Z] →
    {n : ℕ} →
      DPTheory.Paper10.IID1d.Run Z n →
        MeasureTheory.Measure Z → (j : ℕ) → MeasureTheory.Measure ((Fin n → Z) × (Fin j → ℝ))
:=
fun {Z} [MeasurableSpace Z] {n} d P j =>
  (MeasureTheory.Measure.pi fun x => P).compProd (d.history j)
```

### `DPTheory.Paper10.IID1d.Run.before` (`def`, L3606)

```lean
def DPTheory.Paper10.IID1d.Run.before :
{Z : Type u_1} →
  {n : ℕ} →
    (j : ℕ) → DPTheory.Paper10.IID1d.Run.State Z n (j + 1) → DPTheory.Paper10.IID1d.Run.State Z n j
:=
fun {Z} {n} j p => (p.1, fun i => p.2 i.castSucc)
```

### `DPTheory.Paper10.IID1d.Run.comp` (`def`, L3613)

```lean
def DPTheory.Paper10.IID1d.Run.comp :
{Z : Type u_1} →
  [inst : MeasurableSpace Z] →
    {n : ℕ} →
      DPTheory.Paper10.IID1d.Run Z n → ℝ → (j : ℕ) → DPTheory.Paper10.IID1d.Run.State Z n j → ℝ
:=
fun {Z} [MeasurableSpace Z] {n} d u x x_1 =>
  match x, x_1 with
  | 0, x => u
  | j.succ, p => d.avg j (DPTheory.Paper10.IID1d.Run.before j p)
```

### `DPTheory.Paper10.IID1d.Run.risk` (`def`, L3718)

```lean
def DPTheory.Paper10.IID1d.Run.risk :
{Z : Type u_1} →
  [inst : MeasurableSpace Z] →
    {n : ℕ} → DPTheory.Paper10.IID1d.Run Z n → MeasureTheory.Measure Z → ℕ → ℝ
:=
fun {Z} [MeasurableSpace Z] {n} d P j =>
  ∫ (p : (Fin n → Z) × (Fin j → ℝ)), d.pop P (d.avg j p) ∂d.joint P j
```

### `DPTheory.Paper10.IID1d.Run.push` (`def`, L3774)

```lean
def DPTheory.Paper10.IID1d.Run.push :
{Z : Type u_1} →
  [inst : MeasurableSpace Z] →
    {n : ℕ} →
      DPTheory.Paper10.IID1d.Run Z n →
        (j : ℕ) →
          DPTheory.Paper10.IID1d.Run.State Z n j → ℝ → DPTheory.Paper10.IID1d.Run.State Z n (j + 1)
:=
fun {Z} [MeasurableSpace Z] {n} d j p x => (p.1, Fin.snoc p.2 (DPTheory.Paper10.projIcc d.a d.b x))
```

### `DPTheory.Paper10.IID1d.Run.released` (`def`, L3847)

```lean
def DPTheory.Paper10.IID1d.Run.released :
{Z : Type u_1} →
  [inst : MeasurableSpace Z] →
    {n : ℕ} → DPTheory.Paper10.IID1d.Run Z n → MeasureTheory.Measure Z → ℕ → ℝ
:=
fun {Z} [MeasurableSpace Z] {n} d P j =>
  ∫ (p : (Fin n → Z) × (Fin (j + 1) → ℝ)), d.pop P (d.start (j + 1) p) ∂d.joint P (j + 1)
```

### `DPTheory.Paper10.IID1d.cost` (`def`, L3961)

```lean
def DPTheory.Paper10.IID1d.cost :
ℝ → ℝ → ℝ
:=
fun ε δ => 4 * √(Real.log (2 / δ)) / ε
```

### `DPTheory.Paper10.IID1d.rate` (`def`, L3992)

```lean
def DPTheory.Paper10.IID1d.rate :
ℕ → ℝ → ℝ → ℝ → ℝ → ℝ
:=
fun n R L ε δ => 4 * R * L / √↑n + 34 * R * L * DPTheory.Paper10.IID1d.cost ε δ / ↑n
```

### `DPTheory.Paper10.IID1d.learningRate` (`def`, L3995)

```lean
def DPTheory.Paper10.IID1d.learningRate :
ℕ → ℝ → ℝ → ℝ → ℝ → ℝ
:=
fun n R L ε δ => R / L / (√↑n + DPTheory.Paper10.IID1d.cost ε δ)
```

### `DPTheory.Paper10.boolPrediction1d` (`def`, L4067)

```lean
def DPTheory.Paper10.boolPrediction1d :
DPTheory.Paper10.IID1d.Problem Bool
:=
{ a := 0, b := 1, L := 1, B := 1, hab := DPTheory.Paper10.boolPrediction1d._proof_8,
  hL := DPTheory.Paper10.boolPrediction1d._proof_8, f := fun z x => if z = true then 1 - x else x,
  g := fun z x => if z = true then -1 else 1, hf := DPTheory.Paper10.boolPrediction1d._proof_1,
  hg := DPTheory.Paper10.boolPrediction1d._proof_2,
  bound := DPTheory.Paper10.boolPrediction1d._proof_3,
  lip := DPTheory.Paper10.boolPrediction1d._proof_4,
  convex := DPTheory.Paper10.boolPrediction1d._proof_5,
  sub := DPTheory.Paper10.boolPrediction1d._proof_6,
  slope := DPTheory.Paper10.boolPrediction1d._proof_7 }
```

### `DPTheory.Paper10.Vec2` (`abbrev`, L4182)

```lean
abbrev DPTheory.Paper10.Vec2 :
Type
:=
EuclideanSpace ℝ (Fin 2)
```

### `DPTheory.Paper10.mkVec2` (`def`, L4185)

```lean
def DPTheory.Paper10.mkVec2 :
ℝ → ℝ → DPTheory.Paper10.Vec2
:=
fun x y => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]
```

### `DPTheory.Paper10.e1` (`def`, L4195)

```lean
def DPTheory.Paper10.e1 :
DPTheory.Paper10.Vec2
:=
DPTheory.Paper10.mkVec2 1 0
```

### `DPTheory.Paper10.projBall2` (`def`, L4220)

```lean
def DPTheory.Paper10.projBall2 :
ℝ → DPTheory.Paper10.Vec2 → DPTheory.Paper10.Vec2
:=
fun r w => if ‖w‖ ≤ r then w else (r / ‖w‖) • w
```

### `DPTheory.Paper10.linLossNeg` (`def`, L4227)

```lean
def DPTheory.Paper10.linLossNeg :
ℝ → DPTheory.Paper10.Vec2 → ℝ
:=
fun L w => -L * w.ofLp 0
```

### `DPTheory.Paper10.linLossPos` (`def`, L4230)

```lean
def DPTheory.Paper10.linLossPos :
ℝ → DPTheory.Paper10.Vec2 → ℝ
:=
fun L w => L * w.ofLp 0
```

### `DPTheory.Paper10.hingeLoss` (`def`, L4233)

```lean
def DPTheory.Paper10.hingeLoss :
ℝ → DPTheory.Paper10.Vec2 → DPTheory.Paper10.Vec2 → ℝ
:=
fun L u w => L * |inner ℝ u w|
```

### `DPTheory.Paper10.orthDir` (`def`, L4335)

```lean
def DPTheory.Paper10.orthDir :
DPTheory.Paper10.Vec2 → DPTheory.Paper10.Vec2
:=
fun v =>
  if 0 ≤ v.ofLp 1 then DPTheory.Paper10.mkVec2 (-v.ofLp 1 / ‖v‖) (v.ofLp 0 / ‖v‖)
  else DPTheory.Paper10.mkVec2 (v.ofLp 1 / ‖v‖) (-v.ofLp 0 / ‖v‖)
```

### `DPTheory.Paper10.hingeDir` (`def`, L4357)

```lean
def DPTheory.Paper10.hingeDir :
ℝ → DPTheory.Paper10.Vec2 → DPTheory.Paper10.Vec2
:=
fun τ v => (1 / √(1 + τ ^ 2)) • (DPTheory.Paper10.orthDir v + (τ / ‖v‖) • v)
```

### `DPTheory.Paper10.zigzagPair` (`def`, L4381)

```lean
def DPTheory.Paper10.zigzagPair :
ℝ → ℝ → ℝ → ℕ → DPTheory.Paper10.Vec2 × DPTheory.Paper10.Vec2
:=
fun L η τ x => Nat.brecOn x (DPTheory.Paper10.zigzagPair._f L η τ)
```

### `DPTheory.Paper10.zigzagDiff` (`def`, L4393)

```lean
def DPTheory.Paper10.zigzagDiff :
ℝ → ℝ → ℝ → ℕ → DPTheory.Paper10.Vec2
:=
fun L η τ t => (DPTheory.Paper10.zigzagPair L η τ t).1 - (DPTheory.Paper10.zigzagPair L η τ t).2
```

### `DPTheory.Paper10.zigzagDir` (`def`, L4397)

```lean
def DPTheory.Paper10.zigzagDir :
ℝ → ℝ → ℝ → ℕ → DPTheory.Paper10.Vec2
:=
fun L η τ t => DPTheory.Paper10.hingeDir τ (DPTheory.Paper10.zigzagDiff L η τ t)
```

### `DPTheory.Paper10.sgd2dIter` (`def`, L5161)

```lean
def DPTheory.Paper10.sgd2dIter :
{Z : Type u_1} →
  ℝ →
    ℝ →
      (Z → DPTheory.Paper10.Vec2 → DPTheory.Paper10.Vec2) →
        DPTheory.Paper10.Vec2 → {T : ℕ} → (Fin T → Z) → ℕ → DPTheory.Paper10.Vec2
:=
fun {Z} r η g x₀ {T} S x => Nat.brecOn x (DPTheory.Paper10.sgd2dIter._f r η g x₀ S)
```

### `DPTheory.Paper10.sgd2dAvg` (`def`, L5171)

```lean
def DPTheory.Paper10.sgd2dAvg :
{Z : Type u_1} →
  ℝ →
    ℝ →
      (Z → DPTheory.Paper10.Vec2 → DPTheory.Paper10.Vec2) →
        DPTheory.Paper10.Vec2 → {T : ℕ} → (Fin T → Z) → DPTheory.Paper10.Vec2
:=
fun {Z} r η g x₀ {T} S =>
  if T = 0 then x₀ else (1 / ↑T) • ∑ t, DPTheory.Paper10.sgd2dIter r η g x₀ S (↑t + 1)
```

### `DPTheory.Paper10.huberReg` (`def`, L6750)

```lean
def DPTheory.Paper10.huberReg :
{E : Type u_1} → [NormedAddCommGroup E] → ℝ → ℝ → E → E → ℝ
:=
fun {E} [NormedAddCommGroup E] lam R₁ x₀ w =>
  if ‖w - x₀‖ ≤ R₁ then lam / 2 * ‖w - x₀‖ ^ 2 else lam * R₁ * ‖w - x₀‖ - lam / 2 * R₁ ^ 2
```

### `DPTheory.Paper10.restartRadius` (`def`, L6857)

```lean
def DPTheory.Paper10.restartRadius :
ℝ → ℝ → ℝ → ℝ → ℕ → ℝ
:=
fun L lam κ R₁ x => Nat.brecOn x (DPTheory.Paper10.restartRadius._f L lam κ R₁)
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (171)

### `DPTheory.Paper10.epsDeltaClose_of_renyiDiv_le` (`theorem`, L238)

```lean
theorem DPTheory.Paper10.epsDeltaClose_of_renyiDiv_le :
∀ {β : Type u_2} [inst : MeasurableSpace β] {μ ν : MeasureTheory.Measure β}
  [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν] {r γ δ : ℝ},
  1 < r →
    0 ≤ γ →
      0 < δ →
        DPTheory.renyiDiv r μ ν ≤ ENNReal.ofReal γ →
          DPTheory.EpsDeltaClose μ ν (γ + Real.log (1 / δ) / (r - 1)) δ
```

### `DPTheory.Paper10.rdp_to_approxDP` (`theorem`, L359)

```lean
theorem DPTheory.Paper10.rdp_to_approxDP :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {M : α → MeasureTheory.Measure β}
  [∀ (x : α), MeasureTheory.IsProbabilityMeasure (M x)] {Adj : α → α → Prop} {r γ δ : ℝ},
  0 ≤ γ →
    0 < δ → DPTheory.RDP M Adj r γ → DPTheory.ApproxDP M Adj (γ + Real.log (1 / δ) / (r - 1)) δ
```

### `DPTheory.Paper10.zcdp_to_approxDP` (`theorem`, L367)

```lean
theorem DPTheory.Paper10.zcdp_to_approxDP :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {M : α → MeasureTheory.Measure β}
  [∀ (x : α), MeasureTheory.IsProbabilityMeasure (M x)] {Adj : α → α → Prop} {ρ δ : ℝ},
  0 < ρ →
    0 < δ →
      δ < 1 → DPTheory.ZCDP M Adj ρ → DPTheory.ApproxDP M Adj (ρ + 2 * √(ρ * Real.log (1 / δ))) δ
```

### `DPTheory.Paper10.gaussianMech_approxDP` (`theorem`, L403)

```lean
theorem DPTheory.Paper10.gaussianMech_approxDP :
∀ {α : Type u_1} {Adj : α → α → Prop} {q : α → ℝ} {Δ ε δ : ℝ},
  0 < Δ →
    0 < ε →
      ε ≤ 1 →
        0 < δ →
          δ < 1 / 2 →
            (∀ (x y : α), Adj x y → |q x - q y| ≤ Δ) →
              ∀ {v : NNReal},
                v ≠ 0 →
                  (2 * Δ * √(Real.log (2 / δ)) / ε) ^ 2 ≤ ↑v →
                    DPTheory.ApproxDP (DPTheory.gaussianMech q v) Adj ε δ
```

### `DPTheory.Paper10.fullBatch_gaussian_rdp_budget` (`theorem`, L457)

```lean
theorem DPTheory.Paper10.fullBatch_gaussian_rdp_budget :
∀ {T : ℕ},
  1 ≤ T →
    ∀ {ε δ : ℝ},
      0 < ε →
        ε ≤ 1 →
          0 < δ →
            δ < 1 / 2 →
              have σ_rel := 2 * √(↑T * Real.log (2 / δ)) / ε;
              have α := 1 + 2 * Real.log (1 / δ) / ε;
              1 < α ∧ ↑T * α / (2 * σ_rel ^ 2) + Real.log (1 / δ) / (α - 1) ≤ ε
```

### `DPTheory.Paper10.poisson_subsampling_amplification_pair` (`theorem`, L501)

```lean
theorem DPTheory.Paper10.poisson_subsampling_amplification_pair :
∀ {β : Type u_2} [inst : MeasurableSpace β] {P Q : MeasureTheory.Measure β}
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q] {ε₀ δ₀ q : ℝ},
  0 ≤ ε₀ →
    0 ≤ δ₀ →
      0 < q →
        q ≤ 1 →
          DPTheory.EpsDeltaClose Q P ε₀ δ₀ →
            DPTheory.EpsDeltaClose P Q ε₀ δ₀ →
              have μ := ENNReal.ofReal (1 - q) • P + ENNReal.ofReal q • Q;
              have ε₁ := Real.log (1 + q * (Real.exp ε₀ - 1));
              DPTheory.EpsDeltaClose μ P ε₁ (q * δ₀) ∧ DPTheory.EpsDeltaClose P μ ε₁ (q * δ₀)
```

### `DPTheory.Paper10.exp_sub_one_le_e_sub_one_mul` (`theorem`, L623)

```lean
theorem DPTheory.Paper10.exp_sub_one_le_e_sub_one_mul :
∀ {x : ℝ}, 0 ≤ x → x ≤ 1 → Real.exp x - 1 ≤ (Real.exp 1 - 1) * x
```

### `DPTheory.Paper10.replacement_subsampling_amplification` (`theorem`, L631)

```lean
theorem DPTheory.Paper10.replacement_subsampling_amplification :
∀ {β : Type u_2} [inst : MeasurableSpace β] {P Q₁ Q₂ : MeasureTheory.Measure β}
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q₁]
  [MeasureTheory.IsProbabilityMeasure Q₂] {ε₀ δ₀ q : ℝ},
  0 ≤ ε₀ →
    ε₀ ≤ 1 →
      0 ≤ δ₀ →
        0 < q →
          q ≤ 1 / 2 →
            DPTheory.EpsDeltaClose Q₁ P ε₀ δ₀ →
              DPTheory.EpsDeltaClose P Q₁ ε₀ δ₀ →
                DPTheory.EpsDeltaClose Q₂ P ε₀ δ₀ →
                  DPTheory.EpsDeltaClose P Q₂ ε₀ δ₀ →
                    have μ₁ := ENNReal.ofReal (1 - q) • P + ENNReal.ofReal q • Q₁;
                    have μ₂ := ENNReal.ofReal (1 - q) • P + ENNReal.ofReal q • Q₂;
                    DPTheory.EpsDeltaClose μ₁ μ₂ (2 * (Real.exp 1 - 1) * q * ε₀) (3 * q * δ₀)
```

### `DPTheory.Paper10.replacement_subsampling_amplification_pair` (`theorem`, L665)

```lean
theorem DPTheory.Paper10.replacement_subsampling_amplification_pair :
∀ {β : Type u_2} [inst : MeasurableSpace β] {P Q₁ Q₂ : MeasureTheory.Measure β}
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q₁]
  [MeasureTheory.IsProbabilityMeasure Q₂] {ε₀ δ₀ q : ℝ},
  0 ≤ ε₀ →
    ε₀ ≤ 1 →
      0 ≤ δ₀ →
        0 < q →
          q ≤ 1 / 2 →
            DPTheory.EpsDeltaClose Q₁ P ε₀ δ₀ →
              DPTheory.EpsDeltaClose P Q₁ ε₀ δ₀ →
                DPTheory.EpsDeltaClose Q₂ P ε₀ δ₀ →
                  DPTheory.EpsDeltaClose P Q₂ ε₀ δ₀ →
                    have μ₁ := ENNReal.ofReal (1 - q) • P + ENNReal.ofReal q • Q₁;
                    have μ₂ := ENNReal.ofReal (1 - q) • P + ENNReal.ofReal q • Q₂;
                    DPTheory.EpsDeltaClose μ₁ μ₂ (2 * (Real.exp 1 - 1) * q * ε₀) (3 * q * δ₀) ∧
                      DPTheory.EpsDeltaClose μ₂ μ₁ (2 * (Real.exp 1 - 1) * q * ε₀) (3 * q * δ₀)
```

### `DPTheory.Paper10.lemma1_part1_calibration` (`theorem`, L681)

```lean
theorem DPTheory.Paper10.lemma1_part1_calibration :
∀ {T : ℕ},
  1 ≤ T →
    ∀ {q ε δ : ℝ},
      0 < q →
        q ≤ 1 / 2 →
          0 < ε →
            ε ≤ 1 →
              0 < δ →
                δ < 1 / 2 →
                  have δ₀ := δ / (6 * max 1 (↑T * q));
                  have ε₀ :=
                    min 1 (3 * ε / (8 * (Real.exp 1 - 1) * q * √(2 * ↑T * Real.log (2 / δ))));
                  have εtilde := 2 * (Real.exp 1 - 1) * q * ε₀;
                  have δtilde := 3 * q * δ₀;
                  δ₀ < 1 / 12 ∧
                    0 < ε₀ ∧
                      ε₀ ≤ 1 ∧
                        ↑T * δtilde + δ / 2 ≤ δ ∧
                          ↑T * εtilde * ((Real.exp εtilde - 1) / (Real.exp εtilde + 1)) +
                                εtilde * √(2 * ↑T * Real.log (2 / δ)) <
                              ε ∧
                            √(2 * Real.log (1.25 / δ₀)) / (2 * ε₀) ≤
                              max (1 / √2 * √(Real.log (8 * max 1 (↑T * q) / δ)))
                                (5 * q *
                                    √(↑T * Real.log (2 / δ) * Real.log (8 * max 1 (↑T * q) / δ)) /
                                  ε)
```

### `DPTheory.Paper10.lemma1_part2_rdp_calibration` (`theorem`, L869)

```lean
theorem DPTheory.Paper10.lemma1_part2_rdp_calibration :
∀ {T : ℕ},
  1 ≤ T →
    ∀ {q ε δ σ_rel : ℝ},
      0 < q →
        q ≤ 1 / 2 →
          0 < ε →
            ε ≤ 1 →
              0 < δ →
                δ < 1 / 2 →
                  2 ≤ σ_rel →
                    8 * √(Real.log (1 / δ) / (ε * Real.log (1 / q))) ≤ σ_rel →
                      14 * (q * √(↑T * Real.log (1 / δ)) / ε) ≤ σ_rel →
                        have α := ⌈1 + 2 * Real.log (1 / δ) / ε⌉₊;
                        3 ≤ α ∧
                          Real.log (1 / δ) / (↑α - 1) ≤ ε / 2 ∧
                            ↑α ≤ 5 * Real.log (1 / δ) / ε ∧
                              √(48 * ↑α / Real.log (1 / q)) ≤ 2 * σ_rel ∧
                                ↑T * (18 * ↑α * q ^ 2 / σ_rel ^ 2) + Real.log (1 / δ) / (↑α - 1) ≤ ε
```

### `DPTheory.Paper10.gaussianReal_tail_le_mills` (`theorem`, L995)

```lean
theorem DPTheory.Paper10.gaussianReal_tail_le_mills :
∀ {u : ℝ},
  0 < u →
    ((ProbabilityTheory.gaussianReal 0 1) (Set.Ioi u)).toReal ≤
      1 / (√(2 * Real.pi) * u) * Real.exp (-u ^ 2 / 2)
```

### `DPTheory.Paper10.gaussianReal_Ioi_eq_std` (`theorem`, L1050)

```lean
theorem DPTheory.Paper10.gaussianReal_Ioi_eq_std :
∀ {μ a σ : ℝ},
  0 < σ →
    (ProbabilityTheory.gaussianReal μ (Nonneg.mk (σ ^ 2) ⋯)) (Set.Ioi a) =
      (ProbabilityTheory.gaussianReal 0 1) (Set.Ioi ((a - μ) / σ))
```

### `DPTheory.Paper10.gaussianReal_Iic_eq_std_Ioi` (`theorem`, L1070)

```lean
theorem DPTheory.Paper10.gaussianReal_Iic_eq_std_Ioi :
∀ {μ a σ : ℝ},
  0 < σ →
    (ProbabilityTheory.gaussianReal μ (Nonneg.mk (σ ^ 2) ⋯)) (Set.Iic a) =
      (ProbabilityTheory.gaussianReal 0 1) (Set.Ioi ((μ - a) / σ))
```

### `DPTheory.Paper10.gaussianReal_tail_le_refined` (`theorem`, L1100)

```lean
theorem DPTheory.Paper10.gaussianReal_tail_le_refined :
∀ {u b : ℝ},
  0 < u →
    0 < b →
      b ^ 2 ≤ 1 / 2 + u ^ 2 / 4 →
        ((ProbabilityTheory.gaussianReal 0 1) (Set.Ioi u)).toReal ≤
          1 / (√(2 * Real.pi) * (u / 2 + b)) * Real.exp (-u ^ 2 / 2)
```

### `DPTheory.Paper10.measurable_prefixMap` (`theorem`, L1320)

```lean
theorem DPTheory.Paper10.measurable_prefixMap :
∀ {β : Type u_1} [inst : MeasurableSpace β] (k T : ℕ) (hkT : k ≤ T),
  Measurable (DPTheory.Paper10.prefixMap k T hkT)
```

### `DPTheory.Paper10.map_prefixMap_pi` (`theorem`, L1324)

```lean
theorem DPTheory.Paper10.map_prefixMap_pi :
∀ {β : Type u_1} [inst : MeasurableSpace β] (ν : MeasureTheory.Measure β)
  [MeasureTheory.IsProbabilityMeasure ν] (k T : ℕ) (hkT : k ≤ T),
  MeasureTheory.Measure.map (DPTheory.Paper10.prefixMap k T hkT)
      (MeasureTheory.Measure.pi fun x => ν) =
    MeasureTheory.Measure.pi fun x => ν
```

### `DPTheory.Paper10.subsampling_noise_floor_hockey_stick_gt_048` (`theorem`, L1364)

```lean
theorem DPTheory.Paper10.subsampling_noise_floor_hockey_stick_gt_048 :
∀ {q ε σ : ℝ} {T : ℕ},
  0 < q →
    q ≤ 1 / 4 →
      0 < ε →
        ε ≤ 1 →
          0 < σ →
            σ ≤ 1 / (2 * √(2 * Real.log (2 / q))) →
              ⌈1 / q⌉₊ ≤ T →
                have v := Nonneg.mk (σ ^ 2) ⋯;
                have P := ProbabilityTheory.gaussianReal 0 v;
                have Q := ProbabilityTheory.gaussianReal 1 v;
                have μ := ENNReal.ofReal (1 - q) • P + ENNReal.ofReal q • Q;
                ∃ E,
                  MeasurableSet E ∧
                    48 / 100 <
                      ((MeasureTheory.Measure.pi fun x => μ) E).toReal -
                        Real.exp ε * ((MeasureTheory.Measure.pi fun x => P) E).toReal
```

### `DPTheory.Paper10.subsampling_noise_floor_violates_approxDP_all_T` (`theorem`, L1568)

```lean
theorem DPTheory.Paper10.subsampling_noise_floor_violates_approxDP_all_T :
∀ {q ε δ σ : ℝ} {T : ℕ},
  0 < q →
    q ≤ 1 / 4 →
      0 < ε →
        ε ≤ 1 →
          δ ≤ 48 / 100 →
            0 < σ →
              σ ≤ 1 / (2 * √(2 * Real.log (2 / q))) →
                ⌈1 / q⌉₊ ≤ T →
                  have v := Nonneg.mk (σ ^ 2) ⋯;
                  have P := ProbabilityTheory.gaussianReal 0 v;
                  have Q := ProbabilityTheory.gaussianReal 1 v;
                  have μ := ENNReal.ofReal (1 - q) • P + ENNReal.ofReal q • Q;
                  ¬DPTheory.EpsDeltaClose (MeasureTheory.Measure.pi fun x => μ)
                      (MeasureTheory.Measure.pi fun x => P) ε δ
```

### `DPTheory.Paper10.subsampling_noise_floor_violates_approxDP` (`theorem`, L1605)

```lean
theorem DPTheory.Paper10.subsampling_noise_floor_violates_approxDP :
∀ {q ε δ σ : ℝ},
  0 < q →
    q ≤ 1 / 4 →
      0 < ε →
        ε ≤ 1 →
          δ ≤ 48 / 100 →
            0 < σ →
              σ ≤ 1 / (2 * √(2 * Real.log (2 / q))) →
                have v := Nonneg.mk (σ ^ 2) ⋯;
                have P := ProbabilityTheory.gaussianReal 0 v;
                have Q := ProbabilityTheory.gaussianReal 1 v;
                have μ := ENNReal.ofReal (1 - q) • P + ENNReal.ofReal q • Q;
                have k := ⌈1 / q⌉₊;
                ¬DPTheory.EpsDeltaClose (MeasureTheory.Measure.pi fun x => μ)
                    (MeasureTheory.Measure.pi fun x => P) ε δ
```

### `DPTheory.Paper10.bernoulliBool_isProb` (`theorem`, L1624)

```lean
theorem DPTheory.Paper10.bernoulliBool_isProb :
∀ {q : ℝ}, 0 ≤ q → q ≤ 1 → MeasureTheory.IsProbabilityMeasure (DPTheory.Paper10.bernoulliBool q)
```

### `DPTheory.Paper10.subgradient_monotone` (`theorem`, L1748)

```lean
theorem DPTheory.Paper10.subgradient_monotone :
∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {f : E → ℝ}
  {W : Set E} {x y gx gy : E},
  x ∈ W →
    y ∈ W →
      DPTheory.Paper10.IsSubgradientOn f W x gx →
        DPTheory.Paper10.IsSubgradientOn f W y gy → 0 ≤ inner ℝ (gx - gy) (x - y)
```

### `DPTheory.Paper10.subgradient_norm_le_of_lipschitz` (`theorem`, L1761)

```lean
theorem DPTheory.Paper10.subgradient_norm_le_of_lipschitz :
∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {f : E → ℝ} {L : ℝ},
  0 ≤ L →
    DPTheory.Paper10.IsLipschitzOn f Set.univ L →
      ∀ {x g : E}, DPTheory.Paper10.IsSubgradient f x g → ‖g‖ ≤ L
```

### `DPTheory.Paper10.stronglyConvex_quadratic_growth` (`theorem`, L1776)

```lean
theorem DPTheory.Paper10.stronglyConvex_quadratic_growth :
∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {f : E → ℝ}
  {W : Set E} {μ : ℝ},
  DPTheory.Paper10.IsStronglyConvexOn f W μ →
    ∀ {xstar : E},
      xstar ∈ W →
        (∀ y ∈ W, f xstar ≤ f y) → ∀ {y : E}, y ∈ W → μ / 2 * ‖y - xstar‖ ^ 2 ≤ f y - f xstar
```

### `DPTheory.Paper10.stronglyConvexOn_add_sq_norm` (`theorem`, L1815)

```lean
theorem DPTheory.Paper10.stronglyConvexOn_add_sq_norm :
∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {f : E → ℝ}
  {W : Set E},
  Convex ℝ W →
    ConvexOn ℝ W f →
      ∀ (w₀ : E) {lam : ℝ},
        0 ≤ lam → DPTheory.Paper10.IsStronglyConvexOn (fun w => f w + lam / 2 * ‖w - w₀‖ ^ 2) W lam
```

### `DPTheory.Paper10.prox_firmly_nonexpansive` (`theorem`, L1847)

```lean
theorem DPTheory.Paper10.prox_firmly_nonexpansive :
∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {f : E → ℝ} {η : ℝ},
  0 < η →
    ∀ {x x' y y' : E},
      DPTheory.Paper10.IsProxStep f η x y →
        DPTheory.Paper10.IsProxStep f η x' y' → ‖y - y'‖ ^ 2 ≤ inner ℝ (x - x') (y - y')
```

### `DPTheory.Paper10.prox_nonexpansive` (`theorem`, L1864)

```lean
theorem DPTheory.Paper10.prox_nonexpansive :
∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {f : E → ℝ} {η : ℝ},
  0 < η →
    ∀ {x x' y y' : E},
      DPTheory.Paper10.IsProxStep f η x y →
        DPTheory.Paper10.IsProxStep f η x' y' → ‖y - y'‖ ≤ ‖x - x'‖
```

### `DPTheory.Paper10.prox_step_stability` (`theorem`, L1876)

```lean
theorem DPTheory.Paper10.prox_step_stability :
∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {f f' : E → ℝ}
  {L η : ℝ},
  0 ≤ L →
    0 < η →
      DPTheory.Paper10.IsLipschitzOn f Set.univ L →
        DPTheory.Paper10.IsLipschitzOn f' Set.univ L →
          ∀ {x y y' : E},
            DPTheory.Paper10.IsProxStep f η x y →
              DPTheory.Paper10.IsProxStep f' η x y' → ‖y - y'‖ ≤ 2 * η * L
```

### `DPTheory.Paper10.strongly_convex_erm_stability` (`theorem`, L1893)

```lean
theorem DPTheory.Paper10.strongly_convex_erm_stability :
∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {Z : Type u_2}
  [inst_2 : DecidableEq Z] {n : ℕ},
  1 ≤ n →
    ∀ {W : Set E},
      Convex ℝ W →
        ∀ (f : Z → E → ℝ) {L lam : ℝ},
          0 ≤ L →
            0 < lam →
              (∀ (z : Z), ConvexOn ℝ W (f z)) →
                (∀ (z : Z), DPTheory.Paper10.IsLipschitzOn (f z) W L) →
                  ∀ (w₀ : E) {S S' : Fin n → Z},
                    DPTheory.HammingAdj S S' →
                      ∀ {wS wS' : E},
                        wS ∈ W →
                          wS' ∈ W →
                            (∀ w ∈ W,
                                1 / ↑n * ∑ i, f (S i) wS + lam / 2 * ‖wS - w₀‖ ^ 2 ≤
                                  1 / ↑n * ∑ i, f (S i) w + lam / 2 * ‖w - w₀‖ ^ 2) →
                              (∀ w ∈ W,
                                  1 / ↑n * ∑ i, f (S' i) wS' + lam / 2 * ‖wS' - w₀‖ ^ 2 ≤
                                    1 / ↑n * ∑ i, f (S' i) w + lam / 2 * ‖w - w₀‖ ^ 2) →
                                ‖wS - wS'‖ ≤ 2 * L / (lam * ↑n) ∧
                                  ∀ (z : Z), |f z wS - f z wS'| ≤ 2 * L ^ 2 / (lam * ↑n)
```

### `DPTheory.Paper10.projIcc_mem` (`theorem`, L1999)

```lean
theorem DPTheory.Paper10.projIcc_mem :
∀ {a b : ℝ}, a ≤ b → ∀ (x : ℝ), DPTheory.Paper10.projIcc a b x ∈ Set.Icc a b
```

### `DPTheory.Paper10.projIcc_eq_self` (`theorem`, L2002)

```lean
theorem DPTheory.Paper10.projIcc_eq_self :
∀ {a b x : ℝ}, x ∈ Set.Icc a b → DPTheory.Paper10.projIcc a b x = x
```

### `DPTheory.Paper10.projIcc_nonexpansive` (`theorem`, L2006)

```lean
theorem DPTheory.Paper10.projIcc_nonexpansive :
∀ (a b x y : ℝ), |DPTheory.Paper10.projIcc a b x - DPTheory.Paper10.projIcc a b y| ≤ |x - y|
```

### `DPTheory.Paper10.measurable_projIcc` (`theorem`, L2039)

```lean
theorem DPTheory.Paper10.measurable_projIcc :
∀ (a b : ℝ), Measurable (DPTheory.Paper10.projIcc a b)
```

### `DPTheory.Paper10.one_step_stability_1d` (`theorem`, L2042)

```lean
theorem DPTheory.Paper10.one_step_stability_1d :
∀ {a b η L : ℝ},
  0 < η →
    0 ≤ L →
      ∀ {f : ℝ → ℝ} {x x' gx gx' : ℝ},
        x ∈ Set.Icc a b →
          x' ∈ Set.Icc a b →
            DPTheory.Paper10.IsSubgradientOn f (Set.Icc a b) x gx →
              DPTheory.Paper10.IsSubgradientOn f (Set.Icc a b) x' gx' →
                |gx| ≤ L →
                  |gx'| ≤ L →
                    |DPTheory.Paper10.projIcc a b (x - η * gx) -
                          DPTheory.Paper10.projIcc a b (x' - η * gx')| ≤
                      max |x - x'| (2 * η * L)
```

### `DPTheory.Paper10.one_step_stability_1d_of_global_lipschitz` (`theorem`, L2148)

```lean
theorem DPTheory.Paper10.one_step_stability_1d_of_global_lipschitz :
∀ {a b η L : ℝ},
  0 < η →
    0 ≤ L →
      ∀ {f : ℝ → ℝ},
        DPTheory.Paper10.IsLipschitzOn f Set.univ L →
          ∀ {x x' gx gx' : ℝ},
            x ∈ Set.Icc a b →
              x' ∈ Set.Icc a b →
                DPTheory.Paper10.IsSubgradient f x gx →
                  DPTheory.Paper10.IsSubgradient f x' gx' →
                    |DPTheory.Paper10.projIcc a b (x - η * gx) -
                          DPTheory.Paper10.projIcc a b (x' - η * gx')| ≤
                      max |x - x'| (2 * η * L)
```

### `DPTheory.Paper10.sgd1dIter_mem` (`theorem`, L2187)

```lean
theorem DPTheory.Paper10.sgd1dIter_mem :
∀ {Z : Type u_1} {a b η : ℝ},
  a ≤ b →
    ∀ (g : Z → ℝ → ℝ) {x₀ : ℝ},
      x₀ ∈ Set.Icc a b →
        ∀ {m : ℕ} (S : Fin m → Z) (t : ℕ), DPTheory.Paper10.sgd1dIter a b η g x₀ S t ∈ Set.Icc a b
```

### `DPTheory.Paper10.sgd1dPreAvg_mem` (`theorem`, L2197)

```lean
theorem DPTheory.Paper10.sgd1dPreAvg_mem :
∀ {Z : Type u_1} {a b η : ℝ},
  a ≤ b →
    ∀ (g : Z → ℝ → ℝ) {x₀ : ℝ},
      x₀ ∈ Set.Icc a b →
        ∀ {m : ℕ} (S : Fin m → Z), DPTheory.Paper10.sgd1dPreAvg a b η g x₀ S ∈ Set.Icc a b
```

### `DPTheory.Paper10.sgd1d_sensitivity` (`theorem`, L2252)

```lean
theorem DPTheory.Paper10.sgd1d_sensitivity :
∀ {Z : Type u_1} [inst : DecidableEq Z] {a b η L : ℝ},
  a ≤ b →
    0 < η →
      0 ≤ L →
        ∀ (f g : Z → ℝ → ℝ),
          (∀ (z : Z),
              ∀ x ∈ Set.Icc a b, DPTheory.Paper10.IsSubgradientOn (f z) (Set.Icc a b) x (g z x)) →
            (∀ (z : Z), ∀ x ∈ Set.Icc a b, |g z x| ≤ L) →
              ∀ {x₀ : ℝ},
                x₀ ∈ Set.Icc a b →
                  ∀ {m : ℕ} {S S' : Fin m → Z},
                    DPTheory.HammingAdj S S' →
                      (∀ (t : ℕ),
                          |DPTheory.Paper10.sgd1dIter a b η g x₀ S t -
                                DPTheory.Paper10.sgd1dIter a b η g x₀ S' t| ≤
                            2 * η * L) ∧
                        |DPTheory.Paper10.sgd1dAvg a b η g x₀ S -
                              DPTheory.Paper10.sgd1dAvg a b η g x₀ S'| ≤
                          2 * η * L
```

### `DPTheory.Paper10.sgd1dPreAvg_sensitivity` (`theorem`, L2343)

```lean
theorem DPTheory.Paper10.sgd1dPreAvg_sensitivity :
∀ {Z : Type u_1} [inst : DecidableEq Z] {a b η L : ℝ},
  a ≤ b →
    0 < η →
      0 ≤ L →
        ∀ (f g : Z → ℝ → ℝ),
          (∀ (z : Z),
              ∀ x ∈ Set.Icc a b, DPTheory.Paper10.IsSubgradientOn (f z) (Set.Icc a b) x (g z x)) →
            (∀ (z : Z), ∀ x ∈ Set.Icc a b, |g z x| ≤ L) →
              ∀ {x₀ : ℝ},
                x₀ ∈ Set.Icc a b →
                  ∀ {m : ℕ} {S S' : Fin m → Z},
                    DPTheory.HammingAdj S S' →
                      |DPTheory.Paper10.sgd1dPreAvg a b η g x₀ S -
                            DPTheory.Paper10.sgd1dPreAvg a b η g x₀ S'| ≤
                        2 * η * L
```

### `DPTheory.Paper10.sgd1d_sensitivity_of_global_lipschitz` (`theorem`, L2372)

```lean
theorem DPTheory.Paper10.sgd1d_sensitivity_of_global_lipschitz :
∀ {Z : Type u_1} [inst : DecidableEq Z] {a b η L : ℝ},
  a ≤ b →
    0 < η →
      0 ≤ L →
        ∀ (f g : Z → ℝ → ℝ),
          (∀ (z : Z), DPTheory.Paper10.IsLipschitzOn (f z) Set.univ L) →
            (∀ (z : Z) (x : ℝ), DPTheory.Paper10.IsSubgradient (f z) x (g z x)) →
              ∀ {x₀ : ℝ},
                x₀ ∈ Set.Icc a b →
                  ∀ {m : ℕ} {S S' : Fin m → Z},
                    DPTheory.HammingAdj S S' →
                      (∀ (t : ℕ),
                          |DPTheory.Paper10.sgd1dIter a b η g x₀ S t -
                                DPTheory.Paper10.sgd1dIter a b η g x₀ S' t| ≤
                            2 * η * L) ∧
                        |DPTheory.Paper10.sgd1dAvg a b η g x₀ S -
                                DPTheory.Paper10.sgd1dAvg a b η g x₀ S'| ≤
                            2 * η * L ∧
                          |DPTheory.Paper10.sgd1dPreAvg a b η g x₀ S -
                                DPTheory.Paper10.sgd1dPreAvg a b η g x₀ S'| ≤
                            2 * η * L
```

### `DPTheory.Paper10.phasedSGD1d_slice_privacy` (`theorem`, L2394)

```lean
theorem DPTheory.Paper10.phasedSGD1d_slice_privacy :
∀ {Z : Type u_1} [inst : DecidableEq Z] {a b η L ε δ : ℝ},
  a ≤ b →
    0 < η →
      0 < L →
        0 < ε →
          ε ≤ 1 →
            0 < δ →
              δ < 1 / 2 →
                ∀ (f g : Z → ℝ → ℝ),
                  (∀ (z : Z),
                      ∀ x ∈ Set.Icc a b,
                        DPTheory.Paper10.IsSubgradientOn (f z) (Set.Icc a b) x (g z x)) →
                    (∀ (z : Z), ∀ x ∈ Set.Icc a b, |g z x| ≤ L) →
                      ∀ {x₀ : ℝ},
                        x₀ ∈ Set.Icc a b →
                          ∀ {m : ℕ},
                            have σ := 4 * η * L * √(Real.log (2 / δ)) / ε;
                            have v := Nonneg.mk (σ ^ 2) ⋯;
                            have M_raw :=
                              DPTheory.gaussianMech (DPTheory.Paper10.sgd1dAvg a b η g x₀) v;
                            have M_proj := fun S =>
                              MeasureTheory.Measure.map (DPTheory.Paper10.projIcc a b) (M_raw S);
                            DPTheory.ZCDP M_raw DPTheory.HammingAdj
                                (ε ^ 2 / (8 * Real.log (2 / δ))) ∧
                              DPTheory.ApproxDP M_proj DPTheory.HammingAdj ε δ
```

### `DPTheory.Paper10.phasedSGD1d_preAvg_slice_privacy` (`theorem`, L2442)

```lean
theorem DPTheory.Paper10.phasedSGD1d_preAvg_slice_privacy :
∀ {Z : Type u_1} [inst : DecidableEq Z] {a b η L ε δ : ℝ},
  a ≤ b →
    0 < η →
      0 < L →
        0 < ε →
          ε ≤ 1 →
            0 < δ →
              δ < 1 / 2 →
                ∀ (f g : Z → ℝ → ℝ),
                  (∀ (z : Z),
                      ∀ x ∈ Set.Icc a b,
                        DPTheory.Paper10.IsSubgradientOn (f z) (Set.Icc a b) x (g z x)) →
                    (∀ (z : Z), ∀ x ∈ Set.Icc a b, |g z x| ≤ L) →
                      ∀ {x₀ : ℝ},
                        x₀ ∈ Set.Icc a b →
                          ∀ {m : ℕ},
                            have σ := 4 * η * L * √(Real.log (2 / δ)) / ε;
                            have v := Nonneg.mk (σ ^ 2) ⋯;
                            have M_raw :=
                              DPTheory.gaussianMech (DPTheory.Paper10.sgd1dPreAvg a b η g x₀) v;
                            have M_proj := fun S =>
                              MeasureTheory.Measure.map (DPTheory.Paper10.projIcc a b) (M_raw S);
                            DPTheory.ZCDP M_raw DPTheory.HammingAdj
                                (ε ^ 2 / (8 * Real.log (2 / δ))) ∧
                              DPTheory.ProbApproxDP M_proj DPTheory.HammingAdj ε δ
```

### `DPTheory.Paper10.disjoint_slices_parallel_approxDP` (`theorem`, L2490)

```lean
theorem DPTheory.Paper10.disjoint_slices_parallel_approxDP :
∀ {n k : ℕ} {Z : Type u_1} [inst : DecidableEq Z] {m : Fin k → ℕ}
  (idx : (j : Fin k) → Fin (m j) → Fin n),
  (∀ (j : Fin k), Function.Injective (idx j)) →
    (∀ (j₁ j₂ : Fin k), j₁ ≠ j₂ → ∀ (a : Fin (m j₁)) (b : Fin (m j₂)), idx j₁ a ≠ idx j₂ b) →
      ∀ {β : Fin k → Type u_2} [inst_1 : (j : Fin k) → MeasurableSpace (β j)]
        (M : (j : Fin k) → (Fin (m j) → Z) → MeasureTheory.Measure (β j))
        [∀ (j : Fin k) (b : Fin (m j) → Z), MeasureTheory.IsProbabilityMeasure (M j b)] {ε δ : ℝ},
        0 ≤ ε →
          (∀ (j : Fin k), DPTheory.ApproxDP (M j) DPTheory.HammingAdj ε δ) →
            DPTheory.ApproxDP (fun S => MeasureTheory.Measure.pi fun j => M j fun t => S (idx j t))
              DPTheory.HammingAdj ε δ
```

### `DPTheory.Paper10.epsDeltaClose_compProd_right` (`theorem`, L2545)

```lean
theorem DPTheory.Paper10.epsDeltaClose_compProd_right :
∀ {β : Type u_1} {γ : Type u_2} [inst : MeasurableSpace β] [inst_1 : MeasurableSpace γ]
  {μ : MeasureTheory.Measure β} [MeasureTheory.IsProbabilityMeasure μ]
  {κ₁ κ₂ : ProbabilityTheory.Kernel β γ} [ProbabilityTheory.IsMarkovKernel κ₁]
  [ProbabilityTheory.IsMarkovKernel κ₂] {ε δ : ℝ},
  (∀ (b : β), DPTheory.EpsDeltaClose (κ₁ b) (κ₂ b) ε δ) →
    DPTheory.EpsDeltaClose (μ.compProd κ₁) (μ.compProd κ₂) ε δ
```

### `DPTheory.Paper10.epsDeltaClose_compProd_left` (`theorem`, L2562)

```lean
theorem DPTheory.Paper10.epsDeltaClose_compProd_left :
∀ {β : Type u_1} {γ : Type u_2} [inst : MeasurableSpace β] [inst_1 : MeasurableSpace γ]
  {μ ν : MeasureTheory.Measure β} [MeasureTheory.SFinite μ] [MeasureTheory.SFinite ν]
  {κ : ProbabilityTheory.Kernel β γ} [ProbabilityTheory.IsMarkovKernel κ] {ε δ : ℝ},
  DPTheory.EpsDeltaClose μ ν ε δ → DPTheory.EpsDeltaClose (μ.compProd κ) (ν.compProd κ) ε δ
```

### `DPTheory.Paper10.epsDeltaClose_map` (`theorem`, L2574)

```lean
theorem DPTheory.Paper10.epsDeltaClose_map :
∀ {β : Type u_1} {γ : Type u_2} [inst : MeasurableSpace β] [inst_1 : MeasurableSpace γ]
  {μ ν : MeasureTheory.Measure β} {f : β → γ},
  Measurable f →
    ∀ {ε δ : ℝ},
      DPTheory.EpsDeltaClose μ ν ε δ →
        DPTheory.EpsDeltaClose (MeasureTheory.Measure.map f μ) (MeasureTheory.Measure.map f ν) ε δ
```

### `DPTheory.Paper10.adaptive_disjoint_blocks_approxDP` (`theorem`, L2583)

```lean
theorem DPTheory.Paper10.adaptive_disjoint_blocks_approxDP :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {Adj : α → α → Prop}
  (κ : (j : ℕ) → α → ProbabilityTheory.Kernel (Fin j → β) β)
  [∀ (j : ℕ) (x : α), ProbabilityTheory.IsMarkovKernel (κ j x)] (k : ℕ) {ε δ : ℝ},
  0 ≤ ε →
    0 ≤ δ →
      (∀ (x y : α),
          Adj x y →
            (∀ j < k, κ j x = κ j y) ∨
              ∃ j₀ < k,
                (∀ (h : Fin j₀ → β), DPTheory.EpsDeltaClose ((κ j₀ x) h) ((κ j₀ y) h) ε δ) ∧
                  ∀ j < k, j ≠ j₀ → κ j x = κ j y) →
        DPTheory.ProbApproxDP (DPTheory.adaptivePi κ k) Adj ε δ
```

### `DPTheory.Paper10.adaptive_disjoint_slices_approxDP` (`theorem`, L2640)

```lean
theorem DPTheory.Paper10.adaptive_disjoint_slices_approxDP :
∀ {n k : ℕ} {Z : Type u_1} {β : Type u_2} [inst : DecidableEq Z] [inst_1 : MeasurableSpace β]
  [inst_2 : Nonempty β] {m : Fin k → ℕ} (idx : (j : Fin k) → Fin (m j) → Fin n),
  (∀ (j : Fin k), Function.Injective (idx j)) →
    (∀ (j₁ j₂ : Fin k), j₁ ≠ j₂ → ∀ (a : Fin (m j₁)) (b : Fin (m j₂)), idx j₁ a ≠ idx j₂ b) →
      ∀ (K : (j : Fin k) → (Fin (m j) → Z) → ProbabilityTheory.Kernel (Fin ↑j → β) β)
        [∀ (j : Fin k) (s : Fin (m j) → Z), ProbabilityTheory.IsMarkovKernel (K j s)] {ε δ : ℝ},
        0 ≤ ε →
          0 ≤ δ →
            (∀ (j : Fin k) (h : Fin ↑j → β),
                DPTheory.ApproxDP (fun s => (K j s) h) DPTheory.HammingAdj ε δ) →
              have κ := fun j S =>
                if hj : j < k then K ⟨j, hj⟩ fun t => S (idx ⟨j, hj⟩ t)
                else
                  ProbabilityTheory.Kernel.const (Fin j → β)
                    (MeasureTheory.Measure.dirac (Classical.arbitrary β));
              DPTheory.ProbApproxDP (DPTheory.adaptivePi κ k) DPTheory.HammingAdj ε δ
```

### `DPTheory.Paper10.measurable_gaussianReal_mean` (`theorem`, L2709)

```lean
theorem DPTheory.Paper10.measurable_gaussianReal_mean :
∀ (v : NNReal), Measurable fun μ => ProbabilityTheory.gaussianReal μ v
```

### `DPTheory.Paper10.instIsMarkovKernelProjGaussianKernel` (`theorem`, L2745)

```lean
theorem DPTheory.Paper10.instIsMarkovKernelProjGaussianKernel :
∀ (a b : ℝ) (v : NNReal) {γ : Type u_1} [inst : MeasurableSpace γ] (q : γ → ℝ) (hq : Measurable q),
  ProbabilityTheory.IsMarkovKernel (DPTheory.Paper10.projGaussianKernel a b v q hq)
```

### `DPTheory.Paper10.measurable_sgd1dIter` (`theorem`, L2750)

```lean
theorem DPTheory.Paper10.measurable_sgd1dIter :
∀ {Z : Type u_1} (a b η : ℝ) (g : Z → ℝ → ℝ),
  (∀ (z : Z), Measurable (g z)) →
    ∀ {m : ℕ} (S : Fin m → Z) (t : ℕ),
      Measurable fun x₀ => DPTheory.Paper10.sgd1dIter a b η g x₀ S t
```

### `DPTheory.Paper10.measurable_sgd1dPreAvg` (`theorem`, L2762)

```lean
theorem DPTheory.Paper10.measurable_sgd1dPreAvg :
∀ {Z : Type u_1} (a b η : ℝ) (g : Z → ℝ → ℝ),
  (∀ (z : Z), Measurable (g z)) →
    ∀ {m : ℕ} (S : Fin m → Z), Measurable fun x₀ => DPTheory.Paper10.sgd1dPreAvg a b η g x₀ S
```

### `DPTheory.Paper10.dyadicSliceOffset_add_lt` (`theorem`, L2771)

```lean
theorem DPTheory.Paper10.dyadicSliceOffset_add_lt :
∀ {n k : ℕ},
  1 ≤ n →
    ∀ (j : Fin k) (t : Fin (n / 2 ^ (↑j + 1))), ∑ i ∈ Finset.range ↑j, n / 2 ^ (i + 1) + ↑t < n
```

### `DPTheory.Paper10.dyadicSliceIdx_injective` (`theorem`, L2813)

```lean
theorem DPTheory.Paper10.dyadicSliceIdx_injective :
∀ {n k : ℕ} (hn : 1 ≤ n) (j : Fin k), Function.Injective (DPTheory.Paper10.dyadicSliceIdx hn j)
```

### `DPTheory.Paper10.dyadicSliceIdx_disjoint` (`theorem`, L2821)

```lean
theorem DPTheory.Paper10.dyadicSliceIdx_disjoint :
∀ {n k : ℕ} (hn : 1 ≤ n) (j₁ j₂ : Fin k),
  j₁ ≠ j₂ →
    ∀ (t₁ : Fin (n / 2 ^ (↑j₁ + 1))) (t₂ : Fin (n / 2 ^ (↑j₂ + 1))),
      DPTheory.Paper10.dyadicSliceIdx hn j₁ t₁ ≠ DPTheory.Paper10.dyadicSliceIdx hn j₂ t₂
```

### `DPTheory.Paper10.prevIterate_mem` (`theorem`, L2848)

```lean
theorem DPTheory.Paper10.prevIterate_mem :
∀ {a b : ℝ},
  a ≤ b → ∀ (x₀ : ℝ) (j : ℕ) (h : Fin j → ℝ), DPTheory.Paper10.prevIterate a b x₀ j h ∈ Set.Icc a b
```

### `DPTheory.Paper10.measurable_prevIterate` (`theorem`, L2853)

```lean
theorem DPTheory.Paper10.measurable_prevIterate :
∀ (a b x₀ : ℝ) (j : ℕ), Measurable (DPTheory.Paper10.prevIterate a b x₀ j)
```

### `DPTheory.Paper10.instIsMarkovKernelPhasedSGD1dPhaseKernel` (`theorem`, L2872)

```lean
theorem DPTheory.Paper10.instIsMarkovKernelPhasedSGD1dPhaseKernel :
∀ {Z : Type u_1} (a b η L ε δ x₀ : ℝ) (g : Z → ℝ → ℝ) (hg : ∀ (z : Z), Measurable (g z)) (j m : ℕ)
  (S : Fin m → Z),
  ProbabilityTheory.IsMarkovKernel
    (DPTheory.Paper10.phasedSGD1dPhaseKernel a b η L ε δ x₀ g hg j m S)
```

### `DPTheory.Paper10.phasedSGD1d_adaptive_privacy` (`theorem`, L2905)

```lean
theorem DPTheory.Paper10.phasedSGD1d_adaptive_privacy :
∀ {Z : Type u_1} [inst : DecidableEq Z] {n k : ℕ} (hn : 1 ≤ n) {a b η L ε δ x₀ : ℝ},
  a ≤ b →
    0 < η →
      0 < L →
        0 < ε →
          ε ≤ 1 →
            0 < δ →
              δ < 1 / 2 →
                ∀ (f g : Z → ℝ → ℝ) (hg : ∀ (z : Z), Measurable (g z)),
                  (∀ (z : Z),
                      ∀ x ∈ Set.Icc a b,
                        DPTheory.Paper10.IsSubgradientOn (f z) (Set.Icc a b) x (g z x)) →
                    (∀ (z : Z), ∀ x ∈ Set.Icc a b, |g z x| ≤ L) →
                      DPTheory.ProbApproxDP
                          (DPTheory.Paper10.phasedSGD1dTranscript hn k a b η L ε δ x₀ g hg)
                          DPTheory.HammingAdj ε δ ∧
                        (∀ (hk : 1 ≤ k),
                            DPTheory.ProbApproxDP
                              (fun S =>
                                MeasureTheory.Measure.map (fun h => h ⟨k - 1, ⋯⟩)
                                  (DPTheory.Paper10.phasedSGD1dTranscript hn k a b η L ε δ x₀ g hg
                                    S))
                              DPTheory.HammingAdj ε δ) ∧
                          ∑ j, n / 2 ^ (↑j + 1) < n
```

### `DPTheory.Paper10.online_subgrad_regret_1d` (`theorem`, L2983)

```lean
theorem DPTheory.Paper10.online_subgrad_regret_1d :
∀ {Z : Type u_1} {a b η L : ℝ},
  a ≤ b →
    0 < η →
      0 ≤ L →
        ∀ (f g : Z → ℝ → ℝ),
          (∀ (z : Z),
              ∀ x ∈ Set.Icc a b, DPTheory.Paper10.IsSubgradientOn (f z) (Set.Icc a b) x (g z x)) →
            (∀ (z : Z), ∀ x ∈ Set.Icc a b, |g z x| ≤ L) →
              ∀ {x₀ u : ℝ},
                x₀ ∈ Set.Icc a b →
                  u ∈ Set.Icc a b →
                    ∀ {m : ℕ} (S : Fin m → Z),
                      ∑ t, (f (S t) (DPTheory.Paper10.sgd1dIter a b η g x₀ S ↑t) - f (S t) u) ≤
                        (x₀ - u) ^ 2 / (2 * η) + ↑m * (η * L ^ 2 / 2)
```

### `DPTheory.Paper10.sgd1dPreAvg_excess_loss_1d` (`theorem`, L3057)

```lean
theorem DPTheory.Paper10.sgd1dPreAvg_excess_loss_1d :
∀ {Z : Type u_1} {a b η L : ℝ},
  a ≤ b →
    0 < η →
      0 ≤ L →
        ∀ (F : ℝ → ℝ),
          ConvexOn ℝ (Set.Icc a b) F →
            ∀ (g : Z → ℝ → ℝ),
              (∀ (z : Z),
                  ∀ x ∈ Set.Icc a b, DPTheory.Paper10.IsSubgradientOn F (Set.Icc a b) x (g z x)) →
                (∀ (z : Z), ∀ x ∈ Set.Icc a b, |g z x| ≤ L) →
                  ∀ {x₀ u : ℝ},
                    x₀ ∈ Set.Icc a b →
                      u ∈ Set.Icc a b →
                        ∀ {m : ℕ},
                          1 ≤ m →
                            ∀ (S : Fin m → Z),
                              F (DPTheory.Paper10.sgd1dPreAvg a b η g x₀ S) - F u ≤
                                (x₀ - u) ^ 2 / (2 * η * ↑m) + η * L ^ 2 / 2
```

### `DPTheory.Paper10.online_subgrad_regret_1d_postupdate` (`theorem`, L3097)

```lean
theorem DPTheory.Paper10.online_subgrad_regret_1d_postupdate :
∀ {Z : Type u_1} {a b η L : ℝ},
  a ≤ b →
    0 < η →
      0 ≤ L →
        ∀ (f g : Z → ℝ → ℝ),
          (∀ (z : Z), DPTheory.Paper10.IsLipschitzOn (f z) (Set.Icc a b) L) →
            (∀ (z : Z),
                ∀ x ∈ Set.Icc a b, DPTheory.Paper10.IsSubgradientOn (f z) (Set.Icc a b) x (g z x)) →
              (∀ (z : Z), ∀ x ∈ Set.Icc a b, |g z x| ≤ L) →
                ∀ {x₀ u : ℝ},
                  x₀ ∈ Set.Icc a b →
                    u ∈ Set.Icc a b →
                      ∀ {m : ℕ} (S : Fin m → Z),
                        ∑ t,
                            (f (S t) (DPTheory.Paper10.sgd1dIter a b η g x₀ S (↑t + 1)) -
                              f (S t) u) ≤
                          (x₀ - u) ^ 2 / (2 * η) + ↑m * (3 * η * L ^ 2 / 2)
```

### `DPTheory.Paper10.phasedSGD1d_query_count_lt_n` (`theorem`, L3153)

```lean
theorem DPTheory.Paper10.phasedSGD1d_query_count_lt_n :
∀ {n : ℕ}, 1 ≤ n → ∀ (k : ℕ), ∑ i ∈ Finset.range k, n / 2 ^ (i + 1) < n
```

### `DPTheory.Paper10.phasedSGD1d_telescoping_risk` (`theorem`, L3188)

```lean
theorem DPTheory.Paper10.phasedSGD1d_telescoping_risk :
∀ {k : ℕ},
  1 ≤ k →
    ∀ {R L η c_priv : ℝ},
      0 < R →
        0 < L →
          0 < η →
            0 ≤ c_priv →
              ∀ {n : ℝ},
                4 ≤ n →
                  ∀ (n_i : ℕ → ℝ),
                    (∀ i < k, n / 2 ^ (i + 2) ≤ n_i i) →
                      ∀ (Fbar Fw : ℕ → ℝ) (Fstar : ℝ),
                        Fbar 0 - Fstar ≤ R ^ 2 / (2 * η * n_i 0) + η * L ^ 2 / 2 →
                          (∀ (i : ℕ),
                              1 ≤ i →
                                i < k →
                                  Fbar i - Fbar (i - 1) ≤
                                    (c_priv * 4 ^ (-(↑i - 1)) * η * L) ^ 2 /
                                        (2 * (4 ^ (-↑i) * η) * n_i i) +
                                      4 ^ (-↑i) * η * L ^ 2 / 2) →
                            Fw (k - 1) - Fbar (k - 1) ≤ L * (c_priv * 4 ^ (-(↑k - 1)) * η * L) →
                              Fw (k - 1) - Fstar ≤
                                2 * R ^ 2 / (η * n) + η * L ^ 2 * (2 / 3 + 32 * c_priv ^ 2 / n) +
                                  c_priv * η * L ^ 2 * 4 ^ (-(↑k - 1))
```

### `DPTheory.Paper10.phasedSGD1d_optimized_risk_and_queries` (`theorem`, L3341)

```lean
theorem DPTheory.Paper10.phasedSGD1d_optimized_risk_and_queries :
∀ {n_nat k : ℕ},
  4 ≤ n_nat →
    1 ≤ k →
      ∀ {R L c_priv : ℝ},
        0 < R →
          0 < L →
            0 ≤ c_priv →
              √↑n_nat ≤ 4 ^ (k - 1) →
                ∀ (n_i : ℕ → ℝ),
                  (∀ i < k, ↑n_nat / 2 ^ (i + 2) ≤ n_i i) →
                    ∀ (Fbar Fw : ℕ → ℝ) (Fstar : ℝ),
                      (have η := R / L / (√↑n_nat + c_priv);
                        Fbar 0 - Fstar ≤ R ^ 2 / (2 * η * n_i 0) + η * L ^ 2 / 2) →
                        (have η := R / L / (√↑n_nat + c_priv);
                          ∀ (i : ℕ),
                            1 ≤ i →
                              i < k →
                                Fbar i - Fbar (i - 1) ≤
                                  (c_priv * 4 ^ (-(↑i - 1)) * η * L) ^ 2 /
                                      (2 * (4 ^ (-↑i) * η) * n_i i) +
                                    4 ^ (-↑i) * η * L ^ 2 / 2) →
                          (have η := R / L / (√↑n_nat + c_priv);
                            Fw (k - 1) - Fbar (k - 1) ≤ L * (c_priv * 4 ^ (-(↑k - 1)) * η * L)) →
                            Fw (k - 1) - Fstar ≤
                                4 * R * L / √↑n_nat + 34 * R * L * c_priv / ↑n_nat ∧
                              ∑ i ∈ Finset.range k, n_nat / 2 ^ (i + 1) < n_nat
```

### `DPTheory.Paper10.IID1d.Problem.mg` (`theorem`, L3519)

```lean
theorem DPTheory.Paper10.IID1d.Problem.mg :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] (D : DPTheory.Paper10.IID1d.Problem Z) (z : Z),
  Measurable (D.g z)
```

### `DPTheory.Paper10.IID1d.Run.instIsMarkovKernelForallFinRealPhase` (`theorem`, L3550)

```lean
theorem DPTheory.Paper10.IID1d.Run.instIsMarkovKernelForallFinRealPhase :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {n : ℕ} (d : DPTheory.Paper10.IID1d.Run Z n) (j : ℕ)
  (S : Fin n → Z), ProbabilityTheory.IsMarkovKernel (d.phase j S)
```

### `DPTheory.Paper10.IID1d.Run.start_mem` (`theorem`, L3554)

```lean
theorem DPTheory.Paper10.IID1d.Run.start_mem :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {n : ℕ} (d : DPTheory.Paper10.IID1d.Run Z n) (j : ℕ)
  (p : DPTheory.Paper10.IID1d.Run.State Z n j), d.start j p ∈ Set.Icc d.a d.b
```

### `DPTheory.Paper10.IID1d.Run.iter_mem` (`theorem`, L3556)

```lean
theorem DPTheory.Paper10.IID1d.Run.iter_mem :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {n : ℕ} (d : DPTheory.Paper10.IID1d.Run Z n) (j t : ℕ)
  (p : DPTheory.Paper10.IID1d.Run.State Z n j), d.iter j t p ∈ Set.Icc d.a d.b
```

### `DPTheory.Paper10.IID1d.Run.avg_mem` (`theorem`, L3558)

```lean
theorem DPTheory.Paper10.IID1d.Run.avg_mem :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {n : ℕ} (d : DPTheory.Paper10.IID1d.Run Z n) (j : ℕ)
  (p : DPTheory.Paper10.IID1d.Run.State Z n j), d.avg j p ∈ Set.Icc d.a d.b
```

### `DPTheory.Paper10.IID1d.Run.mstart` (`theorem`, L3561)

```lean
theorem DPTheory.Paper10.IID1d.Run.mstart :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {n : ℕ} (d : DPTheory.Paper10.IID1d.Run Z n) (j : ℕ),
  Measurable (d.start j)
```

### `DPTheory.Paper10.IID1d.Run.miter` (`theorem`, L3564)

```lean
theorem DPTheory.Paper10.IID1d.Run.miter :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {n : ℕ} (d : DPTheory.Paper10.IID1d.Run Z n) (j t : ℕ),
  Measurable (d.iter j t)
```

### `DPTheory.Paper10.IID1d.Run.mavg` (`theorem`, L3575)

```lean
theorem DPTheory.Paper10.IID1d.Run.mavg :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {n : ℕ} (d : DPTheory.Paper10.IID1d.Run Z n) (j : ℕ),
  Measurable (d.avg j)
```

### `DPTheory.Paper10.IID1d.Run.mprefix` (`theorem`, L3581)

```lean
theorem DPTheory.Paper10.IID1d.Run.mprefix :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {n : ℕ} (d : DPTheory.Paper10.IID1d.Run Z n) (j : ℕ),
  Measurable (DPTheory.adaptivePi d.phase j)
```

### `DPTheory.Paper10.IID1d.Run.instIsMarkovKernelForallFinForallRealHistory` (`theorem`, L3598)

```lean
theorem DPTheory.Paper10.IID1d.Run.instIsMarkovKernelForallFinForallRealHistory :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {n : ℕ} (d : DPTheory.Paper10.IID1d.Run Z n) (j : ℕ),
  ProbabilityTheory.IsMarkovKernel (d.history j)
```

### `DPTheory.Paper10.IID1d.Run.instIsProbabilityMeasureProdForallFinForallRealJoint` (`theorem`, L3602)

```lean
theorem DPTheory.Paper10.IID1d.Run.instIsProbabilityMeasureProdForallFinForallRealJoint :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {n : ℕ} (d : DPTheory.Paper10.IID1d.Run Z n)
  (P : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure P] (j : ℕ),
  MeasureTheory.IsProbabilityMeasure (d.joint P j)
```

### `DPTheory.Paper10.IID1d.Run.mbefore` (`theorem`, L3609)

```lean
theorem DPTheory.Paper10.IID1d.Run.mbefore :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {n : ℕ} (j : ℕ),
  Measurable (DPTheory.Paper10.IID1d.Run.before j)
```

### `DPTheory.Paper10.IID1d.Run.mcomp` (`theorem`, L3617)

```lean
theorem DPTheory.Paper10.IID1d.Run.mcomp :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {n : ℕ} (d : DPTheory.Paper10.IID1d.Run Z n) (u : ℝ)
  (j : ℕ), Measurable (d.comp u j)
```

### `DPTheory.Paper10.IID1d.Run.comp_mem` (`theorem`, L3622)

```lean
theorem DPTheory.Paper10.IID1d.Run.comp_mem :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {n : ℕ} (d : DPTheory.Paper10.IID1d.Run Z n) {u : ℝ},
  u ∈ Set.Icc d.a d.b →
    ∀ (j : ℕ) (p : DPTheory.Paper10.IID1d.Run.State Z n j), d.comp u j p ∈ Set.Icc d.a d.b
```

### `DPTheory.Paper10.IID1d.Run.independent` (`theorem`, L3628)

```lean
theorem DPTheory.Paper10.IID1d.Run.independent :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {n : ℕ} (d : DPTheory.Paper10.IID1d.Run Z n) (j : ℕ)
  (t : Fin (DPTheory.Paper10.IID1d.Run.size n j)) (S T : Fin n → Z),
  (∀ (l : Fin n), l ≠ d.idx j t → S l = T l) →
    (d.history j) S = (d.history j) T ∧
      (∀ (y : Fin j → ℝ), d.iter j ↑t (S, y) = d.iter j ↑t (T, y)) ∧
        ∀ (u : ℝ) (y : Fin j → ℝ), d.comp u j (S, y) = d.comp u j (T, y)
```

### `DPTheory.Paper10.IID1d.Run.mpop` (`theorem`, L3673)

```lean
theorem DPTheory.Paper10.IID1d.Run.mpop :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {n : ℕ} (d : DPTheory.Paper10.IID1d.Run Z n)
  (P : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure P], Measurable (d.pop P)
```

### `DPTheory.Paper10.IID1d.Run.pop_bound` (`theorem`, L3677)

```lean
theorem DPTheory.Paper10.IID1d.Run.pop_bound :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {n : ℕ} (d : DPTheory.Paper10.IID1d.Run Z n)
  (P : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure P] {x : ℝ},
  x ∈ Set.Icc d.a d.b → |d.pop P x| ≤ d.B
```

### `DPTheory.Paper10.IID1d.Run.lossInt` (`theorem`, L3682)

```lean
theorem DPTheory.Paper10.IID1d.Run.lossInt :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {n : ℕ} (d : DPTheory.Paper10.IID1d.Run Z n)
  (P : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure P] {x : ℝ},
  x ∈ Set.Icc d.a d.b → MeasureTheory.Integrable (fun z => d.f z x) P
```

### `DPTheory.Paper10.IID1d.Run.popInt` (`theorem`, L3685)

```lean
theorem DPTheory.Paper10.IID1d.Run.popInt :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {n : ℕ} (d : DPTheory.Paper10.IID1d.Run Z n)
  (P : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure P] {X : Type u_2}
  [inst_2 : MeasurableSpace X] {μ : MeasureTheory.Measure X} [MeasureTheory.IsFiniteMeasure μ]
  {v : X → ℝ},
  Measurable v →
    (∀ (p : X), v p ∈ Set.Icc d.a d.b) → MeasureTheory.Integrable (fun p => d.pop P (v p)) μ
```

### `DPTheory.Paper10.IID1d.Run.jensen` (`theorem`, L3690)

```lean
theorem DPTheory.Paper10.IID1d.Run.jensen :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {n : ℕ} (d : DPTheory.Paper10.IID1d.Run Z n)
  (P : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure P] (j : ℕ),
  1 ≤ DPTheory.Paper10.IID1d.Run.size n j →
    ∀ (p : DPTheory.Paper10.IID1d.Run.State Z n j),
      d.pop P (d.avg j p) ≤
        1 / ↑(DPTheory.Paper10.IID1d.Run.size n j) * ∑ t, d.pop P (d.iter j (↑t) p)
```

### `DPTheory.Paper10.IID1d.Run.dist_bound` (`theorem`, L3712)

```lean
theorem DPTheory.Paper10.IID1d.Run.dist_bound :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {n : ℕ} (d : DPTheory.Paper10.IID1d.Run Z n) {x y : ℝ},
  x ∈ Set.Icc d.a d.b → y ∈ Set.Icc d.a d.b → |(x - y) ^ 2| ≤ (d.b - d.a) ^ 2
```

### `DPTheory.Paper10.IID1d.Run.batch` (`theorem`, L3720)

```lean
theorem DPTheory.Paper10.IID1d.Run.batch :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {n : ℕ} (d : DPTheory.Paper10.IID1d.Run Z n)
  (P : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure P] {u : ℝ},
  u ∈ Set.Icc d.a d.b →
    ∀ (j : ℕ),
      1 ≤ DPTheory.Paper10.IID1d.Run.size n j →
        d.risk P j - ∫ (p : (Fin n → Z) × (Fin j → ℝ)), d.pop P (d.comp u j p) ∂d.joint P j ≤
          (∫ (p : (Fin n → Z) × (Fin j → ℝ)), (d.start j p - d.comp u j p) ^ 2 ∂d.joint P j) /
              (2 * d.step j * ↑(DPTheory.Paper10.IID1d.Run.size n j)) +
            d.step j * d.L ^ 2 / 2
```

### `DPTheory.Paper10.IID1d.Run.previous` (`theorem`, L3777)

```lean
theorem DPTheory.Paper10.IID1d.Run.previous :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {n : ℕ} (d : DPTheory.Paper10.IID1d.Run Z n) (j : ℕ)
  (p : DPTheory.Paper10.IID1d.Run.State Z n j) (x u : ℝ),
  d.comp u (j + 1) (d.push j p x) = d.avg j p
```

### `DPTheory.Paper10.IID1d.Run.pushed` (`theorem`, L3784)

```lean
theorem DPTheory.Paper10.IID1d.Run.pushed :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {n : ℕ} (d : DPTheory.Paper10.IID1d.Run Z n) (j : ℕ)
  (p : DPTheory.Paper10.IID1d.Run.State Z n j) (x : ℝ),
  d.start (j + 1) (d.push j p x) = DPTheory.Paper10.projIcc d.a d.b x
```

### `DPTheory.Paper10.IID1d.Run.transition` (`theorem`, L3790)

```lean
theorem DPTheory.Paper10.IID1d.Run.transition :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {n : ℕ} (d : DPTheory.Paper10.IID1d.Run Z n)
  (P : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure P] (j : ℕ)
  (F : DPTheory.Paper10.IID1d.Run.State Z n (j + 1) → ℝ),
  Measurable F →
    ∀ {B : ℝ},
      (∀ (p : DPTheory.Paper10.IID1d.Run.State Z n (j + 1)), |F p| ≤ B) →
        ∫ (p : (Fin n → Z) × (Fin (j + 1) → ℝ)), F p ∂d.joint P (j + 1) =
          ∫ (S : Fin n → Z),
            ∫ (h : Fin j → ℝ),
              ∫ (x : ℝ),
                F
                  (d.push j (S, h)
                    x) ∂ProbabilityTheory.gaussianReal (d.avg j (S, h))
                  (d.noiseVar j) ∂(d.history j) S ∂MeasureTheory.Measure.pi fun x => P
```

### `DPTheory.Paper10.IID1d.Run.prior` (`theorem`, L3809)

```lean
theorem DPTheory.Paper10.IID1d.Run.prior :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {n : ℕ} (d : DPTheory.Paper10.IID1d.Run Z n)
  (P : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure P],
  ∀ u ∈ Set.Icc d.a d.b,
    ∀ (j : ℕ),
      ∫ (p : (Fin n → Z) × (Fin (j + 1) → ℝ)), d.pop P (d.comp u (j + 1) p) ∂d.joint P (j + 1) =
        d.risk P j
```

### `DPTheory.Paper10.IID1d.Run.second` (`theorem`, L3839)

```lean
theorem DPTheory.Paper10.IID1d.Run.second :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {n : ℕ} (d : DPTheory.Paper10.IID1d.Run Z n)
  (P : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure P] {u : ℝ},
  u ∈ Set.Icc d.a d.b →
    ∀ (j : ℕ),
      ∫ (p : (Fin n → Z) × (Fin (j + 1) → ℝ)),
          (d.start (j + 1) p - d.comp u (j + 1) p) ^ 2 ∂d.joint P (j + 1) ≤
        d.sd j ^ 2
```

### `DPTheory.Paper10.IID1d.Run.perturb` (`theorem`, L3849)

```lean
theorem DPTheory.Paper10.IID1d.Run.perturb :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {n : ℕ} (d : DPTheory.Paper10.IID1d.Run Z n)
  (P : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure P] (j : ℕ),
  d.released P j - d.risk P j ≤ d.L * d.sd j
```

### `DPTheory.Paper10.IID1d.Run.transcript` (`theorem`, L3890)

```lean
theorem DPTheory.Paper10.IID1d.Run.transcript :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {n : ℕ} (d : DPTheory.Paper10.IID1d.Run Z n) (k : ℕ)
  (S : Fin n → Z),
  DPTheory.Paper10.phasedSGD1dTranscript ⋯ k d.a d.b d.η d.L d.ε d.δ d.x₀ d.g ⋯ S = (d.history k) S
```

### `DPTheory.Paper10.IID1d.Run.next_history` (`theorem`, L3906)

```lean
theorem DPTheory.Paper10.IID1d.Run.next_history :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {n : ℕ} (d : DPTheory.Paper10.IID1d.Run Z n) (j : ℕ)
  (S : Fin n → Z),
  (d.history (j + 1)) S =
    MeasureTheory.Measure.map (fun p => Fin.snoc p.1 p.2) (((d.history j) S).compProd (d.phase j S))
```

### `DPTheory.Paper10.IID1d.Run.last_mem` (`theorem`, L3913)

```lean
theorem DPTheory.Paper10.IID1d.Run.last_mem :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {n : ℕ} (d : DPTheory.Paper10.IID1d.Run Z n) (j : ℕ)
  (S : Fin n → Z), ∀ᵐ (h : Fin (j + 1) → ℝ) ∂(d.history (j + 1)) S, h (Fin.last j) ∈ Set.Icc d.a d.b
```

### `DPTheory.Paper10.IID1d.Run.output` (`theorem`, L3925)

```lean
theorem DPTheory.Paper10.IID1d.Run.output :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {n : ℕ} (d : DPTheory.Paper10.IID1d.Run Z n)
  (P : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure P] (j : ℕ),
  (∫ (S : Fin n → Z),
      ∫ (x : ℝ),
        d.pop P
          x ∂MeasureTheory.Measure.map (fun h => h (Fin.last j))
          (DPTheory.Paper10.phasedSGD1dTranscript ⋯ (j + 1) d.a d.b d.η d.L d.ε d.δ d.x₀ d.g ⋯
            S) ∂MeasureTheory.Measure.pi fun x => P) =
    d.released P j
```

### `DPTheory.Paper10.IID1d.Run.first` (`theorem`, L3938)

```lean
theorem DPTheory.Paper10.IID1d.Run.first :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {n : ℕ} (d : DPTheory.Paper10.IID1d.Run Z n)
  (P : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure P] {u : ℝ},
  u ∈ Set.Icc d.a d.b →
    1 ≤ DPTheory.Paper10.IID1d.Run.size n 0 →
      d.risk P 0 - d.pop P u ≤
        (d.b - d.a) ^ 2 / (2 * d.η * ↑(DPTheory.Paper10.IID1d.Run.size n 0)) + d.η * d.L ^ 2 / 2
```

### `DPTheory.Paper10.IID1d.Run.later` (`theorem`, L3950)

```lean
theorem DPTheory.Paper10.IID1d.Run.later :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {n : ℕ} (d : DPTheory.Paper10.IID1d.Run Z n)
  (P : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure P] {u : ℝ},
  u ∈ Set.Icc d.a d.b →
    ∀ (i : ℕ),
      1 ≤ DPTheory.Paper10.IID1d.Run.size n (i + 1) →
        d.risk P (i + 1) - d.risk P i ≤
          d.sd i ^ 2 / (2 * d.step (i + 1) * ↑(DPTheory.Paper10.IID1d.Run.size n (i + 1))) +
            d.step (i + 1) * d.L ^ 2 / 2
```

### `DPTheory.Paper10.IID1d.schedule` (`theorem`, L3963)

```lean
theorem DPTheory.Paper10.IID1d.schedule :
∀ {n : ℕ},
  4 ≤ n →
    1 ≤ Nat.log 2 n ∧
      √↑n ≤ 4 ^ (Nat.log 2 n - 1) ∧
        ∀ i < Nat.log 2 n,
          1 ≤ DPTheory.Paper10.IID1d.Run.size n i ∧
            ↑n / 2 ^ (i + 2) ≤ ↑(DPTheory.Paper10.IID1d.Run.size n i)
```

### `DPTheory.Paper10.IID1d.Run.sd_eq` (`theorem`, L3987)

```lean
theorem DPTheory.Paper10.IID1d.Run.sd_eq :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {n : ℕ} (d : DPTheory.Paper10.IID1d.Run Z n) (i : ℕ),
  d.sd i = DPTheory.Paper10.IID1d.cost d.ε d.δ * 4 ^ (-↑i) * d.η * d.L
```

### `DPTheory.Paper10.IID1d.Run.boundRisk` (`theorem`, L3998)

```lean
theorem DPTheory.Paper10.IID1d.Run.boundRisk :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {n : ℕ} (d : DPTheory.Paper10.IID1d.Run Z n)
  (P : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure P],
  4 ≤ n →
    d.η = DPTheory.Paper10.IID1d.learningRate n (d.b - d.a) d.L d.ε d.δ →
      ∀ {u : ℝ},
        u ∈ Set.Icc d.a d.b →
          d.released P (Nat.log 2 n - 1) - d.pop P u ≤
            DPTheory.Paper10.IID1d.rate n (d.b - d.a) d.L d.ε d.δ
```

### `DPTheory.Paper10.IID1d.Run.output_eq` (`theorem`, L4024)

```lean
theorem DPTheory.Paper10.IID1d.Run.output_eq :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] {n : ℕ} (d : DPTheory.Paper10.IID1d.Run Z n)
  (P : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure P] (k : ℕ) (hk : 1 ≤ k),
  (∫ (S : Fin n → Z),
      ∫ (x : ℝ),
        d.pop P
          x ∂MeasureTheory.Measure.map (fun h => h ⟨k - 1, ⋯⟩)
          (DPTheory.Paper10.phasedSGD1dTranscript ⋯ k d.a d.b d.η d.L d.ε d.δ d.x₀ d.g ⋯
            S) ∂MeasureTheory.Measure.pi fun x => P) =
    d.released P (k - 1)
```

### `DPTheory.Paper10.phasedSGD1d_iid_privacy_risk` (`theorem`, L4037)

```lean
theorem DPTheory.Paper10.phasedSGD1d_iid_privacy_risk :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] [inst_1 : DecidableEq Z]
  (D : DPTheory.Paper10.IID1d.Problem Z) (P : MeasureTheory.Measure Z)
  [MeasureTheory.IsProbabilityMeasure P] {n : ℕ} (hn : 4 ≤ n) {ε δ : ℝ},
  0 < ε →
    ε ≤ 1 →
      0 < δ →
        δ < 1 / 2 →
          ∀ (x₀ : ℝ),
            let k := Nat.log 2 n;
            have η := DPTheory.Paper10.IID1d.learningRate n (D.b - D.a) D.L ε δ;
            have M := DPTheory.Paper10.phasedSGD1dTranscript ⋯ k D.a D.b η D.L ε δ x₀ D.g ⋯;
            have out := fun S => MeasureTheory.Measure.map (fun h => h ⟨k - 1, ⋯⟩) (M S);
            DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ ∧
              DPTheory.ProbApproxDP out DPTheory.HammingAdj ε δ ∧
                ∀ u ∈ Set.Icc D.a D.b,
                  (∫ (S : Fin n → Z),
                        ∫ (x : ℝ), D.pop P x ∂out S ∂MeasureTheory.Measure.pi fun x => P) -
                      D.pop P u ≤
                    DPTheory.Paper10.IID1d.rate n (D.b - D.a) D.L ε δ
```

### `DPTheory.Paper10.boolPrediction1d_pop` (`theorem`, L4103)

```lean
theorem DPTheory.Paper10.boolPrediction1d_pop :
∀ {q : ℝ},
  0 ≤ q →
    q ≤ 1 →
      ∀ (x : ℝ),
        DPTheory.Paper10.boolPrediction1d.pop (DPTheory.Paper10.bernoulliBool q) x =
          (1 - q) * x + q * (1 - x)
```

### `DPTheory.Paper10.mkVec2_zero` (`theorem`, L4189)

```lean
theorem DPTheory.Paper10.mkVec2_zero :
∀ (x y : ℝ), (DPTheory.Paper10.mkVec2 x y).ofLp 0 = x
```

### `DPTheory.Paper10.mkVec2_one` (`theorem`, L4192)

```lean
theorem DPTheory.Paper10.mkVec2_one :
∀ (x y : ℝ), (DPTheory.Paper10.mkVec2 x y).ofLp 1 = y
```

### `DPTheory.Paper10.norm_sq_vec2` (`theorem`, L4198)

```lean
theorem DPTheory.Paper10.norm_sq_vec2 :
∀ (v : DPTheory.Paper10.Vec2), ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2
```

### `DPTheory.Paper10.inner_vec2` (`theorem`, L4202)

```lean
theorem DPTheory.Paper10.inner_vec2 :
∀ (u v : DPTheory.Paper10.Vec2), inner ℝ u v = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1
```

### `DPTheory.Paper10.vec2_ext` (`theorem`, L4206)

```lean
theorem DPTheory.Paper10.vec2_ext :
∀ {u v : DPTheory.Paper10.Vec2}, u.ofLp 0 = v.ofLp 0 → u.ofLp 1 = v.ofLp 1 → u = v
```

### `DPTheory.Paper10.norm_e1` (`theorem`, L4212)

```lean
theorem DPTheory.Paper10.norm_e1 :
‖DPTheory.Paper10.e1‖ = 1
```

### `DPTheory.Paper10.norm_ge_coord0` (`theorem`, L4216)

```lean
theorem DPTheory.Paper10.norm_ge_coord0 :
∀ (v : DPTheory.Paper10.Vec2), v.ofLp 0 ≤ ‖v‖
```

### `DPTheory.Paper10.projBall2_eq_self` (`theorem`, L4224)

```lean
theorem DPTheory.Paper10.projBall2_eq_self :
∀ {r : ℝ} {w : DPTheory.Paper10.Vec2}, ‖w‖ ≤ r → DPTheory.Paper10.projBall2 r w = w
```

### `DPTheory.Paper10.linLossNeg_convex` (`theorem`, L4236)

```lean
theorem DPTheory.Paper10.linLossNeg_convex :
∀ (L : ℝ), ConvexOn ℝ Set.univ (DPTheory.Paper10.linLossNeg L)
```

### `DPTheory.Paper10.linLossPos_convex` (`theorem`, L4241)

```lean
theorem DPTheory.Paper10.linLossPos_convex :
∀ (L : ℝ), ConvexOn ℝ Set.univ (DPTheory.Paper10.linLossPos L)
```

### `DPTheory.Paper10.linLossNeg_lipschitz` (`theorem`, L4246)

```lean
theorem DPTheory.Paper10.linLossNeg_lipschitz :
∀ {L : ℝ}, 0 ≤ L → DPTheory.Paper10.IsLipschitzOn (DPTheory.Paper10.linLossNeg L) Set.univ L
```

### `DPTheory.Paper10.linLossPos_lipschitz` (`theorem`, L4261)

```lean
theorem DPTheory.Paper10.linLossPos_lipschitz :
∀ {L : ℝ}, 0 ≤ L → DPTheory.Paper10.IsLipschitzOn (DPTheory.Paper10.linLossPos L) Set.univ L
```

### `DPTheory.Paper10.linLossNeg_subgradient` (`theorem`, L4275)

```lean
theorem DPTheory.Paper10.linLossNeg_subgradient :
∀ (L : ℝ) (x : DPTheory.Paper10.Vec2),
  DPTheory.Paper10.IsSubgradient (DPTheory.Paper10.linLossNeg L) x (-L • DPTheory.Paper10.e1)
```

### `DPTheory.Paper10.linLossPos_subgradient` (`theorem`, L4282)

```lean
theorem DPTheory.Paper10.linLossPos_subgradient :
∀ (L : ℝ) (x : DPTheory.Paper10.Vec2),
  DPTheory.Paper10.IsSubgradient (DPTheory.Paper10.linLossPos L) x (L • DPTheory.Paper10.e1)
```

### `DPTheory.Paper10.hingeLoss_convex` (`theorem`, L4289)

```lean
theorem DPTheory.Paper10.hingeLoss_convex :
∀ {L : ℝ},
  0 ≤ L → ∀ (u : DPTheory.Paper10.Vec2), ConvexOn ℝ Set.univ (DPTheory.Paper10.hingeLoss L u)
```

### `DPTheory.Paper10.hingeLoss_lipschitz` (`theorem`, L4302)

```lean
theorem DPTheory.Paper10.hingeLoss_lipschitz :
∀ {L : ℝ},
  0 ≤ L →
    ∀ {u : DPTheory.Paper10.Vec2},
      ‖u‖ = 1 → DPTheory.Paper10.IsLipschitzOn (DPTheory.Paper10.hingeLoss L u) Set.univ L
```

### `DPTheory.Paper10.hingeLoss_subgradient_pos` (`theorem`, L4315)

```lean
theorem DPTheory.Paper10.hingeLoss_subgradient_pos :
∀ {L : ℝ},
  0 ≤ L →
    ∀ {u x : DPTheory.Paper10.Vec2},
      0 < inner ℝ u x → DPTheory.Paper10.IsSubgradient (DPTheory.Paper10.hingeLoss L u) x (L • u)
```

### `DPTheory.Paper10.hingeLoss_subgradient_neg` (`theorem`, L4325)

```lean
theorem DPTheory.Paper10.hingeLoss_subgradient_neg :
∀ {L : ℝ},
  0 ≤ L →
    ∀ {u x : DPTheory.Paper10.Vec2},
      inner ℝ u x < 0 → DPTheory.Paper10.IsSubgradient (DPTheory.Paper10.hingeLoss L u) x (-L • u)
```

### `DPTheory.Paper10.orthDir_norm` (`theorem`, L4340)

```lean
theorem DPTheory.Paper10.orthDir_norm :
∀ {v : DPTheory.Paper10.Vec2}, 0 < ‖v‖ → ‖DPTheory.Paper10.orthDir v‖ = 1
```

### `DPTheory.Paper10.orthDir_inner_self` (`theorem`, L4350)

```lean
theorem DPTheory.Paper10.orthDir_inner_self :
∀ {v : DPTheory.Paper10.Vec2}, 0 < ‖v‖ → inner ℝ (DPTheory.Paper10.orthDir v) v = 0
```

### `DPTheory.Paper10.hingeDir_norm` (`theorem`, L4361)

```lean
theorem DPTheory.Paper10.hingeDir_norm :
∀ (τ : ℝ) {v : DPTheory.Paper10.Vec2}, 0 < ‖v‖ → ‖DPTheory.Paper10.hingeDir τ v‖ = 1
```

### `DPTheory.Paper10.hingeDir_inner_self` (`theorem`, L4373)

```lean
theorem DPTheory.Paper10.hingeDir_inner_self :
∀ (τ : ℝ) {v : DPTheory.Paper10.Vec2},
  0 < ‖v‖ → inner ℝ (DPTheory.Paper10.hingeDir τ v) v = τ * ‖v‖ / √(1 + τ ^ 2)
```

### `DPTheory.Paper10.zigzagPair_symm` (`theorem`, L4401)

```lean
theorem DPTheory.Paper10.zigzagPair_symm :
∀ (L η τ : ℝ) (t : ℕ),
  (DPTheory.Paper10.zigzagPair L η τ t).1 + (DPTheory.Paper10.zigzagPair L η τ t).2 = 0
```

### `DPTheory.Paper10.zigzagPair_eq_half_diff` (`theorem`, L4415)

```lean
theorem DPTheory.Paper10.zigzagPair_eq_half_diff :
∀ (L η τ : ℝ) (t : ℕ),
  (DPTheory.Paper10.zigzagPair L η τ t).1 = (1 / 2) • DPTheory.Paper10.zigzagDiff L η τ t ∧
    (DPTheory.Paper10.zigzagPair L η τ t).2 = -(1 / 2) • DPTheory.Paper10.zigzagDiff L η τ t
```

### `DPTheory.Paper10.zigzagDiff_one` (`theorem`, L4427)

```lean
theorem DPTheory.Paper10.zigzagDiff_one :
∀ (L η τ : ℝ), DPTheory.Paper10.zigzagDiff L η τ 1 = (2 * η * L) • DPTheory.Paper10.e1
```

### `DPTheory.Paper10.zigzagDiff_succ` (`theorem`, L4432)

```lean
theorem DPTheory.Paper10.zigzagDiff_succ :
∀ (L η τ : ℝ) (t : ℕ),
  1 ≤ t →
    DPTheory.Paper10.zigzagDiff L η τ (t + 1) =
      DPTheory.Paper10.zigzagDiff L η τ t - (2 * η * L) • DPTheory.Paper10.zigzagDir L η τ t
```

### `DPTheory.Paper10.zigzagDiff_norm_sq_succ` (`theorem`, L4447)

```lean
theorem DPTheory.Paper10.zigzagDiff_norm_sq_succ :
∀ {L η τ : ℝ} {t : ℕ},
  1 ≤ t →
    0 < ‖DPTheory.Paper10.zigzagDiff L η τ t‖ →
      ‖DPTheory.Paper10.zigzagDiff L η τ (t + 1)‖ ^ 2 =
        ‖DPTheory.Paper10.zigzagDiff L η τ t‖ ^ 2 -
            4 * η * L * τ * ‖DPTheory.Paper10.zigzagDiff L η τ t‖ / √(1 + τ ^ 2) +
          4 * η ^ 2 * L ^ 2
```

### `DPTheory.Paper10.sum_sqrt_le_two_thirds_rpow` (`theorem`, L4460)

```lean
theorem DPTheory.Paper10.sum_sqrt_le_two_thirds_rpow :
∀ (t : ℕ), ∑ s ∈ Finset.range t, √↑s ≤ 2 / 3 * ↑t * √↑t
```

### `DPTheory.Paper10.sum_sqrt_ge_two_thirds_rpow` (`theorem`, L4483)

```lean
theorem DPTheory.Paper10.sum_sqrt_ge_two_thirds_rpow :
∀ (m : ℕ), 2 / 3 * ↑m * √↑m ≤ ∑ k ∈ Finset.Icc 1 m, √↑k
```

### `DPTheory.Paper10.arctan_two_mul_le` (`theorem`, L4512)

```lean
theorem DPTheory.Paper10.arctan_two_mul_le :
∀ {x : ℝ}, 0 ≤ x → Real.arctan (2 * x) ≤ 2 * Real.arctan x
```

### `DPTheory.Paper10.zigzag_angle_reflection` (`theorem`, L4546)

```lean
theorem DPTheory.Paper10.zigzag_angle_reflection :
∀ {v : DPTheory.Paper10.Vec2},
  0 < v.ofLp 0 →
    ∀ {a b : ℝ},
      0 < a →
        0 < b →
          have v' := (a / ‖v‖) • v + b • -DPTheory.Paper10.orthDir v;
          0 < v'.ofLp 0 ∧
            Real.arctan (|v'.ofLp 1| / v'.ofLp 0) =
              |Real.arctan (|v.ofLp 1| / v.ofLp 0) - Real.arctan (b / a)|
```

### `DPTheory.Paper10.d2_zigzag_stability_barrier` (`theorem`, L4948)

```lean
theorem DPTheory.Paper10.d2_zigzag_stability_barrier :
∀ {T : ℕ},
  1 ≤ T →
    ∀ {R L η ε : ℝ},
      0 < R →
        0 < L →
          0 < η →
            η ≤ R / (4 * L * √↑T) →
              0 < ε →
                ε ≤ 1 / 4 →
                  have ε' := ε / 3;
                  have τ := ε' / (4 * ↑T * √↑T);
                  have f₁ := DPTheory.Paper10.linLossNeg L;
                  have f₁' := DPTheory.Paper10.linLossPos L;
                  have f_step := fun t =>
                    DPTheory.Paper10.hingeLoss L (DPTheory.Paper10.zigzagDir L η τ (t - 1));
                  ConvexOn ℝ Set.univ f₁ ∧
                    DPTheory.Paper10.IsLipschitzOn f₁ Set.univ L ∧
                      ConvexOn ℝ Set.univ f₁' ∧
                        DPTheory.Paper10.IsLipschitzOn f₁' Set.univ L ∧
                          (∀ (t : ℕ),
                              2 ≤ t →
                                t ≤ T →
                                  ConvexOn ℝ Set.univ (f_step t) ∧
                                    DPTheory.Paper10.IsLipschitzOn (f_step t) Set.univ L) ∧
                            (∀ t ≤ T,
                                ‖(DPTheory.Paper10.zigzagPair L η τ t).1‖ ≤ R / 4 ∧
                                  ‖(DPTheory.Paper10.zigzagPair L η τ t).2‖ ≤ R / 4 ∧
                                    DPTheory.Paper10.projBall2 (R / 2)
                                          (DPTheory.Paper10.zigzagPair L η τ t).1 =
                                        (DPTheory.Paper10.zigzagPair L η τ t).1 ∧
                                      DPTheory.Paper10.projBall2 (R / 2)
                                          (DPTheory.Paper10.zigzagPair L η τ t).2 =
                                        (DPTheory.Paper10.zigzagPair L η τ t).2) ∧
                              (∀ (t : ℕ),
                                  1 ≤ t →
                                    t < T →
                                      DPTheory.Paper10.IsSubgradient (f_step (t + 1))
                                          (DPTheory.Paper10.zigzagPair L η τ t).1
                                          (L • DPTheory.Paper10.zigzagDir L η τ t) ∧
                                        DPTheory.Paper10.IsSubgradient (f_step (t + 1))
                                          (DPTheory.Paper10.zigzagPair L η τ t).2
                                          (-L • DPTheory.Paper10.zigzagDir L η τ t)) ∧
                                (1 - ε) * (2 * η * L * √↑T) ≤
                                    ‖DPTheory.Paper10.zigzagDiff L η τ T‖ ∧
                                  (1 - ε) * (2 * η * L / ↑T) * (1 + 2 / 3 * ↑(T - 1) * √↑(T - 1)) ≤
                                      ‖(1 / ↑T) •
                                          ∑ t ∈ Finset.Icc 1 T,
                                            DPTheory.Paper10.zigzagDiff L η τ t‖ ∧
                                    (1 - ε) * (1 - 3 / (2 * ↑T)) * (4 / 3) * η * L * √↑T ≤
                                      (1 - ε) * (2 * η * L / ↑T) *
                                        (1 + 2 / 3 * ↑(T - 1) * √↑(T - 1))
```

### `DPTheory.Paper10.d2_zigzag_avg_asymptotic` (`theorem`, L5125)

```lean
theorem DPTheory.Paper10.d2_zigzag_avg_asymptotic :
∀ {ε : ℝ},
  0 < ε →
    ∀ {T : ℕ},
      max 1 ⌈3 / min ε (1 / 4)⌉₊ ≤ T →
        ∀ {R L η : ℝ},
          0 < R →
            0 < L →
              0 < η →
                η ≤ R / (4 * L * √↑T) →
                  have ε₀ := min ε (1 / 4);
                  have τ := ε₀ / 2 / 3 / (4 * ↑T * √↑T);
                  (1 - ε) * (4 / 3) * η * L * √↑T ≤
                    ‖(1 / ↑T) • ∑ t ∈ Finset.Icc 1 T, DPTheory.Paper10.zigzagDiff L η τ t‖
```

### `DPTheory.Paper10.linLossNeg_hasFDerivAt` (`theorem`, L5176)

```lean
theorem DPTheory.Paper10.linLossNeg_hasFDerivAt :
∀ (L : ℝ) (x : DPTheory.Paper10.Vec2),
  HasFDerivAt (DPTheory.Paper10.linLossNeg L) ((innerSL ℝ) (-L • DPTheory.Paper10.e1)) x
```

### `DPTheory.Paper10.linLossPos_hasFDerivAt` (`theorem`, L5185)

```lean
theorem DPTheory.Paper10.linLossPos_hasFDerivAt :
∀ (L : ℝ) (x : DPTheory.Paper10.Vec2),
  HasFDerivAt (DPTheory.Paper10.linLossPos L) ((innerSL ℝ) (L • DPTheory.Paper10.e1)) x
```

### `DPTheory.Paper10.subgradient_unique_of_hasFDerivAt` (`theorem`, L5194)

```lean
theorem DPTheory.Paper10.subgradient_unique_of_hasFDerivAt :
∀ {f : DPTheory.Paper10.Vec2 → ℝ} {x g₀ g : DPTheory.Paper10.Vec2},
  HasFDerivAt f ((innerSL ℝ) g₀) x → DPTheory.Paper10.IsSubgradient f x g → g = g₀
```

### `DPTheory.Paper10.hingeLoss_hasFDerivAt_pos` (`theorem`, L5226)

```lean
theorem DPTheory.Paper10.hingeLoss_hasFDerivAt_pos :
∀ (L : ℝ) {u x : DPTheory.Paper10.Vec2},
  0 < inner ℝ u x → HasFDerivAt (DPTheory.Paper10.hingeLoss L u) ((innerSL ℝ) (L • u)) x
```

### `DPTheory.Paper10.hingeLoss_hasFDerivAt_neg` (`theorem`, L5235)

```lean
theorem DPTheory.Paper10.hingeLoss_hasFDerivAt_neg :
∀ (L : ℝ) {u x : DPTheory.Paper10.Vec2},
  inner ℝ u x < 0 → HasFDerivAt (DPTheory.Paper10.hingeLoss L u) ((innerSL ℝ) (-L • u)) x
```

### `DPTheory.Paper10.d2_zigzag_generic_solver_barrier` (`theorem`, L5245)

```lean
theorem DPTheory.Paper10.d2_zigzag_generic_solver_barrier :
∀ {T : ℕ} (hT : 1 ≤ T) {R L η ε : ℝ},
  0 < R →
    0 < L →
      0 < η →
        η ≤ R / (4 * L * √↑T) →
          0 < ε →
            ε ≤ 1 / 4 →
              have ε' := ε / 3;
              have τ := ε' / (4 * ↑T * √↑T);
              have loss := fun z =>
                if ↑z = 0 then DPTheory.Paper10.linLossNeg L
                else
                  if ↑z = 1 then DPTheory.Paper10.linLossPos L
                  else DPTheory.Paper10.hingeLoss L (DPTheory.Paper10.zigzagDir L η τ (↑z - 1));
              have g := fun z w =>
                if ↑z = 0 then -L • DPTheory.Paper10.e1
                else
                  if ↑z = 1 then L • DPTheory.Paper10.e1
                  else
                    if 0 ≤ inner ℝ (DPTheory.Paper10.zigzagDir L η τ (↑z - 1)) w then
                      L • DPTheory.Paper10.zigzagDir L η τ (↑z - 1)
                    else -L • DPTheory.Paper10.zigzagDir L η τ (↑z - 1);
              have S := fun i => if ↑i = 0 then ⟨0, ⋯⟩ else ⟨↑i + 1, ⋯⟩;
              have S' := fun i => if ↑i = 0 then ⟨1, ⋯⟩ else ⟨↑i + 1, ⋯⟩;
              DPTheory.HammingAdj S S' ∧
                (∀ (t : ℕ), 1 ≤ t → t < T → ‖DPTheory.Paper10.zigzagDir L η τ t‖ = 1) ∧
                  (∀ (z : Fin (T + 1)),
                      ConvexOn ℝ Set.univ (loss z) ∧
                        DPTheory.Paper10.IsLipschitzOn (loss z) Set.univ L) ∧
                    (∀ t ≤ T,
                        DPTheory.Paper10.sgd2dIter (R / 2) η g 0 S t =
                            (DPTheory.Paper10.zigzagPair L η τ t).1 ∧
                          DPTheory.Paper10.sgd2dIter (R / 2) η g 0 S' t =
                            (DPTheory.Paper10.zigzagPair L η τ t).2) ∧
                      (∀ (i : Fin T),
                          HasFDerivAt (loss (S i))
                              ((innerSL ℝ)
                                (g (S i) (DPTheory.Paper10.sgd2dIter (R / 2) η g 0 S ↑i)))
                              (DPTheory.Paper10.sgd2dIter (R / 2) η g 0 S ↑i) ∧
                            (∀ (v : DPTheory.Paper10.Vec2),
                                DPTheory.Paper10.IsSubgradient (loss (S i))
                                    (DPTheory.Paper10.sgd2dIter (R / 2) η g 0 S ↑i) v →
                                  v = g (S i) (DPTheory.Paper10.sgd2dIter (R / 2) η g 0 S ↑i)) ∧
                              HasFDerivAt (loss (S' i))
                                  ((innerSL ℝ)
                                    (g (S' i) (DPTheory.Paper10.sgd2dIter (R / 2) η g 0 S' ↑i)))
                                  (DPTheory.Paper10.sgd2dIter (R / 2) η g 0 S' ↑i) ∧
                                ∀ (v : DPTheory.Paper10.Vec2),
                                  DPTheory.Paper10.IsSubgradient (loss (S' i))
                                      (DPTheory.Paper10.sgd2dIter (R / 2) η g 0 S' ↑i) v →
                                    v = g (S' i) (DPTheory.Paper10.sgd2dIter (R / 2) η g 0 S' ↑i)) ∧
                        (1 - ε) * (2 * η * L * √↑T) ≤
                            ‖DPTheory.Paper10.sgd2dIter (R / 2) η g 0 S T -
                                DPTheory.Paper10.sgd2dIter (R / 2) η g 0 S' T‖ ∧
                          (1 - ε) * (1 - 3 / (2 * ↑T)) * (4 / 3) * η * L * √↑T ≤
                            ‖DPTheory.Paper10.sgd2dAvg (R / 2) η g 0 S -
                                DPTheory.Paper10.sgd2dAvg (R / 2) η g 0 S'‖
```

### `DPTheory.Paper10.smoothing_excess_risk_transfer` (`theorem`, L5468)

```lean
theorem DPTheory.Paper10.smoothing_excess_risk_transfer :
∀ {E : Type u_1} {W : Set E} {f f_r : E → ℝ} {L Δ r : ℝ},
  r = Δ / (4 * L) →
    0 < L →
      0 ≤ Δ →
        (∀ w ∈ W, 0 ≤ f_r w - f w ∧ f_r w - f w ≤ L * r) →
          ∀ {w_out wstar wrstar : E},
            w_out ∈ W →
              wstar ∈ W →
                wrstar ∈ W →
                  f_r wrstar ≤ f_r wstar → f_r w_out - f_r wrstar ≤ Δ / 2 → f w_out - f wstar ≤ Δ
```

### `DPTheory.Paper10.shrunk_domain_containment` (`theorem`, L5483)

```lean
theorem DPTheory.Paper10.shrunk_domain_containment :
∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {W : Set E},
  Convex ℝ W →
    ∀ {w_in : E} {r₀ r₁ R L : ℝ},
      0 < r₀ →
        0 ≤ r₁ →
          r₁ ≤ r₀ →
            (∀ (z : E), ‖z - w_in‖ ≤ r₀ → z ∈ W) →
              (∀ x ∈ W, ∀ y ∈ W, ‖x - y‖ ≤ R) →
                ∀ {F : E → ℝ},
                  0 ≤ L →
                    DPTheory.Paper10.IsLipschitzOn F W L →
                      have θ := r₁ / r₀;
                      (∀ w ∈ W, ∀ (u : E), ‖u‖ ≤ r₁ → (1 - θ) • w + θ • w_in + u ∈ W) ∧
                        ∀ wstar ∈ W, F ((1 - θ) • wstar + θ • w_in) - F wstar ≤ L * R * θ
```

### `DPTheory.Paper10.dp_ac_sa_radius_decay` (`theorem`, L5532)

```lean
theorem DPTheory.Paper10.dp_ac_sa_radius_decay :
∀ {α_prev α_cur lam_prev lam_cur L : ℝ},
  0 < L →
    0 < α_prev →
      0 < α_cur →
        0 < lam_prev →
          α_cur ≤ 5 / 2 * α_prev →
            lam_cur = 8 * lam_prev →
              have r_prev := L * α_prev ^ 2 / (4 * lam_prev);
              have r_cur := L * α_cur ^ 2 / (4 * lam_cur);
              r_cur / r_prev ≤ 25 / 32 ∧ r_cur < r_prev
```

### `DPTheory.Paper10.dp_ac_sa_variance_bound` (`theorem`, L5555)

```lean
theorem DPTheory.Paper10.dp_ac_sa_variance_bound :
∀ {α T d σ_floor B ε n L_log σ_rel : ℝ},
  0 < α →
    0 < T →
      0 < d →
        0 ≤ σ_floor →
          0 < ε →
            0 < n →
              0 ≤ L_log →
                0 ≤ σ_rel →
                  1 / (α ^ 2 * T) ≤ B →
                    σ_floor * √d / (α * √T) ≤ B →
                      σ_rel ≤ σ_floor + B * √(T * L_log) / (ε * n) →
                        1 / (B * T) + 4 * d * σ_rel ^ 2 / (B ^ 2 * T) ≤
                          9 * α ^ 2 + 8 * d * L_log / (ε ^ 2 * n ^ 2)
```

### `DPTheory.Paper10.dp_ac_sa_rounded_schedule_variance` (`theorem`, L5603)

```lean
theorem DPTheory.Paper10.dp_ac_sa_rounded_schedule_variance :
∀ {α T d σ_floor ε n L_log : ℝ},
  0 < α →
    1 ≤ T →
      0 < d →
        0 ≤ σ_floor →
          0 < ε →
            0 < n →
              0 ≤ L_log →
                1 / √n ≤ α →
                  have B_raw := max (1 / (α ^ 2 * T)) (σ_floor * √d / (α * √T));
                  have B_sub := ↑⌈B_raw⌉₊;
                  (∀ (σ_rel : ℝ),
                      0 ≤ σ_rel →
                        σ_rel ≤ σ_floor + B_sub * √(T * L_log) / (ε * n) →
                          1 / (B_sub * T) + 4 * d * σ_rel ^ 2 / (B_sub ^ 2 * T) ≤
                            9 * α ^ 2 + 16 * d * L_log / (ε ^ 2 * n ^ 2)) ∧
                    have σ_full := 2 * √(T * L_log) / ε;
                    1 / (n * T) + 4 * d * σ_full ^ 2 / (n ^ 2 * T) ≤
                      α ^ 2 + 16 * d * L_log / (ε ^ 2 * n ^ 2)
```

### `DPTheory.Paper10.iterative_localization_telescope` (`theorem`, L5690)

```lean
theorem DPTheory.Paper10.iterative_localization_telescope :
∀ {kstar : ℕ},
  1 ≤ kstar →
    ∀ {R L n M_priv : ℝ},
      0 < R →
        0 < L →
          4 ≤ n →
            0 ≤ M_priv →
              ∀ (n_i : ℕ → ℝ),
                (∀ i < kstar, 2 / 3 * (n / 2 ^ (i + 1)) ≤ n_i i) →
                  (∀ i < kstar, n_i i ≤ n / 2 ^ (i + 1)) →
                    1 / √(n_i 0) + M_priv / n_i 0 ≤ 1 →
                      1 ≤ 5 * 2 ^ (kstar - 1) * (1 / √(n_i 0) + M_priv / n_i 0) →
                        ∀ (Fw Fwstar : ℕ → ℝ) (Fstar : ℝ),
                          Fwstar 0 - Fstar ≤
                              L / R * (1 / √(n_i 0) + M_priv / n_i 0) * R ^ 2 / 2 +
                                2 * L ^ 2 / (L / R * (1 / √(n_i 0) + M_priv / n_i 0) * n_i 0) →
                            (∀ (i : ℕ),
                                1 ≤ i →
                                  i < kstar →
                                    have α_prev := 1 / √(n_i (i - 1)) + M_priv / n_i (i - 1);
                                    have lam₀ := L / R * (1 / √(n_i 0) + M_priv / n_i 0);
                                    Fwstar i - Fwstar (i - 1) ≤
                                      8 * (L ^ 2 * α_prev ^ 2 / (lam₀ * 8 ^ (i - 1))) +
                                        2 * L ^ 2 / (lam₀ * 8 ^ i * n_i i)) →
                              (have α_last := 1 / √(n_i (kstar - 1)) + M_priv / n_i (kstar - 1);
                                have lam₀ := L / R * (1 / √(n_i 0) + M_priv / n_i 0);
                                Fw (kstar - 1) - Fwstar (kstar - 1) ≤
                                  √2 * L ^ 2 * α_last / (lam₀ * 8 ^ (kstar - 1))) →
                                have α₀ := 1 / √(n_i 0) + M_priv / n_i 0;
                                Fw (kstar - 1) - Fstar ≤ 153 * R * L * α₀
```

### `DPTheory.Paper10.early_stopping_implies_hstop` (`theorem`, L5913)

```lean
theorem DPTheory.Paper10.early_stopping_implies_hstop :
∀ {kstar : ℕ},
  1 ≤ kstar →
    ∀ {n M_priv : ℝ},
      4 ≤ n →
        0 ≤ M_priv →
          ∀ (n_i : ℕ → ℝ),
            2 / 3 * (n / 2) ≤ n_i 0 →
              n_i 0 ≤ n / 2 →
                n / 2 ^ (kstar + 1) < 2 ∨
                    2 / 3 * (n / 2 ^ (kstar + 1)) ≤ n_i kstar ∧
                      1 ≤ 1 / √(n_i kstar) + M_priv / n_i kstar →
                  1 ≤ 5 * 2 ^ (kstar - 1) * (1 / √(n_i 0) + M_priv / n_i 0)
```

### `DPTheory.Paper10.dp_ac_sa_query_geometric_sum` (`theorem`, L6006)

```lean
theorem DPTheory.Paper10.dp_ac_sa_query_geometric_sum :
∀ (kstar : ℕ) {α₀ C : ℝ},
  0 < α₀ →
    0 ≤ C →
      ∀ (α : ℕ → ℝ),
        (∀ i < kstar, √(3 / 4) * (2 ^ (1 / 2)) ^ i * α₀ ≤ α i) →
          ∑ i ∈ Finset.range kstar, (1 / α i ^ 2 + C / α i ^ (3 / 2)) ≤
            8 / 3 * (1 / α₀ ^ 2) + 4 * (C / α₀ ^ (3 / 2))
```

### `DPTheory.Paper10.dp_ac_sa_beats_kll21` (`theorem`, L6109)

```lean
theorem DPTheory.Paper10.dp_ac_sa_beats_kll21 :
∀ {n d ε : ℝ},
  1 ≤ n →
    1 ≤ d →
      0 < ε →
        ε ≤ 1 →
          d ≤ ε ^ 2 * n ^ 2 →
            min (n ^ (3 / 4) * d ^ (5 / 8)) (ε ^ (3 / 2) * n ^ (3 / 2) / d ^ (1 / 8)) ≤
              min (n ^ (5 / 4) * d ^ (1 / 8) * ε ^ (1 / 2)) (ε * n ^ (3 / 2) / d ^ (1 / 8))
```

### `DPTheory.Paper10.remark1_dp_ac_sa_full_comparison` (`theorem`, L6178)

```lean
theorem DPTheory.Paper10.remark1_dp_ac_sa_full_comparison :
∀ {n d ε : ℝ},
  1 ≤ n →
    1 ≤ d →
      0 < ε →
        ε ≤ 1 →
          d ≤ ε ^ 2 * n ^ 2 →
            min n (ε ^ 2 * n ^ 2 / d) ≤
                min (n ^ (5 / 4) * d ^ (1 / 8) * ε ^ (1 / 2)) (ε * n ^ (3 / 2) / d ^ (1 / 8)) ∧
              min n (ε ^ 2 * n ^ 2 / d) +
                    min (n ^ (3 / 4) * d ^ (5 / 8)) (ε ^ (3 / 2) * n ^ (3 / 2) / d ^ (1 / 8)) ≤
                  2 *
                    min (n ^ (5 / 4) * d ^ (1 / 8) * ε ^ (1 / 2)) (ε * n ^ (3 / 2) / d ^ (1 / 8)) ∧
                (ε < 1 →
                  ε * n < d →
                    min (n ^ (3 / 4) * d ^ (5 / 8)) (ε ^ (3 / 2) * n ^ (3 / 2) / d ^ (1 / 8)) <
                        min (n ^ (5 / 4) * d ^ (1 / 8) * ε ^ (1 / 2))
                          (ε * n ^ (3 / 2) / d ^ (1 / 8)) ∧
                      min n (ε ^ 2 * n ^ 2 / d) +
                          min (n ^ (3 / 4) * d ^ (5 / 8))
                            (ε ^ (3 / 2) * n ^ (3 / 2) / d ^ (1 / 8)) <
                        2 *
                          min (n ^ (5 / 4) * d ^ (1 / 8) * ε ^ (1 / 2))
                            (ε * n ^ (3 / 2) / d ^ (1 / 8)))
```

### `DPTheory.Paper10.resque_mixture_amplification` (`theorem`, L6330)

```lean
theorem DPTheory.Paper10.resque_mixture_amplification :
∀ {β : Type u_2} [inst : MeasurableSpace β] {P Q R : MeasureTheory.Measure β}
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q]
  [MeasureTheory.IsProbabilityMeasure R] {ε₀ δ₀ s : ℝ},
  0 < ε₀ →
    ε₀ ≤ 1 →
      0 ≤ δ₀ →
        0 ≤ s →
          s ≤ 1 / 50 →
            DPTheory.EpsDeltaClose P R ε₀ δ₀ →
              DPTheory.EpsDeltaClose R Q ε₀ δ₀ →
                have μ := ENNReal.ofReal s • P + ENNReal.ofReal (1 - s) • R;
                have μ' := ENNReal.ofReal s • Q + ENNReal.ofReal (1 - s) • R;
                DPTheory.EpsDeltaClose μ μ' (3 * s * ε₀) (3 * s * δ₀)
```

### `DPTheory.Paper10.resque_mixture_amplification_pair` (`theorem`, L6449)

```lean
theorem DPTheory.Paper10.resque_mixture_amplification_pair :
∀ {β : Type u_2} [inst : MeasurableSpace β] {P Q R : MeasureTheory.Measure β}
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q]
  [MeasureTheory.IsProbabilityMeasure R] {ε₀ δ₀ s : ℝ},
  0 < ε₀ →
    ε₀ ≤ 1 →
      0 ≤ δ₀ →
        0 ≤ s →
          s ≤ 1 / 50 →
            DPTheory.EpsDeltaClose P R ε₀ δ₀ →
              DPTheory.EpsDeltaClose R P ε₀ δ₀ →
                DPTheory.EpsDeltaClose Q R ε₀ δ₀ →
                  DPTheory.EpsDeltaClose R Q ε₀ δ₀ →
                    have μ := ENNReal.ofReal s • P + ENNReal.ofReal (1 - s) • R;
                    have μ' := ENNReal.ofReal s • Q + ENNReal.ofReal (1 - s) • R;
                    DPTheory.EpsDeltaClose μ μ' (3 * s * ε₀) (3 * s * δ₀) ∧
                      DPTheory.EpsDeltaClose μ' μ (3 * s * ε₀) (3 * s * δ₀)
```

### `DPTheory.Paper10.resque_alg3_geom_sum` (`theorem`, L6467)

```lean
theorem DPTheory.Paper10.resque_alg3_geom_sum :
∀ (k : ℕ), ∑ i ∈ Finset.range k, (1 / √2) ^ (i + 1) < 4
```

### `DPTheory.Paper10.multilevel_estimator_bounds` (`theorem`, L6493)

```lean
theorem DPTheory.Paper10.multilevel_estimator_bounds :
∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {j_max : ℕ},
  1 ≤ j_max →
    ∀ {V₀ : ℝ},
      0 ≤ V₀ →
        ∀ (x : ℕ → E) (mse : ℕ → ℝ),
          (∀ j ≤ j_max, mse j ≤ V₀ / 2 ^ j) →
            (∀ j ≤ j_max, 0 ≤ mse j) →
              ∀ (adj_mse : ℕ → ℝ),
                (∀ (j : ℕ), 1 ≤ j → j ≤ j_max → 0 ≤ adj_mse j) →
                  (∀ (j : ℕ), 1 ≤ j → j ≤ j_max → adj_mse j ≤ 2 * mse j + 2 * mse (j - 1)) →
                    x 0 + ∑ j ∈ Finset.Icc 1 j_max, (1 / 2 ^ j) • 2 ^ j • (x j - x (j - 1)) =
                        x j_max ∧
                      ∑ j ∈ Finset.Icc 1 j_max, 2 ^ j * adj_mse j ≤ 6 * ↑j_max * V₀ ∧
                        2 * mse 0 + 2 * ∑ j ∈ Finset.Icc 1 j_max, 2 ^ j * adj_mse j ≤
                            14 * ↑j_max * V₀ ∧
                          V₀ / 2 ^ j_max +
                              (2 * mse 0 + 2 * ∑ j ∈ Finset.Icc 1 j_max, 2 ^ j * adj_mse j) /
                                ↑j_max ≤
                            16 * V₀
```

### `DPTheory.Paper10.multilevel_estimator_strict_avg_bound` (`theorem`, L6588)

```lean
theorem DPTheory.Paper10.multilevel_estimator_strict_avg_bound :
∀ {j_max : ℕ},
  1 ≤ j_max →
    ∀ {V₀ : ℝ},
      0 < V₀ →
        ∀ (mse : ℕ → ℝ),
          (∀ j ≤ j_max, mse j ≤ V₀ / 2 ^ j) →
            (∀ j ≤ j_max, 0 ≤ mse j) →
              ∀ (adj_mse : ℕ → ℝ),
                (∀ (j : ℕ), 1 ≤ j → j ≤ j_max → 0 ≤ adj_mse j) →
                  (∀ (j : ℕ), 1 ≤ j → j ≤ j_max → adj_mse j ≤ 2 * mse j + 2 * mse (j - 1)) →
                    V₀ / 2 ^ j_max +
                        (2 * mse 0 + 2 * ∑ j ∈ Finset.Icc 1 j_max, 2 ^ j * adj_mse j) / ↑j_max <
                      16 * V₀
```

### `DPTheory.Paper10.multilevel_discrete_level_expectation` (`theorem`, L6611)

```lean
theorem DPTheory.Paper10.multilevel_discrete_level_expectation :
∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {j_max : ℕ}
  (x : ℕ → E),
  have p := fun j => if j = 0 then (1 / 2) ^ j_max else (1 / 2) ^ j;
  have Δ := fun j => if j = 0 then 0 else 2 ^ j • (x j - x (j - 1));
  (∀ j ∈ Finset.range (j_max + 1), 0 ≤ p j) ∧
    ∑ j ∈ Finset.range (j_max + 1), p j = 1 ∧
      x 0 + ∑ j ∈ Finset.range (j_max + 1), p j • Δ j = x j_max ∧
        ∑ j ∈ Finset.range (j_max + 1), p j * ‖Δ j‖ ^ 2 =
          ∑ j ∈ Finset.Icc 1 j_max, 2 ^ j * ‖x j - x (j - 1)‖ ^ 2
```

### `DPTheory.Paper10.resque_presampling_sum_bound` (`theorem`, L6677)

```lean
theorem DPTheory.Paper10.resque_presampling_sum_bound :
∀ (j_max : ℕ) {M_out L_log : ℝ},
  0 ≤ L_log →
    ∀ (M : ℕ → ℝ),
      (∀ j ∈ Finset.Icc 1 j_max, M j ≤ 2 * (M_out * ↑j_max / 2 ^ j) + 3 * L_log) →
        ∑ j ∈ Finset.Icc 1 j_max, 2 ^ j * M j ≤ 2 * ↑j_max ^ 2 * M_out + 6 * 2 ^ j_max * L_log
```

### `DPTheory.Paper10.reg_erm_ball_containment` (`theorem`, L6717)

```lean
theorem DPTheory.Paper10.reg_erm_ball_containment :
∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {W : Set E},
  Convex ℝ W →
    ∀ {F_S : E → ℝ} {L lam : ℝ},
      0 ≤ L →
        0 < lam →
          ConvexOn ℝ W F_S →
            DPTheory.Paper10.IsLipschitzOn F_S W L →
              ∀ {x₀ wstar : E},
                x₀ ∈ W →
                  wstar ∈ W →
                    (∀ w ∈ W,
                        F_S wstar + lam / 2 * ‖wstar - x₀‖ ^ 2 ≤ F_S w + lam / 2 * ‖w - x₀‖ ^ 2) →
                      ‖wstar - x₀‖ ≤ L / lam ∧
                        F_S x₀ - (F_S wstar + lam / 2 * ‖wstar - x₀‖ ^ 2) ≤ L ^ 2 / (2 * lam)
```

### `DPTheory.Paper10.huberReg_properties` (`theorem`, L6756)

```lean
theorem DPTheory.Paper10.huberReg_properties :
∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {lam R₁ : ℝ},
  0 ≤ lam →
    0 ≤ R₁ →
      ∀ (x₀ : E),
        (∀ (w : E),
            ‖w - x₀‖ ≤ R₁ → DPTheory.Paper10.huberReg lam R₁ x₀ w = lam / 2 * ‖w - x₀‖ ^ 2) ∧
          ConvexOn ℝ Set.univ (DPTheory.Paper10.huberReg lam R₁ x₀) ∧
            DPTheory.Paper10.IsLipschitzOn (DPTheory.Paper10.huberReg lam R₁ x₀) Set.univ (lam * R₁)
```

### `DPTheory.Paper10.restart_radius_schedule_bound` (`theorem`, L6864)

```lean
theorem DPTheory.Paper10.restart_radius_schedule_bound :
∀ {L lam κ R₁ : ℝ},
  0 < L →
    0 < lam →
      432 < κ →
        864 * L / (lam * κ) < R₁ →
          R₁ ≤ L / lam →
            have base := 432 * L / (lam * κ);
            have u₁ := R₁ / base;
            (∀ (s : ℕ), DPTheory.Paper10.restartRadius L lam κ R₁ s = base * u₁ ^ (1 / 2) ^ s) ∧
              (∀ (s : ℕ), DPTheory.Paper10.restartRadius L lam κ R₁ s ≤ R₁) ∧
                ∀ (s : ℕ),
                  Real.log κ / Real.log 2 ≤ 2 ^ s →
                    DPTheory.Paper10.restartRadius L lam κ R₁ s < 864 * L / (lam * κ)
```

### `DPTheory.Paper10.cluster_center_selection_pigeonhole` (`theorem`, L6929)

```lean
theorem DPTheory.Paper10.cluster_center_selection_pigeonhole :
∀ {E : Type u_1} [inst : NormedAddCommGroup E] {m : ℕ} (y : Fin m → E) (wstar : E) {ρ : ℝ},
  m < 2 * {j | ‖y j - wstar‖ ≤ ρ}.card →
    (∃ jstar, m < 2 * {j' | ‖y jstar - y j'‖ ≤ 2 * ρ}.card) ∧
      ∀ (jstar : Fin m), m < 2 * {j' | ‖y jstar - y j'‖ ≤ 2 * ρ}.card → ‖y jstar - wstar‖ ≤ 3 * ρ
```

### `DPTheory.Paper10.boosted_restart_expected_excess_risk` (`theorem`, L6973)

```lean
theorem DPTheory.Paper10.boosted_restart_expected_excess_risk :
∀ {k_sc m_sc : ℕ},
  1 ≤ k_sc →
    ∀ {L lam κ n R_final E_good E_total p_fail : ℝ},
      0 < L →
        0 < lam →
          1 ≤ κ →
            1 ≤ n →
              κ ^ 2 ≤ n →
                0 ≤ R_final →
                  0 ≤ p_fail →
                    0 ≤ E_good →
                      0 ≤ E_total →
                        8 * Real.log (4 * ↑k_sc * n) ≤ ↑m_sc →
                          R_final < 864 * L / (lam * κ) →
                            p_fail ≤ ↑(k_sc - 1) * Real.exp (-(↑m_sc / 8)) →
                              E_good ≤ 6 * L * R_final / κ →
                                E_total ≤ E_good + p_fail * (5 * L ^ 2 / (2 * lam)) →
                                  p_fail < 1 / (4 * κ ^ 2) ∧ E_total < 5185 * L ^ 2 / (lam * κ ^ 2)
```

### `DPTheory.Paper10.boosted_restart_schedule_and_risk` (`theorem`, L7029)

```lean
theorem DPTheory.Paper10.boosted_restart_schedule_and_risk :
∀ {k_sc m_sc : ℕ},
  1 ≤ k_sc →
    ∀ {L lam κ n R₁ E_good E_total p_fail : ℝ},
      0 < L →
        0 < lam →
          432 < κ →
            1 ≤ n →
              κ ^ 2 ≤ n →
                864 * L / (lam * κ) < R₁ →
                  R₁ ≤ L / lam →
                    Real.log κ / Real.log 2 ≤ 2 ^ (k_sc - 1) →
                      0 ≤ p_fail →
                        0 ≤ E_good →
                          0 ≤ E_total →
                            8 * Real.log (4 * ↑k_sc * n) ≤ ↑m_sc →
                              p_fail ≤ ↑(k_sc - 1) * Real.exp (-(↑m_sc / 8)) →
                                E_good ≤
                                    6 * L * DPTheory.Paper10.restartRadius L lam κ R₁ (k_sc - 1) /
                                      κ →
                                  E_total ≤ E_good + p_fail * (5 * L ^ 2 / (2 * lam)) →
                                    DPTheory.Paper10.restartRadius L lam κ R₁ (k_sc - 1) <
                                        864 * L / (lam * κ) ∧
                                      p_fail < 1 / (4 * κ ^ 2) ∧
                                        E_total < 5185 * L ^ 2 / (lam * κ ^ 2)
```

### `DPTheory.Paper10.resque_query_no_inv_eps` (`theorem`, L7060)

```lean
theorem DPTheory.Paper10.resque_query_no_inv_eps :
∀ {κ d M_runs ε n : ℝ},
  0 < κ →
    0 < d →
      0 < M_runs →
        0 < ε → 0 < n → κ ≤ ε * n / (√d * √M_runs) → κ ^ 3 * √d * √M_runs / (ε * n) ≤ κ ^ 2
```

### `DPTheory.Paper10.cor_small_eps_universal_linear` (`theorem`, L7075)

```lean
theorem DPTheory.Paper10.cor_small_eps_universal_linear :
∀ {n d ε : ℝ},
  1 ≤ n →
    1 ≤ d →
      0 < ε →
        ε ≤ n ^ (-(1 / 4)) →
          min n (ε ^ 2 * n ^ 2 / d) + min ((n * d) ^ (2 / 3)) ((ε * n) ^ (4 / 3)) ≤ 2 * n
```

### `DPTheory.Paper10.cor_narrowed_open_window` (`theorem`, L7096)

```lean
theorem DPTheory.Paper10.cor_narrowed_open_window :
∀ {n d ε : ℝ},
  1 ≤ n →
    1 ≤ d →
      0 < ε →
        ε ≤ n ^ (-(1 / 4)) ∨ d ≤ √n ∨ ε ^ 4 * n ^ 2 ≤ d →
          min n (ε ^ 2 * n ^ 2 / d) +
              min (min ((n * d) ^ (2 / 3)) ((ε * n) ^ (4 / 3))) (ε ^ 2 * n ^ 2 / √d) ≤
            2 * n
```

### `DPTheory.Paper10.variable_batch_evades_n54` (`theorem`, L7136)

```lean
theorem DPTheory.Paper10.variable_batch_evades_n54 :
∀ (m : ℕ),
  have n := m ^ 2;
  have B := fun t => if ↑t = 0 then n else m;
  n ^ 2 ≤ ∑ t, B t ^ 2 ∧ ∑ t, B t = 2 * n
```

## 3. Compiled Non-Vacuity Witnesses (10)

### `DPTheory.Paper10.witness_phasedSGD1d_iid` (`theorem`, L4122)

```lean
theorem DPTheory.Paper10.witness_phasedSGD1d_iid :
have D := DPTheory.Paper10.boolPrediction1d;
let k := Nat.log 2 4096;
have M :=
  DPTheory.Paper10.phasedSGD1dTranscript DPTheory.Paper10.witness_phasedSGD1d_iid._proof_1 k 0 1
    (DPTheory.Paper10.IID1d.learningRate 4096 (1 - 0) 1 1 (1 / 4)) 1 1 (1 / 4) (1 / 2) D.g ⋯;
have out := fun S => MeasureTheory.Measure.map (fun h => h ⟨k - 1, ⋯⟩) (M S);
have risk := fun q =>
  ∫ (S : Fin 4096 → Bool),
    ∫ (x : ℝ),
      D.pop (DPTheory.Paper10.bernoulliBool q)
        x ∂out S ∂MeasureTheory.Measure.pi fun x => DPTheory.Paper10.bernoulliBool q;
DPTheory.ProbApproxDP M DPTheory.HammingAdj 1 (1 / 4) ∧
  DPTheory.ProbApproxDP out DPTheory.HammingAdj 1 (1 / 4) ∧
    risk (1 / 4) < 1 / 2 ∧
      risk (3 / 4) < 1 / 2 ∧
        ∀ c ∈ Set.Icc 0 1,
          (risk (1 / 4) + risk (3 / 4)) / 2 <
            (D.pop (DPTheory.Paper10.bernoulliBool (1 / 4)) c +
                D.pop (DPTheory.Paper10.bernoulliBool (3 / 4)) c) /
              2
```

### `DPTheory.Paper10.witness_d2_zigzag_stability_barrier` (`theorem`, L7181)

```lean
theorem DPTheory.Paper10.witness_d2_zigzag_stability_barrier :
have τ := 1 / 4 / 3 / (4 * 4 * √4);
ConvexOn ℝ Set.univ (DPTheory.Paper10.linLossNeg 1) ∧
  DPTheory.Paper10.IsLipschitzOn (DPTheory.Paper10.linLossNeg 1) Set.univ 1 ∧
    ConvexOn ℝ Set.univ (DPTheory.Paper10.linLossPos 1) ∧
      DPTheory.Paper10.IsLipschitzOn (DPTheory.Paper10.linLossPos 1) Set.univ 1 ∧
        (∀ (t : ℕ),
            2 ≤ t →
              t ≤ 4 →
                ConvexOn ℝ Set.univ
                    (DPTheory.Paper10.hingeLoss 1 (DPTheory.Paper10.zigzagDir 1 1 τ (t - 1))) ∧
                  DPTheory.Paper10.IsLipschitzOn
                    (DPTheory.Paper10.hingeLoss 1 (DPTheory.Paper10.zigzagDir 1 1 τ (t - 1)))
                    Set.univ 1) ∧
          3 ≤ ‖DPTheory.Paper10.zigzagDiff 1 1 τ 4‖ ∧
            5 / 4 ≤ ‖(1 / 4) • ∑ t ∈ Finset.Icc 1 4, DPTheory.Paper10.zigzagDiff 1 1 τ t‖
```

### `DPTheory.Paper10.witness_d2_generic_solver_and_asymptotic` (`theorem`, L7211)

```lean
theorem DPTheory.Paper10.witness_d2_generic_solver_and_asymptotic :
have τ4 := 1 / 4 / 3 / (4 * 4 * √4);
have g4 := fun z w =>
  if ↑z = 0 then -1 • DPTheory.Paper10.e1
  else
    if ↑z = 1 then 1 • DPTheory.Paper10.e1
    else
      if 0 ≤ inner ℝ (DPTheory.Paper10.zigzagDir 1 1 τ4 (↑z - 1)) w then
        1 • DPTheory.Paper10.zigzagDir 1 1 τ4 (↑z - 1)
      else -1 • DPTheory.Paper10.zigzagDir 1 1 τ4 (↑z - 1);
have S4 := fun i =>
  if ↑i = 0 then ⟨0, DPTheory.Paper10.witness_d2_generic_solver_and_asymptotic._proof_2⟩
  else ⟨↑i + 1, ⋯⟩;
have S4' := fun i =>
  if ↑i = 0 then ⟨1, DPTheory.Paper10.witness_d2_generic_solver_and_asymptotic._proof_6⟩
  else ⟨↑i + 1, ⋯⟩;
DPTheory.HammingAdj S4 S4' ∧
  3 ≤
      ‖DPTheory.Paper10.sgd2dIter (16 / 2) 1 g4 0 S4 4 -
          DPTheory.Paper10.sgd2dIter (16 / 2) 1 g4 0 S4' 4‖ ∧
    5 / 4 ≤
        ‖DPTheory.Paper10.sgd2dAvg (16 / 2) 1 g4 0 S4 -
            DPTheory.Paper10.sgd2dAvg (16 / 2) 1 g4 0 S4'‖ ∧
      have ε₀ := min (1 / 2) (1 / 4);
      have τ16 := ε₀ / 2 / 3 / (4 * 16 * √16);
      8 / 3 ≤ ‖(1 / 16) • ∑ t ∈ Finset.Icc 1 16, DPTheory.Paper10.zigzagDiff 1 1 τ16 t‖
```

### `DPTheory.Paper10.witness_noise_floor_violates_approxDP` (`theorem`, L7255)

```lean
theorem DPTheory.Paper10.witness_noise_floor_violates_approxDP :
(have v := Nonneg.mk ((1 / 5) ^ 2) ⋯;
  have P := ProbabilityTheory.gaussianReal 0 v;
  have Q := ProbabilityTheory.gaussianReal 1 v;
  have μ := ENNReal.ofReal (1 - 1 / 4) • P + ENNReal.ofReal (1 / 4) • Q;
  ¬DPTheory.EpsDeltaClose (MeasureTheory.Measure.pi fun x => μ)
      (MeasureTheory.Measure.pi fun x => P) 1 (48 / 100)) ∧
  ¬DPTheory.ApproxDP (DPTheory.Paper10.poissonSubsampledGaussianMech 4 6 (1 / 4) (1 / 5))
      DPTheory.HammingAdj 1 (48 / 100)
```

### `DPTheory.Paper10.witness_phasedSGD1d_privacy_and_queries` (`theorem`, L7287)

```lean
theorem DPTheory.Paper10.witness_phasedSGD1d_privacy_and_queries :
let g := fun b x => if b = true then 0 else -1;
have hg := ⋯;
have σ := 4 * 1 * 1 * √(Real.log (2 / (1 / 10))) / 1;
have v := Nonneg.mk (σ ^ 2) ⋯;
have M_raw := DPTheory.gaussianMech (DPTheory.Paper10.sgd1dAvg 0 1 1 g 0) v;
have M_proj := fun S => MeasureTheory.Measure.map (DPTheory.Paper10.projIcc 0 1) (M_raw S);
((DPTheory.Paper10.sgd1dAvg 0 1 1 g 0 fun x => true) ≠
    DPTheory.Paper10.sgd1dAvg 0 1 1 g 0 fun x => false) ∧
  DPTheory.ZCDP M_raw DPTheory.HammingAdj (1 ^ 2 / (8 * Real.log (2 / (1 / 10)))) ∧
    DPTheory.ApproxDP M_proj DPTheory.HammingAdj 1 (1 / 10) ∧
      DPTheory.ProbApproxDP
          (DPTheory.Paper10.phasedSGD1dTranscript
            DPTheory.Paper10.witness_phasedSGD1d_privacy_and_queries._proof_3 2 0 1 1 1 1 (1 / 10) 0
            g hg)
          DPTheory.HammingAdj 1 (1 / 10) ∧
        ∑ j, 8 / 2 ^ (↑j + 1) < 8
```

### `DPTheory.Paper10.witness_lemma1_accounting_calibrations` (`theorem`, L7328)

```lean
theorem DPTheory.Paper10.witness_lemma1_accounting_calibrations :
(have δ₀ := 1 / 100 / (6 * max 1 (4 * (1 / 10)));
  have ε₀ :=
    min 1 (3 * 1 / (8 * (Real.exp 1 - 1) * (1 / 10) * √(2 * 4 * Real.log (2 / (1 / 100)))));
  have εtilde := 2 * (Real.exp 1 - 1) * (1 / 10) * ε₀;
  have δtilde := 3 * (1 / 10) * δ₀;
  4 * δtilde + 1 / 100 / 2 ≤ 1 / 100 ∧
    4 * εtilde * ((Real.exp εtilde - 1) / (Real.exp εtilde + 1)) +
        εtilde * √(2 * 4 * Real.log (2 / (1 / 100))) <
      1) ∧
  have α := ⌈1 + 2 * Real.log (1 / (1 / 100)) / 1⌉₊;
  have σ_rel :=
    max (max 2 (8 * √(Real.log (1 / (1 / 100)) / (1 * Real.log (1 / (1 / 10))))))
      (14 * (1 / 10 * √(4 * Real.log (1 / (1 / 100))) / 1));
  3 ≤ α ∧ 4 * (18 * ↑α * (1 / 10) ^ 2 / σ_rel ^ 2) + Real.log (1 / (1 / 100)) / (↑α - 1) ≤ 1
```

### `DPTheory.Paper10.witness_boosted_restart_and_pigeonhole` (`theorem`, L7358)

```lean
theorem DPTheory.Paper10.witness_boosted_restart_and_pigeonhole :
(∃ jstar, 3 < 2 * {j' | ‖![0, 1, 100] jstar - ![0, 1, 100] j'‖ ≤ 2 * 1}.card) ∧
  have R_fin := DPTheory.Paper10.restartRadius 1 1 1024 1 4;
  have p_f := 4 * Real.exp (-(200 / 8));
  R_fin < 864 * 1 / (1 * 1024) ∧
    p_f < 1 / (4 * 1024 ^ 2) ∧
      6 * 1 * R_fin / 1024 + p_f * (5 * 1 ^ 2 / (2 * 1)) < 5185 * 1 ^ 2 / (1 * 1024 ^ 2)
```

### `DPTheory.Paper10.witness_corollary1_universal_linear` (`theorem`, L7415)

```lean
theorem DPTheory.Paper10.witness_corollary1_universal_linear :
min 16 ((1 / 2) ^ 2 * 16 ^ 2 / 10000) + min ((16 * 10000) ^ (2 / 3)) ((1 / 2 * 16) ^ (4 / 3)) ≤ 32 ∧
  min 16 (1 ^ 2 * 16 ^ 2 / 4) +
      min (min ((16 * 4) ^ (2 / 3)) ((1 * 16) ^ (4 / 3))) (1 ^ 2 * 16 ^ 2 / √4) ≤
    32
```

### `DPTheory.Paper10.witness_iterative_localization_telescope` (`theorem`, L7437)

```lean
theorem DPTheory.Paper10.witness_iterative_localization_telescope :
have n_i := fun i => 16 / 2 ^ (i + 1);
have Fw := fun i => (↑i + 2) / 100;
0 < Fw (3 - 1) - 0 ∧ Fw (3 - 1) - 0 ≤ 153 * 1 * 1 * (1 / √(n_i 0) + 1 / n_i 0)
```

### `DPTheory.Paper10.witness_multilevel_and_1d_optimized_risk` (`theorem`, L7523)

```lean
theorem DPTheory.Paper10.witness_multilevel_and_1d_optimized_risk :
(have mse := fun j => 1 / 2 ^ j;
  have adj := fun j => 2 * mse j + 2 * mse (j - 1);
  1 / 2 ^ 3 + (2 * mse 0 + 2 * ∑ j ∈ Finset.Icc 1 3, 2 ^ j * adj j) / 3 < 16 * 1) ∧
  have Fw := fun i => (↑i + 2) / 100;
  0 < Fw (3 - 1) - 0 ∧
    Fw (3 - 1) - 0 ≤ 4 * 1 * 1 / √16 + 34 * 1 * 1 * 2 / 16 ∧
      ∑ i ∈ Finset.range 3, 16 / 2 ^ (i + 1) < 16
```

## 4. Negative-Control / Anti-Gaming Theorems (6)

### `DPTheory.Paper10.subsampling_noise_floor_mechanism_not_approxDP` (`theorem`, L1644)

```lean
theorem DPTheory.Paper10.subsampling_noise_floor_mechanism_not_approxDP :
∀ {n T : ℕ},
  1 ≤ n →
    ∀ {q ε δ σ : ℝ},
      0 < q →
        q ≤ 1 / 4 →
          0 < ε →
            ε ≤ 1 →
              δ ≤ 48 / 100 →
                0 < σ →
                  σ ≤ 1 / (2 * √(2 * Real.log (2 / q))) →
                    ⌈1 / q⌉₊ ≤ T →
                      ¬DPTheory.ApproxDP (DPTheory.Paper10.poissonSubsampledGaussianMech n T q σ)
                          DPTheory.HammingAdj ε δ
```

### `DPTheory.Paper10.counterexample_unbounded_relative_subgrad_1d` (`theorem`, L2100)

```lean
theorem DPTheory.Paper10.counterexample_unbounded_relative_subgrad_1d :
have f₀ := fun x => 0;
have f_ext := fun x => max 0 (-10 * x);
(ConvexOn ℝ (Set.Icc 0 1) f₀ ∧
    DPTheory.Paper10.IsLipschitzOn f₀ (Set.Icc 0 1) 1 ∧
      DPTheory.Paper10.IsSubgradientOn f₀ (Set.Icc 0 1) 0 (-10) ∧
        DPTheory.Paper10.IsSubgradientOn f₀ (Set.Icc 0 1) (1 / 10) 0) ∧
  (ConvexOn ℝ Set.univ f_ext ∧
      DPTheory.Paper10.IsLipschitzOn f_ext (Set.Icc 0 1) 1 ∧
        DPTheory.Paper10.IsSubgradient f_ext 0 (-10) ∧
          DPTheory.Paper10.IsSubgradient f_ext (1 / 10) 0) ∧
    max |0 - 1 / 10| (2 * (1 / 10) * 1) <
      |DPTheory.Paper10.projIcc 0 1 (0 - 1 / 10 * -10) -
          DPTheory.Paper10.projIcc 0 1 (1 / 10 - 1 / 10 * 0)|
```

### `DPTheory.Paper10.counterexample_postupdate_avg_bridge_1d` (`theorem`, L2222)

```lean
theorem DPTheory.Paper10.counterexample_postupdate_avg_bridge_1d :
have signG := fun x x_1 => if x_1 < 0 then -1 else 1;
(∀ (x : ℝ), DPTheory.Paper10.IsSubgradient (fun y => |y|) x (signG () x) ∧ |signG () x| ≤ 1) ∧
  0 ^ 2 / (2 * 1 * 1) + 1 * 1 ^ 2 / 2 <
      |DPTheory.Paper10.sgd1dAvg (-1) 1 1 signG 0 fun x => ()| - |0| ∧
    |DPTheory.Paper10.sgd1dPreAvg (-1) 1 1 signG 0 fun x => ()| - |0| ≤
      0 ^ 2 / (2 * 1 * 1) + 1 * 1 ^ 2 / 2
```

### `DPTheory.Paper10.negcontrol_d2_violates_1d_stability_bound` (`theorem`, L7565)

```lean
theorem DPTheory.Paper10.negcontrol_d2_violates_1d_stability_bound :
have v₁ := DPTheory.Paper10.zigzagDiff 1 1 (1 / 100) 1;
have v₂ := DPTheory.Paper10.zigzagDiff 1 1 (1 / 100) 2;
‖v₁‖ = 2 * 1 * 1 ∧ max ‖v₁‖ (2 * 1 * 1) < ‖v₂‖
```

### `DPTheory.Paper10.negcontrol_sgd1d_no_noise_not_approxDP` (`theorem`, L7602)

```lean
theorem DPTheory.Paper10.negcontrol_sgd1d_no_noise_not_approxDP :
∀ (ε δ : ℝ),
  δ < 1 →
    have g := fun b x => if b = true then 0 else -1;
    have M := fun D => MeasureTheory.Measure.dirac (DPTheory.Paper10.sgd1dAvg 0 1 1 g 0 D);
    ¬DPTheory.ApproxDP M DPTheory.HammingAdj ε δ
```

### `DPTheory.Paper10.negcontrol_unboosted_restart_penalty_gap` (`theorem`, L7629)

```lean
theorem DPTheory.Paper10.negcontrol_unboosted_restart_penalty_gap :
∀ {L lam κ : ℝ},
  0 < L → 0 < lam → 10370 < κ → 5185 * L ^ 2 / (lam * κ ^ 2) < 1 / κ * (L ^ 2 / (2 * lam))
```

## 5. Index of Remaining Public Declarations (0)

_None._
