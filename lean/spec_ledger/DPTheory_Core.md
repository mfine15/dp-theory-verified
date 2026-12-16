# Kernel SpecAudit Ledger: `DPTheory` Core

> Auto-generated directly from compiled Lean 4.37.0 `.olean` kernel environments via `scripts/dump_spec_env.lean` (`Lean.importModules` + `Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure (no definition cap).

## Module `DPTheory.Defs` (`DPTheory/Defs.lean`)

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Defs.lean` |
| Module | `DPTheory.Defs` |
| SHA-256 | `bcb4d49b71dc350e8e76a624d29c9969e23de2c299cca59b3a9e1e7d0747c170` |
| Line Count | 1,180 |
| Total Local Kernel Declarations | 116 |
| User-Visible Declarations | 82 (80 public, 2 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 0 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 15 / 15 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 0 |
| Negative-Control / Anti-Gaming Theorems | 1 |
| Witness / Neg-Control Gate | **FLAG: MISSING WITNESSES** |

### Key Definitions & Transitive Headline Dependencies (25)

### `DPTheory.HammingDist` (`def`, L57)

```lean
def DPTheory.HammingDist :
{n : ℕ} → {X : Type u_1} → [DecidableEq X] → (Fin n → X) → (Fin n → X) → ℕ
:=
fun {n} {X} [DecidableEq X] x y => hammingDist x y
```

### `DPTheory.HammingAdj` (`def`, L77)

```lean
def DPTheory.HammingAdj :
{n : ℕ} → {X : Type u_1} → [DecidableEq X] → (Fin n → X) → (Fin n → X) → Prop
:=
fun {n} {X} [DecidableEq X] x y => DPTheory.HammingDist x y ≤ 1
```

### `DPTheory.SubstAdj` (`abbrev`, L81)

```lean
abbrev DPTheory.SubstAdj :
{n : ℕ} → {X : Type u_1} → [DecidableEq X] → (Fin n → X) → (Fin n → X) → Prop
:=
fun {n} {X} [DecidableEq X] x y => DPTheory.HammingAdj x y
```

### `DPTheory.AddRemoveAdj` (`def`, L101)

```lean
def DPTheory.AddRemoveAdj :
{Y : Type u_2} → Multiset Y → Multiset Y → Prop
:=
fun {Y} s t => s = t ∨ (∃ a, s = a ::ₘ t) ∨ ∃ a, t = a ::ₘ s
```

### `DPTheory.AdjChain` (`inductive`, L124)

```lean
inductive DPTheory.AdjChain : {α : Type u_2} → (α → α → Prop) → ℕ → α → α → Prop
  | DPTheory.AdjChain.refl : ∀ {α : Type u_2} {Adj : α → α → Prop} (x : α), DPTheory.AdjChain Adj 0 x x
  | DPTheory.AdjChain.step : ∀ {α : Type u_2} {Adj : α → α → Prop} {k : ℕ} {x y z : α},
  Adj x y → DPTheory.AdjChain Adj k y z → DPTheory.AdjChain Adj (k + 1) x z
```

### `DPTheory.EpsDeltaClose` (`def`, L211)

```lean
def DPTheory.EpsDeltaClose :
{β : Type u_2} →
  [inst : MeasurableSpace β] → MeasureTheory.Measure β → MeasureTheory.Measure β → ℝ → ℝ → Prop
:=
fun {β} [MeasurableSpace β] μ ν ε δ =>
  ∀ (s : Set β), MeasurableSet s → μ s ≤ ENNReal.ofReal (Real.exp ε) * ν s + ENNReal.ofReal δ
```

### `DPTheory.ApproxDP` (`def`, L220)

```lean
def DPTheory.ApproxDP :
{α : Type u_1} →
  {β : Type u_2} →
    [inst : MeasurableSpace β] → (α → MeasureTheory.Measure β) → (α → α → Prop) → ℝ → ℝ → Prop
:=
fun {α} {β} [MeasurableSpace β] M Adj ε δ =>
  ∀ (x y : α), Adj x y → DPTheory.EpsDeltaClose (M x) (M y) ε δ
```

### `DPTheory.PureDP` (`def`, L231)

```lean
def DPTheory.PureDP :
{α : Type u_1} →
  {β : Type u_2} →
    [inst : MeasurableSpace β] → (α → MeasureTheory.Measure β) → (α → α → Prop) → ℝ → Prop
:=
fun {α} {β} [MeasurableSpace β] M Adj ε =>
  ∀ (x y : α),
    Adj x y → ∀ (s : Set β), MeasurableSet s → (M x) s ≤ ENNReal.ofReal (Real.exp ε) * (M y) s
```

### `DPTheory.ProbPureDP` (`def`, L241)

```lean
def DPTheory.ProbPureDP :
{α : Type u_1} →
  {β : Type u_2} →
    [inst : MeasurableSpace β] → (α → MeasureTheory.Measure β) → (α → α → Prop) → ℝ → Prop
:=
fun {α} {β} [MeasurableSpace β] M Adj ε =>
  (∀ (x : α), MeasureTheory.IsProbabilityMeasure (M x)) ∧ 0 ≤ ε ∧ DPTheory.PureDP M Adj ε
```

### `DPTheory.ProbApproxDP` (`def`, L245)

```lean
def DPTheory.ProbApproxDP :
{α : Type u_1} →
  {β : Type u_2} →
    [inst : MeasurableSpace β] → (α → MeasureTheory.Measure β) → (α → α → Prop) → ℝ → ℝ → Prop
:=
fun {α} {β} [MeasurableSpace β] M Adj ε δ =>
  (∀ (x : α), MeasureTheory.IsProbabilityMeasure (M x)) ∧
    0 ≤ ε ∧ 0 ≤ δ ∧ DPTheory.ApproxDP M Adj ε δ
```

### `DPTheory.PureDPPMF` (`def`, L501)

```lean
def DPTheory.PureDPPMF :
{α : Type u_1} → {β : Type u_2} → (α → PMF β) → (α → α → Prop) → ℝ → Prop
:=
fun {α} {β} M Adj ε =>
  ∀ (x y : α), Adj x y → ∀ (b : β), (M x) b ≤ ENNReal.ofReal (Real.exp ε) * (M y) b
```

### `DPTheory.tradeoffFn` (`def`, L542)

```lean
def DPTheory.tradeoffFn :
{β : Type u_2} →
  [inst : MeasurableSpace β] → MeasureTheory.Measure β → MeasureTheory.Measure β → ℝ → ℝ
:=
fun {β} [MeasurableSpace β] P Q t =>
  sInf
    {r |
      ∃ φ,
        Measurable φ ∧
          (∀ (x : β), 0 ≤ φ x ∧ φ x ≤ 1) ∧ ∫ (x : β), φ x ∂P ≤ t ∧ r = 1 - ∫ (x : β), φ x ∂Q}
```

### `DPTheory.IsValidTradeoff` (`def`, L553)

```lean
def DPTheory.IsValidTradeoff :
(ℝ → ℝ) → Prop
:=
fun f =>
  AntitoneOn f (Set.Icc 0 1) ∧ ConvexOn ℝ (Set.Icc 0 1) f ∧ ∀ t ∈ Set.Icc 0 1, 0 ≤ f t ∧ f t ≤ 1 - t
```

### `DPTheory.IsContinuousTradeoff` (`def`, L559)

```lean
def DPTheory.IsContinuousTradeoff :
(ℝ → ℝ) → Prop
:=
fun f => DPTheory.IsValidTradeoff f ∧ ContinuousOn f (Set.Icc 0 1)
```

### `DPTheory.epsDeltaTradeoff` (`def`, L599)

```lean
def DPTheory.epsDeltaTradeoff :
ℝ → ℝ → ℝ → ℝ
:=
fun ε δ t => max 0 (1 - δ - Real.exp ε * t)
```

### `DPTheory.epsDeltaSymTradeoff` (`def`, L603)

```lean
def DPTheory.epsDeltaSymTradeoff :
ℝ → ℝ → ℝ → ℝ
:=
fun ε δ t => max (max 0 (1 - δ - Real.exp ε * t)) (Real.exp (-ε) * (1 - δ - t))
```

### `DPTheory.FDP` (`def`, L608)

```lean
def DPTheory.FDP :
{α : Type u_1} →
  {β : Type u_2} →
    [inst : MeasurableSpace β] → (α → MeasureTheory.Measure β) → (α → α → Prop) → (ℝ → ℝ) → Prop
:=
fun {α} {β} [MeasurableSpace β] M Adj f =>
  ∀ (x y : α), Adj x y → ∀ t ∈ Set.Icc 0 1, f t ≤ DPTheory.tradeoffFn (M y) (M x) t
```

### `DPTheory.ProbFDP` (`def`, L616)

```lean
def DPTheory.ProbFDP :
{α : Type u_1} →
  {β : Type u_2} →
    [inst : MeasurableSpace β] → (α → MeasureTheory.Measure β) → (α → α → Prop) → (ℝ → ℝ) → Prop
:=
fun {α} {β} [MeasurableSpace β] M Adj f =>
  (∀ (x : α), MeasureTheory.IsProbabilityMeasure (M x)) ∧
    DPTheory.IsValidTradeoff f ∧ DPTheory.FDP M Adj f
```

### `DPTheory.ProbContinuousFDP` (`def`, L621)

```lean
def DPTheory.ProbContinuousFDP :
{α : Type u_1} →
  {β : Type u_2} →
    [inst : MeasurableSpace β] → (α → MeasureTheory.Measure β) → (α → α → Prop) → (ℝ → ℝ) → Prop
:=
fun {α} {β} [MeasurableSpace β] M Adj f =>
  (∀ (x : α), MeasureTheory.IsProbabilityMeasure (M x)) ∧
    DPTheory.IsContinuousTradeoff f ∧ DPTheory.FDP M Adj f
```

### `DPTheory.renyiDiv` (`def`, L1030)

```lean
def DPTheory.renyiDiv :
{β : Type u_2} →
  [inst : MeasurableSpace β] → ℝ → MeasureTheory.Measure β → MeasureTheory.Measure β → ENNReal
:=
fun {β} [MeasurableSpace β] r μ ν =>
  if 1 < r then
    if μ.AbsolutelyContinuous ν then
      have I := ∫⁻ (x : β), μ.rnDeriv ν x ^ r ∂ν;
      if I = ⊤ then ⊤ else ENNReal.ofReal ((r - 1)⁻¹ * Real.log I.toReal)
    else ⊤
  else 0
```

### `DPTheory.renyiDivPMF` (`def`, L1071)

```lean
def DPTheory.renyiDivPMF :
{β : Type u_2} → ℝ → PMF β → PMF β → ENNReal
:=
fun {β} r p q =>
  if 1 < r then
    if ∀ (b : β), q b = 0 → p b = 0 then
      have I := ∑' (b : β), (p b / q b) ^ r * q b;
      if I = ⊤ then ⊤ else ENNReal.ofReal ((r - 1)⁻¹ * Real.log I.toReal)
    else ⊤
  else 0
```

### `DPTheory.RDP` (`def`, L1146)

```lean
def DPTheory.RDP :
{α : Type u_1} →
  {β : Type u_2} →
    [inst : MeasurableSpace β] → (α → MeasureTheory.Measure β) → (α → α → Prop) → ℝ → ℝ → Prop
:=
fun {α} {β} [MeasurableSpace β] M Adj r ε =>
  1 < r ∧ ∀ (x y : α), Adj x y → DPTheory.renyiDiv r (M x) (M y) ≤ ENNReal.ofReal ε
```

### `DPTheory.ZCDP` (`def`, L1155)

```lean
def DPTheory.ZCDP :
{α : Type u_1} →
  {β : Type u_2} →
    [inst : MeasurableSpace β] → (α → MeasureTheory.Measure β) → (α → α → Prop) → ℝ → Prop
:=
fun {α} {β} [MeasurableSpace β] M Adj ρ =>
  ∀ (x y : α), Adj x y → ∀ (r : ℝ), 1 < r → DPTheory.renyiDiv r (M x) (M y) ≤ ENNReal.ofReal (r * ρ)
```

### `DPTheory.ProbRDP` (`def`, L1164)

```lean
def DPTheory.ProbRDP :
{α : Type u_1} →
  {β : Type u_2} →
    [inst : MeasurableSpace β] → (α → MeasureTheory.Measure β) → (α → α → Prop) → ℝ → ℝ → Prop
:=
fun {α} {β} [MeasurableSpace β] M Adj r ε =>
  (∀ (x : α), MeasureTheory.IsProbabilityMeasure (M x)) ∧ 0 ≤ ε ∧ DPTheory.RDP M Adj r ε
```

### `DPTheory.ProbZCDP` (`def`, L1168)

```lean
def DPTheory.ProbZCDP :
{α : Type u_1} →
  {β : Type u_2} →
    [inst : MeasurableSpace β] → (α → MeasureTheory.Measure β) → (α → α → Prop) → ℝ → Prop
:=
fun {α} {β} [MeasurableSpace β] M Adj ρ =>
  (∀ (x : α), MeasureTheory.IsProbabilityMeasure (M x)) ∧ 0 ≤ ρ ∧ DPTheory.ZCDP M Adj ρ
```

### Headline Theorems (20)

### `DPTheory.approxDP_iff_epsDeltaClose` (`theorem`, L250)

```lean
theorem DPTheory.approxDP_iff_epsDeltaClose :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {M : α → MeasureTheory.Measure β}
  {Adj : α → α → Prop} {ε δ : ℝ},
  DPTheory.ApproxDP M Adj ε δ ↔ ∀ (x y : α), Adj x y → DPTheory.EpsDeltaClose (M x) (M y) ε δ
```

### `DPTheory.pureDP_iff_approxDP_zero` (`theorem`, L254)

```lean
theorem DPTheory.pureDP_iff_approxDP_zero :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {M : α → MeasureTheory.Measure β}
  {Adj : α → α → Prop} {ε : ℝ}, DPTheory.PureDP M Adj ε ↔ DPTheory.ApproxDP M Adj ε 0
```

### `DPTheory.PureDP.approxDP` (`theorem`, L259)

```lean
theorem DPTheory.PureDP.approxDP :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {M : α → MeasureTheory.Measure β}
  {Adj : α → α → Prop} {ε δ : ℝ}, DPTheory.PureDP M Adj ε → DPTheory.ApproxDP M Adj ε δ
```

### `DPTheory.ProbPureDP.toProbApproxDP` (`theorem`, L266)

```lean
theorem DPTheory.ProbPureDP.toProbApproxDP :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {M : α → MeasureTheory.Measure β}
  {Adj : α → α → Prop} {ε δ : ℝ},
  DPTheory.ProbPureDP M Adj ε → 0 ≤ δ → DPTheory.ProbApproxDP M Adj ε δ
```

### `DPTheory.EpsDeltaClose.trans` (`theorem`, L298)

```lean
theorem DPTheory.EpsDeltaClose.trans :
∀ {β : Type u_2} [inst : MeasurableSpace β] {μ ν ξ : MeasureTheory.Measure β} {ε₁ ε₂ δ₁ δ₂ : ℝ},
  0 ≤ δ₁ →
    0 ≤ δ₂ →
      DPTheory.EpsDeltaClose μ ν ε₁ δ₁ →
        DPTheory.EpsDeltaClose ν ξ ε₂ δ₂ →
          DPTheory.EpsDeltaClose μ ξ (ε₁ + ε₂) (Real.exp ε₁ * δ₂ + δ₁)
```

### `DPTheory.EpsDeltaClose.map` (`theorem`, L311)

```lean
theorem DPTheory.EpsDeltaClose.map :
∀ {β : Type u_2} [inst : MeasurableSpace β] {γ : Type u_3} [inst_1 : MeasurableSpace γ]
  {μ ν : MeasureTheory.Measure β} {ε δ : ℝ},
  DPTheory.EpsDeltaClose μ ν ε δ →
    ∀ {f : β → γ},
      Measurable f →
        DPTheory.EpsDeltaClose (MeasureTheory.Measure.map f μ) (MeasureTheory.Measure.map f ν) ε δ
```

### `DPTheory.approxDP_toReal` (`theorem`, L319)

```lean
theorem DPTheory.approxDP_toReal :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {M : α → MeasureTheory.Measure β}
  {Adj : α → α → Prop} {ε δ : ℝ},
  DPTheory.ApproxDP M Adj ε δ →
    0 ≤ δ →
      ∀ {x y : α},
        Adj x y →
          ∀ [MeasureTheory.IsFiniteMeasure (M x)] [MeasureTheory.IsFiniteMeasure (M y)] {s : Set β},
            MeasurableSet s → ((M x) s).toReal ≤ Real.exp ε * ((M y) s).toReal + δ
```

### `DPTheory.integral_le_of_approxDP_pair` (`theorem`, L413)

```lean
theorem DPTheory.integral_le_of_approxDP_pair :
∀ {β : Type u_2} [inst : MeasurableSpace β] {μ ν : MeasureTheory.Measure β}
  [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.IsFiniteMeasure ν] {ε δ : ℝ},
  0 ≤ δ →
    (∀ (s : Set β), MeasurableSet s → μ s ≤ ENNReal.ofReal (Real.exp ε) * ν s + ENNReal.ofReal δ) →
      ∀ {φ : β → ℝ},
        Measurable φ →
          (∀ (x : β), 0 ≤ φ x) →
            (∀ (x : β), φ x ≤ 1) → ∫ (x : β), φ x ∂μ ≤ Real.exp ε * ∫ (x : β), φ x ∂ν + δ
```

### `DPTheory.EpsDeltaClose.bind` (`theorem`, L436)

```lean
theorem DPTheory.EpsDeltaClose.bind :
∀ {β : Type u_2} [inst : MeasurableSpace β] {γ : Type u_3} [inst_1 : MeasurableSpace γ]
  {μ ν : MeasureTheory.Measure β} {ε δ : ℝ},
  DPTheory.EpsDeltaClose μ ν ε δ →
    ∀ {K : β → MeasureTheory.Measure γ},
      Measurable K →
        ∀ [∀ (b : β), MeasureTheory.IsProbabilityMeasure (K b)],
          DPTheory.EpsDeltaClose (μ.bind K) (ν.bind K) ε δ
```

### `DPTheory.EpsDeltaClose.prod` (`theorem`, L447)

```lean
theorem DPTheory.EpsDeltaClose.prod :
∀ {β : Type u_2} [inst : MeasurableSpace β] {γ : Type u_3} [inst_1 : MeasurableSpace γ]
  {μ₁ ν₁ : MeasureTheory.Measure β} {μ₂ ν₂ : MeasureTheory.Measure γ}
  [MeasureTheory.IsProbabilityMeasure μ₁] [MeasureTheory.IsProbabilityMeasure ν₁]
  [MeasureTheory.IsProbabilityMeasure μ₂] [MeasureTheory.IsProbabilityMeasure ν₂] {ε₁ ε₂ δ₁ δ₂ : ℝ},
  0 ≤ δ₁ →
    0 ≤ δ₂ →
      DPTheory.EpsDeltaClose μ₁ ν₁ ε₁ δ₁ →
        DPTheory.EpsDeltaClose μ₂ ν₂ ε₂ δ₂ →
          DPTheory.EpsDeltaClose (μ₁.prod μ₂) (ν₁.prod ν₂) (ε₁ + ε₂) (δ₁ + δ₂)
```

### `DPTheory.pureDP_pmf_iff` (`theorem`, L505)

```lean
theorem DPTheory.pureDP_pmf_iff :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] [MeasurableSingletonClass β]
  {M : α → PMF β} {Adj : α → α → Prop} {ε : ℝ},
  DPTheory.PureDP (fun x => (M x).toMeasure) Adj ε ↔ DPTheory.PureDPPMF M Adj ε
```

### `DPTheory.pureDP_pmf_of_real` (`theorem`, L521)

```lean
theorem DPTheory.pureDP_pmf_of_real :
∀ {α : Type u_1} {β : Type u_2} {M : α → PMF β} [inst : MeasurableSpace β]
  [MeasurableSingletonClass β] {Adj : α → α → Prop} {ε : ℝ},
  (∀ (x y : α), Adj x y → ∀ (b : β), ((M x) b).toReal ≤ Real.exp ε * ((M y) b).toReal) →
    DPTheory.PureDP (fun x => (M x).toMeasure) Adj ε
```

### `DPTheory.ProbContinuousFDP.toProbFDP` (`theorem`, L625)

```lean
theorem DPTheory.ProbContinuousFDP.toProbFDP :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {M : α → MeasureTheory.Measure β}
  {Adj : α → α → Prop} {f : ℝ → ℝ}, DPTheory.ProbContinuousFDP M Adj f → DPTheory.ProbFDP M Adj f
```

### `DPTheory.tradeoffFn_le_map` (`theorem`, L694)

```lean
theorem DPTheory.tradeoffFn_le_map :
∀ {β : Type u_2} [inst : MeasurableSpace β] {γ : Type u_3} [inst_1 : MeasurableSpace γ]
  (P Q : MeasureTheory.Measure β) [MeasureTheory.IsProbabilityMeasure P]
  [MeasureTheory.IsProbabilityMeasure Q] {g : β → γ},
  Measurable g →
    ∀ {t : ℝ},
      0 ≤ t →
        DPTheory.tradeoffFn P Q t ≤
          DPTheory.tradeoffFn (MeasureTheory.Measure.map g P) (MeasureTheory.Measure.map g Q) t
```

### `DPTheory.tradeoffFn_le_bind` (`theorem`, L804)

```lean
theorem DPTheory.tradeoffFn_le_bind :
∀ {β : Type u_2} [inst : MeasurableSpace β] {γ : Type u_3} [inst_1 : MeasurableSpace γ]
  (P Q : MeasureTheory.Measure β) [MeasureTheory.IsProbabilityMeasure P]
  [MeasureTheory.IsProbabilityMeasure Q] {K : β → MeasureTheory.Measure γ},
  Measurable K →
    ∀ [∀ (b : β), MeasureTheory.IsProbabilityMeasure (K b)] {t : ℝ},
      0 ≤ t → DPTheory.tradeoffFn P Q t ≤ DPTheory.tradeoffFn (P.bind K) (Q.bind K) t
```

### `DPTheory.tradeoffFn_convex_comb_ge` (`theorem`, L852)

```lean
theorem DPTheory.tradeoffFn_convex_comb_ge :
∀ {β : Type u_2} [inst : MeasurableSpace β] (P₁ Q₁ P₂ Q₂ : MeasureTheory.Measure β)
  [MeasureTheory.IsProbabilityMeasure P₁] [MeasureTheory.IsProbabilityMeasure Q₁]
  [MeasureTheory.IsProbabilityMeasure P₂] [MeasureTheory.IsProbabilityMeasure Q₂] {f : ℝ → ℝ},
  AntitoneOn f (Set.Icc 0 1) →
    ConvexOn ℝ (Set.Icc 0 1) f →
      (∀ t ∈ Set.Icc 0 1, f t ≤ DPTheory.tradeoffFn P₁ Q₁ t) →
        (∀ t ∈ Set.Icc 0 1, f t ≤ DPTheory.tradeoffFn P₂ Q₂ t) →
          ∀ {w : ℝ},
            w ∈ Set.Icc 0 1 →
              ∀ {t : ℝ},
                t ∈ Set.Icc 0 1 →
                  f t ≤
                    DPTheory.tradeoffFn (ENNReal.ofReal w • P₁ + ENNReal.ofReal (1 - w) • P₂)
                      (ENNReal.ofReal w • Q₁ + ENNReal.ofReal (1 - w) • Q₂) t
```

### `DPTheory.approxDP_pair_iff_tradeoffFn` (`theorem`, L917)

```lean
theorem DPTheory.approxDP_pair_iff_tradeoffFn :
∀ {β : Type u_2} [inst : MeasurableSpace β] (P Q : MeasureTheory.Measure β)
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q] {ε δ : ℝ},
  0 ≤ δ →
    ((∀ (s : Set β), MeasurableSet s → Q s ≤ ENNReal.ofReal (Real.exp ε) * P s + ENNReal.ofReal δ) ↔
      ∀ t ∈ Set.Icc 0 1, DPTheory.epsDeltaTradeoff ε δ t ≤ DPTheory.tradeoffFn P Q t)
```

### `DPTheory.approxDP_iff_fdp` (`theorem`, L967)

```lean
theorem DPTheory.approxDP_iff_fdp :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {M : α → MeasureTheory.Measure β}
  [∀ (x : α), MeasureTheory.IsProbabilityMeasure (M x)] {Adj : α → α → Prop} {ε δ : ℝ},
  0 ≤ δ → (DPTheory.ApproxDP M Adj ε δ ↔ DPTheory.FDP M Adj (DPTheory.epsDeltaTradeoff ε δ))
```

### `DPTheory.approxDP_iff_sym_fdp` (`theorem`, L977)

```lean
theorem DPTheory.approxDP_iff_sym_fdp :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {M : α → MeasureTheory.Measure β}
  [∀ (x : α), MeasureTheory.IsProbabilityMeasure (M x)] {Adj : α → α → Prop},
  (∀ (x y : α), Adj x y → Adj y x) →
    ∀ {ε δ : ℝ},
      0 ≤ δ → (DPTheory.ApproxDP M Adj ε δ ↔ DPTheory.FDP M Adj (DPTheory.epsDeltaSymTradeoff ε δ))
```

### `DPTheory.renyiDiv_of_ac` (`theorem`, L1046)

```lean
theorem DPTheory.renyiDiv_of_ac :
∀ {β : Type u_2} [inst : MeasurableSpace β] {r : ℝ},
  1 < r →
    ∀ {μ ν : MeasureTheory.Measure β},
      μ.AbsolutelyContinuous ν →
        ∫⁻ (x : β), μ.rnDeriv ν x ^ r ∂ν ≠ ⊤ →
          DPTheory.renyiDiv r μ ν =
            ENNReal.ofReal ((r - 1)⁻¹ * Real.log (∫⁻ (x : β), μ.rnDeriv ν x ^ r ∂ν).toReal)
```

### Built-in Negative Controls (1)

### `DPTheory.discontinuousZeroOne_valid_not_continuous` (`theorem`, L563)

```lean
theorem DPTheory.discontinuousZeroOne_valid_not_continuous :
have f := fun t => if t = 0 then 1 else 0;
DPTheory.IsValidTradeoff f ∧ ¬DPTheory.IsContinuousTradeoff f
```

## Module `DPTheory.Composition` (`DPTheory/Composition.lean`)

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Composition.lean` |
| Module | `DPTheory.Composition` |
| SHA-256 | `d4cf3d97ab3eab103196e7c61aa121b51304525fe4baf39458c58eae662ee4b1` |
| Line Count | 929 |
| Total Local Kernel Declarations | 57 |
| User-Visible Declarations | 44 (43 public, 1 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 0 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 1 / 1 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 0 |
| Negative-Control / Anti-Gaming Theorems | 0 |
| Witness / Neg-Control Gate | **FLAG: MISSING BOTH** |

### Key Definitions & Transitive Headline Dependencies (1)

### `DPTheory.adaptivePi` (`def`, L697)

```lean
def DPTheory.adaptivePi :
{α : Type u_4} →
  {β : Type u_5} →
    [inst : MeasurableSpace β] →
      ((j : ℕ) → α → ProbabilityTheory.Kernel (Fin j → β) β) →
        (k : ℕ) → α → MeasureTheory.Measure (Fin k → β)
:=
fun {α} {β} [MeasurableSpace β] κ x x_1 =>
  Nat.brecOn (motive := fun x => α → MeasureTheory.Measure (Fin x → β)) x (DPTheory.adaptivePi._f κ)
    x_1
```

### Headline Theorems (20)

### `DPTheory.FDP.postprocess_bind` (`theorem`, L113)

```lean
theorem DPTheory.FDP.postprocess_bind :
∀ {α : Type u_1} {β : Type u_2} {γ : Type u_3} [inst : MeasurableSpace β]
  [inst_1 : MeasurableSpace γ] {M : α → MeasureTheory.Measure β} {Adj : α → α → Prop}
  [∀ (x : α), MeasureTheory.IsProbabilityMeasure (M x)] {fn : ℝ → ℝ},
  DPTheory.FDP M Adj fn →
    ∀ {K : β → MeasureTheory.Measure γ},
      Measurable K →
        ∀ [∀ (b : β), MeasureTheory.IsProbabilityMeasure (K b)],
          DPTheory.FDP (fun x => (M x).bind K) Adj fn
```

### `DPTheory.ApproxDP.postprocess_bind` (`theorem`, L131)

```lean
theorem DPTheory.ApproxDP.postprocess_bind :
∀ {α : Type u_1} {β : Type u_2} {γ : Type u_3} [inst : MeasurableSpace β]
  [inst_1 : MeasurableSpace γ] {M : α → MeasureTheory.Measure β} {Adj : α → α → Prop} {ε δ : ℝ},
  DPTheory.ApproxDP M Adj ε δ →
    ∀ {K : β → MeasureTheory.Measure γ},
      Measurable K →
        ∀ [∀ (b : β), MeasureTheory.IsProbabilityMeasure (K b)],
          DPTheory.ApproxDP (fun x => (M x).bind K) Adj ε δ
```

### `DPTheory.PureDP.adaptive_compProd` (`theorem`, L346)

```lean
theorem DPTheory.PureDP.adaptive_compProd :
∀ {α : Type u_1} {β : Type u_2} {γ : Type u_3} [inst : MeasurableSpace β]
  [inst_1 : MeasurableSpace γ] {Adj : α → α → Prop} {M₁ : α → MeasureTheory.Measure β}
  [∀ (x : α), MeasureTheory.SFinite (M₁ x)] {κ₂ : α → ProbabilityTheory.Kernel β γ}
  [∀ (x : α), ProbabilityTheory.IsSFiniteKernel (κ₂ x)] {ε₁ ε₂ : ℝ},
  DPTheory.PureDP M₁ Adj ε₁ →
    (∀ (b : β), DPTheory.PureDP (fun x => (κ₂ x) b) Adj ε₂) →
      DPTheory.PureDP (fun x => (M₁ x).compProd (κ₂ x)) Adj (ε₁ + ε₂)
```

### `DPTheory.ApproxDP.adaptive_compProd` (`theorem`, L375)

```lean
theorem DPTheory.ApproxDP.adaptive_compProd :
∀ {α : Type u_1} {β : Type u_2} {γ : Type u_3} [inst : MeasurableSpace β]
  [inst_1 : MeasurableSpace γ] {Adj : α → α → Prop} {M₁ : α → MeasureTheory.Measure β}
  [∀ (x : α), MeasureTheory.IsProbabilityMeasure (M₁ x)] {κ₂ : α → ProbabilityTheory.Kernel β γ}
  [∀ (x : α), ProbabilityTheory.IsMarkovKernel (κ₂ x)] {ε₁ ε₂ δ₁ δ₂ : ℝ},
  0 ≤ δ₁ →
    0 ≤ δ₂ →
      DPTheory.ApproxDP M₁ Adj ε₁ δ₁ →
        (∀ (b : β), DPTheory.ApproxDP (fun x => (κ₂ x) b) Adj ε₂ δ₂) →
          DPTheory.ApproxDP (fun x => (M₁ x).compProd (κ₂ x)) Adj (ε₁ + ε₂) (δ₁ + δ₂)
```

### `DPTheory.PureDP.adaptive_bind` (`theorem`, L416)

```lean
theorem DPTheory.PureDP.adaptive_bind :
∀ {α : Type u_1} {β : Type u_2} {γ : Type u_3} [inst : MeasurableSpace β]
  [inst_1 : MeasurableSpace γ] {Adj : α → α → Prop} {M₁ : α → MeasureTheory.Measure β}
  {M₂ : α → β → MeasureTheory.Measure γ} {ε₁ ε₂ : ℝ},
  (∀ (x : α), Measurable (M₂ x)) →
    DPTheory.PureDP M₁ Adj ε₁ →
      (∀ (b : β), DPTheory.PureDP (fun x => M₂ x b) Adj ε₂) →
        DPTheory.PureDP (fun x => (M₁ x).bind (M₂ x)) Adj (ε₁ + ε₂)
```

### `DPTheory.ApproxDP.adaptive_bind` (`theorem`, L439)

```lean
theorem DPTheory.ApproxDP.adaptive_bind :
∀ {α : Type u_1} {β : Type u_2} {γ : Type u_3} [inst : MeasurableSpace β]
  [inst_1 : MeasurableSpace γ] {Adj : α → α → Prop} {M₁ : α → MeasureTheory.Measure β}
  [∀ (x : α), MeasureTheory.IsProbabilityMeasure (M₁ x)] {M₂ : α → β → MeasureTheory.Measure γ},
  (∀ (x : α), Measurable (M₂ x)) →
    ∀ [∀ (x : α) (b : β), MeasureTheory.IsProbabilityMeasure (M₂ x b)] {ε₁ ε₂ δ₁ δ₂ : ℝ},
      0 ≤ δ₁ →
        0 ≤ δ₂ →
          DPTheory.ApproxDP M₁ Adj ε₁ δ₁ →
            (∀ (b : β), DPTheory.ApproxDP (fun x => M₂ x b) Adj ε₂ δ₂) →
              DPTheory.ApproxDP (fun x => (M₁ x).bind (M₂ x)) Adj (ε₁ + ε₂) (δ₁ + δ₂)
```

### `DPTheory.PureDP.prod_comp` (`theorem`, L480)

```lean
theorem DPTheory.PureDP.prod_comp :
∀ {α : Type u_1} {β : Type u_2} {γ : Type u_3} [inst : MeasurableSpace β]
  [inst_1 : MeasurableSpace γ] {Adj : α → α → Prop} {M₁ : α → MeasureTheory.Measure β}
  {M₂ : α → MeasureTheory.Measure γ} [∀ (x : α), MeasureTheory.SFinite (M₁ x)]
  [∀ (x : α), MeasureTheory.SFinite (M₂ x)] {ε₁ ε₂ : ℝ},
  DPTheory.PureDP M₁ Adj ε₁ →
    DPTheory.PureDP M₂ Adj ε₂ → DPTheory.PureDP (fun x => (M₁ x).prod (M₂ x)) Adj (ε₁ + ε₂)
```

### `DPTheory.ApproxDP.prod_comp` (`theorem`, L490)

```lean
theorem DPTheory.ApproxDP.prod_comp :
∀ {α : Type u_1} {β : Type u_2} {γ : Type u_3} [inst : MeasurableSpace β]
  [inst_1 : MeasurableSpace γ] {Adj : α → α → Prop} {M₁ : α → MeasureTheory.Measure β}
  {M₂ : α → MeasureTheory.Measure γ} [∀ (x : α), MeasureTheory.IsProbabilityMeasure (M₁ x)]
  [∀ (x : α), MeasureTheory.IsProbabilityMeasure (M₂ x)] {ε₁ ε₂ δ₁ δ₂ : ℝ},
  0 ≤ δ₁ →
    0 ≤ δ₂ →
      DPTheory.ApproxDP M₁ Adj ε₁ δ₁ →
        DPTheory.ApproxDP M₂ Adj ε₂ δ₂ →
          DPTheory.ApproxDP (fun x => (M₁ x).prod (M₂ x)) Adj (ε₁ + ε₂) (δ₁ + δ₂)
```

### `DPTheory.PureDP.adaptive_pmf_joint` (`theorem`, L502)

```lean
theorem DPTheory.PureDP.adaptive_pmf_joint :
∀ {α : Type u_1} {β : Type u_2} {γ : Type u_3} [inst : MeasurableSpace β]
  [inst_1 : MeasurableSpace γ] {Adj : α → α → Prop} [DiscreteMeasurableSpace β]
  [DiscreteMeasurableSpace γ] {P₁ : α → PMF β} {P₂ : α → β → PMF γ} {ε₁ ε₂ : ℝ},
  DPTheory.PureDP (fun x => (P₁ x).toMeasure) Adj ε₁ →
    (∀ (b : β), DPTheory.PureDP (fun x => (P₂ x b).toMeasure) Adj ε₂) →
      DPTheory.PureDP (fun x => ((P₁ x).bind fun b => PMF.map (fun c => (b, c)) (P₂ x b)).toMeasure)
        Adj (ε₁ + ε₂)
```

### `DPTheory.PureDP.adaptive_pmf_bind` (`theorem`, L538)

```lean
theorem DPTheory.PureDP.adaptive_pmf_bind :
∀ {α : Type u_1} {β : Type u_2} {γ : Type u_3} [inst : MeasurableSpace β]
  [inst_1 : MeasurableSpace γ] {Adj : α → α → Prop} [DiscreteMeasurableSpace β]
  [DiscreteMeasurableSpace γ] {P₁ : α → PMF β} {P₂ : α → β → PMF γ} {ε₁ ε₂ : ℝ},
  DPTheory.PureDP (fun x => (P₁ x).toMeasure) Adj ε₁ →
    (∀ (b : β), DPTheory.PureDP (fun x => (P₂ x b).toMeasure) Adj ε₂) →
      DPTheory.PureDP (fun x => ((P₁ x).bind (P₂ x)).toMeasure) Adj (ε₁ + ε₂)
```

### `DPTheory.ApproxDP.adaptive_pmf_bind` (`theorem`, L547)

```lean
theorem DPTheory.ApproxDP.adaptive_pmf_bind :
∀ {α : Type u_1} {β : Type u_2} {γ : Type u_3} [inst : MeasurableSpace β]
  [inst_1 : MeasurableSpace γ] {Adj : α → α → Prop} [DiscreteMeasurableSpace β]
  [DiscreteMeasurableSpace γ] {P₁ : α → PMF β} {P₂ : α → β → PMF γ} {ε₁ ε₂ δ₁ δ₂ : ℝ},
  0 ≤ δ₁ →
    0 ≤ δ₂ →
      DPTheory.ApproxDP (fun x => (P₁ x).toMeasure) Adj ε₁ δ₁ →
        (∀ (b : β), DPTheory.ApproxDP (fun x => (P₂ x b).toMeasure) Adj ε₂ δ₂) →
          DPTheory.ApproxDP (fun x => ((P₁ x).bind (P₂ x)).toMeasure) Adj (ε₁ + ε₂) (δ₁ + δ₂)
```

### `DPTheory.ApproxDP.adaptive_pmf_joint` (`theorem`, L558)

```lean
theorem DPTheory.ApproxDP.adaptive_pmf_joint :
∀ {α : Type u_1} {β : Type u_2} {γ : Type u_3} [inst : MeasurableSpace β]
  [inst_1 : MeasurableSpace γ] {Adj : α → α → Prop} [DiscreteMeasurableSpace β]
  [DiscreteMeasurableSpace γ] {P₁ : α → PMF β} {P₂ : α → β → PMF γ} {ε₁ ε₂ δ₁ δ₂ : ℝ},
  0 ≤ δ₁ →
    0 ≤ δ₂ →
      DPTheory.ApproxDP (fun x => (P₁ x).toMeasure) Adj ε₁ δ₁ →
        (∀ (b : β), DPTheory.ApproxDP (fun x => (P₂ x b).toMeasure) Adj ε₂ δ₂) →
          DPTheory.ApproxDP
            (fun x => ((P₁ x).bind fun b => PMF.map (fun c => (b, c)) (P₂ x b)).toMeasure) Adj
            (ε₁ + ε₂) (δ₁ + δ₂)
```

### `DPTheory.PureDP.pi_comp` (`theorem`, L611)

```lean
theorem DPTheory.PureDP.pi_comp :
∀ {α : Type u_1} {Adj : α → α → Prop} {k : ℕ} {β : Fin k → Type u_4}
  [inst : (j : Fin k) → MeasurableSpace (β j)] {M : (j : Fin k) → α → MeasureTheory.Measure (β j)}
  [∀ (j : Fin k) (x : α), MeasureTheory.SigmaFinite (M j x)] {ε : Fin k → ℝ},
  (∀ (j : Fin k), DPTheory.PureDP (M j) Adj (ε j)) →
    DPTheory.PureDP (fun x => MeasureTheory.Measure.pi fun j => M j x) Adj (∑ j, ε j)
```

### `DPTheory.ApproxDP.pi_comp` (`theorem`, L646)

```lean
theorem DPTheory.ApproxDP.pi_comp :
∀ {α : Type u_1} {Adj : α → α → Prop} {k : ℕ} {β : Fin k → Type u_4}
  [inst : (j : Fin k) → MeasurableSpace (β j)] {M : (j : Fin k) → α → MeasureTheory.Measure (β j)}
  [∀ (j : Fin k) (x : α), MeasureTheory.IsProbabilityMeasure (M j x)] {ε δ : Fin k → ℝ},
  (∀ (j : Fin k), 0 ≤ δ j) →
    (∀ (j : Fin k), DPTheory.ApproxDP (M j) Adj (ε j) (δ j)) →
      DPTheory.ApproxDP (fun x => MeasureTheory.Measure.pi fun j => M j x) Adj (∑ j, ε j) (∑ j, δ j)
```

### `DPTheory.PureDP.adaptive_pi` (`theorem`, L715)

```lean
theorem DPTheory.PureDP.adaptive_pi :
∀ {α : Type u_1} {Adj : α → α → Prop} {β : Type u_4} [inst : MeasurableSpace β]
  {κ : (j : ℕ) → α → ProbabilityTheory.Kernel (Fin j → β) β}
  [∀ (j : ℕ) (x : α), ProbabilityTheory.IsMarkovKernel (κ j x)] {ε : ℕ → ℝ},
  (∀ (j : ℕ) (h : Fin j → β), DPTheory.PureDP (fun x => (κ j x) h) Adj (ε j)) →
    ∀ (k : ℕ), DPTheory.PureDP (DPTheory.adaptivePi κ k) Adj (∑ j, ε ↑j)
```

### `DPTheory.ApproxDP.adaptive_pi` (`theorem`, L731)

```lean
theorem DPTheory.ApproxDP.adaptive_pi :
∀ {α : Type u_1} {Adj : α → α → Prop} {β : Type u_4} [inst : MeasurableSpace β]
  {κ : (j : ℕ) → α → ProbabilityTheory.Kernel (Fin j → β) β}
  [∀ (j : ℕ) (x : α), ProbabilityTheory.IsMarkovKernel (κ j x)] {ε δ : ℕ → ℝ},
  (∀ (j : ℕ), 0 ≤ δ j) →
    (∀ (j : ℕ) (h : Fin j → β), DPTheory.ApproxDP (fun x => (κ j x) h) Adj (ε j) (δ j)) →
      ∀ (k : ℕ), DPTheory.ApproxDP (DPTheory.adaptivePi κ k) Adj (∑ j, ε ↑j) (∑ j, δ ↑j)
```

### `DPTheory.PureDP.parallel_prod` (`theorem`, L756)

```lean
theorem DPTheory.PureDP.parallel_prod :
∀ {α : Type u_1} {α₁ : Type u_2} {α₂ : Type u_3} {β₁ : Type u_4} {β₂ : Type u_5}
  [inst : MeasurableSpace β₁] [inst_1 : MeasurableSpace β₂] {Adj : α → α → Prop}
  {Adj₁ : α₁ → α₁ → Prop} {Adj₂ : α₂ → α₂ → Prop} (proj₁ : α → α₁) (proj₂ : α → α₂),
  (∀ (x y : α),
      Adj x y →
        Adj₁ (proj₁ x) (proj₁ y) ∧ proj₂ x = proj₂ y ∨
          proj₁ x = proj₁ y ∧ Adj₂ (proj₂ x) (proj₂ y)) →
    ∀ {M₁ : α₁ → MeasureTheory.Measure β₁} {M₂ : α₂ → MeasureTheory.Measure β₂}
      [∀ (a : α₁), MeasureTheory.SFinite (M₁ a)] [∀ (a : α₂), MeasureTheory.SFinite (M₂ a)] {ε : ℝ},
      DPTheory.PureDP M₁ Adj₁ ε →
        DPTheory.PureDP M₂ Adj₂ ε →
          DPTheory.PureDP (fun x => (M₁ (proj₁ x)).prod (M₂ (proj₂ x))) Adj ε
```

### `DPTheory.ApproxDP.parallel_prod` (`theorem`, L787)

```lean
theorem DPTheory.ApproxDP.parallel_prod :
∀ {α : Type u_1} {α₁ : Type u_2} {α₂ : Type u_3} {β₁ : Type u_4} {β₂ : Type u_5}
  [inst : MeasurableSpace β₁] [inst_1 : MeasurableSpace β₂] {Adj : α → α → Prop}
  {Adj₁ : α₁ → α₁ → Prop} {Adj₂ : α₂ → α₂ → Prop} (proj₁ : α → α₁) (proj₂ : α → α₂),
  (∀ (x y : α),
      Adj x y →
        Adj₁ (proj₁ x) (proj₁ y) ∧ proj₂ x = proj₂ y ∨
          proj₁ x = proj₁ y ∧ Adj₂ (proj₂ x) (proj₂ y)) →
    ∀ {M₁ : α₁ → MeasureTheory.Measure β₁} {M₂ : α₂ → MeasureTheory.Measure β₂}
      [∀ (a : α₁), MeasureTheory.IsProbabilityMeasure (M₁ a)]
      [∀ (a : α₂), MeasureTheory.IsProbabilityMeasure (M₂ a)] {ε δ : ℝ},
      DPTheory.ApproxDP M₁ Adj₁ ε δ →
        DPTheory.ApproxDP M₂ Adj₂ ε δ →
          DPTheory.ApproxDP (fun x => (M₁ (proj₁ x)).prod (M₂ (proj₂ x))) Adj ε δ
```

### `DPTheory.PureDP.parallel_pi` (`theorem`, L812)

```lean
theorem DPTheory.PureDP.parallel_pi :
∀ {m : ℕ} {α : Type u_1} {B : Fin m → Type u_2} {β : Fin m → Type u_3}
  [inst : (j : Fin m) → MeasurableSpace (β j)] {Adj : α → α → Prop}
  {AdjB : (j : Fin m) → B j → B j → Prop} (block : (j : Fin m) → α → B j),
  (∀ (x y : α),
      Adj x y →
        (∀ (j : Fin m), block j x = block j y) ∨
          ∃ j₀, AdjB j₀ (block j₀ x) (block j₀ y) ∧ ∀ (j : Fin m), j ≠ j₀ → block j x = block j y) →
    ∀ (M : (j : Fin m) → B j → MeasureTheory.Measure (β j))
      [∀ (j : Fin m) (b : B j), MeasureTheory.SigmaFinite (M j b)] {ε : ℝ},
      0 ≤ ε →
        (∀ (j : Fin m), DPTheory.PureDP (M j) (AdjB j) ε) →
          DPTheory.PureDP (fun x => MeasureTheory.Measure.pi fun j => M j (block j x)) Adj ε
```

### `DPTheory.ApproxDP.parallel_pi` (`theorem`, L871)

```lean
theorem DPTheory.ApproxDP.parallel_pi :
∀ {m : ℕ} {α : Type u_1} {B : Fin m → Type u_2} {β : Fin m → Type u_3}
  [inst : (j : Fin m) → MeasurableSpace (β j)] {Adj : α → α → Prop}
  {AdjB : (j : Fin m) → B j → B j → Prop} (block : (j : Fin m) → α → B j),
  (∀ (x y : α),
      Adj x y →
        (∀ (j : Fin m), block j x = block j y) ∨
          ∃ j₀, AdjB j₀ (block j₀ x) (block j₀ y) ∧ ∀ (j : Fin m), j ≠ j₀ → block j x = block j y) →
    ∀ (M : (j : Fin m) → B j → MeasureTheory.Measure (β j))
      [∀ (j : Fin m) (b : B j), MeasureTheory.IsProbabilityMeasure (M j b)] {ε δ : ℝ},
      0 ≤ ε →
        (∀ (j : Fin m), DPTheory.ApproxDP (M j) (AdjB j) ε δ) →
          DPTheory.ApproxDP (fun x => MeasureTheory.Measure.pi fun j => M j (block j x)) Adj ε δ
```

## Module `DPTheory.Mechanisms` (`DPTheory/Mechanisms.lean`)

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Mechanisms.lean` |
| Module | `DPTheory.Mechanisms` |
| SHA-256 | `1f49aa8a4021250128d31a6e89d88dca67797af57ae6c693608fb1ef44e3646c` |
| Line Count | 1,358 |
| Total Local Kernel Declarations | 122 |
| User-Visible Declarations | 62 (56 public, 6 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 0 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 15 / 15 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 0 |
| Negative-Control / Anti-Gaming Theorems | 5 |
| Witness / Neg-Control Gate | **FLAG: MISSING WITNESSES** |

### Key Definitions & Transitive Headline Dependencies (15)

### `DPTheory.rrBoolPMF` (`def`, L119)

```lean
def DPTheory.rrBoolPMF :
ℝ → Bool → PMF Bool
:=
fun ε x =>
  PMF.ofFintype (fun b => ENNReal.ofReal ((if b = x then Real.exp ε else 1) / (Real.exp ε + 1))) ⋯
```

### `DPTheory.signBool` (`def`, L166)

```lean
def DPTheory.signBool :
Bool → ℝ
:=
fun b => if b = true then 1 else -1
```

### `DPTheory.rrBoolEstimator` (`def`, L169)

```lean
def DPTheory.rrBoolEstimator :
ℝ → Bool → ℝ
:=
fun ε y => (Real.exp ε + 1) / (Real.exp ε - 1) * DPTheory.signBool y
```

### `DPTheory.rrFinPMF` (`def`, L206)

```lean
def DPTheory.rrFinPMF :
{k : ℕ} → [NeZero k] → ℝ → Fin k → PMF (Fin k)
:=
fun {k} [NeZero k] ε x =>
  PMF.ofFintype
    (fun y => ENNReal.ofReal ((if y = x then Real.exp ε else 1) / (Real.exp ε + ↑k - 1))) ⋯
```

### `DPTheory.rrFinEstimator` (`def`, L275)

```lean
def DPTheory.rrFinEstimator :
(k : ℕ) → ℝ → Fin k → Fin k → ℝ
:=
fun k ε z y => (((Real.exp ε + ↑k - 1) * if y = z then 1 else 0) - 1) / (Real.exp ε - 1)
```

### `DPTheory.expPartition` (`def`, L405)

```lean
def DPTheory.expPartition :
{α : Type u_1} → {Ω : Type u_2} → [Fintype Ω] → ℝ → (α → Ω → ℝ) → α → ℝ
:=
fun {α} {Ω} [Fintype Ω] c u x => ∑ ω, Real.exp (c * u x ω)
```

### `DPTheory.boltzmannPMF` (`def`, L412)

```lean
def DPTheory.boltzmannPMF :
{α : Type u_1} → {Ω : Type u_2} → [Fintype Ω] → [Nonempty Ω] → ℝ → (α → Ω → ℝ) → α → PMF Ω
:=
fun {α} {Ω} [Fintype Ω] [Nonempty Ω] c u x =>
  PMF.ofFintype (fun ω => ENNReal.ofReal (Real.exp (c * u x ω) / DPTheory.expPartition c u x)) ⋯
```

### `DPTheory.expMechPMF` (`def`, L428)

```lean
def DPTheory.expMechPMF :
{α : Type u_1} → {Ω : Type u_2} → [Fintype Ω] → [Nonempty Ω] → (α → Ω → ℝ) → ℝ → ℝ → α → PMF Ω
:=
fun {α} {Ω} [Fintype Ω] [Nonempty Ω] u Δ ε x => DPTheory.boltzmannPMF (ε / (2 * Δ)) u x
```

### `DPTheory.expMechMonotonePMF` (`def`, L433)

```lean
def DPTheory.expMechMonotonePMF :
{α : Type u_1} → {Ω : Type u_2} → [Fintype Ω] → [Nonempty Ω] → (α → Ω → ℝ) → ℝ → ℝ → α → PMF Ω
:=
fun {α} {Ω} [Fintype Ω] [Nonempty Ω] u Δ ε x => DPTheory.boltzmannPMF (ε / Δ) u x
```

### `DPTheory.optScore` (`def`, L540)

```lean
def DPTheory.optScore :
{α : Type u_1} → {Ω : Type u_2} → [Fintype Ω] → [Nonempty Ω] → (α → Ω → ℝ) → α → ℝ
:=
fun {α} {Ω} [Fintype Ω] [Nonempty Ω] u x => Finset.univ.sup' ⋯ (u x)
```

### `DPTheory.weightedPMF` (`def`, L629)

```lean
def DPTheory.weightedPMF :
{Ω : Type u_2} → [inst : Fintype Ω] → (w : Ω → ℝ) → (∀ (ω : Ω), 0 ≤ w ω) → 0 < ∑ ω, w ω → PMF Ω
:=
fun {Ω} [Fintype Ω] w hw hZ => PMF.ofFintype (fun ω => ENNReal.ofReal (w ω / ∑ ω', w ω')) ⋯
```

### `DPTheory.discLapWeight` (`def`, L695)

```lean
def DPTheory.discLapWeight :
ℝ → ℤ → ℝ
:=
fun α k => (1 - Real.exp (-α)) / (1 + Real.exp (-α)) * Real.exp (-α * |↑k|)
```

### `DPTheory.discLapPMF` (`def`, L758)

```lean
def DPTheory.discLapPMF :
(α : ℝ) → 0 < α → PMF ℤ
:=
fun α hα => ⟨fun k => ENNReal.ofReal (DPTheory.discLapWeight α k), ⋯⟩
```

### `DPTheory.discLapMech` (`def`, L765)

```lean
def DPTheory.discLapMech :
{α : Type u_1} → (α → ℤ) → (Δ : ℕ) → 0 < Δ → (ε : ℝ) → 0 < ε → α → PMF ℤ
:=
fun {α} q Δ hΔ ε hε x => PMF.map (fun z => q x + z) (DPTheory.discLapPMF (ε / ↑Δ) ⋯)
```

### `DPTheory.gaussianMech` (`def`, L1199)

```lean
def DPTheory.gaussianMech :
{α : Type u_1} → (α → ℝ) → NNReal → α → MeasureTheory.Measure ℝ
:=
fun {α} q v x => ProbabilityTheory.gaussianReal (q x) v
```

### Headline Theorems (20)

### `DPTheory.rrBoolPMF_pureDP` (`theorem`, L137)

```lean
theorem DPTheory.rrBoolPMF_pureDP :
∀ {Adj : Bool → Bool → Prop} {ε : ℝ},
  0 ≤ ε → DPTheory.PureDP (fun x => (DPTheory.rrBoolPMF ε x).toMeasure) Adj ε
```

### `DPTheory.rrBoolPMF_tight` (`theorem`, L150)

```lean
theorem DPTheory.rrBoolPMF_tight :
∀ {Adj : Bool → Bool → Prop},
  Adj true false →
    ∀ {ε ε' : ℝ}, ε' < ε → ¬DPTheory.PureDP (fun x => (DPTheory.rrBoolPMF ε x).toMeasure) Adj ε'
```

### `DPTheory.rrBoolEstimator_variance` (`theorem`, L189)

```lean
theorem DPTheory.rrBoolEstimator_variance :
∀ {ε : ℝ},
  0 < ε →
    ∀ (x : Bool),
      ∫ (y : Bool),
          (DPTheory.rrBoolEstimator ε y - DPTheory.signBool x) ^
            2 ∂(DPTheory.rrBoolPMF ε x).toMeasure =
        4 * Real.exp ε / (Real.exp ε - 1) ^ 2
```

### `DPTheory.rrFinPMF_pureDP` (`theorem`, L245)

```lean
theorem DPTheory.rrFinPMF_pureDP :
∀ {k : ℕ} [inst : NeZero k] {Adj : Fin k → Fin k → Prop} {ε : ℝ},
  0 ≤ ε → DPTheory.PureDP (fun x => (DPTheory.rrFinPMF ε x).toMeasure) Adj ε
```

### `DPTheory.rrFinPMF_tight` (`theorem`, L258)

```lean
theorem DPTheory.rrFinPMF_tight :
∀ {k : ℕ} [inst : NeZero k] {Adj : Fin k → Fin k → Prop} {x y : Fin k},
  Adj x y →
    x ≠ y →
      ∀ {ε ε' : ℝ}, ε' < ε → ¬DPTheory.PureDP (fun a => (DPTheory.rrFinPMF ε a).toMeasure) Adj ε'
```

### `DPTheory.rrFinEstimator_expectation` (`theorem`, L279)

```lean
theorem DPTheory.rrFinEstimator_expectation :
∀ {k : ℕ} [inst : NeZero k] {ε : ℝ},
  0 < ε →
    ∀ (x z : Fin k),
      ∫ (y : Fin k), DPTheory.rrFinEstimator k ε z y ∂(DPTheory.rrFinPMF ε x).toMeasure =
        if x = z then 1 else 0
```

### `DPTheory.rrFinEstimator_variance` (`theorem`, L338)

```lean
theorem DPTheory.rrFinEstimator_variance :
∀ {k : ℕ} [inst : NeZero k] {ε : ℝ},
  0 < ε →
    ∀ (x z : Fin k),
      ∫ (y : Fin k),
          (DPTheory.rrFinEstimator k ε z y - if x = z then 1 else 0) ^
            2 ∂(DPTheory.rrFinPMF ε x).toMeasure =
        (if x = z then (↑k - 1) * Real.exp ε else Real.exp ε + ↑k - 2) / (Real.exp ε - 1) ^ 2
```

### `DPTheory.boltzmannPMF_apply` (`theorem`, L424)

```lean
theorem DPTheory.boltzmannPMF_apply :
∀ {α : Type u_1} {Ω : Type u_2} [inst : Fintype Ω] [inst_1 : Nonempty Ω] (c : ℝ) (u : α → Ω → ℝ)
  (x : α) (ω : Ω),
  (DPTheory.boltzmannPMF c u x) ω =
    ENNReal.ofReal (Real.exp (c * u x ω) / DPTheory.expPartition c u x)
```

### `DPTheory.expMechPMF_pureDP` (`theorem`, L437)

```lean
theorem DPTheory.expMechPMF_pureDP :
∀ {α : Type u_1} {Ω : Type u_2} [inst : Fintype Ω] [inst_1 : Nonempty Ω]
  [inst_2 : MeasurableSpace Ω] [MeasurableSingletonClass Ω] {Adj : α → α → Prop} {u : α → Ω → ℝ}
  {Δ ε : ℝ},
  0 < Δ →
    0 ≤ ε →
      (∀ (x y : α), Adj x y → ∀ (ω : Ω), |u x ω - u y ω| ≤ Δ) →
        DPTheory.PureDP (fun x => (DPTheory.expMechPMF u Δ ε x).toMeasure) Adj ε
```

### `DPTheory.expMechMonotonePMF_pureDP` (`theorem`, L489)

```lean
theorem DPTheory.expMechMonotonePMF_pureDP :
∀ {α : Type u_1} {Ω : Type u_2} [inst : Fintype Ω] [inst_1 : Nonempty Ω]
  [inst_2 : MeasurableSpace Ω] [MeasurableSingletonClass Ω] {Adj : α → α → Prop} {u : α → Ω → ℝ}
  {Δ ε : ℝ},
  0 < Δ →
    0 ≤ ε →
      (∀ (x y : α),
          Adj x y →
            (∀ (ω : Ω), u y ω ≤ u x ω ∧ u x ω ≤ u y ω + Δ) ∨
              ∀ (ω : Ω), u x ω ≤ u y ω ∧ u y ω ≤ u x ω + Δ) →
        DPTheory.PureDP (fun x => (DPTheory.expMechMonotonePMF u Δ ε x).toMeasure) Adj ε
```

### `DPTheory.expMechPMF_utility_tail` (`theorem`, L544)

```lean
theorem DPTheory.expMechPMF_utility_tail :
∀ {α : Type u_1} {Ω : Type u_2} [inst : Fintype Ω] [inst_1 : Nonempty Ω]
  [inst_2 : MeasurableSpace Ω] [MeasurableSingletonClass Ω] (u : α → Ω → ℝ) {Δ ε : ℝ},
  0 < Δ →
    0 ≤ ε →
      ∀ (x : α) (t : ℝ),
        (DPTheory.expMechPMF u Δ ε x).toMeasure {ω | u x ω ≤ DPTheory.optScore u x - t} ≤
          ENNReal.ofReal (↑(Fintype.card Ω) * Real.exp (-(ε * t / (2 * Δ))))
```

### `DPTheory.approxDP_pmf_of_good_set` (`theorem`, L593)

```lean
theorem DPTheory.approxDP_pmf_of_good_set :
∀ {α : Type u_1} {β : Type u_3} [inst : MeasurableSpace β] [MeasurableSingletonClass β]
  {M : α → PMF β} {Adj : α → α → Prop} {ε δ : ℝ},
  (∀ (x y : α),
      Adj x y →
        ∃ S,
          MeasurableSet S ∧
            (∀ b ∈ S, (M x) b ≤ ENNReal.ofReal (Real.exp ε) * (M y) b) ∧
              (M x).toMeasure Sᶜ ≤ ENNReal.ofReal δ) →
    DPTheory.ApproxDP (fun x => (M x).toMeasure) Adj ε δ
```

### `DPTheory.weightedPMF_apply` (`theorem`, L639)

```lean
theorem DPTheory.weightedPMF_apply :
∀ {Ω : Type u_2} [inst : Fintype Ω] (w : Ω → ℝ) (hw : ∀ (ω : Ω), 0 ≤ w ω) (hZ : 0 < ∑ ω, w ω)
  (ω : Ω), (DPTheory.weightedPMF w hw hZ) ω = ENNReal.ofReal (w ω / ∑ ω', w ω')
```

### `DPTheory.weightedPMF_approxDP` (`theorem`, L643)

```lean
theorem DPTheory.weightedPMF_approxDP :
∀ {α : Type u_1} {Ω : Type u_2} [inst : Fintype Ω] [inst_1 : DecidableEq Ω]
  [inst_2 : MeasurableSpace Ω] [MeasurableSingletonClass Ω] {Adj : α → α → Prop} (w : α → Ω → ℝ)
  (hw : ∀ (x : α) (ω : Ω), 0 ≤ w x ω) (hZ : ∀ (x : α), 0 < ∑ ω, w x ω) {ε δ : ℝ},
  (∀ (x y : α),
      Adj x y →
        ∃ S,
          (∀ ω ∈ S, w x ω / ∑ ω', w x ω' ≤ Real.exp ε * (w y ω / ∑ ω', w y ω')) ∧
            (∑ ω ∈ Sᶜ, w x ω) / ∑ ω', w x ω' ≤ δ) →
    DPTheory.ApproxDP (fun x => (DPTheory.weightedPMF (w x) ⋯ ⋯).toMeasure) Adj ε δ
```

### `DPTheory.discLapMech_pureDP` (`theorem`, L783)

```lean
theorem DPTheory.discLapMech_pureDP :
∀ {α : Type u_1} {Adj : α → α → Prop} {q : α → ℤ} {Δ : ℕ} (hΔ : 0 < Δ) {ε : ℝ} (hε : 0 < ε),
  (∀ (x y : α), Adj x y → |q x - q y| ≤ ↑Δ) →
    DPTheory.PureDP (fun x => (DPTheory.discLapMech q Δ hΔ ε hε x).toMeasure) Adj ε
```

### `DPTheory.gaussianReal_rnDeriv_gaussianReal` (`theorem`, L1225)

```lean
theorem DPTheory.gaussianReal_rnDeriv_gaussianReal :
∀ (μ₁ μ₂ : ℝ) {v : NNReal},
  v ≠ 0 →
    (ProbabilityTheory.gaussianReal μ₁ v).rnDeriv
        (ProbabilityTheory.gaussianReal μ₂ v) =ᵐ[ProbabilityTheory.gaussianReal μ₂ v]
      fun x => ProbabilityTheory.gaussianPDF μ₁ v x / ProbabilityTheory.gaussianPDF μ₂ v x
```

### `DPTheory.renyiDiv_gaussianReal` (`theorem`, L1243)

```lean
theorem DPTheory.renyiDiv_gaussianReal :
∀ {r : ℝ},
  1 < r →
    ∀ (μ₁ μ₂ : ℝ) {v : NNReal},
      v ≠ 0 →
        DPTheory.renyiDiv r (ProbabilityTheory.gaussianReal μ₁ v)
            (ProbabilityTheory.gaussianReal μ₂ v) =
          ENNReal.ofReal (r * (μ₁ - μ₂) ^ 2 / (2 * ↑v))
```

### `DPTheory.gaussianMech_zcdp` (`theorem`, L1308)

```lean
theorem DPTheory.gaussianMech_zcdp :
∀ {α : Type u_1} {Adj : α → α → Prop} {q : α → ℝ} {Δ ρ : ℝ},
  0 ≤ Δ →
    0 < ρ →
      (∀ (x y : α), Adj x y → |q x - q y| ≤ Δ) →
        ∀ {v : NNReal},
          v ≠ 0 → Δ ^ 2 / (2 * ρ) ≤ ↑v → DPTheory.ZCDP (DPTheory.gaussianMech q v) Adj ρ
```

### `DPTheory.gaussianMech_zcdp_exact` (`theorem`, L1332)

```lean
theorem DPTheory.gaussianMech_zcdp_exact :
∀ {α : Type u_1} {Adj : α → α → Prop} {q : α → ℝ} {Δ ρ : ℝ} (hΔ : 0 < Δ) (hρ : 0 < ρ),
  (∀ (x y : α), Adj x y → |q x - q y| ≤ Δ) →
    DPTheory.ZCDP (DPTheory.gaussianMech q (Nonneg.mk (Δ ^ 2 / (2 * ρ)) ⋯)) Adj ρ
```

### `DPTheory.gaussianMech_zcdp_tight` (`theorem`, L1344)

```lean
theorem DPTheory.gaussianMech_zcdp_tight :
∀ {α : Type u_1} {Adj : α → α → Prop} {q : α → ℝ} {v : NNReal},
  v ≠ 0 →
    ∀ {ρ : ℝ},
      DPTheory.ZCDP (DPTheory.gaussianMech q v) Adj ρ →
        0 ≤ ρ → ∀ {x y : α}, Adj x y → (q x - q y) ^ 2 / (2 * ↑v) ≤ ρ
```

### Built-in Negative Controls (5)

### `DPTheory.deterministic_not_approxDP` (`theorem`, L57)

```lean
theorem DPTheory.deterministic_not_approxDP :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] [MeasurableSingletonClass β] {f : α → β}
  {Adj : α → α → Prop} {x y : α},
  Adj x y →
    f x ≠ f y →
      ∀ (ε : ℝ) {δ : ℝ},
        δ < 1 → ¬DPTheory.ApproxDP (fun a => MeasureTheory.Measure.dirac (f a)) Adj ε δ
```

### `DPTheory.deterministic_not_pureDP` (`theorem`, L74)

```lean
theorem DPTheory.deterministic_not_pureDP :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] [MeasurableSingletonClass β] {f : α → β}
  {Adj : α → α → Prop} {x y : α},
  Adj x y →
    f x ≠ f y → ∀ (ε : ℝ), ¬DPTheory.PureDP (fun a => MeasureTheory.Measure.dirac (f a)) Adj ε
```

### `DPTheory.deterministic_not_rdp` (`theorem`, L82)

```lean
theorem DPTheory.deterministic_not_rdp :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] [MeasurableSingletonClass β] {f : α → β}
  {Adj : α → α → Prop} {x y : α},
  Adj x y →
    f x ≠ f y → ∀ (r γ : ℝ), ¬DPTheory.RDP (fun a => MeasureTheory.Measure.dirac (f a)) Adj r γ
```

### `DPTheory.deterministic_not_zcdp` (`theorem`, L99)

```lean
theorem DPTheory.deterministic_not_zcdp :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] [MeasurableSingletonClass β] {f : α → β}
  {Adj : α → α → Prop} {x y : α},
  Adj x y → f x ≠ f y → ∀ (ρ : ℝ), ¬DPTheory.ZCDP (fun a => MeasureTheory.Measure.dirac (f a)) Adj ρ
```

### `DPTheory.bool_id_not_rdp` (`theorem`, L107)

```lean
theorem DPTheory.bool_id_not_rdp :
∀ (r γ : ℝ), ¬DPTheory.RDP (fun x => MeasureTheory.Measure.dirac x) (fun x x_1 => True) r γ
```

## Module `DPTheory.Information` (`DPTheory/Information.lean`)

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Information.lean` |
| Module | `DPTheory.Information` |
| SHA-256 | `7557d8c42b6f7144300a3123247299f711eab021b7f15b5a400991bcc7c9b700` |
| Line Count | 1,816 |
| Total Local Kernel Declarations | 107 |
| User-Visible Declarations | 77 (71 public, 6 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 0 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 2 / 2 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 0 |
| Negative-Control / Anti-Gaming Theorems | 0 |
| Witness / Neg-Control Gate | **FLAG: MISSING BOTH** |

### Key Definitions & Transitive Headline Dependencies (10)

### `DPTheory.tvProb` (`def`, L236)

```lean
def DPTheory.tvProb :
{β : Type u_1} → [inst : MeasurableSpace β] → MeasureTheory.Measure β → MeasureTheory.Measure β → ℝ
:=
fun {β} [MeasurableSpace β] μ ν => MeasureTheory.tvDist μ ν / 2
```

### `DPTheory.chiSqDiv` (`def`, L829)

```lean
def DPTheory.chiSqDiv :
{β : Type u_1} →
  [inst : MeasurableSpace β] → MeasureTheory.Measure β → MeasureTheory.Measure β → ENNReal
:=
fun {β} [MeasurableSpace β] μ ν =>
  if μ.AbsolutelyContinuous ν then ∫⁻ (x : β), ENNReal.ofReal (((μ.rnDeriv ν x).toReal - 1) ^ 2) ∂ν
  else ⊤
```

### `DPTheory.klDivFin` (`def`, L1208)

```lean
def DPTheory.klDivFin :
{Ω : Type u_1} → [Fintype Ω] → (Ω → ℝ) → (Ω → ℝ) → ℝ
:=
fun {Ω} [Fintype Ω] p q => ∑ ω, p ω * Real.log (p ω / q ω)
```

### `DPTheory.chiSqFin` (`def`, L1218)

```lean
def DPTheory.chiSqFin :
{Ω : Type u_1} → [Fintype Ω] → (Ω → ℝ) → (Ω → ℝ) → ℝ
:=
fun {Ω} [Fintype Ω] p q => ∑ ω, (p ω - q ω) ^ 2 / q ω
```

### `DPTheory.hellingerSqFin` (`def`, L1227)

```lean
def DPTheory.hellingerSqFin :
{Ω : Type u_1} → [Fintype Ω] → (Ω → ℝ) → (Ω → ℝ) → ℝ
:=
fun {Ω} [Fintype Ω] p q => 1 / 2 * ∑ ω, (√(p ω) - √(q ω)) ^ 2
```

### `DPTheory.tvFin` (`def`, L1231)

```lean
def DPTheory.tvFin :
{Ω : Type u_1} → [Fintype Ω] → (Ω → ℝ) → (Ω → ℝ) → ℝ
:=
fun {Ω} [Fintype Ω] p q => 1 / 2 * ∑ ω, |p ω - q ω|
```

### `DPTheory.klDivPMF` (`def`, L1555)

```lean
def DPTheory.klDivPMF :
{Ω : Type u_1} → [Fintype Ω] → PMF Ω → PMF Ω → ENNReal
:=
fun {Ω} [Fintype Ω] p q =>
  if ∀ (ω : Ω), q ω = 0 → p ω = 0 then
    ENNReal.ofReal (DPTheory.klDivFin (fun ω => (p ω).toReal) fun ω => (q ω).toReal)
  else ⊤
```

### `DPTheory.chiSqPMF` (`def`, L1563)

```lean
def DPTheory.chiSqPMF :
{Ω : Type u_1} → [Fintype Ω] → PMF Ω → PMF Ω → ENNReal
:=
fun {Ω} [Fintype Ω] p q =>
  if ∀ (ω : Ω), q ω = 0 → p ω = 0 then
    ENNReal.ofReal (DPTheory.chiSqFin (fun ω => (p ω).toReal) fun ω => (q ω).toReal)
  else ⊤
```

### `DPTheory.tvPMF` (`def`, L1570)

```lean
def DPTheory.tvPMF :
{Ω : Type u_1} → [Fintype Ω] → PMF Ω → PMF Ω → ℝ
:=
fun {Ω} [Fintype Ω] p q => DPTheory.tvFin (fun ω => (p ω).toReal) fun ω => (q ω).toReal
```

### `DPTheory.hellingerSqPMF` (`def`, L1574)

```lean
def DPTheory.hellingerSqPMF :
{Ω : Type u_1} → [Fintype Ω] → PMF Ω → PMF Ω → ℝ
:=
fun {Ω} [Fintype Ω] p q => DPTheory.hellingerSqFin (fun ω => (p ω).toReal) fun ω => (q ω).toReal
```

### Headline Theorems (20)

### `DPTheory.packing_lower_bound_pureDP` (`theorem`, L70)

```lean
theorem DPTheory.packing_lower_bound_pureDP :
∀ {α : Type u_1} {β : Type u_2} {ι : Type u_3} [inst : MeasurableSpace β] [inst_1 : Fintype ι]
  {M : α → MeasureTheory.Measure β} {Adj : α → α → Prop} {ε β_err : ℝ},
  DPTheory.PureDP M Adj ε →
    ∀ (x₀ : α) [MeasureTheory.IsProbabilityMeasure (M x₀)] (k : ℕ) (x : ι → α),
      (∀ (i : ι), DPTheory.AdjChain Adj k (x i) x₀) →
        ∀ (E : ι → Set β),
          (∀ (i : ι), MeasurableSet (E i)) →
            (Pairwise fun i j => Disjoint (E i) (E j)) →
              (∀ (i : ι), ENNReal.ofReal (1 - β_err) ≤ (M (x i)) (E i)) →
                ↑(Fintype.card ι) * (1 - β_err) ≤ Real.exp (↑k * ε)
```

### `DPTheory.packing_lower_bound_pureDP_hamming` (`theorem`, L107)

```lean
theorem DPTheory.packing_lower_bound_pureDP_hamming :
∀ {β : Type u_2} {ι : Type u_3} [inst : MeasurableSpace β] [inst_1 : Fintype ι] {n : ℕ}
  {X : Type u_4} [inst_2 : DecidableEq X] {M : (Fin n → X) → MeasureTheory.Measure β} {ε β_err : ℝ},
  DPTheory.PureDP M DPTheory.HammingAdj ε →
    ∀ (x₀ : Fin n → X) [MeasureTheory.IsProbabilityMeasure (M x₀)] (k : ℕ) (x : ι → Fin n → X),
      (∀ (i : ι), DPTheory.HammingDist (x i) x₀ ≤ k) →
        ∀ (E : ι → Set β),
          (∀ (i : ι), MeasurableSet (E i)) →
            (Pairwise fun i j => Disjoint (E i) (E j)) →
              (∀ (i : ι), ENNReal.ofReal (1 - β_err) ≤ (M (x i)) (E i)) →
                ↑(Fintype.card ι) * (1 - β_err) ≤ Real.exp (↑k * ε)
```

### `DPTheory.packing_lower_bound_approxDP` (`theorem`, L122)

```lean
theorem DPTheory.packing_lower_bound_approxDP :
∀ {α : Type u_1} {β : Type u_2} {ι : Type u_3} [inst : MeasurableSpace β] [inst_1 : Fintype ι]
  {M : α → MeasureTheory.Measure β} {Adj : α → α → Prop} {ε δ β_err : ℝ},
  DPTheory.ApproxDP M Adj ε δ →
    0 ≤ δ →
      ∀ (x₀ : α) [MeasureTheory.IsProbabilityMeasure (M x₀)] (k : ℕ) (x : ι → α),
        (∀ (i : ι), DPTheory.AdjChain Adj k (x i) x₀) →
          ∀ (E : ι → Set β),
            (∀ (i : ι), MeasurableSet (E i)) →
              (Pairwise fun i j => Disjoint (E i) (E j)) →
                (∀ (i : ι), ENNReal.ofReal (1 - β_err) ≤ (M (x i)) (E i)) →
                  ↑(Fintype.card ι) * (1 - β_err - (∑ j ∈ Finset.range k, Real.exp (↑j * ε)) * δ) ≤
                    Real.exp (↑k * ε)
```

### `DPTheory.packing_lower_bound_approxDP_hamming` (`theorem`, L175)

```lean
theorem DPTheory.packing_lower_bound_approxDP_hamming :
∀ {β : Type u_2} {ι : Type u_3} [inst : MeasurableSpace β] [inst_1 : Fintype ι] {n : ℕ}
  {X : Type u_4} [inst_2 : DecidableEq X] {M : (Fin n → X) → MeasureTheory.Measure β}
  {ε δ β_err : ℝ},
  DPTheory.ApproxDP M DPTheory.HammingAdj ε δ →
    0 ≤ δ →
      ∀ (x₀ : Fin n → X) [MeasureTheory.IsProbabilityMeasure (M x₀)] (k : ℕ) (x : ι → Fin n → X),
        (∀ (i : ι), DPTheory.HammingDist (x i) x₀ ≤ k) →
          ∀ (E : ι → Set β),
            (∀ (i : ι), MeasurableSet (E i)) →
              (Pairwise fun i j => Disjoint (E i) (E j)) →
                (∀ (i : ι), ENNReal.ofReal (1 - β_err) ≤ (M (x i)) (E i)) →
                  ↑(Fintype.card ι) * (1 - β_err - (∑ j ∈ Finset.range k, Real.exp (↑j * ε)) * δ) ≤
                    Real.exp (↑k * ε)
```

### `DPTheory.PureDP.event_lower_bound` (`theorem`, L191)

```lean
theorem DPTheory.PureDP.event_lower_bound :
∀ {β : Type u_2} [inst : MeasurableSpace β] {n : ℕ} {X : Type u_4} [inst_1 : DecidableEq X]
  {M : (Fin n → X) → MeasureTheory.Measure β} {ε : ℝ},
  DPTheory.PureDP M DPTheory.HammingAdj ε →
    ∀ (x x₀ : Fin n → X) {s : Set β},
      MeasurableSet s → (M x) s ≤ ENNReal.ofReal (Real.exp (↑n * ε)) * (M x₀) s
```

### `DPTheory.PureDP.event_lower_bound_avg` (`theorem`, L200)

```lean
theorem DPTheory.PureDP.event_lower_bound_avg :
∀ {β : Type u_2} [inst : MeasurableSpace β] {n : ℕ} {X : Type u_4} [inst_1 : DecidableEq X]
  [inst_2 : MeasurableSpace (Fin n → X)] {M : (Fin n → X) → MeasureTheory.Measure β} {ε : ℝ},
  DPTheory.PureDP M DPTheory.HammingAdj ε →
    ∀ (ρ : MeasureTheory.Measure (Fin n → X)) [MeasureTheory.IsProbabilityMeasure ρ]
      (x₀ : Fin n → X) {s : Set β},
      MeasurableSet s →
        ∫⁻ (x : Fin n → X), (M x) s ∂ρ ≤ ENNReal.ofReal (Real.exp (↑n * ε)) * (M x₀) s
```

### `DPTheory.ApproxDP.event_lower_bound` (`theorem`, L209)

```lean
theorem DPTheory.ApproxDP.event_lower_bound :
∀ {β : Type u_2} [inst : MeasurableSpace β] {n : ℕ} {X : Type u_4} [inst_1 : DecidableEq X]
  {M : (Fin n → X) → MeasureTheory.Measure β} {ε δ : ℝ},
  DPTheory.ApproxDP M DPTheory.HammingAdj ε δ →
    0 ≤ δ →
      ∀ (x x₀ : Fin n → X) {s : Set β},
        MeasurableSet s →
          (M x) s ≤
            ENNReal.ofReal (Real.exp (↑n * ε)) * (M x₀) s +
              ENNReal.ofReal ((∑ j ∈ Finset.range n, Real.exp (↑j * ε)) * δ)
```

### `DPTheory.ApproxDP.event_lower_bound_avg` (`theorem`, L218)

```lean
theorem DPTheory.ApproxDP.event_lower_bound_avg :
∀ {β : Type u_2} [inst : MeasurableSpace β] {n : ℕ} {X : Type u_4} [inst_1 : DecidableEq X]
  [inst_2 : MeasurableSpace (Fin n → X)] {M : (Fin n → X) → MeasureTheory.Measure β} {ε δ : ℝ},
  DPTheory.ApproxDP M DPTheory.HammingAdj ε δ →
    0 ≤ δ →
      ∀ (ρ : MeasureTheory.Measure (Fin n → X)) [MeasureTheory.IsProbabilityMeasure ρ]
        (x₀ : Fin n → X) {s : Set β},
        MeasurableSet s →
          ∫⁻ (x : Fin n → X), (M x) s ∂ρ ≤
            ENNReal.ofReal (Real.exp (↑n * ε)) * (M x₀) s +
              ENNReal.ofReal ((∑ j ∈ Finset.range n, Real.exp (↑j * ε)) * δ)
```

### `DPTheory.tvProb_eq_of_isHahnDecomposition` (`theorem`, L337)

```lean
theorem DPTheory.tvProb_eq_of_isHahnDecomposition :
∀ {β : Type u_1} [inst : MeasurableSpace β] (μ ν : MeasureTheory.Measure β)
  [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν] {s : Set β},
  MeasureTheory.IsHahnDecomposition μ ν s → DPTheory.tvProb μ ν = (ν s).toReal - (μ s).toReal
```

### `DPTheory.tvProb_map_le` (`theorem`, L356)

```lean
theorem DPTheory.tvProb_map_le :
∀ {β : Type u_1} [inst : MeasurableSpace β] {γ : Type u_2} [inst_1 : MeasurableSpace γ]
  (μ ν : MeasureTheory.Measure β) [MeasureTheory.IsProbabilityMeasure μ]
  [MeasureTheory.IsProbabilityMeasure ν] {f : β → γ},
  Measurable f →
    DPTheory.tvProb (MeasureTheory.Measure.map f μ) (MeasureTheory.Measure.map f ν) ≤
      DPTheory.tvProb μ ν
```

### `DPTheory.tvProb_prod_left` (`theorem`, L405)

```lean
theorem DPTheory.tvProb_prod_left :
∀ {β : Type u_1} [inst : MeasurableSpace β] {γ : Type u_2} [inst_1 : MeasurableSpace γ]
  (μ₁ ν₁ : MeasureTheory.Measure β) (ρ : MeasureTheory.Measure γ)
  [MeasureTheory.IsProbabilityMeasure μ₁] [MeasureTheory.IsProbabilityMeasure ν₁]
  [MeasureTheory.IsProbabilityMeasure ρ],
  DPTheory.tvProb (μ₁.prod ρ) (ν₁.prod ρ) = DPTheory.tvProb μ₁ ν₁
```

### `DPTheory.tvProb_prod_right` (`theorem`, L452)

```lean
theorem DPTheory.tvProb_prod_right :
∀ {β : Type u_1} [inst : MeasurableSpace β] {γ : Type u_2} [inst_1 : MeasurableSpace γ]
  (ρ : MeasureTheory.Measure β) (μ₂ ν₂ : MeasureTheory.Measure γ)
  [MeasureTheory.IsProbabilityMeasure ρ] [MeasureTheory.IsProbabilityMeasure μ₂]
  [MeasureTheory.IsProbabilityMeasure ν₂],
  DPTheory.tvProb (ρ.prod μ₂) (ρ.prod ν₂) = DPTheory.tvProb μ₂ ν₂
```

### `DPTheory.tvProb_prod_le_add` (`theorem`, L466)

```lean
theorem DPTheory.tvProb_prod_le_add :
∀ {β : Type u_1} [inst : MeasurableSpace β] {γ : Type u_2} [inst_1 : MeasurableSpace γ]
  (μ₁ ν₁ : MeasureTheory.Measure β) (μ₂ ν₂ : MeasureTheory.Measure γ)
  [MeasureTheory.IsProbabilityMeasure μ₁] [MeasureTheory.IsProbabilityMeasure ν₁]
  [MeasureTheory.IsProbabilityMeasure μ₂] [MeasureTheory.IsProbabilityMeasure ν₂],
  DPTheory.tvProb (μ₁.prod μ₂) (ν₁.prod ν₂) ≤ DPTheory.tvProb μ₁ ν₁ + DPTheory.tvProb μ₂ ν₂
```

### `DPTheory.tvProb_pi_le_sum` (`theorem`, L479)

```lean
theorem DPTheory.tvProb_pi_le_sum :
∀ {k : ℕ} {γ : Fin k → Type u_2} [inst : (j : Fin k) → MeasurableSpace (γ j)]
  (μ ν : (j : Fin k) → MeasureTheory.Measure (γ j))
  [∀ (j : Fin k), MeasureTheory.IsProbabilityMeasure (μ j)]
  [∀ (j : Fin k), MeasureTheory.IsProbabilityMeasure (ν j)],
  DPTheory.tvProb (MeasureTheory.Measure.pi μ) (MeasureTheory.Measure.pi ν) ≤
    ∑ j, DPTheory.tvProb (μ j) (ν j)
```

### `DPTheory.PureDP.exp_neg_le_rnDeriv` (`theorem`, L887)

```lean
theorem DPTheory.PureDP.exp_neg_le_rnDeriv :
∀ {β : Type u_1} [inst : MeasurableSpace β] {α : Type u_2} {M : α → MeasureTheory.Measure β}
  [∀ (x : α), MeasureTheory.IsProbabilityMeasure (M x)] {Adj : α → α → Prop} {ε : ℝ},
  DPTheory.PureDP M Adj ε →
    ∀ {x y : α},
      Adj x y → Adj y x → ∀ᵐ (z : β) ∂M y, ENNReal.ofReal (Real.exp (-ε)) ≤ (M x).rnDeriv (M y) z
```

### `DPTheory.klDiv_le_of_pureDP` (`theorem`, L905)

```lean
theorem DPTheory.klDiv_le_of_pureDP :
∀ {β : Type u_1} [inst : MeasurableSpace β] {α : Type u_2} {M : α → MeasureTheory.Measure β}
  [∀ (x : α), MeasureTheory.IsProbabilityMeasure (M x)] {Adj : α → α → Prop} {ε : ℝ},
  DPTheory.PureDP M Adj ε →
    ∀ {x y : α}, Adj x y → InformationTheory.klDiv (M x) (M y) ≤ ENNReal.ofReal ε
```

### `DPTheory.chiSqDiv_le_of_pureDP_symm` (`theorem`, L970)

```lean
theorem DPTheory.chiSqDiv_le_of_pureDP_symm :
∀ {β : Type u_1} [inst : MeasurableSpace β] {α : Type u_2} {M : α → MeasureTheory.Measure β}
  [∀ (x : α), MeasureTheory.IsProbabilityMeasure (M x)] {Adj : α → α → Prop} {ε : ℝ},
  DPTheory.PureDP M Adj ε →
    ∀ {x y : α},
      Adj x y →
        Adj y x →
          DPTheory.chiSqDiv (M x) (M y) ≤ ENNReal.ofReal (Real.exp (-ε) * (Real.exp ε - 1) ^ 2)
```

### `DPTheory.klDiv_le_of_pureDP_symm` (`theorem`, L1020)

```lean
theorem DPTheory.klDiv_le_of_pureDP_symm :
∀ {β : Type u_1} [inst : MeasurableSpace β] {α : Type u_2} {M : α → MeasureTheory.Measure β}
  [∀ (x : α), MeasureTheory.IsProbabilityMeasure (M x)] {Adj : α → α → Prop} {ε : ℝ},
  0 ≤ ε →
    DPTheory.PureDP M Adj ε →
      ∀ {x y : α},
        Adj x y →
          Adj y x →
            InformationTheory.klDiv (M x) (M y) ≤
              ENNReal.ofReal (ε * (Real.exp ε - 1) / (Real.exp ε + 1))
```

### `DPTheory.klDiv_le_half_sq_of_pureDP_symm` (`theorem`, L1173)

```lean
theorem DPTheory.klDiv_le_half_sq_of_pureDP_symm :
∀ {β : Type u_1} [inst : MeasurableSpace β] {α : Type u_2} {M : α → MeasureTheory.Measure β}
  [∀ (x : α), MeasureTheory.IsProbabilityMeasure (M x)] {Adj : α → α → Prop} {ε : ℝ},
  0 ≤ ε →
    DPTheory.PureDP M Adj ε →
      ∀ {x y : α},
        Adj x y → Adj y x → InformationTheory.klDiv (M x) (M y) ≤ ENNReal.ofReal (ε ^ 2 / 2)
```

### `DPTheory.klDiv_symm_le_of_pureDP` (`theorem`, L1185)

```lean
theorem DPTheory.klDiv_symm_le_of_pureDP :
∀ {β : Type u_1} [inst : MeasurableSpace β] {α : Type u_2} {M : α → MeasureTheory.Measure β}
  [∀ (x : α), MeasureTheory.IsProbabilityMeasure (M x)] {Adj : α → α → Prop} {ε : ℝ},
  0 ≤ ε →
    DPTheory.PureDP M Adj ε →
      ∀ {x y : α},
        Adj x y →
          Adj y x →
            InformationTheory.klDiv (M x) (M y) + InformationTheory.klDiv (M y) (M x) ≤
              ENNReal.ofReal (ε ^ 2)
```
