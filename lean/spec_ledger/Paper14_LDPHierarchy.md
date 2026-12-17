# Kernel SpecAudit Ledger: `Paper14_LDPHierarchy.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/Paper14_LDPHierarchy.lean` |
| Module | `DPTheory.Papers.Paper14_LDPHierarchy` |
| SHA-256 | `fc7033b165798ec1c744294cc001bce0420597ed36a7302125fa1335f089d765` |
| Line Count | 9,811 |
| Total Local Kernel Declarations | 621 |
| User-Visible Declarations | 201 (193 public, 8 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 1 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 50 / 50 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 3 |
| Negative-Control / Anti-Gaming Theorems | 3 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (52)

### `DPTheory.Paper14.bregmanDiv` (`def`, L257)

```lean
def DPTheory.Paper14.bregmanDiv :
ℝ → ℝ → ℝ
:=
fun u v => u * Real.log (u / v) - u + v
```

### `DPTheory.Paper14.pm1` (`def`, L861)

```lean
def DPTheory.Paper14.pm1 :
Bool → ℝ
:=
fun b => if b = true then 1 else -1
```

### `DPTheory.Paper14.StaircaseSample` (`abbrev`, L879)

```lean
abbrev DPTheory.Paper14.StaircaseSample :
ℕ → Type
:=
fun d => (Fin d → Bool) × Bool
```

### `DPTheory.Paper14.unifSampleProb` (`def`, L882)

```lean
def DPTheory.Paper14.unifSampleProb :
ℕ → ℝ
:=
fun d => 1 / 2 ^ (d + 1)
```

### `DPTheory.Paper14.unifExp` (`def`, L894)

```lean
def DPTheory.Paper14.unifExp :
{d : ℕ} → (DPTheory.Paper14.StaircaseSample d → ℝ) → ℝ
:=
fun {d} g => ∑ xy, DPTheory.Paper14.unifSampleProb d * g xy
```

### `DPTheory.Paper14.unifXExp` (`def`, L898)

```lean
def DPTheory.Paper14.unifXExp :
{d : ℕ} → ((Fin d → Bool) → ℝ) → ℝ
:=
fun {d} g => 1 / 2 ^ d * ∑ x, g x
```

### `DPTheory.Paper14.walshX` (`def`, L902)

```lean
def DPTheory.Paper14.walshX :
{d : ℕ} → Finset (Fin d) → (Fin d → Bool) → ℝ
:=
fun {d} S x => ∏ a ∈ S, DPTheory.Paper14.pm1 (x a)
```

### `DPTheory.Paper14.yWalsh` (`def`, L906)

```lean
def DPTheory.Paper14.yWalsh :
{d : ℕ} → Finset (Fin d) → DPTheory.Paper14.StaircaseSample d → ℝ
:=
fun {d} S xy => DPTheory.Paper14.pm1 xy.2 * DPTheory.Paper14.walshX S xy.1
```

### `DPTheory.Paper14.yFourier` (`def`, L1024)

```lean
def DPTheory.Paper14.yFourier :
{d : ℕ} → (DPTheory.Paper14.StaircaseSample d → ℝ) → Finset (Fin d) → ℝ
:=
fun {d} g S => DPTheory.Paper14.unifExp fun xy => g xy * DPTheory.Paper14.yWalsh S xy
```

### `DPTheory.Paper14.prefixSet` (`def`, L1109)

```lean
def DPTheory.Paper14.prefixSet :
{d L : ℕ} → (Fin L ↪ Fin d) → ℕ → Finset (Fin d)
:=
fun {d L} j m => Finset.image ⇑j {a | ↑a < m}
```

### `DPTheory.Paper14.staircaseFn` (`def`, L1113)

```lean
def DPTheory.Paper14.staircaseFn :
{d L : ℕ} → (Fin L ↪ Fin d) → (Fin d → Bool) → ℝ
:=
fun {d L} j x =>
  1 / (2 * ↑L) * ∑ s, DPTheory.Paper14.walshX (DPTheory.Paper14.prefixSet j (↑s + 1)) x
```

### `DPTheory.Paper14.excessSqRisk` (`def`, L1118)

```lean
def DPTheory.Paper14.excessSqRisk :
{d L : ℕ} → ((Fin d → Bool) → ℝ) → (Fin L ↪ Fin d) → ℝ
:=
fun {d L} h j => DPTheory.Paper14.unifXExp fun x => (h x - DPTheory.Paper14.staircaseFn j x) ^ 2
```

### `DPTheory.Paper14.truncDensityRatio` (`def`, L1122)

```lean
def DPTheory.Paper14.truncDensityRatio :
{d L : ℕ} → (Fin L ↪ Fin d) → ℕ → DPTheory.Paper14.StaircaseSample d → ℝ
:=
fun {d L} j m xy =>
  1 +
    1 / (2 * ↑L) *
      ∑ s with ↑s < m, DPTheory.Paper14.yWalsh (DPTheory.Paper14.prefixSet j (↑s + 1)) xy
```

### `DPTheory.Paper14.truncProb` (`def`, L1130)

```lean
def DPTheory.Paper14.truncProb :
{d L : ℕ} → (Fin L ↪ Fin d) → ℕ → DPTheory.Paper14.StaircaseSample d → ℝ
:=
fun {d L} j m xy => DPTheory.Paper14.unifSampleProb d * DPTheory.Paper14.truncDensityRatio j m xy
```

### `DPTheory.Paper14.ceilDiv` (`def`, L1340)

```lean
def DPTheory.Paper14.ceilDiv :
ℕ → ℕ → ℕ
:=
fun L k => (L + k - 1) / k
```

### `DPTheory.Paper14.progTrunc` (`def`, L1343)

```lean
def DPTheory.Paper14.progTrunc :
ℕ → ℕ → ℕ → ℕ
:=
fun L k t => t * (DPTheory.Paper14.ceilDiv L k - 1)
```

### `DPTheory.Paper14.extSet` (`def`, L1383)

```lean
def DPTheory.Paper14.extSet :
{d L m₀ : ℕ} → m₀ ≤ L → (Fin m₀ ↪ Fin d) → Finset (Fin L ↪ Fin d)
:=
fun {d L m₀} hm₀ pref => {j | ∀ (a : Fin m₀), j ⟨↑a, ⋯⟩ = pref a}
```

### `DPTheory.Paper14.suffixSet` (`def`, L1387)

```lean
def DPTheory.Paper14.suffixSet :
{d L : ℕ} → (Fin L ↪ Fin d) → ℕ → ℕ → Finset (Fin d)
:=
fun {d L} j m₀ ℓ => Finset.image ⇑j {a | m₀ ≤ ↑a ∧ ↑a ≤ ℓ}
```

### `DPTheory.Paper14.channelMix` (`def`, L2002)

```lean
def DPTheory.Paper14.channelMix :
{𝒳 : Type u_1} →
  {𝒵 : Type u_2} →
    [Fintype 𝒳] →
      [inst : MeasurableSpace 𝒵] → (𝒳 → ℝ) → (𝒳 → MeasureTheory.Measure 𝒵) → MeasureTheory.Measure 𝒵
:=
fun {𝒳} {𝒵} [Fintype 𝒳] [MeasurableSpace 𝒵] P Q => ∑ x, ENNReal.ofReal (P x) • Q x
```

### `DPTheory.Paper14.piKernel` (`def`, L3194)

```lean
def DPTheory.Paper14.piKernel :
{α : Type u_1} →
  {n : ℕ} →
    {β : Fin n → Type u_2} →
      [inst : MeasurableSpace α] →
        [inst_1 : (i : Fin n) → MeasurableSpace (β i)] →
          (K : (i : Fin n) → ProbabilityTheory.Kernel α (β i)) →
            [∀ (i : Fin n), ProbabilityTheory.IsMarkovKernel (K i)] →
              ProbabilityTheory.Kernel α ((i : Fin n) → β i)
:=
fun {α} {n} {β} [MeasurableSpace α] [(i : Fin n) → MeasurableSpace (β i)] K
    [∀ (i : Fin n), ProbabilityTheory.IsMarkovKernel (K i)] =>
  { toFun := fun a => MeasureTheory.Measure.pi fun i => (K i) a, measurable' := ⋯ }
```

### `DPTheory.Paper14.transcriptPrefix` (`def`, L3396)

```lean
def DPTheory.Paper14.transcriptPrefix :
{k : ℕ} → {β : Type u_1} → (t : ℕ) → t ≤ k → (Fin k → β) → Fin t → β
:=
fun {k} {β} t ht z s => z ⟨↑s, ⋯⟩
```

### `DPTheory.Paper14.BlackboardProtocol` (`structure`, L3442)

```lean
structure DPTheory.Paper14.BlackboardProtocol : ℕ →
  ℕ →
    Type u_1 →
      (ℛ : Type u_2) →
        (𝒵 : Type u_3) → [MeasurableSpace ℛ] → [MeasurableSpace 𝒵] → Type (max (max u_1 u_2) u_3) where
  .ρ : {n k : ℕ} →
  {𝒳 : Type u_1} →
    {ℛ : Type u_2} →
      {𝒵 : Type u_3} →
        [inst : MeasurableSpace ℛ] →
          [inst_1 : MeasurableSpace 𝒵] →
            DPTheory.Paper14.BlackboardProtocol n k 𝒳 ℛ 𝒵 → Fin n → MeasureTheory.Measure ℛ
  .hρ_prob : ∀ {n k : ℕ} {𝒳 : Type u_1} {ℛ : Type u_2} {𝒵 : Type u_3} [inst : MeasurableSpace ℛ]
  [inst_1 : MeasurableSpace 𝒵] (self : DPTheory.Paper14.BlackboardProtocol n k 𝒳 ℛ 𝒵) (i : Fin n),
  MeasureTheory.IsProbabilityMeasure (self.ρ i)
  .f : {n k : ℕ} →
  {𝒳 : Type u_1} →
    {ℛ : Type u_2} →
      {𝒵 : Type u_3} →
        [inst : MeasurableSpace ℛ] →
          [inst_1 : MeasurableSpace 𝒵] →
            DPTheory.Paper14.BlackboardProtocol n k 𝒳 ℛ 𝒵 →
              (t : Fin k) → Fin n → 𝒳 → ℛ → (Fin ↑t → Fin n → 𝒵) → 𝒵
  .hf_meas : ∀ {n k : ℕ} {𝒳 : Type u_1} {ℛ : Type u_2} {𝒵 : Type u_3} [inst : MeasurableSpace ℛ]
  [inst_1 : MeasurableSpace 𝒵] (self : DPTheory.Paper14.BlackboardProtocol n k 𝒳 ℛ 𝒵) (t : Fin k)
  (i : Fin n) (x : 𝒳), Measurable fun p => self.f t i x p.1 p.2
```

### `DPTheory.Paper14.BlackboardProtocol.execPrefix` (`def`, L3461)

```lean
def DPTheory.Paper14.BlackboardProtocol.execPrefix :
{n k : ℕ} →
  {𝒳 : Type u_1} →
    {ℛ : Type u_2} →
      {𝒵 : Type u_3} →
        [inst : MeasurableSpace ℛ] →
          [inst_1 : MeasurableSpace 𝒵] →
            DPTheory.Paper14.BlackboardProtocol n k 𝒳 ℛ 𝒵 →
              (t : ℕ) → t ≤ k → (Fin n → 𝒳) → (Fin n → ℛ) → Fin t → Fin n → 𝒵
:=
fun {n k} {𝒳} {ℛ} {𝒵} [MeasurableSpace ℛ] [MeasurableSpace 𝒵] prot x x_1 x_2 x_3 =>
  Nat.brecOn (motive := fun x => x ≤ k → (Fin n → 𝒳) → (Fin n → ℛ) → Fin x → Fin n → 𝒵) x
    (DPTheory.Paper14.BlackboardProtocol.execPrefix._f prot) x_1 x_2 x_3
```

### `DPTheory.Paper14.BlackboardProtocol.execFull` (`def`, L3469)

```lean
def DPTheory.Paper14.BlackboardProtocol.execFull :
{n k : ℕ} →
  {𝒳 : Type u_1} →
    {ℛ : Type u_2} →
      {𝒵 : Type u_3} →
        [inst : MeasurableSpace ℛ] →
          [inst_1 : MeasurableSpace 𝒵] →
            DPTheory.Paper14.BlackboardProtocol n k 𝒳 ℛ 𝒵 →
              (Fin n → 𝒳) → (Fin n → ℛ) → Fin k → Fin n → 𝒵
:=
fun {n k} {𝒳} {ℛ} {𝒵} [MeasurableSpace ℛ] [MeasurableSpace 𝒵] prot x r => prot.execPrefix k ⋯ x r
```

### `DPTheory.Paper14.BlackboardProtocol.compat` (`def`, L3488)

```lean
def DPTheory.Paper14.BlackboardProtocol.compat :
{n k : ℕ} →
  {𝒳 : Type u_1} →
    {ℛ : Type u_2} →
      {𝒵 : Type u_3} →
        [inst : MeasurableSpace ℛ] →
          [inst_1 : MeasurableSpace 𝒵] →
            DPTheory.Paper14.BlackboardProtocol n k 𝒳 ℛ 𝒵 →
              Fin n → (t : ℕ) → t ≤ k → (Fin t → Fin n → 𝒵) → 𝒳 → ℛ → Prop
:=
fun {n k} {𝒳} {ℛ} {𝒵} [MeasurableSpace ℛ] [MeasurableSpace 𝒵] prot i t ht z xi ri =>
  ∀ (s : Fin t), prot.f ⟨↑s, ⋯⟩ i xi ri (DPTheory.Paper14.transcriptPrefix ↑s ⋯ z) = z s i
```

### `DPTheory.Paper14.BlackboardProtocol.transcriptMeasure` (`def`, L3565)

```lean
def DPTheory.Paper14.BlackboardProtocol.transcriptMeasure :
{n k : ℕ} →
  {𝒳 : Type u_1} →
    {ℛ : Type u_2} →
      {𝒵 : Type u_3} →
        [inst : MeasurableSpace ℛ] →
          [inst_1 : MeasurableSpace 𝒵] →
            DPTheory.Paper14.BlackboardProtocol n k 𝒳 ℛ 𝒵 →
              (Fin n → 𝒳) → MeasureTheory.Measure (Fin k → Fin n → 𝒵)
:=
fun {n k} {𝒳} {ℛ} {𝒵} [MeasurableSpace ℛ] [MeasurableSpace 𝒵] prot x =>
  MeasureTheory.Measure.map (prot.execFull x) (MeasureTheory.Measure.pi prot.ρ)
```

### `DPTheory.Paper14.BlackboardProtocol.IsPureLDP` (`def`, L3576)

```lean
def DPTheory.Paper14.BlackboardProtocol.IsPureLDP :
{n k : ℕ} →
  {𝒳 : Type u_1} →
    {ℛ : Type u_2} →
      {𝒵 : Type u_3} →
        [inst : MeasurableSpace ℛ] →
          [inst_1 : MeasurableSpace 𝒵] →
            [DecidableEq 𝒳] → DPTheory.Paper14.BlackboardProtocol n k 𝒳 ℛ 𝒵 → ℝ → Prop
:=
fun {n k} {𝒳} {ℛ} {𝒵} [MeasurableSpace ℛ] [MeasurableSpace 𝒵] [DecidableEq 𝒳] prot ε =>
  DPTheory.PureDP prot.transcriptMeasure DPTheory.HammingAdj ε
```

### `DPTheory.Paper14.BlackboardProtocol.prefixMeasure` (`def`, L3581)

```lean
def DPTheory.Paper14.BlackboardProtocol.prefixMeasure :
{n k : ℕ} →
  {𝒳 : Type u_1} →
    {ℛ : Type u_2} →
      {𝒵 : Type u_3} →
        [inst : MeasurableSpace ℛ] →
          [inst_1 : MeasurableSpace 𝒵] →
            DPTheory.Paper14.BlackboardProtocol n k 𝒳 ℛ 𝒵 →
              (t : ℕ) → t ≤ k → (Fin n → 𝒳) → MeasureTheory.Measure (Fin t → Fin n → 𝒵)
:=
fun {n k} {𝒳} {ℛ} {𝒵} [MeasurableSpace ℛ] [MeasurableSpace 𝒵] prot t ht x =>
  MeasureTheory.Measure.map (prot.execPrefix t ht x) (MeasureTheory.Measure.pi prot.ρ)
```

### `DPTheory.Paper14.BlackboardProtocol.transcriptLaw` (`def`, L3601)

```lean
def DPTheory.Paper14.BlackboardProtocol.transcriptLaw :
{n k : ℕ} →
  {𝒳 : Type u_1} →
    {ℛ : Type u_2} →
      {𝒵 : Type u_3} →
        [inst : MeasurableSpace ℛ] →
          [inst_1 : MeasurableSpace 𝒵] →
            [Fintype 𝒳] →
              DPTheory.Paper14.BlackboardProtocol n k 𝒳 ℛ 𝒵 →
                (𝒳 → ℝ) → MeasureTheory.Measure (Fin k → Fin n → 𝒵)
:=
fun {n k} {𝒳} {ℛ} {𝒵} [MeasurableSpace ℛ] [MeasurableSpace 𝒵] [Fintype 𝒳] prot P =>
  DPTheory.Paper14.channelMix (fun x => ∏ i, P (x i)) prot.transcriptMeasure
```

### `DPTheory.Paper14.BlackboardProtocol.prefixLaw` (`def`, L3606)

```lean
def DPTheory.Paper14.BlackboardProtocol.prefixLaw :
{n k : ℕ} →
  {𝒳 : Type u_1} →
    {ℛ : Type u_2} →
      {𝒵 : Type u_3} →
        [inst : MeasurableSpace ℛ] →
          [inst_1 : MeasurableSpace 𝒵] →
            [Fintype 𝒳] →
              DPTheory.Paper14.BlackboardProtocol n k 𝒳 ℛ 𝒵 →
                (t : ℕ) → t ≤ k → (𝒳 → ℝ) → MeasureTheory.Measure (Fin t → Fin n → 𝒵)
:=
fun {n k} {𝒳} {ℛ} {𝒵} [MeasurableSpace ℛ] [MeasurableSpace 𝒵] [Fintype 𝒳] prot t ht P =>
  DPTheory.Paper14.channelMix (fun x => ∏ i, P (x i)) (prot.prefixMeasure t ht)
```

### `DPTheory.Paper14.BlackboardProtocol.jointStepMeasure` (`def`, L3628)

```lean
def DPTheory.Paper14.BlackboardProtocol.jointStepMeasure :
{n k : ℕ} →
  {𝒳 : Type u_1} →
    {ℛ : Type u_2} →
      {𝒵 : Type u_3} →
        [inst : MeasurableSpace ℛ] →
          [inst_1 : MeasurableSpace 𝒵] →
            [Fintype 𝒳] →
              DPTheory.Paper14.BlackboardProtocol n k 𝒳 ℛ 𝒵 →
                (𝒳 → ℝ) → (t : ℕ) → t < k → Fin n → MeasureTheory.Measure ((Fin t → Fin n → 𝒵) × 𝒵)
:=
fun {n k} {𝒳} {ℛ} {𝒵} [MeasurableSpace ℛ] [MeasurableSpace 𝒵] [Fintype 𝒳] prot P₀ t ht i =>
  DPTheory.Paper14.channelMix (fun x => ∏ j, P₀ (x j)) fun x =>
    MeasureTheory.Measure.map
      (fun r => (prot.execPrefix t ⋯ x r, prot.f ⟨t, ht⟩ i (x i) (r i) (prot.execPrefix t ⋯ x r)))
      (MeasureTheory.Measure.pi prot.ρ)
```

### `DPTheory.Paper14.BlackboardProtocol.jointStepXMeasure` (`def`, L3671)

```lean
def DPTheory.Paper14.BlackboardProtocol.jointStepXMeasure :
{n k : ℕ} →
  {𝒳 : Type u_1} →
    {ℛ : Type u_2} →
      {𝒵 : Type u_3} →
        [inst : MeasurableSpace ℛ] →
          [inst_1 : MeasurableSpace 𝒵] →
            [Fintype 𝒳] →
              [DecidableEq 𝒳] →
                DPTheory.Paper14.BlackboardProtocol n k 𝒳 ℛ 𝒵 →
                  (𝒳 → ℝ) →
                    (t : ℕ) → t < k → Fin n → 𝒳 → MeasureTheory.Measure ((Fin t → Fin n → 𝒵) × 𝒵)
:=
fun {n k} {𝒳} {ℛ} {𝒵} [MeasurableSpace ℛ] [MeasurableSpace 𝒵] [Fintype 𝒳] [DecidableEq 𝒳] prot P₀ t
    ht i xi =>
  DPTheory.Paper14.channelMix (fun x => if x i = xi then ∏ j, P₀ (x j) else 0) fun x =>
    MeasureTheory.Measure.map
      (fun r => (prot.execPrefix t ⋯ x r, prot.f ⟨t, ht⟩ i (x i) (r i) (prot.execPrefix t ⋯ x r)))
      (MeasureTheory.Measure.pi prot.ρ)
```

### `DPTheory.Paper14.BlackboardProtocol.prefixXMeasure` (`def`, L3680)

```lean
def DPTheory.Paper14.BlackboardProtocol.prefixXMeasure :
{n k : ℕ} →
  {𝒳 : Type u_1} →
    {ℛ : Type u_2} →
      {𝒵 : Type u_3} →
        [inst : MeasurableSpace ℛ] →
          [inst_1 : MeasurableSpace 𝒵] →
            [Fintype 𝒳] →
              [DecidableEq 𝒳] →
                DPTheory.Paper14.BlackboardProtocol n k 𝒳 ℛ 𝒵 →
                  (𝒳 → ℝ) → (t : ℕ) → t ≤ k → Fin n → 𝒳 → MeasureTheory.Measure (Fin t → Fin n → 𝒵)
:=
fun {n k} {𝒳} {ℛ} {𝒵} [MeasurableSpace ℛ] [MeasurableSpace 𝒵] [Fintype 𝒳] [DecidableEq 𝒳] prot P₀ t
    ht i xi =>
  DPTheory.Paper14.channelMix (fun x => if x i = xi then ∏ j, P₀ (x j) else 0)
    (prot.prefixMeasure t ht)
```

### `DPTheory.Paper14.BlackboardProtocol.aPostRaw` (`def`, L3687)

```lean
def DPTheory.Paper14.BlackboardProtocol.aPostRaw :
{n k : ℕ} →
  {𝒳 : Type u_1} →
    {ℛ : Type u_2} →
      {𝒵 : Type u_3} →
        [inst : MeasurableSpace ℛ] →
          [inst_1 : MeasurableSpace 𝒵] →
            [Fintype 𝒳] →
              [DecidableEq 𝒳] →
                DPTheory.Paper14.BlackboardProtocol n k 𝒳 ℛ 𝒵 →
                  (𝒳 → ℝ) → (t : ℕ) → t ≤ k → Fin n → (Fin t → Fin n → 𝒵) → 𝒳 → ℝ
:=
fun {n k} {𝒳} {ℛ} {𝒵} [MeasurableSpace ℛ] [MeasurableSpace 𝒵] [Fintype 𝒳] [DecidableEq 𝒳] prot P₀ t
    ht i z xi =>
  ((prot.prefixXMeasure P₀ t ht i xi).rnDeriv (prot.prefixLaw t ht P₀) z).toReal / P₀ xi
```

### `DPTheory.Paper14.BlackboardProtocol.cStepRaw` (`def`, L3693)

```lean
def DPTheory.Paper14.BlackboardProtocol.cStepRaw :
{n k : ℕ} →
  {𝒳 : Type u_1} →
    {ℛ : Type u_2} →
      {𝒵 : Type u_3} →
        [inst : MeasurableSpace ℛ] →
          [inst_1 : MeasurableSpace 𝒵] →
            [Fintype 𝒳] →
              [DecidableEq 𝒳] →
                DPTheory.Paper14.BlackboardProtocol n k 𝒳 ℛ 𝒵 →
                  (𝒳 → ℝ) → (t : ℕ) → t < k → Fin n → (Fin t → Fin n → 𝒵) × 𝒵 → 𝒳 → ℝ
:=
fun {n k} {𝒳} {ℛ} {𝒵} [MeasurableSpace ℛ] [MeasurableSpace 𝒵] [Fintype 𝒳] [DecidableEq 𝒳] prot P₀ t
    ht i p xi =>
  ((prot.jointStepXMeasure P₀ t ht i xi).rnDeriv (prot.jointStepMeasure P₀ t ht i) p).toReal / P₀ xi
```

### `DPTheory.Paper14.BlackboardProtocol.cStep` (`def`, L3709)

```lean
def DPTheory.Paper14.BlackboardProtocol.cStep :
{n k : ℕ} →
  {𝒳 : Type u_1} →
    {ℛ : Type u_2} →
      {𝒵 : Type u_3} →
        [inst : MeasurableSpace ℛ] →
          [inst_1 : MeasurableSpace 𝒵] →
            [Fintype 𝒳] →
              [DecidableEq 𝒳] →
                DPTheory.Paper14.BlackboardProtocol n k 𝒳 ℛ 𝒵 →
                  (𝒳 → ℝ) → ℝ → (t : ℕ) → t < k → Fin n → (Fin t → Fin n → 𝒵) × 𝒵 → 𝒳 → ℝ
:=
fun {n k} {𝒳} {ℛ} {𝒵} [MeasurableSpace ℛ] [MeasurableSpace 𝒵] [Fintype 𝒳] [DecidableEq 𝒳] prot P₀ ε
    t ht i p xi =>
  if
      (∀ (x : 𝒳),
          Real.exp (-ε) ≤ prot.cStepRaw P₀ t ht i p x ∧ prot.cStepRaw P₀ t ht i p x ≤ Real.exp ε) ∧
        ∑ x, P₀ x * prot.cStepRaw P₀ t ht i p x = 1 then
    prot.cStepRaw P₀ t ht i p xi
  else 1
```

### `DPTheory.Paper14.BlackboardProtocol.p0StepKernel` (`def`, L3766)

```lean
def DPTheory.Paper14.BlackboardProtocol.p0StepKernel :
{n k : ℕ} →
  {𝒳 : Type u_1} →
    {ℛ : Type u_2} →
      {𝒵 : Type u_3} →
        [inst : MeasurableSpace ℛ] →
          [inst_1 : MeasurableSpace 𝒵] →
            [inst_2 : Fintype 𝒳] →
              [StandardBorelSpace 𝒵] →
                [Nonempty 𝒵] →
                  DPTheory.Paper14.BlackboardProtocol n k 𝒳 ℛ 𝒵 →
                    (P₀ : 𝒳 → ℝ) →
                      (∀ (x : 𝒳), 0 ≤ P₀ x) →
                        ∑ x, P₀ x = 1 →
                          (t : ℕ) → t < k → Fin n → ProbabilityTheory.Kernel (Fin t → Fin n → 𝒵) 𝒵
:=
fun {n k} {𝒳} {ℛ} {𝒵} [MeasurableSpace ℛ] [MeasurableSpace 𝒵] [Fintype 𝒳] [StandardBorelSpace 𝒵]
    [Nonempty 𝒵] prot P₀ hP₀_nn hP₀_sum t ht i =>
  (prot.jointStepMeasure P₀ t ht i).condKernel
```

### `DPTheory.Paper14.BlackboardProtocol.bbUserKernel` (`def`, L3797)

```lean
def DPTheory.Paper14.BlackboardProtocol.bbUserKernel :
{n k : ℕ} →
  {𝒳 : Type u_1} →
    {ℛ : Type u_2} →
      {𝒵 : Type u_3} →
        [inst : MeasurableSpace ℛ] →
          [inst_1 : MeasurableSpace 𝒵] →
            [inst_2 : Fintype 𝒳] →
              [DecidableEq 𝒳] →
                [StandardBorelSpace 𝒵] →
                  [Nonempty 𝒵] →
                    DPTheory.Paper14.BlackboardProtocol n k 𝒳 ℛ 𝒵 →
                      (P₀ : 𝒳 → ℝ) →
                        (∀ (x : 𝒳), 0 ≤ P₀ x) →
                          ∑ x, P₀ x = 1 →
                            ℝ →
                              (𝒳 → ℝ) →
                                (t : ℕ) →
                                  t < k → Fin n → ProbabilityTheory.Kernel (Fin t → Fin n → 𝒵) 𝒵
:=
fun {n k} {𝒳} {ℛ} {𝒵} [MeasurableSpace ℛ] [MeasurableSpace 𝒵] [Fintype 𝒳] [DecidableEq 𝒳]
    [StandardBorelSpace 𝒵] [Nonempty 𝒵] prot P₀ hP₀_nn hP₀_sum ε P t ht i =>
  let p0 := prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i;
  have γ := fun z zi' => ∑ xi, P xi * prot.cStep P₀ ε t ht i (z, zi') xi;
  have α := fun z => ∫ (zi' : 𝒵), γ z zi' ∂p0 z;
  p0.withDensity fun z zi' => ENNReal.ofReal (γ z zi' / α z)
```

### `DPTheory.Paper14.BlackboardProtocol.bbRoundKernel` (`def`, L3862)

```lean
def DPTheory.Paper14.BlackboardProtocol.bbRoundKernel :
{n k : ℕ} →
  {𝒳 : Type u_1} →
    {ℛ : Type u_2} →
      {𝒵 : Type u_3} →
        [inst : MeasurableSpace ℛ] →
          [inst_1 : MeasurableSpace 𝒵] →
            [inst_2 : Fintype 𝒳] →
              [DecidableEq 𝒳] →
                [StandardBorelSpace 𝒵] →
                  [Nonempty 𝒵] →
                    DPTheory.Paper14.BlackboardProtocol n k 𝒳 ℛ 𝒵 →
                      (P₀ : 𝒳 → ℝ) →
                        (∀ (x : 𝒳), 0 ≤ P₀ x) →
                          ∑ x, P₀ x = 1 →
                            {ε : ℝ} →
                              0 ≤ ε →
                                (P_seq : ℕ → 𝒳 → ℝ) →
                                  (∀ (t : ℕ) (x : 𝒳), 0 ≤ P_seq t x) →
                                    (∀ (t : ℕ), ∑ x, P_seq t x = 1) →
                                      (t : ℕ) →
                                        ProbabilityTheory.Kernel (Fin t → Fin n → 𝒵) (Fin n → 𝒵)
:=
fun {n k} {𝒳} {ℛ} {𝒵} [MeasurableSpace ℛ] [MeasurableSpace 𝒵] [Fintype 𝒳] [DecidableEq 𝒳]
    [StandardBorelSpace 𝒵] [Nonempty 𝒵] prot P₀ hP₀_nn hP₀_sum {ε} hε P_seq hP_nn hP_sum t =>
  if ht : t < k then
    DPTheory.Paper14.piKernel fun i => prot.bbUserKernel P₀ hP₀_nn hP₀_sum ε (P_seq t) t ht i
  else
    ProbabilityTheory.Kernel.const (Fin t → Fin n → 𝒵)
      (MeasureTheory.Measure.pi fun x => MeasureTheory.Measure.dirac (Classical.arbitrary 𝒵))
```

### `DPTheory.Paper14.SeqLDPProtocol` (`structure`, L5953)

```lean
structure DPTheory.Paper14.SeqLDPProtocol : ℕ → ℕ → Type u_1 → (𝒵 : Type u_2) → [MeasurableSpace 𝒵] → Type (max u_1 u_2) where
  .bot : {n k : ℕ} →
  {𝒳 : Type u_1} →
    {𝒵 : Type u_2} → [inst : MeasurableSpace 𝒵] → DPTheory.Paper14.SeqLDPProtocol n k 𝒳 𝒵 → 𝒵
  .batch : {n k : ℕ} →
  {𝒳 : Type u_1} →
    {𝒵 : Type u_2} →
      [inst : MeasurableSpace 𝒵] →
        DPTheory.Paper14.SeqLDPProtocol n k 𝒳 𝒵 →
          (t : Fin k) → (Fin ↑t → Fin n → 𝒵) → Finset (Fin n)
  .hbatch_meas : ∀ {n k : ℕ} {𝒳 : Type u_1} {𝒵 : Type u_2} [inst : MeasurableSpace 𝒵]
  (self : DPTheory.Paper14.SeqLDPProtocol n k 𝒳 𝒵) (t : Fin k) (i : Fin n),
  MeasurableSet {h | i ∈ self.batch t h}
  .hdisj : ∀ {n k : ℕ} {𝒳 : Type u_1} {𝒵 : Type u_2} [inst : MeasurableSpace 𝒵]
  (self : DPTheory.Paper14.SeqLDPProtocol n k 𝒳 𝒵) (z : Fin k → Fin n → 𝒵) (t₁ t₂ : Fin k),
  t₁ ≠ t₂ →
    Disjoint (self.batch t₁ (DPTheory.Paper14.transcriptPrefix ↑t₁ ⋯ z))
      (self.batch t₂ (DPTheory.Paper14.transcriptPrefix ↑t₂ ⋯ z))
  .Q : {n k : ℕ} →
  {𝒳 : Type u_1} →
    {𝒵 : Type u_2} →
      [inst : MeasurableSpace 𝒵] →
        DPTheory.Paper14.SeqLDPProtocol n k 𝒳 𝒵 →
          (t : Fin k) → Fin n → (Fin ↑t → Fin n → 𝒵) → 𝒳 → MeasureTheory.Measure 𝒵
  .hQ_meas : ∀ {n k : ℕ} {𝒳 : Type u_1} {𝒵 : Type u_2} [inst : MeasurableSpace 𝒵]
  (self : DPTheory.Paper14.SeqLDPProtocol n k 𝒳 𝒵) (t : Fin k) (i : Fin n) (x : 𝒳),
  Measurable fun h => self.Q t i h x
  .hQ_prob : ∀ {n k : ℕ} {𝒳 : Type u_1} {𝒵 : Type u_2} [inst : MeasurableSpace 𝒵]
  (self : DPTheory.Paper14.SeqLDPProtocol n k 𝒳 𝒵) (t : Fin k) (i : Fin n) (h : Fin ↑t → Fin n → 𝒵)
  (x : 𝒳), MeasureTheory.IsProbabilityMeasure (self.Q t i h x)
```

### `DPTheory.Paper14.SeqLDPProtocol.IsPureLDP` (`def`, L5979)

```lean
def DPTheory.Paper14.SeqLDPProtocol.IsPureLDP :
{n k : ℕ} →
  {𝒳 : Type u_1} →
    {𝒵 : Type u_2} → [inst : MeasurableSpace 𝒵] → DPTheory.Paper14.SeqLDPProtocol n k 𝒳 𝒵 → ℝ → Prop
:=
fun {n k} {𝒳} {𝒵} [MeasurableSpace 𝒵] prot ε =>
  ∀ (t : Fin k) (i : Fin n) (h : Fin ↑t → Fin n → 𝒵),
    DPTheory.PureDP (prot.Q t i h) (fun x x_1 => True) ε
```

### `DPTheory.Paper14.SeqLDPProtocol.IsApproxLDP` (`def`, L5983)

```lean
def DPTheory.Paper14.SeqLDPProtocol.IsApproxLDP :
{n k : ℕ} →
  {𝒳 : Type u_1} →
    {𝒵 : Type u_2} →
      [inst : MeasurableSpace 𝒵] → DPTheory.Paper14.SeqLDPProtocol n k 𝒳 𝒵 → ℝ → ℝ → Prop
:=
fun {n k} {𝒳} {𝒵} [MeasurableSpace 𝒵] prot ε δ =>
  ∀ (t : Fin k) (i : Fin n) (h : Fin ↑t → Fin n → 𝒵),
    DPTheory.ApproxDP (prot.Q t i h) (fun x x_1 => True) ε δ
```

### `DPTheory.Paper14.SeqLDPProtocol.roundKernelData` (`def`, L6038)

```lean
def DPTheory.Paper14.SeqLDPProtocol.roundKernelData :
{n k : ℕ} →
  {𝒳 : Type u_1} →
    {𝒵 : Type u_2} →
      [inst : MeasurableSpace 𝒵] →
        DPTheory.Paper14.SeqLDPProtocol n k 𝒳 𝒵 →
          (t : ℕ) → (Fin n → 𝒳) → ProbabilityTheory.Kernel (Fin t → Fin n → 𝒵) (Fin n → 𝒵)
:=
fun {n k} {𝒳} {𝒵} [MeasurableSpace 𝒵] prot t x =>
  if ht : t < k then
    DPTheory.Paper14.piKernel fun i =>
      {
        toFun := fun h =>
          if i ∈ prot.batch ⟨t, ht⟩ h then prot.Q ⟨t, ht⟩ i h (x i)
          else MeasureTheory.Measure.dirac prot.bot,
        measurable' := ⋯ }
  else
    ProbabilityTheory.Kernel.const (Fin t → Fin n → 𝒵)
      (MeasureTheory.Measure.pi fun x => MeasureTheory.Measure.dirac prot.bot)
```

### `DPTheory.Paper14.SeqLDPProtocol.roundKernelDist` (`def`, L6066)

```lean
def DPTheory.Paper14.SeqLDPProtocol.roundKernelDist :
{n k : ℕ} →
  {𝒳 : Type u_1} →
    {𝒵 : Type u_2} →
      [Fintype 𝒳] →
        [inst : MeasurableSpace 𝒵] →
          DPTheory.Paper14.SeqLDPProtocol n k 𝒳 𝒵 →
            (ℕ → 𝒳 → ℝ) → (t : ℕ) → ProbabilityTheory.Kernel (Fin t → Fin n → 𝒵) (Fin n → 𝒵)
:=
fun {n k} {𝒳} {𝒵} [Fintype 𝒳] [MeasurableSpace 𝒵] prot P_seq t =>
  if ht : t < k then
    if hP : (∀ (x : 𝒳), 0 ≤ P_seq t x) ∧ ∑ x, P_seq t x = 1 then
      DPTheory.Paper14.piKernel fun i =>
        {
          toFun := fun h =>
            if i ∈ prot.batch ⟨t, ht⟩ h then
              DPTheory.Paper14.channelMix (P_seq t) (prot.Q ⟨t, ht⟩ i h)
            else MeasureTheory.Measure.dirac prot.bot,
          measurable' := ⋯ }
    else
      ProbabilityTheory.Kernel.const (Fin t → Fin n → 𝒵)
        (MeasureTheory.Measure.pi fun x => MeasureTheory.Measure.dirac prot.bot)
  else
    ProbabilityTheory.Kernel.const (Fin t → Fin n → 𝒵)
      (MeasureTheory.Measure.pi fun x => MeasureTheory.Measure.dirac prot.bot)
```

### `DPTheory.Paper14.SeqLDPProtocol.transcriptMeasureData` (`def`, L6122)

```lean
def DPTheory.Paper14.SeqLDPProtocol.transcriptMeasureData :
{n k : ℕ} →
  {𝒳 : Type u_1} →
    {𝒵 : Type u_2} →
      [inst : MeasurableSpace 𝒵] →
        DPTheory.Paper14.SeqLDPProtocol n k 𝒳 𝒵 →
          (Fin n → 𝒳) → MeasureTheory.Measure (Fin k → Fin n → 𝒵)
:=
fun {n k} {𝒳} {𝒵} [MeasurableSpace 𝒵] prot x =>
  DPTheory.adaptivePi (fun t x_1 => prot.roundKernelData t x) k ()
```

### `DPTheory.Paper14.SeqLDPProtocol.transcriptLawSeq` (`def`, L6133)

```lean
def DPTheory.Paper14.SeqLDPProtocol.transcriptLawSeq :
{n k : ℕ} →
  {𝒳 : Type u_1} →
    {𝒵 : Type u_2} →
      [Fintype 𝒳] →
        [inst : MeasurableSpace 𝒵] →
          DPTheory.Paper14.SeqLDPProtocol n k 𝒳 𝒵 →
            (ℕ → 𝒳 → ℝ) → MeasureTheory.Measure (Fin k → Fin n → 𝒵)
:=
fun {n k} {𝒳} {𝒵} [Fintype 𝒳] [MeasurableSpace 𝒵] prot P_seq =>
  DPTheory.adaptivePi (fun t x => prot.roundKernelDist P_seq t) k ()
```

### `DPTheory.Paper14.SeqLDPProtocol.transcriptLaw` (`def`, L6143)

```lean
def DPTheory.Paper14.SeqLDPProtocol.transcriptLaw :
{n k : ℕ} →
  {𝒳 : Type u_1} →
    {𝒵 : Type u_2} →
      [Fintype 𝒳] →
        [inst : MeasurableSpace 𝒵] →
          DPTheory.Paper14.SeqLDPProtocol n k 𝒳 𝒵 →
            (𝒳 → ℝ) → MeasureTheory.Measure (Fin k → Fin n → 𝒵)
:=
fun {n k} {𝒳} {𝒵} [Fintype 𝒳] [MeasurableSpace 𝒵] prot P => prot.transcriptLawSeq fun x => P
```

### `DPTheory.Paper14.TruncatedFamily` (`structure`, L7244)

```lean
structure DPTheory.Paper14.TruncatedFamily : ℕ → ℕ → ℕ → (𝒳 : Type u_1) → [Fintype 𝒳] → Type u_1 where
  .P₀ : {d L k : ℕ} → {𝒳 : Type u_1} → [inst : Fintype 𝒳] → DPTheory.Paper14.TruncatedFamily d L k 𝒳 → 𝒳 → ℝ
  .hP₀_pos : ∀ {d L k : ℕ} {𝒳 : Type u_1} [inst : Fintype 𝒳] (self : DPTheory.Paper14.TruncatedFamily d L k 𝒳)
  (x : 𝒳), 0 < self.P₀ x
  .hP₀_sum : ∀ {d L k : ℕ} {𝒳 : Type u_1} [inst : Fintype 𝒳] (self : DPTheory.Paper14.TruncatedFamily d L k 𝒳),
  ∑ x, self.P₀ x = 1
  .P : {d L k : ℕ} →
  {𝒳 : Type u_1} →
    [inst : Fintype 𝒳] → DPTheory.Paper14.TruncatedFamily d L k 𝒳 → (Fin L ↪ Fin d) → ℕ → 𝒳 → ℝ
  .hP_nn : ∀ {d L k : ℕ} {𝒳 : Type u_1} [inst : Fintype 𝒳] (self : DPTheory.Paper14.TruncatedFamily d L k 𝒳)
  (j : Fin L ↪ Fin d) (m : ℕ) (x : 𝒳), 0 ≤ self.P j m x
  .hP_sum : ∀ {d L k : ℕ} {𝒳 : Type u_1} [inst : Fintype 𝒳] (self : DPTheory.Paper14.TruncatedFamily d L k 𝒳)
  (j : Fin L ↪ Fin d) (m : ℕ), ∑ x, self.P j m x = 1
  .hP_zero : ∀ {d L k : ℕ} {𝒳 : Type u_1} [inst : Fintype 𝒳] (self : DPTheory.Paper14.TruncatedFamily d L k 𝒳)
  (j : Fin L ↪ Fin d) (x : 𝒳), self.P j 0 x = self.P₀ x
  .hprefix_dep : ∀ {d L k : ℕ} {𝒳 : Type u_1} [inst : Fintype 𝒳] (self : DPTheory.Paper14.TruncatedFamily d L k 𝒳)
  (m : ℕ) (j₁ j₂ : Fin L ↪ Fin d),
  (∀ (a : Fin L), ↑a < m → j₁ a = j₂ a) → ∀ (x : 𝒳), self.P j₁ m x = self.P j₂ m x
  .ρ : {d L k : ℕ} → {𝒳 : Type u_1} → [inst : Fintype 𝒳] → DPTheory.Paper14.TruncatedFamily d L k 𝒳 → ℝ
  .hρ_nn : ∀ {d L k : ℕ} {𝒳 : Type u_1} [inst : Fintype 𝒳] (self : DPTheory.Paper14.TruncatedFamily d L k 𝒳),
  0 ≤ self.ρ
  .hρ_le_one : ∀ {d L k : ℕ} {𝒳 : Type u_1} [inst : Fintype 𝒳] (self : DPTheory.Paper14.TruncatedFamily d L k 𝒳),
  self.ρ ≤ 1
  .hfloor : ∀ {d L k : ℕ} {𝒳 : Type u_1} [inst : Fintype 𝒳] (self : DPTheory.Paper14.TruncatedFamily d L k 𝒳)
  (j : Fin L ↪ Fin d), ∀ m ≤ L, ∀ (x : 𝒳), self.ρ * self.P₀ x ≤ self.P j m x
  .κ : {d L k : ℕ} → {𝒳 : Type u_1} → [inst : Fintype 𝒳] → DPTheory.Paper14.TruncatedFamily d L k 𝒳 → ℝ
  .hκ_nn : ∀ {d L k : ℕ} {𝒳 : Type u_1} [inst : Fintype 𝒳] (self : DPTheory.Paper14.TruncatedFamily d L k 𝒳),
  0 ≤ self.κ
  .hspec : ∀ {d L k : ℕ} {𝒳 : Type u_1} [inst : Fintype 𝒳] (self : DPTheory.Paper14.TruncatedFamily d L k 𝒳)
  (t : Fin k) (hm₀ : DPTheory.Paper14.progTrunc L k ↑t ≤ L)
  (pref : Fin (DPTheory.Paper14.progTrunc L k ↑t) ↪ Fin d) (g : 𝒳 → ℝ),
  (↑(DPTheory.Paper14.extSet hm₀ pref).card)⁻¹ *
      ∑ j ∈ DPTheory.Paper14.extSet hm₀ pref,
        (∑ x, g x * (self.P j L x - self.P j (DPTheory.Paper14.progTrunc L k (↑t + 1)) x)) ^ 2 ≤
    self.κ * ∑ x, self.P₀ x * g x ^ 2
```

### `DPTheory.Paper14.staircaseTruncatedFamily` (`def`, L7285)

```lean
def DPTheory.Paper14.staircaseTruncatedFamily :
{d L k : ℕ} →
  2 ≤ L →
    4 * L ≤ d →
      1 ≤ k → k ≤ L → DPTheory.Paper14.TruncatedFamily d L k (DPTheory.Paper14.StaircaseSample d)
:=
fun {d L k} hL hd hk1 hkL =>
  { P₀ := fun x => DPTheory.Paper14.unifSampleProb d, hP₀_pos := ⋯, hP₀_sum := ⋯,
    P := fun j m => DPTheory.Paper14.truncProb j m, hP_nn := ⋯, hP_sum := ⋯, hP_zero := ⋯,
    hprefix_dep := ⋯, ρ := 1 / 2, hρ_nn := DPTheory.Paper14.staircaseTruncatedFamily._proof_6,
    hρ_le_one := DPTheory.Paper14.staircaseTruncatedFamily._proof_7, hfloor := ⋯,
    κ :=
      3 /
        (8 * ↑L ^ 2 *
          ↑((d - DPTheory.Paper14.progTrunc L k (k - 1)).choose (DPTheory.Paper14.ceilDiv L k))),
    hκ_nn := ⋯, hspec := ⋯ }
```

### `DPTheory.Paper14.rrCoin` (`def`, L9298)

```lean
def DPTheory.Paper14.rrCoin :
MeasureTheory.Measure Bool
:=
ENNReal.ofReal (3 / 4) • MeasureTheory.Measure.dirac true +
  ENNReal.ofReal (1 / 4) • MeasureTheory.Measure.dirac false
```

### `DPTheory.Paper14.rrBlackboardProt` (`def`, L9320)

```lean
def DPTheory.Paper14.rrBlackboardProt :
DPTheory.Paper14.BlackboardProtocol 2 1 (DPTheory.Paper14.StaircaseSample 8) Bool Bool
:=
{ ρ := fun x => DPTheory.Paper14.rrCoin, hρ_prob := ⋯,
  f := fun x x_1 xy r x_2 => if r = true then xy.2 else !xy.2,
  hf_meas := DPTheory.Paper14.rrBlackboardProt._proof_1 }
```

### `DPTheory.Paper14.rrSeqProt` (`def`, L9426)

```lean
def DPTheory.Paper14.rrSeqProt :
DPTheory.Paper14.SeqLDPProtocol 2 2 (DPTheory.Paper14.StaircaseSample 8) Bool
:=
{ bot := false, batch := fun t x => {t}, hbatch_meas := ⋯,
  hdisj := DPTheory.Paper14.rrSeqProt._proof_3,
  Q := fun x x_1 x_2 xy =>
    ENNReal.ofReal (3 / 4) • MeasureTheory.Measure.dirac xy.2 +
      ENNReal.ofReal (1 / 4) • MeasureTheory.Measure.dirac !xy.2,
  hQ_meas := DPTheory.Paper14.rrSeqProt._proof_4, hQ_prob := ⋯ }
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (133)

### `DPTheory.Paper14.four_mul_sinh_half_sq_eq` (`theorem`, L77)

```lean
theorem DPTheory.Paper14.four_mul_sinh_half_sq_eq :
∀ (ε : ℝ), 4 * Real.sinh (ε / 2) ^ 2 = Real.exp (-ε) * (Real.exp ε - 1) ^ 2
```

### `DPTheory.Paper14.exp_neg_mul_exp_sub_one_sq_eq` (`theorem`, L95)

```lean
theorem DPTheory.Paper14.exp_neg_mul_exp_sub_one_sq_eq :
∀ (ε : ℝ), Real.exp (-ε) * (Real.exp ε - 1) ^ 2 = Real.exp ε + Real.exp (-ε) - 2
```

### `DPTheory.Paper14.chiSqDiv_le_four_sinh_sq_of_pureDP_symm` (`theorem`, L102)

```lean
theorem DPTheory.Paper14.chiSqDiv_le_four_sinh_sq_of_pureDP_symm :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {M : α → MeasureTheory.Measure β}
  [∀ (x : α), MeasureTheory.IsProbabilityMeasure (M x)] {Adj : α → α → Prop} {ε : ℝ},
  DPTheory.PureDP M Adj ε →
    ∀ {x y : α},
      Adj x y → Adj y x → DPTheory.chiSqDiv (M x) (M y) ≤ ENNReal.ofReal (4 * Real.sinh (ε / 2) ^ 2)
```

### `DPTheory.Paper14.bhatia_davis_ratio_variance` (`theorem`, L112)

```lean
theorem DPTheory.Paper14.bhatia_davis_ratio_variance :
∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] (P₀ : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure P₀] {r : Ω → ℝ} {a b : ℝ},
  0 < a →
    a ≤ b →
      MeasureTheory.AEStronglyMeasurable r P₀ →
        (∀ᵐ (x : Ω) ∂P₀, a ≤ r x ∧ r x ≤ b) →
          (∫ (x : Ω), (r x - ∫ (y : Ω), r y ∂P₀) ^ 2 ∂P₀) / ∫ (y : Ω), r y ∂P₀ ≤ (√b - √a) ^ 2
```

### `DPTheory.Paper14.bhatia_davis_ratio_variance_exp` (`theorem`, L172)

```lean
theorem DPTheory.Paper14.bhatia_davis_ratio_variance_exp :
∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] (P₀ : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure P₀] {r : Ω → ℝ} {ε : ℝ},
  0 ≤ ε →
    MeasureTheory.AEStronglyMeasurable r P₀ →
      (∀ᵐ (x : Ω) ∂P₀, Real.exp (-ε) ≤ r x ∧ r x ≤ Real.exp ε) →
        (∫ (x : Ω), (r x - ∫ (y : Ω), r y ∂P₀) ^ 2 ∂P₀) / ∫ (y : Ω), r y ∂P₀ ≤
          4 * Real.sinh (ε / 2) ^ 2
```

### `DPTheory.Paper14.bhatia_davis_fin` (`theorem`, L191)

```lean
theorem DPTheory.Paper14.bhatia_davis_fin :
∀ {𝒳 : Type u_1} [inst : Fintype 𝒳] (P₀ : 𝒳 → ℝ),
  (∀ (x : 𝒳), 0 ≤ P₀ x) →
    ∑ x, P₀ x = 1 →
      ∀ {r : 𝒳 → ℝ} {a b : ℝ},
        0 < a →
          a ≤ b →
            (∀ (x : 𝒳), a ≤ r x ∧ r x ≤ b) →
              (∑ x, P₀ x * (r x - ∑ y, P₀ y * r y) ^ 2) / ∑ y, P₀ y * r y ≤ (√b - √a) ^ 2
```

### `DPTheory.Paper14.bhatia_davis_fin_exp` (`theorem`, L233)

```lean
theorem DPTheory.Paper14.bhatia_davis_fin_exp :
∀ {𝒳 : Type u_1} [inst : Fintype 𝒳] (P₀ : 𝒳 → ℝ),
  (∀ (x : 𝒳), 0 ≤ P₀ x) →
    ∑ x, P₀ x = 1 →
      ∀ {r : 𝒳 → ℝ} {ε : ℝ},
        0 ≤ ε →
          (∀ (x : 𝒳), Real.exp (-ε) ≤ r x ∧ r x ≤ Real.exp ε) →
            (∑ x, P₀ x * (r x - ∑ y, P₀ y * r y) ^ 2) / ∑ y, P₀ y * r y ≤ 4 * Real.sinh (ε / 2) ^ 2
```

### `DPTheory.Paper14.bregmanDiv_eq_mul_klFun` (`theorem`, L261)

```lean
theorem DPTheory.Paper14.bregmanDiv_eq_mul_klFun :
∀ {u v : ℝ}, v ≠ 0 → DPTheory.Paper14.bregmanDiv u v = v * InformationTheory.klFun (u / v)
```

### `DPTheory.Paper14.bregmanDiv_nonneg` (`theorem`, L269)

```lean
theorem DPTheory.Paper14.bregmanDiv_nonneg :
∀ {u v : ℝ}, 0 < u → 0 < v → 0 ≤ DPTheory.Paper14.bregmanDiv u v
```

### `DPTheory.Paper14.klFun_le_sq_div_two_min` (`theorem`, L275)

```lean
theorem DPTheory.Paper14.klFun_le_sq_div_two_min :
∀ {t : ℝ}, 0 < t → InformationTheory.klFun t ≤ (t - 1) ^ 2 / (2 * min t 1)
```

### `DPTheory.Paper14.bregmanDiv_le_sq_div_two_min` (`theorem`, L374)

```lean
theorem DPTheory.Paper14.bregmanDiv_le_sq_div_two_min :
∀ {u v : ℝ}, 0 < u → 0 < v → DPTheory.Paper14.bregmanDiv u v ≤ (u - v) ^ 2 / (2 * min u v)
```

### `DPTheory.Paper14.conditional_bregman_kl_identity` (`theorem`, L390)

```lean
theorem DPTheory.Paper14.conditional_bregman_kl_identity :
∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] (p₀ : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure p₀] {γt γ : Ω → ℝ} {c_lo c_hi : ℝ},
  0 < c_lo →
    Measurable γt →
      Measurable γ →
        (∀ (z : Ω), c_lo ≤ γt z ∧ γt z ≤ c_hi) →
          (∀ (z : Ω), c_lo ≤ γ z ∧ γ z ≤ c_hi) →
            have αt := ∫ (z : Ω), γt z ∂p₀;
            have α := ∫ (z : Ω), γ z ∂p₀;
            have μt := p₀.withDensity fun z => ENNReal.ofReal (γt z / αt);
            have μ := p₀.withDensity fun z => ENNReal.ofReal (γ z / α);
            MeasureTheory.IsProbabilityMeasure μt ∧
              MeasureTheory.IsProbabilityMeasure μ ∧
                InformationTheory.klDiv μt μ ≠ ⊤ ∧
                  αt * (InformationTheory.klDiv μt μ).toReal =
                    ∫ (z : Ω), DPTheory.Paper14.bregmanDiv (γt z) (γ z) ∂p₀ -
                      DPTheory.Paper14.bregmanDiv αt α
```

### `DPTheory.Paper14.conditional_bregman_kl_elimination` (`theorem`, L575)

```lean
theorem DPTheory.Paper14.conditional_bregman_kl_elimination :
∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] (p₀ : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure p₀] {γt γ : Ω → ℝ} {c_lo c_hi : ℝ},
  0 < c_lo →
    Measurable γt →
      Measurable γ →
        (∀ (z : Ω), c_lo ≤ γt z ∧ γt z ≤ c_hi) →
          (∀ (z : Ω), c_lo ≤ γ z ∧ γ z ≤ c_hi) →
            have αt := ∫ (z : Ω), γt z ∂p₀;
            have α := ∫ (z : Ω), γ z ∂p₀;
            have μt := p₀.withDensity fun z => ENNReal.ofReal (γt z / αt);
            have μ := p₀.withDensity fun z => ENNReal.ofReal (γ z / α);
            (InformationTheory.klDiv μt μ).toReal ≤
              1 / (2 * αt) * ∫ (z : Ω), (γt z - γ z) ^ 2 / min (γt z) (γ z) ∂p₀
```

### `DPTheory.Paper14.conditional_bregman_kl_elimination_ennreal` (`theorem`, L656)

```lean
theorem DPTheory.Paper14.conditional_bregman_kl_elimination_ennreal :
∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] (p₀ : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure p₀] {γt γ : Ω → ℝ},
  Measurable γt →
    Measurable γ →
      (∀ (z : Ω), 0 < γt z) →
        (∀ (z : Ω), 0 < γ z) →
          MeasureTheory.Integrable γt p₀ →
            MeasureTheory.Integrable γ p₀ →
              have αt := ∫ (z : Ω), γt z ∂p₀;
              have α := ∫ (z : Ω), γ z ∂p₀;
              have μt := p₀.withDensity fun z => ENNReal.ofReal (γt z / αt);
              have μ := p₀.withDensity fun z => ENNReal.ofReal (γ z / α);
              MeasureTheory.IsProbabilityMeasure μt ∧
                MeasureTheory.IsProbabilityMeasure μ ∧
                  InformationTheory.klDiv μt μ ≤
                    ENNReal.ofReal (1 / (2 * αt)) *
                      ∫⁻ (z : Ω), ENNReal.ofReal ((γt z - γ z) ^ 2 / min (γt z) (γ z)) ∂p₀
```

### `DPTheory.Paper14.pm1_sq` (`theorem`, L864)

```lean
theorem DPTheory.Paper14.pm1_sq :
∀ (b : Bool), DPTheory.Paper14.pm1 b ^ 2 = 1
```

### `DPTheory.Paper14.pm1_mul_self` (`theorem`, L867)

```lean
theorem DPTheory.Paper14.pm1_mul_self :
∀ (b : Bool), DPTheory.Paper14.pm1 b * DPTheory.Paper14.pm1 b = 1
```

### `DPTheory.Paper14.pm1_not` (`theorem`, L870)

```lean
theorem DPTheory.Paper14.pm1_not :
∀ (b : Bool), (DPTheory.Paper14.pm1 !b) = -DPTheory.Paper14.pm1 b
```

### `DPTheory.Paper14.abs_pm1` (`theorem`, L873)

```lean
theorem DPTheory.Paper14.abs_pm1 :
∀ (b : Bool), |DPTheory.Paper14.pm1 b| = 1
```

### `DPTheory.Paper14.sum_pm1_bool` (`theorem`, L876)

```lean
theorem DPTheory.Paper14.sum_pm1_bool :
∑ b, DPTheory.Paper14.pm1 b = 0
```

### `DPTheory.Paper14.unifSampleProb_pos` (`theorem`, L885)

```lean
theorem DPTheory.Paper14.unifSampleProb_pos :
∀ (d : ℕ), 0 < DPTheory.Paper14.unifSampleProb d
```

### `DPTheory.Paper14.sum_unifSampleProb` (`theorem`, L888)

```lean
theorem DPTheory.Paper14.sum_unifSampleProb :
∀ (d : ℕ), ∑ _xy, DPTheory.Paper14.unifSampleProb d = 1
```

### `DPTheory.Paper14.abs_walshX` (`theorem`, L910)

```lean
theorem DPTheory.Paper14.abs_walshX :
∀ {d : ℕ} (S : Finset (Fin d)) (x : Fin d → Bool), |DPTheory.Paper14.walshX S x| = 1
```

### `DPTheory.Paper14.abs_yWalsh` (`theorem`, L915)

```lean
theorem DPTheory.Paper14.abs_yWalsh :
∀ {d : ℕ} (S : Finset (Fin d)) (xy : DPTheory.Paper14.StaircaseSample d),
  |DPTheory.Paper14.yWalsh S xy| = 1
```

### `DPTheory.Paper14.walshX_mul` (`theorem`, L919)

```lean
theorem DPTheory.Paper14.walshX_mul :
∀ {d : ℕ} (S T : Finset (Fin d)) (x : Fin d → Bool),
  DPTheory.Paper14.walshX S x * DPTheory.Paper14.walshX T x =
    DPTheory.Paper14.walshX (symmDiff S T) x
```

### `DPTheory.Paper14.unifXExp_walshX` (`theorem`, L946)

```lean
theorem DPTheory.Paper14.unifXExp_walshX :
∀ {d : ℕ} (S : Finset (Fin d)),
  DPTheory.Paper14.unifXExp (DPTheory.Paper14.walshX S) = if S = ∅ then 1 else 0
```

### `DPTheory.Paper14.unifExp_yWalsh_zero` (`theorem`, L987)

```lean
theorem DPTheory.Paper14.unifExp_yWalsh_zero :
∀ {d : ℕ} (S : Finset (Fin d)), DPTheory.Paper14.unifExp (DPTheory.Paper14.yWalsh S) = 0
```

### `DPTheory.Paper14.unifExp_yWalsh_mul` (`theorem`, L996)

```lean
theorem DPTheory.Paper14.unifExp_yWalsh_mul :
∀ {d : ℕ} (S T : Finset (Fin d)),
  (DPTheory.Paper14.unifExp fun xy => DPTheory.Paper14.yWalsh S xy * DPTheory.Paper14.yWalsh T xy) =
    if S = T then 1 else 0
```

### `DPTheory.Paper14.bessel_yWalsh` (`theorem`, L1028)

```lean
theorem DPTheory.Paper14.bessel_yWalsh :
∀ {d : ℕ} (g : DPTheory.Paper14.StaircaseSample d → ℝ),
  ∑ S, DPTheory.Paper14.yFourier g S ^ 2 ≤ DPTheory.Paper14.unifExp fun xy => g xy ^ 2
```

### `DPTheory.Paper14.truncDensityRatio_zero` (`theorem`, L1134)

```lean
theorem DPTheory.Paper14.truncDensityRatio_zero :
∀ {d L : ℕ} (j : Fin L ↪ Fin d) (xy : DPTheory.Paper14.StaircaseSample d),
  DPTheory.Paper14.truncDensityRatio j 0 xy = 1
```

### `DPTheory.Paper14.truncDensityRatio_full` (`theorem`, L1138)

```lean
theorem DPTheory.Paper14.truncDensityRatio_full :
∀ {d L : ℕ} (j : Fin L ↪ Fin d) (xy : DPTheory.Paper14.StaircaseSample d),
  DPTheory.Paper14.truncDensityRatio j L xy =
    1 + DPTheory.Paper14.pm1 xy.2 * DPTheory.Paper14.staircaseFn j xy.1
```

### `DPTheory.Paper14.truncDensityRatio_bounds` (`theorem`, L1146)

```lean
theorem DPTheory.Paper14.truncDensityRatio_bounds :
∀ {d L : ℕ},
  1 ≤ L →
    ∀ (j : Fin L ↪ Fin d) (m : ℕ) (xy : DPTheory.Paper14.StaircaseSample d),
      1 / 2 ≤ DPTheory.Paper14.truncDensityRatio j m xy ∧
        DPTheory.Paper14.truncDensityRatio j m xy ≤ 3 / 2
```

### `DPTheory.Paper14.sum_truncProb` (`theorem`, L1176)

```lean
theorem DPTheory.Paper14.sum_truncProb :
∀ {d L : ℕ} (j : Fin L ↪ Fin d) (m : ℕ), ∑ xy, DPTheory.Paper14.truncProb j m xy = 1
```

### `DPTheory.Paper14.truncDensityRatio_prefix_congr` (`theorem`, L1199)

```lean
theorem DPTheory.Paper14.truncDensityRatio_prefix_congr :
∀ {d L : ℕ} {j₁ j₂ : Fin L ↪ Fin d} {m : ℕ},
  (∀ (a : Fin L), ↑a < m → j₁ a = j₂ a) →
    ∀ (xy : DPTheory.Paper14.StaircaseSample d),
      DPTheory.Paper14.truncDensityRatio j₁ m xy = DPTheory.Paper14.truncDensityRatio j₂ m xy
```

### `DPTheory.Paper14.truncDensityRatio_sub_eq` (`theorem`, L1213)

```lean
theorem DPTheory.Paper14.truncDensityRatio_sub_eq :
∀ {d L : ℕ} (j : Fin L ↪ Fin d) (m : ℕ) (xy : DPTheory.Paper14.StaircaseSample d),
  DPTheory.Paper14.truncDensityRatio j L xy - DPTheory.Paper14.truncDensityRatio j m xy =
    1 / (2 * ↑L) *
      ∑ s with m ≤ ↑s, DPTheory.Paper14.yWalsh (DPTheory.Paper14.prefixSet j (↑s + 1)) xy
```

### `DPTheory.Paper14.staircase_packing_last_coord` (`theorem`, L1237)

```lean
theorem DPTheory.Paper14.staircase_packing_last_coord :
∀ {d L : ℕ} (hL : 1 ≤ L) (h : (Fin d → Bool) → ℝ) {j₁ j₂ : Fin L ↪ Fin d},
  (∀ (a : Fin L), ↑a < L - 1 → j₁ a = j₂ a) →
    j₁ ⟨L - 1, ⋯⟩ ≠ j₂ ⟨L - 1, ⋯⟩ →
      DPTheory.Paper14.excessSqRisk h j₁ < 1 / (8 * ↑L ^ 2) →
        DPTheory.Paper14.excessSqRisk h j₂ < 1 / (8 * ↑L ^ 2) → False
```

### `DPTheory.Paper14.ceilDiv_pos` (`theorem`, L1346)

```lean
theorem DPTheory.Paper14.ceilDiv_pos :
∀ {L k : ℕ}, 1 ≤ L → 1 ≤ k → 1 ≤ DPTheory.Paper14.ceilDiv L k
```

### `DPTheory.Paper14.ceilDiv_le` (`theorem`, L1350)

```lean
theorem DPTheory.Paper14.ceilDiv_le :
∀ {L k : ℕ}, 1 ≤ k → DPTheory.Paper14.ceilDiv L k ≤ L
```

### `DPTheory.Paper14.progTrunc_last_lt` (`theorem`, L1360)

```lean
theorem DPTheory.Paper14.progTrunc_last_lt :
∀ {L k : ℕ}, 1 ≤ L → 1 ≤ k → DPTheory.Paper14.progTrunc L k k < L
```

### `DPTheory.Paper14.progTrunc_step` (`theorem`, L1369)

```lean
theorem DPTheory.Paper14.progTrunc_step :
∀ {L k t : ℕ},
  1 ≤ L →
    1 ≤ k →
      DPTheory.Paper14.progTrunc L k (t + 1) + 1 - DPTheory.Paper14.progTrunc L k t =
        DPTheory.Paper14.ceilDiv L k
```

### `DPTheory.Paper14.progTrunc_eq_zero_of_eq` (`theorem`, L1376)

```lean
theorem DPTheory.Paper14.progTrunc_eq_zero_of_eq :
∀ {L : ℕ}, 1 ≤ L → ∀ (t : ℕ), DPTheory.Paper14.progTrunc L L t = 0
```

### `DPTheory.Paper14.avg_extSet_suffixSet` (`theorem`, L1466)

```lean
theorem DPTheory.Paper14.avg_extSet_suffixSet :
∀ {d L m₀ ℓ : ℕ},
  L ≤ d →
    ∀ (hm₀ : m₀ ≤ L),
      m₀ ≤ ℓ →
        ℓ < L →
          ∀ (pref : Fin m₀ ↪ Fin d) (F : Finset (Fin d) → ℝ),
            have R := Finset.univ \ Finset.image (⇑pref) Finset.univ;
            have s := ℓ + 1 - m₀;
            (↑(DPTheory.Paper14.extSet hm₀ pref).card)⁻¹ *
                ∑ j ∈ DPTheory.Paper14.extSet hm₀ pref, F (DPTheory.Paper14.suffixSet j m₀ ℓ) =
              (↑((d - m₀).choose s))⁻¹ * ∑ S ∈ Finset.powersetCard s R, F S
```

### `DPTheory.Paper14.inv_choose_sum_le_three_halves` (`theorem`, L1643)

```lean
theorem DPTheory.Paper14.inv_choose_sum_le_three_halves :
∀ {d L k t : ℕ},
  2 ≤ L →
    4 * L ≤ d →
      1 ≤ k →
        k ≤ L →
          t < k →
            have q := DPTheory.Paper14.ceilDiv L k;
            have m₀ := DPTheory.Paper14.progTrunc L k t;
            ∑ s ∈ Finset.Icc q (L - m₀), 1 / ↑((d - m₀).choose s) ≤ 3 / 2 / ↑((d - m₀).choose q)
```

### `DPTheory.Paper14.weighted_parseval_fourier_contraction_round` (`theorem`, L1743)

```lean
theorem DPTheory.Paper14.weighted_parseval_fourier_contraction_round :
∀ {d L k t : ℕ} (hL : 2 ≤ L),
  4 * L ≤ d →
    ∀ (hk1 : 1 ≤ k),
      k ≤ L →
        ∀ (ht : t < k) (pref : Fin (DPTheory.Paper14.progTrunc L k t) ↪ Fin d)
          (g : DPTheory.Paper14.StaircaseSample d → ℝ),
          have q := DPTheory.Paper14.ceilDiv L k;
          let m₀ := DPTheory.Paper14.progTrunc L k t;
          have m₁ := DPTheory.Paper14.progTrunc L k (t + 1);
          have hm₀ := ⋯;
          (↑(DPTheory.Paper14.extSet hm₀ pref).card)⁻¹ *
              ∑ j ∈ DPTheory.Paper14.extSet hm₀ pref,
                (DPTheory.Paper14.unifExp fun xy =>
                    g xy *
                      (DPTheory.Paper14.truncDensityRatio j L xy -
                        DPTheory.Paper14.truncDensityRatio j m₁ xy)) ^
                  2 ≤
            3 / (8 * ↑L ^ 2 * ↑((d - m₀).choose q)) * DPTheory.Paper14.unifExp fun xy => g xy ^ 2
```

### `DPTheory.Paper14.weighted_parseval_fourier_contraction` (`theorem`, L1959)

```lean
theorem DPTheory.Paper14.weighted_parseval_fourier_contraction :
∀ {d L k t : ℕ} (hL : 2 ≤ L),
  4 * L ≤ d →
    ∀ (hk1 : 1 ≤ k),
      k ≤ L →
        ∀ (ht : t < k) (pref : Fin (DPTheory.Paper14.progTrunc L k t) ↪ Fin d)
          (g : DPTheory.Paper14.StaircaseSample d → ℝ),
          have q := DPTheory.Paper14.ceilDiv L k;
          let m₀ := DPTheory.Paper14.progTrunc L k t;
          have m₁ := DPTheory.Paper14.progTrunc L k (t + 1);
          have hm₀ := ⋯;
          (↑(DPTheory.Paper14.extSet hm₀ pref).card)⁻¹ *
              ∑ j ∈ DPTheory.Paper14.extSet hm₀ pref,
                (DPTheory.Paper14.unifExp fun xy =>
                    g xy *
                      (DPTheory.Paper14.truncDensityRatio j L xy -
                        DPTheory.Paper14.truncDensityRatio j m₁ xy)) ^
                  2 ≤
            3 / (8 * ↑L ^ 2 * ↑((d - DPTheory.Paper14.progTrunc L k (k - 1)).choose q)) *
              DPTheory.Paper14.unifExp fun xy => g xy ^ 2
```

### `DPTheory.Paper14.channelMix_apply` (`theorem`, L2007)

```lean
theorem DPTheory.Paper14.channelMix_apply :
∀ {𝒳 : Type u_1} {𝒵 : Type u_2} [inst : Fintype 𝒳] [inst_1 : MeasurableSpace 𝒵] (P : 𝒳 → ℝ)
  (Q : 𝒳 → MeasureTheory.Measure 𝒵) (s : Set 𝒵),
  (DPTheory.Paper14.channelMix P Q) s = ∑ x, ENNReal.ofReal (P x) * (Q x) s
```

### `DPTheory.Paper14.isProbabilityMeasure_channelMix` (`theorem`, L2022)

```lean
theorem DPTheory.Paper14.isProbabilityMeasure_channelMix :
∀ {𝒳 : Type u_1} {𝒵 : Type u_2} [inst : Fintype 𝒳] [inst_1 : MeasurableSpace 𝒵] {P : 𝒳 → ℝ},
  (∀ (x : 𝒳), 0 ≤ P x) →
    ∑ x, P x = 1 →
      ∀ (Q : 𝒳 → MeasureTheory.Measure 𝒵) [∀ (x : 𝒳), MeasureTheory.IsProbabilityMeasure (Q x)],
        MeasureTheory.IsProbabilityMeasure (DPTheory.Paper14.channelMix P Q)
```

### `DPTheory.Paper14.channelMix_toReal` (`theorem`, L2031)

```lean
theorem DPTheory.Paper14.channelMix_toReal :
∀ {𝒳 : Type u_1} {𝒵 : Type u_2} [inst : Fintype 𝒳] [inst_1 : MeasurableSpace 𝒵] {P : 𝒳 → ℝ},
  (∀ (x : 𝒳), 0 ≤ P x) →
    ∀ (Q : 𝒳 → MeasureTheory.Measure 𝒵) [∀ (x : 𝒳), MeasureTheory.IsProbabilityMeasure (Q x)]
      (s : Set 𝒵), ((DPTheory.Paper14.channelMix P Q) s).toReal = ∑ x, P x * ((Q x) s).toReal
```

### `DPTheory.Paper14.channelMix_withDensity` (`theorem`, L2076)

```lean
theorem DPTheory.Paper14.channelMix_withDensity :
∀ {𝒳 : Type u_1} {𝒵 : Type u_2} [inst : Fintype 𝒳] [inst_1 : MeasurableSpace 𝒵]
  (ν : MeasureTheory.Measure 𝒵) {P : 𝒳 → ℝ},
  (∀ (x : 𝒳), 0 ≤ P x) →
    ∀ {r : 𝒳 → 𝒵 → ℝ},
      (∀ (x : 𝒳), Measurable (r x)) →
        (∀ (x : 𝒳) (z : 𝒵), 0 ≤ r x z) →
          (DPTheory.Paper14.channelMix P fun x => ν.withDensity fun z => ENNReal.ofReal (r x z)) =
            ν.withDensity fun z => ENNReal.ofReal (∑ x, P x * r x z)
```

### `DPTheory.Paper14.one_sided_clip_approx_ldp` (`theorem`, L2117)

```lean
theorem DPTheory.Paper14.one_sided_clip_approx_ldp :
∀ {𝒳 : Type u_1} {𝒵 : Type u_2} [inst : Fintype 𝒳] [inst_1 : MeasurableSpace 𝒵] (P₀ : 𝒳 → ℝ),
  (∀ (x : 𝒳), 0 < P₀ x) →
    ∑ x, P₀ x = 1 →
      ∀ (Q : 𝒳 → MeasureTheory.Measure 𝒵) [∀ (x : 𝒳), MeasureTheory.IsProbabilityMeasure (Q x)]
        {ε δ : ℝ},
        0 < ε →
          0 ≤ δ →
            DPTheory.ApproxDP Q (fun x x_1 => True) ε δ →
              have ν := DPTheory.Paper14.channelMix P₀ Q;
              ∃ r,
                (∀ (x : 𝒳), Measurable (r x)) ∧
                  (∀ (x : 𝒳) (z : 𝒵), Real.exp (-ε) ≤ r x z ∧ r x z ≤ Real.exp ε) ∧
                    (∀ (x : 𝒳),
                        MeasureTheory.IsProbabilityMeasure
                          (ν.withDensity fun z => ENNReal.ofReal (r x z))) ∧
                      DPTheory.PureDP (fun x => ν.withDensity fun z => ENNReal.ofReal (r x z))
                          (fun x x_1 => True) (2 * ε) ∧
                        ∀ (x : 𝒳),
                          DPTheory.tvProb (Q x) (ν.withDensity fun z => ENNReal.ofReal (r x z)) ≤ δ
```

### `DPTheory.Paper14.measurable_channelMix` (`theorem`, L2387)

```lean
theorem DPTheory.Paper14.measurable_channelMix :
∀ {ℋ : Type u_1} {𝒳 : Type u_2} {𝒵 : Type u_3} [inst : MeasurableSpace ℋ] [inst_1 : Fintype 𝒳]
  [inst_2 : MeasurableSpace 𝒵] {P : 𝒳 → ℝ} (Q : ℋ → 𝒳 → MeasureTheory.Measure 𝒵),
  (∀ (x : 𝒳), Measurable fun h => Q h x) → Measurable fun h => DPTheory.Paper14.channelMix P (Q h)
```

### `DPTheory.Paper14.one_sided_clip_approx_ldp_kernel` (`theorem`, L2399)

```lean
theorem DPTheory.Paper14.one_sided_clip_approx_ldp_kernel :
∀ {ℋ : Type u_1} {𝒳 : Type u_2} {𝒵 : Type u_3} [inst : MeasurableSpace ℋ] [inst_1 : Fintype 𝒳]
  [inst_2 : MeasurableSpace 𝒵] [MeasurableSpace.CountablyGenerated 𝒵] (P₀ : 𝒳 → ℝ),
  (∀ (x : 𝒳), 0 < P₀ x) →
    ∑ x, P₀ x = 1 →
      ∀ (Q : ℋ → 𝒳 → MeasureTheory.Measure 𝒵),
        (∀ (x : 𝒳), Measurable fun h => Q h x) →
          ∀ [∀ (h : ℋ) (x : 𝒳), MeasureTheory.IsProbabilityMeasure (Q h x)] {ε δ : ℝ},
            0 < ε →
              0 ≤ δ →
                (∀ (h : ℋ), DPTheory.ApproxDP (Q h) (fun x x_1 => True) ε δ) →
                  have ν := fun h => DPTheory.Paper14.channelMix P₀ (Q h);
                  ∃ r,
                    (∀ (x : 𝒳), Measurable (Function.uncurry (r x))) ∧
                      (∀ (x : 𝒳),
                          Measurable fun h => (ν h).withDensity fun z => ENNReal.ofReal (r x h z)) ∧
                        (∀ (x : 𝒳) (h : ℋ) (z : 𝒵),
                            Real.exp (-ε) ≤ r x h z ∧ r x h z ≤ Real.exp ε) ∧
                          (∀ (h : ℋ) (x : 𝒳),
                              MeasureTheory.IsProbabilityMeasure
                                ((ν h).withDensity fun z => ENNReal.ofReal (r x h z))) ∧
                            (∀ (h : ℋ),
                                DPTheory.PureDP
                                  (fun x => (ν h).withDensity fun z => ENNReal.ofReal (r x h z))
                                  (fun x x_1 => True) (2 * ε)) ∧
                              ∀ (h : ℋ) (x : 𝒳),
                                DPTheory.tvProb (Q h x)
                                    ((ν h).withDensity fun z => ENNReal.ofReal (r x h z)) ≤
                                  δ
```

### `DPTheory.Paper14.single_user_pure_ldp_contraction` (`theorem`, L2702)

```lean
theorem DPTheory.Paper14.single_user_pure_ldp_contraction :
∀ {𝒳 : Type u_1} {𝒵 : Type u_2} {ι : Type u_3} [inst : Fintype 𝒳] [inst_1 : MeasurableSpace 𝒵]
  (p₀ : MeasureTheory.Measure 𝒵) [MeasureTheory.IsProbabilityMeasure p₀] (P₀ : 𝒳 → ℝ),
  (∀ (x : 𝒳), 0 < P₀ x) →
    ∑ x, P₀ x = 1 →
      ∀ {J_set : Finset ι},
        J_set.Nonempty →
          ∀ (P_full P_trunc : ι → 𝒳 → ℝ),
            (∀ (j : ι) (x : 𝒳), 0 ≤ P_full j x) →
              (∀ (j : ι), ∑ x, P_full j x = 1) →
                (∀ (j : ι) (x : 𝒳), 0 ≤ P_trunc j x) →
                  (∀ (j : ι), ∑ x, P_trunc j x = 1) →
                    ∀ {ρ κ αt_min ε : ℝ},
                      0 ≤ ρ →
                        0 ≤ κ →
                          0 < αt_min →
                            0 ≤ ε →
                              (∀ (j : ι) (x : 𝒳), ρ * P₀ x ≤ P_full j x) →
                                (∀ (j : ι) (x : 𝒳), ρ * P₀ x ≤ P_trunc j x) →
                                  (∀ (g : 𝒳 → ℝ),
                                      (↑J_set.card)⁻¹ *
                                          ∑ j ∈ J_set, (∑ x, g x * (P_full j x - P_trunc j x)) ^ 2 ≤
                                        κ * ∑ x, P₀ x * g x ^ 2) →
                                    ∀ (c : 𝒵 → 𝒳 → ℝ),
                                      (∀ (x : 𝒳), Measurable fun z => c z x) →
                                        (∀ (z : 𝒵) (x : 𝒳),
                                            Real.exp (-ε) ≤ c z x ∧ c z x ≤ Real.exp ε) →
                                          (∀ (z : 𝒵), ∑ x, P₀ x * c z x = 1) →
                                            (∀ j ∈ J_set,
                                                αt_min ≤ ∫ (z : 𝒵), ∑ x, P_trunc j x * c z x ∂p₀) →
                                              have γt := fun j z => ∑ x, P_trunc j x * c z x;
                                              have γ := fun j z => ∑ x, P_full j x * c z x;
                                              have αt := fun j => ∫ (z : 𝒵), γt j z ∂p₀;
                                              have α := fun j => ∫ (z : 𝒵), γ j z ∂p₀;
                                              have μt := fun j =>
                                                p₀.withDensity fun z =>
                                                  ENNReal.ofReal (γt j z / αt j);
                                              have μ := fun j =>
                                                p₀.withDensity fun z =>
                                                  ENNReal.ofReal (γ j z / α j);
                                              (↑J_set.card)⁻¹ *
                                                  ∑ j ∈ J_set,
                                                    (InformationTheory.klDiv (μt j) (μ j)).toReal ≤
                                                κ / (2 * αt_min * max ρ (Real.exp (-ε))) *
                                                  (Real.exp (-ε) * (Real.exp ε - 1) ^ 2)
```

### `DPTheory.Paper14.single_user_approx_ldp_sinh_contraction` (`theorem`, L2859)

```lean
theorem DPTheory.Paper14.single_user_approx_ldp_sinh_contraction :
∀ {𝒵 : Type u_1} [inst : MeasurableSpace 𝒵] (ν : MeasureTheory.Measure 𝒵)
  [MeasureTheory.IsProbabilityMeasure ν] {d L k t : ℕ} (hL : 2 ≤ L),
  4 * L ≤ d →
    ∀ (hk1 : 1 ≤ k),
      k ≤ L →
        ∀ (ht : t < k) (pref : Fin (DPTheory.Paper14.progTrunc L k t) ↪ Fin d) {ε : ℝ},
          0 ≤ ε →
            ∀ {r : DPTheory.Paper14.StaircaseSample d → 𝒵 → ℝ},
              (∀ (xy : DPTheory.Paper14.StaircaseSample d), Measurable (r xy)) →
                (∀ (xy : DPTheory.Paper14.StaircaseSample d) (z : 𝒵),
                    Real.exp (-ε) ≤ r xy z ∧ r xy z ≤ Real.exp ε) →
                  (∀ (xy : DPTheory.Paper14.StaircaseSample d),
                      MeasureTheory.IsProbabilityMeasure
                        (ν.withDensity fun z => ENNReal.ofReal (r xy z))) →
                    have q := DPTheory.Paper14.ceilDiv L k;
                    let m₀ := DPTheory.Paper14.progTrunc L k t;
                    have m₁ := DPTheory.Paper14.progTrunc L k (t + 1);
                    have hm₀ := ⋯;
                    have Qt := fun xy => ν.withDensity fun z => ENNReal.ofReal (r xy z);
                    (↑(DPTheory.Paper14.extSet hm₀ pref).card)⁻¹ *
                        ∑ j ∈ DPTheory.Paper14.extSet hm₀ pref,
                          (InformationTheory.klDiv
                              (DPTheory.Paper14.channelMix (DPTheory.Paper14.truncProb j m₁) Qt)
                              (DPTheory.Paper14.channelMix (DPTheory.Paper14.truncProb j L)
                                Qt)).toReal ≤
                      3 * Real.sinh (ε / 2) ^ 2 /
                        (2 * ↑L ^ 2 * ↑((d - DPTheory.Paper14.progTrunc L k (k - 1)).choose q))
```

### `DPTheory.Paper14.klDiv_map_measurableEquiv` (`theorem`, L3120)

```lean
theorem DPTheory.Paper14.klDiv_map_measurableEquiv :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace α] [inst_1 : MeasurableSpace β]
  (μ ν : MeasureTheory.Measure α) [MeasureTheory.IsFiniteMeasure μ]
  [MeasureTheory.IsFiniteMeasure ν] (e : α ≃ᵐ β),
  InformationTheory.klDiv (MeasureTheory.Measure.map (⇑e) μ) (MeasureTheory.Measure.map (⇑e) ν) =
    InformationTheory.klDiv μ ν
```

### `DPTheory.Paper14.tvProb_map_measurableEquiv` (`theorem`, L3131)

```lean
theorem DPTheory.Paper14.tvProb_map_measurableEquiv :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace α] [inst_1 : MeasurableSpace β]
  (μ ν : MeasureTheory.Measure α) [MeasureTheory.IsProbabilityMeasure μ]
  [MeasureTheory.IsProbabilityMeasure ν] (e : α ≃ᵐ β),
  DPTheory.tvProb (MeasureTheory.Measure.map (⇑e) μ) (MeasureTheory.Measure.map (⇑e) ν) =
    DPTheory.tvProb μ ν
```

### `DPTheory.Paper14.adaptivePi_congr` (`theorem`, L3146)

```lean
theorem DPTheory.Paper14.adaptivePi_congr :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β]
  {κ₁ κ₂ : (j : ℕ) → α → ProbabilityTheory.Kernel (Fin j → β) β} (m : ℕ) (x : α),
  (∀ j < m, κ₁ j x = κ₂ j x) → DPTheory.adaptivePi κ₁ m x = DPTheory.adaptivePi κ₂ m x
```

### `DPTheory.Paper14.measurable_measure_pi` (`theorem`, L3157)

```lean
theorem DPTheory.Paper14.measurable_measure_pi :
∀ {α : Type u_1} {n : ℕ} {β : Fin n → Type u_2} [inst : MeasurableSpace α]
  [inst_1 : (i : Fin n) → MeasurableSpace (β i)]
  (K : (i : Fin n) → α → MeasureTheory.Measure (β i)),
  (∀ (i : Fin n), Measurable (K i)) →
    ∀ [∀ (i : Fin n) (a : α), MeasureTheory.IsProbabilityMeasure (K i a)],
      Measurable fun a => MeasureTheory.Measure.pi fun i => K i a
```

### `DPTheory.Paper14.instIsMarkovKernelPiKernel` (`theorem`, L3202)

```lean
theorem DPTheory.Paper14.instIsMarkovKernelPiKernel :
∀ {α : Type u_1} {n : ℕ} {β : Fin n → Type u_2} [inst : MeasurableSpace α]
  [inst_1 : (i : Fin n) → MeasurableSpace (β i)]
  (K : (i : Fin n) → ProbabilityTheory.Kernel α (β i))
  [inst_2 : ∀ (i : Fin n), ProbabilityTheory.IsMarkovKernel (K i)],
  ProbabilityTheory.IsMarkovKernel (DPTheory.Paper14.piKernel K)
```

### `DPTheory.Paper14.piKernel_apply` (`theorem`, L3208)

```lean
theorem DPTheory.Paper14.piKernel_apply :
∀ {α : Type u_1} {n : ℕ} {β : Fin n → Type u_2} [inst : MeasurableSpace α]
  [inst_1 : (i : Fin n) → MeasurableSpace (β i)]
  (K : (i : Fin n) → ProbabilityTheory.Kernel α (β i))
  [inst_2 : ∀ (i : Fin n), ProbabilityTheory.IsMarkovKernel (K i)] (a : α),
  (DPTheory.Paper14.piKernel K) a = MeasureTheory.Measure.pi fun i => (K i) a
```

### `DPTheory.Paper14.measurable_klDiv_kernel` (`theorem`, L3214)

```lean
theorem DPTheory.Paper14.measurable_klDiv_kernel :
∀ {α : Type u_1} {γ : Type u_2} [inst : MeasurableSpace α] [inst_1 : MeasurableSpace γ]
  [MeasurableSpace.CountableOrCountablyGenerated α γ] (κ η : ProbabilityTheory.Kernel α γ)
  [ProbabilityTheory.IsMarkovKernel κ] [ProbabilityTheory.IsMarkovKernel η],
  Measurable fun a => InformationTheory.klDiv (κ a) (η a)
```

### `DPTheory.Paper14.klDiv_compProd_right_eq_lintegral` (`theorem`, L3241)

```lean
theorem DPTheory.Paper14.klDiv_compProd_right_eq_lintegral :
∀ {α : Type u_1} {γ : Type u_2} [inst : MeasurableSpace α] [inst_1 : MeasurableSpace γ]
  [MeasurableSpace.CountableOrCountablyGenerated α γ] (μ : MeasureTheory.Measure α)
  [MeasureTheory.IsFiniteMeasure μ] (κ η : ProbabilityTheory.Kernel α γ)
  [ProbabilityTheory.IsMarkovKernel κ] [ProbabilityTheory.IsMarkovKernel η],
  InformationTheory.klDiv (μ.compProd κ) (μ.compProd η) =
    ∫⁻ (a : α), InformationTheory.klDiv (κ a) (η a) ∂μ
```

### `DPTheory.Paper14.klDiv_adaptivePi_eq_sum_lintegral` (`theorem`, L3285)

```lean
theorem DPTheory.Paper14.klDiv_adaptivePi_eq_sum_lintegral :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] [MeasurableSpace.CountablyGenerated β]
  (κ₁ κ₂ : (j : ℕ) → α → ProbabilityTheory.Kernel (Fin j → β) β)
  [∀ (j : ℕ) (x : α), ProbabilityTheory.IsMarkovKernel (κ₁ j x)]
  [∀ (j : ℕ) (x : α), ProbabilityTheory.IsMarkovKernel (κ₂ j x)] (k : ℕ) (x y : α),
  InformationTheory.klDiv (DPTheory.adaptivePi κ₁ k x) (DPTheory.adaptivePi κ₂ k y) =
    ∑ t,
      ∫⁻ (h : Fin ↑t → β),
        InformationTheory.klDiv ((κ₁ (↑t) x) h) ((κ₂ (↑t) y) h) ∂DPTheory.adaptivePi κ₁ (↑t) x
```

### `DPTheory.Paper14.tvProb_compProd_le_bound` (`theorem`, L3305)

```lean
theorem DPTheory.Paper14.tvProb_compProd_le_bound :
∀ {α : Type u_1} {γ : Type u_2} [inst : MeasurableSpace α] [inst_1 : MeasurableSpace γ]
  (μ ν : MeasureTheory.Measure α) [MeasureTheory.IsProbabilityMeasure μ]
  [MeasureTheory.IsProbabilityMeasure ν] (κ η : ProbabilityTheory.Kernel α γ)
  [ProbabilityTheory.IsMarkovKernel κ] [ProbabilityTheory.IsMarkovKernel η] {b : α → ℝ},
  MeasureTheory.Integrable b μ →
    (∀ (a : α), DPTheory.tvProb (κ a) (η a) ≤ b a) →
      DPTheory.tvProb (μ.compProd κ) (ν.compProd η) ≤ DPTheory.tvProb μ ν + ∫ (a : α), b a ∂μ
```

### `DPTheory.Paper14.tvProb_adaptivePi_le_bound` (`theorem`, L3361)

```lean
theorem DPTheory.Paper14.tvProb_adaptivePi_le_bound :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β]
  (κ₁ κ₂ : (j : ℕ) → α → ProbabilityTheory.Kernel (Fin j → β) β)
  [∀ (j : ℕ) (x : α), ProbabilityTheory.IsMarkovKernel (κ₁ j x)]
  [∀ (j : ℕ) (x : α), ProbabilityTheory.IsMarkovKernel (κ₂ j x)] (k : ℕ) (x y : α)
  (b : (t : ℕ) → (Fin t → β) → ℝ),
  (∀ t < k, MeasureTheory.Integrable (b t) (DPTheory.adaptivePi κ₁ t x)) →
    (∀ t < k, ∀ (h : Fin t → β), DPTheory.tvProb ((κ₁ t x) h) ((κ₂ t y) h) ≤ b t h) →
      DPTheory.tvProb (DPTheory.adaptivePi κ₁ k x) (DPTheory.adaptivePi κ₂ k y) ≤
        ∑ t, ∫ (h : Fin ↑t → β), b (↑t) h ∂DPTheory.adaptivePi κ₁ (↑t) x
```

### `DPTheory.Paper14.measurable_transcriptPrefix` (`theorem`, L3400)

```lean
theorem DPTheory.Paper14.measurable_transcriptPrefix :
∀ {k t : ℕ} {β : Type u_1} [inst : MeasurableSpace β] (ht : t ≤ k),
  Measurable (DPTheory.Paper14.transcriptPrefix t ht)
```

### `DPTheory.Paper14.lintegral_pi_prod_fin` (`theorem`, L3404)

```lean
theorem DPTheory.Paper14.lintegral_pi_prod_fin :
∀ {n : ℕ} {E : Fin n → Type u_1} [inst : (i : Fin n) → MeasurableSpace (E i)]
  (μ : (i : Fin n) → MeasureTheory.Measure (E i)) [∀ (i : Fin n), MeasureTheory.SigmaFinite (μ i)]
  {f : (i : Fin n) → E i → ENNReal},
  (∀ (i : Fin n), Measurable (f i)) →
    ∫⁻ (x : (i : Fin n) → E i), ∏ i, f i (x i) ∂MeasureTheory.Measure.pi μ =
      ∏ i, ∫⁻ (y : E i), f i y ∂μ i
```

### `DPTheory.Paper14.BlackboardProtocol.transcriptPrefix_execPrefix` (`theorem`, L3474)

```lean
theorem DPTheory.Paper14.BlackboardProtocol.transcriptPrefix_execPrefix :
∀ {n k : ℕ} {𝒳 : Type u_1} {ℛ : Type u_2} {𝒵 : Type u_3} [inst : MeasurableSpace ℛ]
  [inst_1 : MeasurableSpace 𝒵] (prot : DPTheory.Paper14.BlackboardProtocol n k 𝒳 ℛ 𝒵) (m t : ℕ)
  (hm : m ≤ k) (htm : t ≤ m) (x : Fin n → 𝒳) (r : Fin n → ℛ),
  DPTheory.Paper14.transcriptPrefix t htm (prot.execPrefix m hm x r) = prot.execPrefix t ⋯ x r
```

### `DPTheory.Paper14.BlackboardProtocol.execPrefix_eq_iff` (`theorem`, L3493)

```lean
theorem DPTheory.Paper14.BlackboardProtocol.execPrefix_eq_iff :
∀ {n k : ℕ} {𝒳 : Type u_1} {ℛ : Type u_2} {𝒵 : Type u_3} [inst : MeasurableSpace ℛ]
  [inst_1 : MeasurableSpace 𝒵] (prot : DPTheory.Paper14.BlackboardProtocol n k 𝒳 ℛ 𝒵) (t : ℕ)
  (ht : t ≤ k) (x : Fin n → 𝒳) (r : Fin n → ℛ) (z : Fin t → Fin n → 𝒵),
  prot.execPrefix t ht x r = z ↔ ∀ (i : Fin n), prot.compat i t ht z (x i) (r i)
```

### `DPTheory.Paper14.BlackboardProtocol.execPrefix_measurable` (`theorem`, L3550)

```lean
theorem DPTheory.Paper14.BlackboardProtocol.execPrefix_measurable :
∀ {n k : ℕ} {𝒳 : Type u_1} {ℛ : Type u_2} {𝒵 : Type u_3} [inst : MeasurableSpace ℛ]
  [inst_1 : MeasurableSpace 𝒵] (prot : DPTheory.Paper14.BlackboardProtocol n k 𝒳 ℛ 𝒵) (t : ℕ)
  (ht : t ≤ k) (x : Fin n → 𝒳), Measurable (prot.execPrefix t ht x)
```

### `DPTheory.Paper14.BlackboardProtocol.execFull_measurable` (`theorem`, L3561)

```lean
theorem DPTheory.Paper14.BlackboardProtocol.execFull_measurable :
∀ {n k : ℕ} {𝒳 : Type u_1} {ℛ : Type u_2} {𝒵 : Type u_3} [inst : MeasurableSpace ℛ]
  [inst_1 : MeasurableSpace 𝒵] (prot : DPTheory.Paper14.BlackboardProtocol n k 𝒳 ℛ 𝒵)
  (x : Fin n → 𝒳), Measurable (prot.execFull x)
```

### `DPTheory.Paper14.BlackboardProtocol.instIsProbabilityMeasureTranscriptMeasure` (`theorem`, L3571)

```lean
theorem DPTheory.Paper14.BlackboardProtocol.instIsProbabilityMeasureTranscriptMeasure :
∀ {n k : ℕ} {𝒳 : Type u_1} {ℛ : Type u_2} {𝒵 : Type u_3} [inst : MeasurableSpace ℛ]
  [inst_1 : MeasurableSpace 𝒵] (prot : DPTheory.Paper14.BlackboardProtocol n k 𝒳 ℛ 𝒵)
  (x : Fin n → 𝒳), MeasureTheory.IsProbabilityMeasure (prot.transcriptMeasure x)
```

### `DPTheory.Paper14.BlackboardProtocol.instIsProbabilityMeasurePrefixMeasure` (`theorem`, L3586)

```lean
theorem DPTheory.Paper14.BlackboardProtocol.instIsProbabilityMeasurePrefixMeasure :
∀ {n k : ℕ} {𝒳 : Type u_1} {ℛ : Type u_2} {𝒵 : Type u_3} [inst : MeasurableSpace ℛ]
  [inst_1 : MeasurableSpace 𝒵] (prot : DPTheory.Paper14.BlackboardProtocol n k 𝒳 ℛ 𝒵) (t : ℕ)
  (ht : t ≤ k) (x : Fin n → 𝒳), MeasureTheory.IsProbabilityMeasure (prot.prefixMeasure t ht x)
```

### `DPTheory.Paper14.BlackboardProtocol.prefixMeasure_eq_map` (`theorem`, L3591)

```lean
theorem DPTheory.Paper14.BlackboardProtocol.prefixMeasure_eq_map :
∀ {n k : ℕ} {𝒳 : Type u_1} {ℛ : Type u_2} {𝒵 : Type u_3} [inst : MeasurableSpace ℛ]
  [inst_1 : MeasurableSpace 𝒵] (prot : DPTheory.Paper14.BlackboardProtocol n k 𝒳 ℛ 𝒵) (t : ℕ)
  (ht : t ≤ k) (x : Fin n → 𝒳),
  prot.prefixMeasure t ht x =
    MeasureTheory.Measure.map (DPTheory.Paper14.transcriptPrefix t ht) (prot.transcriptMeasure x)
```

### `DPTheory.Paper14.BlackboardProtocol.prod_prob_sum` (`theorem`, L3611)

```lean
theorem DPTheory.Paper14.BlackboardProtocol.prod_prob_sum :
∀ {n : ℕ} {𝒳 : Type u_1} [inst : Fintype 𝒳] {P : 𝒳 → ℝ}, ∑ x, P x = 1 → ∑ x, ∏ i, P (x i) = 1
```

### `DPTheory.Paper14.BlackboardProtocol.isProbabilityMeasure_transcriptLaw` (`theorem`, L3616)

```lean
theorem DPTheory.Paper14.BlackboardProtocol.isProbabilityMeasure_transcriptLaw :
∀ {n k : ℕ} {𝒳 : Type u_1} {ℛ : Type u_2} {𝒵 : Type u_3} [inst : MeasurableSpace ℛ]
  [inst_1 : MeasurableSpace 𝒵] [inst_2 : Fintype 𝒳]
  (prot : DPTheory.Paper14.BlackboardProtocol n k 𝒳 ℛ 𝒵) {P : 𝒳 → ℝ},
  (∀ (x : 𝒳), 0 ≤ P x) → ∑ x, P x = 1 → MeasureTheory.IsProbabilityMeasure (prot.transcriptLaw P)
```

### `DPTheory.Paper14.BlackboardProtocol.isProbabilityMeasure_prefixLaw` (`theorem`, L3622)

```lean
theorem DPTheory.Paper14.BlackboardProtocol.isProbabilityMeasure_prefixLaw :
∀ {n k : ℕ} {𝒳 : Type u_1} {ℛ : Type u_2} {𝒵 : Type u_3} [inst : MeasurableSpace ℛ]
  [inst_1 : MeasurableSpace 𝒵] [inst_2 : Fintype 𝒳]
  (prot : DPTheory.Paper14.BlackboardProtocol n k 𝒳 ℛ 𝒵) (t : ℕ) (ht : t ≤ k) {P : 𝒳 → ℝ},
  (∀ (x : 𝒳), 0 ≤ P x) → ∑ x, P x = 1 → MeasureTheory.IsProbabilityMeasure (prot.prefixLaw t ht P)
```

### `DPTheory.Paper14.BlackboardProtocol.isProbabilityMeasure_jointStepMeasure` (`theorem`, L3636)

```lean
theorem DPTheory.Paper14.BlackboardProtocol.isProbabilityMeasure_jointStepMeasure :
∀ {n k : ℕ} {𝒳 : Type u_1} {ℛ : Type u_2} {𝒵 : Type u_3} [inst : MeasurableSpace ℛ]
  [inst_1 : MeasurableSpace 𝒵] [inst_2 : Fintype 𝒳]
  (prot : DPTheory.Paper14.BlackboardProtocol n k 𝒳 ℛ 𝒵) {P₀ : 𝒳 → ℝ},
  (∀ (x : 𝒳), 0 ≤ P₀ x) →
    ∑ x, P₀ x = 1 →
      ∀ (t : ℕ) (ht : t < k) (i : Fin n),
        MeasureTheory.IsProbabilityMeasure (prot.jointStepMeasure P₀ t ht i)
```

### `DPTheory.Paper14.BlackboardProtocol.jointStepMeasure_fst` (`theorem`, L3654)

```lean
theorem DPTheory.Paper14.BlackboardProtocol.jointStepMeasure_fst :
∀ {n k : ℕ} {𝒳 : Type u_1} {ℛ : Type u_2} {𝒵 : Type u_3} [inst : MeasurableSpace ℛ]
  [inst_1 : MeasurableSpace 𝒵] [inst_2 : Fintype 𝒳]
  (prot : DPTheory.Paper14.BlackboardProtocol n k 𝒳 ℛ 𝒵) (P₀ : 𝒳 → ℝ) (t : ℕ) (ht : t < k)
  (i : Fin n), (prot.jointStepMeasure P₀ t ht i).fst = prot.prefixLaw t ⋯ P₀
```

### `DPTheory.Paper14.BlackboardProtocol.cStepRaw_measurable` (`theorem`, L3699)

```lean
theorem DPTheory.Paper14.BlackboardProtocol.cStepRaw_measurable :
∀ {n k : ℕ} {𝒳 : Type u_1} {ℛ : Type u_2} {𝒵 : Type u_3} [inst : MeasurableSpace ℛ]
  [inst_1 : MeasurableSpace 𝒵] [inst_2 : Fintype 𝒳] [inst_3 : DecidableEq 𝒳]
  (prot : DPTheory.Paper14.BlackboardProtocol n k 𝒳 ℛ 𝒵) (P₀ : 𝒳 → ℝ) (t : ℕ) (ht : t < k)
  (i : Fin n) (xi : 𝒳), Measurable fun p => prot.cStepRaw P₀ t ht i p xi
```

### `DPTheory.Paper14.BlackboardProtocol.aPostRaw_measurable` (`theorem`, L3704)

```lean
theorem DPTheory.Paper14.BlackboardProtocol.aPostRaw_measurable :
∀ {n k : ℕ} {𝒳 : Type u_1} {ℛ : Type u_2} {𝒵 : Type u_3} [inst : MeasurableSpace ℛ]
  [inst_1 : MeasurableSpace 𝒵] [inst_2 : Fintype 𝒳] [inst_3 : DecidableEq 𝒳]
  (prot : DPTheory.Paper14.BlackboardProtocol n k 𝒳 ℛ 𝒵) (P₀ : 𝒳 → ℝ) (t : ℕ) (ht : t ≤ k)
  (i : Fin n) (xi : 𝒳), Measurable fun z => prot.aPostRaw P₀ t ht i z xi
```

### `DPTheory.Paper14.BlackboardProtocol.cStep_measurable` (`theorem`, L3720)

```lean
theorem DPTheory.Paper14.BlackboardProtocol.cStep_measurable :
∀ {n k : ℕ} {𝒳 : Type u_1} {ℛ : Type u_2} {𝒵 : Type u_3} [inst : MeasurableSpace ℛ]
  [inst_1 : MeasurableSpace 𝒵] [inst_2 : Fintype 𝒳] [inst_3 : DecidableEq 𝒳]
  (prot : DPTheory.Paper14.BlackboardProtocol n k 𝒳 ℛ 𝒵) (P₀ : 𝒳 → ℝ) (ε : ℝ) (t : ℕ) (ht : t < k)
  (i : Fin n) (xi : 𝒳), Measurable fun p => prot.cStep P₀ ε t ht i p xi
```

### `DPTheory.Paper14.BlackboardProtocol.cStep_bounds` (`theorem`, L3742)

```lean
theorem DPTheory.Paper14.BlackboardProtocol.cStep_bounds :
∀ {n k : ℕ} {𝒳 : Type u_1} {ℛ : Type u_2} {𝒵 : Type u_3} [inst : MeasurableSpace ℛ]
  [inst_1 : MeasurableSpace 𝒵] [inst_2 : Fintype 𝒳] [inst_3 : DecidableEq 𝒳]
  (prot : DPTheory.Paper14.BlackboardProtocol n k 𝒳 ℛ 𝒵) (P₀ : 𝒳 → ℝ) {ε : ℝ},
  0 ≤ ε →
    ∀ (t : ℕ) (ht : t < k) (i : Fin n) (p : (Fin t → Fin n → 𝒵) × 𝒵) (xi : 𝒳),
      Real.exp (-ε) ≤ prot.cStep P₀ ε t ht i p xi ∧ prot.cStep P₀ ε t ht i p xi ≤ Real.exp ε
```

### `DPTheory.Paper14.BlackboardProtocol.cStep_mean_one` (`theorem`, L3751)

```lean
theorem DPTheory.Paper14.BlackboardProtocol.cStep_mean_one :
∀ {n k : ℕ} {𝒳 : Type u_1} {ℛ : Type u_2} {𝒵 : Type u_3} [inst : MeasurableSpace ℛ]
  [inst_1 : MeasurableSpace 𝒵] [inst_2 : Fintype 𝒳] [inst_3 : DecidableEq 𝒳]
  (prot : DPTheory.Paper14.BlackboardProtocol n k 𝒳 ℛ 𝒵) {P₀ : 𝒳 → ℝ},
  ∑ x, P₀ x = 1 →
    ∀ (ε : ℝ) (t : ℕ) (ht : t < k) (i : Fin n) (p : (Fin t → Fin n → 𝒵) × 𝒵),
      ∑ xi, P₀ xi * prot.cStep P₀ ε t ht i p xi = 1
```

### `DPTheory.Paper14.BlackboardProtocol.instIsMarkovKernelP0StepKernel` (`theorem`, L3775)

```lean
theorem DPTheory.Paper14.BlackboardProtocol.instIsMarkovKernelP0StepKernel :
∀ {n k : ℕ} {𝒳 : Type u_1} {ℛ : Type u_2} {𝒵 : Type u_3} [inst : MeasurableSpace ℛ]
  [inst_1 : MeasurableSpace 𝒵] [inst_2 : Fintype 𝒳] [inst_3 : StandardBorelSpace 𝒵]
  [inst_4 : Nonempty 𝒵] (prot : DPTheory.Paper14.BlackboardProtocol n k 𝒳 ℛ 𝒵) (P₀ : 𝒳 → ℝ)
  (hP₀_nn : ∀ (x : 𝒳), 0 ≤ P₀ x) (hP₀_sum : ∑ x, P₀ x = 1) (t : ℕ) (ht : t < k) (i : Fin n),
  ProbabilityTheory.IsMarkovKernel (prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i)
```

### `DPTheory.Paper14.BlackboardProtocol.compProd_prefixLaw_p0StepKernel` (`theorem`, L3785)

```lean
theorem DPTheory.Paper14.BlackboardProtocol.compProd_prefixLaw_p0StepKernel :
∀ {n k : ℕ} {𝒳 : Type u_1} {ℛ : Type u_2} {𝒵 : Type u_3} [inst : MeasurableSpace ℛ]
  [inst_1 : MeasurableSpace 𝒵] [inst_2 : Fintype 𝒳] [inst_3 : StandardBorelSpace 𝒵]
  [inst_4 : Nonempty 𝒵] (prot : DPTheory.Paper14.BlackboardProtocol n k 𝒳 ℛ 𝒵) (P₀ : 𝒳 → ℝ)
  (hP₀_nn : ∀ (x : 𝒳), 0 ≤ P₀ x) (hP₀_sum : ∑ x, P₀ x = 1) (t : ℕ) (ht : t < k) (i : Fin n),
  (prot.prefixLaw t ⋯ P₀).compProd (prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i) =
    prot.jointStepMeasure P₀ t ht i
```

### `DPTheory.Paper14.BlackboardProtocol.bbUserKernel_apply` (`theorem`, L3809)

```lean
theorem DPTheory.Paper14.BlackboardProtocol.bbUserKernel_apply :
∀ {n k : ℕ} {𝒳 : Type u_1} {ℛ : Type u_2} {𝒵 : Type u_3} [inst : MeasurableSpace ℛ]
  [inst_1 : MeasurableSpace 𝒵] [inst_2 : Fintype 𝒳] [inst_3 : DecidableEq 𝒳]
  [inst_4 : StandardBorelSpace 𝒵] [inst_5 : Nonempty 𝒵]
  (prot : DPTheory.Paper14.BlackboardProtocol n k 𝒳 ℛ 𝒵) (P₀ : 𝒳 → ℝ) (hP₀_nn : ∀ (x : 𝒳), 0 ≤ P₀ x)
  (hP₀_sum : ∑ x, P₀ x = 1) (ε : ℝ) (P : 𝒳 → ℝ) (t : ℕ) (ht : t < k) (i : Fin n)
  (z : Fin t → Fin n → 𝒵),
  (prot.bbUserKernel P₀ hP₀_nn hP₀_sum ε P t ht i) z =
    ((prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i) z).withDensity fun zi' =>
      ENNReal.ofReal
        ((∑ xi, P xi * prot.cStep P₀ ε t ht i (z, zi') xi) /
          ∫ (z' : 𝒵),
            ∑ xi,
              P xi *
                prot.cStep P₀ ε t ht i (z, z') xi ∂(prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i) z)
```

### `DPTheory.Paper14.BlackboardProtocol.isMarkovKernel_bbUserKernel` (`theorem`, L3829)

```lean
theorem DPTheory.Paper14.BlackboardProtocol.isMarkovKernel_bbUserKernel :
∀ {n k : ℕ} {𝒳 : Type u_1} {ℛ : Type u_2} {𝒵 : Type u_3} [inst : MeasurableSpace ℛ]
  [inst_1 : MeasurableSpace 𝒵] [inst_2 : Fintype 𝒳] [inst_3 : DecidableEq 𝒳]
  [inst_4 : StandardBorelSpace 𝒵] [inst_5 : Nonempty 𝒵]
  (prot : DPTheory.Paper14.BlackboardProtocol n k 𝒳 ℛ 𝒵) (P₀ : 𝒳 → ℝ) (hP₀_nn : ∀ (x : 𝒳), 0 ≤ P₀ x)
  (hP₀_sum : ∑ x, P₀ x = 1) {ε : ℝ},
  0 ≤ ε →
    ∀ {P : 𝒳 → ℝ},
      (∀ (x : 𝒳), 0 ≤ P x) →
        ∑ x, P x = 1 →
          ∀ (t : ℕ) (ht : t < k) (i : Fin n),
            ProbabilityTheory.IsMarkovKernel (prot.bbUserKernel P₀ hP₀_nn hP₀_sum ε P t ht i)
```

### `DPTheory.Paper14.BlackboardProtocol.isMarkovKernel_bbRoundKernel` (`theorem`, L3876)

```lean
theorem DPTheory.Paper14.BlackboardProtocol.isMarkovKernel_bbRoundKernel :
∀ {n k : ℕ} {𝒳 : Type u_1} {ℛ : Type u_2} {𝒵 : Type u_3} [inst : MeasurableSpace ℛ]
  [inst_1 : MeasurableSpace 𝒵] [inst_2 : Fintype 𝒳] [inst_3 : DecidableEq 𝒳]
  [inst_4 : StandardBorelSpace 𝒵] [inst_5 : Nonempty 𝒵]
  (prot : DPTheory.Paper14.BlackboardProtocol n k 𝒳 ℛ 𝒵) (P₀ : 𝒳 → ℝ) (hP₀_nn : ∀ (x : 𝒳), 0 ≤ P₀ x)
  (hP₀_sum : ∑ x, P₀ x = 1) {ε : ℝ} (hε : 0 ≤ ε) (P_seq : ℕ → 𝒳 → ℝ)
  (hP_nn : ∀ (t : ℕ) (x : 𝒳), 0 ≤ P_seq t x) (hP_sum : ∀ (t : ℕ), ∑ x, P_seq t x = 1) (t : ℕ),
  ProbabilityTheory.IsMarkovKernel (prot.bbRoundKernel P₀ hP₀_nn hP₀_sum hε P_seq hP_nn hP_sum t)
```

### `DPTheory.Paper14.BlackboardProtocol.transcriptLaw_eq_adaptivePi` (`theorem`, L3888)

```lean
theorem DPTheory.Paper14.BlackboardProtocol.transcriptLaw_eq_adaptivePi :
∀ {n k : ℕ} {𝒳 : Type u_1} {ℛ : Type u_2} {𝒵 : Type u_3} [inst : MeasurableSpace ℛ]
  [inst_1 : MeasurableSpace 𝒵] [inst_2 : Fintype 𝒳] [inst_3 : DecidableEq 𝒳]
  [inst_4 : StandardBorelSpace 𝒵] [inst_5 : Nonempty 𝒵]
  (prot : DPTheory.Paper14.BlackboardProtocol n k 𝒳 ℛ 𝒵) {ε : ℝ} (hε : 0 ≤ ε),
  prot.IsPureLDP ε →
    ∀ {P₀ P : 𝒳 → ℝ} (hP₀_pos : ∀ (x : 𝒳), 0 < P₀ x) (hP₀_sum : ∑ x, P₀ x = 1)
      (hP_nn : ∀ (x : 𝒳), 0 ≤ P x) (hP_sum : ∑ x, P x = 1),
      prot.transcriptLaw P =
        DPTheory.adaptivePi (fun t x => prot.bbRoundKernel P₀ ⋯ hP₀_sum hε (fun x => P) ⋯ ⋯ t) k ()
```

### `DPTheory.Paper14.SeqLDPProtocol.sum_batch_card_le` (`theorem`, L5988)

```lean
theorem DPTheory.Paper14.SeqLDPProtocol.sum_batch_card_le :
∀ {n k : ℕ} {𝒳 : Type u_1} {𝒵 : Type u_2} [inst : MeasurableSpace 𝒵]
  (prot : DPTheory.Paper14.SeqLDPProtocol n k 𝒳 𝒵) (z : Fin k → Fin n → 𝒵),
  ∑ t, (prot.batch t (DPTheory.Paper14.transcriptPrefix ↑t ⋯ z)).card ≤ n
```

### `DPTheory.Paper14.SeqLDPProtocol.measurableSet_batch_eq` (`theorem`, L5999)

```lean
theorem DPTheory.Paper14.SeqLDPProtocol.measurableSet_batch_eq :
∀ {n k : ℕ} {𝒳 : Type u_1} {𝒵 : Type u_2} [inst : MeasurableSpace 𝒵]
  (prot : DPTheory.Paper14.SeqLDPProtocol n k 𝒳 𝒵) (t : Fin k) (B : Finset (Fin n)),
  MeasurableSet {h | prot.batch t h = B}
```

### `DPTheory.Paper14.SeqLDPProtocol.measurable_batch_card` (`theorem`, L6023)

```lean
theorem DPTheory.Paper14.SeqLDPProtocol.measurable_batch_card :
∀ {n k : ℕ} {𝒳 : Type u_1} {𝒵 : Type u_2} [inst : MeasurableSpace 𝒵]
  (prot : DPTheory.Paper14.SeqLDPProtocol n k 𝒳 𝒵) (t : Fin k),
  Measurable fun h => ↑(prot.batch t h).card
```

### `DPTheory.Paper14.SeqLDPProtocol.instIsMarkovKernelRoundKernelData` (`theorem`, L6055)

```lean
theorem DPTheory.Paper14.SeqLDPProtocol.instIsMarkovKernelRoundKernelData :
∀ {n k : ℕ} {𝒳 : Type u_1} {𝒵 : Type u_2} [inst : MeasurableSpace 𝒵]
  (prot : DPTheory.Paper14.SeqLDPProtocol n k 𝒳 𝒵) (t : ℕ) (x : Fin n → 𝒳),
  ProbabilityTheory.IsMarkovKernel (prot.roundKernelData t x)
```

### `DPTheory.Paper14.SeqLDPProtocol.instIsMarkovKernelRoundKernelDist` (`theorem`, L6091)

```lean
theorem DPTheory.Paper14.SeqLDPProtocol.instIsMarkovKernelRoundKernelDist :
∀ {n k : ℕ} {𝒳 : Type u_1} {𝒵 : Type u_2} [inst : Fintype 𝒳] [inst_1 : MeasurableSpace 𝒵]
  (prot : DPTheory.Paper14.SeqLDPProtocol n k 𝒳 𝒵) (P_seq : ℕ → 𝒳 → ℝ) (t : ℕ),
  ProbabilityTheory.IsMarkovKernel (prot.roundKernelDist P_seq t)
```

### `DPTheory.Paper14.SeqLDPProtocol.roundKernelDist_apply` (`theorem`, L6106)

```lean
theorem DPTheory.Paper14.SeqLDPProtocol.roundKernelDist_apply :
∀ {n k : ℕ} {𝒳 : Type u_1} {𝒵 : Type u_2} [inst : Fintype 𝒳] [inst_1 : MeasurableSpace 𝒵]
  (prot : DPTheory.Paper14.SeqLDPProtocol n k 𝒳 𝒵) {P_seq : ℕ → 𝒳 → ℝ} {t : ℕ},
  (∀ (x : 𝒳), 0 ≤ P_seq t x) →
    ∑ x, P_seq t x = 1 →
      ∀ (ht : t < k) (h : Fin t → Fin n → 𝒵),
        (prot.roundKernelDist P_seq t) h =
          MeasureTheory.Measure.pi fun i =>
            if i ∈ prot.batch ⟨t, ht⟩ h then
              DPTheory.Paper14.channelMix (P_seq t) (prot.Q ⟨t, ht⟩ i h)
            else MeasureTheory.Measure.dirac prot.bot
```

### `DPTheory.Paper14.SeqLDPProtocol.isMarkovKernel_roundKernelDist` (`theorem`, L6116)

```lean
theorem DPTheory.Paper14.SeqLDPProtocol.isMarkovKernel_roundKernelDist :
∀ {n k : ℕ} {𝒳 : Type u_1} {𝒵 : Type u_2} [inst : Fintype 𝒳] [inst_1 : MeasurableSpace 𝒵]
  (prot : DPTheory.Paper14.SeqLDPProtocol n k 𝒳 𝒵) {P_seq : ℕ → 𝒳 → ℝ},
  (∀ (t : ℕ) (x : 𝒳), 0 ≤ P_seq t x) →
    (∀ (t : ℕ), ∑ x, P_seq t x = 1) →
      ∀ (t : ℕ), ProbabilityTheory.IsMarkovKernel (prot.roundKernelDist P_seq t)
```

### `DPTheory.Paper14.SeqLDPProtocol.instIsProbabilityMeasureTranscriptMeasureData` (`theorem`, L6129)

```lean
theorem DPTheory.Paper14.SeqLDPProtocol.instIsProbabilityMeasureTranscriptMeasureData :
∀ {n k : ℕ} {𝒳 : Type u_1} {𝒵 : Type u_2} [inst : MeasurableSpace 𝒵]
  (prot : DPTheory.Paper14.SeqLDPProtocol n k 𝒳 𝒵) (x : Fin n → 𝒳),
  MeasureTheory.IsProbabilityMeasure (prot.transcriptMeasureData x)
```

### `DPTheory.Paper14.SeqLDPProtocol.instIsProbabilityMeasureTranscriptLawSeq` (`theorem`, L6139)

```lean
theorem DPTheory.Paper14.SeqLDPProtocol.instIsProbabilityMeasureTranscriptLawSeq :
∀ {n k : ℕ} {𝒳 : Type u_1} {𝒵 : Type u_2} [inst : Fintype 𝒳] [inst_1 : MeasurableSpace 𝒵]
  (prot : DPTheory.Paper14.SeqLDPProtocol n k 𝒳 𝒵) (P_seq : ℕ → 𝒳 → ℝ),
  MeasureTheory.IsProbabilityMeasure (prot.transcriptLawSeq P_seq)
```

### `DPTheory.Paper14.SeqLDPProtocol.instIsProbabilityMeasureTranscriptLaw` (`theorem`, L6148)

```lean
theorem DPTheory.Paper14.SeqLDPProtocol.instIsProbabilityMeasureTranscriptLaw :
∀ {n k : ℕ} {𝒳 : Type u_1} {𝒵 : Type u_2} [inst : Fintype 𝒳] [inst_1 : MeasurableSpace 𝒵]
  (prot : DPTheory.Paper14.SeqLDPProtocol n k 𝒳 𝒵) (P : 𝒳 → ℝ),
  MeasureTheory.IsProbabilityMeasure (prot.transcriptLaw P)
```

### `DPTheory.Paper14.SeqLDPProtocol.transcriptLaw_eq_channelMix_data` (`theorem`, L6152)

```lean
theorem DPTheory.Paper14.SeqLDPProtocol.transcriptLaw_eq_channelMix_data :
∀ {n k : ℕ} {𝒳 : Type u_1} {𝒵 : Type u_2} [inst : Fintype 𝒳] [inst_1 : MeasurableSpace 𝒵]
  (prot : DPTheory.Paper14.SeqLDPProtocol n k 𝒳 𝒵) {P : 𝒳 → ℝ},
  (∀ (x : 𝒳), 0 ≤ P x) →
    ∑ x, P x = 1 →
      DPTheory.Paper14.channelMix (fun x => ∏ i, P (x i)) prot.transcriptMeasureData =
        prot.transcriptLaw P
```

### `DPTheory.Paper14.SeqLDPProtocol.expected_sum_batch_card_le` (`theorem`, L6679)

```lean
theorem DPTheory.Paper14.SeqLDPProtocol.expected_sum_batch_card_le :
∀ {n k : ℕ} {𝒳 : Type u_1} {𝒵 : Type u_2} [inst : Fintype 𝒳] [inst_1 : MeasurableSpace 𝒵]
  (prot : DPTheory.Paper14.SeqLDPProtocol n k 𝒳 𝒵) {P_seq : ℕ → 𝒳 → ℝ},
  (∀ (t : ℕ) (x : 𝒳), 0 ≤ P_seq t x) →
    (∀ (t : ℕ), ∑ x, P_seq t x = 1) →
      ∑ t,
          ∫ (h : Fin ↑t → Fin n → 𝒵),
            ↑(prot.batch t
                  h).card ∂DPTheory.adaptivePi (fun s x => prot.roundKernelDist P_seq s) ↑t () ≤
        ↑n
```

### `DPTheory.Paper14.SeqLDPProtocol.exists_clipped_simulation` (`theorem`, L6765)

```lean
theorem DPTheory.Paper14.SeqLDPProtocol.exists_clipped_simulation :
∀ {n k : ℕ} {𝒳 : Type u_1} {𝒵 : Type u_2} [inst : Fintype 𝒳] [inst_1 : MeasurableSpace 𝒵]
  [MeasurableSpace.CountablyGenerated 𝒵] (prot : DPTheory.Paper14.SeqLDPProtocol n k 𝒳 𝒵)
  {P₀ : 𝒳 → ℝ},
  (∀ (x : 𝒳), 0 < P₀ x) →
    ∑ x, P₀ x = 1 →
      ∀ {ε δ : ℝ},
        0 < ε →
          0 ≤ δ →
            prot.IsApproxLDP ε δ →
              ∃ r,
                (∀ (t : Fin k) (i : Fin n) (h : Fin ↑t → Fin n → 𝒵) (x : 𝒳),
                    Measurable (r t i h x)) ∧
                  (∀ (t : Fin k) (i : Fin n) (h : Fin ↑t → Fin n → 𝒵) (x : 𝒳) (z : 𝒵),
                      Real.exp (-ε) ≤ r t i h x z ∧ r t i h x z ≤ Real.exp ε) ∧
                    (∀ (t : Fin k) (i : Fin n) (h : Fin ↑t → Fin n → 𝒵) (x : 𝒳),
                        MeasureTheory.IsProbabilityMeasure
                          ((DPTheory.Paper14.channelMix P₀ (prot.Q t i h)).withDensity fun z =>
                            ENNReal.ofReal (r t i h x z))) ∧
                      ∃ prot_sim,
                        prot_sim.bot = prot.bot ∧
                          prot_sim.batch = prot.batch ∧
                            (∀ (t : Fin k) (i : Fin n) (h : Fin ↑t → Fin n → 𝒵) (x : 𝒳),
                                prot_sim.Q t i h x =
                                  (DPTheory.Paper14.channelMix P₀ (prot.Q t i h)).withDensity
                                    fun z => ENNReal.ofReal (r t i h x z)) ∧
                              ∀ (P : 𝒳 → ℝ),
                                (∀ (x : 𝒳), 0 ≤ P x) →
                                  ∑ x, P x = 1 →
                                    DPTheory.tvProb (prot.transcriptLaw P)
                                        (prot_sim.transcriptLaw P) ≤
                                      ↑n * δ
```

### `DPTheory.Paper14.sum_staircase_by_prefix` (`theorem`, L6941)

```lean
theorem DPTheory.Paper14.sum_staircase_by_prefix :
∀ {d L m : ℕ} (hm : m ≤ L) (F : (Fin L ↪ Fin d) → ℝ),
  ∑ j, F j = ∑ pref, ∑ j ∈ DPTheory.Paper14.extSet hm pref, F j
```

### `DPTheory.Paper14.avg_staircase_le_of_prefix_avg_le` (`theorem`, L6959)

```lean
theorem DPTheory.Paper14.avg_staircase_le_of_prefix_avg_le :
∀ {d L m : ℕ},
  L ≤ d →
    ∀ (hm : m ≤ L) (F : (Fin L ↪ Fin d) → ℝ) (B : ℝ),
      (∀ (pref : Fin m ↪ Fin d),
          (↑(DPTheory.Paper14.extSet hm pref).card)⁻¹ * ∑ j ∈ DPTheory.Paper14.extSet hm pref, F j ≤
            B) →
        (↑(Fintype.card (Fin L ↪ Fin d)))⁻¹ * ∑ j, F j ≤ B
```

### `DPTheory.Paper14.card_extSet_pred` (`theorem`, L6998)

```lean
theorem DPTheory.Paper14.card_extSet_pred :
∀ {d L : ℕ},
  1 ≤ L → ∀ (pref : Fin (L - 1) ↪ Fin d), (DPTheory.Paper14.extSet ⋯ pref).card = d - (L - 1)
```

### `DPTheory.Paper14.packing_avg_prob_le_sixth` (`theorem`, L7048)

```lean
theorem DPTheory.Paper14.packing_avg_prob_le_sixth :
∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] {d L : ℕ},
  2 ≤ L →
    4 * L ≤ d →
      ∀ (μt : (Fin L ↪ Fin d) → MeasureTheory.Measure Ω)
        [∀ (j : Fin L ↪ Fin d), MeasureTheory.IsProbabilityMeasure (μt j)],
        (∀ (j₁ j₂ : Fin L ↪ Fin d), (∀ (a : Fin L), ↑a < L - 1 → j₁ a = j₂ a) → μt j₁ = μt j₂) →
          ∀ (est : Ω → (Fin d → Bool) → ℝ),
            (∀ (j : Fin L ↪ Fin d),
                MeasurableSet {z | DPTheory.Paper14.excessSqRisk (est z) j < 1 / (8 * ↑L ^ 2)}) →
              (↑(Fintype.card (Fin L ↪ Fin d)))⁻¹ *
                  ∑ j,
                    ((μt j)
                        {z | DPTheory.Paper14.excessSqRisk (est z) j < 1 / (8 * ↑L ^ 2)}).toReal ≤
                1 / 6
```

### `DPTheory.Paper14.avg_klDiv_ge_of_avg_prob_gap` (`theorem`, L7116)

```lean
theorem DPTheory.Paper14.avg_klDiv_ge_of_avg_prob_gap :
∀ {Ω : Type u_1} {ι : Type u_2} [inst : Fintype ι] [Nonempty ι] [inst_2 : MeasurableSpace Ω]
  (μt μ : ι → MeasureTheory.Measure Ω) [∀ (j : ι), MeasureTheory.IsProbabilityMeasure (μt j)]
  [∀ (j : ι), MeasureTheory.IsProbabilityMeasure (μ j)],
  (∀ (j : ι), InformationTheory.klDiv (μt j) (μ j) ≠ ⊤) →
    ∀ (Good : ι → Set Ω),
      (∀ (j : ι), MeasurableSet (Good j)) →
        ∀ {p_real : ℝ},
          1 / 6 ≤ p_real →
            p_real ≤ (↑(Fintype.card ι))⁻¹ * ∑ j, ((μ j) (Good j)).toReal →
              (↑(Fintype.card ι))⁻¹ * ∑ j, ((μt j) (Good j)).toReal ≤ 1 / 6 →
                2 * (p_real - 1 / 6) ^ 2 ≤
                  (↑(Fintype.card ι))⁻¹ * ∑ j, (InformationTheory.klDiv (μt j) (μ j)).toReal
```

### `DPTheory.Paper14.exists_seed_avg_ge_of_integral_ge` (`theorem`, L7162)

```lean
theorem DPTheory.Paper14.exists_seed_avg_ge_of_integral_ge :
∀ {𝒰 : Type u_1} {ι : Type u_2} [inst : MeasurableSpace 𝒰] (μ_U : MeasureTheory.Measure 𝒰)
  [MeasureTheory.IsProbabilityMeasure μ_U] [inst_2 : Fintype ι] [Nonempty ι] (s : 𝒰 → ι → ℝ)
  (c : ℝ),
  (∀ (j : ι), MeasureTheory.Integrable (fun u => s u j) μ_U) →
    (∀ (j : ι), c ≤ ∫ (u : 𝒰), s u j ∂μ_U) → ∃ u, c ≤ (↑(Fintype.card ι))⁻¹ * ∑ j, s u j
```

### `DPTheory.Paper14.exists_seed_and_coin_avg_ge` (`theorem`, L7218)

```lean
theorem DPTheory.Paper14.exists_seed_and_coin_avg_ge :
∀ {𝒰 : Type u_1} {𝒲 : Type u_2} {ι : Type u_3} [inst : MeasurableSpace 𝒰]
  [inst_1 : MeasurableSpace 𝒲] (μ_U : MeasureTheory.Measure 𝒰)
  [MeasureTheory.IsProbabilityMeasure μ_U] (μ_W : MeasureTheory.Measure 𝒲)
  [MeasureTheory.IsProbabilityMeasure μ_W] [inst_4 : Fintype ι] [Nonempty ι] (s : 𝒰 → 𝒲 → ι → ℝ)
  (c : ℝ),
  (∀ (u : 𝒰) (j : ι), MeasureTheory.Integrable (fun w => s u w j) μ_W) →
    (∀ (j : ι), MeasureTheory.Integrable (fun u => ∫ (w : 𝒲), s u w j ∂μ_W) μ_U) →
      (∀ (j : ι), c ≤ ∫ (u : 𝒰), ∫ (w : 𝒲), s u w j ∂μ_W ∂μ_U) →
        ∃ u w, c ≤ (↑(Fintype.card ι))⁻¹ * ∑ j, s u w j
```

### `DPTheory.Paper14.exp_neg_div_max_half` (`theorem`, L7326)

```lean
theorem DPTheory.Paper14.exp_neg_div_max_half :
∀ (ε : ℝ), Real.exp (-ε) / max (1 / 2) (Real.exp (-ε)) = min 1 (2 * Real.exp (-ε))
```

### `DPTheory.Paper14.exp_neg_div_max_half_sq` (`theorem`, L7335)

```lean
theorem DPTheory.Paper14.exp_neg_div_max_half_sq :
∀ (ε : ℝ), Real.exp (-ε) / max (1 / 2) (Real.exp (-ε)) ^ 2 = min (Real.exp ε) (4 * Real.exp (-ε))
```

### `DPTheory.Paper14.bbHybrid_prefix_dep` (`theorem`, L7355)

```lean
theorem DPTheory.Paper14.bbHybrid_prefix_dep :
∀ {n k d L : ℕ} {𝒳 : Type u_1} {ℛ : Type u_2} {𝒵 : Type u_3} [inst : Fintype 𝒳]
  [inst_1 : DecidableEq 𝒳] [inst_2 : MeasurableSpace ℛ] [inst_3 : MeasurableSpace 𝒵]
  [inst_4 : StandardBorelSpace 𝒵] [inst_5 : Nonempty 𝒵]
  (fam : DPTheory.Paper14.TruncatedFamily d L k 𝒳)
  (prot : DPTheory.Paper14.BlackboardProtocol n k 𝒳 ℛ 𝒵) {ε : ℝ} (hε : 0 ≤ ε) (t : ℕ)
  {j₁ j₂ : Fin L ↪ Fin d},
  (∀ (a : Fin L), ↑a < DPTheory.Paper14.progTrunc L k t → j₁ a = j₂ a) →
    DPTheory.adaptivePi
        (fun s x =>
          prot.bbRoundKernel fam.P₀ ⋯ ⋯ hε
            (fun r => fam.P j₁ (DPTheory.Paper14.progTrunc L k (r + 1))) ⋯ ⋯ s)
        t () =
      DPTheory.adaptivePi
        (fun s x =>
          prot.bbRoundKernel fam.P₀ ⋯ ⋯ hε
            (fun r => fam.P j₂ (DPTheory.Paper14.progTrunc L k (r + 1))) ⋯ ⋯ s)
        t ()
```

### `DPTheory.Paper14.bbHybrid_user_props` (`theorem`, L7383)

```lean
theorem DPTheory.Paper14.bbHybrid_user_props :
∀ {n k d L : ℕ} {𝒳 : Type u_1} {ℛ : Type u_2} {𝒵 : Type u_3} [inst : Fintype 𝒳]
  [inst_1 : DecidableEq 𝒳] [inst_2 : MeasurableSpace ℛ] [inst_3 : MeasurableSpace 𝒵]
  [inst_4 : StandardBorelSpace 𝒵] [inst_5 : Nonempty 𝒵],
  2 ≤ L →
    1 ≤ k →
      k ≤ L →
        ∀ (fam : DPTheory.Paper14.TruncatedFamily d L k 𝒳)
          (prot : DPTheory.Paper14.BlackboardProtocol n k 𝒳 ℛ 𝒵) {ε : ℝ},
          0 ≤ ε →
            ∀ (t : Fin k) (i : Fin n) (z : Fin ↑t → Fin n → 𝒵) (j : Fin L ↪ Fin d),
              have γ_min := max fam.ρ (Real.exp (-ε));
              have αt_min := if k = L then 1 else γ_min;
              have hP₀_nn := ⋯;
              InformationTheory.klDiv
                    ((prot.bbUserKernel fam.P₀ hP₀_nn ⋯ ε
                        (fam.P j (DPTheory.Paper14.progTrunc L k (↑t + 1))) ↑t ⋯ i)
                      z)
                    ((prot.bbUserKernel fam.P₀ hP₀_nn ⋯ ε (fam.P j L) ↑t ⋯ i) z) ≤
                  ENNReal.ofReal (Real.exp ε ^ 2 / (2 * γ_min ^ 2)) ∧
                αt_min ≤
                  ∫ (zi' : 𝒵),
                    ∑ x,
                      fam.P j (DPTheory.Paper14.progTrunc L k (↑t + 1)) x *
                        prot.cStep fam.P₀ ε ↑t ⋯ i (z, zi')
                          x ∂(prot.p0StepKernel fam.P₀ hP₀_nn ⋯ ↑t ⋯ i) z
```

### `DPTheory.Paper14.proposition_4_1_blackboard` (`theorem`, L7498)

```lean
theorem DPTheory.Paper14.proposition_4_1_blackboard :
∀ {n k d L : ℕ} {𝒳 : Type u_1} {ℛ : Type u_2} {𝒵 : Type u_3} [inst : Fintype 𝒳]
  [inst_1 : DecidableEq 𝒳] [inst_2 : MeasurableSpace ℛ] [inst_3 : MeasurableSpace 𝒵]
  [inst_4 : StandardBorelSpace 𝒵] [inst_5 : Nonempty 𝒵],
  2 ≤ L →
    L ≤ d →
      1 ≤ k →
        k ≤ L →
          ∀ (fam : DPTheory.Paper14.TruncatedFamily d L k 𝒳)
            (prot : DPTheory.Paper14.BlackboardProtocol n k 𝒳 ℛ 𝒵) {ε : ℝ} (hε : 0 ≤ ε),
            prot.IsPureLDP ε →
              have bbHybrid := fun j =>
                DPTheory.adaptivePi
                  (fun t x =>
                    prot.bbRoundKernel fam.P₀ ⋯ ⋯ hε
                      (fun s => fam.P j (DPTheory.Paper14.progTrunc L k (s + 1))) ⋯ ⋯ t)
                  k ();
              have γ_min := max fam.ρ (Real.exp (-ε));
              have αt_min := if k = L then 1 else γ_min;
              (∀ (j : Fin L ↪ Fin d), MeasureTheory.IsProbabilityMeasure (bbHybrid j)) ∧
                (∀ (j₁ j₂ : Fin L ↪ Fin d),
                    (∀ (a : Fin L), ↑a < DPTheory.Paper14.progTrunc L k k → j₁ a = j₂ a) →
                      bbHybrid j₁ = bbHybrid j₂) ∧
                  (∀ (j : Fin L ↪ Fin d),
                      InformationTheory.klDiv (bbHybrid j) (prot.transcriptLaw (fam.P j L)) ≠ ⊤) ∧
                    (↑(Fintype.card (Fin L ↪ Fin d)))⁻¹ *
                        ∑ j,
                          (InformationTheory.klDiv (bbHybrid j)
                              (prot.transcriptLaw (fam.P j L))).toReal ≤
                      ↑k * ↑n * fam.κ / (2 * αt_min * γ_min) *
                        (Real.exp (-ε) * (Real.exp ε - 1) ^ 2)
```

### `DPTheory.Paper14.unified_blackboard_pure_ldp_contraction` (`theorem`, L7731)

```lean
theorem DPTheory.Paper14.unified_blackboard_pure_ldp_contraction :
∀ {n k d L : ℕ} {ℛ : Type u_1} {𝒵 : Type u_2} [inst : MeasurableSpace ℛ]
  [inst_1 : MeasurableSpace 𝒵] [inst_2 : StandardBorelSpace 𝒵] [inst_3 : Nonempty 𝒵] (hL : 2 ≤ L)
  (hd : 4 * L ≤ d) (hk1 : 1 ≤ k) (hkL : k ≤ L)
  (prot : DPTheory.Paper14.BlackboardProtocol n k (DPTheory.Paper14.StaircaseSample d) ℛ 𝒵) {ε : ℝ}
  (hε : 0 ≤ ε),
  prot.IsPureLDP ε →
    have fam := DPTheory.Paper14.staircaseTruncatedFamily hL hd hk1 hkL;
    have bbHybrid := fun j =>
      DPTheory.adaptivePi
        (fun t x =>
          prot.bbRoundKernel fam.P₀ ⋯ ⋯ hε
            (fun s => fam.P j (DPTheory.Paper14.progTrunc L k (s + 1))) ⋯ ⋯ t)
        k ();
    have C_eps := if k = L then min 1 (2 * Real.exp (-ε)) else min (Real.exp ε) (4 * Real.exp (-ε));
    (∀ (j : Fin L ↪ Fin d), MeasureTheory.IsProbabilityMeasure (bbHybrid j)) ∧
      (∀ (j₁ j₂ : Fin L ↪ Fin d),
          (∀ (a : Fin L), ↑a < DPTheory.Paper14.progTrunc L k k → j₁ a = j₂ a) →
            bbHybrid j₁ = bbHybrid j₂) ∧
        (∀ (j : Fin L ↪ Fin d),
            InformationTheory.klDiv (bbHybrid j)
                (prot.transcriptLaw (DPTheory.Paper14.truncProb j L)) ≠
              ⊤) ∧
          (↑(Fintype.card (Fin L ↪ Fin d)))⁻¹ *
              ∑ j,
                (InformationTheory.klDiv (bbHybrid j)
                    (prot.transcriptLaw (DPTheory.Paper14.truncProb j L))).toReal ≤
            3 * ↑k * ↑n * C_eps * (Real.exp ε - 1) ^ 2 /
              (16 * ↑L ^ 2 *
                ↑((d - DPTheory.Paper14.progTrunc L k (k - 1)).choose
                    (DPTheory.Paper14.ceilDiv L k)))
```

### `DPTheory.Paper14.staircase_blackboard_pure_ldp_lower_bound_avg` (`theorem`, L7772)

```lean
theorem DPTheory.Paper14.staircase_blackboard_pure_ldp_lower_bound_avg :
∀ {n k d L : ℕ} {ℛ : Type u_1} {𝒵 : Type u_2} [inst : MeasurableSpace ℛ]
  [inst_1 : MeasurableSpace 𝒵] [StandardBorelSpace 𝒵] [Nonempty 𝒵],
  2 ≤ L →
    4 * L ≤ d →
      1 ≤ k →
        k ≤ L →
          ∀
            (prot :
              DPTheory.Paper14.BlackboardProtocol n k (DPTheory.Paper14.StaircaseSample d) ℛ 𝒵)
            {ε : ℝ},
            0 < ε →
              prot.IsPureLDP ε →
                ∀ (est : (Fin k → Fin n → 𝒵) → (Fin d → Bool) → ℝ),
                  (∀ (j : Fin L ↪ Fin d),
                      MeasurableSet
                        {z | DPTheory.Paper14.excessSqRisk (est z) j < 1 / (8 * ↑L ^ 2)}) →
                    2 / 3 ≤
                        (↑(Fintype.card (Fin L ↪ Fin d)))⁻¹ *
                          ∑ j,
                            ((prot.transcriptLaw (DPTheory.Paper14.truncProb j L))
                                {z |
                                  DPTheory.Paper14.excessSqRisk (est z) j <
                                    1 / (8 * ↑L ^ 2)}).toReal →
                      have C_eps :=
                        if k = L then min 1 (2 * Real.exp (-ε))
                        else min (Real.exp ε) (4 * Real.exp (-ε));
                      8 * ↑L ^ 2 / (3 * ↑k * C_eps * (Real.exp ε - 1) ^ 2) *
                          ↑((d - DPTheory.Paper14.progTrunc L k (k - 1)).choose
                              (DPTheory.Paper14.ceilDiv L k)) ≤
                        ↑n
```

### `DPTheory.Paper14.staircase_blackboard_pure_ldp_lower_bound` (`theorem`, L7842)

```lean
theorem DPTheory.Paper14.staircase_blackboard_pure_ldp_lower_bound :
∀ {n k d L : ℕ} {ℛ : Type u_1} {𝒵 : Type u_2} [inst : MeasurableSpace ℛ]
  [inst_1 : MeasurableSpace 𝒵] [StandardBorelSpace 𝒵] [Nonempty 𝒵],
  2 ≤ L →
    4 * L ≤ d →
      1 ≤ k →
        k ≤ L →
          ∀
            (prot :
              DPTheory.Paper14.BlackboardProtocol n k (DPTheory.Paper14.StaircaseSample d) ℛ 𝒵)
            {ε : ℝ},
            0 < ε →
              prot.IsPureLDP ε →
                ∀ (est : (Fin k → Fin n → 𝒵) → (Fin d → Bool) → ℝ),
                  (∀ (j : Fin L ↪ Fin d),
                      MeasurableSet
                        {z | DPTheory.Paper14.excessSqRisk (est z) j < 1 / (8 * ↑L ^ 2)}) →
                    (∀ (j : Fin L ↪ Fin d),
                        2 / 3 ≤
                          ((prot.transcriptLaw (DPTheory.Paper14.truncProb j L))
                              {z |
                                DPTheory.Paper14.excessSqRisk (est z) j <
                                  1 / (8 * ↑L ^ 2)}).toReal) →
                      have C_eps :=
                        if k = L then min 1 (2 * Real.exp (-ε))
                        else min (Real.exp ε) (4 * Real.exp (-ε));
                      8 * ↑L ^ 2 / (3 * ↑k * C_eps * (Real.exp ε - 1) ^ 2) *
                          ↑((d - DPTheory.Paper14.progTrunc L k (k - 1)).choose
                              (DPTheory.Paper14.ceilDiv L k)) ≤
                        ↑n
```

### `DPTheory.Paper14.staircase_blackboard_pure_ldp_lower_bound_public_coins` (`theorem`, L7869)

```lean
theorem DPTheory.Paper14.staircase_blackboard_pure_ldp_lower_bound_public_coins :
∀ {n k d L : ℕ} {𝒰 : Type u_1} {ℛ : Type u_2} {𝒵 : Type u_3} [inst : MeasurableSpace 𝒰]
  (μ_U : MeasureTheory.Measure 𝒰) [MeasureTheory.IsProbabilityMeasure μ_U]
  [inst_2 : MeasurableSpace ℛ] [inst_3 : MeasurableSpace 𝒵] [StandardBorelSpace 𝒵] [Nonempty 𝒵],
  2 ≤ L →
    4 * L ≤ d →
      1 ≤ k →
        k ≤ L →
          ∀
            (prot :
              𝒰 → DPTheory.Paper14.BlackboardProtocol n k (DPTheory.Paper14.StaircaseSample d) ℛ 𝒵)
            {ε : ℝ},
            0 < ε →
              (∀ (u : 𝒰), (prot u).IsPureLDP ε) →
                ∀ (est : 𝒰 → (Fin k → Fin n → 𝒵) → (Fin d → Bool) → ℝ),
                  (∀ (u : 𝒰) (j : Fin L ↪ Fin d),
                      MeasurableSet
                        {z | DPTheory.Paper14.excessSqRisk (est u z) j < 1 / (8 * ↑L ^ 2)}) →
                    (∀ (j : Fin L ↪ Fin d),
                        MeasureTheory.AEStronglyMeasurable
                          (fun u =>
                            (((prot u).transcriptLaw (DPTheory.Paper14.truncProb j L))
                                {z |
                                  DPTheory.Paper14.excessSqRisk (est u z) j <
                                    1 / (8 * ↑L ^ 2)}).toReal)
                          μ_U) →
                      (∀ (j : Fin L ↪ Fin d),
                          2 / 3 ≤
                            ∫ (u : 𝒰),
                              (((prot u).transcriptLaw (DPTheory.Paper14.truncProb j L))
                                  {z |
                                    DPTheory.Paper14.excessSqRisk (est u z) j <
                                      1 / (8 * ↑L ^ 2)}).toReal ∂μ_U) →
                        have C_eps :=
                          if k = L then min 1 (2 * Real.exp (-ε))
                          else min (Real.exp ε) (4 * Real.exp (-ε));
                        8 * ↑L ^ 2 / (3 * ↑k * C_eps * (Real.exp ε - 1) ^ 2) *
                            ↑((d - DPTheory.Paper14.progTrunc L k (k - 1)).choose
                                (DPTheory.Paper14.ceilDiv L k)) ≤
                          ↑n
```

### `DPTheory.Paper14.staircase_blackboard_pure_ldp_lower_bound_public_and_est_coins` (`theorem`, L7915)

```lean
theorem DPTheory.Paper14.staircase_blackboard_pure_ldp_lower_bound_public_and_est_coins :
∀ {n k d L : ℕ} {𝒰 : Type u_1} {𝒲 : Type u_2} {ℛ : Type u_3} {𝒵 : Type u_4}
  [inst : MeasurableSpace 𝒰] (μ_U : MeasureTheory.Measure 𝒰)
  [MeasureTheory.IsProbabilityMeasure μ_U] [inst_2 : MeasurableSpace 𝒲]
  (μ_W : MeasureTheory.Measure 𝒲) [MeasureTheory.IsProbabilityMeasure μ_W]
  [inst_4 : MeasurableSpace ℛ] [inst_5 : MeasurableSpace 𝒵] [StandardBorelSpace 𝒵] [Nonempty 𝒵],
  2 ≤ L →
    4 * L ≤ d →
      1 ≤ k →
        k ≤ L →
          ∀
            (prot :
              𝒰 → DPTheory.Paper14.BlackboardProtocol n k (DPTheory.Paper14.StaircaseSample d) ℛ 𝒵)
            {ε : ℝ},
            0 < ε →
              (∀ (u : 𝒰), (prot u).IsPureLDP ε) →
                ∀ (est : 𝒰 → 𝒲 → (Fin k → Fin n → 𝒵) → (Fin d → Bool) → ℝ),
                  (∀ (u : 𝒰) (w : 𝒲) (j : Fin L ↪ Fin d),
                      MeasurableSet
                        {z | DPTheory.Paper14.excessSqRisk (est u w z) j < 1 / (8 * ↑L ^ 2)}) →
                    (∀ (u : 𝒰) (j : Fin L ↪ Fin d),
                        MeasureTheory.AEStronglyMeasurable
                          (fun w =>
                            (((prot u).transcriptLaw (DPTheory.Paper14.truncProb j L))
                                {z |
                                  DPTheory.Paper14.excessSqRisk (est u w z) j <
                                    1 / (8 * ↑L ^ 2)}).toReal)
                          μ_W) →
                      (∀ (j : Fin L ↪ Fin d),
                          MeasureTheory.AEStronglyMeasurable
                            (fun u =>
                              ∫ (w : 𝒲),
                                (((prot u).transcriptLaw (DPTheory.Paper14.truncProb j L))
                                    {z |
                                      DPTheory.Paper14.excessSqRisk (est u w z) j <
                                        1 / (8 * ↑L ^ 2)}).toReal ∂μ_W)
                            μ_U) →
                        (∀ (j : Fin L ↪ Fin d),
                            2 / 3 ≤
                              ∫ (u : 𝒰),
                                ∫ (w : 𝒲),
                                  (((prot u).transcriptLaw (DPTheory.Paper14.truncProb j L))
                                      {z |
                                        DPTheory.Paper14.excessSqRisk (est u w z) j <
                                          1 / (8 * ↑L ^ 2)}).toReal ∂μ_W ∂μ_U) →
                          have C_eps :=
                            if k = L then min 1 (2 * Real.exp (-ε))
                            else min (Real.exp ε) (4 * Real.exp (-ε));
                          8 * ↑L ^ 2 / (3 * ↑k * C_eps * (Real.exp ε - 1) ^ 2) *
                              ↑((d - DPTheory.Paper14.progTrunc L k (k - 1)).choose
                                  (DPTheory.Paper14.ceilDiv L k)) ≤
                            ↑n
```

### `DPTheory.Paper14.pureLDP_local_density` (`theorem`, L7977)

```lean
theorem DPTheory.Paper14.pureLDP_local_density :
∀ {𝒳 : Type u_1} {𝒵 : Type u_2} [inst : Fintype 𝒳] [inst_1 : MeasurableSpace 𝒵] (P₀ : 𝒳 → ℝ),
  (∀ (x : 𝒳), 0 < P₀ x) →
    ∑ x, P₀ x = 1 →
      ∀ (Q : 𝒳 → MeasureTheory.Measure 𝒵) [∀ (x : 𝒳), MeasureTheory.IsProbabilityMeasure (Q x)]
        {ε : ℝ},
        0 ≤ ε →
          DPTheory.PureDP Q (fun x x_1 => True) ε →
            have p0 := DPTheory.Paper14.channelMix P₀ Q;
            ∃ c,
              (∀ (x : 𝒳), Measurable fun z => c z x) ∧
                (∀ (z : 𝒵) (x : 𝒳), Real.exp (-ε) ≤ c z x ∧ c z x ≤ Real.exp ε) ∧
                  (∀ (z : 𝒵), ∑ x, P₀ x * c z x = 1) ∧
                    ∀ (P : 𝒳 → ℝ),
                      (∀ (x : 𝒳), 0 ≤ P x) →
                        ∑ x, P x = 1 →
                          (DPTheory.Paper14.channelMix P Q =
                              p0.withDensity fun z => ENNReal.ofReal (∑ x, P x * c z x)) ∧
                            ∫ (z : 𝒵), ∑ x, P x * c z x ∂p0 = 1
```

### `DPTheory.Paper14.seqLDP_hybrid_prefix_dep` (`theorem`, L8151)

```lean
theorem DPTheory.Paper14.seqLDP_hybrid_prefix_dep :
∀ {n k d L : ℕ} {𝒳 : Type u_1} {𝒵 : Type u_2} [inst : Fintype 𝒳] [inst_1 : MeasurableSpace 𝒵]
  (fam : DPTheory.Paper14.TruncatedFamily d L k 𝒳) (prot : DPTheory.Paper14.SeqLDPProtocol n k 𝒳 𝒵)
  (t : ℕ) {j₁ j₂ : Fin L ↪ Fin d},
  (∀ (a : Fin L), ↑a < DPTheory.Paper14.progTrunc L k t → j₁ a = j₂ a) →
    DPTheory.adaptivePi
        (fun s x =>
          prot.roundKernelDist (fun r => fam.P j₁ (DPTheory.Paper14.progTrunc L k (r + 1))) s)
        t () =
      DPTheory.adaptivePi
        (fun s x =>
          prot.roundKernelDist (fun r => fam.P j₂ (DPTheory.Paper14.progTrunc L k (r + 1))) s)
        t ()
```

### `DPTheory.Paper14.seqLDP_kl_fin_and_eq` (`theorem`, L8171)

```lean
theorem DPTheory.Paper14.seqLDP_kl_fin_and_eq :
∀ {n k : ℕ} {𝒳 : Type u_1} {𝒵 : Type u_2} [inst : Fintype 𝒳] [inst_1 : MeasurableSpace 𝒵]
  [StandardBorelSpace 𝒵] (prot : DPTheory.Paper14.SeqLDPProtocol n k 𝒳 𝒵) (P₁ P₂ : ℕ → 𝒳 → ℝ),
  (∀ (s : ℕ) (x : 𝒳), 0 ≤ P₁ s x) →
    (∀ (s : ℕ), ∑ x, P₁ s x = 1) →
      (∀ (s : ℕ) (x : 𝒳), 0 ≤ P₂ s x) →
        (∀ (s : ℕ), ∑ x, P₂ s x = 1) →
          ∀ {C : ℝ},
            0 ≤ C →
              (∀ (t : Fin k) (i : Fin n) (h : Fin ↑t → Fin n → 𝒵),
                  InformationTheory.klDiv (DPTheory.Paper14.channelMix (P₁ ↑t) (prot.Q t i h))
                      (DPTheory.Paper14.channelMix (P₂ ↑t) (prot.Q t i h)) ≤
                    ENNReal.ofReal C) →
                InformationTheory.klDiv (prot.transcriptLawSeq P₁) (prot.transcriptLawSeq P₂) ≠ ⊤ ∧
                  (∀ (t : Fin k),
                      Measurable fun h =>
                        ∑ i ∈ prot.batch t h,
                          (InformationTheory.klDiv
                              (DPTheory.Paper14.channelMix (P₁ ↑t) (prot.Q t i h))
                              (DPTheory.Paper14.channelMix (P₂ ↑t) (prot.Q t i h))).toReal) ∧
                    (InformationTheory.klDiv (prot.transcriptLawSeq P₁)
                          (prot.transcriptLawSeq P₂)).toReal =
                      ∑ t,
                        ∫ (h : Fin ↑t → Fin n → 𝒵),
                          ∑ i ∈ prot.batch t h,
                            (InformationTheory.klDiv
                                (DPTheory.Paper14.channelMix (P₁ ↑t) (prot.Q t i h))
                                (DPTheory.Paper14.channelMix (P₂ ↑t)
                                  (prot.Q t i
                                    h))).toReal ∂DPTheory.adaptivePi
                            (fun s x => prot.roundKernelDist P₁ s) ↑t ()
```

### `DPTheory.Paper14.proposition_4_1_sequential` (`theorem`, L8306)

```lean
theorem DPTheory.Paper14.proposition_4_1_sequential :
∀ {n k d L : ℕ} {𝒳 : Type u_1} {𝒵 : Type u_2} [inst : Fintype 𝒳] [inst_1 : MeasurableSpace 𝒵]
  [StandardBorelSpace 𝒵],
  2 ≤ L →
    L ≤ d →
      1 ≤ k →
        k ≤ L →
          ∀ (fam : DPTheory.Paper14.TruncatedFamily d L k 𝒳)
            (prot : DPTheory.Paper14.SeqLDPProtocol n k 𝒳 𝒵) {ε : ℝ},
            0 ≤ ε →
              prot.IsPureLDP ε →
                have seqHybrid := fun j =>
                  prot.transcriptLawSeq fun s => fam.P j (DPTheory.Paper14.progTrunc L k (s + 1));
                (∀ (j : Fin L ↪ Fin d), MeasureTheory.IsProbabilityMeasure (seqHybrid j)) ∧
                  (∀ (j₁ j₂ : Fin L ↪ Fin d),
                      (∀ (a : Fin L), ↑a < DPTheory.Paper14.progTrunc L k k → j₁ a = j₂ a) →
                        seqHybrid j₁ = seqHybrid j₂) ∧
                    (∀ (j : Fin L ↪ Fin d),
                        InformationTheory.klDiv (seqHybrid j) (prot.transcriptLaw (fam.P j L)) ≠
                          ⊤) ∧
                      (↑(Fintype.card (Fin L ↪ Fin d)))⁻¹ *
                          ∑ j,
                            (InformationTheory.klDiv (seqHybrid j)
                                (prot.transcriptLaw (fam.P j L))).toReal ≤
                        ↑n * fam.κ / (2 * max fam.ρ (Real.exp (-ε))) *
                          (Real.exp (-ε) * (Real.exp ε - 1) ^ 2)
```

### `DPTheory.Paper14.unified_sequential_pure_ldp_contraction` (`theorem`, L8595)

```lean
theorem DPTheory.Paper14.unified_sequential_pure_ldp_contraction :
∀ {n k d L : ℕ} {𝒵 : Type u_1} [inst : MeasurableSpace 𝒵] [StandardBorelSpace 𝒵],
  2 ≤ L →
    4 * L ≤ d →
      1 ≤ k →
        k ≤ L →
          ∀ (prot : DPTheory.Paper14.SeqLDPProtocol n k (DPTheory.Paper14.StaircaseSample d) 𝒵)
            {ε : ℝ},
            0 ≤ ε →
              prot.IsPureLDP ε →
                have seqHybrid := fun j =>
                  prot.transcriptLawSeq fun s =>
                    DPTheory.Paper14.truncProb j (DPTheory.Paper14.progTrunc L k (s + 1));
                (∀ (j : Fin L ↪ Fin d), MeasureTheory.IsProbabilityMeasure (seqHybrid j)) ∧
                  (∀ (j₁ j₂ : Fin L ↪ Fin d),
                      (∀ (a : Fin L), ↑a < DPTheory.Paper14.progTrunc L k k → j₁ a = j₂ a) →
                        seqHybrid j₁ = seqHybrid j₂) ∧
                    (∀ (j : Fin L ↪ Fin d),
                        InformationTheory.klDiv (seqHybrid j)
                            (prot.transcriptLaw (DPTheory.Paper14.truncProb j L)) ≠
                          ⊤) ∧
                      (↑(Fintype.card (Fin L ↪ Fin d)))⁻¹ *
                          ∑ j,
                            (InformationTheory.klDiv (seqHybrid j)
                                (prot.transcriptLaw (DPTheory.Paper14.truncProb j L))).toReal ≤
                        3 * ↑n * min 1 (2 * Real.exp (-ε)) * (Real.exp ε - 1) ^ 2 /
                          (16 * ↑L ^ 2 *
                            ↑((d - DPTheory.Paper14.progTrunc L k (k - 1)).choose
                                (DPTheory.Paper14.ceilDiv L k)))
```

### `DPTheory.Paper14.staircase_sequential_pure_ldp_lower_bound_avg` (`theorem`, L8626)

```lean
theorem DPTheory.Paper14.staircase_sequential_pure_ldp_lower_bound_avg :
∀ {n k d L : ℕ} {𝒵 : Type u_1} [inst : MeasurableSpace 𝒵] [StandardBorelSpace 𝒵],
  2 ≤ L →
    4 * L ≤ d →
      1 ≤ k →
        k ≤ L →
          ∀ (prot : DPTheory.Paper14.SeqLDPProtocol n k (DPTheory.Paper14.StaircaseSample d) 𝒵)
            {ε : ℝ},
            0 < ε →
              prot.IsPureLDP ε →
                ∀ (est : (Fin k → Fin n → 𝒵) → (Fin d → Bool) → ℝ),
                  (∀ (j : Fin L ↪ Fin d),
                      MeasurableSet
                        {z | DPTheory.Paper14.excessSqRisk (est z) j < 1 / (8 * ↑L ^ 2)}) →
                    2 / 3 ≤
                        (↑(Fintype.card (Fin L ↪ Fin d)))⁻¹ *
                          ∑ j,
                            ((prot.transcriptLaw (DPTheory.Paper14.truncProb j L))
                                {z |
                                  DPTheory.Paper14.excessSqRisk (est z) j <
                                    1 / (8 * ↑L ^ 2)}).toReal →
                      8 * ↑L ^ 2 / (3 * min 1 (2 * Real.exp (-ε)) * (Real.exp ε - 1) ^ 2) *
                          ↑((d - DPTheory.Paper14.progTrunc L k (k - 1)).choose
                              (DPTheory.Paper14.ceilDiv L k)) ≤
                        ↑n
```

### `DPTheory.Paper14.staircase_sequential_pure_ldp_lower_bound` (`theorem`, L8683)

```lean
theorem DPTheory.Paper14.staircase_sequential_pure_ldp_lower_bound :
∀ {n k d L : ℕ} {𝒵 : Type u_1} [inst : MeasurableSpace 𝒵] [StandardBorelSpace 𝒵],
  2 ≤ L →
    4 * L ≤ d →
      1 ≤ k →
        k ≤ L →
          ∀ (prot : DPTheory.Paper14.SeqLDPProtocol n k (DPTheory.Paper14.StaircaseSample d) 𝒵)
            {ε : ℝ},
            0 < ε →
              prot.IsPureLDP ε →
                ∀ (est : (Fin k → Fin n → 𝒵) → (Fin d → Bool) → ℝ),
                  (∀ (j : Fin L ↪ Fin d),
                      MeasurableSet
                        {z | DPTheory.Paper14.excessSqRisk (est z) j < 1 / (8 * ↑L ^ 2)}) →
                    (∀ (j : Fin L ↪ Fin d),
                        2 / 3 ≤
                          ((prot.transcriptLaw (DPTheory.Paper14.truncProb j L))
                              {z |
                                DPTheory.Paper14.excessSqRisk (est z) j <
                                  1 / (8 * ↑L ^ 2)}).toReal) →
                      8 * ↑L ^ 2 / (3 * min 1 (2 * Real.exp (-ε)) * (Real.exp ε - 1) ^ 2) *
                          ↑((d - DPTheory.Paper14.progTrunc L k (k - 1)).choose
                              (DPTheory.Paper14.ceilDiv L k)) ≤
                        ↑n
```

### `DPTheory.Paper14.staircase_sequential_pure_ldp_lower_bound_public_coins` (`theorem`, L8707)

```lean
theorem DPTheory.Paper14.staircase_sequential_pure_ldp_lower_bound_public_coins :
∀ {n k d L : ℕ} {𝒰 : Type u_1} {𝒵 : Type u_2} [inst : MeasurableSpace 𝒰]
  (μ_U : MeasureTheory.Measure 𝒰) [MeasureTheory.IsProbabilityMeasure μ_U]
  [inst_2 : MeasurableSpace 𝒵] [StandardBorelSpace 𝒵],
  2 ≤ L →
    4 * L ≤ d →
      1 ≤ k →
        k ≤ L →
          ∀ (prot : 𝒰 → DPTheory.Paper14.SeqLDPProtocol n k (DPTheory.Paper14.StaircaseSample d) 𝒵)
            {ε : ℝ},
            0 < ε →
              (∀ (u : 𝒰), (prot u).IsPureLDP ε) →
                ∀ (est : 𝒰 → (Fin k → Fin n → 𝒵) → (Fin d → Bool) → ℝ),
                  (∀ (u : 𝒰) (j : Fin L ↪ Fin d),
                      MeasurableSet
                        {z | DPTheory.Paper14.excessSqRisk (est u z) j < 1 / (8 * ↑L ^ 2)}) →
                    (∀ (j : Fin L ↪ Fin d),
                        MeasureTheory.AEStronglyMeasurable
                          (fun u =>
                            (((prot u).transcriptLaw (DPTheory.Paper14.truncProb j L))
                                {z |
                                  DPTheory.Paper14.excessSqRisk (est u z) j <
                                    1 / (8 * ↑L ^ 2)}).toReal)
                          μ_U) →
                      (∀ (j : Fin L ↪ Fin d),
                          2 / 3 ≤
                            ∫ (u : 𝒰),
                              (((prot u).transcriptLaw (DPTheory.Paper14.truncProb j L))
                                  {z |
                                    DPTheory.Paper14.excessSqRisk (est u z) j <
                                      1 / (8 * ↑L ^ 2)}).toReal ∂μ_U) →
                        8 * ↑L ^ 2 / (3 * min 1 (2 * Real.exp (-ε)) * (Real.exp ε - 1) ^ 2) *
                            ↑((d - DPTheory.Paper14.progTrunc L k (k - 1)).choose
                                (DPTheory.Paper14.ceilDiv L k)) ≤
                          ↑n
```

### `DPTheory.Paper14.staircase_sequential_pure_ldp_lower_bound_public_and_est_coins` (`theorem`, L8749)

```lean
theorem DPTheory.Paper14.staircase_sequential_pure_ldp_lower_bound_public_and_est_coins :
∀ {n k d L : ℕ} {𝒰 : Type u_1} {𝒲 : Type u_2} {𝒵 : Type u_3} [inst : MeasurableSpace 𝒰]
  (μ_U : MeasureTheory.Measure 𝒰) [MeasureTheory.IsProbabilityMeasure μ_U]
  [inst_2 : MeasurableSpace 𝒲] (μ_W : MeasureTheory.Measure 𝒲)
  [MeasureTheory.IsProbabilityMeasure μ_W] [inst_4 : MeasurableSpace 𝒵] [StandardBorelSpace 𝒵],
  2 ≤ L →
    4 * L ≤ d →
      1 ≤ k →
        k ≤ L →
          ∀ (prot : 𝒰 → DPTheory.Paper14.SeqLDPProtocol n k (DPTheory.Paper14.StaircaseSample d) 𝒵)
            {ε : ℝ},
            0 < ε →
              (∀ (u : 𝒰), (prot u).IsPureLDP ε) →
                ∀ (est : 𝒰 → 𝒲 → (Fin k → Fin n → 𝒵) → (Fin d → Bool) → ℝ),
                  (∀ (u : 𝒰) (w : 𝒲) (j : Fin L ↪ Fin d),
                      MeasurableSet
                        {z | DPTheory.Paper14.excessSqRisk (est u w z) j < 1 / (8 * ↑L ^ 2)}) →
                    (∀ (u : 𝒰) (j : Fin L ↪ Fin d),
                        MeasureTheory.AEStronglyMeasurable
                          (fun w =>
                            (((prot u).transcriptLaw (DPTheory.Paper14.truncProb j L))
                                {z |
                                  DPTheory.Paper14.excessSqRisk (est u w z) j <
                                    1 / (8 * ↑L ^ 2)}).toReal)
                          μ_W) →
                      (∀ (j : Fin L ↪ Fin d),
                          MeasureTheory.AEStronglyMeasurable
                            (fun u =>
                              ∫ (w : 𝒲),
                                (((prot u).transcriptLaw (DPTheory.Paper14.truncProb j L))
                                    {z |
                                      DPTheory.Paper14.excessSqRisk (est u w z) j <
                                        1 / (8 * ↑L ^ 2)}).toReal ∂μ_W)
                            μ_U) →
                        (∀ (j : Fin L ↪ Fin d),
                            2 / 3 ≤
                              ∫ (u : 𝒰),
                                ∫ (w : 𝒲),
                                  (((prot u).transcriptLaw (DPTheory.Paper14.truncProb j L))
                                      {z |
                                        DPTheory.Paper14.excessSqRisk (est u w z) j <
                                          1 / (8 * ↑L ^ 2)}).toReal ∂μ_W ∂μ_U) →
                          8 * ↑L ^ 2 / (3 * min 1 (2 * Real.exp (-ε)) * (Real.exp ε - 1) ^ 2) *
                              ↑((d - DPTheory.Paper14.progTrunc L k (k - 1)).choose
                                  (DPTheory.Paper14.ceilDiv L k)) ≤
                            ↑n
```

### `DPTheory.Paper14.staircase_sequential_approx_ldp_lower_bound_avg` (`theorem`, L8807)

```lean
theorem DPTheory.Paper14.staircase_sequential_approx_ldp_lower_bound_avg :
∀ {n k d L : ℕ} {𝒵 : Type u_1} [inst : MeasurableSpace 𝒵] [StandardBorelSpace 𝒵],
  2 ≤ L →
    4 * L ≤ d →
      1 ≤ k →
        k ≤ L →
          ∀ (prot : DPTheory.Paper14.SeqLDPProtocol n k (DPTheory.Paper14.StaircaseSample d) 𝒵)
            {ε δ : ℝ},
            0 < ε →
              0 ≤ δ →
                ↑n * δ ≤ 1 / 100 →
                  prot.IsApproxLDP ε δ →
                    ∀ (est : (Fin k → Fin n → 𝒵) → (Fin d → Bool) → ℝ),
                      (∀ (j : Fin L ↪ Fin d),
                          MeasurableSet
                            {z | DPTheory.Paper14.excessSqRisk (est z) j < 1 / (8 * ↑L ^ 2)}) →
                        2 / 3 ≤
                            (↑(Fintype.card (Fin L ↪ Fin d)))⁻¹ *
                              ∑ j,
                                ((prot.transcriptLaw (DPTheory.Paper14.truncProb j L))
                                    {z |
                                      DPTheory.Paper14.excessSqRisk (est z) j <
                                        1 / (8 * ↑L ^ 2)}).toReal →
                          8 * ↑L ^ 2 / (25 * Real.sinh (ε / 2) ^ 2) *
                              ↑((d - DPTheory.Paper14.progTrunc L k (k - 1)).choose
                                  (DPTheory.Paper14.ceilDiv L k)) ≤
                            ↑n
```

### `DPTheory.Paper14.staircase_sequential_approx_ldp_lower_bound` (`theorem`, L9165)

```lean
theorem DPTheory.Paper14.staircase_sequential_approx_ldp_lower_bound :
∀ {n k d L : ℕ} {𝒵 : Type u_1} [inst : MeasurableSpace 𝒵] [StandardBorelSpace 𝒵],
  2 ≤ L →
    4 * L ≤ d →
      1 ≤ k →
        k ≤ L →
          ∀ (prot : DPTheory.Paper14.SeqLDPProtocol n k (DPTheory.Paper14.StaircaseSample d) 𝒵)
            {ε δ : ℝ},
            0 < ε →
              0 ≤ δ →
                ↑n * δ ≤ 1 / 100 →
                  prot.IsApproxLDP ε δ →
                    ∀ (est : (Fin k → Fin n → 𝒵) → (Fin d → Bool) → ℝ),
                      (∀ (j : Fin L ↪ Fin d),
                          MeasurableSet
                            {z | DPTheory.Paper14.excessSqRisk (est z) j < 1 / (8 * ↑L ^ 2)}) →
                        (∀ (j : Fin L ↪ Fin d),
                            2 / 3 ≤
                              ((prot.transcriptLaw (DPTheory.Paper14.truncProb j L))
                                  {z |
                                    DPTheory.Paper14.excessSqRisk (est z) j <
                                      1 / (8 * ↑L ^ 2)}).toReal) →
                          8 * ↑L ^ 2 / (25 * Real.sinh (ε / 2) ^ 2) *
                              ↑((d - DPTheory.Paper14.progTrunc L k (k - 1)).choose
                                  (DPTheory.Paper14.ceilDiv L k)) ≤
                            ↑n
```

### `DPTheory.Paper14.staircase_sequential_approx_ldp_lower_bound_public_coins` (`theorem`, L9190)

```lean
theorem DPTheory.Paper14.staircase_sequential_approx_ldp_lower_bound_public_coins :
∀ {n k d L : ℕ} {𝒰 : Type u_1} {𝒵 : Type u_2} [inst : MeasurableSpace 𝒰]
  (μ_U : MeasureTheory.Measure 𝒰) [MeasureTheory.IsProbabilityMeasure μ_U]
  [inst_2 : MeasurableSpace 𝒵] [StandardBorelSpace 𝒵],
  2 ≤ L →
    4 * L ≤ d →
      1 ≤ k →
        k ≤ L →
          ∀ (prot : 𝒰 → DPTheory.Paper14.SeqLDPProtocol n k (DPTheory.Paper14.StaircaseSample d) 𝒵)
            {ε δ : ℝ},
            0 < ε →
              0 ≤ δ →
                ↑n * δ ≤ 1 / 100 →
                  (∀ (u : 𝒰), (prot u).IsApproxLDP ε δ) →
                    ∀ (est : 𝒰 → (Fin k → Fin n → 𝒵) → (Fin d → Bool) → ℝ),
                      (∀ (u : 𝒰) (j : Fin L ↪ Fin d),
                          MeasurableSet
                            {z | DPTheory.Paper14.excessSqRisk (est u z) j < 1 / (8 * ↑L ^ 2)}) →
                        (∀ (j : Fin L ↪ Fin d),
                            MeasureTheory.AEStronglyMeasurable
                              (fun u =>
                                (((prot u).transcriptLaw (DPTheory.Paper14.truncProb j L))
                                    {z |
                                      DPTheory.Paper14.excessSqRisk (est u z) j <
                                        1 / (8 * ↑L ^ 2)}).toReal)
                              μ_U) →
                          (∀ (j : Fin L ↪ Fin d),
                              2 / 3 ≤
                                ∫ (u : 𝒰),
                                  (((prot u).transcriptLaw (DPTheory.Paper14.truncProb j L))
                                      {z |
                                        DPTheory.Paper14.excessSqRisk (est u z) j <
                                          1 / (8 * ↑L ^ 2)}).toReal ∂μ_U) →
                            8 * ↑L ^ 2 / (25 * Real.sinh (ε / 2) ^ 2) *
                                ↑((d - DPTheory.Paper14.progTrunc L k (k - 1)).choose
                                    (DPTheory.Paper14.ceilDiv L k)) ≤
                              ↑n
```

### `DPTheory.Paper14.staircase_sequential_approx_ldp_lower_bound_public_and_est_coins` (`theorem`, L9233)

```lean
theorem DPTheory.Paper14.staircase_sequential_approx_ldp_lower_bound_public_and_est_coins :
∀ {n k d L : ℕ} {𝒰 : Type u_1} {𝒲 : Type u_2} {𝒵 : Type u_3} [inst : MeasurableSpace 𝒰]
  (μ_U : MeasureTheory.Measure 𝒰) [MeasureTheory.IsProbabilityMeasure μ_U]
  [inst_2 : MeasurableSpace 𝒲] (μ_W : MeasureTheory.Measure 𝒲)
  [MeasureTheory.IsProbabilityMeasure μ_W] [inst_4 : MeasurableSpace 𝒵] [StandardBorelSpace 𝒵],
  2 ≤ L →
    4 * L ≤ d →
      1 ≤ k →
        k ≤ L →
          ∀ (prot : 𝒰 → DPTheory.Paper14.SeqLDPProtocol n k (DPTheory.Paper14.StaircaseSample d) 𝒵)
            {ε δ : ℝ},
            0 < ε →
              0 ≤ δ →
                ↑n * δ ≤ 1 / 100 →
                  (∀ (u : 𝒰), (prot u).IsApproxLDP ε δ) →
                    ∀ (est : 𝒰 → 𝒲 → (Fin k → Fin n → 𝒵) → (Fin d → Bool) → ℝ),
                      (∀ (u : 𝒰) (w : 𝒲) (j : Fin L ↪ Fin d),
                          MeasurableSet
                            {z | DPTheory.Paper14.excessSqRisk (est u w z) j < 1 / (8 * ↑L ^ 2)}) →
                        (∀ (u : 𝒰) (j : Fin L ↪ Fin d),
                            MeasureTheory.AEStronglyMeasurable
                              (fun w =>
                                (((prot u).transcriptLaw (DPTheory.Paper14.truncProb j L))
                                    {z |
                                      DPTheory.Paper14.excessSqRisk (est u w z) j <
                                        1 / (8 * ↑L ^ 2)}).toReal)
                              μ_W) →
                          (∀ (j : Fin L ↪ Fin d),
                              MeasureTheory.AEStronglyMeasurable
                                (fun u =>
                                  ∫ (w : 𝒲),
                                    (((prot u).transcriptLaw (DPTheory.Paper14.truncProb j L))
                                        {z |
                                          DPTheory.Paper14.excessSqRisk (est u w z) j <
                                            1 / (8 * ↑L ^ 2)}).toReal ∂μ_W)
                                μ_U) →
                            (∀ (j : Fin L ↪ Fin d),
                                2 / 3 ≤
                                  ∫ (u : 𝒰),
                                    ∫ (w : 𝒲),
                                      (((prot u).transcriptLaw (DPTheory.Paper14.truncProb j L))
                                          {z |
                                            DPTheory.Paper14.excessSqRisk (est u w z) j <
                                              1 / (8 * ↑L ^ 2)}).toReal ∂μ_W ∂μ_U) →
                              8 * ↑L ^ 2 / (25 * Real.sinh (ε / 2) ^ 2) *
                                  ↑((d - DPTheory.Paper14.progTrunc L k (k - 1)).choose
                                      (DPTheory.Paper14.ceilDiv L k)) ≤
                                ↑n
```

### `DPTheory.Paper14.isProbabilityMeasure_rrCoin` (`theorem`, L9302)

```lean
theorem DPTheory.Paper14.isProbabilityMeasure_rrCoin :
MeasureTheory.IsProbabilityMeasure DPTheory.Paper14.rrCoin
```

## 3. Compiled Non-Vacuity Witnesses (3)

### `DPTheory.Paper14.witness_blackboard_pure_ldp_concrete` (`theorem`, L9476)

```lean
theorem DPTheory.Paper14.witness_blackboard_pure_ldp_concrete :
have L := 2;
DPTheory.Paper14.rrBlackboardProt.IsPureLDP (Real.log 3) ∧
  ∀ (est : (Fin 1 → Fin 2 → Bool) → (Fin 8 → Bool) → ℝ),
    ¬∀ (j : Fin L ↪ Fin 8),
        2 / 3 ≤
          ((DPTheory.Paper14.rrBlackboardProt.transcriptLaw (DPTheory.Paper14.truncProb j L))
              {z | DPTheory.Paper14.excessSqRisk (est z) j < 1 / (8 * ↑L ^ 2)}).toReal
```

### `DPTheory.Paper14.witness_sequential_pure_and_approx_ldp_concrete` (`theorem`, L9503)

```lean
theorem DPTheory.Paper14.witness_sequential_pure_and_approx_ldp_concrete :
DPTheory.Paper14.rrSeqProt.IsPureLDP (Real.log 3) ∧
  DPTheory.Paper14.rrSeqProt.IsApproxLDP (Real.log 3) (1 / 200) ∧
    ∀ (est : (Fin 2 → Fin 2 → Bool) → (Fin 8 → Bool) → ℝ),
      ¬∀ (j : Fin 2 ↪ Fin 8),
          2 / 3 ≤
            ((DPTheory.Paper14.rrSeqProt.transcriptLaw (DPTheory.Paper14.truncProb j 2))
                {z | DPTheory.Paper14.excessSqRisk (est z) j < 1 / (8 * 2 ^ 2)}).toReal
```

### `DPTheory.Paper14.witness_bhatia_davis_bregman_and_clip_concrete` (`theorem`, L9540)

```lean
theorem DPTheory.Paper14.witness_bhatia_davis_bregman_and_clip_concrete :
have P₀ := fun x => 1 / 2;
have r_bd := fun b => if b = true then 3 else 1 / 3;
have Q := fun x =>
  ENNReal.ofReal (3 / 4) • MeasureTheory.Measure.dirac x +
    ENNReal.ofReal (1 / 4) • MeasureTheory.Measure.dirac !x;
(∑ x, P₀ x * (r_bd x - ∑ y, P₀ y * r_bd y) ^ 2) / ∑ y, P₀ y * r_bd y ≤
    4 * Real.sinh (Real.log 3 / 2) ^ 2 ∧
  ∃ r_clip,
    (∀ (x z : Bool), Real.exp (-Real.log 3) ≤ r_clip x z ∧ r_clip x z ≤ Real.exp (Real.log 3)) ∧
      DPTheory.PureDP
          (fun x =>
            (DPTheory.Paper14.channelMix P₀ Q).withDensity fun z => ENNReal.ofReal (r_clip x z))
          (fun x x_1 => True) (2 * Real.log 3) ∧
        ∀ (x : Bool),
          DPTheory.tvProb (Q x)
              ((DPTheory.Paper14.channelMix P₀ Q).withDensity fun z =>
                ENNReal.ofReal (r_clip x z)) ≤
            1 / 200
```

## 4. Negative-Control / Anti-Gaming Theorems (3)

### `DPTheory.Paper14.neg_ctrl_zero_measure_not_probLDP` (`theorem`, L9597)

```lean
theorem DPTheory.Paper14.neg_ctrl_zero_measure_not_probLDP :
∀ (ε δ : ℝ),
  have Q0 := fun x => 0;
  DPTheory.PureDP Q0 (fun x x_1 => True) ε ∧
    DPTheory.ApproxDP Q0 (fun x x_1 => True) ε δ ∧
      ¬DPTheory.ProbPureDP Q0 (fun x x_1 => True) ε ∧
        ¬DPTheory.ProbApproxDP Q0 (fun x x_1 => True) ε δ ∧
          ¬MeasureTheory.IsProbabilityMeasure (Q0 false)
```

### `DPTheory.Paper14.neg_ctrl_deterministic_seq_not_ldp` (`theorem`, L9617)

```lean
theorem DPTheory.Paper14.neg_ctrl_deterministic_seq_not_ldp :
have detSeq :=
  { bot := false, batch := fun x x_1 => {0}, hbatch_meas := ⋯, hdisj := ⋯,
    Q := fun x x_1 x_2 xy => MeasureTheory.Measure.dirac xy.2, hQ_meas := ⋯, hQ_prob := ⋯ };
(∀ (ε : ℝ), ¬detSeq.IsPureLDP ε) ∧ ∀ (ε δ : ℝ), δ < 1 → ¬detSeq.IsApproxLDP ε δ
```

### `DPTheory.Paper14.neg_ctrl_deterministic_blackboard_not_pureLDP` (`theorem`, L9654)

```lean
theorem DPTheory.Paper14.neg_ctrl_deterministic_blackboard_not_pureLDP :
have detBB :=
  { ρ := fun x => MeasureTheory.Measure.dirac (), hρ_prob := ⋯, f := fun x x_1 xy x_2 x_3 => xy.2,
    hf_meas := ⋯ };
∀ (ε : ℝ), ¬detBB.IsPureLDP ε
```

## 5. Index of Remaining Public Declarations (2)

| Line | Kind | Declaration |
|---:|---|---|
| L3099 | `def` | `DPTheory.Paper14.measurableEquivFinSnoc` |
| L6936 | `def` | `DPTheory.Paper14.takePrefix` |
