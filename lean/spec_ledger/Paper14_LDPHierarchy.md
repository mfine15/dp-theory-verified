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
| Headline Transitive Local Defs Included | 39 / 39 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 3 |
| Negative-Control / Anti-Gaming Theorems | 3 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (48)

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

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (20)

### `DPTheory.Paper14.chiSqDiv_le_four_sinh_sq_of_pureDP_symm` (`theorem`, L102)

```lean
theorem DPTheory.Paper14.chiSqDiv_le_four_sinh_sq_of_pureDP_symm :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {M : α → MeasureTheory.Measure β}
  [∀ (x : α), MeasureTheory.IsProbabilityMeasure (M x)] {Adj : α → α → Prop} {ε : ℝ},
  DPTheory.PureDP M Adj ε →
    ∀ {x y : α},
      Adj x y → Adj y x → DPTheory.chiSqDiv (M x) (M y) ≤ ENNReal.ofReal (4 * Real.sinh (ε / 2) ^ 2)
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

## 5. Index of Remaining Public Declarations (119)

| Line | Kind | Declaration |
|---:|---|---|
| L77 | `theorem` | `DPTheory.Paper14.four_mul_sinh_half_sq_eq` |
| L95 | `theorem` | `DPTheory.Paper14.exp_neg_mul_exp_sub_one_sq_eq` |
| L112 | `theorem` | `DPTheory.Paper14.bhatia_davis_ratio_variance` |
| L172 | `theorem` | `DPTheory.Paper14.bhatia_davis_ratio_variance_exp` |
| L191 | `theorem` | `DPTheory.Paper14.bhatia_davis_fin` |
| L233 | `theorem` | `DPTheory.Paper14.bhatia_davis_fin_exp` |
| L257 | `def` | `DPTheory.Paper14.bregmanDiv` |
| L261 | `theorem` | `DPTheory.Paper14.bregmanDiv_eq_mul_klFun` |
| L269 | `theorem` | `DPTheory.Paper14.bregmanDiv_nonneg` |
| L275 | `theorem` | `DPTheory.Paper14.klFun_le_sq_div_two_min` |
| L374 | `theorem` | `DPTheory.Paper14.bregmanDiv_le_sq_div_two_min` |
| L390 | `theorem` | `DPTheory.Paper14.conditional_bregman_kl_identity` |
| L575 | `theorem` | `DPTheory.Paper14.conditional_bregman_kl_elimination` |
| L656 | `theorem` | `DPTheory.Paper14.conditional_bregman_kl_elimination_ennreal` |
| L864 | `theorem` | `DPTheory.Paper14.pm1_sq` |
| L867 | `theorem` | `DPTheory.Paper14.pm1_mul_self` |
| L870 | `theorem` | `DPTheory.Paper14.pm1_not` |
| L873 | `theorem` | `DPTheory.Paper14.abs_pm1` |
| L876 | `theorem` | `DPTheory.Paper14.sum_pm1_bool` |
| L885 | `theorem` | `DPTheory.Paper14.unifSampleProb_pos` |
| L888 | `theorem` | `DPTheory.Paper14.sum_unifSampleProb` |
| L910 | `theorem` | `DPTheory.Paper14.abs_walshX` |
| L915 | `theorem` | `DPTheory.Paper14.abs_yWalsh` |
| L919 | `theorem` | `DPTheory.Paper14.walshX_mul` |
| L946 | `theorem` | `DPTheory.Paper14.unifXExp_walshX` |
| L987 | `theorem` | `DPTheory.Paper14.unifExp_yWalsh_zero` |
| L996 | `theorem` | `DPTheory.Paper14.unifExp_yWalsh_mul` |
| L1024 | `def` | `DPTheory.Paper14.yFourier` |
| L1028 | `theorem` | `DPTheory.Paper14.bessel_yWalsh` |
| L1134 | `theorem` | `DPTheory.Paper14.truncDensityRatio_zero` |
| L1138 | `theorem` | `DPTheory.Paper14.truncDensityRatio_full` |
| L1146 | `theorem` | `DPTheory.Paper14.truncDensityRatio_bounds` |
| L1176 | `theorem` | `DPTheory.Paper14.sum_truncProb` |
| L1199 | `theorem` | `DPTheory.Paper14.truncDensityRatio_prefix_congr` |
| L1213 | `theorem` | `DPTheory.Paper14.truncDensityRatio_sub_eq` |
| L1237 | `theorem` | `DPTheory.Paper14.staircase_packing_last_coord` |
| L1346 | `theorem` | `DPTheory.Paper14.ceilDiv_pos` |
| L1350 | `theorem` | `DPTheory.Paper14.ceilDiv_le` |
| L1360 | `theorem` | `DPTheory.Paper14.progTrunc_last_lt` |
| L1369 | `theorem` | `DPTheory.Paper14.progTrunc_step` |
| L1376 | `theorem` | `DPTheory.Paper14.progTrunc_eq_zero_of_eq` |
| L1387 | `def` | `DPTheory.Paper14.suffixSet` |
| L1466 | `theorem` | `DPTheory.Paper14.avg_extSet_suffixSet` |
| L1643 | `theorem` | `DPTheory.Paper14.inv_choose_sum_le_three_halves` |
| L1743 | `theorem` | `DPTheory.Paper14.weighted_parseval_fourier_contraction_round` |
| L2007 | `theorem` | `DPTheory.Paper14.channelMix_apply` |
| L2022 | `theorem` | `DPTheory.Paper14.isProbabilityMeasure_channelMix` |
| L2031 | `theorem` | `DPTheory.Paper14.channelMix_toReal` |
| L2076 | `theorem` | `DPTheory.Paper14.channelMix_withDensity` |
| L2117 | `theorem` | `DPTheory.Paper14.one_sided_clip_approx_ldp` |
| L2387 | `theorem` | `DPTheory.Paper14.measurable_channelMix` |
| L2399 | `theorem` | `DPTheory.Paper14.one_sided_clip_approx_ldp_kernel` |
| L3099 | `def` | `DPTheory.Paper14.measurableEquivFinSnoc` |
| L3120 | `theorem` | `DPTheory.Paper14.klDiv_map_measurableEquiv` |
| L3131 | `theorem` | `DPTheory.Paper14.tvProb_map_measurableEquiv` |
| L3146 | `theorem` | `DPTheory.Paper14.adaptivePi_congr` |
| L3157 | `theorem` | `DPTheory.Paper14.measurable_measure_pi` |
| L3202 | `theorem` | `DPTheory.Paper14.instIsMarkovKernelPiKernel` |
| L3208 | `theorem` | `DPTheory.Paper14.piKernel_apply` |
| L3214 | `theorem` | `DPTheory.Paper14.measurable_klDiv_kernel` |
| L3241 | `theorem` | `DPTheory.Paper14.klDiv_compProd_right_eq_lintegral` |
| L3285 | `theorem` | `DPTheory.Paper14.klDiv_adaptivePi_eq_sum_lintegral` |
| L3305 | `theorem` | `DPTheory.Paper14.tvProb_compProd_le_bound` |
| L3361 | `theorem` | `DPTheory.Paper14.tvProb_adaptivePi_le_bound` |
| L3400 | `theorem` | `DPTheory.Paper14.measurable_transcriptPrefix` |
| L3404 | `theorem` | `DPTheory.Paper14.lintegral_pi_prod_fin` |
| L3474 | `theorem` | `DPTheory.Paper14.BlackboardProtocol.transcriptPrefix_execPrefix` |
| L3493 | `theorem` | `DPTheory.Paper14.BlackboardProtocol.execPrefix_eq_iff` |
| L3550 | `theorem` | `DPTheory.Paper14.BlackboardProtocol.execPrefix_measurable` |
| L3561 | `theorem` | `DPTheory.Paper14.BlackboardProtocol.execFull_measurable` |
| L3571 | `theorem` | `DPTheory.Paper14.BlackboardProtocol.instIsProbabilityMeasureTranscriptMeasure` |
| L3586 | `theorem` | `DPTheory.Paper14.BlackboardProtocol.instIsProbabilityMeasurePrefixMeasure` |
| L3591 | `theorem` | `DPTheory.Paper14.BlackboardProtocol.prefixMeasure_eq_map` |
| L3611 | `theorem` | `DPTheory.Paper14.BlackboardProtocol.prod_prob_sum` |
| L3616 | `theorem` | `DPTheory.Paper14.BlackboardProtocol.isProbabilityMeasure_transcriptLaw` |
| L3622 | `theorem` | `DPTheory.Paper14.BlackboardProtocol.isProbabilityMeasure_prefixLaw` |
| L3636 | `theorem` | `DPTheory.Paper14.BlackboardProtocol.isProbabilityMeasure_jointStepMeasure` |
| L3654 | `theorem` | `DPTheory.Paper14.BlackboardProtocol.jointStepMeasure_fst` |
| L3687 | `def` | `DPTheory.Paper14.BlackboardProtocol.aPostRaw` |
| L3699 | `theorem` | `DPTheory.Paper14.BlackboardProtocol.cStepRaw_measurable` |
| L3704 | `theorem` | `DPTheory.Paper14.BlackboardProtocol.aPostRaw_measurable` |
| L3720 | `theorem` | `DPTheory.Paper14.BlackboardProtocol.cStep_measurable` |
| L3742 | `theorem` | `DPTheory.Paper14.BlackboardProtocol.cStep_bounds` |
| L3751 | `theorem` | `DPTheory.Paper14.BlackboardProtocol.cStep_mean_one` |
| L3775 | `theorem` | `DPTheory.Paper14.BlackboardProtocol.instIsMarkovKernelP0StepKernel` |
| L3785 | `theorem` | `DPTheory.Paper14.BlackboardProtocol.compProd_prefixLaw_p0StepKernel` |
| L3809 | `theorem` | `DPTheory.Paper14.BlackboardProtocol.bbUserKernel_apply` |
| L3829 | `theorem` | `DPTheory.Paper14.BlackboardProtocol.isMarkovKernel_bbUserKernel` |
| L3876 | `theorem` | `DPTheory.Paper14.BlackboardProtocol.isMarkovKernel_bbRoundKernel` |
| L3888 | `theorem` | `DPTheory.Paper14.BlackboardProtocol.transcriptLaw_eq_adaptivePi` |
| L5988 | `theorem` | `DPTheory.Paper14.SeqLDPProtocol.sum_batch_card_le` |
| L5999 | `theorem` | `DPTheory.Paper14.SeqLDPProtocol.measurableSet_batch_eq` |
| L6023 | `theorem` | `DPTheory.Paper14.SeqLDPProtocol.measurable_batch_card` |
| L6055 | `theorem` | `DPTheory.Paper14.SeqLDPProtocol.instIsMarkovKernelRoundKernelData` |
| L6091 | `theorem` | `DPTheory.Paper14.SeqLDPProtocol.instIsMarkovKernelRoundKernelDist` |
| L6106 | `theorem` | `DPTheory.Paper14.SeqLDPProtocol.roundKernelDist_apply` |
| L6116 | `theorem` | `DPTheory.Paper14.SeqLDPProtocol.isMarkovKernel_roundKernelDist` |
| L6129 | `theorem` | `DPTheory.Paper14.SeqLDPProtocol.instIsProbabilityMeasureTranscriptMeasureData` |
| L6139 | `theorem` | `DPTheory.Paper14.SeqLDPProtocol.instIsProbabilityMeasureTranscriptLawSeq` |
| L6148 | `theorem` | `DPTheory.Paper14.SeqLDPProtocol.instIsProbabilityMeasureTranscriptLaw` |
| L6152 | `theorem` | `DPTheory.Paper14.SeqLDPProtocol.transcriptLaw_eq_channelMix_data` |
| L6679 | `theorem` | `DPTheory.Paper14.SeqLDPProtocol.expected_sum_batch_card_le` |
| L6765 | `theorem` | `DPTheory.Paper14.SeqLDPProtocol.exists_clipped_simulation` |
| L6936 | `def` | `DPTheory.Paper14.takePrefix` |
| L6941 | `theorem` | `DPTheory.Paper14.sum_staircase_by_prefix` |
| L6959 | `theorem` | `DPTheory.Paper14.avg_staircase_le_of_prefix_avg_le` |
| L6998 | `theorem` | `DPTheory.Paper14.card_extSet_pred` |
| L7048 | `theorem` | `DPTheory.Paper14.packing_avg_prob_le_sixth` |
| L7116 | `theorem` | `DPTheory.Paper14.avg_klDiv_ge_of_avg_prob_gap` |
| L7162 | `theorem` | `DPTheory.Paper14.exists_seed_avg_ge_of_integral_ge` |
| L7218 | `theorem` | `DPTheory.Paper14.exists_seed_and_coin_avg_ge` |
| L7326 | `theorem` | `DPTheory.Paper14.exp_neg_div_max_half` |
| L7335 | `theorem` | `DPTheory.Paper14.exp_neg_div_max_half_sq` |
| L7355 | `theorem` | `DPTheory.Paper14.bbHybrid_prefix_dep` |
| L7383 | `theorem` | `DPTheory.Paper14.bbHybrid_user_props` |
| L7977 | `theorem` | `DPTheory.Paper14.pureLDP_local_density` |
| L8151 | `theorem` | `DPTheory.Paper14.seqLDP_hybrid_prefix_dep` |
| L8171 | `theorem` | `DPTheory.Paper14.seqLDP_kl_fin_and_eq` |
| L9302 | `theorem` | `DPTheory.Paper14.isProbabilityMeasure_rrCoin` |
