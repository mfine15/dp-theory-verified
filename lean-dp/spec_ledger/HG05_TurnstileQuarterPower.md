# Kernel SpecAudit Ledger: `HG05_TurnstileQuarterPower.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing.

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/HG05_TurnstileQuarterPower.lean` |
| Module | `DPTheory.Papers.HG05_TurnstileQuarterPower` |
| SHA-256 | `611563870a157d4ee6a5d3bf4301a242aaa9e8cb1fa6969bc0af465d35740501` |
| Line Count | 8,029 |
| Total Local Kernel Declarations | 968 |
| User-Visible Declarations | 320 (316 public, 4 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 2 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 1 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 2 |
| Compiled Non-Vacuity Witnesses | 3 |
| Negative-Control / Anti-Gaming Theorems | 3 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Domain / Privacy / Mechanism Definitions (41)

### `DPTheory.HG05.TurnstileEvent` (`inductive`, L86)

```lean
inductive DPTheory.HG05.TurnstileEvent : Type u_1 → Type u_1
  | DPTheory.HG05.TurnstileEvent.insert : {U : Type u_1} → U → DPTheory.HG05.TurnstileEvent U
  | DPTheory.HG05.TurnstileEvent.delete : {U : Type u_1} → U → DPTheory.HG05.TurnstileEvent U
  | DPTheory.HG05.TurnstileEvent.noop : {U : Type u_1} → DPTheory.HG05.TurnstileEvent U
```

### `DPTheory.HG05.TurnstileStream` (`abbrev`, L93)

```lean
abbrev DPTheory.HG05.TurnstileStream :
Type u_1 → ℕ → Type u_1
:=
fun U T => Fin T → DPTheory.HG05.TurnstileEvent U
```

### `DPTheory.HG05.PresenceMode` (`inductive`, L96)

```lean
inductive DPTheory.HG05.PresenceMode : Type
  | DPTheory.HG05.PresenceMode.threshold : DPTheory.HG05.PresenceMode
  | DPTheory.HG05.PresenceMode.nonzero : DPTheory.HG05.PresenceMode
```

### `DPTheory.HG05.deltaEvent` (`def`, L110)

```lean
def DPTheory.HG05.deltaEvent :
{U : Type u_1} → [DecidableEq U] → U → DPTheory.HG05.TurnstileEvent U → ℤ
:=
fun {U} [DecidableEq U] u x =>
  match x with
  | DPTheory.HG05.TurnstileEvent.insert v => if v = u then 1 else 0
  | DPTheory.HG05.TurnstileEvent.delete v => if v = u then -1 else 0
  | DPTheory.HG05.TurnstileEvent.noop => 0
```

### `DPTheory.HG05.presenceInt` (`def`, L134)

```lean
def DPTheory.HG05.presenceInt :
DPTheory.HG05.PresenceMode → ℤ → ℤ
:=
fun mode c =>
  match mode with
  | DPTheory.HG05.PresenceMode.threshold => if 0 < c then 1 else 0
  | DPTheory.HG05.PresenceMode.nonzero => if c ≠ 0 then 1 else 0
```

### `DPTheory.HG05.presence` (`def`, L140)

```lean
def DPTheory.HG05.presence :
DPTheory.HG05.PresenceMode → ℤ → ℝ
:=
fun mode c => ↑(DPTheory.HG05.presenceInt mode c)
```

### `DPTheory.HG05.prefixCount` (`def`, L166)

```lean
def DPTheory.HG05.prefixCount :
{U : Type u_1} → [DecidableEq U] → {T : ℕ} → DPTheory.HG05.TurnstileStream U T → ℕ → U → ℤ
:=
fun {U} [DecidableEq U] {T} x t u => ∑ s, if ↑s < t then DPTheory.HG05.deltaEvent u (x s) else 0
```

### `DPTheory.HG05.distinctCountInt` (`def`, L331)

```lean
def DPTheory.HG05.distinctCountInt :
{U : Type u_1} →
  [DecidableEq U] → {T : ℕ} → DPTheory.HG05.PresenceMode → DPTheory.HG05.TurnstileStream U T → ℕ → ℤ
:=
fun {U} [DecidableEq U] {T} mode x t =>
  ∑ u ∈ DPTheory.HG05.activeUniverse x,
    DPTheory.HG05.presenceInt mode (DPTheory.HG05.prefixCount x t u)
```

### `DPTheory.HG05.distinctCount` (`def`, L336)

```lean
def DPTheory.HG05.distinctCount :
{U : Type u_1} →
  [DecidableEq U] → {T : ℕ} → DPTheory.HG05.PresenceMode → DPTheory.HG05.TurnstileStream U T → ℕ → ℝ
:=
fun {U} [DecidableEq U] {T} mode x t => ↑(DPTheory.HG05.distinctCountInt mode x t)
```

### `DPTheory.HG05.IsStrictTurnstile` (`def`, L385)

```lean
def DPTheory.HG05.IsStrictTurnstile :
{U : Type u_1} → [DecidableEq U] → {T : ℕ} → DPTheory.HG05.TurnstileStream U T → Prop
:=
fun {U} [DecidableEq U] {T} x => ∀ (t : ℕ) (u : U), 0 ≤ DPTheory.HG05.prefixCount x t u
```

### `DPTheory.HG05.EventReplaceAdj` (`abbrev`, L389)

```lean
abbrev DPTheory.HG05.EventReplaceAdj :
{U : Type u_1} →
  [DecidableEq U] →
    {T : ℕ} → DPTheory.HG05.TurnstileStream U T → DPTheory.HG05.TurnstileStream U T → Prop
:=
fun {U} [DecidableEq U] {T} x y => DPTheory.HammingAdj x y
```

### `DPTheory.HG05.EventAddRemoveAdj` (`def`, L394)

```lean
def DPTheory.HG05.EventAddRemoveAdj :
{U : Type u_1} →
  {T : ℕ} → DPTheory.HG05.TurnstileStream U T → DPTheory.HG05.TurnstileStream U T → Prop
:=
fun {U} {T} x y =>
  x = y ∨
    ∃ tStar,
      (∀ (t : Fin T), t ≠ tStar → x t = y t) ∧
        (x tStar = DPTheory.HG05.TurnstileEvent.noop ∨ y tStar = DPTheory.HG05.TurnstileEvent.noop)
```

### `DPTheory.HG05.FixedStream` (`abbrev`, L436)

```lean
abbrev DPTheory.HG05.FixedStream :
ℕ → ℕ → Type
:=
fun n T => Fin T → Fin n → ℤ
```

### `DPTheory.HG05.fixedPrefixCount` (`def`, L439)

```lean
def DPTheory.HG05.fixedPrefixCount :
{n T : ℕ} → DPTheory.HG05.FixedStream n T → ℕ → Fin n → ℤ
:=
fun {n T} z t i => ∑ s, if ↑s < t then z s i else 0
```

### `DPTheory.HG05.FixedStreamBounded` (`def`, L467)

```lean
def DPTheory.HG05.FixedStreamBounded :
{n T : ℕ} → DPTheory.HG05.FixedStream n T → Prop
:=
fun {n T} z => ∀ t ≤ T, ∀ (i : Fin n), |DPTheory.HG05.fixedPrefixCount z t i| ≤ ↑T
```

### `DPTheory.HG05.fixedDistinctCount` (`def`, L471)

```lean
def DPTheory.HG05.fixedDistinctCount :
{n T : ℕ} → DPTheory.HG05.PresenceMode → DPTheory.HG05.FixedStream n T → ℕ → ℝ
:=
fun {n T} mode z t => ∑ i, DPTheory.HG05.presence mode (DPTheory.HG05.fixedPrefixCount z t i)
```

### `DPTheory.HG05.FixedSlotReplaceAdj` (`def`, L475)

```lean
def DPTheory.HG05.FixedSlotReplaceAdj :
{n T : ℕ} → DPTheory.HG05.FixedStream n T → DPTheory.HG05.FixedStream n T → Prop
:=
fun {n T} z₁ z₂ =>
  z₁ = z₂ ∨ ∃ tStar, (∀ (t : Fin T), t ≠ tStar → z₁ t = z₂ t) ∧ #{i | z₁ tStar i ≠ z₂ tStar i} ≤ 2
```

### `DPTheory.HG05.IsOnline` (`def`, L503)

```lean
def DPTheory.HG05.IsOnline :
{X : Type u_1} → {T : ℕ} → ((Fin T → X) → MeasureTheory.Measure (Fin T → ℝ)) → Prop
:=
fun {X} {T} M =>
  ∀ (k : ℕ) (hk : k ≤ T) (x y : Fin T → X),
    (∀ (s : Fin T), ↑s < k → x s = y s) →
      MeasureTheory.Measure.map (DPTheory.HG05.prefixProj k hk) (M x) =
        MeasureTheory.Measure.map (DPTheory.HG05.prefixProj k hk) (M y)
```

### `DPTheory.HG05.readoutVec` (`def`, L1528)

```lean
def DPTheory.HG05.readoutVec :
ℕ → (H : ℕ) → DPTheory.HG05.PresenceMode → DPTheory.HG05.HilbVec H
:=
fun T H mode k s => ↑H * 2 ^ ↑k * DPTheory.HG05.selProb T H mode k s
```

### `DPTheory.HG05.PMFRatioBounded` (`def`, L1777)

```lean
def DPTheory.HG05.PMFRatioBounded :
{Ω : Type u_1} → PMF Ω → PMF Ω → ℝ → Prop
:=
fun {Ω} P Q lam =>
  ∀ (x : Ω),
    ENNReal.ofReal (Real.exp (-lam)) * Q x ≤ P x ∧ P x ≤ ENNReal.ofReal (Real.exp lam) * Q x
```

### `DPTheory.HG05.censoredDiscLapPMF` (`def`, L1823)

```lean
def DPTheory.HG05.censoredDiscLapPMF :
(α : ℝ) → 0 < α → ℝ → ℤ → PMF (Option ℤ)
:=
fun α hα τ c => PMF.map (fun z => DPTheory.HG05.censorInt τ (c + z)) (DPTheory.discLapPMF α hα)
```

### `DPTheory.HG05.someDiscLapPMF` (`def`, L1827)

```lean
def DPTheory.HG05.someDiscLapPMF :
(α : ℝ) → 0 < α → ℤ → PMF (Option ℤ)
:=
fun α hα c => PMF.map (fun z => some (c + z)) (DPTheory.discLapPMF α hα)
```

### `DPTheory.HG05.pmfLLR` (`def`, L1929)

```lean
def DPTheory.HG05.pmfLLR :
{Ω : Type u_1} → PMF Ω → PMF Ω → Ω → ℝ
:=
fun {Ω} P Q x => if P x = 0 then 0 else Real.log ((P x).toReal / (Q x).toReal)
```

### `DPTheory.HG05.transcriptPrefix` (`def`, L2298)

```lean
def DPTheory.HG05.transcriptPrefix :
{Ω : Type u_1} → {m : ℕ} → (k : ℕ) → k ≤ m → (Fin m → Ω) → Fin k → Ω
:=
fun {Ω} {m} k hk ω i => ω ⟨↑i, ⋯⟩
```

### `DPTheory.HG05.adaptivePMF` (`def`, L2302)

```lean
def DPTheory.HG05.adaptivePMF :
((k : ℕ) → (Fin k → Option ℤ) → PMF (Option ℤ)) → (m : ℕ) → PMF (Fin m → Option ℤ)
:=
fun step x => Nat.brecOn x (DPTheory.HG05.adaptivePMF._f step)
```

### `DPTheory.HG05.blockLen` (`def`, L2826)

```lean
def DPTheory.HG05.blockLen :
(D : ℕ) → Fin D → ℕ
:=
fun D idx => 2 ^ (D - 1 - ↑idx)
```

### `DPTheory.HG05.LearnerState` (`structure`, L2978)

```lean
structure DPTheory.HG05.LearnerState : ℕ → ℕ → ℕ → Type
  -- kernel-elaborated fields:
  .counts : {H n D : ℕ} → DPTheory.HG05.LearnerState H n D → Fin n → ℤ
  .pred : {H n D : ℕ} → DPTheory.HG05.LearnerState H n D → Fin D → Fin n → DPTheory.HG05.HilbVec H
  .counter : {H n D : ℕ} → DPTheory.HG05.LearnerState H n D → Fin D → ℕ
```

### `DPTheory.HG05.initLearnerState` (`def`, L2984)

```lean
def DPTheory.HG05.initLearnerState :
(H n D : ℕ) → DPTheory.HG05.LearnerState H n D
:=
fun H n D => { counts := fun x => 0, pred := fun x x_1 => 0, counter := fun x => 0 }
```

### `DPTheory.HG05.parentVec` (`def`, L2999)

```lean
def DPTheory.HG05.parentVec :
{H n D : ℕ} → DPTheory.HG05.LearnerState H n D → Fin D → Fin n → DPTheory.HG05.HilbVec H
:=
fun {H n D} st idx i =>
  if h : 0 < ↑idx then st.pred ⟨↑idx - 1, ⋯⟩ i else DPTheory.HG05.embedVec H (st.counts i)
```

### `DPTheory.HG05.isGoodEmission` (`def`, L3505)

```lean
def DPTheory.HG05.isGoodEmission :
ℝ → ℝ → ℝ → Option ℤ → Prop
:=
fun d A h x =>
  match x with
  | none => |d| ≤ A + 2 * (h + 1)
  | some y => |↑y - d| ≤ h + 1 ∧ A + h + 1 ≤ |↑y|
```

### `DPTheory.HG05.learnerStepPMF` (`def`, L4027)

```lean
def DPTheory.HG05.learnerStepPMF :
{T H n D : ℕ} →
  1 ≤ D →
    DPTheory.HG05.HilbVec H →
      ℝ →
        ℕ →
          (α : ℝ) →
            0 < α →
              ℝ → DPTheory.HG05.FixedStream n T → (k : ℕ) → (Fin k → Option ℤ) → PMF (Option ℤ)
:=
fun {T H n D} hD v η M α hα τ z k hist =>
  have st := DPTheory.HG05.stateBeforeStep hD z v η k hist;
  have idx := DPTheory.HG05.levelOfSubstep D hD (k % D);
  if st.counter idx < M then
    DPTheory.HG05.censoredDiscLapPMF α hα τ ⌊DPTheory.HG05.levelDiscrepancy v st idx⌋
  else PMF.pure none
```

### `DPTheory.HG05.fixedLearnerTranscriptPMF` (`def`, L4038)

```lean
def DPTheory.HG05.fixedLearnerTranscriptPMF :
{T H n D : ℕ} →
  1 ≤ D →
    DPTheory.HG05.HilbVec H →
      ℝ → ℕ → (α : ℝ) → 0 < α → ℝ → DPTheory.HG05.FixedStream n T → PMF (Fin (T * D) → Option ℤ)
:=
fun {T H n D} hD v η M α hα τ z =>
  DPTheory.HG05.adaptivePMF (DPTheory.HG05.learnerStepPMF hD v η M α hα τ z) (T * D)
```

### `DPTheory.HG05.fixedLearnerMech` (`def`, L4076)

```lean
def DPTheory.HG05.fixedLearnerMech :
{T H n D : ℕ} →
  1 ≤ D →
    DPTheory.HG05.HilbVec H →
      ℝ →
        ℕ → (α : ℝ) → 0 < α → ℝ → DPTheory.HG05.FixedStream n T → MeasureTheory.Measure (Fin T → ℝ)
:=
fun {T H n D} hD v η M α hα τ z =>
  MeasureTheory.Measure.map (DPTheory.HG05.fixedDecodeOutput T n D)
    (DPTheory.HG05.fixedLearnerTranscriptPMF hD v η M α hα τ z).toMeasure
```

### `DPTheory.HG05.lightCountInt` (`def`, L4485)

```lean
def DPTheory.HG05.lightCountInt :
{U : Type u_1} →
  [DecidableEq U] →
    {T : ℕ} → ℕ → DPTheory.HG05.PresenceMode → DPTheory.HG05.TurnstileStream U T → ℕ → ℤ
:=
fun {U} [DecidableEq U] {T} w mode x t =>
  ∑ u ∈ DPTheory.HG05.activeUniverse x,
    if DPTheory.HG05.prefixActivity x t u < w then
      DPTheory.HG05.presenceInt mode (DPTheory.HG05.prefixCount x t u)
    else 0
```

### `DPTheory.HG05.heavyStream` (`def`, L4842)

```lean
def DPTheory.HG05.heavyStream :
{U : Type u_1} →
  [DecidableEq U] →
    {T : ℕ} →
      (w : ℕ) → 1 ≤ w → DPTheory.HG05.TurnstileStream U T → DPTheory.HG05.FixedStream (T / w) T
:=
fun {U} [DecidableEq U] {T} w hw x t i =>
  match (x t).item? with
  | none => 0
  | some u =>
    if DPTheory.HG05.itemSlot? w hw x u = some i then DPTheory.HG05.namedJump w x u t else 0
```

### `DPTheory.HG05.fixedErrorBound` (`def`, L6277)

```lean
def DPTheory.HG05.fixedErrorBound :
ℕ → ℕ → ℝ → ℝ → ℝ → ℝ
:=
fun T n ε δ β =>
  ↑(DPTheory.HG05.treeDepth T) *
    (DPTheory.HG05.fixedA T n ε +
      2 * (DPTheory.HG05.calH T (DPTheory.HG05.calLam ε δ (DPTheory.HG05.fixedK T n ε)) β + 1))
```

### `DPTheory.HG05.arbErrorBound` (`def`, L6298)

```lean
def DPTheory.HG05.arbErrorBound :
ℕ → ℝ → ℝ → ℝ → ℝ
:=
fun T ε δ β =>
  min (↑T)
    (↑(DPTheory.HG05.treeDepth T) *
      (DPTheory.HG05.fixedA T (DPTheory.HG05.arbN T ε) ε +
          2 * (DPTheory.HG05.calH T (DPTheory.HG05.calLam ε δ (DPTheory.HG05.arbK T ε)) β + 1) +
        DPTheory.HG05.calH0 T (DPTheory.HG05.calLam ε δ (DPTheory.HG05.arbK T ε)) β))
```

### `DPTheory.HG05.lightStepPMF` (`def`, L6697)

```lean
def DPTheory.HG05.lightStepPMF :
{U : Type u_1} →
  [DecidableEq U] →
    {T D : ℕ} →
      1 ≤ D →
        ℕ →
          DPTheory.HG05.PresenceMode →
            (α0 : ℝ) →
              0 < α0 →
                DPTheory.HG05.TurnstileStream U T → (k : ℕ) → (Fin k → Option ℤ) → PMF (Option ℤ)
:=
fun {U} [DecidableEq U] {T D} hD w mode α0 hα0 x k _hist =>
  if ht : k / D < T then
    let t := ⟨k / D, ht⟩;
    let j := ⟨k % D, ⋯⟩;
    if 2 ^ ↑j ∣ ↑t + 1 then
      DPTheory.HG05.someDiscLapPMF α0 hα0 (DPTheory.HG05.lightNodeVal w mode x t j)
    else PMF.pure none
  else PMF.pure none
```

### `DPTheory.HG05.combinedStepPMF` (`def`, L6714)

```lean
def DPTheory.HG05.combinedStepPMF :
{U : Type u_1} →
  [DecidableEq U] →
    {T H D : ℕ} →
      1 ≤ D →
        (w : ℕ) →
          1 ≤ w →
            DPTheory.HG05.PresenceMode →
              DPTheory.HG05.HilbVec H →
                ℝ →
                  ℕ →
                    (α0 : ℝ) →
                      0 < α0 →
                        (α : ℝ) →
                          0 < α →
                            ℝ →
                              DPTheory.HG05.TurnstileStream U T →
                                (k : ℕ) → (Fin k → Option ℤ) → PMF (Option ℤ)
:=
fun {U} [DecidableEq U] {T H D} hD w hw mode v η M α0 hα0 α hα τ x k hist =>
  if hk : k < T * D then DPTheory.HG05.lightStepPMF hD w mode α0 hα0 x k hist
  else
    DPTheory.HG05.learnerStepPMF hD v η M α hα τ (DPTheory.HG05.heavyStream w hw x) (k - T * D)
      (DPTheory.HG05.dropPrefix (T * D) k ⋯ hist)
```

### `DPTheory.HG05.arbTranscriptPMF` (`def`, L6726)

```lean
def DPTheory.HG05.arbTranscriptPMF :
{U : Type u_1} →
  [DecidableEq U] →
    {T H D : ℕ} →
      1 ≤ D →
        (w : ℕ) →
          1 ≤ w →
            DPTheory.HG05.PresenceMode →
              DPTheory.HG05.HilbVec H →
                ℝ →
                  ℕ →
                    (α0 : ℝ) →
                      0 < α0 →
                        (α : ℝ) →
                          0 < α →
                            ℝ →
                              DPTheory.HG05.TurnstileStream U T →
                                PMF (Fin (T * D + T * D) → Option ℤ)
:=
fun {U} [DecidableEq U] {T H D} hD w hw mode v η M α0 hα0 α hα τ x =>
  DPTheory.HG05.adaptivePMF (DPTheory.HG05.combinedStepPMF hD w hw mode v η M α0 hα0 α hα τ x)
    (T * D + T * D)
```

### `DPTheory.HG05.arbMech` (`def`, L6864)

```lean
def DPTheory.HG05.arbMech :
{U : Type u_1} →
  [DecidableEq U] →
    {T H D : ℕ} →
      1 ≤ D →
        T ≤ 2 ^ (D - 1) →
          (w : ℕ) →
            1 ≤ w →
              DPTheory.HG05.PresenceMode →
                DPTheory.HG05.HilbVec H →
                  ℝ →
                    ℕ →
                      (α0 : ℝ) →
                        0 < α0 →
                          (α : ℝ) →
                            0 < α →
                              ℝ →
                                DPTheory.HG05.TurnstileStream U T →
                                  MeasureTheory.Measure (Fin T → ℝ)
:=
fun {U} [DecidableEq U] {T H D} hD hTD w hw mode v η M α0 hα0 α hα τ x =>
  MeasureTheory.Measure.map (DPTheory.HG05.arbDecodeOutput hD hTD)
    (DPTheory.HG05.arbTranscriptPMF hD w hw mode v η M α0 hα0 α hα τ x).toMeasure
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (20)

### `DPTheory.HG05.oneAtom_step_mgf_le_one` (`theorem`, L1994)

```lean
theorem DPTheory.HG05.oneAtom_step_mgf_le_one :
∀ {Ω : Type u_1} {P Q : PMF Ω} {isNull : Ω → Bool},
  (∀ (x y : Ω), isNull x = true → isNull y = true → x = y) →
    ∀ {a lam : ℝ},
      1 ≤ a →
        0 ≤ lam →
          a * lam ≤ 1 / 16 →
            DPTheory.HG05.PMFRatioBounded P Q lam →
              ∑' (x : Ω),
                  P x *
                    ENNReal.ofReal
                      (Real.exp
                        (a * DPTheory.HG05.pmfLLR P Q x -
                          64 * a ^ 2 * lam ^ 2 * if isNull x = true then 0 else 1)) ≤
                1
```

### `DPTheory.HG05.adaptivePMF_mgf_le_one` (`theorem`, L2550)

```lean
theorem DPTheory.HG05.adaptivePMF_mgf_le_one :
∀ {stepP stepQ : (k : ℕ) → (Fin k → Option ℤ) → PMF (Option ℤ)}
  (mark : (k : ℕ) → (Fin k → Option ℤ) → Bool) {a lam : ℝ},
  1 ≤ a →
    0 ≤ lam →
      a * lam ≤ 1 / 16 →
        ∀ (m : ℕ),
          (∀ k < m,
              ∀ (hist : Fin k → Option ℤ),
                if mark k hist = true then
                  DPTheory.HG05.PMFRatioBounded (stepP k hist) (stepQ k hist) lam
                else stepP k hist = stepQ k hist) →
            ∑' (ω : Fin m → Option ℤ),
                (DPTheory.HG05.adaptivePMF stepP m) ω *
                  ENNReal.ofReal
                    (Real.exp
                      (a *
                          DPTheory.HG05.pmfLLR (DPTheory.HG05.adaptivePMF stepP m)
                            (DPTheory.HG05.adaptivePMF stepQ m) ω -
                        64 * a ^ 2 * lam ^ 2 * ↑(DPTheory.HG05.totalCharge mark m ω))) ≤
              1
```

### `DPTheory.HG05.adaptivePMF_epsDeltaClose` (`theorem`, L2690)

```lean
theorem DPTheory.HG05.adaptivePMF_epsDeltaClose :
∀ {stepP stepQ : (k : ℕ) → (Fin k → Option ℤ) → PMF (Option ℤ)}
  (mark : (k : ℕ) → (Fin k → Option ℤ) → Bool) {a lam ε δ : ℝ} {K m : ℕ},
  1 ≤ a →
    0 ≤ lam →
      a * lam ≤ 1 / 16 →
        0 < δ →
          64 * a ^ 2 * lam ^ 2 * ↑K - a * ε ≤ Real.log δ →
            (∀ k < m,
                ∀ (hist : Fin k → Option ℤ),
                  if mark k hist = true then
                    DPTheory.HG05.PMFRatioBounded (stepP k hist) (stepQ k hist) lam
                  else stepP k hist = stepQ k hist) →
              (∀ (ω : Fin m → Option ℤ),
                  (DPTheory.HG05.adaptivePMF stepP m) ω ≠ 0 →
                    DPTheory.HG05.totalCharge mark m ω ≤ K) →
                DPTheory.EpsDeltaClose (DPTheory.HG05.adaptivePMF stepP m).toMeasure
                  (DPTheory.HG05.adaptivePMF stepQ m).toMeasure ε δ
```

### `DPTheory.HG05.replayStateAfter_slot_perm` (`theorem`, L3224)

```lean
theorem DPTheory.HG05.replayStateAfter_slot_perm :
∀ {T H n D : ℕ} (hD : 1 ≤ D) (z : DPTheory.HG05.FixedStream n T) (π : Equiv.Perm (Fin n))
  (v : DPTheory.HG05.HilbVec H) (η : ℝ) (k : ℕ) (hist : Fin k → Option ℤ),
  (∀ (i : Fin n),
      (DPTheory.HG05.replayStateAfter hD (fun t j => z t (π j)) v η k hist).counts i =
        (DPTheory.HG05.replayStateAfter hD z v η k hist).counts (π i)) ∧
    ∀ (idx : Fin D) (i : Fin n),
      (DPTheory.HG05.replayStateAfter hD (fun t j => z t (π j)) v η k hist).pred idx i =
        (DPTheory.HG05.replayStateAfter hD z v η k hist).pred idx (π i)
```

### `DPTheory.HG05.replayStateAfter_slot_locality` (`theorem`, L3289)

```lean
theorem DPTheory.HG05.replayStateAfter_slot_locality :
∀ {T H n D : ℕ} (hD : 1 ≤ D) (z₁ z₂ : DPTheory.HG05.FixedStream n T) (v : DPTheory.HG05.HilbVec H)
  (η : ℝ) (idx : Fin D) (i : Fin n),
  ∀ k ≤ T * D,
    ∀ (hist : Fin k → Option ℤ),
      (∀ (s : Fin T),
          (k ≠ 0 → DPTheory.HG05.blockStart D idx ((k - 1) / D) ≤ ↑s ∧ ↑s ≤ (k - 1) / D) →
            z₁ s i = z₂ s i) →
        (DPTheory.HG05.replayStateAfter hD z₁ v η k hist).pred idx i =
          (DPTheory.HG05.replayStateAfter hD z₂ v η k hist).pred idx i
```

### `DPTheory.HG05.levelDiscrepancy_eq_of_parentBlock_eq` (`theorem`, L3374)

```lean
theorem DPTheory.HG05.levelDiscrepancy_eq_of_parentBlock_eq :
∀ {T H n D : ℕ} (hD : 1 ≤ D) (z₁ z₂ : DPTheory.HG05.FixedStream n T) (π : Equiv.Perm (Fin n))
  (v : DPTheory.HG05.HilbVec H) (η : ℝ) {k : ℕ},
  k < T * D →
    ∀ (hist : Fin k → Option ℤ) (idx : Fin D),
      (∀ (i : Fin n) (s : Fin T),
          DPTheory.HG05.parentBlockStart D idx (k / D) ≤ ↑s → ↑s ≤ k / D → z₁ s i = z₂ s (π i)) →
        DPTheory.HG05.levelDiscrepancy v (DPTheory.HG05.stateBeforeStep hD z₁ v η k hist) idx =
          DPTheory.HG05.levelDiscrepancy v (DPTheory.HG05.stateBeforeStep hD z₂ v η k hist) idx
```

### `DPTheory.HG05.abs_levelDiscrepancy_sub_le` (`theorem`, L3407)

```lean
theorem DPTheory.HG05.abs_levelDiscrepancy_sub_le :
∀ {T H n D : ℕ} (hD : 1 ≤ D),
  1 ≤ H →
    ∀ (z₁ z₂ : DPTheory.HG05.FixedStream n T) (π : Equiv.Perm (Fin n)) (v : DPTheory.HG05.HilbVec H)
      {B : ℝ},
      DPTheory.HG05.hNorm H v ≤ B →
        ∀ (η : ℝ) {k : ℕ},
          k < T * D →
            ∀ (hist : Fin k → Option ℤ) (idx : Fin D) {badSlots : Finset (Fin n)},
              #badSlots ≤ 2 →
                (∀ i ∉ badSlots, ∀ (s : Fin T), ↑s ≤ k / D → z₁ s i = z₂ s (π i)) →
                  |DPTheory.HG05.levelDiscrepancy v (DPTheory.HG05.stateBeforeStep hD z₁ v η k hist)
                          idx -
                        DPTheory.HG05.levelDiscrepancy v
                          (DPTheory.HG05.stateBeforeStep hD z₂ v η k hist) idx| ≤
                    8 * B
```

### `DPTheory.HG05.learner_potential_invariant` (`theorem`, L3569)

```lean
theorem DPTheory.HG05.learner_potential_invariant :
∀ {T H n D M : ℕ} (hD : 1 ≤ D),
  1 ≤ H →
    1 ≤ n →
      ∀ (z : DPTheory.HG05.FixedStream n T) (v : DPTheory.HG05.HilbVec H) {B ε A η h : ℝ},
        0 < B →
          DPTheory.HG05.normSq H v ≤ B ^ 2 →
            0 < ε →
              A = B * √(↑n / ε) →
                η = A / (↑n * B ^ 2) →
                  ↑n * ε < ↑M →
                    ∀ (ω : Fin (T * D) → Option ℤ),
                      (∀ (k : Fin (T * D)),
                          (DPTheory.HG05.stateBeforeStep hD z v η (↑k)
                                    (DPTheory.HG05.transcriptPrefix ↑k ⋯ ω)).counter
                                (DPTheory.HG05.levelOfSubstep D hD (↑k % D)) <
                              M →
                            DPTheory.HG05.isGoodEmission
                              (DPTheory.HG05.levelDiscrepancy v
                                (DPTheory.HG05.stateBeforeStep hD z v η (↑k)
                                  (DPTheory.HG05.transcriptPrefix ↑k ⋯ ω))
                                (DPTheory.HG05.levelOfSubstep D hD (↑k % D)))
                              A h (ω k)) →
                        ∀ (k : ℕ) (hk : k ≤ T * D) (idx : Fin D),
                          DPTheory.HG05.levelPotential
                                (DPTheory.HG05.replayStateAfter hD z v η k
                                  (DPTheory.HG05.transcriptPrefix k hk ω))
                                idx +
                              ↑((DPTheory.HG05.replayStateAfter hD z v η k
                                        (DPTheory.HG05.transcriptPrefix k hk ω)).counter
                                    idx) /
                                ε ≤
                            ↑n
```

### `DPTheory.HG05.learner_good_noise_accuracy` (`theorem`, L3792)

```lean
theorem DPTheory.HG05.learner_good_noise_accuracy :
∀ {T H n D M : ℕ} (hD : 1 ≤ D),
  1 ≤ H →
    2 * T + 1 ≤ 2 ^ H →
      1 ≤ n →
        ∀ (mode : DPTheory.HG05.PresenceMode) (z : DPTheory.HG05.FixedStream n T),
          DPTheory.HG05.FixedStreamBounded z →
            ∀ {B ε A η h : ℝ},
              0 < B →
                DPTheory.HG05.normSq H (DPTheory.HG05.readoutVec T H mode) ≤ B ^ 2 →
                  0 < ε →
                    A = B * √(↑n / ε) →
                      η = A / (↑n * B ^ 2) →
                        0 ≤ h →
                          ↑n * ε < ↑M →
                            ∀ (ω : Fin (T * D) → Option ℤ),
                              (∀ (k : Fin (T * D)),
                                  (DPTheory.HG05.stateBeforeStep hD z
                                            (DPTheory.HG05.readoutVec T H mode) η (↑k)
                                            (DPTheory.HG05.transcriptPrefix ↑k ⋯ ω)).counter
                                        (DPTheory.HG05.levelOfSubstep D hD (↑k % D)) <
                                      M →
                                    DPTheory.HG05.isGoodEmission
                                      (DPTheory.HG05.levelDiscrepancy
                                        (DPTheory.HG05.readoutVec T H mode)
                                        (DPTheory.HG05.stateBeforeStep hD z
                                          (DPTheory.HG05.readoutVec T H mode) η (↑k)
                                          (DPTheory.HG05.transcriptPrefix ↑k ⋯ ω))
                                        (DPTheory.HG05.levelOfSubstep D hD (↑k % D)))
                                      A h (ω k)) →
                                ∀ (t : Fin T),
                                  |∑ r, DPTheory.HG05.emissionVal (ω ⟨↑t * D + ↑r, ⋯⟩) -
                                        DPTheory.HG05.fixedDistinctCount mode z (↑t + 1)| ≤
                                    ↑D * (A + 2 * (h + 1))
```

### `DPTheory.HG05.learner_marked_charge_le` (`theorem`, L4326)

```lean
theorem DPTheory.HG05.learner_marked_charge_le :
∀ {T H n D : ℕ} (hD : 1 ≤ D),
  T ≤ 2 ^ (D - 1) →
    ∀ (v : DPTheory.HG05.HilbVec H) (η : ℝ) (M : ℕ) (α : ℝ) (hα : 0 < α) (τ : ℝ)
      (z : DPTheory.HG05.FixedStream n T) (changedTimes : Finset (Fin T))
      (ω : Fin (T * D) → Option ℤ),
      (DPTheory.HG05.fixedLearnerTranscriptPMF hD v η M α hα τ z) ω ≠ 0 →
        have mark := fun k x =>
          decide
            (∃ s ∈ changedTimes,
              DPTheory.HG05.parentBlockStart D (DPTheory.HG05.levelOfSubstep D hD (k % D)) (k / D) ≤
                  ↑s ∧
                ↑s ≤ k / D);
        DPTheory.HG05.totalCharge mark (T * D) ω ≤ 2 * #changedTimes * M * D
```

### `DPTheory.HG05.fixedLearnerTranscript_probApproxDP` (`theorem`, L4388)

```lean
theorem DPTheory.HG05.fixedLearnerTranscript_probApproxDP :
∀ {T H n D M : ℕ} (hD : 1 ≤ D),
  1 ≤ H →
    T ≤ 2 ^ (D - 1) →
      ∀ (v : DPTheory.HG05.HilbVec H) {B : ℕ} (hB : 1 ≤ B),
        DPTheory.HG05.hNorm H v ≤ ↑B →
          ∀ (η τ : ℝ) {a lam ε δ : ℝ},
            1 ≤ a →
              ∀ (hlam : 0 < lam),
                a * lam ≤ 1 / 16 →
                  0 ≤ ε →
                    0 < δ →
                      64 * a ^ 2 * lam ^ 2 * ↑(2 * M * D) - a * ε ≤ Real.log δ →
                        let α := lam / ↑(8 * B);
                        have hα := ⋯;
                        DPTheory.ProbApproxDP
                          (fun z =>
                            (DPTheory.HG05.fixedLearnerTranscriptPMF hD v η M α hα τ z).toMeasure)
                          DPTheory.HG05.FixedSlotReplaceAdj ε δ
```

### `DPTheory.HG05.dyadicDecompAux_spec` (`theorem`, L5091)

```lean
theorem DPTheory.HG05.dyadicDecompAux_spec :
∀ (target m pos : ℕ),
  2 ^ m ∣ pos →
    pos ≤ target →
      target < pos + 2 ^ m →
        (DPTheory.HG05.dyadicDecompAux target m pos).length ≤ m ∧
          (∀ p ∈ DPTheory.HG05.dyadicDecompAux target m pos,
              1 ≤ p.1 ∧ p.1 ≤ target ∧ p.2 < m ∧ 2 ^ p.2 ∣ p.1) ∧
            ∀ (f : ℕ → ℤ),
              (List.map (fun p => f p.1 - f (p.1 - 2 ^ p.2))
                    (DPTheory.HG05.dyadicDecompAux target m pos)).sum =
                f target - f pos
```

### `DPTheory.HG05.exists_slot_perm_matching` (`theorem`, L5721)

```lean
theorem DPTheory.HG05.exists_slot_perm_matching :
∀ {U : Type u_1} [inst : DecidableEq U] {T w : ℕ} (hw : 1 ≤ w)
  {x y : DPTheory.HG05.TurnstileStream U T} {tStar : Fin T},
  (∀ (t : Fin T), t ≠ tStar → x t = y t) →
    ∃ π badSlots changedTimes,
      #badSlots ≤ 2 ∧
        #changedTimes ≤ 4 ∧
          (∀ i ∉ badSlots,
              ∀ (s : Fin T),
                DPTheory.HG05.heavyStream w hw x s i = DPTheory.HG05.heavyStream w hw y s (π i)) ∧
            ∀ s ∉ changedTimes,
              ∀ (i : Fin (T / w)),
                DPTheory.HG05.heavyStream w hw x s i = DPTheory.HG05.heavyStream w hw y s (π i)
```

### `DPTheory.HG05.fixedUniverse_main_theorem` (`theorem`, L6415)

```lean
theorem DPTheory.HG05.fixedUniverse_main_theorem :
∀ {T n : ℕ},
  1 ≤ T →
    1 ≤ n →
      ∀ {ε δ β : ℝ},
        0 < ε →
          ε ≤ 1 →
            0 < δ →
              δ ≤ 1 / 2 →
                0 < β →
                  β < 1 →
                    ∀ (mode : DPTheory.HG05.PresenceMode),
                      ∃ M_mech,
                        DPTheory.HG05.IsOnline M_mech ∧
                          DPTheory.ProbApproxDP M_mech DPTheory.HG05.FixedSlotReplaceAdj ε δ ∧
                            ∀ (z : DPTheory.HG05.FixedStream n T),
                              DPTheory.HG05.FixedStreamBounded z →
                                (M_mech z)
                                    {y |
                                      ∃ t,
                                        DPTheory.HG05.fixedErrorBound T n ε δ β <
                                          |y t -
                                              DPTheory.HG05.fixedDistinctCount mode z (↑t + 1)|} ≤
                                  ENNReal.ofReal β
```

### `DPTheory.HG05.fixedErrorBound_rate` (`theorem`, L6560)

```lean
theorem DPTheory.HG05.fixedErrorBound_rate :
∀ {T n : ℕ},
  1 ≤ T →
    1 ≤ n →
      ∀ {ε δ β : ℝ},
        0 < ε →
          ε ≤ 1 →
            0 < δ →
              δ ≤ 1 / 2 →
                0 < β →
                  β < 1 →
                    DPTheory.HG05.fixedErrorBound T n ε δ β ≤
                      2000 * ↑(DPTheory.HG05.treeDepth T) * √↑(DPTheory.HG05.treeDepth T) *
                              ↑(DPTheory.HG05.embedB T) *
                            (DPTheory.HG05.calL T β + 1) *
                          Real.log (1 / δ) *
                        (√(↑n / ε) + 1 / ε)
```

### `DPTheory.HG05.arbTranscriptPMF_learner_support` (`theorem`, L6817)

```lean
theorem DPTheory.HG05.arbTranscriptPMF_learner_support :
∀ {U : Type u_1} [inst : DecidableEq U] {T H D : ℕ} (hD : 1 ≤ D) (w : ℕ) (hw : 1 ≤ w)
  (mode : DPTheory.HG05.PresenceMode) (v : DPTheory.HG05.HilbVec H) (η : ℝ) (M : ℕ) (α0 : ℝ)
  (hα0 : 0 < α0) (α : ℝ) (hα : 0 < α) (τ : ℝ) (x : DPTheory.HG05.TurnstileStream U T)
  (ω : Fin (T * D + T * D) → Option ℤ),
  (DPTheory.HG05.arbTranscriptPMF hD w hw mode v η M α0 hα0 α hα τ x) ω ≠ 0 →
    ((DPTheory.HG05.fixedLearnerTranscriptPMF hD v η M α hα τ (DPTheory.HG05.heavyStream w hw x))
        fun i => ω ⟨T * D + ↑i, ⋯⟩) ≠
      0
```

### `DPTheory.HG05.arbTranscript_probApproxDP` (`theorem`, L6976)

```lean
theorem DPTheory.HG05.arbTranscript_probApproxDP :
∀ {U : Type u_1} [inst : DecidableEq U] {T H D M : ℕ} (hD : 1 ≤ D),
  1 ≤ H →
    T ≤ 2 ^ (D - 1) →
      ∀ (w : ℕ) (hw : 1 ≤ w) (mode : DPTheory.HG05.PresenceMode) (v : DPTheory.HG05.HilbVec H)
        {B : ℕ} (hB : 1 ≤ B),
        DPTheory.HG05.hNorm H v ≤ ↑B →
          ∀ (η τ : ℝ) {a lam ε δ : ℝ},
            1 ≤ a →
              ∀ (hlam : 0 < lam),
                a * lam ≤ 1 / 16 →
                  0 ≤ ε →
                    0 < δ →
                      64 * a ^ 2 * lam ^ 2 * ↑(D * (8 * M + 2 * (w + 1))) - a * ε ≤ Real.log δ →
                        let α0 := lam / 4;
                        have hα0 := ⋯;
                        let α := lam / ↑(8 * B);
                        have hα := ⋯;
                        DPTheory.ProbApproxDP
                          (fun x =>
                            (DPTheory.HG05.arbTranscriptPMF hD w hw mode v η M α0 hα0 α hα τ
                                x).toMeasure)
                          DPTheory.HG05.EventReplaceAdj ε δ
```

### `DPTheory.HG05.arbitraryUniverse_quarterPower_theorem` (`theorem`, L7153)

```lean
theorem DPTheory.HG05.arbitraryUniverse_quarterPower_theorem :
∀ {U : Type u_1} [inst : DecidableEq U] {T : ℕ},
  1 ≤ T →
    ∀ {ε δ β : ℝ},
      0 < ε →
        ε ≤ 1 →
          0 < δ →
            δ ≤ 1 / 2 →
              0 < β →
                β < 1 →
                  ∀ (mode : DPTheory.HG05.PresenceMode),
                    ∃ M_mech,
                      DPTheory.HG05.IsOnline M_mech ∧
                        DPTheory.ProbApproxDP M_mech DPTheory.HG05.EventReplaceAdj ε δ ∧
                          DPTheory.ProbApproxDP M_mech DPTheory.HG05.EventAddRemoveAdj ε δ ∧
                            ∀ (x : DPTheory.HG05.TurnstileStream U T),
                              (M_mech x)
                                  {y |
                                    ∃ t,
                                      DPTheory.HG05.arbErrorBound T ε δ β <
                                        |y t - DPTheory.HG05.distinctCount mode x (↑t + 1)|} ≤
                                ENNReal.ofReal β
```

### `DPTheory.HG05.arbErrorBound_quarterPower_rate` (`theorem`, L7492)

```lean
theorem DPTheory.HG05.arbErrorBound_quarterPower_rate :
∀ {T : ℕ},
  1 ≤ T →
    ∀ {ε δ β : ℝ},
      0 < ε →
        ε ≤ 1 →
          0 < δ →
            δ ≤ 1 / 2 →
              0 < β →
                β < 1 →
                  DPTheory.HG05.arbErrorBound T ε δ β ≤
                    4000 * ↑(DPTheory.HG05.treeDepth T) * √↑(DPTheory.HG05.treeDepth T) *
                            ↑(DPTheory.HG05.embedB T) *
                          (DPTheory.HG05.calL T β + 1) *
                        Real.log (1 / δ) *
                      (↑T ^ (1 / 4) / ε ^ (3 / 4))
```

### `DPTheory.HG05.strictTurnstile_quarterPower_corollary` (`theorem`, L7723)

```lean
theorem DPTheory.HG05.strictTurnstile_quarterPower_corollary :
∀ {U : Type u_1} [inst : DecidableEq U] {T : ℕ},
  1 ≤ T →
    ∀ {ε δ β : ℝ},
      0 < ε →
        ε ≤ 1 →
          0 < δ →
            δ ≤ 1 / 2 →
              0 < β →
                β < 1 →
                  ∃ M_mech,
                    DPTheory.HG05.IsOnline M_mech ∧
                      DPTheory.ProbApproxDP M_mech DPTheory.HG05.EventReplaceAdj ε δ ∧
                        DPTheory.ProbApproxDP M_mech DPTheory.HG05.EventAddRemoveAdj ε δ ∧
                          ∀ (x : DPTheory.HG05.TurnstileStream U T),
                            DPTheory.HG05.IsStrictTurnstile x →
                              (M_mech x)
                                  {y |
                                    ∃ t,
                                      4000 * ↑(DPTheory.HG05.treeDepth T) *
                                                  √↑(DPTheory.HG05.treeDepth T) *
                                                ↑(DPTheory.HG05.embedB T) *
                                              (DPTheory.HG05.calL T β + 1) *
                                            Real.log (1 / δ) *
                                          (↑T ^ (1 / 4) / ε ^ (3 / 4)) <
                                        |y t -
                                            DPTheory.HG05.distinctCount
                                              DPTheory.HG05.PresenceMode.threshold x (↑t + 1)|} ≤
                                ENNReal.ofReal β
```

## 3. Compiled Non-Vacuity Witnesses (3)

### `DPTheory.HG05.embedVec_nonvacuity_witness` (`theorem`, L7870)

```lean
theorem DPTheory.HG05.embedVec_nonvacuity_witness :
have H := DPTheory.HG05.embedDim 2;
DPTheory.HG05.ip H (DPTheory.HG05.readoutVec 2 H DPTheory.HG05.PresenceMode.threshold)
      (DPTheory.HG05.embedVec H 0) =
    0 ∧
  DPTheory.HG05.ip H (DPTheory.HG05.readoutVec 2 H DPTheory.HG05.PresenceMode.threshold)
        (DPTheory.HG05.embedVec H 1) =
      1 ∧
    DPTheory.HG05.ip H (DPTheory.HG05.readoutVec 2 H DPTheory.HG05.PresenceMode.threshold)
          (DPTheory.HG05.embedVec H (-1)) =
        0 ∧
      DPTheory.HG05.ip H (DPTheory.HG05.readoutVec 2 H DPTheory.HG05.PresenceMode.nonzero)
            (DPTheory.HG05.embedVec H 0) =
          0 ∧
        DPTheory.HG05.ip H (DPTheory.HG05.readoutVec 2 H DPTheory.HG05.PresenceMode.nonzero)
              (DPTheory.HG05.embedVec H 1) =
            1 ∧
          DPTheory.HG05.ip H (DPTheory.HG05.readoutVec 2 H DPTheory.HG05.PresenceMode.nonzero)
              (DPTheory.HG05.embedVec H (-1)) =
            1
```

### `DPTheory.HG05.projBall_needed_witness` (`theorem`, L7892)

```lean
theorem DPTheory.HG05.projBall_needed_witness :
have x := DPTheory.HG05.embedVec 1 0;
have y := x + x;
DPTheory.HG05.normSq 1 x = 1 ∧
  1 < DPTheory.HG05.normSq 1 y ∧ DPTheory.HG05.normSq 1 (DPTheory.HG05.projBall 1 y) ≤ 1
```

### `DPTheory.HG05.nonvacuity_arbitraryUniverse_witness` (`theorem`, L7910)

```lean
theorem DPTheory.HG05.nonvacuity_arbitraryUniverse_witness :
∃ M_mech,
  (∀ (x : DPTheory.HG05.TurnstileStream Unit 2), (M_mech x) Set.univ = 1) ∧
    DPTheory.HG05.IsOnline M_mech ∧
      DPTheory.ProbApproxDP M_mech DPTheory.HG05.EventReplaceAdj 1 (1 / 2) ∧
        DPTheory.ProbApproxDP M_mech DPTheory.HG05.EventAddRemoveAdj 1 (1 / 2) ∧
          ∀ (x : DPTheory.HG05.TurnstileStream Unit 2),
            (M_mech x)
                {y |
                  ∃ t,
                    DPTheory.HG05.arbErrorBound 2 1 (1 / 2) (1 / 2) <
                      |y t -
                          DPTheory.HG05.distinctCount DPTheory.HG05.PresenceMode.threshold x
                            (↑t + 1)|} ≤
              ENNReal.ofReal (1 / 2)
```

## 4. Negative-Control / Anti-Gaming Theorems (3)

### `DPTheory.HG05.zero_measure_not_probApproxDP` (`theorem`, L7772)

```lean
theorem DPTheory.HG05.zero_measure_not_probApproxDP :
∀ {α : Type u_1} {β : Type u_2} [Nonempty α] [inst : MeasurableSpace β] (Adj : α → α → Prop)
  (ε δ : ℝ), ¬DPTheory.ProbApproxDP (fun x => 0) Adj ε δ
```

### `DPTheory.HG05.deterministic_distinctCount_not_probApproxDP` (`theorem`, L7782)

```lean
theorem DPTheory.HG05.deterministic_distinctCount_not_probApproxDP :
∀ (mode : DPTheory.HG05.PresenceMode) (ε : ℝ) {δ : ℝ},
  δ < 1 →
    ¬DPTheory.ProbApproxDP
          (fun x =>
            MeasureTheory.Measure.dirac fun t => DPTheory.HG05.distinctCount mode x (↑t + 1))
          DPTheory.HG05.EventAddRemoveAdj ε δ ∧
      ¬DPTheory.ProbApproxDP
          (fun x =>
            MeasureTheory.Measure.dirac fun t => DPTheory.HG05.distinctCount mode x (↑t + 1))
          DPTheory.HG05.EventReplaceAdj ε δ
```

### `DPTheory.HG05.clairvoyant_not_isOnline` (`theorem`, L7825)

```lean
theorem DPTheory.HG05.clairvoyant_not_isOnline :
¬DPTheory.HG05.IsOnline fun x =>
    MeasureTheory.Measure.dirac fun x_1 =>
      DPTheory.HG05.distinctCount DPTheory.HG05.PresenceMode.threshold x 2
```

## 5. Index of Remaining Public Declarations (249)

| Line | Kind | Declaration |
|---:|---|---|
| L91 | `def` | `DPTheory.HG05.instDecidableEqTurnstileEvent` |
| L91 | `def` | `DPTheory.HG05.instDecidableEqTurnstileEvent.decEq` |
| L91 | `def` | `DPTheory.HG05.instReprTurnstileEvent` |
| L91 | `def` | `DPTheory.HG05.instReprTurnstileEvent.repr` |
| L102 | `def` | `DPTheory.HG05.instDecidableEqPresenceMode` |
| L102 | `def` | `DPTheory.HG05.instReprPresenceMode` |
| L102 | `def` | `DPTheory.HG05.instReprPresenceMode.repr` |
| L104 | `def` | `DPTheory.HG05.TurnstileEvent.item?` |
| L116 | `theorem` | `DPTheory.HG05.deltaEvent_eq_zero_of_item_ne` |
| L127 | `theorem` | `DPTheory.HG05.abs_deltaEvent_le_one` |
| L144 | `theorem` | `DPTheory.HG05.presenceInt_zero` |
| L148 | `theorem` | `DPTheory.HG05.presence_zero` |
| L152 | `theorem` | `DPTheory.HG05.presenceInt_nonneg` |
| L155 | `theorem` | `DPTheory.HG05.presenceInt_le_one` |
| L158 | `theorem` | `DPTheory.HG05.presence_nonneg` |
| L162 | `theorem` | `DPTheory.HG05.presence_le_one` |
| L171 | `def` | `DPTheory.HG05.prefixActivity` |
| L176 | `theorem` | `DPTheory.HG05.prefixCount_zero` |
| L181 | `theorem` | `DPTheory.HG05.prefixActivity_zero` |
| L186 | `theorem` | `DPTheory.HG05.prefixCount_succ` |
| L207 | `theorem` | `DPTheory.HG05.prefixActivity_succ` |
| L229 | `theorem` | `DPTheory.HG05.prefixActivity_mono` |
| L240 | `theorem` | `DPTheory.HG05.abs_prefixCount_le_activity` |
| L253 | `theorem` | `DPTheory.HG05.prefixActivity_le_min` |
| L262 | `theorem` | `DPTheory.HG05.abs_prefixCount_le_T` |
| L267 | `def` | `DPTheory.HG05.activeUniverse` |
| L275 | `theorem` | `DPTheory.HG05.mem_activeUniverse_iff` |
| L290 | `theorem` | `DPTheory.HG05.prefixCount_eq_zero_of_not_mem_activeUniverse` |
| L301 | `theorem` | `DPTheory.HG05.prefixActivity_eq_zero_of_not_mem_activeUniverse` |
| L311 | `theorem` | `DPTheory.HG05.sum_prefixActivity_le_T` |
| L341 | `theorem` | `DPTheory.HG05.distinctCountInt_eq_sum_superset` |
| L349 | `theorem` | `DPTheory.HG05.distinctCount_nonneg` |
| L356 | `theorem` | `DPTheory.HG05.distinctCount_le_T` |
| L398 | `theorem` | `DPTheory.HG05.eventReplaceAdj_iff_eq_or_exists` |
| L429 | `theorem` | `DPTheory.HG05.eventAddRemoveAdj_implies_eventReplaceAdj` |
| L443 | `theorem` | `DPTheory.HG05.fixedPrefixCount_zero` |
| L448 | `theorem` | `DPTheory.HG05.fixedPrefixCount_succ` |
| L483 | `theorem` | `DPTheory.HG05.fixedSlotReplaceAdj_symm` |
| L493 | `def` | `DPTheory.HG05.prefixProj` |
| L497 | `theorem` | `DPTheory.HG05.measurable_prefixProj` |
| L517 | `abbrev` | `DPTheory.HG05.HilbVec` |
| L521 | `def` | `DPTheory.HG05.ip` |
| L525 | `def` | `DPTheory.HG05.normSq` |
| L529 | `def` | `DPTheory.HG05.hNorm` |
| L533 | `theorem` | `DPTheory.HG05.ip_comm` |
| L539 | `theorem` | `DPTheory.HG05.ip_zero_left` |
| L542 | `theorem` | `DPTheory.HG05.ip_zero_right` |
| L545 | `theorem` | `DPTheory.HG05.ip_add_left` |
| L554 | `theorem` | `DPTheory.HG05.ip_add_right` |
| L558 | `theorem` | `DPTheory.HG05.ip_smul_left` |
| L567 | `theorem` | `DPTheory.HG05.ip_smul_right` |
| L571 | `theorem` | `DPTheory.HG05.ip_neg_left` |
| L575 | `theorem` | `DPTheory.HG05.ip_neg_right` |
| L578 | `theorem` | `DPTheory.HG05.ip_sub_left` |
| L582 | `theorem` | `DPTheory.HG05.ip_sub_right` |
| L586 | `theorem` | `DPTheory.HG05.normSq_zero` |
| L588 | `theorem` | `DPTheory.HG05.normSq_nonneg` |
| L594 | `theorem` | `DPTheory.HG05.normSq_add` |
| L600 | `theorem` | `DPTheory.HG05.normSq_sub` |
| L606 | `theorem` | `DPTheory.HG05.normSq_smul` |
| L612 | `theorem` | `DPTheory.HG05.hNorm_nonneg` |
| L615 | `theorem` | `DPTheory.HG05.hNorm_sq` |
| L618 | `theorem` | `DPTheory.HG05.ip_sq_le_normSq_mul` |
| L648 | `theorem` | `DPTheory.HG05.abs_ip_le_hNorm_mul` |
| L656 | `def` | `DPTheory.HG05.projBall` |
| L660 | `theorem` | `DPTheory.HG05.normSq_projBall_le_one` |
| L669 | `theorem` | `DPTheory.HG05.projBall_eq_self_of_normSq_le_one` |
| L673 | `theorem` | `DPTheory.HG05.projBall_variational` |
| L706 | `theorem` | `DPTheory.HG05.projBall_nonexpansive` |
| L733 | `theorem` | `DPTheory.HG05.projBall_step_nonexpansive` |
| L740 | `theorem` | `DPTheory.HG05.projBall_progress_le` |
| L753 | `def` | `DPTheory.HG05.inCyclicInterval` |
| L757 | `def` | `DPTheory.HG05.embedVec` |
| L761 | `def` | `DPTheory.HG05.shiftOp` |
| L765 | `theorem` | `DPTheory.HG05.shiftOp_zero` |
| L769 | `theorem` | `DPTheory.HG05.shiftOp_zero_vec` |
| L773 | `theorem` | `DPTheory.HG05.shiftOp_sub` |
| L777 | `theorem` | `DPTheory.HG05.shiftOp_embedVec` |
| L786 | `theorem` | `DPTheory.HG05.ip_shiftOp` |
| L794 | `theorem` | `DPTheory.HG05.normSq_shiftOp` |
| L799 | `theorem` | `DPTheory.HG05.normSq_embedVec` |
| L851 | `def` | `DPTheory.HG05.targetLen` |
| L859 | `def` | `DPTheory.HG05.inTarget` |
| L872 | `theorem` | `DPTheory.HG05.inTarget_zero_false` |
| L881 | `theorem` | `DPTheory.HG05.inTarget_eq_presence` |
| L955 | `def` | `DPTheory.HG05.intervalInTarget` |
| L959 | `def` | `DPTheory.HG05.cellStart` |
| L964 | `def` | `DPTheory.HG05.isSelectedCell` |
| L972 | `theorem` | `DPTheory.HG05.cellStart_eq_self_of_dvd` |
| L979 | `theorem` | `DPTheory.HG05.mem_cyclicInterval_iff_cellStart` |
| L1027 | `theorem` | `DPTheory.HG05.cellStart_parent_eq` |
| L1045 | `theorem` | `DPTheory.HG05.sum_isSelectedCell_covering` |
| L1164 | `theorem` | `DPTheory.HG05.card_aligned_origins` |
| L1211 | `theorem` | `DPTheory.HG05.card_selected_cells_le_two` |
| L1473 | `def` | `DPTheory.HG05.selProb` |
| L1478 | `theorem` | `DPTheory.HG05.selProb_nonneg` |
| L1482 | `theorem` | `DPTheory.HG05.selProb_le_inv_pow` |
| L1502 | `theorem` | `DPTheory.HG05.sum_selProb_le_two` |
| L1532 | `theorem` | `DPTheory.HG05.ip_readoutVec_embedVec` |
| L1597 | `theorem` | `DPTheory.HG05.normSq_readoutVec_le` |
| L1648 | `theorem` | `DPTheory.HG05.hNorm_readoutVec_le_sqrt_two_mul` |
| L1659 | `theorem` | `DPTheory.HG05.normSq_readoutVec_le_B_sq` |
| L1667 | `theorem` | `DPTheory.HG05.hNorm_readoutVec_le_B` |
| L1684 | `theorem` | `DPTheory.HG05.exp_le_one_add_add_sq` |
| L1696 | `theorem` | `DPTheory.HG05.one_sub_exp_neg_ge_half` |
| L1702 | `theorem` | `DPTheory.HG05.exp_neg_ge_half` |
| L1707 | `theorem` | `DPTheory.HG05.exp_sub_one_le_two_mul` |
| L1713 | `theorem` | `DPTheory.HG05.abs_one_sub_exp_neg_le` |
| L1731 | `theorem` | `DPTheory.HG05.sq_le_mul_abs_one_sub_exp_neg` |
| L1756 | `theorem` | `DPTheory.HG05.abs_floor_sub_floor_le` |
| L1783 | `theorem` | `DPTheory.HG05.pmfRatioBounded_refl` |
| L1795 | `theorem` | `DPTheory.HG05.pmfRatioBounded_symm` |
| L1819 | `def` | `DPTheory.HG05.censorInt` |
| L1831 | `theorem` | `DPTheory.HG05.discLapPMF_shift_ratio_le` |
| L1869 | `theorem` | `DPTheory.HG05.discLap_map_ratioBounded` |
| L1915 | `theorem` | `DPTheory.HG05.censoredDiscLapPMF_ratioBounded` |
| L1921 | `theorem` | `DPTheory.HG05.someDiscLapPMF_ratioBounded` |
| L1933 | `theorem` | `DPTheory.HG05.pmf_toReal_summable` |
| L1938 | `theorem` | `DPTheory.HG05.pmf_tsum_toReal` |
| L1942 | `theorem` | `DPTheory.HG05.pmfRatioBounded_support_iff` |
| L1958 | `theorem` | `DPTheory.HG05.pmfRatioBounded_abs_llr_le` |
| L1981 | `theorem` | `DPTheory.HG05.pmfRatioBounded_mul_exp_neg_llr` |
| L2292 | `def` | `DPTheory.HG05.instMeasurableSpaceOptionInt` |
| L2295 | `theorem` | `DPTheory.HG05.instDiscreteMeasurableSpaceOptionInt` |
| L2308 | `theorem` | `DPTheory.HG05.adaptivePMF_apply_succ` |
| L2347 | `theorem` | `DPTheory.HG05.adaptivePMF_map_init` |
| L2366 | `theorem` | `DPTheory.HG05.adaptivePMF_map_prefix` |
| L2391 | `theorem` | `DPTheory.HG05.adaptivePMF_prefix_eq` |
| L2407 | `theorem` | `DPTheory.HG05.adaptivePMF_union_bound` |
| L2499 | `def` | `DPTheory.HG05.totalCharge` |
| L2504 | `theorem` | `DPTheory.HG05.totalCharge_snoc` |
| L2524 | `theorem` | `DPTheory.HG05.adaptivePMF_support_iff` |
| L2794 | `def` | `DPTheory.HG05.treeDepth` |
| L2797 | `def` | `DPTheory.HG05.embedDim` |
| L2800 | `def` | `DPTheory.HG05.embedB` |
| L2803 | `theorem` | `DPTheory.HG05.one_le_treeDepth` |
| L2806 | `theorem` | `DPTheory.HG05.le_pow_treeDepth_sub_one` |
| L2810 | `theorem` | `DPTheory.HG05.two_mul_add_one_le_pow_embedDim` |
| L2813 | `theorem` | `DPTheory.HG05.one_le_embedDim` |
| L2821 | `theorem` | `DPTheory.HG05.two_le_embedB` |
| L2830 | `theorem` | `DPTheory.HG05.blockLen_pos` |
| L2833 | `theorem` | `DPTheory.HG05.blockLen_last` |
| L2838 | `theorem` | `DPTheory.HG05.blockLen_parent` |
| L2844 | `def` | `DPTheory.HG05.blockStart` |
| L2848 | `theorem` | `DPTheory.HG05.blockStart_le` |
| L2851 | `theorem` | `DPTheory.HG05.lt_blockStart_add` |
| L2860 | `theorem` | `DPTheory.HG05.blockStart_eq_self_iff` |
| L2867 | `theorem` | `DPTheory.HG05.blockStart_pred_eq_of_mod_ne_zero` |
| L2881 | `theorem` | `DPTheory.HG05.mod_child_eq_zero_of_mod_parent_eq_zero` |
| L2888 | `def` | `DPTheory.HG05.parentBlockStart` |
| L2892 | `theorem` | `DPTheory.HG05.parentBlockStart_le_blockStart` |
| L2910 | `theorem` | `DPTheory.HG05.parentBlockStart_le` |
| L2914 | `theorem` | `DPTheory.HG05.child_block_index_mem_of_parentBlock_contains` |
| L2970 | `def` | `DPTheory.HG05.levelOfSubstep` |
| L2974 | `theorem` | `DPTheory.HG05.levelOfSubstep_val` |
| L2990 | `def` | `DPTheory.HG05.advanceTimeState` |
| L3003 | `def` | `DPTheory.HG05.levelDiscrepancy` |
| L3008 | `def` | `DPTheory.HG05.applyEmission` |
| L3024 | `def` | `DPTheory.HG05.replayStateAfter` |
| L3037 | `def` | `DPTheory.HG05.stateBeforeStep` |
| L3046 | `theorem` | `DPTheory.HG05.replayStateAfter_succ` |
| L3055 | `theorem` | `DPTheory.HG05.normSq_advanceTimeState_le_one` |
| L3064 | `theorem` | `DPTheory.HG05.normSq_applyEmission_le_one` |
| L3078 | `theorem` | `DPTheory.HG05.replayStateAfter_normSq_le_one` |
| L3097 | `theorem` | `DPTheory.HG05.stateBeforeStep_normSq_le_one` |
| L3107 | `theorem` | `DPTheory.HG05.normSq_parentVec_le_one` |
| L3115 | `theorem` | `DPTheory.HG05.replayStateAfter_counter_indep` |
| L3136 | `theorem` | `DPTheory.HG05.stateBeforeStep_counter_indep` |
| L3168 | `theorem` | `DPTheory.HG05.replayStateAfter_counts` |
| L3202 | `theorem` | `DPTheory.HG05.stateBeforeStep_counts` |
| L3261 | `theorem` | `DPTheory.HG05.levelDiscrepancy_slot_perm` |
| L3341 | `theorem` | `DPTheory.HG05.stateBeforeStep_slot_locality` |
| L3497 | `def` | `DPTheory.HG05.levelPotential` |
| L3501 | `theorem` | `DPTheory.HG05.levelPotential_nonneg` |
| L3511 | `theorem` | `DPTheory.HG05.isGoodEmission_of_noise_le` |
| L3535 | `theorem` | `DPTheory.HG05.goodEmission_some_progress` |
| L3554 | `def` | `DPTheory.HG05.emissionVal` |
| L3559 | `theorem` | `DPTheory.HG05.abs_emissionVal_sub_le_of_good` |
| L4044 | `def` | `DPTheory.HG05.clipReal` |
| L4047 | `theorem` | `DPTheory.HG05.abs_clipReal_sub_le` |
| L4066 | `def` | `DPTheory.HG05.fixedDecodeOutput` |
| L4072 | `theorem` | `DPTheory.HG05.measurable_fixedDecodeOutput` |
| L4082 | `theorem` | `DPTheory.HG05.fixedLearnerMech_isProbabilityMeasure` |
| L4091 | `theorem` | `DPTheory.HG05.fixedLearnerMech_isOnline` |
| L4128 | `theorem` | `DPTheory.HG05.learner_block_nonnull_cap` |
| L4459 | `theorem` | `DPTheory.HG05.censoredDiscLapPMF_bad_le` |
| L4491 | `theorem` | `DPTheory.HG05.lightCountInt_zero` |
| L4497 | `theorem` | `DPTheory.HG05.lightCountInt_eq_sum_superset` |
| L4507 | `def` | `DPTheory.HG05.isCrossingTime` |
| L4514 | `theorem` | `DPTheory.HG05.crossingTime_unique_for_item` |
| L4536 | `theorem` | `DPTheory.HG05.exists_crossingTime_of_le_activity` |
| L4556 | `theorem` | `DPTheory.HG05.card_crossingTimes_le` |
| L4610 | `def` | `DPTheory.HG05.slotIndexOfTime` |
| L4616 | `theorem` | `DPTheory.HG05.slotIndexOfTime_lt` |
| L4631 | `theorem` | `DPTheory.HG05.slotIndexOfTime_strictMono` |
| L4650 | `def` | `DPTheory.HG05.itemSlot?` |
| L4663 | `theorem` | `DPTheory.HG05.itemSlot?_eq_some_of_crossing` |
| L4675 | `theorem` | `DPTheory.HG05.itemSlot?_eq_none_iff` |
| L4694 | `theorem` | `DPTheory.HG05.itemSlot?_isSome_iff` |
| L4708 | `theorem` | `DPTheory.HG05.itemSlot?_injective` |
| L4738 | `theorem` | `DPTheory.HG05.itemSlot?_causal` |
| L4777 | `def` | `DPTheory.HG05.namedJump` |
| L4788 | `theorem` | `DPTheory.HG05.sum_namedJump_eq` |
| L4850 | `theorem` | `DPTheory.HG05.heavyStream_causal` |
| L4884 | `theorem` | `DPTheory.HG05.fixedPrefixCount_heavyStream_of_slot` |
| L4906 | `theorem` | `DPTheory.HG05.fixedPrefixCount_heavyStream_unused` |
| L4918 | `theorem` | `DPTheory.HG05.heavyStream_bounded` |
| L4933 | `theorem` | `DPTheory.HG05.light_add_heavy_eq_distinctCount` |
| L5047 | `def` | `DPTheory.HG05.lightNodeVal` |
| L5055 | `theorem` | `DPTheory.HG05.lightNodeVal_causal` |
| L5081 | `def` | `DPTheory.HG05.dyadicDecompAux` |
| L5133 | `def` | `DPTheory.HG05.lightPrefixNodes` |
| L5148 | `theorem` | `DPTheory.HG05.lightPrefixNodes_length_le` |
| L5157 | `theorem` | `DPTheory.HG05.lightPrefixNodes_mem_spec` |
| L5171 | `theorem` | `DPTheory.HG05.lightPrefixNodes_sum_eq` |
| L5195 | `theorem` | `DPTheory.HG05.abs_lightNodeVal_sub_le_four` |
| L5272 | `theorem` | `DPTheory.HG05.card_diff_lightNodes_le` |
| L5497 | `theorem` | `DPTheory.HG05.card_diff_namedJump_single_le_two` |
| L6241 | `def` | `DPTheory.HG05.calA` |
| L6245 | `def` | `DPTheory.HG05.calLam` |
| L6249 | `def` | `DPTheory.HG05.calL` |
| L6253 | `def` | `DPTheory.HG05.calH` |
| L6257 | `def` | `DPTheory.HG05.calH0` |
| L6261 | `def` | `DPTheory.HG05.fixedM` |
| L6265 | `def` | `DPTheory.HG05.fixedA` |
| L6269 | `def` | `DPTheory.HG05.fixedEta` |
| L6273 | `def` | `DPTheory.HG05.fixedK` |
| L6282 | `def` | `DPTheory.HG05.arbW` |
| L6286 | `def` | `DPTheory.HG05.arbN` |
| L6290 | `def` | `DPTheory.HG05.arbM` |
| L6294 | `def` | `DPTheory.HG05.arbK` |
| L6309 | `theorem` | `DPTheory.HG05.half_lt_log_inv_delta` |
| L6316 | `theorem` | `DPTheory.HG05.one_le_calA` |
| L6323 | `theorem` | `DPTheory.HG05.calLam_pos` |
| L6331 | `theorem` | `DPTheory.HG05.calA_mul_calLam_le` |
| L6341 | `theorem` | `DPTheory.HG05.cal_privacy_budget_le` |
| L6369 | `theorem` | `DPTheory.HG05.calL_pos` |
| L6378 | `theorem` | `DPTheory.HG05.one_le_arbW` |
| L6387 | `theorem` | `DPTheory.HG05.arbW_le_T` |
| L6397 | `theorem` | `DPTheory.HG05.one_le_arbN` |
| L6402 | `theorem` | `DPTheory.HG05.one_le_fixedK` |
| L6408 | `theorem` | `DPTheory.HG05.one_le_arbK` |
| L6710 | `def` | `DPTheory.HG05.dropPrefix` |
| L6733 | `def` | `DPTheory.HG05.concatFin` |
| L6737 | `theorem` | `DPTheory.HG05.adaptivePMF_concat_prod` |
| L6847 | `def` | `DPTheory.HG05.arbDecodeOutput` |
| L6860 | `theorem` | `DPTheory.HG05.measurable_arbDecodeOutput` |
| L6872 | `theorem` | `DPTheory.HG05.arbMech_isProbabilityMeasure` |
| L6883 | `theorem` | `DPTheory.HG05.arbMech_isOnline` |
