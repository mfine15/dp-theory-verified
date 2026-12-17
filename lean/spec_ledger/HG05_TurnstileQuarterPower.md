# Kernel SpecAudit Ledger: `HG05_TurnstileQuarterPower.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/HG05_TurnstileQuarterPower.lean` |
| Module | `DPTheory.Papers.HG05_TurnstileQuarterPower` |
| SHA-256 | `3149b5d6e1c8d95c190b27e289b17996bf83d85720c98c407bc2aec5da322065` |
| Line Count | 8,899 |
| Total Local Kernel Declarations | 1,107 |
| User-Visible Declarations | 382 (378 public, 4 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 2 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 1 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 2 |
| Headline Transitive Local Defs Included | 119 / 119 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 6 |
| Negative-Control / Anti-Gaming Theorems | 3 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (119)

### `DPTheory.HG05.TurnstileEvent` (`inductive`, L90)

```lean
inductive DPTheory.HG05.TurnstileEvent : Type u_1 → Type u_1
  | DPTheory.HG05.TurnstileEvent.insert : {U : Type u_1} → U → DPTheory.HG05.TurnstileEvent U
  | DPTheory.HG05.TurnstileEvent.delete : {U : Type u_1} → U → DPTheory.HG05.TurnstileEvent U
  | DPTheory.HG05.TurnstileEvent.noop : {U : Type u_1} → DPTheory.HG05.TurnstileEvent U
```

### `DPTheory.HG05.TurnstileStream` (`abbrev`, L97)

```lean
abbrev DPTheory.HG05.TurnstileStream :
Type u_1 → ℕ → Type u_1
:=
fun U T => Fin T → DPTheory.HG05.TurnstileEvent U
```

### `DPTheory.HG05.PresenceMode` (`inductive`, L100)

```lean
inductive DPTheory.HG05.PresenceMode : Type
  | DPTheory.HG05.PresenceMode.threshold : DPTheory.HG05.PresenceMode
  | DPTheory.HG05.PresenceMode.nonzero : DPTheory.HG05.PresenceMode
```

### `DPTheory.HG05.TurnstileEvent.item?` (`def`, L108)

```lean
def DPTheory.HG05.TurnstileEvent.item? :
{U : Type u_1} → DPTheory.HG05.TurnstileEvent U → Option U
:=
fun {U} x =>
  match x with
  | DPTheory.HG05.TurnstileEvent.insert u => some u
  | DPTheory.HG05.TurnstileEvent.delete u => some u
  | DPTheory.HG05.TurnstileEvent.noop => none
```

### `DPTheory.HG05.deltaEvent` (`def`, L114)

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

### `DPTheory.HG05.presenceInt` (`def`, L138)

```lean
def DPTheory.HG05.presenceInt :
DPTheory.HG05.PresenceMode → ℤ → ℤ
:=
fun mode c =>
  match mode with
  | DPTheory.HG05.PresenceMode.threshold => if 0 < c then 1 else 0
  | DPTheory.HG05.PresenceMode.nonzero => if c ≠ 0 then 1 else 0
```

### `DPTheory.HG05.presence` (`def`, L144)

```lean
def DPTheory.HG05.presence :
DPTheory.HG05.PresenceMode → ℤ → ℝ
:=
fun mode c => ↑(DPTheory.HG05.presenceInt mode c)
```

### `DPTheory.HG05.prefixCount` (`def`, L170)

```lean
def DPTheory.HG05.prefixCount :
{U : Type u_1} → [DecidableEq U] → {T : ℕ} → DPTheory.HG05.TurnstileStream U T → ℕ → U → ℤ
:=
fun {U} [DecidableEq U] {T} x t u => ∑ s, if ↑s < t then DPTheory.HG05.deltaEvent u (x s) else 0
```

### `DPTheory.HG05.prefixActivity` (`def`, L175)

```lean
def DPTheory.HG05.prefixActivity :
{U : Type u_1} → [DecidableEq U] → {T : ℕ} → DPTheory.HG05.TurnstileStream U T → ℕ → U → ℕ
:=
fun {U} [DecidableEq U] {T} x t u => ∑ s, if ↑s < t ∧ (x s).item? = some u then 1 else 0
```

### `DPTheory.HG05.activeUniverse` (`def`, L271)

```lean
def DPTheory.HG05.activeUniverse :
{U : Type u_1} → [DecidableEq U] → {T : ℕ} → DPTheory.HG05.TurnstileStream U T → Finset U
:=
fun {U} [DecidableEq U] {T} x =>
  Finset.univ.biUnion fun s =>
    match (x s).item? with
    | some u => {u}
    | none => ∅
```

### `DPTheory.HG05.distinctCountInt` (`def`, L335)

```lean
def DPTheory.HG05.distinctCountInt :
{U : Type u_1} →
  [DecidableEq U] → {T : ℕ} → DPTheory.HG05.PresenceMode → DPTheory.HG05.TurnstileStream U T → ℕ → ℤ
:=
fun {U} [DecidableEq U] {T} mode x t =>
  ∑ u ∈ DPTheory.HG05.activeUniverse x,
    DPTheory.HG05.presenceInt mode (DPTheory.HG05.prefixCount x t u)
```

### `DPTheory.HG05.distinctCount` (`def`, L340)

```lean
def DPTheory.HG05.distinctCount :
{U : Type u_1} →
  [DecidableEq U] → {T : ℕ} → DPTheory.HG05.PresenceMode → DPTheory.HG05.TurnstileStream U T → ℕ → ℝ
:=
fun {U} [DecidableEq U] {T} mode x t => ↑(DPTheory.HG05.distinctCountInt mode x t)
```

### `DPTheory.HG05.IsStrictTurnstile` (`def`, L389)

```lean
def DPTheory.HG05.IsStrictTurnstile :
{U : Type u_1} → [DecidableEq U] → {T : ℕ} → DPTheory.HG05.TurnstileStream U T → Prop
:=
fun {U} [DecidableEq U] {T} x => ∀ (t : ℕ) (u : U), 0 ≤ DPTheory.HG05.prefixCount x t u
```

### `DPTheory.HG05.EventReplaceAdj` (`abbrev`, L393)

```lean
abbrev DPTheory.HG05.EventReplaceAdj :
{U : Type u_1} →
  [DecidableEq U] →
    {T : ℕ} → DPTheory.HG05.TurnstileStream U T → DPTheory.HG05.TurnstileStream U T → Prop
:=
fun {U} [DecidableEq U] {T} x y => DPTheory.HammingAdj x y
```

### `DPTheory.HG05.EventAddRemoveAdj` (`def`, L398)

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

### `DPTheory.HG05.FixedStream` (`abbrev`, L440)

```lean
abbrev DPTheory.HG05.FixedStream :
ℕ → ℕ → Type
:=
fun n T => Fin T → Fin n → ℤ
```

### `DPTheory.HG05.fixedPrefixCount` (`def`, L443)

```lean
def DPTheory.HG05.fixedPrefixCount :
{n T : ℕ} → DPTheory.HG05.FixedStream n T → ℕ → Fin n → ℤ
:=
fun {n T} z t i => ∑ s, if ↑s < t then z s i else 0
```

### `DPTheory.HG05.FixedStreamBounded` (`def`, L471)

```lean
def DPTheory.HG05.FixedStreamBounded :
{n T : ℕ} → DPTheory.HG05.FixedStream n T → Prop
:=
fun {n T} z => ∀ t ≤ T, ∀ (i : Fin n), |DPTheory.HG05.fixedPrefixCount z t i| ≤ ↑T
```

### `DPTheory.HG05.fixedDistinctCount` (`def`, L475)

```lean
def DPTheory.HG05.fixedDistinctCount :
{n T : ℕ} → DPTheory.HG05.PresenceMode → DPTheory.HG05.FixedStream n T → ℕ → ℝ
:=
fun {n T} mode z t => ∑ i, DPTheory.HG05.presence mode (DPTheory.HG05.fixedPrefixCount z t i)
```

### `DPTheory.HG05.FixedSlotReplaceAdj` (`def`, L479)

```lean
def DPTheory.HG05.FixedSlotReplaceAdj :
{n T : ℕ} → DPTheory.HG05.FixedStream n T → DPTheory.HG05.FixedStream n T → Prop
:=
fun {n T} z₁ z₂ =>
  z₁ = z₂ ∨
    ∃ tStar, (∀ (t : Fin T), t ≠ tStar → z₁ t = z₂ t) ∧ {i | z₁ tStar i ≠ z₂ tStar i}.card ≤ 2
```

### `DPTheory.HG05.prefixProj` (`def`, L497)

```lean
def DPTheory.HG05.prefixProj :
{T : ℕ} → (k : ℕ) → k ≤ T → (Fin T → ℝ) → Fin k → ℝ
:=
fun {T} k hk f i => f ⟨↑i, ⋯⟩
```

### `DPTheory.HG05.IsOnline` (`def`, L507)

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

### `DPTheory.HG05.HilbVec` (`abbrev`, L521)

```lean
abbrev DPTheory.HG05.HilbVec :
ℕ → Type
:=
fun H => Fin H → ZMod (2 ^ H) → ℝ
```

### `DPTheory.HG05.ip` (`def`, L525)

```lean
def DPTheory.HG05.ip :
(H : ℕ) → DPTheory.HG05.HilbVec H → DPTheory.HG05.HilbVec H → ℝ
:=
fun H x y => ∑ k, (∑ s, x k s * y k s) / (↑H * 2 ^ ↑k)
```

### `DPTheory.HG05.normSq` (`def`, L529)

```lean
def DPTheory.HG05.normSq :
(H : ℕ) → DPTheory.HG05.HilbVec H → ℝ
:=
fun H x => DPTheory.HG05.ip H x x
```

### `DPTheory.HG05.hNorm` (`def`, L533)

```lean
def DPTheory.HG05.hNorm :
(H : ℕ) → DPTheory.HG05.HilbVec H → ℝ
:=
fun H x => √(DPTheory.HG05.normSq H x)
```

### `DPTheory.HG05.projBall` (`def`, L660)

```lean
def DPTheory.HG05.projBall :
(H : ℕ) → DPTheory.HG05.HilbVec H → DPTheory.HG05.HilbVec H
:=
fun H x => if DPTheory.HG05.normSq H x ≤ 1 then x else (1 / DPTheory.HG05.hNorm H x) • x
```

### `DPTheory.HG05.inCyclicInterval` (`def`, L757)

```lean
def DPTheory.HG05.inCyclicInterval :
(H : ℕ) → Fin H → ZMod (2 ^ H) → ZMod (2 ^ H) → Bool
:=
fun H k s x => decide ((x - s).val < 2 ^ ↑k)
```

### `DPTheory.HG05.embedVec` (`def`, L761)

```lean
def DPTheory.HG05.embedVec :
(H : ℕ) → ℤ → DPTheory.HG05.HilbVec H
:=
fun H c k s => if DPTheory.HG05.inCyclicInterval H k s ↑c = true then 1 else 0
```

### `DPTheory.HG05.shiftOp` (`def`, L765)

```lean
def DPTheory.HG05.shiftOp :
(H : ℕ) → ℤ → DPTheory.HG05.HilbVec H → DPTheory.HG05.HilbVec H
:=
fun H z x k s => x k (s - ↑z)
```

### `DPTheory.HG05.targetLen` (`def`, L855)

```lean
def DPTheory.HG05.targetLen :
ℕ → ℕ → DPTheory.HG05.PresenceMode → ℕ
:=
fun T H mode =>
  match mode with
  | DPTheory.HG05.PresenceMode.threshold => T
  | DPTheory.HG05.PresenceMode.nonzero => 2 ^ H - 1
```

### `DPTheory.HG05.inTarget` (`def`, L863)

```lean
def DPTheory.HG05.inTarget :
ℕ → (H : ℕ) → DPTheory.HG05.PresenceMode → ZMod (2 ^ H) → Bool
:=
fun T H mode x => decide ((x - 1).val < DPTheory.HG05.targetLen T H mode)
```

### `DPTheory.HG05.intervalInTarget` (`def`, L959)

```lean
def DPTheory.HG05.intervalInTarget :
ℕ → (H : ℕ) → DPTheory.HG05.PresenceMode → ℕ → ZMod (2 ^ H) → Bool
:=
fun T H mode len s => decide (∀ (a : Fin len), DPTheory.HG05.inTarget T H mode (s + ↑↑a) = true)
```

### `DPTheory.HG05.cellStart` (`def`, L963)

```lean
def DPTheory.HG05.cellStart :
(H : ℕ) → ℕ → ZMod (2 ^ H) → ZMod (2 ^ H) → ZMod (2 ^ H)
:=
fun H k o x => o + ↑((x - o).val / 2 ^ k * 2 ^ k)
```

### `DPTheory.HG05.isSelectedCell` (`def`, L968)

```lean
def DPTheory.HG05.isSelectedCell :
ℕ → (H : ℕ) → DPTheory.HG05.PresenceMode → ZMod (2 ^ H) → Fin H → ZMod (2 ^ H) → Bool
:=
fun T H mode o k s =>
  decide (2 ^ ↑k ∣ (s - o).val) && DPTheory.HG05.intervalInTarget T H mode (2 ^ ↑k) s &&
    !DPTheory.HG05.intervalInTarget T H mode (2 ^ (↑k + 1)) (DPTheory.HG05.cellStart H (↑k + 1) o s)
```

### `DPTheory.HG05.selProb` (`def`, L1477)

```lean
def DPTheory.HG05.selProb :
ℕ → (H : ℕ) → DPTheory.HG05.PresenceMode → Fin H → ZMod (2 ^ H) → ℝ
:=
fun T H mode k s => ↑{o | DPTheory.HG05.isSelectedCell T H mode o k s = true}.card / 2 ^ H
```

### `DPTheory.HG05.readoutVec` (`def`, L1532)

```lean
def DPTheory.HG05.readoutVec :
ℕ → (H : ℕ) → DPTheory.HG05.PresenceMode → DPTheory.HG05.HilbVec H
:=
fun T H mode k s => ↑H * 2 ^ ↑k * DPTheory.HG05.selProb T H mode k s
```

### `DPTheory.HG05.PMFRatioBounded` (`def`, L1781)

```lean
def DPTheory.HG05.PMFRatioBounded :
{Ω : Type u_1} → PMF Ω → PMF Ω → ℝ → Prop
:=
fun {Ω} P Q lam =>
  ∀ (x : Ω),
    ENNReal.ofReal (Real.exp (-lam)) * Q x ≤ P x ∧ P x ≤ ENNReal.ofReal (Real.exp lam) * Q x
```

### `DPTheory.HG05.censorInt` (`def`, L1823)

```lean
def DPTheory.HG05.censorInt :
ℝ → ℤ → Option ℤ
:=
fun τ y => if |↑y| < τ then none else some y
```

### `DPTheory.HG05.censoredDiscLapPMF` (`def`, L1827)

```lean
def DPTheory.HG05.censoredDiscLapPMF :
(α : ℝ) → 0 < α → ℝ → ℤ → PMF (Option ℤ)
:=
fun α hα τ c => PMF.map (fun z => DPTheory.HG05.censorInt τ (c + z)) (DPTheory.discLapPMF α hα)
```

### `DPTheory.HG05.someDiscLapPMF` (`def`, L1831)

```lean
def DPTheory.HG05.someDiscLapPMF :
(α : ℝ) → 0 < α → ℤ → PMF (Option ℤ)
:=
fun α hα c => PMF.map (fun z => some (c + z)) (DPTheory.discLapPMF α hα)
```

### `DPTheory.HG05.pmfLLR` (`def`, L1933)

```lean
def DPTheory.HG05.pmfLLR :
{Ω : Type u_1} → PMF Ω → PMF Ω → Ω → ℝ
:=
fun {Ω} P Q x => if P x = 0 then 0 else Real.log ((P x).toReal / (Q x).toReal)
```

### `DPTheory.HG05.transcriptPrefix` (`def`, L2302)

```lean
def DPTheory.HG05.transcriptPrefix :
{Ω : Type u_1} → {m : ℕ} → (k : ℕ) → k ≤ m → (Fin m → Ω) → Fin k → Ω
:=
fun {Ω} {m} k hk ω i => ω ⟨↑i, ⋯⟩
```

### `DPTheory.HG05.adaptivePMF` (`def`, L2306)

```lean
def DPTheory.HG05.adaptivePMF :
((k : ℕ) → (Fin k → Option ℤ) → PMF (Option ℤ)) → (m : ℕ) → PMF (Fin m → Option ℤ)
:=
fun step x => Nat.brecOn x (DPTheory.HG05.adaptivePMF._f step)
```

### `DPTheory.HG05.totalCharge` (`def`, L2503)

```lean
def DPTheory.HG05.totalCharge :
((k : ℕ) → (Fin k → Option ℤ) → Bool) → (m : ℕ) → (Fin m → Option ℤ) → ℕ
:=
fun mark m ω =>
  ∑ k, if (mark (↑k) (DPTheory.HG05.transcriptPrefix ↑k ⋯ ω) && !(ω k).isNone) = true then 1 else 0
```

### `DPTheory.HG05.treeDepth` (`def`, L2798)

```lean
def DPTheory.HG05.treeDepth :
ℕ → ℕ
:=
fun T => Nat.clog 2 T + 1
```

### `DPTheory.HG05.embedDim` (`def`, L2801)

```lean
def DPTheory.HG05.embedDim :
ℕ → ℕ
:=
fun T => Nat.clog 2 (2 * T + 1)
```

### `DPTheory.HG05.embedB` (`def`, L2804)

```lean
def DPTheory.HG05.embedB :
ℕ → ℕ
:=
fun T => 2 * DPTheory.HG05.embedDim T
```

### `DPTheory.HG05.blockLen` (`def`, L2830)

```lean
def DPTheory.HG05.blockLen :
(D : ℕ) → Fin D → ℕ
:=
fun D idx => 2 ^ (D - 1 - ↑idx)
```

### `DPTheory.HG05.blockStart` (`def`, L2848)

```lean
def DPTheory.HG05.blockStart :
(D : ℕ) → Fin D → ℕ → ℕ
:=
fun D idx t => t / DPTheory.HG05.blockLen D idx * DPTheory.HG05.blockLen D idx
```

### `DPTheory.HG05.parentBlockStart` (`def`, L2892)

```lean
def DPTheory.HG05.parentBlockStart :
(D : ℕ) → Fin D → ℕ → ℕ
:=
fun D idx t => if h : 0 < ↑idx then DPTheory.HG05.blockStart D ⟨↑idx - 1, ⋯⟩ t else 0
```

### `DPTheory.HG05.levelOfSubstep` (`def`, L2974)

```lean
def DPTheory.HG05.levelOfSubstep :
(D : ℕ) → 1 ≤ D → ℕ → Fin D
:=
fun D hD r => if h : r < D then ⟨D - 1 - r, ⋯⟩ else ⟨0, ⋯⟩
```

### `DPTheory.HG05.LearnerState` (`structure`, L2982)

```lean
structure DPTheory.HG05.LearnerState : ℕ → ℕ → ℕ → Type where
  .counts : {H n D : ℕ} → DPTheory.HG05.LearnerState H n D → Fin n → ℤ
  .pred : {H n D : ℕ} → DPTheory.HG05.LearnerState H n D → Fin D → Fin n → DPTheory.HG05.HilbVec H
  .counter : {H n D : ℕ} → DPTheory.HG05.LearnerState H n D → Fin D → ℕ
```

### `DPTheory.HG05.initLearnerState` (`def`, L2988)

```lean
def DPTheory.HG05.initLearnerState :
(H n D : ℕ) → DPTheory.HG05.LearnerState H n D
:=
fun H n D => { counts := fun x => 0, pred := fun x x_1 => 0, counter := fun x => 0 }
```

### `DPTheory.HG05.advanceTimeState` (`def`, L2994)

```lean
def DPTheory.HG05.advanceTimeState :
{T H n D : ℕ} →
  DPTheory.HG05.FixedStream n T →
    Fin T → DPTheory.HG05.LearnerState H n D → DPTheory.HG05.LearnerState H n D
:=
fun {T H n D} z t st =>
  { counts := fun i => st.counts i + z t i,
    pred := fun idx i =>
      DPTheory.HG05.shiftOp H (z t i)
        (if ↑t % DPTheory.HG05.blockLen D idx = 0 then 0 else st.pred idx i),
    counter := fun idx => if ↑t % DPTheory.HG05.blockLen D idx = 0 then 0 else st.counter idx }
```

### `DPTheory.HG05.parentVec` (`def`, L3003)

```lean
def DPTheory.HG05.parentVec :
{H n D : ℕ} → DPTheory.HG05.LearnerState H n D → Fin D → Fin n → DPTheory.HG05.HilbVec H
:=
fun {H n D} st idx i =>
  if h : 0 < ↑idx then st.pred ⟨↑idx - 1, ⋯⟩ i else DPTheory.HG05.embedVec H (st.counts i)
```

### `DPTheory.HG05.levelDiscrepancy` (`def`, L3007)

```lean
def DPTheory.HG05.levelDiscrepancy :
{H n D : ℕ} → DPTheory.HG05.HilbVec H → DPTheory.HG05.LearnerState H n D → Fin D → ℝ
:=
fun {H n D} v st idx => ∑ i, DPTheory.HG05.ip H v (DPTheory.HG05.parentVec st idx i - st.pred idx i)
```

### `DPTheory.HG05.applyEmission` (`def`, L3012)

```lean
def DPTheory.HG05.applyEmission :
{H n D : ℕ} →
  DPTheory.HG05.HilbVec H →
    ℝ → Fin D → Option ℤ → DPTheory.HG05.LearnerState H n D → DPTheory.HG05.LearnerState H n D
:=
fun {H n D} v η idx o st =>
  match o with
  | none => st
  | some y =>
    have sgn := if 0 ≤ y then 1 else -1;
    { counts := st.counts,
      pred := fun idx' i =>
        if ↑idx ≤ ↑idx' then DPTheory.HG05.projBall H (st.pred idx' i + (sgn * η) • v)
        else st.pred idx' i,
      counter := fun idx' => if idx' = idx then st.counter idx' + 1 else st.counter idx' }
```

### `DPTheory.HG05.replayStateAfter` (`def`, L3028)

```lean
def DPTheory.HG05.replayStateAfter :
{T H n D : ℕ} →
  1 ≤ D →
    DPTheory.HG05.FixedStream n T →
      DPTheory.HG05.HilbVec H → ℝ → (k : ℕ) → (Fin k → Option ℤ) → DPTheory.HG05.LearnerState H n D
:=
fun {T H n D} hD z v η x x_1 =>
  Nat.brecOn (motive := fun x => (Fin x → Option ℤ) → DPTheory.HG05.LearnerState H n D) x
    (DPTheory.HG05.replayStateAfter._f hD z v η) x_1
```

### `DPTheory.HG05.stateBeforeStep` (`def`, L3041)

```lean
def DPTheory.HG05.stateBeforeStep :
{T H n D : ℕ} →
  1 ≤ D →
    DPTheory.HG05.FixedStream n T →
      DPTheory.HG05.HilbVec H → ℝ → (k : ℕ) → (Fin k → Option ℤ) → DPTheory.HG05.LearnerState H n D
:=
fun {T H n D} hD z v η k hist =>
  have stPrev := DPTheory.HG05.replayStateAfter hD z v η k hist;
  if h : k % D = 0 ∧ k / D < T then DPTheory.HG05.advanceTimeState z ⟨k / D, ⋯⟩ stPrev else stPrev
```

### `DPTheory.HG05.levelPotential` (`def`, L3501)

```lean
def DPTheory.HG05.levelPotential :
{H n D : ℕ} → DPTheory.HG05.LearnerState H n D → Fin D → ℝ
:=
fun {H n D} st idx => ∑ i, DPTheory.HG05.normSq H (DPTheory.HG05.parentVec st idx i - st.pred idx i)
```

### `DPTheory.HG05.isGoodEmission` (`def`, L3509)

```lean
def DPTheory.HG05.isGoodEmission :
ℝ → ℝ → ℝ → Option ℤ → Prop
:=
fun d A h x =>
  match x with
  | none => |d| ≤ A + 2 * (h + 1)
  | some y => |↑y - d| ≤ h + 1 ∧ A + h + 1 ≤ |↑y|
```

### `DPTheory.HG05.emissionVal` (`def`, L3558)

```lean
def DPTheory.HG05.emissionVal :
Option ℤ → ℝ
:=
fun x =>
  match x with
  | none => 0
  | some y => ↑y
```

### `DPTheory.HG05.learnerStepPMF` (`def`, L4031)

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

### `DPTheory.HG05.fixedLearnerTranscriptPMF` (`def`, L4042)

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

### `DPTheory.HG05.clipReal` (`def`, L4048)

```lean
def DPTheory.HG05.clipReal :
ℝ → ℝ → ℝ → ℝ
:=
fun lo hi x => max lo (min hi x)
```

### `DPTheory.HG05.fixedDecodeOutput` (`def`, L4070)

```lean
def DPTheory.HG05.fixedDecodeOutput :
(T : ℕ) → ℕ → (D : ℕ) → (Fin (T * D) → Option ℤ) → Fin T → ℝ
:=
fun T n D ω t => DPTheory.HG05.clipReal 0 (↑n) (∑ r, DPTheory.HG05.emissionVal (ω ⟨↑t * D + ↑r, ⋯⟩))
```

### `DPTheory.HG05.fixedLearnerMech` (`def`, L4080)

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

### `DPTheory.HG05.lightCountInt` (`def`, L4489)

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

### `DPTheory.HG05.isCrossingTime` (`def`, L4511)

```lean
def DPTheory.HG05.isCrossingTime :
{U : Type u_1} → [DecidableEq U] → {T : ℕ} → ℕ → DPTheory.HG05.TurnstileStream U T → Fin T → Bool
:=
fun {U} [DecidableEq U] {T} w x s =>
  match (x s).item? with
  | none => false
  | some u => decide (DPTheory.HG05.prefixActivity x (↑s + 1) u = w)
```

### `DPTheory.HG05.slotIndexOfTime` (`def`, L4614)

```lean
def DPTheory.HG05.slotIndexOfTime :
{U : Type u_1} → [DecidableEq U] → {T : ℕ} → ℕ → DPTheory.HG05.TurnstileStream U T → Fin T → ℕ
:=
fun {U} [DecidableEq U] {T} w x s => {r | ↑r < ↑s ∧ DPTheory.HG05.isCrossingTime w x r = true}.card
```

### `DPTheory.HG05.itemSlot?` (`def`, L4654)

```lean
def DPTheory.HG05.itemSlot? :
{U : Type u_1} →
  [DecidableEq U] →
    {T : ℕ} → (w : ℕ) → 1 ≤ w → DPTheory.HG05.TurnstileStream U T → U → Option (Fin (T / w))
:=
fun {U} [DecidableEq U] {T} w hw x u =>
  if h : ∃ s, (x s).item? = some u ∧ DPTheory.HG05.prefixActivity x (↑s + 1) u = w then
    let s := Classical.choose h;
    have hs := ⋯;
    some ⟨DPTheory.HG05.slotIndexOfTime w x s, ⋯⟩
  else none
```

### `DPTheory.HG05.namedJump` (`def`, L4781)

```lean
def DPTheory.HG05.namedJump :
{U : Type u_1} → [DecidableEq U] → {T : ℕ} → ℕ → DPTheory.HG05.TurnstileStream U T → U → Fin T → ℤ
:=
fun {U} [DecidableEq U] {T} w x u s =>
  if (x s).item? = some u then
    if DPTheory.HG05.prefixActivity x (↑s + 1) u < w then 0
    else
      if DPTheory.HG05.prefixActivity x (↑s + 1) u = w then DPTheory.HG05.prefixCount x (↑s + 1) u
      else DPTheory.HG05.deltaEvent u (x s)
  else 0
```

### `DPTheory.HG05.heavyStream` (`def`, L4846)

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

### `DPTheory.HG05.lightNodeVal` (`def`, L5051)

```lean
def DPTheory.HG05.lightNodeVal :
{U : Type u_1} →
  [DecidableEq U] →
    {T D : ℕ} →
      ℕ → DPTheory.HG05.PresenceMode → DPTheory.HG05.TurnstileStream U T → Fin T → Fin D → ℤ
:=
fun {U} [DecidableEq U] {T D} w mode x t k =>
  if 2 ^ ↑k ∣ ↑t + 1 then
    DPTheory.HG05.lightCountInt w mode x (↑t + 1) -
      DPTheory.HG05.lightCountInt w mode x (↑t + 1 - 2 ^ ↑k)
  else 0
```

### `DPTheory.HG05.dyadicDecompAux` (`def`, L5085)

```lean
def DPTheory.HG05.dyadicDecompAux :
ℕ → ℕ → ℕ → List (ℕ × ℕ)
:=
fun target x x_1 =>
  Nat.brecOn (motive := fun x => ℕ → List (ℕ × ℕ)) x (DPTheory.HG05.dyadicDecompAux._f target) x_1
```

### `DPTheory.HG05.lightPrefixNodes` (`def`, L5137)

```lean
def DPTheory.HG05.lightPrefixNodes :
{T D : ℕ} → 1 ≤ D → T ≤ 2 ^ (D - 1) → Fin T → List (Fin T × Fin D)
:=
fun {T D} hD hTD t =>
  List.pmap (fun p hp => (⟨p.1 - 1, ⋯⟩, ⟨p.2, ⋯⟩)) (DPTheory.HG05.dyadicDecompAux (↑t + 1) D 0) ⋯
```

### `DPTheory.HG05.calA` (`def`, L6245)

```lean
def DPTheory.HG05.calA :
ℝ → ℝ → ℝ
:=
fun ε δ => 2 * Real.log (1 / δ) / ε
```

### `DPTheory.HG05.calLam` (`def`, L6249)

```lean
def DPTheory.HG05.calLam :
ℝ → ℝ → ℕ → ℝ
:=
fun ε δ K => min (1 / (16 * DPTheory.HG05.calA ε δ)) √(ε / (128 * DPTheory.HG05.calA ε δ * ↑K))
```

### `DPTheory.HG05.calL` (`def`, L6253)

```lean
def DPTheory.HG05.calL :
ℕ → ℝ → ℝ
:=
fun T β => Real.log (2 * ↑T * ↑(DPTheory.HG05.treeDepth T) / β)
```

### `DPTheory.HG05.calH` (`def`, L6257)

```lean
def DPTheory.HG05.calH :
ℕ → ℝ → ℝ → ℝ
:=
fun T lam β => 8 * ↑(DPTheory.HG05.embedB T) * DPTheory.HG05.calL T β / lam + 1
```

### `DPTheory.HG05.calH0` (`def`, L6261)

```lean
def DPTheory.HG05.calH0 :
ℕ → ℝ → ℝ → ℝ
:=
fun T lam β => 4 * DPTheory.HG05.calL T β / lam + 1
```

### `DPTheory.HG05.fixedM` (`def`, L6265)

```lean
def DPTheory.HG05.fixedM :
ℕ → ℝ → ℕ
:=
fun n ε => ⌈↑n * ε⌉₊ + 1
```

### `DPTheory.HG05.fixedA` (`def`, L6269)

```lean
def DPTheory.HG05.fixedA :
ℕ → ℕ → ℝ → ℝ
:=
fun T n ε => ↑(DPTheory.HG05.embedB T) * √(↑n / ε)
```

### `DPTheory.HG05.fixedK` (`def`, L6277)

```lean
def DPTheory.HG05.fixedK :
ℕ → ℕ → ℝ → ℕ
:=
fun T n ε => 2 * DPTheory.HG05.fixedM n ε * DPTheory.HG05.treeDepth T
```

### `DPTheory.HG05.fixedErrorBound` (`def`, L6281)

```lean
def DPTheory.HG05.fixedErrorBound :
ℕ → ℕ → ℝ → ℝ → ℝ → ℝ
:=
fun T n ε δ β =>
  ↑(DPTheory.HG05.treeDepth T) *
    (DPTheory.HG05.fixedA T n ε +
      2 * (DPTheory.HG05.calH T (DPTheory.HG05.calLam ε δ (DPTheory.HG05.fixedK T n ε)) β + 1))
```

### `DPTheory.HG05.arbW` (`def`, L6286)

```lean
def DPTheory.HG05.arbW :
ℕ → ℝ → ℕ
:=
fun T ε => ⌈√(↑T * ε)⌉₊
```

### `DPTheory.HG05.arbN` (`def`, L6290)

```lean
def DPTheory.HG05.arbN :
ℕ → ℝ → ℕ
:=
fun T ε => T / DPTheory.HG05.arbW T ε
```

### `DPTheory.HG05.arbM` (`def`, L6294)

```lean
def DPTheory.HG05.arbM :
ℕ → ℝ → ℕ
:=
fun T ε => DPTheory.HG05.fixedM (DPTheory.HG05.arbN T ε) ε
```

### `DPTheory.HG05.arbK` (`def`, L6298)

```lean
def DPTheory.HG05.arbK :
ℕ → ℝ → ℕ
:=
fun T ε =>
  DPTheory.HG05.treeDepth T * (8 * DPTheory.HG05.arbM T ε + 2 * (DPTheory.HG05.arbW T ε + 1))
```

### `DPTheory.HG05.arbErrorBound` (`def`, L6302)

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

### `DPTheory.HG05.lightStepPMF` (`def`, L6701)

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

### `DPTheory.HG05.dropPrefix` (`def`, L6714)

```lean
def DPTheory.HG05.dropPrefix :
{Ω : Type u_1} → (m k : ℕ) → m ≤ k → (Fin k → Ω) → Fin (k - m) → Ω
:=
fun {Ω} m k h hist i => hist ⟨m + ↑i, ⋯⟩
```

### `DPTheory.HG05.combinedStepPMF` (`def`, L6718)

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

### `DPTheory.HG05.arbTranscriptPMF` (`def`, L6730)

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

### `DPTheory.HG05.concatFin` (`def`, L6737)

```lean
def DPTheory.HG05.concatFin :
{Ω : Type u_1} → {m r : ℕ} → (Fin m → Ω) → (Fin r → Ω) → Fin (m + r) → Ω
:=
fun {Ω} {m r} ωL ωH i => if h : ↑i < m then ωL ⟨↑i, h⟩ else ωH ⟨↑i - m, ⋯⟩
```

### `DPTheory.HG05.arbDecodeOutput` (`def`, L6851)

```lean
def DPTheory.HG05.arbDecodeOutput :
{T D : ℕ} → 1 ≤ D → T ≤ 2 ^ (D - 1) → (Fin (T * D + T * D) → Option ℤ) → Fin T → ℝ
:=
fun {T D} hD hTD ω t =>
  have lightEst :=
    (List.map (fun p => DPTheory.HG05.emissionVal (ω ⟨↑p.1 * D + ↑p.2, ⋯⟩))
        (DPTheory.HG05.lightPrefixNodes hD hTD t)).sum;
  have heavyEst := ∑ r, DPTheory.HG05.emissionVal (ω ⟨T * D + (↑t * D + ↑r), ⋯⟩);
  DPTheory.HG05.clipReal 0 (↑T) (lightEst + heavyEst)
```

### `DPTheory.HG05.arbMech` (`def`, L6868)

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

### `DPTheory.HG05.allNoOps` (`def`, L7981)

```lean
def DPTheory.HG05.allNoOps :
(T : ℕ) → DPTheory.HG05.TurnstileStream (Fin T) T
:=
fun T x => DPTheory.HG05.TurnstileEvent.noop
```

### `DPTheory.HG05.allDistinctInserts` (`def`, L7984)

```lean
def DPTheory.HG05.allDistinctInserts :
(T : ℕ) → DPTheory.HG05.TurnstileStream (Fin T) T
:=
fun T t => DPTheory.HG05.TurnstileEvent.insert t
```

### `DPTheory.HG05.Reconstruction.blocks` (`def`, L8089)

```lean
def DPTheory.HG05.Reconstruction.blocks :
{U : Type} →
  [Fintype U] →
    [Nonempty U] → (T : ℕ) → (ℕ → U → Bool) → (U → Bool) → DPTheory.HG05.TurnstileStream U T
:=
fun {U} [Fintype U] [Nonempty U] T q b s =>
  have n := ↑s / Fintype.card U;
  have u := (Fintype.equivFin U).symm ⟨↑s % Fintype.card U, ⋯⟩;
  if n = 0 then
    if b u = true then DPTheory.HG05.TurnstileEvent.noop else DPTheory.HG05.TurnstileEvent.insert u
  else
    if q n u = true then
      if q (n - 1) u = true then DPTheory.HG05.TurnstileEvent.noop
      else DPTheory.HG05.TurnstileEvent.insert u
    else
      if q (n - 1) u = true then DPTheory.HG05.TurnstileEvent.delete u
      else DPTheory.HG05.TurnstileEvent.noop
```

### `DPTheory.HG05.Reconstruction.state` (`def`, L8099)

```lean
def DPTheory.HG05.Reconstruction.state :
{U : Type} → (ℕ → U → Bool) → (U → Bool) → ℕ → U → ℤ
:=
fun {U} q b n u =>
  if n = 0 then 0 else (if b u = true then 0 else 1) + if q (n - 1) u = true then 1 else 0
```

### `DPTheory.HG05.Reconstruction.Index` (`abbrev`, L8198)

```lean
abbrev DPTheory.HG05.Reconstruction.Index :
ℕ → Type
:=
fun d => Fin d → Bool
```

### `DPTheory.HG05.Reconstruction.Bits` (`abbrev`, L8199)

```lean
abbrev DPTheory.HG05.Reconstruction.Bits :
ℕ → Type
:=
fun d => DPTheory.HG05.Reconstruction.Index d → Bool
```

### `DPTheory.HG05.Reconstruction.Items` (`abbrev`, L8200)

```lean
abbrev DPTheory.HG05.Reconstruction.Items :
ℕ → ℕ → Type
:=
fun d k => DPTheory.HG05.Reconstruction.Index d × Fin k
```

### `DPTheory.HG05.Reconstruction.sign` (`def`, L8204)

```lean
def DPTheory.HG05.Reconstruction.sign :
Bool → Bool → ℝ
:=
fun x y => if (x && y) = true then -1 else 1
```

### `DPTheory.HG05.Reconstruction.W` (`def`, L8206)

```lean
def DPTheory.HG05.Reconstruction.W :
{d : ℕ} → DPTheory.HG05.Reconstruction.Index d → DPTheory.HG05.Reconstruction.Index d → ℝ
:=
fun {d} r i => ∏ j, DPTheory.HG05.Reconstruction.sign (r j) (i j)
```

### `DPTheory.HG05.Reconstruction.transform` (`def`, L8229)

```lean
def DPTheory.HG05.Reconstruction.transform :
{d : ℕ} → (DPTheory.HG05.Reconstruction.Index d → ℝ) → DPTheory.HG05.Reconstruction.Index d → ℝ
:=
fun {d} v r => ∑ i, DPTheory.HG05.Reconstruction.W r i * v i
```

### `DPTheory.HG05.Reconstruction.mask` (`def`, L8258)

```lean
def DPTheory.HG05.Reconstruction.mask :
{k d : ℕ} → ℕ → DPTheory.HG05.Reconstruction.Items d k → Bool
:=
fun {k d} n u =>
  if h : 0 < n ∧ n ≤ Fintype.card (DPTheory.HG05.Reconstruction.Index d × Bool) then
    have p := (Fintype.equivFin (DPTheory.HG05.Reconstruction.Index d × Bool)).symm ⟨n - 1, ⋯⟩;
    decide (DPTheory.HG05.Reconstruction.W p.1 u.1 = if p.2 = true then 1 else -1)
  else false
```

### `DPTheory.HG05.Reconstruction.query` (`def`, L8266)

```lean
def DPTheory.HG05.Reconstruction.query :
{d : ℕ} → DPTheory.HG05.Reconstruction.Index d → Bool → ℕ
:=
fun {d} r z => ↑((Fintype.equivFin (DPTheory.HG05.Reconstruction.Index d × Bool)) (r, z)) + 1
```

### `DPTheory.HG05.Reconstruction.bit` (`def`, L8274)

```lean
def DPTheory.HG05.Reconstruction.bit :
Bool → ℝ
:=
fun z => if z = true then 1 else 0
```

### `DPTheory.HG05.Reconstruction.code` (`def`, L8278)

```lean
def DPTheory.HG05.Reconstruction.code :
{d : ℕ} →
  (T k : ℕ) →
    [NeZero k] →
      DPTheory.HG05.Reconstruction.Bits d →
        DPTheory.HG05.TurnstileStream (DPTheory.HG05.Reconstruction.Items d k) T
:=
fun {d} T k [NeZero k] b =>
  DPTheory.HG05.Reconstruction.blocks T DPTheory.HG05.Reconstruction.mask fun u => b u.1
```

### `DPTheory.HG05.Reconstruction.Good` (`def`, L8295)

```lean
def DPTheory.HG05.Reconstruction.Good :
{T : ℕ} →
  {U : Type u_1} →
    [DecidableEq U] →
      DPTheory.HG05.PresenceMode → ℝ → DPTheory.HG05.TurnstileStream U T → Set (Fin T → ℝ)
:=
fun {T} {U} [DecidableEq U] mode α x =>
  {y | ∀ (t : Fin T), |y t - DPTheory.HG05.distinctCount mode x (↑t + 1)| ≤ α}
```

### `DPTheory.HG05.Reconstruction.miss` (`def`, L8304)

```lean
def DPTheory.HG05.Reconstruction.miss :
Bool → Bool → ℝ
:=
fun x y => if x = y then 0 else 1
```

### `DPTheory.HG05.Reconstruction.guess` (`def`, L8306)

```lean
def DPTheory.HG05.Reconstruction.guess :
{d : ℕ} →
  ℕ → (DPTheory.HG05.Reconstruction.Index d → ℝ) → DPTheory.HG05.Reconstruction.Index d → Bool
:=
fun {d} k v i =>
  decide
    (↑k * ↑(Fintype.card (DPTheory.HG05.Reconstruction.Index d)) / 2 ≤
      DPTheory.HG05.Reconstruction.transform v i)
```

### `DPTheory.HG05.Reconstruction.toggle` (`def`, L8349)

```lean
def DPTheory.HG05.Reconstruction.toggle :
{d : ℕ} →
  DPTheory.HG05.Reconstruction.Index d →
    DPTheory.HG05.Reconstruction.Bits d → DPTheory.HG05.Reconstruction.Bits d
:=
fun {d} i b => Function.update b i !b i
```

### `DPTheory.HG05.Reconstruction.renameStream` (`def`, L8513)

```lean
def DPTheory.HG05.Reconstruction.renameStream :
{U : Type} →
  {T : ℕ} →
    {V : Type u_1} → (U ↪ V) → DPTheory.HG05.TurnstileStream U T → DPTheory.HG05.TurnstileStream V T
:=
fun {U} {T} {V} e x t =>
  match x t with
  | DPTheory.HG05.TurnstileEvent.insert u => DPTheory.HG05.TurnstileEvent.insert (e u)
  | DPTheory.HG05.TurnstileEvent.delete u => DPTheory.HG05.TurnstileEvent.delete (e u)
  | DPTheory.HG05.TurnstileEvent.noop => DPTheory.HG05.TurnstileEvent.noop
```

### `DPTheory.HG05.Reconstruction.copies` (`def`, L8571)

```lean
def DPTheory.HG05.Reconstruction.copies :
ℝ → ℕ
:=
fun ε => ⌊1 / ε⌋₊
```

### `DPTheory.HG05.Reconstruction.depth` (`def`, L8573)

```lean
def DPTheory.HG05.Reconstruction.depth :
ℕ → ℝ → ℕ
:=
fun T ε => Nat.log 4 (T / (5 * DPTheory.HG05.Reconstruction.copies ε))
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (241)

### `DPTheory.HG05.deltaEvent_eq_zero_of_item_ne` (`theorem`, L120)

```lean
theorem DPTheory.HG05.deltaEvent_eq_zero_of_item_ne :
∀ {U : Type u_1} [inst : DecidableEq U] {u : U} {e : DPTheory.HG05.TurnstileEvent U},
  e.item? ≠ some u → DPTheory.HG05.deltaEvent u e = 0
```

### `DPTheory.HG05.abs_deltaEvent_le_one` (`theorem`, L131)

```lean
theorem DPTheory.HG05.abs_deltaEvent_le_one :
∀ {U : Type u_1} [inst : DecidableEq U] (u : U) (e : DPTheory.HG05.TurnstileEvent U),
  |DPTheory.HG05.deltaEvent u e| ≤ 1
```

### `DPTheory.HG05.presenceInt_zero` (`theorem`, L148)

```lean
theorem DPTheory.HG05.presenceInt_zero :
∀ (mode : DPTheory.HG05.PresenceMode), DPTheory.HG05.presenceInt mode 0 = 0
```

### `DPTheory.HG05.presence_zero` (`theorem`, L152)

```lean
theorem DPTheory.HG05.presence_zero :
∀ (mode : DPTheory.HG05.PresenceMode), DPTheory.HG05.presence mode 0 = 0
```

### `DPTheory.HG05.presenceInt_nonneg` (`theorem`, L156)

```lean
theorem DPTheory.HG05.presenceInt_nonneg :
∀ (mode : DPTheory.HG05.PresenceMode) (c : ℤ), 0 ≤ DPTheory.HG05.presenceInt mode c
```

### `DPTheory.HG05.presenceInt_le_one` (`theorem`, L159)

```lean
theorem DPTheory.HG05.presenceInt_le_one :
∀ (mode : DPTheory.HG05.PresenceMode) (c : ℤ), DPTheory.HG05.presenceInt mode c ≤ 1
```

### `DPTheory.HG05.presence_nonneg` (`theorem`, L162)

```lean
theorem DPTheory.HG05.presence_nonneg :
∀ (mode : DPTheory.HG05.PresenceMode) (c : ℤ), 0 ≤ DPTheory.HG05.presence mode c
```

### `DPTheory.HG05.presence_le_one` (`theorem`, L166)

```lean
theorem DPTheory.HG05.presence_le_one :
∀ (mode : DPTheory.HG05.PresenceMode) (c : ℤ), DPTheory.HG05.presence mode c ≤ 1
```

### `DPTheory.HG05.prefixCount_zero` (`theorem`, L180)

```lean
theorem DPTheory.HG05.prefixCount_zero :
∀ {U : Type u_1} [inst : DecidableEq U] {T : ℕ} (x : DPTheory.HG05.TurnstileStream U T) (u : U),
  DPTheory.HG05.prefixCount x 0 u = 0
```

### `DPTheory.HG05.prefixActivity_zero` (`theorem`, L185)

```lean
theorem DPTheory.HG05.prefixActivity_zero :
∀ {U : Type u_1} [inst : DecidableEq U] {T : ℕ} (x : DPTheory.HG05.TurnstileStream U T) (u : U),
  DPTheory.HG05.prefixActivity x 0 u = 0
```

### `DPTheory.HG05.prefixCount_succ` (`theorem`, L190)

```lean
theorem DPTheory.HG05.prefixCount_succ :
∀ {U : Type u_1} [inst : DecidableEq U] {T : ℕ} (x : DPTheory.HG05.TurnstileStream U T) (t : Fin T)
  (u : U),
  DPTheory.HG05.prefixCount x (↑t + 1) u =
    DPTheory.HG05.prefixCount x (↑t) u + DPTheory.HG05.deltaEvent u (x t)
```

### `DPTheory.HG05.prefixActivity_succ` (`theorem`, L211)

```lean
theorem DPTheory.HG05.prefixActivity_succ :
∀ {U : Type u_1} [inst : DecidableEq U] {T : ℕ} (x : DPTheory.HG05.TurnstileStream U T) (t : Fin T)
  (u : U),
  DPTheory.HG05.prefixActivity x (↑t + 1) u =
    DPTheory.HG05.prefixActivity x (↑t) u + if (x t).item? = some u then 1 else 0
```

### `DPTheory.HG05.prefixActivity_mono` (`theorem`, L233)

```lean
theorem DPTheory.HG05.prefixActivity_mono :
∀ {U : Type u_1} [inst : DecidableEq U] {T : ℕ} (x : DPTheory.HG05.TurnstileStream U T) {t₁ t₂ : ℕ},
  t₁ ≤ t₂ → ∀ (u : U), DPTheory.HG05.prefixActivity x t₁ u ≤ DPTheory.HG05.prefixActivity x t₂ u
```

### `DPTheory.HG05.abs_prefixCount_le_activity` (`theorem`, L244)

```lean
theorem DPTheory.HG05.abs_prefixCount_le_activity :
∀ {U : Type u_1} [inst : DecidableEq U] {T : ℕ} (x : DPTheory.HG05.TurnstileStream U T) (t : ℕ)
  (u : U), |DPTheory.HG05.prefixCount x t u| ≤ ↑(DPTheory.HG05.prefixActivity x t u)
```

### `DPTheory.HG05.prefixActivity_le_min` (`theorem`, L257)

```lean
theorem DPTheory.HG05.prefixActivity_le_min :
∀ {U : Type u_1} [inst : DecidableEq U] {T : ℕ} (x : DPTheory.HG05.TurnstileStream U T) (t : ℕ)
  (u : U), DPTheory.HG05.prefixActivity x t u ≤ T
```

### `DPTheory.HG05.abs_prefixCount_le_T` (`theorem`, L266)

```lean
theorem DPTheory.HG05.abs_prefixCount_le_T :
∀ {U : Type u_1} [inst : DecidableEq U] {T : ℕ} (x : DPTheory.HG05.TurnstileStream U T) (t : ℕ)
  (u : U), |DPTheory.HG05.prefixCount x t u| ≤ ↑T
```

### `DPTheory.HG05.mem_activeUniverse_iff` (`theorem`, L279)

```lean
theorem DPTheory.HG05.mem_activeUniverse_iff :
∀ {U : Type u_1} [inst : DecidableEq U] {T : ℕ} (x : DPTheory.HG05.TurnstileStream U T) (u : U),
  u ∈ DPTheory.HG05.activeUniverse x ↔ ∃ s, (x s).item? = some u
```

### `DPTheory.HG05.prefixCount_eq_zero_of_not_mem_activeUniverse` (`theorem`, L294)

```lean
theorem DPTheory.HG05.prefixCount_eq_zero_of_not_mem_activeUniverse :
∀ {U : Type u_1} [inst : DecidableEq U] {T : ℕ} (x : DPTheory.HG05.TurnstileStream U T) (t : ℕ)
  {u : U}, u ∉ DPTheory.HG05.activeUniverse x → DPTheory.HG05.prefixCount x t u = 0
```

### `DPTheory.HG05.prefixActivity_eq_zero_of_not_mem_activeUniverse` (`theorem`, L305)

```lean
theorem DPTheory.HG05.prefixActivity_eq_zero_of_not_mem_activeUniverse :
∀ {U : Type u_1} [inst : DecidableEq U] {T : ℕ} (x : DPTheory.HG05.TurnstileStream U T) (t : ℕ)
  {u : U}, u ∉ DPTheory.HG05.activeUniverse x → DPTheory.HG05.prefixActivity x t u = 0
```

### `DPTheory.HG05.sum_prefixActivity_le_T` (`theorem`, L315)

```lean
theorem DPTheory.HG05.sum_prefixActivity_le_T :
∀ {U : Type u_1} [inst : DecidableEq U] {T : ℕ} (x : DPTheory.HG05.TurnstileStream U T) (t : ℕ),
  ∑ u ∈ DPTheory.HG05.activeUniverse x, DPTheory.HG05.prefixActivity x t u ≤ T
```

### `DPTheory.HG05.distinctCountInt_eq_sum_superset` (`theorem`, L345)

```lean
theorem DPTheory.HG05.distinctCountInt_eq_sum_superset :
∀ {U : Type u_1} [inst : DecidableEq U] {T : ℕ} (mode : DPTheory.HG05.PresenceMode)
  (x : DPTheory.HG05.TurnstileStream U T) (t : ℕ) {S : Finset U},
  DPTheory.HG05.activeUniverse x ⊆ S →
    DPTheory.HG05.distinctCountInt mode x t =
      ∑ u ∈ S, DPTheory.HG05.presenceInt mode (DPTheory.HG05.prefixCount x t u)
```

### `DPTheory.HG05.distinctCount_nonneg` (`theorem`, L353)

```lean
theorem DPTheory.HG05.distinctCount_nonneg :
∀ {U : Type u_1} [inst : DecidableEq U] {T : ℕ} (mode : DPTheory.HG05.PresenceMode)
  (x : DPTheory.HG05.TurnstileStream U T) (t : ℕ), 0 ≤ DPTheory.HG05.distinctCount mode x t
```

### `DPTheory.HG05.distinctCount_le_T` (`theorem`, L360)

```lean
theorem DPTheory.HG05.distinctCount_le_T :
∀ {U : Type u_1} [inst : DecidableEq U] {T : ℕ} (mode : DPTheory.HG05.PresenceMode)
  (x : DPTheory.HG05.TurnstileStream U T) (t : ℕ), DPTheory.HG05.distinctCount mode x t ≤ ↑T
```

### `DPTheory.HG05.eventReplaceAdj_iff_eq_or_exists` (`theorem`, L402)

```lean
theorem DPTheory.HG05.eventReplaceAdj_iff_eq_or_exists :
∀ {U : Type u_1} [inst : DecidableEq U] {T : ℕ} {x y : DPTheory.HG05.TurnstileStream U T},
  DPTheory.HG05.EventReplaceAdj x y ↔ x = y ∨ ∃ tStar, ∀ (t : Fin T), t ≠ tStar → x t = y t
```

### `DPTheory.HG05.eventAddRemoveAdj_implies_eventReplaceAdj` (`theorem`, L433)

```lean
theorem DPTheory.HG05.eventAddRemoveAdj_implies_eventReplaceAdj :
∀ {U : Type u_1} [inst : DecidableEq U] {T : ℕ} {x y : DPTheory.HG05.TurnstileStream U T},
  DPTheory.HG05.EventAddRemoveAdj x y → DPTheory.HG05.EventReplaceAdj x y
```

### `DPTheory.HG05.fixedPrefixCount_zero` (`theorem`, L447)

```lean
theorem DPTheory.HG05.fixedPrefixCount_zero :
∀ {n T : ℕ} (z : DPTheory.HG05.FixedStream n T) (i : Fin n),
  DPTheory.HG05.fixedPrefixCount z 0 i = 0
```

### `DPTheory.HG05.fixedPrefixCount_succ` (`theorem`, L452)

```lean
theorem DPTheory.HG05.fixedPrefixCount_succ :
∀ {n T : ℕ} (z : DPTheory.HG05.FixedStream n T) (t : Fin T) (i : Fin n),
  DPTheory.HG05.fixedPrefixCount z (↑t + 1) i = DPTheory.HG05.fixedPrefixCount z (↑t) i + z t i
```

### `DPTheory.HG05.fixedSlotReplaceAdj_symm` (`theorem`, L487)

```lean
theorem DPTheory.HG05.fixedSlotReplaceAdj_symm :
∀ {n T : ℕ} {z₁ z₂ : DPTheory.HG05.FixedStream n T},
  DPTheory.HG05.FixedSlotReplaceAdj z₁ z₂ → DPTheory.HG05.FixedSlotReplaceAdj z₂ z₁
```

### `DPTheory.HG05.measurable_prefixProj` (`theorem`, L501)

```lean
theorem DPTheory.HG05.measurable_prefixProj :
∀ {T : ℕ} (k : ℕ) (hk : k ≤ T), Measurable (DPTheory.HG05.prefixProj k hk)
```

### `DPTheory.HG05.ip_comm` (`theorem`, L537)

```lean
theorem DPTheory.HG05.ip_comm :
∀ (H : ℕ) (x y : DPTheory.HG05.HilbVec H), DPTheory.HG05.ip H x y = DPTheory.HG05.ip H y x
```

### `DPTheory.HG05.ip_zero_left` (`theorem`, L543)

```lean
theorem DPTheory.HG05.ip_zero_left :
∀ (H : ℕ) (y : DPTheory.HG05.HilbVec H), DPTheory.HG05.ip H 0 y = 0
```

### `DPTheory.HG05.ip_zero_right` (`theorem`, L546)

```lean
theorem DPTheory.HG05.ip_zero_right :
∀ (H : ℕ) (x : DPTheory.HG05.HilbVec H), DPTheory.HG05.ip H x 0 = 0
```

### `DPTheory.HG05.ip_add_left` (`theorem`, L549)

```lean
theorem DPTheory.HG05.ip_add_left :
∀ (H : ℕ) (x y z : DPTheory.HG05.HilbVec H),
  DPTheory.HG05.ip H (x + y) z = DPTheory.HG05.ip H x z + DPTheory.HG05.ip H y z
```

### `DPTheory.HG05.ip_add_right` (`theorem`, L558)

```lean
theorem DPTheory.HG05.ip_add_right :
∀ (H : ℕ) (x y z : DPTheory.HG05.HilbVec H),
  DPTheory.HG05.ip H x (y + z) = DPTheory.HG05.ip H x y + DPTheory.HG05.ip H x z
```

### `DPTheory.HG05.ip_smul_left` (`theorem`, L562)

```lean
theorem DPTheory.HG05.ip_smul_left :
∀ (H : ℕ) (c : ℝ) (x y : DPTheory.HG05.HilbVec H),
  DPTheory.HG05.ip H (c • x) y = c * DPTheory.HG05.ip H x y
```

### `DPTheory.HG05.ip_smul_right` (`theorem`, L571)

```lean
theorem DPTheory.HG05.ip_smul_right :
∀ (H : ℕ) (c : ℝ) (x y : DPTheory.HG05.HilbVec H),
  DPTheory.HG05.ip H x (c • y) = c * DPTheory.HG05.ip H x y
```

### `DPTheory.HG05.ip_neg_left` (`theorem`, L575)

```lean
theorem DPTheory.HG05.ip_neg_left :
∀ (H : ℕ) (x y : DPTheory.HG05.HilbVec H), DPTheory.HG05.ip H (-x) y = -DPTheory.HG05.ip H x y
```

### `DPTheory.HG05.ip_neg_right` (`theorem`, L579)

```lean
theorem DPTheory.HG05.ip_neg_right :
∀ (H : ℕ) (x y : DPTheory.HG05.HilbVec H), DPTheory.HG05.ip H x (-y) = -DPTheory.HG05.ip H x y
```

### `DPTheory.HG05.ip_sub_left` (`theorem`, L582)

```lean
theorem DPTheory.HG05.ip_sub_left :
∀ (H : ℕ) (x y z : DPTheory.HG05.HilbVec H),
  DPTheory.HG05.ip H (x - y) z = DPTheory.HG05.ip H x z - DPTheory.HG05.ip H y z
```

### `DPTheory.HG05.ip_sub_right` (`theorem`, L586)

```lean
theorem DPTheory.HG05.ip_sub_right :
∀ (H : ℕ) (x y z : DPTheory.HG05.HilbVec H),
  DPTheory.HG05.ip H x (y - z) = DPTheory.HG05.ip H x y - DPTheory.HG05.ip H x z
```

### `DPTheory.HG05.normSq_zero` (`theorem`, L590)

```lean
theorem DPTheory.HG05.normSq_zero :
∀ (H : ℕ), DPTheory.HG05.normSq H 0 = 0
```

### `DPTheory.HG05.normSq_nonneg` (`theorem`, L592)

```lean
theorem DPTheory.HG05.normSq_nonneg :
∀ (H : ℕ) (x : DPTheory.HG05.HilbVec H), 0 ≤ DPTheory.HG05.normSq H x
```

### `DPTheory.HG05.normSq_add` (`theorem`, L598)

```lean
theorem DPTheory.HG05.normSq_add :
∀ (H : ℕ) (x y : DPTheory.HG05.HilbVec H),
  DPTheory.HG05.normSq H (x + y) =
    DPTheory.HG05.normSq H x + 2 * DPTheory.HG05.ip H x y + DPTheory.HG05.normSq H y
```

### `DPTheory.HG05.normSq_sub` (`theorem`, L604)

```lean
theorem DPTheory.HG05.normSq_sub :
∀ (H : ℕ) (x y : DPTheory.HG05.HilbVec H),
  DPTheory.HG05.normSq H (x - y) =
    DPTheory.HG05.normSq H x - 2 * DPTheory.HG05.ip H x y + DPTheory.HG05.normSq H y
```

### `DPTheory.HG05.normSq_smul` (`theorem`, L610)

```lean
theorem DPTheory.HG05.normSq_smul :
∀ (H : ℕ) (c : ℝ) (x : DPTheory.HG05.HilbVec H),
  DPTheory.HG05.normSq H (c • x) = c ^ 2 * DPTheory.HG05.normSq H x
```

### `DPTheory.HG05.hNorm_nonneg` (`theorem`, L616)

```lean
theorem DPTheory.HG05.hNorm_nonneg :
∀ (H : ℕ) (x : DPTheory.HG05.HilbVec H), 0 ≤ DPTheory.HG05.hNorm H x
```

### `DPTheory.HG05.hNorm_sq` (`theorem`, L619)

```lean
theorem DPTheory.HG05.hNorm_sq :
∀ (H : ℕ) (x : DPTheory.HG05.HilbVec H), DPTheory.HG05.hNorm H x ^ 2 = DPTheory.HG05.normSq H x
```

### `DPTheory.HG05.ip_sq_le_normSq_mul` (`theorem`, L622)

```lean
theorem DPTheory.HG05.ip_sq_le_normSq_mul :
∀ (H : ℕ) (x y : DPTheory.HG05.HilbVec H),
  DPTheory.HG05.ip H x y ^ 2 ≤ DPTheory.HG05.normSq H x * DPTheory.HG05.normSq H y
```

### `DPTheory.HG05.abs_ip_le_hNorm_mul` (`theorem`, L652)

```lean
theorem DPTheory.HG05.abs_ip_le_hNorm_mul :
∀ (H : ℕ) (x y : DPTheory.HG05.HilbVec H),
  |DPTheory.HG05.ip H x y| ≤ DPTheory.HG05.hNorm H x * DPTheory.HG05.hNorm H y
```

### `DPTheory.HG05.normSq_projBall_le_one` (`theorem`, L664)

```lean
theorem DPTheory.HG05.normSq_projBall_le_one :
∀ (H : ℕ) (x : DPTheory.HG05.HilbVec H), DPTheory.HG05.normSq H (DPTheory.HG05.projBall H x) ≤ 1
```

### `DPTheory.HG05.projBall_eq_self_of_normSq_le_one` (`theorem`, L673)

```lean
theorem DPTheory.HG05.projBall_eq_self_of_normSq_le_one :
∀ (H : ℕ) {x : DPTheory.HG05.HilbVec H},
  DPTheory.HG05.normSq H x ≤ 1 → DPTheory.HG05.projBall H x = x
```

### `DPTheory.HG05.projBall_variational` (`theorem`, L677)

```lean
theorem DPTheory.HG05.projBall_variational :
∀ (H : ℕ) (x z : DPTheory.HG05.HilbVec H),
  DPTheory.HG05.normSq H z ≤ 1 →
    DPTheory.HG05.ip H (x - DPTheory.HG05.projBall H x) (z - DPTheory.HG05.projBall H x) ≤ 0
```

### `DPTheory.HG05.projBall_nonexpansive` (`theorem`, L710)

```lean
theorem DPTheory.HG05.projBall_nonexpansive :
∀ (H : ℕ) (x y : DPTheory.HG05.HilbVec H),
  DPTheory.HG05.normSq H (DPTheory.HG05.projBall H x - DPTheory.HG05.projBall H y) ≤
    DPTheory.HG05.normSq H (x - y)
```

### `DPTheory.HG05.projBall_step_nonexpansive` (`theorem`, L737)

```lean
theorem DPTheory.HG05.projBall_step_nonexpansive :
∀ (H : ℕ) (x y w : DPTheory.HG05.HilbVec H),
  DPTheory.HG05.normSq H (DPTheory.HG05.projBall H (x + w) - DPTheory.HG05.projBall H (y + w)) ≤
    DPTheory.HG05.normSq H (x - y)
```

### `DPTheory.HG05.projBall_progress_le` (`theorem`, L744)

```lean
theorem DPTheory.HG05.projBall_progress_le :
∀ (H : ℕ) {z : DPTheory.HG05.HilbVec H},
  DPTheory.HG05.normSq H z ≤ 1 →
    ∀ (x w : DPTheory.HG05.HilbVec H),
      DPTheory.HG05.normSq H (z - DPTheory.HG05.projBall H (x + w)) ≤
        DPTheory.HG05.normSq H (z - x) - 2 * DPTheory.HG05.ip H (z - x) w + DPTheory.HG05.normSq H w
```

### `DPTheory.HG05.shiftOp_zero` (`theorem`, L769)

```lean
theorem DPTheory.HG05.shiftOp_zero :
∀ (H : ℕ) (x : DPTheory.HG05.HilbVec H), DPTheory.HG05.shiftOp H 0 x = x
```

### `DPTheory.HG05.shiftOp_zero_vec` (`theorem`, L773)

```lean
theorem DPTheory.HG05.shiftOp_zero_vec :
∀ (H : ℕ) (z : ℤ), DPTheory.HG05.shiftOp H z 0 = 0
```

### `DPTheory.HG05.shiftOp_sub` (`theorem`, L777)

```lean
theorem DPTheory.HG05.shiftOp_sub :
∀ (H : ℕ) (z : ℤ) (x y : DPTheory.HG05.HilbVec H),
  DPTheory.HG05.shiftOp H z (x - y) = DPTheory.HG05.shiftOp H z x - DPTheory.HG05.shiftOp H z y
```

### `DPTheory.HG05.shiftOp_embedVec` (`theorem`, L781)

```lean
theorem DPTheory.HG05.shiftOp_embedVec :
∀ (H : ℕ) (z c : ℤ),
  DPTheory.HG05.shiftOp H z (DPTheory.HG05.embedVec H c) = DPTheory.HG05.embedVec H (c + z)
```

### `DPTheory.HG05.ip_shiftOp` (`theorem`, L790)

```lean
theorem DPTheory.HG05.ip_shiftOp :
∀ (H : ℕ) (z : ℤ) (x y : DPTheory.HG05.HilbVec H),
  DPTheory.HG05.ip H (DPTheory.HG05.shiftOp H z x) (DPTheory.HG05.shiftOp H z y) =
    DPTheory.HG05.ip H x y
```

### `DPTheory.HG05.normSq_shiftOp` (`theorem`, L798)

```lean
theorem DPTheory.HG05.normSq_shiftOp :
∀ (H : ℕ) (z : ℤ) (x : DPTheory.HG05.HilbVec H),
  DPTheory.HG05.normSq H (DPTheory.HG05.shiftOp H z x) = DPTheory.HG05.normSq H x
```

### `DPTheory.HG05.normSq_embedVec` (`theorem`, L803)

```lean
theorem DPTheory.HG05.normSq_embedVec :
∀ {H : ℕ}, 1 ≤ H → ∀ (c : ℤ), DPTheory.HG05.normSq H (DPTheory.HG05.embedVec H c) = 1
```

### `DPTheory.HG05.inTarget_zero_false` (`theorem`, L876)

```lean
theorem DPTheory.HG05.inTarget_zero_false :
∀ {T H : ℕ},
  2 * T + 1 ≤ 2 ^ H →
    ∀ (mode : DPTheory.HG05.PresenceMode), DPTheory.HG05.inTarget T H mode 0 = false
```

### `DPTheory.HG05.inTarget_eq_presence` (`theorem`, L885)

```lean
theorem DPTheory.HG05.inTarget_eq_presence :
∀ {T H : ℕ},
  2 * T + 1 ≤ 2 ^ H →
    ∀ (mode : DPTheory.HG05.PresenceMode) {c : ℤ},
      |c| ≤ ↑T →
        (if DPTheory.HG05.inTarget T H mode ↑c = true then 1 else 0) = DPTheory.HG05.presence mode c
```

### `DPTheory.HG05.cellStart_eq_self_of_dvd` (`theorem`, L976)

```lean
theorem DPTheory.HG05.cellStart_eq_self_of_dvd :
∀ {H k : ℕ} (o s : ZMod (2 ^ H)), 2 ^ k ∣ (s - o).val → DPTheory.HG05.cellStart H k o s = s
```

### `DPTheory.HG05.mem_cyclicInterval_iff_cellStart` (`theorem`, L983)

```lean
theorem DPTheory.HG05.mem_cyclicInterval_iff_cellStart :
∀ {H : ℕ} (k : Fin H) (o s x : ZMod (2 ^ H)),
  2 ^ ↑k ∣ (s - o).val →
    (DPTheory.HG05.inCyclicInterval H k s x = true ↔ DPTheory.HG05.cellStart H (↑k) o x = s)
```

### `DPTheory.HG05.cellStart_parent_eq` (`theorem`, L1031)

```lean
theorem DPTheory.HG05.cellStart_parent_eq :
∀ {H : ℕ} (k : Fin H) (o x : ZMod (2 ^ H)),
  DPTheory.HG05.cellStart H (↑k + 1) o (DPTheory.HG05.cellStart H (↑k) o x) =
    DPTheory.HG05.cellStart H (↑k + 1) o x
```

### `DPTheory.HG05.sum_isSelectedCell_covering` (`theorem`, L1049)

```lean
theorem DPTheory.HG05.sum_isSelectedCell_covering :
∀ {T H : ℕ},
  2 * T + 1 ≤ 2 ^ H →
    ∀ (mode : DPTheory.HG05.PresenceMode) (o x : ZMod (2 ^ H)),
      (∑ k,
          ∑ s,
            if
                (DPTheory.HG05.isSelectedCell T H mode o k s &&
                    DPTheory.HG05.inCyclicInterval H k s x) =
                  true then
              1
            else 0) =
        if DPTheory.HG05.inTarget T H mode x = true then 1 else 0
```

### `DPTheory.HG05.card_aligned_origins` (`theorem`, L1168)

```lean
theorem DPTheory.HG05.card_aligned_origins :
∀ {H : ℕ} (k : Fin H) (s : ZMod (2 ^ H)), {o | 2 ^ ↑k ∣ (s - o).val}.card = 2 ^ (H - ↑k)
```

### `DPTheory.HG05.card_selected_cells_le_two` (`theorem`, L1215)

```lean
theorem DPTheory.HG05.card_selected_cells_le_two :
∀ {T H : ℕ},
  1 ≤ T →
    2 * T + 1 ≤ 2 ^ H →
      ∀ (mode : DPTheory.HG05.PresenceMode) (o : ZMod (2 ^ H)) (k : Fin H),
        {s | DPTheory.HG05.isSelectedCell T H mode o k s = true}.card ≤ 2
```

### `DPTheory.HG05.selProb_nonneg` (`theorem`, L1482)

```lean
theorem DPTheory.HG05.selProb_nonneg :
∀ (T H : ℕ) (mode : DPTheory.HG05.PresenceMode) (k : Fin H) (s : ZMod (2 ^ H)),
  0 ≤ DPTheory.HG05.selProb T H mode k s
```

### `DPTheory.HG05.selProb_le_inv_pow` (`theorem`, L1486)

```lean
theorem DPTheory.HG05.selProb_le_inv_pow :
∀ (T H : ℕ) (mode : DPTheory.HG05.PresenceMode) (k : Fin H) (s : ZMod (2 ^ H)),
  DPTheory.HG05.selProb T H mode k s ≤ 1 / 2 ^ ↑k
```

### `DPTheory.HG05.sum_selProb_le_two` (`theorem`, L1506)

```lean
theorem DPTheory.HG05.sum_selProb_le_two :
∀ {T H : ℕ},
  1 ≤ T →
    2 * T + 1 ≤ 2 ^ H →
      ∀ (mode : DPTheory.HG05.PresenceMode) (k : Fin H), ∑ s, DPTheory.HG05.selProb T H mode k s ≤ 2
```

### `DPTheory.HG05.ip_readoutVec_embedVec` (`theorem`, L1536)

```lean
theorem DPTheory.HG05.ip_readoutVec_embedVec :
∀ {T H : ℕ},
  1 ≤ H →
    2 * T + 1 ≤ 2 ^ H →
      ∀ (mode : DPTheory.HG05.PresenceMode) {c : ℤ},
        |c| ≤ ↑T →
          DPTheory.HG05.ip H (DPTheory.HG05.readoutVec T H mode) (DPTheory.HG05.embedVec H c) =
            DPTheory.HG05.presence mode c
```

### `DPTheory.HG05.normSq_readoutVec_le` (`theorem`, L1601)

```lean
theorem DPTheory.HG05.normSq_readoutVec_le :
∀ {T H : ℕ},
  1 ≤ T →
    2 * T + 1 ≤ 2 ^ H →
      ∀ (mode : DPTheory.HG05.PresenceMode),
        DPTheory.HG05.normSq H (DPTheory.HG05.readoutVec T H mode) ≤ 2 * ↑H ^ 2
```

### `DPTheory.HG05.hNorm_readoutVec_le_sqrt_two_mul` (`theorem`, L1652)

```lean
theorem DPTheory.HG05.hNorm_readoutVec_le_sqrt_two_mul :
∀ {T H : ℕ},
  1 ≤ T →
    2 * T + 1 ≤ 2 ^ H →
      ∀ (mode : DPTheory.HG05.PresenceMode),
        DPTheory.HG05.hNorm H (DPTheory.HG05.readoutVec T H mode) ≤ √2 * ↑H
```

### `DPTheory.HG05.normSq_readoutVec_le_B_sq` (`theorem`, L1663)

```lean
theorem DPTheory.HG05.normSq_readoutVec_le_B_sq :
∀ {T H : ℕ},
  1 ≤ T →
    2 * T + 1 ≤ 2 ^ H →
      ∀ (mode : DPTheory.HG05.PresenceMode),
        DPTheory.HG05.normSq H (DPTheory.HG05.readoutVec T H mode) ≤ ↑(2 * H) ^ 2
```

### `DPTheory.HG05.hNorm_readoutVec_le_B` (`theorem`, L1671)

```lean
theorem DPTheory.HG05.hNorm_readoutVec_le_B :
∀ {T H : ℕ},
  1 ≤ T →
    2 * T + 1 ≤ 2 ^ H →
      ∀ (mode : DPTheory.HG05.PresenceMode),
        DPTheory.HG05.hNorm H (DPTheory.HG05.readoutVec T H mode) ≤ ↑(2 * H)
```

### `DPTheory.HG05.exp_le_one_add_add_sq` (`theorem`, L1688)

```lean
theorem DPTheory.HG05.exp_le_one_add_add_sq :
∀ {x : ℝ}, |x| ≤ 1 → Real.exp x ≤ 1 + x + x ^ 2
```

### `DPTheory.HG05.one_sub_exp_neg_ge_half` (`theorem`, L1700)

```lean
theorem DPTheory.HG05.one_sub_exp_neg_ge_half :
∀ {b : ℝ}, 0 ≤ b → b ≤ 1 / 4 → b / 2 ≤ 1 - Real.exp (-b)
```

### `DPTheory.HG05.exp_neg_ge_half` (`theorem`, L1706)

```lean
theorem DPTheory.HG05.exp_neg_ge_half :
∀ {u : ℝ}, u ≤ 1 / 16 → 1 / 2 ≤ Real.exp (-u)
```

### `DPTheory.HG05.exp_sub_one_le_two_mul` (`theorem`, L1711)

```lean
theorem DPTheory.HG05.exp_sub_one_le_two_mul :
∀ {u : ℝ}, 0 ≤ u → u ≤ 1 / 2 → Real.exp u - 1 ≤ 2 * u
```

### `DPTheory.HG05.abs_one_sub_exp_neg_le` (`theorem`, L1717)

```lean
theorem DPTheory.HG05.abs_one_sub_exp_neg_le :
∀ {ℓ lam : ℝ}, |ℓ| ≤ lam → |1 - Real.exp (-ℓ)| ≤ Real.exp lam - 1
```

### `DPTheory.HG05.sq_le_mul_abs_one_sub_exp_neg` (`theorem`, L1735)

```lean
theorem DPTheory.HG05.sq_le_mul_abs_one_sub_exp_neg :
∀ {ℓ lam : ℝ}, 0 ≤ lam → |ℓ| ≤ lam → ℓ ^ 2 ≤ lam * Real.exp lam * |1 - Real.exp (-ℓ)|
```

### `DPTheory.HG05.abs_floor_sub_floor_le` (`theorem`, L1760)

```lean
theorem DPTheory.HG05.abs_floor_sub_floor_le :
∀ {x y : ℝ} {Δ : ℕ}, |x - y| ≤ ↑Δ → |⌊x⌋ - ⌊y⌋| ≤ ↑Δ
```

### `DPTheory.HG05.pmfRatioBounded_refl` (`theorem`, L1787)

```lean
theorem DPTheory.HG05.pmfRatioBounded_refl :
∀ {Ω : Type u_1} (P : PMF Ω) {lam : ℝ}, 0 ≤ lam → DPTheory.HG05.PMFRatioBounded P P lam
```

### `DPTheory.HG05.pmfRatioBounded_symm` (`theorem`, L1799)

```lean
theorem DPTheory.HG05.pmfRatioBounded_symm :
∀ {Ω : Type u_1} {P Q : PMF Ω} {lam : ℝ},
  DPTheory.HG05.PMFRatioBounded P Q lam → DPTheory.HG05.PMFRatioBounded Q P lam
```

### `DPTheory.HG05.discLapPMF_shift_ratio_le` (`theorem`, L1835)

```lean
theorem DPTheory.HG05.discLapPMF_shift_ratio_le :
∀ {α : ℝ} (hα : 0 < α) {Δ lam : ℝ} {c₁ c₂ : ℤ},
  |↑c₁ - ↑c₂| ≤ Δ →
    α * Δ ≤ lam →
      ∀ (y : ℤ),
        (DPTheory.discLapPMF α hα) (y - c₁) ≤
          ENNReal.ofReal (Real.exp lam) * (DPTheory.discLapPMF α hα) (y - c₂)
```

### `DPTheory.HG05.discLap_map_ratioBounded` (`theorem`, L1873)

```lean
theorem DPTheory.HG05.discLap_map_ratioBounded :
∀ {Ω : Type u_1} {α : ℝ} (hα : 0 < α) {Δ lam : ℝ} (f : ℤ → Ω) {c₁ c₂ : ℤ},
  |↑c₁ - ↑c₂| ≤ Δ →
    α * Δ ≤ lam →
      DPTheory.HG05.PMFRatioBounded (PMF.map (fun z => f (c₁ + z)) (DPTheory.discLapPMF α hα))
        (PMF.map (fun z => f (c₂ + z)) (DPTheory.discLapPMF α hα)) lam
```

### `DPTheory.HG05.censoredDiscLapPMF_ratioBounded` (`theorem`, L1919)

```lean
theorem DPTheory.HG05.censoredDiscLapPMF_ratioBounded :
∀ {α : ℝ} (hα : 0 < α) (τ : ℝ) {Δ lam : ℝ} {c₁ c₂ : ℤ},
  |↑c₁ - ↑c₂| ≤ Δ →
    α * Δ ≤ lam →
      DPTheory.HG05.PMFRatioBounded (DPTheory.HG05.censoredDiscLapPMF α hα τ c₁)
        (DPTheory.HG05.censoredDiscLapPMF α hα τ c₂) lam
```

### `DPTheory.HG05.someDiscLapPMF_ratioBounded` (`theorem`, L1925)

```lean
theorem DPTheory.HG05.someDiscLapPMF_ratioBounded :
∀ {α : ℝ} (hα : 0 < α) {Δ lam : ℝ} {c₁ c₂ : ℤ},
  |↑c₁ - ↑c₂| ≤ Δ →
    α * Δ ≤ lam →
      DPTheory.HG05.PMFRatioBounded (DPTheory.HG05.someDiscLapPMF α hα c₁)
        (DPTheory.HG05.someDiscLapPMF α hα c₂) lam
```

### `DPTheory.HG05.pmf_toReal_summable` (`theorem`, L1937)

```lean
theorem DPTheory.HG05.pmf_toReal_summable :
∀ {Ω : Type u_1} (P : PMF Ω), Summable fun x => (P x).toReal
```

### `DPTheory.HG05.pmf_tsum_toReal` (`theorem`, L1942)

```lean
theorem DPTheory.HG05.pmf_tsum_toReal :
∀ {Ω : Type u_1} (P : PMF Ω), ∑' (x : Ω), (P x).toReal = 1
```

### `DPTheory.HG05.pmfRatioBounded_support_iff` (`theorem`, L1946)

```lean
theorem DPTheory.HG05.pmfRatioBounded_support_iff :
∀ {Ω : Type u_1} {P Q : PMF Ω} {lam : ℝ},
  DPTheory.HG05.PMFRatioBounded P Q lam → ∀ (x : Ω), P x = 0 ↔ Q x = 0
```

### `DPTheory.HG05.pmfRatioBounded_abs_llr_le` (`theorem`, L1962)

```lean
theorem DPTheory.HG05.pmfRatioBounded_abs_llr_le :
∀ {Ω : Type u_1} {P Q : PMF Ω} {lam : ℝ},
  0 ≤ lam → DPTheory.HG05.PMFRatioBounded P Q lam → ∀ (x : Ω), |DPTheory.HG05.pmfLLR P Q x| ≤ lam
```

### `DPTheory.HG05.pmfRatioBounded_mul_exp_neg_llr` (`theorem`, L1985)

```lean
theorem DPTheory.HG05.pmfRatioBounded_mul_exp_neg_llr :
∀ {Ω : Type u_1} {P Q : PMF Ω} {lam : ℝ},
  DPTheory.HG05.PMFRatioBounded P Q lam →
    ∀ (x : Ω), (P x).toReal * Real.exp (-DPTheory.HG05.pmfLLR P Q x) = (Q x).toReal
```

### `DPTheory.HG05.oneAtom_step_mgf_le_one` (`theorem`, L1998)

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

### `DPTheory.HG05.instDiscreteMeasurableSpaceOptionInt` (`theorem`, L2299)

```lean
theorem DPTheory.HG05.instDiscreteMeasurableSpaceOptionInt :
DiscreteMeasurableSpace (Option ℤ)
```

### `DPTheory.HG05.adaptivePMF_apply_succ` (`theorem`, L2312)

```lean
theorem DPTheory.HG05.adaptivePMF_apply_succ :
∀ (step : (k : ℕ) → (Fin k → Option ℤ) → PMF (Option ℤ)) (m : ℕ) (ω : Fin (m + 1) → Option ℤ),
  (DPTheory.HG05.adaptivePMF step (m + 1)) ω =
    (DPTheory.HG05.adaptivePMF step m) (Fin.init ω) * (step m (Fin.init ω)) (ω (Fin.last m))
```

### `DPTheory.HG05.adaptivePMF_map_init` (`theorem`, L2351)

```lean
theorem DPTheory.HG05.adaptivePMF_map_init :
∀ (step : (k : ℕ) → (Fin k → Option ℤ) → PMF (Option ℤ)) (m : ℕ),
  PMF.map Fin.init (DPTheory.HG05.adaptivePMF step (m + 1)) = DPTheory.HG05.adaptivePMF step m
```

### `DPTheory.HG05.adaptivePMF_map_prefix` (`theorem`, L2370)

```lean
theorem DPTheory.HG05.adaptivePMF_map_prefix :
∀ (step : (k : ℕ) → (Fin k → Option ℤ) → PMF (Option ℤ)) {k₀ m : ℕ} (hk : k₀ ≤ m),
  PMF.map (DPTheory.HG05.transcriptPrefix k₀ hk) (DPTheory.HG05.adaptivePMF step m) =
    DPTheory.HG05.adaptivePMF step k₀
```

### `DPTheory.HG05.adaptivePMF_prefix_eq` (`theorem`, L2395)

```lean
theorem DPTheory.HG05.adaptivePMF_prefix_eq :
∀ {step₁ step₂ : (k : ℕ) → (Fin k → Option ℤ) → PMF (Option ℤ)} {k₀ m : ℕ} (hk : k₀ ≤ m),
  (∀ k < k₀, step₁ k = step₂ k) →
    PMF.map (DPTheory.HG05.transcriptPrefix k₀ hk) (DPTheory.HG05.adaptivePMF step₁ m) =
      PMF.map (DPTheory.HG05.transcriptPrefix k₀ hk) (DPTheory.HG05.adaptivePMF step₂ m)
```

### `DPTheory.HG05.adaptivePMF_union_bound` (`theorem`, L2411)

```lean
theorem DPTheory.HG05.adaptivePMF_union_bound :
∀ (step : (k : ℕ) → (Fin k → Option ℤ) → PMF (Option ℤ))
  (bad : (k : ℕ) → (Fin k → Option ℤ) → Option ℤ → Prop) (m : ℕ) {p : ENNReal},
  (∀ k < m, ∀ (hist : Fin k → Option ℤ), (step k hist).toMeasure {y | bad k hist y} ≤ p) →
    (DPTheory.HG05.adaptivePMF step m).toMeasure
        {ω | ∃ k, bad (↑k) (DPTheory.HG05.transcriptPrefix ↑k ⋯ ω) (ω k)} ≤
      ↑m * p
```

### `DPTheory.HG05.totalCharge_snoc` (`theorem`, L2508)

```lean
theorem DPTheory.HG05.totalCharge_snoc :
∀ (mark : (k : ℕ) → (Fin k → Option ℤ) → Bool) (m : ℕ) (hist : Fin m → Option ℤ) (y : Option ℤ),
  DPTheory.HG05.totalCharge mark (m + 1) (Fin.snoc hist y) =
    DPTheory.HG05.totalCharge mark m hist + if (mark m hist && !y.isNone) = true then 1 else 0
```

### `DPTheory.HG05.adaptivePMF_support_iff` (`theorem`, L2528)

```lean
theorem DPTheory.HG05.adaptivePMF_support_iff :
∀ {stepP stepQ : (k : ℕ) → (Fin k → Option ℤ) → PMF (Option ℤ)}
  (mark : (k : ℕ) → (Fin k → Option ℤ) → Bool) {lam : ℝ} (m : ℕ),
  (∀ k < m,
      ∀ (hist : Fin k → Option ℤ),
        if mark k hist = true then DPTheory.HG05.PMFRatioBounded (stepP k hist) (stepQ k hist) lam
        else stepP k hist = stepQ k hist) →
    ∀ (ω : Fin m → Option ℤ),
      (DPTheory.HG05.adaptivePMF stepP m) ω = 0 ↔ (DPTheory.HG05.adaptivePMF stepQ m) ω = 0
```

### `DPTheory.HG05.adaptivePMF_mgf_le_one` (`theorem`, L2554)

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

### `DPTheory.HG05.adaptivePMF_epsDeltaClose` (`theorem`, L2694)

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

### `DPTheory.HG05.one_le_treeDepth` (`theorem`, L2807)

```lean
theorem DPTheory.HG05.one_le_treeDepth :
∀ (T : ℕ), 1 ≤ DPTheory.HG05.treeDepth T
```

### `DPTheory.HG05.le_pow_treeDepth_sub_one` (`theorem`, L2810)

```lean
theorem DPTheory.HG05.le_pow_treeDepth_sub_one :
∀ (T : ℕ), T ≤ 2 ^ (DPTheory.HG05.treeDepth T - 1)
```

### `DPTheory.HG05.two_mul_add_one_le_pow_embedDim` (`theorem`, L2814)

```lean
theorem DPTheory.HG05.two_mul_add_one_le_pow_embedDim :
∀ (T : ℕ), 2 * T + 1 ≤ 2 ^ DPTheory.HG05.embedDim T
```

### `DPTheory.HG05.one_le_embedDim` (`theorem`, L2817)

```lean
theorem DPTheory.HG05.one_le_embedDim :
∀ {T : ℕ}, 1 ≤ T → 1 ≤ DPTheory.HG05.embedDim T
```

### `DPTheory.HG05.two_le_embedB` (`theorem`, L2825)

```lean
theorem DPTheory.HG05.two_le_embedB :
∀ {T : ℕ}, 1 ≤ T → 2 ≤ DPTheory.HG05.embedB T
```

### `DPTheory.HG05.blockLen_pos` (`theorem`, L2834)

```lean
theorem DPTheory.HG05.blockLen_pos :
∀ (D : ℕ) (idx : Fin D), 0 < DPTheory.HG05.blockLen D idx
```

### `DPTheory.HG05.blockLen_last` (`theorem`, L2837)

```lean
theorem DPTheory.HG05.blockLen_last :
∀ (D : ℕ) (hD : 1 ≤ D), DPTheory.HG05.blockLen D ⟨D - 1, ⋯⟩ = 1
```

### `DPTheory.HG05.blockLen_parent` (`theorem`, L2842)

```lean
theorem DPTheory.HG05.blockLen_parent :
∀ (D : ℕ) {idx : Fin D} (hidx : 0 < ↑idx),
  DPTheory.HG05.blockLen D ⟨↑idx - 1, ⋯⟩ = 2 * DPTheory.HG05.blockLen D idx
```

### `DPTheory.HG05.blockStart_le` (`theorem`, L2852)

```lean
theorem DPTheory.HG05.blockStart_le :
∀ (D : ℕ) (idx : Fin D) (t : ℕ), DPTheory.HG05.blockStart D idx t ≤ t
```

### `DPTheory.HG05.lt_blockStart_add` (`theorem`, L2855)

```lean
theorem DPTheory.HG05.lt_blockStart_add :
∀ (D : ℕ) (idx : Fin D) (t : ℕ), t < DPTheory.HG05.blockStart D idx t + DPTheory.HG05.blockLen D idx
```

### `DPTheory.HG05.blockStart_eq_self_iff` (`theorem`, L2864)

```lean
theorem DPTheory.HG05.blockStart_eq_self_iff :
∀ (D : ℕ) (idx : Fin D) (t : ℕ),
  DPTheory.HG05.blockStart D idx t = t ↔ t % DPTheory.HG05.blockLen D idx = 0
```

### `DPTheory.HG05.blockStart_pred_eq_of_mod_ne_zero` (`theorem`, L2871)

```lean
theorem DPTheory.HG05.blockStart_pred_eq_of_mod_ne_zero :
∀ (D : ℕ) (idx : Fin D) {t : ℕ},
  t % DPTheory.HG05.blockLen D idx ≠ 0 →
    DPTheory.HG05.blockStart D idx (t - 1) = DPTheory.HG05.blockStart D idx t
```

### `DPTheory.HG05.mod_child_eq_zero_of_mod_parent_eq_zero` (`theorem`, L2885)

```lean
theorem DPTheory.HG05.mod_child_eq_zero_of_mod_parent_eq_zero :
∀ (D : ℕ) {idx : Fin D} (hidx : 0 < ↑idx) {t : ℕ},
  t % DPTheory.HG05.blockLen D ⟨↑idx - 1, ⋯⟩ = 0 → t % DPTheory.HG05.blockLen D idx = 0
```

### `DPTheory.HG05.parentBlockStart_le_blockStart` (`theorem`, L2896)

```lean
theorem DPTheory.HG05.parentBlockStart_le_blockStart :
∀ (D : ℕ) (idx : Fin D) (t : ℕ),
  DPTheory.HG05.parentBlockStart D idx t ≤ DPTheory.HG05.blockStart D idx t
```

### `DPTheory.HG05.parentBlockStart_le` (`theorem`, L2914)

```lean
theorem DPTheory.HG05.parentBlockStart_le :
∀ (D : ℕ) (idx : Fin D) (t : ℕ), DPTheory.HG05.parentBlockStart D idx t ≤ t
```

### `DPTheory.HG05.child_block_index_mem_of_parentBlock_contains` (`theorem`, L2918)

```lean
theorem DPTheory.HG05.child_block_index_mem_of_parentBlock_contains :
∀ {D T : ℕ},
  T ≤ 2 ^ (D - 1) →
    ∀ (idx : Fin D) {s t : ℕ},
      t < T →
        DPTheory.HG05.parentBlockStart D idx t ≤ s →
          s ≤ t →
            t / DPTheory.HG05.blockLen D idx = s / DPTheory.HG05.blockLen D idx ∨
              t / DPTheory.HG05.blockLen D idx = s / DPTheory.HG05.blockLen D idx + 1
```

### `DPTheory.HG05.levelOfSubstep_val` (`theorem`, L2978)

```lean
theorem DPTheory.HG05.levelOfSubstep_val :
∀ {D : ℕ} (hD : 1 ≤ D) {r : ℕ}, r < D → ↑(DPTheory.HG05.levelOfSubstep D hD r) = D - 1 - r
```

### `DPTheory.HG05.replayStateAfter_succ` (`theorem`, L3050)

```lean
theorem DPTheory.HG05.replayStateAfter_succ :
∀ {T H n D : ℕ} (hD : 1 ≤ D) (z : DPTheory.HG05.FixedStream n T) (v : DPTheory.HG05.HilbVec H)
  (η : ℝ) (k : ℕ) (hist : Fin (k + 1) → Option ℤ),
  DPTheory.HG05.replayStateAfter hD z v η (k + 1) hist =
    DPTheory.HG05.applyEmission v η (DPTheory.HG05.levelOfSubstep D hD (k % D)) (hist (Fin.last k))
      (DPTheory.HG05.stateBeforeStep hD z v η k (Fin.init hist))
```

### `DPTheory.HG05.normSq_advanceTimeState_le_one` (`theorem`, L3059)

```lean
theorem DPTheory.HG05.normSq_advanceTimeState_le_one :
∀ {T H n D : ℕ} (z : DPTheory.HG05.FixedStream n T) (t : Fin T)
  {st : DPTheory.HG05.LearnerState H n D},
  (∀ (idx : Fin D) (i : Fin n), DPTheory.HG05.normSq H (st.pred idx i) ≤ 1) →
    ∀ (idx : Fin D) (i : Fin n),
      DPTheory.HG05.normSq H ((DPTheory.HG05.advanceTimeState z t st).pred idx i) ≤ 1
```

### `DPTheory.HG05.normSq_applyEmission_le_one` (`theorem`, L3068)

```lean
theorem DPTheory.HG05.normSq_applyEmission_le_one :
∀ {H n D : ℕ} (v : DPTheory.HG05.HilbVec H) (η : ℝ) (idx₀ : Fin D) (o : Option ℤ)
  {st : DPTheory.HG05.LearnerState H n D},
  (∀ (idx : Fin D) (i : Fin n), DPTheory.HG05.normSq H (st.pred idx i) ≤ 1) →
    ∀ (idx : Fin D) (i : Fin n),
      DPTheory.HG05.normSq H ((DPTheory.HG05.applyEmission v η idx₀ o st).pred idx i) ≤ 1
```

### `DPTheory.HG05.replayStateAfter_normSq_le_one` (`theorem`, L3082)

```lean
theorem DPTheory.HG05.replayStateAfter_normSq_le_one :
∀ {T H n D : ℕ} (hD : 1 ≤ D) (z : DPTheory.HG05.FixedStream n T) (v : DPTheory.HG05.HilbVec H)
  (η : ℝ) (k : ℕ) (hist : Fin k → Option ℤ) (idx : Fin D) (i : Fin n),
  DPTheory.HG05.normSq H ((DPTheory.HG05.replayStateAfter hD z v η k hist).pred idx i) ≤ 1
```

### `DPTheory.HG05.stateBeforeStep_normSq_le_one` (`theorem`, L3101)

```lean
theorem DPTheory.HG05.stateBeforeStep_normSq_le_one :
∀ {T H n D : ℕ} (hD : 1 ≤ D) (z : DPTheory.HG05.FixedStream n T) (v : DPTheory.HG05.HilbVec H)
  (η : ℝ) (k : ℕ) (hist : Fin k → Option ℤ) (idx : Fin D) (i : Fin n),
  DPTheory.HG05.normSq H ((DPTheory.HG05.stateBeforeStep hD z v η k hist).pred idx i) ≤ 1
```

### `DPTheory.HG05.normSq_parentVec_le_one` (`theorem`, L3111)

```lean
theorem DPTheory.HG05.normSq_parentVec_le_one :
∀ {H n D : ℕ},
  1 ≤ H →
    ∀ {st : DPTheory.HG05.LearnerState H n D},
      (∀ (idx : Fin D) (i : Fin n), DPTheory.HG05.normSq H (st.pred idx i) ≤ 1) →
        ∀ (idx : Fin D) (i : Fin n), DPTheory.HG05.normSq H (DPTheory.HG05.parentVec st idx i) ≤ 1
```

### `DPTheory.HG05.replayStateAfter_counter_indep` (`theorem`, L3119)

```lean
theorem DPTheory.HG05.replayStateAfter_counter_indep :
∀ {T H n D : ℕ} (hD : 1 ≤ D) (z₁ z₂ : DPTheory.HG05.FixedStream n T) (v : DPTheory.HG05.HilbVec H)
  (η : ℝ) (k : ℕ) (hist : Fin k → Option ℤ),
  (DPTheory.HG05.replayStateAfter hD z₁ v η k hist).counter =
    (DPTheory.HG05.replayStateAfter hD z₂ v η k hist).counter
```

### `DPTheory.HG05.stateBeforeStep_counter_indep` (`theorem`, L3140)

```lean
theorem DPTheory.HG05.stateBeforeStep_counter_indep :
∀ {T H n D : ℕ} (hD : 1 ≤ D) (z₁ z₂ : DPTheory.HG05.FixedStream n T) (v : DPTheory.HG05.HilbVec H)
  (η : ℝ) (k : ℕ) (hist : Fin k → Option ℤ),
  (DPTheory.HG05.stateBeforeStep hD z₁ v η k hist).counter =
    (DPTheory.HG05.stateBeforeStep hD z₂ v η k hist).counter
```

### `DPTheory.HG05.replayStateAfter_counts` (`theorem`, L3172)

```lean
theorem DPTheory.HG05.replayStateAfter_counts :
∀ {T H n D : ℕ} (hD : 1 ≤ D) (z : DPTheory.HG05.FixedStream n T) (v : DPTheory.HG05.HilbVec H)
  (η : ℝ),
  ∀ k ≤ T * D,
    ∀ (hist : Fin k → Option ℤ) (i : Fin n),
      (DPTheory.HG05.replayStateAfter hD z v η k hist).counts i =
        DPTheory.HG05.fixedPrefixCount z (if k = 0 then 0 else (k - 1) / D + 1) i
```

### `DPTheory.HG05.stateBeforeStep_counts` (`theorem`, L3206)

```lean
theorem DPTheory.HG05.stateBeforeStep_counts :
∀ {T H n D : ℕ} (hD : 1 ≤ D) (z : DPTheory.HG05.FixedStream n T) (v : DPTheory.HG05.HilbVec H)
  (η : ℝ) {k : ℕ},
  k < T * D →
    ∀ (hist : Fin k → Option ℤ) (i : Fin n),
      (DPTheory.HG05.stateBeforeStep hD z v η k hist).counts i =
        DPTheory.HG05.fixedPrefixCount z (k / D + 1) i
```

### `DPTheory.HG05.replayStateAfter_slot_perm` (`theorem`, L3228)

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

### `DPTheory.HG05.levelDiscrepancy_slot_perm` (`theorem`, L3265)

```lean
theorem DPTheory.HG05.levelDiscrepancy_slot_perm :
∀ {T H n D : ℕ} (hD : 1 ≤ D) (z : DPTheory.HG05.FixedStream n T) (π : Equiv.Perm (Fin n))
  (v : DPTheory.HG05.HilbVec H) (η : ℝ) (k : ℕ) (hist : Fin k → Option ℤ) (idx : Fin D),
  DPTheory.HG05.levelDiscrepancy v
      (DPTheory.HG05.stateBeforeStep hD (fun t j => z t (π j)) v η k hist) idx =
    DPTheory.HG05.levelDiscrepancy v (DPTheory.HG05.stateBeforeStep hD z v η k hist) idx
```

### `DPTheory.HG05.replayStateAfter_slot_locality` (`theorem`, L3293)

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

### `DPTheory.HG05.stateBeforeStep_slot_locality` (`theorem`, L3345)

```lean
theorem DPTheory.HG05.stateBeforeStep_slot_locality :
∀ {T H n D : ℕ} (hD : 1 ≤ D) (z₁ z₂ : DPTheory.HG05.FixedStream n T) (v : DPTheory.HG05.HilbVec H)
  (η : ℝ) (idx : Fin D) (i : Fin n) {k : ℕ},
  k < T * D →
    ∀ (hist : Fin k → Option ℤ),
      (∀ (s : Fin T), DPTheory.HG05.blockStart D idx (k / D) ≤ ↑s → ↑s ≤ k / D → z₁ s i = z₂ s i) →
        (DPTheory.HG05.stateBeforeStep hD z₁ v η k hist).pred idx i =
          (DPTheory.HG05.stateBeforeStep hD z₂ v η k hist).pred idx i
```

### `DPTheory.HG05.levelDiscrepancy_eq_of_parentBlock_eq` (`theorem`, L3378)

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

### `DPTheory.HG05.abs_levelDiscrepancy_sub_le` (`theorem`, L3411)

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
              badSlots.card ≤ 2 →
                (∀ i ∉ badSlots, ∀ (s : Fin T), ↑s ≤ k / D → z₁ s i = z₂ s (π i)) →
                  |DPTheory.HG05.levelDiscrepancy v (DPTheory.HG05.stateBeforeStep hD z₁ v η k hist)
                          idx -
                        DPTheory.HG05.levelDiscrepancy v
                          (DPTheory.HG05.stateBeforeStep hD z₂ v η k hist) idx| ≤
                    8 * B
```

### `DPTheory.HG05.levelPotential_nonneg` (`theorem`, L3505)

```lean
theorem DPTheory.HG05.levelPotential_nonneg :
∀ {H n D : ℕ} (st : DPTheory.HG05.LearnerState H n D) (idx : Fin D),
  0 ≤ DPTheory.HG05.levelPotential st idx
```

### `DPTheory.HG05.isGoodEmission_of_noise_le` (`theorem`, L3515)

```lean
theorem DPTheory.HG05.isGoodEmission_of_noise_le :
∀ {d A h : ℝ} {z : ℤ},
  |↑z| ≤ h → DPTheory.HG05.isGoodEmission d A h (DPTheory.HG05.censorInt (A + h + 1) (⌊d⌋ + z))
```

### `DPTheory.HG05.goodEmission_some_progress` (`theorem`, L3539)

```lean
theorem DPTheory.HG05.goodEmission_some_progress :
∀ {d A h : ℝ} {y : ℤ},
  DPTheory.HG05.isGoodEmission d A h (some y) → (if 0 ≤ y then 1 else -1) * d ≥ A
```

### `DPTheory.HG05.abs_emissionVal_sub_le_of_good` (`theorem`, L3563)

```lean
theorem DPTheory.HG05.abs_emissionVal_sub_le_of_good :
∀ {d A h : ℝ},
  0 ≤ A →
    0 ≤ h →
      ∀ {o : Option ℤ},
        DPTheory.HG05.isGoodEmission d A h o → |DPTheory.HG05.emissionVal o - d| ≤ A + 2 * (h + 1)
```

### `DPTheory.HG05.learner_potential_invariant` (`theorem`, L3573)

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

### `DPTheory.HG05.learner_good_noise_accuracy` (`theorem`, L3796)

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

### `DPTheory.HG05.abs_clipReal_sub_le` (`theorem`, L4051)

```lean
theorem DPTheory.HG05.abs_clipReal_sub_le :
∀ {lo hi x y : ℝ}, lo ≤ y → y ≤ hi → |DPTheory.HG05.clipReal lo hi x - y| ≤ |x - y|
```

### `DPTheory.HG05.measurable_fixedDecodeOutput` (`theorem`, L4076)

```lean
theorem DPTheory.HG05.measurable_fixedDecodeOutput :
∀ (T n D : ℕ), Measurable (DPTheory.HG05.fixedDecodeOutput T n D)
```

### `DPTheory.HG05.fixedLearnerMech_isProbabilityMeasure` (`theorem`, L4086)

```lean
theorem DPTheory.HG05.fixedLearnerMech_isProbabilityMeasure :
∀ {T H n D : ℕ} (hD : 1 ≤ D) (v : DPTheory.HG05.HilbVec H) (η : ℝ) (M : ℕ) (α : ℝ) (hα : 0 < α)
  (τ : ℝ) (z : DPTheory.HG05.FixedStream n T),
  MeasureTheory.IsProbabilityMeasure (DPTheory.HG05.fixedLearnerMech hD v η M α hα τ z)
```

### `DPTheory.HG05.fixedLearnerMech_isOnline` (`theorem`, L4095)

```lean
theorem DPTheory.HG05.fixedLearnerMech_isOnline :
∀ {T H n D : ℕ} (hD : 1 ≤ D) (v : DPTheory.HG05.HilbVec H) (η : ℝ) (M : ℕ) (α : ℝ) (hα : 0 < α)
  (τ : ℝ), DPTheory.HG05.IsOnline (DPTheory.HG05.fixedLearnerMech hD v η M α hα τ)
```

### `DPTheory.HG05.learner_block_nonnull_cap` (`theorem`, L4132)

```lean
theorem DPTheory.HG05.learner_block_nonnull_cap :
∀ {T H n D : ℕ} (hD : 1 ≤ D) (v : DPTheory.HG05.HilbVec H) (η : ℝ) (M : ℕ) (α : ℝ) (hα : 0 < α)
  (τ : ℝ) (z : DPTheory.HG05.FixedStream n T) (ω : Fin (T * D) → Option ℤ),
  (DPTheory.HG05.fixedLearnerTranscriptPMF hD v η M α hα τ z) ω ≠ 0 →
    ∀ (idx : Fin D) (b : ℕ),
      {k |
            DPTheory.HG05.levelOfSubstep D hD (↑k % D) = idx ∧
              ↑k / D / DPTheory.HG05.blockLen D idx = b ∧ (ω k).isSome = true}.card ≤
        M
```

### `DPTheory.HG05.learner_marked_charge_le` (`theorem`, L4330)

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
        DPTheory.HG05.totalCharge mark (T * D) ω ≤ 2 * changedTimes.card * M * D
```

### `DPTheory.HG05.fixedLearnerTranscript_probApproxDP` (`theorem`, L4392)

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

### `DPTheory.HG05.censoredDiscLapPMF_bad_le` (`theorem`, L4463)

```lean
theorem DPTheory.HG05.censoredDiscLapPMF_bad_le :
∀ {α : ℝ} (hα : 0 < α) {d A h : ℝ},
  0 ≤ h →
    (DPTheory.HG05.censoredDiscLapPMF α hα (A + h + 1) ⌊d⌋).toMeasure
        {o | ¬DPTheory.HG05.isGoodEmission d A h o} ≤
      ENNReal.ofReal (Real.exp (-α * ↑⌊h⌋₊))
```

### `DPTheory.HG05.lightCountInt_zero` (`theorem`, L4495)

```lean
theorem DPTheory.HG05.lightCountInt_zero :
∀ {U : Type u_1} [inst : DecidableEq U] {T : ℕ} (w : ℕ) (mode : DPTheory.HG05.PresenceMode)
  (x : DPTheory.HG05.TurnstileStream U T), DPTheory.HG05.lightCountInt w mode x 0 = 0
```

### `DPTheory.HG05.lightCountInt_eq_sum_superset` (`theorem`, L4501)

```lean
theorem DPTheory.HG05.lightCountInt_eq_sum_superset :
∀ {U : Type u_1} [inst : DecidableEq U] {T : ℕ} (w : ℕ) (mode : DPTheory.HG05.PresenceMode)
  (x : DPTheory.HG05.TurnstileStream U T) (t : ℕ) {S : Finset U},
  DPTheory.HG05.activeUniverse x ⊆ S →
    DPTheory.HG05.lightCountInt w mode x t =
      ∑ u ∈ S,
        if DPTheory.HG05.prefixActivity x t u < w then
          DPTheory.HG05.presenceInt mode (DPTheory.HG05.prefixCount x t u)
        else 0
```

### `DPTheory.HG05.crossingTime_unique_for_item` (`theorem`, L4518)

```lean
theorem DPTheory.HG05.crossingTime_unique_for_item :
∀ {U : Type u_1} [inst : DecidableEq U] {T w : ℕ} {x : DPTheory.HG05.TurnstileStream U T} {u : U}
  {s₁ s₂ : Fin T},
  (x s₁).item? = some u →
    DPTheory.HG05.prefixActivity x (↑s₁ + 1) u = w →
      (x s₂).item? = some u → DPTheory.HG05.prefixActivity x (↑s₂ + 1) u = w → s₁ = s₂
```

### `DPTheory.HG05.exists_crossingTime_of_le_activity` (`theorem`, L4540)

```lean
theorem DPTheory.HG05.exists_crossingTime_of_le_activity :
∀ {U : Type u_1} [inst : DecidableEq U] {T w : ℕ},
  1 ≤ w →
    ∀ (x : DPTheory.HG05.TurnstileStream U T) {u : U} {t : ℕ},
      t ≤ T →
        w ≤ DPTheory.HG05.prefixActivity x t u →
          ∃ s, ↑s < t ∧ (x s).item? = some u ∧ DPTheory.HG05.prefixActivity x (↑s + 1) u = w
```

### `DPTheory.HG05.card_crossingTimes_le` (`theorem`, L4560)

```lean
theorem DPTheory.HG05.card_crossingTimes_le :
∀ {U : Type u_1} [inst : DecidableEq U] {T w : ℕ},
  1 ≤ w →
    ∀ (x : DPTheory.HG05.TurnstileStream U T),
      {s | DPTheory.HG05.isCrossingTime w x s = true}.card ≤ T / w
```

### `DPTheory.HG05.slotIndexOfTime_lt` (`theorem`, L4620)

```lean
theorem DPTheory.HG05.slotIndexOfTime_lt :
∀ {U : Type u_1} [inst : DecidableEq U] {T w : ℕ},
  1 ≤ w →
    ∀ (x : DPTheory.HG05.TurnstileStream U T) {s : Fin T},
      DPTheory.HG05.isCrossingTime w x s = true → DPTheory.HG05.slotIndexOfTime w x s < T / w
```

### `DPTheory.HG05.slotIndexOfTime_strictMono` (`theorem`, L4635)

```lean
theorem DPTheory.HG05.slotIndexOfTime_strictMono :
∀ {U : Type u_1} [inst : DecidableEq U] {T : ℕ} (w : ℕ) (x : DPTheory.HG05.TurnstileStream U T)
  {s₁ s₂ : Fin T},
  DPTheory.HG05.isCrossingTime w x s₁ = true →
    ↑s₁ < ↑s₂ → DPTheory.HG05.slotIndexOfTime w x s₁ < DPTheory.HG05.slotIndexOfTime w x s₂
```

### `DPTheory.HG05.itemSlot?_eq_some_of_crossing` (`theorem`, L4667)

```lean
theorem DPTheory.HG05.itemSlot?_eq_some_of_crossing :
∀ {U : Type u_1} [inst : DecidableEq U] {T w : ℕ} (hw : 1 ≤ w)
  (x : DPTheory.HG05.TurnstileStream U T) {u : U} {s : Fin T} (hu : (x s).item? = some u)
  (ha : DPTheory.HG05.prefixActivity x (↑s + 1) u = w),
  DPTheory.HG05.itemSlot? w hw x u = some ⟨DPTheory.HG05.slotIndexOfTime w x s, ⋯⟩
```

### `DPTheory.HG05.itemSlot?_eq_none_iff` (`theorem`, L4679)

```lean
theorem DPTheory.HG05.itemSlot?_eq_none_iff :
∀ {U : Type u_1} [inst : DecidableEq U] {T w : ℕ} (hw : 1 ≤ w)
  (x : DPTheory.HG05.TurnstileStream U T) (u : U),
  DPTheory.HG05.itemSlot? w hw x u = none ↔ DPTheory.HG05.prefixActivity x T u < w
```

### `DPTheory.HG05.itemSlot?_isSome_iff` (`theorem`, L4698)

```lean
theorem DPTheory.HG05.itemSlot?_isSome_iff :
∀ {U : Type u_1} [inst : DecidableEq U] {T w : ℕ} (hw : 1 ≤ w)
  (x : DPTheory.HG05.TurnstileStream U T) (u : U),
  (DPTheory.HG05.itemSlot? w hw x u).isSome = true ↔ w ≤ DPTheory.HG05.prefixActivity x T u
```

### `DPTheory.HG05.itemSlot?_injective` (`theorem`, L4712)

```lean
theorem DPTheory.HG05.itemSlot?_injective :
∀ {U : Type u_1} [inst : DecidableEq U] {T w : ℕ} (hw : 1 ≤ w)
  (x : DPTheory.HG05.TurnstileStream U T) {u₁ u₂ : U} {i : Fin (T / w)},
  DPTheory.HG05.itemSlot? w hw x u₁ = some i → DPTheory.HG05.itemSlot? w hw x u₂ = some i → u₁ = u₂
```

### `DPTheory.HG05.itemSlot?_causal` (`theorem`, L4742)

```lean
theorem DPTheory.HG05.itemSlot?_causal :
∀ {U : Type u_1} [inst : DecidableEq U] {T w : ℕ} (hw : 1 ≤ w)
  {x y : DPTheory.HG05.TurnstileStream U T} {t : Fin T},
  (∀ (r : Fin T), ↑r ≤ ↑t → x r = y r) →
    ∀ {u : U},
      w ≤ DPTheory.HG05.prefixActivity x (↑t + 1) u →
        DPTheory.HG05.itemSlot? w hw x u = DPTheory.HG05.itemSlot? w hw y u
```

### `DPTheory.HG05.sum_namedJump_eq` (`theorem`, L4792)

```lean
theorem DPTheory.HG05.sum_namedJump_eq :
∀ {U : Type u_1} [inst : DecidableEq U] {T w : ℕ},
  1 ≤ w →
    ∀ (x : DPTheory.HG05.TurnstileStream U T) (u : U),
      ∀ t ≤ T,
        (∑ s, if ↑s < t then DPTheory.HG05.namedJump w x u s else 0) =
          if w ≤ DPTheory.HG05.prefixActivity x t u then DPTheory.HG05.prefixCount x t u else 0
```

### `DPTheory.HG05.heavyStream_causal` (`theorem`, L4854)

```lean
theorem DPTheory.HG05.heavyStream_causal :
∀ {U : Type u_1} [inst : DecidableEq U] {T w : ℕ} (hw : 1 ≤ w)
  {x y : DPTheory.HG05.TurnstileStream U T} {t : Fin T},
  (∀ (r : Fin T), ↑r ≤ ↑t → x r = y r) →
    DPTheory.HG05.heavyStream w hw x t = DPTheory.HG05.heavyStream w hw y t
```

### `DPTheory.HG05.fixedPrefixCount_heavyStream_of_slot` (`theorem`, L4888)

```lean
theorem DPTheory.HG05.fixedPrefixCount_heavyStream_of_slot :
∀ {U : Type u_1} [inst : DecidableEq U] {T w : ℕ} (hw : 1 ≤ w)
  (x : DPTheory.HG05.TurnstileStream U T) {u : U} {i : Fin (T / w)},
  DPTheory.HG05.itemSlot? w hw x u = some i →
    ∀ {t : ℕ},
      t ≤ T →
        DPTheory.HG05.fixedPrefixCount (DPTheory.HG05.heavyStream w hw x) t i =
          if w ≤ DPTheory.HG05.prefixActivity x t u then DPTheory.HG05.prefixCount x t u else 0
```

### `DPTheory.HG05.fixedPrefixCount_heavyStream_unused` (`theorem`, L4910)

```lean
theorem DPTheory.HG05.fixedPrefixCount_heavyStream_unused :
∀ {U : Type u_1} [inst : DecidableEq U] {T w : ℕ} (hw : 1 ≤ w)
  (x : DPTheory.HG05.TurnstileStream U T) {i : Fin (T / w)},
  (∀ (u : U), DPTheory.HG05.itemSlot? w hw x u ≠ some i) →
    ∀ (t : ℕ), DPTheory.HG05.fixedPrefixCount (DPTheory.HG05.heavyStream w hw x) t i = 0
```

### `DPTheory.HG05.heavyStream_bounded` (`theorem`, L4922)

```lean
theorem DPTheory.HG05.heavyStream_bounded :
∀ {U : Type u_1} [inst : DecidableEq U] {T w : ℕ} (hw : 1 ≤ w)
  (x : DPTheory.HG05.TurnstileStream U T),
  DPTheory.HG05.FixedStreamBounded (DPTheory.HG05.heavyStream w hw x)
```

### `DPTheory.HG05.light_add_heavy_eq_distinctCount` (`theorem`, L4937)

```lean
theorem DPTheory.HG05.light_add_heavy_eq_distinctCount :
∀ {U : Type u_1} [inst : DecidableEq U] {T w : ℕ} (hw : 1 ≤ w) (mode : DPTheory.HG05.PresenceMode)
  (x : DPTheory.HG05.TurnstileStream U T) {t : ℕ},
  t ≤ T →
    ↑(DPTheory.HG05.lightCountInt w mode x t) +
        DPTheory.HG05.fixedDistinctCount mode (DPTheory.HG05.heavyStream w hw x) t =
      DPTheory.HG05.distinctCount mode x t
```

### `DPTheory.HG05.lightNodeVal_causal` (`theorem`, L5059)

```lean
theorem DPTheory.HG05.lightNodeVal_causal :
∀ {U : Type u_1} [inst : DecidableEq U] {T D : ℕ} (w : ℕ) (mode : DPTheory.HG05.PresenceMode)
  {x y : DPTheory.HG05.TurnstileStream U T} {t : Fin T},
  (∀ (r : Fin T), ↑r ≤ ↑t → x r = y r) →
    ∀ (k : Fin D), DPTheory.HG05.lightNodeVal w mode x t k = DPTheory.HG05.lightNodeVal w mode y t k
```

### `DPTheory.HG05.dyadicDecompAux_spec` (`theorem`, L5095)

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

### `DPTheory.HG05.lightPrefixNodes_length_le` (`theorem`, L5152)

```lean
theorem DPTheory.HG05.lightPrefixNodes_length_le :
∀ {T D : ℕ} (hD : 1 ≤ D) (hTD : T ≤ 2 ^ (D - 1)) (t : Fin T),
  (DPTheory.HG05.lightPrefixNodes hD hTD t).length ≤ D
```

### `DPTheory.HG05.lightPrefixNodes_mem_spec` (`theorem`, L5161)

```lean
theorem DPTheory.HG05.lightPrefixNodes_mem_spec :
∀ {T D : ℕ} (hD : 1 ≤ D) (hTD : T ≤ 2 ^ (D - 1)) (t : Fin T) {p : Fin T × Fin D},
  p ∈ DPTheory.HG05.lightPrefixNodes hD hTD t → ↑p.1 ≤ ↑t ∧ 2 ^ ↑p.2 ∣ ↑p.1 + 1
```

### `DPTheory.HG05.lightPrefixNodes_sum_eq` (`theorem`, L5175)

```lean
theorem DPTheory.HG05.lightPrefixNodes_sum_eq :
∀ {U : Type u_1} [inst : DecidableEq U] {T D : ℕ} (hD : 1 ≤ D) (hTD : T ≤ 2 ^ (D - 1)) (w : ℕ)
  (mode : DPTheory.HG05.PresenceMode) (x : DPTheory.HG05.TurnstileStream U T) (t : Fin T),
  (List.map (fun p => DPTheory.HG05.lightNodeVal w mode x p.1 p.2)
        (DPTheory.HG05.lightPrefixNodes hD hTD t)).sum =
    DPTheory.HG05.lightCountInt w mode x (↑t + 1)
```

### `DPTheory.HG05.abs_lightNodeVal_sub_le_four` (`theorem`, L5199)

```lean
theorem DPTheory.HG05.abs_lightNodeVal_sub_le_four :
∀ {U : Type u_1} [inst : DecidableEq U] {T D : ℕ} (w : ℕ) (mode : DPTheory.HG05.PresenceMode)
  {x y : DPTheory.HG05.TurnstileStream U T} {tStar : Fin T},
  (∀ (t : Fin T), t ≠ tStar → x t = y t) →
    ∀ (t : Fin T) (k : Fin D),
      |DPTheory.HG05.lightNodeVal w mode x t k - DPTheory.HG05.lightNodeVal w mode y t k| ≤ 4
```

### `DPTheory.HG05.card_diff_lightNodes_le` (`theorem`, L5276)

```lean
theorem DPTheory.HG05.card_diff_lightNodes_le :
∀ {U : Type u_1} [inst : DecidableEq U] {T D : ℕ} (w : ℕ) (mode : DPTheory.HG05.PresenceMode)
  {x y : DPTheory.HG05.TurnstileStream U T} {tStar : Fin T},
  (∀ (t : Fin T), t ≠ tStar → x t = y t) →
    {p |
          DPTheory.HG05.lightNodeVal w mode x p.1 p.2 ≠
            DPTheory.HG05.lightNodeVal w mode y p.1 p.2}.card ≤
      2 * (w + 1) * D
```

### `DPTheory.HG05.card_diff_namedJump_single_le_two` (`theorem`, L5501)

```lean
theorem DPTheory.HG05.card_diff_namedJump_single_le_two :
∀ {U : Type u_1} [inst : DecidableEq U] {T w : ℕ},
  1 ≤ w →
    ∀ {x y : DPTheory.HG05.TurnstileStream U T} {tStar : Fin T},
      (∀ (t : Fin T), t ≠ tStar → x t = y t) →
        ∀ (u : U), {s | DPTheory.HG05.namedJump w x u s ≠ DPTheory.HG05.namedJump w y u s}.card ≤ 2
```

### `DPTheory.HG05.exists_slot_perm_matching` (`theorem`, L5725)

```lean
theorem DPTheory.HG05.exists_slot_perm_matching :
∀ {U : Type u_1} [inst : DecidableEq U] {T w : ℕ} (hw : 1 ≤ w)
  {x y : DPTheory.HG05.TurnstileStream U T} {tStar : Fin T},
  (∀ (t : Fin T), t ≠ tStar → x t = y t) →
    ∃ π badSlots changedTimes,
      badSlots.card ≤ 2 ∧
        changedTimes.card ≤ 4 ∧
          (∀ i ∉ badSlots,
              ∀ (s : Fin T),
                DPTheory.HG05.heavyStream w hw x s i = DPTheory.HG05.heavyStream w hw y s (π i)) ∧
            ∀ s ∉ changedTimes,
              ∀ (i : Fin (T / w)),
                DPTheory.HG05.heavyStream w hw x s i = DPTheory.HG05.heavyStream w hw y s (π i)
```

### `DPTheory.HG05.half_lt_log_inv_delta` (`theorem`, L6313)

```lean
theorem DPTheory.HG05.half_lt_log_inv_delta :
∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 → 1 / 2 < Real.log (1 / δ)
```

### `DPTheory.HG05.one_le_calA` (`theorem`, L6320)

```lean
theorem DPTheory.HG05.one_le_calA :
∀ {ε δ : ℝ}, 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 / 2 → 1 ≤ DPTheory.HG05.calA ε δ
```

### `DPTheory.HG05.calLam_pos` (`theorem`, L6327)

```lean
theorem DPTheory.HG05.calLam_pos :
∀ {ε δ : ℝ} {K : ℕ}, 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 / 2 → 1 ≤ K → 0 < DPTheory.HG05.calLam ε δ K
```

### `DPTheory.HG05.calA_mul_calLam_le` (`theorem`, L6335)

```lean
theorem DPTheory.HG05.calA_mul_calLam_le :
∀ {ε δ : ℝ} {K : ℕ},
  0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 / 2 → DPTheory.HG05.calA ε δ * DPTheory.HG05.calLam ε δ K ≤ 1 / 16
```

### `DPTheory.HG05.cal_privacy_budget_le` (`theorem`, L6345)

```lean
theorem DPTheory.HG05.cal_privacy_budget_le :
∀ {ε δ : ℝ} {K : ℕ},
  0 < ε →
    ε ≤ 1 →
      0 < δ →
        δ ≤ 1 / 2 →
          1 ≤ K →
            64 * DPTheory.HG05.calA ε δ ^ 2 * DPTheory.HG05.calLam ε δ K ^ 2 * ↑K -
                DPTheory.HG05.calA ε δ * ε ≤
              Real.log δ
```

### `DPTheory.HG05.calL_pos` (`theorem`, L6373)

```lean
theorem DPTheory.HG05.calL_pos :
∀ {T : ℕ}, 1 ≤ T → ∀ {β : ℝ}, 0 < β → β < 1 → 0 < DPTheory.HG05.calL T β
```

### `DPTheory.HG05.one_le_arbW` (`theorem`, L6382)

```lean
theorem DPTheory.HG05.one_le_arbW :
∀ {T : ℕ}, 1 ≤ T → ∀ {ε : ℝ}, 0 < ε → 1 ≤ DPTheory.HG05.arbW T ε
```

### `DPTheory.HG05.arbW_le_T` (`theorem`, L6391)

```lean
theorem DPTheory.HG05.arbW_le_T :
∀ {T : ℕ}, 1 ≤ T → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → DPTheory.HG05.arbW T ε ≤ T
```

### `DPTheory.HG05.one_le_arbN` (`theorem`, L6401)

```lean
theorem DPTheory.HG05.one_le_arbN :
∀ {T : ℕ}, 1 ≤ T → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → 1 ≤ DPTheory.HG05.arbN T ε
```

### `DPTheory.HG05.one_le_fixedK` (`theorem`, L6406)

```lean
theorem DPTheory.HG05.one_le_fixedK :
∀ {T n : ℕ}, 1 ≤ n → ∀ (ε : ℝ), 1 ≤ DPTheory.HG05.fixedK T n ε
```

### `DPTheory.HG05.one_le_arbK` (`theorem`, L6412)

```lean
theorem DPTheory.HG05.one_le_arbK :
∀ {T : ℕ} (ε : ℝ), 1 ≤ DPTheory.HG05.arbK T ε
```

### `DPTheory.HG05.fixedUniverse_main_theorem` (`theorem`, L6419)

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

### `DPTheory.HG05.fixedErrorBound_rate` (`theorem`, L6564)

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

### `DPTheory.HG05.adaptivePMF_concat_prod` (`theorem`, L6741)

```lean
theorem DPTheory.HG05.adaptivePMF_concat_prod :
∀ (step₁ step₂ : (k : ℕ) → (Fin k → Option ℤ) → PMF (Option ℤ)) (m r : ℕ),
  DPTheory.HG05.adaptivePMF
      (fun k hist =>
        if hk : k < m then step₁ k hist else step₂ (k - m) (DPTheory.HG05.dropPrefix m k ⋯ hist))
      (m + r) =
    (DPTheory.HG05.adaptivePMF step₁ m).bind fun ωL =>
      PMF.map (DPTheory.HG05.concatFin ωL) (DPTheory.HG05.adaptivePMF step₂ r)
```

### `DPTheory.HG05.arbTranscriptPMF_learner_support` (`theorem`, L6821)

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

### `DPTheory.HG05.measurable_arbDecodeOutput` (`theorem`, L6864)

```lean
theorem DPTheory.HG05.measurable_arbDecodeOutput :
∀ {T D : ℕ} (hD : 1 ≤ D) (hTD : T ≤ 2 ^ (D - 1)), Measurable (DPTheory.HG05.arbDecodeOutput hD hTD)
```

### `DPTheory.HG05.arbMech_isProbabilityMeasure` (`theorem`, L6876)

```lean
theorem DPTheory.HG05.arbMech_isProbabilityMeasure :
∀ {U : Type u_1} [inst : DecidableEq U] {T H D : ℕ} (hD : 1 ≤ D) (hTD : T ≤ 2 ^ (D - 1)) (w : ℕ)
  (hw : 1 ≤ w) (mode : DPTheory.HG05.PresenceMode) (v : DPTheory.HG05.HilbVec H) (η : ℝ) (M : ℕ)
  (α0 : ℝ) (hα0 : 0 < α0) (α : ℝ) (hα : 0 < α) (τ : ℝ) (x : DPTheory.HG05.TurnstileStream U T),
  MeasureTheory.IsProbabilityMeasure (DPTheory.HG05.arbMech hD hTD w hw mode v η M α0 hα0 α hα τ x)
```

### `DPTheory.HG05.arbMech_isOnline` (`theorem`, L6887)

```lean
theorem DPTheory.HG05.arbMech_isOnline :
∀ {U : Type u_1} [inst : DecidableEq U] {T H D : ℕ} (hD : 1 ≤ D) (hTD : T ≤ 2 ^ (D - 1)) (w : ℕ)
  (hw : 1 ≤ w) (mode : DPTheory.HG05.PresenceMode) (v : DPTheory.HG05.HilbVec H) (η : ℝ) (M : ℕ)
  (α0 : ℝ) (hα0 : 0 < α0) (α : ℝ) (hα : 0 < α) (τ : ℝ),
  DPTheory.HG05.IsOnline (DPTheory.HG05.arbMech hD hTD w hw mode v η M α0 hα0 α hα τ)
```

### `DPTheory.HG05.arbTranscript_probApproxDP` (`theorem`, L6980)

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

### `DPTheory.HG05.arbitraryUniverse_quarterPower_theorem` (`theorem`, L7157)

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

### `DPTheory.HG05.arbErrorBound_quarterPower_rate` (`theorem`, L7496)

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

### `DPTheory.HG05.strictTurnstile_quarterPower_corollary` (`theorem`, L7727)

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

### `DPTheory.HG05.distinctCount_allNoOps` (`theorem`, L7987)

```lean
theorem DPTheory.HG05.distinctCount_allNoOps :
∀ (T : ℕ),
  DPTheory.HG05.distinctCount DPTheory.HG05.PresenceMode.threshold (DPTheory.HG05.allNoOps T) T = 0
```

### `DPTheory.HG05.distinctCount_allDistinctInserts` (`theorem`, L7991)

```lean
theorem DPTheory.HG05.distinctCount_allDistinctInserts :
∀ (T : ℕ),
  DPTheory.HG05.distinctCount DPTheory.HG05.PresenceMode.threshold
      (DPTheory.HG05.allDistinctInserts T) T =
    ↑T
```

### `DPTheory.HG05.no_common_final_law` (`theorem`, L8000)

```lean
theorem DPTheory.HG05.no_common_final_law :
∀ {T : ℕ} (t : Fin T) (μ : MeasureTheory.Measure (Fin T → ℝ))
  [MeasureTheory.IsProbabilityMeasure μ],
  ¬(ENNReal.ofReal (3 / 4) ≤ μ {y | |y t - 0| < ↑T / 2} ∧
      ENNReal.ofReal (3 / 4) ≤ μ {y | |y t - ↑T| < ↑T / 2})
```

### `DPTheory.HG05.no_input_independent_law` (`theorem`, L8018)

```lean
theorem DPTheory.HG05.no_input_independent_law :
∀ {T : ℕ},
  1 ≤ T →
    ∀ {r : ℝ},
      r < ↑T / 2 →
        ¬∃ μ,
            MeasureTheory.IsProbabilityMeasure μ ∧
              ∀ (x : DPTheory.HG05.TurnstileStream (Fin T) T),
                μ
                    {y |
                      ∃ t,
                        r <
                          |y t -
                              DPTheory.HG05.distinctCount DPTheory.HG05.PresenceMode.threshold x
                                (↑t + 1)|} ≤
                  ENNReal.ofReal (1 / 4)
```

### `DPTheory.HG05.Reconstruction.block_step` (`theorem`, L8102)

```lean
theorem DPTheory.HG05.Reconstruction.block_step :
∀ {U : Type} [inst : Fintype U] [inst_1 : DecidableEq U] [inst_2 : Nonempty U] {T : ℕ}
  (q : ℕ → U → Bool),
  (∀ (u : U), q 0 u = false) →
    ∀ (b : U → Bool) (n j : ℕ),
      j < Fintype.card U →
        ∀ (ht : Fintype.card U * n + j < T) (u : U),
          DPTheory.HG05.deltaEvent u
              (DPTheory.HG05.Reconstruction.blocks T q b ⟨Fintype.card U * n + j, ht⟩) =
            if ↑((Fintype.equivFin U) u) = j then
              DPTheory.HG05.Reconstruction.state q b (n + 1) u -
                DPTheory.HG05.Reconstruction.state q b n u
            else 0
```

### `DPTheory.HG05.Reconstruction.block_prefix` (`theorem`, L8118)

```lean
theorem DPTheory.HG05.Reconstruction.block_prefix :
∀ {U : Type} [inst : Fintype U] [inst_1 : DecidableEq U] [inst_2 : Nonempty U] {T : ℕ}
  (q : ℕ → U → Bool),
  (∀ (u : U), q 0 u = false) →
    ∀ (b : U → Bool) (n j : ℕ),
      j ≤ Fintype.card U →
        Fintype.card U * n + j ≤ T →
          ∀ (u : U),
            DPTheory.HG05.prefixCount (DPTheory.HG05.Reconstruction.blocks T q b)
                (Fintype.card U * n + j) u =
              DPTheory.HG05.Reconstruction.state q b
                (if ↑((Fintype.equivFin U) u) < j then n + 1 else n) u
```

### `DPTheory.HG05.Reconstruction.blocks_strict` (`theorem`, L8137)

```lean
theorem DPTheory.HG05.Reconstruction.blocks_strict :
∀ {U : Type} [inst : Fintype U] [inst_1 : DecidableEq U] [inst_2 : Nonempty U] {T : ℕ}
  (q : ℕ → U → Bool),
  (∀ (u : U), q 0 u = false) →
    ∀ (b : U → Bool), DPTheory.HG05.IsStrictTurnstile (DPTheory.HG05.Reconstruction.blocks T q b)
```

### `DPTheory.HG05.Reconstruction.read_block` (`theorem`, L8149)

```lean
theorem DPTheory.HG05.Reconstruction.read_block :
∀ {U : Type} [inst : Fintype U] [inst_1 : DecidableEq U] [inst_2 : Nonempty U] {T : ℕ}
  (q : ℕ → U → Bool),
  (∀ (u : U), q 0 u = false) →
    ∀ (b : U → Bool) (mode : DPTheory.HG05.PresenceMode) (n : ℕ),
      Fintype.card U * (n + 1) ≤ T →
        DPTheory.HG05.distinctCount mode (DPTheory.HG05.Reconstruction.blocks T q b)
            (Fintype.card U * (n + 1)) =
          ∑ u, if q n u = true then 1 else if b u = true then 0 else 1
```

### `DPTheory.HG05.Reconstruction.block_chain` (`theorem`, L8162)

```lean
theorem DPTheory.HG05.Reconstruction.block_chain :
∀ {U : Type} [inst : Fintype U] [DecidableEq U] [inst_2 : Nonempty U] {T : ℕ} (q : ℕ → U → Bool),
  Fintype.card U ≤ T →
    ∀ (s : Finset U) (b c : U → Bool),
      (∀ u ∉ s, b u = c u) →
        DPTheory.AdjChain DPTheory.HG05.EventAddRemoveAdj s.card
          (DPTheory.HG05.Reconstruction.blocks T q b) (DPTheory.HG05.Reconstruction.blocks T q c)
```

### `DPTheory.HG05.Reconstruction.size` (`theorem`, L8202)

```lean
theorem DPTheory.HG05.Reconstruction.size :
∀ (d : ℕ), Fintype.card (DPTheory.HG05.Reconstruction.Index d) = 2 ^ d
```

### `DPTheory.HG05.Reconstruction.signs` (`theorem`, L8208)

```lean
theorem DPTheory.HG05.Reconstruction.signs :
∀ {d : ℕ} (r i : DPTheory.HG05.Reconstruction.Index d),
  DPTheory.HG05.Reconstruction.W r i = 1 ∨ DPTheory.HG05.Reconstruction.W r i = -1
```

### `DPTheory.HG05.Reconstruction.orthogonal` (`theorem`, L8214)

```lean
theorem DPTheory.HG05.Reconstruction.orthogonal :
∀ {d : ℕ} (i j : DPTheory.HG05.Reconstruction.Index d),
  ∑ r, DPTheory.HG05.Reconstruction.W r i * DPTheory.HG05.Reconstruction.W r j =
    if i = j then ↑(Fintype.card (DPTheory.HG05.Reconstruction.Index d)) else 0
```

### `DPTheory.HG05.Reconstruction.inverse` (`theorem`, L8231)

```lean
theorem DPTheory.HG05.Reconstruction.inverse :
∀ {d : ℕ} (v : DPTheory.HG05.Reconstruction.Index d → ℝ) (i : DPTheory.HG05.Reconstruction.Index d),
  DPTheory.HG05.Reconstruction.transform (DPTheory.HG05.Reconstruction.transform v) i =
    ↑(Fintype.card (DPTheory.HG05.Reconstruction.Index d)) * v i
```

### `DPTheory.HG05.Reconstruction.energy` (`theorem`, L8241)

```lean
theorem DPTheory.HG05.Reconstruction.energy :
∀ {d : ℕ} (v : DPTheory.HG05.Reconstruction.Index d → ℝ),
  ∑ i, DPTheory.HG05.Reconstruction.transform v i ^ 2 =
    ↑(Fintype.card (DPTheory.HG05.Reconstruction.Index d)) * ∑ i, v i ^ 2
```

### `DPTheory.HG05.Reconstruction.mask_zero` (`theorem`, L8264)

```lean
theorem DPTheory.HG05.Reconstruction.mask_zero :
∀ {k d : ℕ} (u : DPTheory.HG05.Reconstruction.Items d k),
  DPTheory.HG05.Reconstruction.mask 0 u = false
```

### `DPTheory.HG05.Reconstruction.mask_query` (`theorem`, L8268)

```lean
theorem DPTheory.HG05.Reconstruction.mask_query :
∀ {k d : ℕ} (r : DPTheory.HG05.Reconstruction.Index d) (z : Bool)
  (u : DPTheory.HG05.Reconstruction.Items d k),
  DPTheory.HG05.Reconstruction.mask (DPTheory.HG05.Reconstruction.query r z) u =
    decide (DPTheory.HG05.Reconstruction.W r u.1 = if z = true then 1 else -1)
```

### `DPTheory.HG05.Reconstruction.row` (`theorem`, L8281)

```lean
theorem DPTheory.HG05.Reconstruction.row :
∀ {T k d : ℕ} [inst : NeZero k] (mode : DPTheory.HG05.PresenceMode)
  (b : DPTheory.HG05.Reconstruction.Bits d) (r : DPTheory.HG05.Reconstruction.Index d),
  (∀ (z : Bool),
      Fintype.card (DPTheory.HG05.Reconstruction.Items d k) *
          (DPTheory.HG05.Reconstruction.query r z + 1) ≤
        T) →
    DPTheory.HG05.distinctCount mode (DPTheory.HG05.Reconstruction.code T k b)
          (Fintype.card (DPTheory.HG05.Reconstruction.Items d k) *
            (DPTheory.HG05.Reconstruction.query r true + 1)) -
        DPTheory.HG05.distinctCount mode (DPTheory.HG05.Reconstruction.code T k b)
          (Fintype.card (DPTheory.HG05.Reconstruction.Items d k) *
            (DPTheory.HG05.Reconstruction.query r false + 1)) =
      ↑k *
        DPTheory.HG05.Reconstruction.transform (fun i => DPTheory.HG05.Reconstruction.bit (b i)) r
```

### `DPTheory.HG05.Reconstruction.good_meas` (`theorem`, L8298)

```lean
theorem DPTheory.HG05.Reconstruction.good_meas :
∀ {T : ℕ} {U : Type u_1} [inst : DecidableEq U] (mode : DPTheory.HG05.PresenceMode) (α : ℝ)
  (x : DPTheory.HG05.TurnstileStream U T),
  MeasurableSet (DPTheory.HG05.Reconstruction.Good mode α x)
```

### `DPTheory.HG05.Reconstruction.recover` (`theorem`, L8309)

```lean
theorem DPTheory.HG05.Reconstruction.recover :
∀ {k d : ℕ} [NeZero k] (v : DPTheory.HG05.Reconstruction.Index d → ℝ)
  (b : DPTheory.HG05.Reconstruction.Bits d),
  (∀ (r : DPTheory.HG05.Reconstruction.Index d),
      |v r -
            ↑k *
              DPTheory.HG05.Reconstruction.transform
                (fun i => DPTheory.HG05.Reconstruction.bit (b i)) r| ≤
        ↑k * √↑(Fintype.card (DPTheory.HG05.Reconstruction.Index d)) / 8) →
    ∑ i, DPTheory.HG05.Reconstruction.miss (DPTheory.HG05.Reconstruction.guess k v i) (b i) ≤
      ↑(Fintype.card (DPTheory.HG05.Reconstruction.Index d)) / 16
```

### `DPTheory.HG05.Reconstruction.twice` (`theorem`, L8351)

```lean
theorem DPTheory.HG05.Reconstruction.twice :
∀ {d : ℕ} (i : DPTheory.HG05.Reconstruction.Index d) (b : DPTheory.HG05.Reconstruction.Bits d),
  DPTheory.HG05.Reconstruction.toggle i (DPTheory.HG05.Reconstruction.toggle i b) = b
```

### `DPTheory.HG05.Reconstruction.neighbors` (`theorem`, L8355)

```lean
theorem DPTheory.HG05.Reconstruction.neighbors :
∀ {T k d : ℕ} [inst : NeZero k],
  Fintype.card (DPTheory.HG05.Reconstruction.Items d k) ≤ T →
    ∀ (b : DPTheory.HG05.Reconstruction.Bits d) (i : DPTheory.HG05.Reconstruction.Index d),
      DPTheory.AdjChain DPTheory.HG05.EventAddRemoveAdj k (DPTheory.HG05.Reconstruction.code T k b)
        (DPTheory.HG05.Reconstruction.code T k (DPTheory.HG05.Reconstruction.toggle i b))
```

### `DPTheory.HG05.Reconstruction.group_bound` (`theorem`, L8368)

```lean
theorem DPTheory.HG05.Reconstruction.group_bound :
∀ {U : Type} {T k : ℕ} {M : DPTheory.HG05.TurnstileStream U T → MeasureTheory.Measure (Fin T → ℝ)}
  {ε δ : ℝ},
  DPTheory.ProbApproxDP M DPTheory.HG05.EventAddRemoveAdj ε δ →
    ↑k * ε ≤ 1 →
      δ ≤ ε / 100 →
        ∀ {x y : DPTheory.HG05.TurnstileStream U T},
          DPTheory.AdjChain DPTheory.HG05.EventAddRemoveAdj k x y →
            ∀ {E : Set (Fin T → ℝ)}, MeasurableSet E → (M x).real E ≤ 3 * (M y).real E + 3 / 100
```

### `DPTheory.HG05.Reconstruction.cube` (`theorem`, L8389)

```lean
theorem DPTheory.HG05.Reconstruction.cube :
∀ {T d : ℕ} (μ : DPTheory.HG05.Reconstruction.Bits d → MeasureTheory.Measure (Fin T → ℝ)),
  (∀ (b : DPTheory.HG05.Reconstruction.Bits d), MeasureTheory.IsProbabilityMeasure (μ b)) →
    ∀ (G : DPTheory.HG05.Reconstruction.Bits d → Set (Fin T → ℝ)),
      (∀ (b : DPTheory.HG05.Reconstruction.Bits d), MeasurableSet (G b)) →
        ∀ (a : (Fin T → ℝ) → DPTheory.HG05.Reconstruction.Bits d),
          (∀ (i : DPTheory.HG05.Reconstruction.Index d) (z : Bool), MeasurableSet {y | a y i = z}) →
            16 ≤ Fintype.card (DPTheory.HG05.Reconstruction.Index d) →
              (∀ (b : DPTheory.HG05.Reconstruction.Bits d), 2 / 3 ≤ (μ b).real (G b)) →
                (∀ (b : DPTheory.HG05.Reconstruction.Bits d),
                    ∀ y ∈ G b,
                      ∑ i, DPTheory.HG05.Reconstruction.miss (a y i) (b i) ≤
                        ↑(Fintype.card (DPTheory.HG05.Reconstruction.Index d)) / 16) →
                  (∀ (b : DPTheory.HG05.Reconstruction.Bits d)
                      (i : DPTheory.HG05.Reconstruction.Index d) (E : Set (Fin T → ℝ)),
                      MeasurableSet E →
                        (μ b).real E ≤
                          3 * (μ (DPTheory.HG05.Reconstruction.toggle i b)).real E + 3 / 100) →
                    False
```

### `DPTheory.HG05.Reconstruction.hadamard_lower` (`theorem`, L8464)

```lean
theorem DPTheory.HG05.Reconstruction.hadamard_lower :
∀ {T k d : ℕ} [NeZero k] {ε δ α : ℝ} (mode : DPTheory.HG05.PresenceMode),
  16 ≤ Fintype.card (DPTheory.HG05.Reconstruction.Index d) →
    5 * k * Fintype.card (DPTheory.HG05.Reconstruction.Index d) ^ 2 ≤ T →
      ↑k * ε ≤ 1 →
        δ ≤ ε / 100 →
          ∀
            (M :
              DPTheory.HG05.TurnstileStream (DPTheory.HG05.Reconstruction.Items d k) T →
                MeasureTheory.Measure (Fin T → ℝ)),
            DPTheory.ProbApproxDP M DPTheory.HG05.EventAddRemoveAdj ε δ ∨
                DPTheory.ProbApproxDP M DPTheory.HG05.EventReplaceAdj ε δ →
              (∀ (x : DPTheory.HG05.TurnstileStream (DPTheory.HG05.Reconstruction.Items d k) T),
                  DPTheory.HG05.IsStrictTurnstile x →
                    2 / 3 ≤ (M x).real (DPTheory.HG05.Reconstruction.Good mode α x)) →
                ↑k * √↑(Fintype.card (DPTheory.HG05.Reconstruction.Index d)) / 16 < α
```

### `DPTheory.HG05.Reconstruction.rename_adj` (`theorem`, L8520)

```lean
theorem DPTheory.HG05.Reconstruction.rename_adj :
∀ {U : Type} {T : ℕ} {V : Type u_1} (e : U ↪ V) {x y : DPTheory.HG05.TurnstileStream U T},
  DPTheory.HG05.EventAddRemoveAdj x y →
    DPTheory.HG05.EventAddRemoveAdj (DPTheory.HG05.Reconstruction.renameStream e x)
      (DPTheory.HG05.Reconstruction.renameStream e y)
```

### `DPTheory.HG05.Reconstruction.rename_count` (`theorem`, L8528)

```lean
theorem DPTheory.HG05.Reconstruction.rename_count :
∀ {U : Type} [inst : DecidableEq U] {T : ℕ} {V : Type u_1} [inst_1 : DecidableEq V] (e : U ↪ V)
  (x : DPTheory.HG05.TurnstileStream U T) (t : ℕ) (u : U),
  DPTheory.HG05.prefixCount (DPTheory.HG05.Reconstruction.renameStream e x) t (e u) =
    DPTheory.HG05.prefixCount x t u
```

### `DPTheory.HG05.Reconstruction.rename_support` (`theorem`, L8535)

```lean
theorem DPTheory.HG05.Reconstruction.rename_support :
∀ {U : Type} [inst : Fintype U] {T : ℕ} {V : Type u_1} [inst_1 : DecidableEq V] (e : U ↪ V)
  (x : DPTheory.HG05.TurnstileStream U T),
  DPTheory.HG05.activeUniverse (DPTheory.HG05.Reconstruction.renameStream e x) ⊆
    Finset.map e Finset.univ
```

### `DPTheory.HG05.Reconstruction.restrict_dp` (`theorem`, L8543)

```lean
theorem DPTheory.HG05.Reconstruction.restrict_dp :
∀ {U : Type} {T : ℕ} {V : Type u_1} [inst : DecidableEq V] (e : U ↪ V) {ε δ : ℝ}
  {M : DPTheory.HG05.TurnstileStream V T → MeasureTheory.Measure (Fin T → ℝ)},
  DPTheory.ProbApproxDP M DPTheory.HG05.EventAddRemoveAdj ε δ ∨
      DPTheory.ProbApproxDP M DPTheory.HG05.EventReplaceAdj ε δ →
    DPTheory.ProbApproxDP (M ∘ DPTheory.HG05.Reconstruction.renameStream e)
      DPTheory.HG05.EventAddRemoveAdj ε δ
```

### `DPTheory.HG05.Reconstruction.restrict_acc` (`theorem`, L8552)

```lean
theorem DPTheory.HG05.Reconstruction.restrict_acc :
∀ {U : Type} [Fintype U] [inst : DecidableEq U] {T : ℕ} {V : Type u_1} [inst_1 : DecidableEq V]
  (e : U ↪ V) {α p : ℝ} {mode : DPTheory.HG05.PresenceMode}
  {M : DPTheory.HG05.TurnstileStream V T → MeasureTheory.Measure (Fin T → ℝ)},
  (∀ (x : DPTheory.HG05.TurnstileStream V T),
      DPTheory.HG05.IsStrictTurnstile x →
        p ≤ (M x).real (DPTheory.HG05.Reconstruction.Good mode α x)) →
    ∀ (x : DPTheory.HG05.TurnstileStream U T),
      DPTheory.HG05.IsStrictTurnstile x →
        p ≤
          ((M ∘ DPTheory.HG05.Reconstruction.renameStream e) x).real
            (DPTheory.HG05.Reconstruction.Good mode α x)
```

### `DPTheory.HG05.Reconstruction.copies_bounds` (`theorem`, L8575)

```lean
theorem DPTheory.HG05.Reconstruction.copies_bounds :
∀ {ε : ℝ},
  0 < ε →
    ε ≤ 1 →
      1 ≤ DPTheory.HG05.Reconstruction.copies ε ∧
        ↑(DPTheory.HG05.Reconstruction.copies ε) * ε ≤ 1 ∧
          1 ≤ 2 * ↑(DPTheory.HG05.Reconstruction.copies ε) * ε
```

### `DPTheory.HG05.Reconstruction.dimensions` (`theorem`, L8582)

```lean
theorem DPTheory.HG05.Reconstruction.dimensions :
∀ {T : ℕ} {ε : ℝ},
  0 < ε →
    ε ≤ 1 →
      1280 ≤ ↑T * ε →
        16 ≤
            Fintype.card
              (DPTheory.HG05.Reconstruction.Index (DPTheory.HG05.Reconstruction.depth T ε)) ∧
          5 * DPTheory.HG05.Reconstruction.copies ε *
                Fintype.card
                    (DPTheory.HG05.Reconstruction.Index (DPTheory.HG05.Reconstruction.depth T ε)) ^
                  2 ≤
              T ∧
            T <
              20 * DPTheory.HG05.Reconstruction.copies ε *
                Fintype.card
                    (DPTheory.HG05.Reconstruction.Index (DPTheory.HG05.Reconstruction.depth T ε)) ^
                  2
```

### `DPTheory.HG05.Reconstruction.fourth_root_bound` (`theorem`, L8608)

```lean
theorem DPTheory.HG05.Reconstruction.fourth_root_bound :
∀ {T : ℕ} {ε : ℝ},
  0 < ε →
    ∀ {m n : ℕ},
      1 ≤ 2 * ↑n * ε → T < 20 * n * m ^ 2 → ↑T ^ (1 / 4) / ε ^ (3 / 4) / 64 ≤ ↑n * √↑m / 16
```

### `DPTheory.HG05.Reconstruction.event_quarter_lower` (`theorem`, L8625)

```lean
theorem DPTheory.HG05.Reconstruction.event_quarter_lower :
∀ {T : ℕ} {V : Type u_1} [inst : DecidableEq V] {ε δ α : ℝ},
  0 < ε →
    ε ≤ 1 →
      δ ≤ ε / 100 →
        1280 ≤ ↑T * ε →
          ∀ (mode : DPTheory.HG05.PresenceMode)
            (names :
              DPTheory.HG05.Reconstruction.Items (DPTheory.HG05.Reconstruction.depth T ε)
                  (DPTheory.HG05.Reconstruction.copies ε) ↪
                V)
            (M : DPTheory.HG05.TurnstileStream V T → MeasureTheory.Measure (Fin T → ℝ)),
            DPTheory.ProbApproxDP M DPTheory.HG05.EventAddRemoveAdj ε δ ∨
                DPTheory.ProbApproxDP M DPTheory.HG05.EventReplaceAdj ε δ →
              (∀ (x : DPTheory.HG05.TurnstileStream V T),
                  DPTheory.HG05.IsStrictTurnstile x →
                    2 / 3 ≤ (M x).real (DPTheory.HG05.Reconstruction.Good mode α x)) →
                ↑(DPTheory.HG05.Reconstruction.copies ε) *
                        √↑(Fintype.card
                              (DPTheory.HG05.Reconstruction.Index
                                (DPTheory.HG05.Reconstruction.depth T ε))) /
                      16 <
                    α ∧
                  ↑T ^ (1 / 4) / ε ^ (3 / 4) / 64 < α
```

### `DPTheory.HG05.Reconstruction.event_linear_lower` (`theorem`, L8641)

```lean
theorem DPTheory.HG05.Reconstruction.event_linear_lower :
∀ {T : ℕ} {V : Type u_1} [inst : DecidableEq V] {ε δ α : ℝ},
  0 < ε →
    ε ≤ 1 →
      δ ≤ ε / 100 →
        ↑T * ε < 1280 →
          1 ≤ T →
            ∀ (mode : DPTheory.HG05.PresenceMode)
              (names : Fin (min (DPTheory.HG05.Reconstruction.copies ε) T) ↪ V)
              (M : DPTheory.HG05.TurnstileStream V T → MeasureTheory.Measure (Fin T → ℝ)),
              DPTheory.ProbApproxDP M DPTheory.HG05.EventAddRemoveAdj ε δ ∨
                  DPTheory.ProbApproxDP M DPTheory.HG05.EventReplaceAdj ε δ →
                (∀ (x : DPTheory.HG05.TurnstileStream V T),
                    DPTheory.HG05.IsStrictTurnstile x →
                      9 / 10 ≤ (M x).real (DPTheory.HG05.Reconstruction.Good mode α x)) →
                  ↑T / 5120 ≤ α
```

### `DPTheory.HG05.Reconstruction.enough_names` (`theorem`, L8697)

```lean
theorem DPTheory.HG05.Reconstruction.enough_names :
∀ {T : ℕ} {V : Type u_1} {ε : ℝ},
  0 < ε →
    ε ≤ 1 →
      1280 ≤ ↑T * ε →
        ∀ (names : Fin T ↪ V),
          Nonempty
            (DPTheory.HG05.Reconstruction.Items (DPTheory.HG05.Reconstruction.depth T ε)
                (DPTheory.HG05.Reconstruction.copies ε) ↪
              V)
```

### `DPTheory.HG05.Reconstruction.event_min_lower` (`theorem`, L8708)

```lean
theorem DPTheory.HG05.Reconstruction.event_min_lower :
∀ {T : ℕ} {V : Type u_1} [inst : DecidableEq V] {ε δ α : ℝ},
  0 < ε →
    ε ≤ 1 →
      δ ≤ ε / 100 →
        1 ≤ T →
          ∀ (mode : DPTheory.HG05.PresenceMode) (names : Fin T ↪ V)
            (M : DPTheory.HG05.TurnstileStream V T → MeasureTheory.Measure (Fin T → ℝ)),
            DPTheory.ProbApproxDP M DPTheory.HG05.EventAddRemoveAdj ε δ ∨
                DPTheory.ProbApproxDP M DPTheory.HG05.EventReplaceAdj ε δ →
              (∀ (x : DPTheory.HG05.TurnstileStream V T),
                  DPTheory.HG05.IsStrictTurnstile x →
                    9 / 10 ≤ (M x).real (DPTheory.HG05.Reconstruction.Good mode α x)) →
                min (↑T / 5120) (↑T ^ (1 / 4) / ε ^ (3 / 4) / 64) ≤ α
```

### `DPTheory.HG05.Reconstruction.success` (`theorem`, L8722)

```lean
theorem DPTheory.HG05.Reconstruction.success :
∀ {T : ℕ} {V : Type u_1} [inst : DecidableEq V] {μ : MeasureTheory.Measure (Fin T → ℝ)}
  [MeasureTheory.IsProbabilityMeasure μ] {β α : ℝ},
  0 ≤ β →
    ∀ {mode : DPTheory.HG05.PresenceMode} {x : DPTheory.HG05.TurnstileStream V T},
      μ {y | ∃ t, α < |y t - DPTheory.HG05.distinctCount mode x (↑t + 1)|} ≤ ENNReal.ofReal β →
        1 - β ≤ μ.real (DPTheory.HG05.Reconstruction.Good mode α x)
```

### `DPTheory.HG05.Reconstruction.turnstile_two_sided` (`theorem`, L8735)

```lean
theorem DPTheory.HG05.Reconstruction.turnstile_two_sided :
∀ {T : ℕ} {V : Type u_1} [inst : DecidableEq V] {ε δ : ℝ},
  0 < ε →
    ε ≤ 1 →
      0 < δ →
        δ ≤ ε / 100 →
          1 ≤ T →
            ∀ (mode : DPTheory.HG05.PresenceMode) (names : Fin T ↪ V),
              (∃ M,
                  DPTheory.HG05.IsOnline M ∧
                    DPTheory.ProbApproxDP M DPTheory.HG05.EventReplaceAdj ε δ ∧
                      DPTheory.ProbApproxDP M DPTheory.HG05.EventAddRemoveAdj ε δ ∧
                        ∀ (x : DPTheory.HG05.TurnstileStream V T),
                          9 / 10 ≤
                            (M x).real
                              (DPTheory.HG05.Reconstruction.Good mode
                                (DPTheory.HG05.arbErrorBound T ε δ (1 / 10)) x)) ∧
                DPTheory.HG05.arbErrorBound T ε δ (1 / 10) ≤
                    min (↑T)
                      (4000 * ↑(DPTheory.HG05.treeDepth T) * √↑(DPTheory.HG05.treeDepth T) *
                              ↑(DPTheory.HG05.embedB T) *
                            (DPTheory.HG05.calL T (1 / 10) + 1) *
                          Real.log (1 / δ) *
                        (↑T ^ (1 / 4) / ε ^ (3 / 4))) ∧
                  ∀ (M : DPTheory.HG05.TurnstileStream V T → MeasureTheory.Measure (Fin T → ℝ))
                    (α : ℝ),
                    DPTheory.HG05.IsOnline M →
                      DPTheory.ProbApproxDP M DPTheory.HG05.EventAddRemoveAdj ε δ ∨
                          DPTheory.ProbApproxDP M DPTheory.HG05.EventReplaceAdj ε δ →
                        (∀ (x : DPTheory.HG05.TurnstileStream V T),
                            DPTheory.HG05.IsStrictTurnstile x →
                              9 / 10 ≤ (M x).real (DPTheory.HG05.Reconstruction.Good mode α x)) →
                          min (↑T / 5120) (↑T ^ (1 / 4) / ε ^ (3 / 4) / 64) ≤ α
```

## 3. Compiled Non-Vacuity Witnesses (6)

### `DPTheory.HG05.embedVec_nonvacuity_witness` (`theorem`, L7874)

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

### `DPTheory.HG05.projBall_needed_witness` (`theorem`, L7896)

```lean
theorem DPTheory.HG05.projBall_needed_witness :
have x := DPTheory.HG05.embedVec 1 0;
have y := x + x;
DPTheory.HG05.normSq 1 x = 1 ∧
  1 < DPTheory.HG05.normSq 1 y ∧ DPTheory.HG05.normSq 1 (DPTheory.HG05.projBall 1 y) ≤ 1
```

### `DPTheory.HG05.nonvacuity_arbitraryUniverse_witness` (`theorem`, L7914)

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

### `DPTheory.HG05.arbErrorBound_lt_half_witness` (`theorem`, L7938)

```lean
theorem DPTheory.HG05.arbErrorBound_lt_half_witness :
have T := 2 ^ 100;
DPTheory.HG05.arbErrorBound T 1 (↑T ^ (-2)) (1 / 4) < ↑T / 2
```

### `DPTheory.HG05.witness_hg05_sublinear_nontrivial` (`theorem`, L8047)

```lean
theorem DPTheory.HG05.witness_hg05_sublinear_nontrivial :
have T := 2 ^ 100;
have δ := ↑T ^ (-2);
have r := DPTheory.HG05.arbErrorBound T 1 δ (1 / 4);
r < ↑T / 2 ∧
  (∃ M,
      DPTheory.HG05.IsOnline M ∧
        DPTheory.ProbApproxDP M DPTheory.HG05.EventReplaceAdj 1 δ ∧
          DPTheory.ProbApproxDP M DPTheory.HG05.EventAddRemoveAdj 1 δ ∧
            ∀ (x : DPTheory.HG05.TurnstileStream (Fin T) T),
              (M x)
                  {y |
                    ∃ t,
                      r <
                        |y t -
                            DPTheory.HG05.distinctCount DPTheory.HG05.PresenceMode.threshold x
                              (↑t + 1)|} ≤
                ENNReal.ofReal (1 / 4)) ∧
    ¬∃ μ,
        MeasureTheory.IsProbabilityMeasure μ ∧
          ∀ (x : DPTheory.HG05.TurnstileStream (Fin T) T),
            μ
                {y |
                  ∃ t,
                    r <
                      |y t -
                          DPTheory.HG05.distinctCount DPTheory.HG05.PresenceMode.threshold x
                            (↑t + 1)|} ≤
              ENNReal.ofReal (1 / 4)
```

### `DPTheory.HG05.Reconstruction.event_lower_witness` (`theorem`, L8758)

```lean
theorem DPTheory.HG05.Reconstruction.event_lower_witness :
let T := 2 ^ 100;
have δ := ↑T ^ (-2);
have r := DPTheory.HG05.arbErrorBound T 1 δ (1 / 4);
r < ↑T / 2 ∧
  (∃ M,
      DPTheory.HG05.IsOnline M ∧
        DPTheory.ProbApproxDP M DPTheory.HG05.EventReplaceAdj 1 δ ∧
          DPTheory.ProbApproxDP M DPTheory.HG05.EventAddRemoveAdj 1 δ ∧
            ∀ (x : DPTheory.HG05.TurnstileStream (Fin T) T),
              3 / 4 ≤
                (M x).real
                  (DPTheory.HG05.Reconstruction.Good DPTheory.HG05.PresenceMode.threshold r x)) ∧
    ∀ (M : DPTheory.HG05.TurnstileStream (Fin T) T → MeasureTheory.Measure (Fin T → ℝ)) (α : ℝ),
      DPTheory.ProbApproxDP M DPTheory.HG05.EventAddRemoveAdj 1 δ ∨
          DPTheory.ProbApproxDP M DPTheory.HG05.EventReplaceAdj 1 δ →
        (∀ (x : DPTheory.HG05.TurnstileStream (Fin T) T),
            DPTheory.HG05.IsStrictTurnstile x →
              2 / 3 ≤
                (M x).real
                  (DPTheory.HG05.Reconstruction.Good DPTheory.HG05.PresenceMode.threshold α x)) →
          524288 < α
```

## 4. Negative-Control / Anti-Gaming Theorems (3)

### `DPTheory.HG05.zero_measure_not_probApproxDP` (`theorem`, L7776)

```lean
theorem DPTheory.HG05.zero_measure_not_probApproxDP :
∀ {α : Type u_1} {β : Type u_2} [Nonempty α] [inst : MeasurableSpace β] (Adj : α → α → Prop)
  (ε δ : ℝ), ¬DPTheory.ProbApproxDP (fun x => 0) Adj ε δ
```

### `DPTheory.HG05.deterministic_distinctCount_not_probApproxDP` (`theorem`, L7786)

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

### `DPTheory.HG05.clairvoyant_not_isOnline` (`theorem`, L7829)

```lean
theorem DPTheory.HG05.clairvoyant_not_isOnline :
¬DPTheory.HG05.IsOnline fun x =>
    MeasureTheory.Measure.dirac fun x_1 =>
      DPTheory.HG05.distinctCount DPTheory.HG05.PresenceMode.threshold x 2
```

## 5. Index of Remaining Public Declarations (9)

| Line | Kind | Declaration |
|---:|---|---|
| L95 | `def` | `DPTheory.HG05.instDecidableEqTurnstileEvent` |
| L95 | `def` | `DPTheory.HG05.instDecidableEqTurnstileEvent.decEq` |
| L95 | `def` | `DPTheory.HG05.instReprTurnstileEvent` |
| L95 | `def` | `DPTheory.HG05.instReprTurnstileEvent.repr` |
| L106 | `def` | `DPTheory.HG05.instDecidableEqPresenceMode` |
| L106 | `def` | `DPTheory.HG05.instReprPresenceMode` |
| L106 | `def` | `DPTheory.HG05.instReprPresenceMode.repr` |
| L2296 | `def` | `DPTheory.HG05.instMeasurableSpaceOptionInt` |
| L6273 | `def` | `DPTheory.HG05.fixedEta` |
