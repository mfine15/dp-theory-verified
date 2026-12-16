# Kernel SpecAudit Ledger: `Paper08_TurnstileCountDistinct.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing.

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/Paper08_TurnstileCountDistinct.lean` |
| Module | `DPTheory.Papers.Paper08_TurnstileCountDistinct` |
| SHA-256 | `6ac7a6b913b276e584826e904657ddc6d5b9a740b1406f392b80933913c285eb` |
| Line Count | 10,643 |
| Total Local Kernel Declarations | 999 |
| User-Visible Declarations | 351 (325 public, 26 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 2 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 1 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 2 |
| Compiled Non-Vacuity Witnesses | 1 |
| Negative-Control / Anti-Gaming Theorems | 3 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Domain / Privacy / Mechanism Definitions (50)

### `DPTheory.Paper08.TurnstileEvent` (`inductive`, L120)

```lean
inductive DPTheory.Paper08.TurnstileEvent : Type u_1 → Type u_1
  | DPTheory.Paper08.TurnstileEvent.insert : {U : Type u_1} → U → DPTheory.Paper08.TurnstileEvent U
  | DPTheory.Paper08.TurnstileEvent.delete : {U : Type u_1} → U → DPTheory.Paper08.TurnstileEvent U
  | DPTheory.Paper08.TurnstileEvent.noop : {U : Type u_1} → DPTheory.Paper08.TurnstileEvent U
```

### `DPTheory.Paper08.PresenceMode` (`inductive`, L131)

```lean
inductive DPTheory.Paper08.PresenceMode : Type
  | DPTheory.Paper08.PresenceMode.threshold : DPTheory.Paper08.PresenceMode
  | DPTheory.Paper08.PresenceMode.nonzero : DPTheory.Paper08.PresenceMode
```

### `DPTheory.Paper08.IsStrictTurnstile` (`def`, L263)

```lean
def DPTheory.Paper08.IsStrictTurnstile :
{U : Type u_1} → [DecidableEq U] → {T : ℕ} → DPTheory.Paper08.TurnstileStream U T → Prop
:=
fun {U} [DecidableEq U] {T} x => ∀ (t : ℕ) (u : U), 0 ≤ DPTheory.Paper08.mult x t u
```

### `DPTheory.Paper08.distinctCount` (`def`, L404)

```lean
def DPTheory.Paper08.distinctCount :
{U : Type u_1} →
  [DecidableEq U] →
    {T : ℕ} → DPTheory.Paper08.PresenceMode → DPTheory.Paper08.TurnstileStream U T → ℕ → ℕ
:=
fun {U} [DecidableEq U] {T} mode x t =>
  ∑ u ∈ DPTheory.Paper08.activeItems x,
    DPTheory.Paper08.presenceNat mode (DPTheory.Paper08.mult x t u)
```

### `DPTheory.Paper08.EventAddRemoveAdj` (`def`, L533)

```lean
def DPTheory.Paper08.EventAddRemoveAdj :
{U : Type u_1} →
  {T : ℕ} → DPTheory.Paper08.TurnstileStream U T → DPTheory.Paper08.TurnstileStream U T → Prop
:=
fun {U} {T} x y =>
  x = y ∨
    ∃ tStar,
      (∀ (t : Fin T), t ≠ tStar → x t = y t) ∧
        (x tStar = DPTheory.Paper08.TurnstileEvent.noop ∨
          y tStar = DPTheory.Paper08.TurnstileEvent.noop)
```

### `DPTheory.Paper08.EventReplaceAdj` (`abbrev`, L538)

```lean
abbrev DPTheory.Paper08.EventReplaceAdj :
{U : Type u_1} →
  [DecidableEq U] →
    {T : ℕ} → DPTheory.Paper08.TurnstileStream U T → DPTheory.Paper08.TurnstileStream U T → Prop
:=
fun {U} [DecidableEq U] {T} x y => DPTheory.HammingAdj x y
```

### `DPTheory.Paper08.ItemAddRemoveAdj` (`def`, L543)

```lean
def DPTheory.Paper08.ItemAddRemoveAdj :
{U : Type u_1} →
  {T : ℕ} → DPTheory.Paper08.TurnstileStream U T → DPTheory.Paper08.TurnstileStream U T → Prop
:=
fun {U} {T} x y =>
  ∃ uStar,
    ∀ (t : Fin T),
      x t = y t ∨
        x t = DPTheory.Paper08.TurnstileEvent.noop ∧ (y t).item? = some uStar ∨
          (x t).item? = some uStar ∧ y t = DPTheory.Paper08.TurnstileEvent.noop
```

### `DPTheory.Paper08.ItemOneSidedAddRemoveAdj` (`def`, L557)

```lean
def DPTheory.Paper08.ItemOneSidedAddRemoveAdj :
{U : Type u_1} →
  {T : ℕ} → DPTheory.Paper08.TurnstileStream U T → DPTheory.Paper08.TurnstileStream U T → Prop
:=
fun {U} {T} x y =>
  ∃ uStar,
    (∀ (t : Fin T),
        x t = y t ∨ x t = DPTheory.Paper08.TurnstileEvent.noop ∧ (y t).item? = some uStar) ∨
      ∀ (t : Fin T),
        x t = y t ∨ (x t).item? = some uStar ∧ y t = DPTheory.Paper08.TurnstileEvent.noop
```

### `DPTheory.Paper08.ItemFullAddRemoveAdj` (`def`, L570)

```lean
def DPTheory.Paper08.ItemFullAddRemoveAdj :
{U : Type u_1} →
  [DecidableEq U] →
    {T : ℕ} → DPTheory.Paper08.TurnstileStream U T → DPTheory.Paper08.TurnstileStream U T → Prop
:=
fun {U} [DecidableEq U] {T} x y =>
  ∃ uStar, y = DPTheory.Paper08.wipeItem uStar x ∨ x = DPTheory.Paper08.wipeItem uStar y
```

### `DPTheory.Paper08.gaussianVecMech` (`def`, L1238)

```lean
def DPTheory.Paper08.gaussianVecMech :
{α : Type u_1} →
  {ι : Type u_2} → [Fintype ι] → (α → ι → ℝ) → ℝ≥0 → α → MeasureTheory.Measure (ι → ℝ)
:=
fun {α} {ι} [Fintype ι] q v x =>
  MeasureTheory.Measure.pi fun i => DPTheory.gaussianMech (fun a => q a i) v x
```

### `DPTheory.Paper08.gaussianBinaryTreeRaw` (`def`, L1788)

```lean
def DPTheory.Paper08.gaussianBinaryTreeRaw :
{α : Type u_1} →
  {N : ℕ} →
    (L : ℕ) → (α → Fin N → ℝ) → ℝ≥0 → α → MeasureTheory.Measure (DPTheory.Paper08.DyadicNode L → ℝ)
:=
fun {α} {N} L Δ v x =>
  DPTheory.Paper08.gaussianVecMech (fun a node => DPTheory.Paper08.dyadicNodeSum L (Δ a) node) v x
```

### `DPTheory.Paper08.discLapVecPMF` (`def`, L1977)

```lean
def DPTheory.Paper08.discLapVecPMF :
(T : ℕ) → (α : ℝ) → 0 < α → PMF (Fin T → ℤ)
:=
fun T α hα => Nat.brecOn T (DPTheory.Paper08.discLapVecPMF._f α hα)
```

### `DPTheory.Paper08.aboveThresholdPMF` (`def`, L2012)

```lean
def DPTheory.Paper08.aboveThresholdPMF :
{α : Type u_1} → {T : ℕ} → (α → Fin T → ℤ) → ℤ → (ε : ℝ) → 0 < ε → α → PMF (Fin (T + 1))
:=
fun {α} {T} q τ ε hε x =>
  (DPTheory.discLapPMF (ε / 2) ⋯).bind fun ρ =>
    PMF.map (DPTheory.Paper08.aboveThresholdRule (q x) τ ρ)
      (DPTheory.Paper08.discLapVecPMF T (ε / 4) ⋯)
```

### `DPTheory.Paper08.twoPhaseStream` (`def`, L2661)

```lean
def DPTheory.Paper08.twoPhaseStream :
{U : Type u_1} →
  {t₁ T₂ : ℕ} →
    DPTheory.Paper08.TurnstileStream U t₁ →
      DPTheory.Paper08.TurnstileStream U T₂ → DPTheory.Paper08.TurnstileStream U (t₁ + T₂)
:=
fun {U} {t₁ T₂} priv pub s => if h : ↑s < t₁ then priv ⟨↑s, h⟩ else pub ⟨↑s - t₁, ⋯⟩
```

### `DPTheory.Paper08.PrivatePhaseAdj` (`def`, L2669)

```lean
def DPTheory.Paper08.PrivatePhaseAdj :
{U : Type u_1} →
  (t₁ T₂ : ℕ) →
    DPTheory.Paper08.TurnstileStream U (t₁ + T₂) →
      DPTheory.Paper08.TurnstileStream U (t₁ + T₂) → Prop
:=
fun {U} t₁ T₂ x y =>
  DPTheory.Paper08.EventAddRemoveAdj x y ∧ ∀ (s : Fin (t₁ + T₂)), t₁ ≤ ↑s → x s = y s
```

### `DPTheory.Paper08.twoPhaseHighCount` (`def`, L2754)

```lean
def DPTheory.Paper08.twoPhaseHighCount :
{U : Type u_1} →
  [DecidableEq U] →
    {t₁ T₂ : ℕ} →
      DPTheory.Paper08.PresenceMode →
        DPTheory.Paper08.TurnstileStream U T₂ → ℕ → DPTheory.Paper08.TurnstileStream U t₁ → ℕ → ℝ
:=
fun {U} [DecidableEq U] {t₁ T₂} mode pub w priv t =>
  ∑ u ∈ DPTheory.Paper08.twoPhaseHighSet pub w,
    DPTheory.Paper08.presenceInd mode
      (DPTheory.Paper08.mult (DPTheory.Paper08.twoPhaseStream priv pub) t u)
```

### `DPTheory.Paper08.twoPhaseLowCount` (`def`, L2760)

```lean
def DPTheory.Paper08.twoPhaseLowCount :
{U : Type u_1} →
  [DecidableEq U] →
    {t₁ T₂ : ℕ} →
      DPTheory.Paper08.PresenceMode →
        DPTheory.Paper08.TurnstileStream U T₂ → ℕ → DPTheory.Paper08.TurnstileStream U t₁ → ℕ → ℝ
:=
fun {U} [DecidableEq U] {t₁ T₂} mode pub w priv t =>
  ↑(DPTheory.Paper08.distinctCount mode (DPTheory.Paper08.twoPhaseStream priv pub) t) -
    DPTheory.Paper08.twoPhaseHighCount mode pub w priv t
```

### `DPTheory.Paper08.twoPhaseLowQuery` (`def`, L2862)

```lean
def DPTheory.Paper08.twoPhaseLowQuery :
{U : Type u_1} →
  [DecidableEq U] →
    {t₁ T₂ : ℕ} →
      DPTheory.Paper08.PresenceMode →
        DPTheory.Paper08.TurnstileStream U T₂ →
          ℕ →
            (L : ℕ) →
              DPTheory.Paper08.TurnstileStream U t₁ → Unit ⊕ DPTheory.Paper08.DyadicNode L → ℝ
:=
fun {U} [DecidableEq U] {t₁ T₂} mode pub w L priv x =>
  match x with
  | Sum.inl PUnit.unit => DPTheory.Paper08.twoPhaseLowCount mode pub w priv t₁
  | Sum.inr node =>
    DPTheory.Paper08.dyadicNodeSum L (DPTheory.Paper08.twoPhaseLowDelta mode pub w priv) node
```

### `DPTheory.Paper08.twoPhaseHighQuery` (`def`, L3037)

```lean
def DPTheory.Paper08.twoPhaseHighQuery :
{U : Type u_1} →
  [inst : DecidableEq U] →
    {t₁ T₂ : ℕ} →
      DPTheory.Paper08.PresenceMode →
        (pub : DPTheory.Paper08.TurnstileStream U T₂) →
          (w : ℕ) →
            DPTheory.Paper08.TurnstileStream U t₁ → DPTheory.Paper08.TwoPhaseHighIdx pub w → ℝ
:=
fun {U} [DecidableEq U] {t₁ T₂} mode pub w priv p =>
  DPTheory.Paper08.thresholdArray mode (DPTheory.Paper08.twoPhaseStream priv pub) t₁ (↑p).1 (↑p).2
```

### `DPTheory.Paper08.twoPhaseMech` (`def`, L3136)

```lean
def DPTheory.Paper08.twoPhaseMech :
{U : Type u_1} →
  [DecidableEq U] →
    {t₁ T₂ : ℕ} →
      DPTheory.Paper08.PresenceMode →
        DPTheory.Paper08.TurnstileStream U T₂ →
          ℝ → ℝ → DPTheory.Paper08.TurnstileStream U t₁ → MeasureTheory.Measure (Fin T₂ → ℝ)
:=
fun {U} [DecidableEq U] {t₁ T₂} mode pub ε δ priv =>
  have T := t₁ + T₂;
  have L := Nat.clog 2 T;
  have w := DPTheory.Paper08.twoPhaseThreshold T;
  have mL :=
    DPTheory.Paper08.gaussianVecMech (DPTheory.Paper08.twoPhaseLowQuery mode pub w L)
      (DPTheory.Paper08.twoPhaseVarLow T ε δ) priv;
  have mH :=
    DPTheory.Paper08.gaussianVecMech (DPTheory.Paper08.twoPhaseHighQuery mode pub w)
      (DPTheory.Paper08.twoPhaseVarHigh ε δ) priv;
  MeasureTheory.Measure.map (DPTheory.Paper08.twoPhaseReconstruct pub w L) (mL.prod mH)
```

### `DPTheory.Paper08.ValidStream` (`def`, L3715)

```lean
def DPTheory.Paper08.ValidStream :
{U : Type u_1} → [DecidableEq U] → {T : ℕ} → Bool → DPTheory.Paper08.TurnstileStream U T → Prop
:=
fun {U} [DecidableEq U] {T} strictOnly x =>
  if strictOnly = true then DPTheory.Paper08.IsStrictTurnstile x else True
```

### `DPTheory.Paper08.ValidEventAddRemoveAdj` (`def`, L3721)

```lean
def DPTheory.Paper08.ValidEventAddRemoveAdj :
{U : Type u_1} →
  [DecidableEq U] →
    {T : ℕ} →
      Bool → DPTheory.Paper08.TurnstileStream U T → DPTheory.Paper08.TurnstileStream U T → Prop
:=
fun {U} [DecidableEq U] {T} strictOnly x y =>
  DPTheory.Paper08.EventAddRemoveAdj x y ∧
    DPTheory.Paper08.ValidStream strictOnly x ∧ DPTheory.Paper08.ValidStream strictOnly y
```

### `DPTheory.Paper08.ValidEventReplaceAdj` (`def`, L3729)

```lean
def DPTheory.Paper08.ValidEventReplaceAdj :
{U : Type u_1} →
  [DecidableEq U] →
    {T : ℕ} →
      Bool → DPTheory.Paper08.TurnstileStream U T → DPTheory.Paper08.TurnstileStream U T → Prop
:=
fun {U} [DecidableEq U] {T} strictOnly x y =>
  DPTheory.Paper08.EventReplaceAdj x y ∧
    DPTheory.Paper08.ValidStream strictOnly x ∧ DPTheory.Paper08.ValidStream strictOnly y
```

### `DPTheory.Paper08.IsOnlineMech` (`def`, L3845)

```lean
def DPTheory.Paper08.IsOnlineMech :
{U : Type u_1} →
  {T : ℕ} → (DPTheory.Paper08.TurnstileStream U T → MeasureTheory.Measure (Fin T → ℝ)) → Prop
:=
fun {U} {T} M =>
  ∀ (k : ℕ) (hk : k ≤ T) (x y : DPTheory.Paper08.TurnstileStream U T),
    (∀ (s : Fin T), ↑s < k → x s = y s) →
      MeasureTheory.Measure.map (DPTheory.Paper08.prefixProj k hk) (M x) =
        MeasureTheory.Measure.map (DPTheory.Paper08.prefixProj k hk) (M y)
```

### `DPTheory.Paper08.HasAddError` (`def`, L3853)

```lean
def DPTheory.Paper08.HasAddError :
{U : Type u_1} →
  [DecidableEq U] →
    {T : ℕ} →
      (DPTheory.Paper08.TurnstileStream U T → MeasureTheory.Measure (Fin T → ℝ)) →
        DPTheory.Paper08.PresenceMode → Bool → ℝ → ℝ → Prop
:=
fun {U} [DecidableEq U] {T} M mode strictOnly α β =>
  ∀ (x : DPTheory.Paper08.TurnstileStream U T),
    DPTheory.Paper08.ValidStream strictOnly x →
      (M x) {f | ∃ t, α < |f t - ↑(DPTheory.Paper08.distinctCount mode x (↑t + 1))|} ≤
        ENNReal.ofReal β
```

### `DPTheory.Paper08.AdmitsPolySavings` (`def`, L3862)

```lean
def DPTheory.Paper08.AdmitsPolySavings :
Bool → DPTheory.Paper08.PresenceMode → ℝ → Prop
:=
fun strictOnly mode c =>
  0 < c ∧
    ∀ (ε β d : ℝ),
      0 < ε →
        ε ≤ 1 →
          0 < β →
            β < 1 →
              0 < d →
                ∃ C > 0,
                  ∀ (U : Type) [inst : LinearOrder U] (T : ℕ),
                    2 ≤ T →
                      ∃ M,
                        DPTheory.Paper08.IsOnlineMech M ∧
                          DPTheory.ProbApproxDP M
                              (DPTheory.Paper08.ValidEventAddRemoveAdj strictOnly) ε (↑T ^ (-d)) ∧
                            DPTheory.Paper08.HasAddError M mode strictOnly (C * ↑T ^ (1 / 3 - c)) β
```

### `DPTheory.Paper08.CoreAdmitsPolySavings` (`def`, L3875)

```lean
def DPTheory.Paper08.CoreAdmitsPolySavings :
Bool → DPTheory.Paper08.PresenceMode → ℝ → Prop
:=
fun strictOnly mode c' =>
  0 < c' ∧
    ∀ (ε β d : ℝ),
      0 < ε →
        ε ≤ 1 →
          0 < β →
            β < 1 →
              0 < d →
                ∃ C > 0,
                  ∀ (T : ℕ),
                    2 ≤ T →
                      ∃ M,
                        DPTheory.Paper08.IsOnlineMech M ∧
                          DPTheory.ProbApproxDP M
                              (DPTheory.Paper08.ValidEventAddRemoveAdj strictOnly) ε (↑T ^ (-d)) ∧
                            DPTheory.Paper08.HasAddError M mode strictOnly (C * ↑T ^ (1 / 3 - c')) β
```

### `DPTheory.Paper08.AdmitsPolySavingsReplace` (`def`, L3888)

```lean
def DPTheory.Paper08.AdmitsPolySavingsReplace :
Bool → DPTheory.Paper08.PresenceMode → ℝ → Prop
:=
fun strictOnly mode c =>
  0 < c ∧
    ∀ (ε β d : ℝ),
      0 < ε →
        ε ≤ 1 →
          0 < β →
            β < 1 →
              0 < d →
                ∃ C > 0,
                  ∀ (U : Type) [inst : LinearOrder U] (T : ℕ),
                    2 ≤ T →
                      ∃ M,
                        DPTheory.Paper08.IsOnlineMech M ∧
                          DPTheory.ProbApproxDP M (DPTheory.Paper08.ValidEventReplaceAdj strictOnly)
                              ε (↑T ^ (-d)) ∧
                            DPTheory.Paper08.HasAddError M mode strictOnly (C * ↑T ^ (1 / 3 - c)) β
```

### `DPTheory.Paper08.CoreAdmitsPolySavingsReplace` (`def`, L3899)

```lean
def DPTheory.Paper08.CoreAdmitsPolySavingsReplace :
Bool → DPTheory.Paper08.PresenceMode → ℝ → Prop
:=
fun strictOnly mode c' =>
  0 < c' ∧
    ∀ (ε β d : ℝ),
      0 < ε →
        ε ≤ 1 →
          0 < β →
            β < 1 →
              0 < d →
                ∃ C > 0,
                  ∀ (T : ℕ),
                    2 ≤ T →
                      ∃ M,
                        DPTheory.Paper08.IsOnlineMech M ∧
                          DPTheory.ProbApproxDP M (DPTheory.Paper08.ValidEventReplaceAdj strictOnly)
                              ε (↑T ^ (-d)) ∧
                            DPTheory.Paper08.HasAddError M mode strictOnly (C * ↑T ^ (1 / 3 - c')) β
```

### `DPTheory.Paper08.lazyATPMF` (`def`, L4026)

```lean
def DPTheory.Paper08.lazyATPMF :
{U : Type u_1} →
  [DecidableEq U] →
    {T : ℕ} → DPTheory.Paper08.TurnstileStream U T → U → ℤ → (ε₁ : ℝ) → 0 < ε₁ → PMF (Fin (T + 1))
:=
fun {U} [DecidableEq U] {T} x u τ ε₁ hε₁ =>
  (DPTheory.discLapPMF (ε₁ / 2) ⋯).bind fun ρ =>
    PMF.map (DPTheory.Paper08.lazyATRule x u τ ρ) (DPTheory.Paper08.discLapVecPMF T (ε₁ / 4) ⋯)
```

### `DPTheory.Paper08.atNoisePMF` (`def`, L4160)

```lean
def DPTheory.Paper08.atNoisePMF :
(T : ℕ) → (ε₁ : ℝ) → 0 < ε₁ → PMF (ℤ × (Fin T → ℤ))
:=
fun T ε₁ hε₁ =>
  (DPTheory.discLapPMF (ε₁ / 2) ⋯).bind fun ρ =>
    PMF.map (fun ν => (ρ, ν)) (DPTheory.Paper08.discLapVecPMF T (ε₁ / 4) ⋯)
```

### `DPTheory.Paper08.extendActVec` (`def`, L4378)

```lean
def DPTheory.Paper08.extendActVec :
{U : Type u_1} →
  [DecidableEq U] → {T : ℕ} → (A : Finset U) → (↥A → Fin (T + 1)) → DPTheory.Paper08.ActVec U T
:=
fun {U} [DecidableEq U] {T} A g => ⟨fun u => if h : u ∈ A then g ⟨u, h⟩ else Fin.last T, ⋯⟩
```

### `DPTheory.Paper08.lazyATVector` (`def`, L4397)

```lean
def DPTheory.Paper08.lazyATVector :
{U : Type u_1} →
  [DecidableEq U] →
    {T : ℕ} →
      DPTheory.Paper08.TurnstileStream U T →
        ℤ → (ε₁ : ℝ) → 0 < ε₁ → PMF (DPTheory.Paper08.ActVec U T)
:=
fun {U} [DecidableEq U] {T} x τ ε₁ hε₁ =>
  let A := DPTheory.Paper08.activeItems x;
  let p := fun s =>
    if ∀ u ∉ A, ↑s u = Fin.last T then ∏ u ∈ A, (DPTheory.Paper08.lazyATPMF x u τ ε₁ hε₁) (↑s u)
    else 0;
  ⟨p, ⋯⟩
```

### `DPTheory.Paper08.coreLightCount` (`def`, L4938)

```lean
def DPTheory.Paper08.coreLightCount :
{U : Type u_1} →
  [DecidableEq U] →
    {T : ℕ} →
      DPTheory.Paper08.PresenceMode →
        DPTheory.Paper08.TurnstileStream U T → DPTheory.Paper08.ActVec U T → ℕ → ℕ → ℝ
:=
fun {U} [DecidableEq U] {T} mode x s w t =>
  ∑ u ∈ DPTheory.Paper08.activeItems x, DPTheory.Paper08.coreLightInd mode x s w t u
```

### `DPTheory.Paper08.coreHeavyCount` (`def`, L4943)

```lean
def DPTheory.Paper08.coreHeavyCount :
{U : Type u_1} →
  [DecidableEq U] →
    {T : ℕ} →
      DPTheory.Paper08.PresenceMode →
        DPTheory.Paper08.TurnstileStream U T → DPTheory.Paper08.ActVec U T → ℕ → ℝ
:=
fun {U} [DecidableEq U] {T} mode x s t =>
  ∑ u ∈ DPTheory.Paper08.actHeavySet s,
    if ↑(↑s u) < t then DPTheory.Paper08.presenceInd mode (DPTheory.Paper08.mult x t u) else 0
```

### `DPTheory.Paper08.actOrder` (`def`, L5248)

```lean
def DPTheory.Paper08.actOrder :
{U : Type u_1} → [LinearOrder U] → {T : ℕ} → DPTheory.Paper08.ActVec U T → U → U → Prop
:=
fun {U} [LinearOrder U] {T} s u v => ↑(↑s u) < ↑(↑s v) ∨ ↑(↑s u) = ↑(↑s v) ∧ u ≤ v
```

### `DPTheory.Paper08.ListAddRemoveAdj` (`def`, L5585)

```lean
def DPTheory.Paper08.ListAddRemoveAdj :
{α : Type u_1} →
  List (DPTheory.Paper08.TurnstileEvent α) → List (DPTheory.Paper08.TurnstileEvent α) → Prop
:=
fun {α} l₁ l₂ =>
  l₁.length = l₂.length ∧
    (l₁ = l₂ ∨
      ∃ j < l₁.length,
        (∀ (i : ℕ),
            i ≠ j →
              l₁.getD i DPTheory.Paper08.TurnstileEvent.noop =
                l₂.getD i DPTheory.Paper08.TurnstileEvent.noop) ∧
          (l₁.getD j DPTheory.Paper08.TurnstileEvent.noop = DPTheory.Paper08.TurnstileEvent.noop ∨
            l₂.getD j DPTheory.Paper08.TurnstileEvent.noop = DPTheory.Paper08.TurnstileEvent.noop))
```

### `DPTheory.Paper08.handoffStepEvents` (`def`, L5767)

```lean
def DPTheory.Paper08.handoffStepEvents :
{U : Type u_1} →
  [LinearOrder U] →
    {T : ℕ} →
      DPTheory.Paper08.ActVec U T →
        ℕ →
          (n' : ℕ) →
            DPTheory.Paper08.TurnstileStream U T →
              Fin T → List (DPTheory.Paper08.TurnstileEvent (Fin n'))
:=
fun {U} [LinearOrder U] {T} s w n' x k =>
  DPTheory.Paper08.handoffOp1 s w n' x k ++ [DPTheory.Paper08.handoffOp2 s n' x k]
```

### `DPTheory.Paper08.handoffPrefixEvents` (`def`, L5799)

```lean
def DPTheory.Paper08.handoffPrefixEvents :
{U : Type u_1} →
  [LinearOrder U] →
    {T : ℕ} →
      DPTheory.Paper08.ActVec U T →
        ℕ →
          (n' : ℕ) →
            DPTheory.Paper08.TurnstileStream U T →
              ℕ → List (DPTheory.Paper08.TurnstileEvent (Fin n'))
:=
fun {U} [LinearOrder U] {T} s w n' x t =>
  List.flatMap (DPTheory.Paper08.handoffStepEvents s w n' x) (List.take t (List.finRange T))
```

### `DPTheory.Paper08.handoffEvents` (`def`, L5805)

```lean
def DPTheory.Paper08.handoffEvents :
{U : Type u_1} →
  [LinearOrder U] →
    {T : ℕ} →
      DPTheory.Paper08.ActVec U T →
        ℕ →
          (n' : ℕ) →
            DPTheory.Paper08.TurnstileStream U T → List (DPTheory.Paper08.TurnstileEvent (Fin n'))
:=
fun {U} [LinearOrder U] {T} s w n' x => DPTheory.Paper08.handoffPrefixEvents s w n' x T
```

### `DPTheory.Paper08.handoffStream` (`def`, L5853)

```lean
def DPTheory.Paper08.handoffStream :
{U : Type u_1} →
  [LinearOrder U] →
    {T : ℕ} →
      DPTheory.Paper08.ActVec U T →
        ℕ →
          (n' T' : ℕ) →
            DPTheory.Paper08.TurnstileStream U T → DPTheory.Paper08.TurnstileStream (Fin n') T'
:=
fun {U} [LinearOrder U] {T} s w n' T' x i =>
  (DPTheory.Paper08.handoffEvents s w n' x).getD (↑i) DPTheory.Paper08.TurnstileEvent.noop
```

### `DPTheory.Paper08.coreLightTreeMech` (`def`, L6943)

```lean
def DPTheory.Paper08.coreLightTreeMech :
{U : Type u_1} →
  [DecidableEq U] →
    {T : ℕ} →
      DPTheory.Paper08.PresenceMode →
        ℕ →
          ℝ≥0 →
            DPTheory.Paper08.TurnstileStream U T →
              DPTheory.Paper08.ActVec U T → MeasureTheory.Measure (Fin T → ℝ)
:=
fun {U} [DecidableEq U] {T} mode w vL x s =>
  MeasureTheory.Measure.map (DPTheory.Paper08.dyadicTreeToPrefixes T (Nat.clog 2 T))
    (DPTheory.Paper08.gaussianBinaryTreeRaw (Nat.clog 2 T)
      (DPTheory.Paper08.coreLightDelta mode s w) vL x)
```

### `DPTheory.Paper08.coreHeavyMech` (`def`, L6970)

```lean
def DPTheory.Paper08.coreHeavyMech :
{U : Type u_1} →
  [LinearOrder U] →
    {T : ℕ} →
      ℕ →
        (n' T' : ℕ) →
          (DPTheory.Paper08.TurnstileStream (Fin n') T' → MeasureTheory.Measure (Fin T' → ℝ)) →
            DPTheory.Paper08.TurnstileStream U T →
              DPTheory.Paper08.ActVec U T → MeasureTheory.Measure (Fin T → ℝ)
:=
fun {U} [LinearOrder U] {T} w n' T' oracle x s =>
  MeasureTheory.Measure.map (DPTheory.Paper08.coreHeavyExtract s w n' T')
    (oracle (DPTheory.Paper08.handoffStream s w n' T' x))
```

### `DPTheory.Paper08.coreReducedMech` (`def`, L6976)

```lean
def DPTheory.Paper08.coreReducedMech :
{U : Type u_1} →
  [LinearOrder U] →
    {T : ℕ} →
      DPTheory.Paper08.PresenceMode →
        ℕ →
          (n' T' : ℕ) →
            (ε₁ : ℝ) →
              0 < ε₁ →
                ℝ≥0 →
                  (DPTheory.Paper08.TurnstileStream (Fin n') T' →
                      MeasureTheory.Measure (Fin T' → ℝ)) →
                    DPTheory.Paper08.TurnstileStream U T → MeasureTheory.Measure (Fin T → ℝ)
:=
fun {U} [LinearOrder U] {T} mode m n' T' ε₁ hε₁ vL oracle x =>
  (fun s =>
      MeasureTheory.Measure.map (fun p t => p.1 t + p.2 t)
        ((DPTheory.Paper08.coreLightTreeMech mode (8 * m) vL x s).prod
          (DPTheory.Paper08.coreHeavyMech (8 * m) n' T' oracle x s))) ∘ₘ
    (DPTheory.Paper08.lazyATVector x (6 * ↑m) ε₁ hε₁).toMeasure
```

### `DPTheory.Paper08.checkpointQuery` (`def`, L8411)

```lean
def DPTheory.Paper08.checkpointQuery :
{U : Type u_1} →
  [DecidableEq U] →
    {T : ℕ} →
      DPTheory.Paper08.PresenceMode →
        (B : ℕ) → DPTheory.Paper08.TurnstileStream U T → Fin (T / B) → ℝ
:=
fun {U} [DecidableEq U] {T} mode B x k => ↑(DPTheory.Paper08.distinctCount mode x ((↑k + 1) * B))
```

### `DPTheory.Paper08.checkpointQueryInt` (`def`, L8416)

```lean
def DPTheory.Paper08.checkpointQueryInt :
{U : Type u_1} →
  [DecidableEq U] →
    {T : ℕ} →
      DPTheory.Paper08.PresenceMode →
        (B : ℕ) → DPTheory.Paper08.TurnstileStream U T → Fin (T / B) → ℤ
:=
fun {U} [DecidableEq U] {T} mode B x k => ↑(DPTheory.Paper08.distinctCount mode x ((↑k + 1) * B))
```

### `DPTheory.Paper08.checkpointApproxMech` (`def`, L8510)

```lean
def DPTheory.Paper08.checkpointApproxMech :
{U : Type u_1} →
  [DecidableEq U] →
    {T : ℕ} →
      DPTheory.Paper08.PresenceMode →
        ℕ → ℝ≥0 → DPTheory.Paper08.TurnstileStream U T → MeasureTheory.Measure (Fin T → ℝ)
:=
fun {U} [DecidableEq U] {T} mode B v x =>
  MeasureTheory.Measure.map (DPTheory.Paper08.checkpointHold T B)
    (DPTheory.Paper08.gaussianVecMech (DPTheory.Paper08.checkpointQuery mode B) v x)
```

### `DPTheory.Paper08.discLapVecAddPMF` (`def`, L8555)

```lean
def DPTheory.Paper08.discLapVecAddPMF :
{α : Type u_1} → {M : ℕ} → (α → Fin M → ℤ) → (scale : ℝ) → 0 < scale → α → PMF (Fin M → ℤ)
:=
fun {α} {M} q scale hscale x =>
  PMF.map (fun ν k => q x k + ν k) (DPTheory.Paper08.discLapVecPMF M scale hscale)
```

### `DPTheory.Paper08.checkpointPureMech` (`def`, L8601)

```lean
def DPTheory.Paper08.checkpointPureMech :
{U : Type u_1} →
  [DecidableEq U] →
    {T : ℕ} →
      DPTheory.Paper08.PresenceMode →
        ℕ →
          (scale : ℝ) →
            0 < scale → DPTheory.Paper08.TurnstileStream U T → MeasureTheory.Measure (Fin T → ℝ)
:=
fun {U} [DecidableEq U] {T} mode B scale hscale x =>
  MeasureTheory.Measure.map (fun z => DPTheory.Paper08.checkpointHold T B fun k => ↑(z k))
    (DPTheory.Paper08.discLapVecAddPMF (DPTheory.Paper08.checkpointQueryInt mode B) scale hscale
        x).toMeasure
```

### `DPTheory.Paper08.IsStepShiftPureDP` (`def`, L9497)

```lean
def DPTheory.Paper08.IsStepShiftPureDP :
{T : ℕ} → PMF (Fin T → ℤ) → ℝ → Prop
:=
fun {T} Z ε =>
  ∀ (k : Fin T) (z : Fin T → ℤ),
    Z z ≤ ENNReal.ofReal (Real.exp ε) * Z (DPTheory.Paper08.stepShift k z) ∧
      Z (DPTheory.Paper08.stepShift k z) ≤ ENNReal.ofReal (Real.exp ε) * Z z
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (20)

### `DPTheory.Paper08.probApproxDP_itemFull_of_itemAddRemove` (`theorem`, L658)

```lean
theorem DPTheory.Paper08.probApproxDP_itemFull_of_itemAddRemove :
∀ {U : Type u_1} [inst : DecidableEq U] {T : ℕ} {β : Type u_2} [inst_1 : MeasurableSpace β]
  {M : DPTheory.Paper08.TurnstileStream U T → MeasureTheory.Measure β} {ε δ : ℝ},
  DPTheory.ProbApproxDP M DPTheory.Paper08.ItemAddRemoveAdj ε δ →
    DPTheory.ProbApproxDP M DPTheory.Paper08.ItemFullAddRemoveAdj ε δ
```

### `DPTheory.Paper08.probApproxDP_eventReplace_of_eventAddRemove` (`theorem`, L735)

```lean
theorem DPTheory.Paper08.probApproxDP_eventReplace_of_eventAddRemove :
∀ {U : Type u_1} [inst : DecidableEq U] {T : ℕ} {β : Type u_2} [inst_1 : MeasurableSpace β]
  {M : DPTheory.Paper08.TurnstileStream U T → MeasureTheory.Measure β} {ε δ : ℝ},
  DPTheory.ProbApproxDP M DPTheory.Paper08.EventAddRemoveAdj ε δ →
    DPTheory.ProbApproxDP M DPTheory.Paper08.EventReplaceAdj (2 * ε) ((1 + Real.exp ε) * δ)
```

### `DPTheory.Paper08.probPureDP_eventReplace_of_eventAddRemove` (`theorem`, L750)

```lean
theorem DPTheory.Paper08.probPureDP_eventReplace_of_eventAddRemove :
∀ {U : Type u_1} [inst : DecidableEq U] {T : ℕ} {β : Type u_2} [inst_1 : MeasurableSpace β]
  {M : DPTheory.Paper08.TurnstileStream U T → MeasureTheory.Measure β} {ε : ℝ},
  DPTheory.ProbPureDP M DPTheory.Paper08.EventAddRemoveAdj ε →
    DPTheory.ProbPureDP M DPTheory.Paper08.EventReplaceAdj (2 * ε)
```

### `DPTheory.Paper08.zcdp_to_approxDP_calibrated` (`theorem`, L1128)

```lean
theorem DPTheory.Paper08.zcdp_to_approxDP_calibrated :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {M : α → MeasureTheory.Measure β}
  [∀ (x : α), MeasureTheory.IsProbabilityMeasure (M x)] {Adj : α → α → Prop} {ε δ : ℝ},
  0 < ε →
    ε ≤ 1 →
      0 < δ →
        δ < 1 / 2 →
          DPTheory.ZCDP M Adj (ε ^ 2 / (16 * Real.log (1 / δ))) → DPTheory.ApproxDP M Adj ε δ
```

### `DPTheory.Paper08.gaussianVecMech_probApproxDP` (`theorem`, L1401)

```lean
theorem DPTheory.Paper08.gaussianVecMech_probApproxDP :
∀ {α : Type u_1} {ι : Type u_2} [inst : Fintype ι] {Adj : α → α → Prop} {q : α → ι → ℝ} {Δ ε δ : ℝ},
  0 ≤ Δ →
    0 < ε →
      ε ≤ 1 →
        0 < δ →
          δ < 1 / 2 →
            (∀ (x y : α), Adj x y → ∑ i, (q x i - q y i) ^ 2 ≤ Δ ^ 2) →
              ∀ {v : ℝ≥0},
                v ≠ 0 →
                  8 * Δ ^ 2 * Real.log (1 / δ) / ε ^ 2 ≤ ↑v →
                    DPTheory.ProbApproxDP (DPTheory.Paper08.gaussianVecMech q v) Adj ε δ
```

### `DPTheory.Paper08.approxDP_bind_good_set` (`theorem`, L2195)

```lean
theorem DPTheory.Paper08.approxDP_bind_good_set :
∀ {α : Type u_1} {β : Type u_2} {γ : Type u_3} [inst : MeasurableSpace β]
  [inst_1 : MeasurableSpace γ] {Adj : α → α → Prop} {M₁ : α → MeasureTheory.Measure β}
  [∀ (x : α), MeasureTheory.IsProbabilityMeasure (M₁ x)] {M₂ : α → β → MeasureTheory.Measure γ},
  (∀ (x : α), Measurable (M₂ x)) →
    ∀ [∀ (x : α) (s : β), MeasureTheory.IsProbabilityMeasure (M₂ x s)] {Sgood : α → Set β},
      (∀ (x : α), MeasurableSet (Sgood x)) →
        ∀ {ε₁ ε₂ δ₁ δ₂ δbad : ℝ},
          0 ≤ δ₁ →
            0 ≤ δ₂ →
              0 ≤ δbad →
                DPTheory.ApproxDP M₁ Adj ε₁ δ₁ →
                  (∀ (x : α), (M₁ x) (Sgood x)ᶜ ≤ ENNReal.ofReal δbad) →
                    (∀ (x y : α),
                        Adj x y → ∀ s ∈ Sgood x, DPTheory.EpsDeltaClose (M₂ x s) (M₂ y s) ε₂ δ₂) →
                      DPTheory.ApproxDP (fun x => M₂ x ∘ₘ M₁ x) Adj (ε₁ + ε₂)
                        (δbad + δ₂ + Real.exp ε₂ * δ₁)
```

### `DPTheory.Paper08.theorem1_twoPhase_privacy` (`theorem`, L3201)

```lean
theorem DPTheory.Paper08.theorem1_twoPhase_privacy :
∀ {U : Type u_1} [inst : DecidableEq U] (t₁ : ℕ) {T₂ : ℕ} (mode : DPTheory.Paper08.PresenceMode)
  (pub : DPTheory.Paper08.TurnstileStream U T₂) {ε δ : ℝ},
  0 < ε →
    ε ≤ 1 →
      0 < δ →
        δ < 1 / 2 →
          DPTheory.ProbApproxDP (DPTheory.Paper08.twoPhaseMech mode pub ε δ)
            DPTheory.Paper08.EventAddRemoveAdj ε δ
```

### `DPTheory.Paper08.theorem1_twoPhase_barrier` (`theorem`, L3267)

```lean
theorem DPTheory.Paper08.theorem1_twoPhase_barrier :
∀ {U : Type u_1} [inst : DecidableEq U] {t₁ T₂ : ℕ},
  2 ≤ t₁ + T₂ →
    ∀ (mode : DPTheory.Paper08.PresenceMode) (pub : DPTheory.Paper08.TurnstileStream U T₂)
      {ε δ β : ℝ},
      0 < ε →
        ε ≤ 1 →
          0 < δ →
            δ < 1 / 2 →
              0 < β →
                β < 1 →
                  DPTheory.ProbApproxDP (DPTheory.Paper08.twoPhaseMech mode pub ε δ)
                      DPTheory.Paper08.EventAddRemoveAdj ε δ ∧
                    ∀ (priv : DPTheory.Paper08.TurnstileStream U t₁),
                      (DPTheory.Paper08.twoPhaseMech mode pub ε δ priv)
                          {f |
                            ∃ j,
                              128 * ↑(t₁ + T₂) ^ (1 / 4) * √↑(Nat.clog 2 (t₁ + T₂) + 1) *
                                    √(Real.log (2 / δ) * Real.log (4 * ↑(t₁ + T₂) / β)) /
                                  ε <
                                |f j -
                                    ↑(DPTheory.Paper08.distinctCount mode
                                        (DPTheory.Paper08.twoPhaseStream priv pub)
                                        (t₁ + ↑j + 1))|} ≤
                        ENNReal.ofReal β
```

### `DPTheory.Paper08.theorem1_twoPhase_barrier_replace` (`theorem`, L3685)

```lean
theorem DPTheory.Paper08.theorem1_twoPhase_barrier_replace :
∀ {U : Type u_1} [inst : DecidableEq U] {t₁ T₂ : ℕ},
  2 ≤ t₁ + T₂ →
    ∀ (mode : DPTheory.Paper08.PresenceMode) (pub : DPTheory.Paper08.TurnstileStream U T₂)
      {ε δ β : ℝ},
      0 < ε →
        ε ≤ 1 →
          0 < δ →
            δ < 1 / 2 →
              0 < β →
                β < 1 →
                  DPTheory.ProbApproxDP (DPTheory.Paper08.twoPhaseMech mode pub ε δ)
                      DPTheory.Paper08.EventReplaceAdj (2 * ε) ((1 + Real.exp ε) * δ) ∧
                    ∀ (priv : DPTheory.Paper08.TurnstileStream U t₁),
                      (DPTheory.Paper08.twoPhaseMech mode pub ε δ priv)
                          {f |
                            ∃ j,
                              128 * ↑(t₁ + T₂) ^ (1 / 4) * √↑(Nat.clog 2 (t₁ + T₂) + 1) *
                                    √(Real.log (2 / δ) * Real.log (4 * ↑(t₁ + T₂) / β)) /
                                  ε <
                                |f j -
                                    ↑(DPTheory.Paper08.distinctCount mode
                                        (DPTheory.Paper08.twoPhaseStream priv pub)
                                        (t₁ + ↑j + 1))|} ≤
                        ENNReal.ofReal β
```

### `DPTheory.Paper08.probApproxDP_validEventReplace_of_validEventAddRemove` (`theorem`, L3819)

```lean
theorem DPTheory.Paper08.probApproxDP_validEventReplace_of_validEventAddRemove :
∀ {U : Type u_1} [inst : DecidableEq U] {T : ℕ} {β : Type u_2} [inst_1 : MeasurableSpace β]
  {strictOnly : Bool} {M : DPTheory.Paper08.TurnstileStream U T → MeasureTheory.Measure β}
  {ε δ : ℝ},
  DPTheory.ProbApproxDP M (DPTheory.Paper08.ValidEventAddRemoveAdj strictOnly) ε δ →
    DPTheory.ProbApproxDP M (DPTheory.Paper08.ValidEventReplaceAdj strictOnly) (2 * ε)
      ((1 + Real.exp ε) * δ)
```

### `DPTheory.Paper08.lazyATPMF_approxDP` (`theorem`, L4260)

```lean
theorem DPTheory.Paper08.lazyATPMF_approxDP :
∀ {U : Type u_1} [inst : DecidableEq U] {T : ℕ} (u : U) {m : ℕ},
  2 ≤ m →
    ∀ {ε₁ : ℝ} (hε₁ : 0 < ε₁),
      DPTheory.ApproxDP (fun x => (DPTheory.Paper08.lazyATPMF x u (6 * ↑m) ε₁ hε₁).toMeasure)
        DPTheory.Paper08.EventAddRemoveAdj ε₁
        ((Real.exp ε₁ + 1) * ((↑T + 1) * Real.exp (ε₁ / 2) * Real.exp (-ε₁ * ↑(8 * m) / 8)))
```

### `DPTheory.Paper08.lazyATVector_approxDP` (`theorem`, L4464)

```lean
theorem DPTheory.Paper08.lazyATVector_approxDP :
∀ {U : Type u_1} [inst : DecidableEq U] {T m : ℕ},
  2 ≤ m →
    ∀ {ε₁ : ℝ} (hε₁ : 0 < ε₁),
      DPTheory.ApproxDP (fun x => (DPTheory.Paper08.lazyATVector x (6 * ↑m) ε₁ hε₁).toMeasure)
        DPTheory.Paper08.EventAddRemoveAdj ε₁
        ((Real.exp ε₁ + 1) * ((↑T + 1) * Real.exp (ε₁ / 2) * Real.exp (-ε₁ * ↑(8 * m) / 8)))
```

### `DPTheory.Paper08.coreReducedMech_probApproxDP` (`theorem`, L7264)

```lean
theorem DPTheory.Paper08.coreReducedMech_probApproxDP :
∀ {U : Type u_1} [inst : LinearOrder U] {T : ℕ} (strictOnly : Bool)
  (mode : DPTheory.Paper08.PresenceMode) {m n' T' : ℕ},
  2 ≤ m →
    ∀ {ε δ : ℝ} (hε0 : 0 < ε),
      ε ≤ 1 →
        0 < δ →
          δ < 1 →
            ∀ {vL : ℝ≥0},
              vL ≠ 0 →
                8 * (2 ^ 2 * ↑(8 * m + 3) * ↑(Nat.clog 2 T + 1)) * Real.log (1 / (δ / 4)) /
                      (ε / 3) ^ 2 ≤
                    ↑vL →
                  ∀
                    {oracle :
                      DPTheory.Paper08.TurnstileStream (Fin n') T' →
                        MeasureTheory.Measure (Fin T' → ℝ)}
                    {δ_or : ℝ},
                    DPTheory.ProbApproxDP oracle
                        (DPTheory.Paper08.ValidEventAddRemoveAdj strictOnly) (ε / 3) δ_or →
                      δ_or ≤ δ / 4 →
                        24 * ↑T ^ 2 * Real.exp (-ε * ↑m / 24) ≤ δ / 12 →
                          2 ≤ T →
                            DPTheory.ProbApproxDP
                              (DPTheory.Paper08.coreReducedMech mode m n' T' (ε / 3) ⋯ vL oracle)
                              (DPTheory.Paper08.ValidEventAddRemoveAdj strictOnly) ε δ
```

### `DPTheory.Paper08.theorem2_core_equivalence` (`theorem`, L7902)

```lean
theorem DPTheory.Paper08.theorem2_core_equivalence :
∀ (strictOnly : Bool) (mode : DPTheory.Paper08.PresenceMode),
  (∃ c, DPTheory.Paper08.AdmitsPolySavings strictOnly mode c) ↔
    ∃ c', DPTheory.Paper08.CoreAdmitsPolySavings strictOnly mode c'
```

### `DPTheory.Paper08.theorem2_core_equivalence_replace` (`theorem`, L8360)

```lean
theorem DPTheory.Paper08.theorem2_core_equivalence_replace :
∀ (strictOnly : Bool) (mode : DPTheory.Paper08.PresenceMode),
  (∃ c, DPTheory.Paper08.AdmitsPolySavingsReplace strictOnly mode c) ↔
    ∃ c', DPTheory.Paper08.CoreAdmitsPolySavingsReplace strictOnly mode c'
```

### `DPTheory.Paper08.discLapVecAddPMF_pureDP` (`theorem`, L8560)

```lean
theorem DPTheory.Paper08.discLapVecAddPMF_pureDP :
∀ {α : Type u_1} {M : ℕ} {Adj : α → α → Prop} {q : α → Fin M → ℤ} {Δ₁ scale ε : ℝ}
  (hscale : 0 < scale),
  0 ≤ ε →
    scale * Δ₁ ≤ ε →
      (∀ (x y : α), Adj x y → ∑ k, |↑(q x k) - ↑(q y k)| ≤ Δ₁) →
        DPTheory.PureDP (fun x => (DPTheory.Paper08.discLapVecAddPMF q scale hscale x).toMeasure)
          Adj ε
```

### `DPTheory.Paper08.theoremA1_checkpoint_approxDP` (`theorem`, L8646)

```lean
theorem DPTheory.Paper08.theoremA1_checkpoint_approxDP :
∀ {U : Type u_1} [inst : DecidableEq U] {T : ℕ} (mode : DPTheory.Paper08.PresenceMode),
  1 ≤ T →
    ∀ {ε δ β : ℝ},
      0 < ε →
        ε ≤ 1 →
          0 < δ →
            δ < 1 / 2 →
              0 < β →
                β < 1 →
                  ∃ M,
                    DPTheory.Paper08.IsOnlineMech M ∧
                      DPTheory.ProbApproxDP M DPTheory.Paper08.ItemAddRemoveAdj ε δ ∧
                        DPTheory.ProbApproxDP M DPTheory.Paper08.EventAddRemoveAdj ε δ ∧
                          DPTheory.Paper08.HasAddError M mode false
                            (5 * (↑T * Real.log (1 / δ) * Real.log (2 * ↑T / β) / ε ^ 2) ^ (1 / 3) +
                              1)
                            β
```

### `DPTheory.Paper08.theoremA1_checkpoint_pureDP` (`theorem`, L8873)

```lean
theorem DPTheory.Paper08.theoremA1_checkpoint_pureDP :
∀ {U : Type u_1} [inst : DecidableEq U] {T : ℕ} (mode : DPTheory.Paper08.PresenceMode),
  1 ≤ T →
    ∀ {ε β : ℝ},
      0 < ε →
        0 < β →
          β < 1 →
            ∃ M,
              DPTheory.Paper08.IsOnlineMech M ∧
                DPTheory.ProbPureDP M DPTheory.Paper08.ItemAddRemoveAdj ε ∧
                  DPTheory.ProbPureDP M DPTheory.Paper08.EventAddRemoveAdj ε ∧
                    DPTheory.Paper08.HasAddError M mode false
                      (2 * √(↑T * Real.log (↑T / β) / ε) + 2) β
```

### `DPTheory.Paper08.theoremA1_checkpoint_approxDP_replace` (`theorem`, L9077)

```lean
theorem DPTheory.Paper08.theoremA1_checkpoint_approxDP_replace :
∀ {U : Type u_1} [inst : DecidableEq U] {T : ℕ} (mode : DPTheory.Paper08.PresenceMode),
  1 ≤ T →
    ∀ {ε δ β : ℝ},
      0 < ε →
        ε ≤ 1 →
          0 < δ →
            δ < 1 / 2 →
              0 < β →
                β < 1 →
                  ∃ M,
                    DPTheory.Paper08.IsOnlineMech M ∧
                      DPTheory.ProbApproxDP M DPTheory.Paper08.EventReplaceAdj (2 * ε)
                          ((1 + Real.exp ε) * δ) ∧
                        DPTheory.Paper08.HasAddError M mode false
                          (5 * (↑T * Real.log (1 / δ) * Real.log (2 * ↑T / β) / ε ^ 2) ^ (1 / 3) +
                            1)
                          β
```

### `DPTheory.Paper08.theoremA1_checkpoint_pureDP_replace` (`theorem`, L9095)

```lean
theorem DPTheory.Paper08.theoremA1_checkpoint_pureDP_replace :
∀ {U : Type u_1} [inst : DecidableEq U] {T : ℕ} (mode : DPTheory.Paper08.PresenceMode),
  1 ≤ T →
    ∀ {ε β : ℝ},
      0 < ε →
        0 < β →
          β < 1 →
            ∃ M,
              DPTheory.Paper08.IsOnlineMech M ∧
                DPTheory.ProbPureDP M DPTheory.Paper08.EventReplaceAdj (2 * ε) ∧
                  DPTheory.Paper08.HasAddError M mode false (2 * √(↑T * Real.log (↑T / β) / ε) + 2)
                    β
```

## 3. Compiled Non-Vacuity Witnesses (1)

### `DPTheory.Paper08.strictOnly_nonStrict_ignored_witness` (`theorem`, L10304)

```lean
theorem DPTheory.Paper08.strictOnly_nonStrict_ignored_witness :
∀ {ε δ : ℝ},
  0 ≤ ε →
    0 ≤ δ →
      ∃ M,
        DPTheory.ProbApproxDP M (DPTheory.Paper08.ValidEventAddRemoveAdj true) ε δ ∧
          ∀ δ' < 1, ¬DPTheory.ProbApproxDP M DPTheory.Paper08.EventAddRemoveAdj ε δ'
```

## 4. Negative-Control / Anti-Gaming Theorems (3)

### `DPTheory.Paper08.zero_measure_not_probPureDP` (`theorem`, L10293)

```lean
theorem DPTheory.Paper08.zero_measure_not_probPureDP :
∀ {α : Type u_1} {β : Type u_2} [Nonempty α] [inst : MeasurableSpace β] (Adj : α → α → Prop)
  (ε : ℝ), ¬DPTheory.ProbPureDP (fun x => 0) Adj ε
```

### `DPTheory.Paper08.not_coreAdmitsPolySavings_one` (`theorem`, L10352)

```lean
theorem DPTheory.Paper08.not_coreAdmitsPolySavings_one :
∀ (strictOnly : Bool) (mode : DPTheory.Paper08.PresenceMode),
  ¬DPTheory.Paper08.CoreAdmitsPolySavings strictOnly mode 1
```

### `DPTheory.Paper08.clairvoyantMech_not_online` (`theorem`, L10489)

```lean
theorem DPTheory.Paper08.clairvoyantMech_not_online :
∃ M, ¬DPTheory.Paper08.IsOnlineMech M
```

## 5. Index of Remaining Public Declarations (251)

| Line | Kind | Declaration |
|---:|---|---|
| L125 | `def` | `DPTheory.Paper08.instDecidableEqTurnstileEvent` |
| L125 | `def` | `DPTheory.Paper08.instDecidableEqTurnstileEvent.decEq` |
| L125 | `def` | `DPTheory.Paper08.instReprTurnstileEvent` |
| L125 | `def` | `DPTheory.Paper08.instReprTurnstileEvent.repr` |
| L127 | `abbrev` | `DPTheory.Paper08.TurnstileStream` |
| L137 | `def` | `DPTheory.Paper08.instDecidableEqPresenceMode` |
| L137 | `def` | `DPTheory.Paper08.instReprPresenceMode` |
| L137 | `def` | `DPTheory.Paper08.instReprPresenceMode.repr` |
| L139 | `def` | `DPTheory.Paper08.TurnstileEvent.item?` |
| L145 | `def` | `DPTheory.Paper08.deltaEvent` |
| L151 | `def` | `DPTheory.Paper08.activityEvent` |
| L157 | `theorem` | `DPTheory.Paper08.abs_deltaEvent_eq_activityEvent` |
| L164 | `theorem` | `DPTheory.Paper08.deltaEvent_eq_zero_of_ne_item` |
| L175 | `theorem` | `DPTheory.Paper08.activityEvent_eq_zero_of_ne_item` |
| L186 | `def` | `DPTheory.Paper08.mult` |
| L191 | `def` | `DPTheory.Paper08.activity` |
| L195 | `theorem` | `DPTheory.Paper08.mult_zero` |
| L200 | `theorem` | `DPTheory.Paper08.activity_zero` |
| L205 | `theorem` | `DPTheory.Paper08.mult_succ` |
| L222 | `theorem` | `DPTheory.Paper08.activity_succ` |
| L240 | `theorem` | `DPTheory.Paper08.activity_mono` |
| L250 | `theorem` | `DPTheory.Paper08.abs_mult_le_activity` |
| L267 | `def` | `DPTheory.Paper08.presenceBool` |
| L273 | `def` | `DPTheory.Paper08.presenceNat` |
| L277 | `def` | `DPTheory.Paper08.presenceInd` |
| L281 | `theorem` | `DPTheory.Paper08.presenceBool_zero` |
| L285 | `theorem` | `DPTheory.Paper08.presenceNat_zero` |
| L289 | `theorem` | `DPTheory.Paper08.presenceInd_zero` |
| L293 | `theorem` | `DPTheory.Paper08.presenceInd_eq_cast_presenceNat` |
| L298 | `theorem` | `DPTheory.Paper08.presenceNat_le_one` |
| L301 | `def` | `DPTheory.Paper08.activeItems` |
| L310 | `theorem` | `DPTheory.Paper08.mem_activeItems_iff` |
| L337 | `theorem` | `DPTheory.Paper08.activeItems_card_le` |
| L350 | `theorem` | `DPTheory.Paper08.mult_eq_zero_of_not_mem_activeItems` |
| L360 | `theorem` | `DPTheory.Paper08.activity_eq_zero_of_not_mem_activeItems` |
| L370 | `theorem` | `DPTheory.Paper08.sum_activity_le_min` |
| L410 | `theorem` | `DPTheory.Paper08.distinctCount_eq_sum_superset` |
| L418 | `theorem` | `DPTheory.Paper08.distinctCount_zero` |
| L423 | `theorem` | `DPTheory.Paper08.distinctCount_step_change` |
| L471 | `def` | `DPTheory.Paper08.flippancy` |
| L479 | `theorem` | `DPTheory.Paper08.flippancy_le_activity` |
| L497 | `def` | `DPTheory.Paper08.totalFlippancy` |
| L503 | `theorem` | `DPTheory.Paper08.totalFlippancy_le` |
| L509 | `theorem` | `DPTheory.Paper08.sum_abs_distinctCount_change_le_totalFlippancy` |
| L565 | `def` | `DPTheory.Paper08.wipeItem` |
| L577 | `theorem` | `DPTheory.Paper08.itemFullAddRemoveAdj_symm` |
| L584 | `theorem` | `DPTheory.Paper08.itemFullAddRemoveAdj_implies_itemOneSidedAddRemoveAdj` |
| L599 | `theorem` | `DPTheory.Paper08.itemOneSidedAddRemoveAdj_implies_itemAddRemoveAdj` |
| L606 | `theorem` | `DPTheory.Paper08.itemFullAddRemoveAdj_implies_itemAddRemoveAdj` |
| L612 | `theorem` | `DPTheory.Paper08.itemOneSidedAddRemoveAdj_not_implies_full` |
| L642 | `theorem` | `DPTheory.Paper08.itemAddRemoveAdj_not_implies_oneSided` |
| L667 | `theorem` | `DPTheory.Paper08.probPureDP_itemFull_of_itemAddRemove` |
| L676 | `theorem` | `DPTheory.Paper08.eventAddRemoveAdj_refl` |
| L679 | `theorem` | `DPTheory.Paper08.eventAddRemoveAdj_symm` |
| L685 | `theorem` | `DPTheory.Paper08.eventAddRemoveAdj_update_noop` |
| L690 | `theorem` | `DPTheory.Paper08.eventAddRemoveAdj_implies_hammingAdj` |
| L704 | `theorem` | `DPTheory.Paper08.eventReplaceAdj_implies_adjChain_two` |
| L762 | `theorem` | `DPTheory.Paper08.eventAddRemoveAdj_implies_itemAddRemoveAdj` |
| L800 | `theorem` | `DPTheory.Paper08.mult_sub_of_eq_off_one` |
| L813 | `theorem` | `DPTheory.Paper08.activity_diff_of_eq_off_one` |
| L828 | `theorem` | `DPTheory.Paper08.eventAddRemoveAdj_mult_shift` |
| L902 | `theorem` | `DPTheory.Paper08.distinctCount_sensitivity_eventAddRemove` |
| L923 | `theorem` | `DPTheory.Paper08.distinctCount_sensitivity_itemAddRemove` |
| L961 | `theorem` | `DPTheory.Paper08.epsDeltaClose_of_renyiDiv_le` |
| L1085 | `theorem` | `DPTheory.Paper08.zcdp_to_approxDP` |
| L1244 | `theorem` | `DPTheory.Paper08.instIsProbabilityMeasureGaussianVecMech` |
| L1299 | `theorem` | `DPTheory.Paper08.renyiDiv_pi_gaussianReal` |
| L1380 | `theorem` | `DPTheory.Paper08.gaussianVecMech_zcdp` |
| L1423 | `theorem` | `DPTheory.Paper08.hasSubgaussianMGF_gaussianVecMech_coord` |
| L1456 | `theorem` | `DPTheory.Paper08.gaussianVecMech_subset_sum_tail` |
| L1501 | `abbrev` | `DPTheory.Paper08.DyadicNode` |
| L1505 | `def` | `DPTheory.Paper08.dyadicLeft` |
| L1509 | `def` | `DPTheory.Paper08.dyadicRight` |
| L1513 | `def` | `DPTheory.Paper08.dyadicNodeSum` |
| L1517 | `theorem` | `DPTheory.Paper08.dyadicNode_unique_at_level` |
| L1532 | `def` | `DPTheory.Paper08.dyadicPrefixNodesAux` |
| L1545 | `def` | `DPTheory.Paper08.dyadicPrefixNodes` |
| L1549 | `theorem` | `DPTheory.Paper08.dyadicPrefixNodesAux_card_le` |
| L1561 | `theorem` | `DPTheory.Paper08.dyadicPrefixNodes_card_le` |
| L1566 | `theorem` | `DPTheory.Paper08.dyadicPrefixNodesAux_indicator_sum` |
| L1696 | `theorem` | `DPTheory.Paper08.sum_dyadicPrefixNodes_eq_prefixSum` |
| L1713 | `theorem` | `DPTheory.Paper08.dyadicTree_l2_sq_le` |
| L1794 | `theorem` | `DPTheory.Paper08.instIsProbabilityMeasureGaussianBinaryTreeRaw` |
| L1799 | `def` | `DPTheory.Paper08.dyadicTreeToPrefixes` |
| L1804 | `theorem` | `DPTheory.Paper08.measurable_dyadicTreeToPrefixes` |
| L1810 | `theorem` | `DPTheory.Paper08.gaussianBinaryTreeRaw_accuracy` |
| L1903 | `def` | `DPTheory.Paper08.aboveThresholdRule` |
| L1911 | `theorem` | `DPTheory.Paper08.aboveThresholdRule_eq_castSucc_iff` |
| L1961 | `theorem` | `DPTheory.Paper08.aboveThresholdRule_eq_last_iff` |
| L1985 | `theorem` | `DPTheory.Paper08.discLapVecPMF_apply` |
| L2020 | `theorem` | `DPTheory.Paper08.discLapPMF_shift_le` |
| L2043 | `theorem` | `DPTheory.Paper08.aboveThresholdPMF_pureDP` |
| L2277 | `def` | `DPTheory.Paper08.thresholdArray` |
| L2287 | `theorem` | `DPTheory.Paper08.phase2_presence_eq_thresholdArray` |
| L2431 | `theorem` | `DPTheory.Paper08.lemma2_threshold_sensitivity_addRemove` |
| L2474 | `theorem` | `DPTheory.Paper08.lemma2_threshold_sensitivity_replace` |
| L2614 | `theorem` | `DPTheory.Paper08.lemma2_threshold_sensitivity_tsum_addRemove` |
| L2674 | `theorem` | `DPTheory.Paper08.twoPhaseStream_privatePhaseAdj` |
| L2697 | `theorem` | `DPTheory.Paper08.mult_twoPhaseStream_phase1` |
| L2718 | `theorem` | `DPTheory.Paper08.mult_twoPhaseStream_phase2` |
| L2734 | `def` | `DPTheory.Paper08.twoPhaseHighSet` |
| L2740 | `theorem` | `DPTheory.Paper08.twoPhaseHighSet_card_mul_le` |
| L2767 | `theorem` | `DPTheory.Paper08.twoPhase_count_decomp` |
| L2775 | `theorem` | `DPTheory.Paper08.twoPhaseLowCount_eq_sum_sdiff` |
| L2791 | `def` | `DPTheory.Paper08.twoPhaseLowDelta` |
| L2798 | `theorem` | `DPTheory.Paper08.twoPhaseLowDelta_prefix_sum` |
| L2829 | `theorem` | `DPTheory.Paper08.twoPhaseLowDelta_interval_sum` |
| L2869 | `theorem` | `DPTheory.Paper08.twoPhaseLowQuery_l2_sq_le` |
| L3025 | `def` | `DPTheory.Paper08.twoPhaseHighQuerySet` |
| L3032 | `abbrev` | `DPTheory.Paper08.TwoPhaseHighIdx` |
| L3043 | `theorem` | `DPTheory.Paper08.twoPhaseHighQuery_l2_sq_le` |
| L3061 | `def` | `DPTheory.Paper08.twoPhaseHighSlice` |
| L3070 | `theorem` | `DPTheory.Paper08.twoPhaseHighSlice_card` |
| L3080 | `theorem` | `DPTheory.Paper08.sum_twoPhaseHighSlice_eq` |
| L3103 | `def` | `DPTheory.Paper08.twoPhaseThreshold` |
| L3107 | `def` | `DPTheory.Paper08.twoPhaseVarLow` |
| L3113 | `def` | `DPTheory.Paper08.twoPhaseVarHigh` |
| L3118 | `def` | `DPTheory.Paper08.twoPhaseReconstruct` |
| L3126 | `theorem` | `DPTheory.Paper08.measurable_twoPhaseReconstruct` |
| L3153 | `theorem` | `DPTheory.Paper08.instIsProbabilityMeasureTwoPhaseMech` |
| L3177 | `theorem` | `DPTheory.Paper08.clog_add_one_le_four_sqrt` |
| L3734 | `theorem` | `DPTheory.Paper08.validEventAddRemoveAdj_implies_validEventReplaceAdj` |
| L3740 | `theorem` | `DPTheory.Paper08.validEventReplaceAdj_implies_adjChain_two` |
| L3835 | `def` | `DPTheory.Paper08.prefixProj` |
| L3839 | `theorem` | `DPTheory.Paper08.measurable_prefixProj` |
| L3912 | `def` | `DPTheory.Paper08.lazyATRule` |
| L3922 | `theorem` | `DPTheory.Paper08.lazyATRule_eq_last_of_not_mem` |
| L3934 | `theorem` | `DPTheory.Paper08.lazyATRule_eq_castSucc_iff` |
| L3988 | `theorem` | `DPTheory.Paper08.lazyATRule_eq_last_iff` |
| L4007 | `theorem` | `DPTheory.Paper08.lazyATRule_eq_ideal_of_no_zero_halt` |
| L4032 | `theorem` | `DPTheory.Paper08.lazyATPMF_eq_pure_last_of_not_mem` |
| L4048 | `theorem` | `DPTheory.Paper08.discLapVecPMF_coord_tail` |
| L4165 | `theorem` | `DPTheory.Paper08.atNoisePMF_apply` |
| L4179 | `theorem` | `DPTheory.Paper08.lazyATPMF_eq_map_atNoise` |
| L4188 | `theorem` | `DPTheory.Paper08.aboveThresholdPMF_eq_map_atNoise` |
| L4198 | `theorem` | `DPTheory.Paper08.atNoisePMF_bad_le` |
| L4368 | `abbrev` | `DPTheory.Paper08.ActVec` |
| L4372 | `def` | `DPTheory.Paper08.instMeasurableSpaceActVec` |
| L4375 | `theorem` | `DPTheory.Paper08.instDiscreteMeasurableSpaceActVec` |
| L4388 | `theorem` | `DPTheory.Paper08.extendActVec_injective` |
| L4440 | `theorem` | `DPTheory.Paper08.lazyATVector_apply_superset` |
| L4602 | `def` | `DPTheory.Paper08.goodActSet` |
| L4613 | `theorem` | `DPTheory.Paper08.lazyATVector_bad_prob_le` |
| L4870 | `def` | `DPTheory.Paper08.actHeavySet` |
| L4874 | `theorem` | `DPTheory.Paper08.mem_actHeavySet` |
| L4878 | `theorem` | `DPTheory.Paper08.goodActSet_neighbor_props` |
| L4932 | `def` | `DPTheory.Paper08.coreLightInd` |
| L4948 | `theorem` | `DPTheory.Paper08.coreLightCount_zero` |
| L4954 | `theorem` | `DPTheory.Paper08.core_count_decomp_on_good` |
| L4994 | `def` | `DPTheory.Paper08.coreLightDelta` |
| L4999 | `theorem` | `DPTheory.Paper08.coreLightDelta_prefix_sum` |
| L5025 | `theorem` | `DPTheory.Paper08.coreLightDelta_interval_sum` |
| L5054 | `theorem` | `DPTheory.Paper08.coreLightTree_l2_sq_le` |
| L5252 | `def` | `DPTheory.Paper08.instDecidableRelActOrder` |
| L5256 | `theorem` | `DPTheory.Paper08.instIsTransActOrder` |
| L5265 | `theorem` | `DPTheory.Paper08.instAntisymmActOrder` |
| L5274 | `theorem` | `DPTheory.Paper08.instTotalActOrder` |
| L5284 | `def` | `DPTheory.Paper08.truncFin` |
| L5289 | `def` | `DPTheory.Paper08.truncAct` |
| L5296 | `theorem` | `DPTheory.Paper08.truncAct_apply_of_lt` |
| L5301 | `theorem` | `DPTheory.Paper08.truncAct_apply_of_ge` |
| L5307 | `theorem` | `DPTheory.Paper08.mem_actHeavySet_truncAct` |
| L5368 | `def` | `DPTheory.Paper08.slotList` |
| L5372 | `theorem` | `DPTheory.Paper08.mem_slotList` |
| L5376 | `theorem` | `DPTheory.Paper08.slotList_length` |
| L5380 | `theorem` | `DPTheory.Paper08.slotList_nodup` |
| L5384 | `theorem` | `DPTheory.Paper08.slotList_pairwise` |
| L5388 | `theorem` | `DPTheory.Paper08.slotList_eq_truncAct_append` |
| L5428 | `def` | `DPTheory.Paper08.slotOf?` |
| L5437 | `theorem` | `DPTheory.Paper08.slotOf?_eq_none_of_not_mem` |
| L5443 | `theorem` | `DPTheory.Paper08.slotOf?_mem_of_eq_some` |
| L5454 | `theorem` | `DPTheory.Paper08.slotOf?_inj` |
| L5470 | `theorem` | `DPTheory.Paper08.slotOf?_eq_some_of_mem` |
| L5479 | `theorem` | `DPTheory.Paper08.slotOf?_truncAct_eq` |
| L5491 | `def` | `DPTheory.Paper08.unaryBlock` |
| L5505 | `theorem` | `DPTheory.Paper08.unaryBlock_length` |
| L5534 | `theorem` | `DPTheory.Paper08.unaryBlock_delta_sum` |
| L5558 | `theorem` | `DPTheory.Paper08.unaryBlock_take_delta_nonneg` |
| L5593 | `theorem` | `DPTheory.Paper08.listAddRemoveAdj_refl` |
| L5596 | `theorem` | `DPTheory.Paper08.listAddRemoveAdj_append_left` |
| L5635 | `theorem` | `DPTheory.Paper08.listAddRemoveAdj_append_right` |
| L5662 | `theorem` | `DPTheory.Paper08.listAddRemoveAdj_flatMap_one` |
| L5684 | `theorem` | `DPTheory.Paper08.unaryBlock_adj` |
| L5725 | `theorem` | `DPTheory.Paper08.listAddRemoveAdj_to_eventAddRemoveAdj` |
| L5737 | `def` | `DPTheory.Paper08.handoffOp1` |
| L5747 | `def` | `DPTheory.Paper08.handoffOp2` |
| L5773 | `def` | `DPTheory.Paper08.handoffOp1Len` |
| L5781 | `theorem` | `DPTheory.Paper08.handoffOp1_length` |
| L5792 | `theorem` | `DPTheory.Paper08.handoffStepEvents_length` |
| L5811 | `def` | `DPTheory.Paper08.handoffQueryPos` |
| L5817 | `theorem` | `DPTheory.Paper08.handoffPrefixEvents_length` |
| L5825 | `theorem` | `DPTheory.Paper08.handoffQueryPos_pos` |
| L5836 | `theorem` | `DPTheory.Paper08.handoffQueryPos_mono` |
| L5859 | `theorem` | `DPTheory.Paper08.handoffEvents_length_le_card` |
| L5921 | `theorem` | `DPTheory.Paper08.handoffEvents_length_le_three_mul` |
| L5932 | `theorem` | `DPTheory.Paper08.mult_ofList` |
| L5949 | `theorem` | `DPTheory.Paper08.handoffPrefixEvents_delta_sum` |
| L6151 | `theorem` | `DPTheory.Paper08.handoffStream_count_fidelity` |
| L6273 | `theorem` | `DPTheory.Paper08.handoffStream_strict_of_bound` |
| L6369 | `theorem` | `DPTheory.Paper08.handoffStream_strict` |
| L6384 | `theorem` | `DPTheory.Paper08.handoffStream_strict_of_adj` |
| L6399 | `theorem` | `DPTheory.Paper08.handoffStream_eventAddRemoveAdj` |
| L6606 | `theorem` | `DPTheory.Paper08.handoffStepEvents_truncAct_eq` |
| L6675 | `theorem` | `DPTheory.Paper08.handoffQueryPos_truncAct_eq` |
| L6690 | `theorem` | `DPTheory.Paper08.handoffStream_prefix_truncAct_eq` |
| L6801 | `theorem` | `DPTheory.Paper08.lazyATRule_truncFin_eq` |
| L6838 | `theorem` | `DPTheory.Paper08.lazyATPMF_map_truncFin_eq` |
| L6847 | `theorem` | `DPTheory.Paper08.lazyATVector_map_truncAct_eq` |
| L6950 | `def` | `DPTheory.Paper08.coreHeavyExtract` |
| L6960 | `theorem` | `DPTheory.Paper08.measurable_coreHeavyExtract` |
| L6989 | `theorem` | `DPTheory.Paper08.coreLightTreeMech_prefix_eq` |
| L7088 | `theorem` | `DPTheory.Paper08.coreHeavyMech_prefix_eq` |
| L7163 | `theorem` | `DPTheory.Paper08.coreReducedMech_isOnline` |
| L7244 | `theorem` | `DPTheory.Paper08.log_le_rpow_div` |
| L7252 | `theorem` | `DPTheory.Paper08.exp_two_thirds_le_two` |
| L7437 | `theorem` | `DPTheory.Paper08.coreReducedMech_hasAddError` |
| L8280 | `theorem` | `DPTheory.Paper08.admitsPolySavings_iff_replace` |
| L8321 | `theorem` | `DPTheory.Paper08.coreAdmitsPolySavings_iff_replace` |
| L8383 | `theorem` | `DPTheory.Paper08.distinctCount_diff_le_sub` |
| L8421 | `def` | `DPTheory.Paper08.checkpointHold` |
| L8429 | `theorem` | `DPTheory.Paper08.measurable_checkpointHold` |
| L8437 | `theorem` | `DPTheory.Paper08.checkpointHold_error_le` |
| L8485 | `theorem` | `DPTheory.Paper08.distinctCount_prefix_eq` |
| L8515 | `theorem` | `DPTheory.Paper08.checkpointApproxMech_isOnline` |
| L8608 | `theorem` | `DPTheory.Paper08.checkpointPureMech_isProbabilityMeasure` |
| L8618 | `theorem` | `DPTheory.Paper08.checkpointPureMech_isOnline` |
| L9113 | `def` | `DPTheory.Paper08.discLapDeconv` |
| L9120 | `theorem` | `DPTheory.Paper08.discLapWeight_eq_q` |
| L9132 | `theorem` | `DPTheory.Paper08.discLapWeight_three_point` |
| L9176 | `theorem` | `DPTheory.Paper08.discLapDeconv_eq_diff_op` |
| L9217 | `theorem` | `DPTheory.Paper08.theoremD1_1_discLap_deconv_unbiased` |
| L9315 | `theorem` | `DPTheory.Paper08.theoremD1_1_discLap_deconv_variance` |
| L9416 | `theorem` | `DPTheory.Paper08.theoremD1_1_discLap_deconv_variance_exact` |
| L9428 | `theorem` | `DPTheory.Paper08.theoremD1_1_discLap_deconv_variance_theta` |
| L9459 | `theorem` | `DPTheory.Paper08.theoremD1_1_discLap_deconv_variance_tendsto` |
| L9486 | `def` | `DPTheory.Paper08.stepShift` |
| L9490 | `def` | `DPTheory.Paper08.stepShiftEquiv` |
| L9503 | `theorem` | `DPTheory.Paper08.isStepShiftPureDP_iff_pureDP` |
| L9552 | `def` | `DPTheory.Paper08.paritySign` |
| L9556 | `def` | `DPTheory.Paper08.boolSign` |
| L9560 | `def` | `DPTheory.Paper08.toDiffBits` |
| L9566 | `def` | `DPTheory.Paper08.flipBit` |
| L9570 | `def` | `DPTheory.Paper08.prefixChar` |
| L9574 | `theorem` | `DPTheory.Paper08.flipBit_involutive` |
| L9582 | `theorem` | `DPTheory.Paper08.toDiffBits_stepShift` |
| L9624 | `theorem` | `DPTheory.Paper08.paritySign_eq_prefixChar_toDiffBits` |
| L9666 | `theorem` | `DPTheory.Paper08.sq_sub_le_four_sinh_sq_mul` |
| L9704 | `theorem` | `DPTheory.Paper08.sum_prefixChar_mul` |
| L9743 | `theorem` | `DPTheory.Paper08.theoremD1_2_parity_fourier` |
| L10160 | `theorem` | `DPTheory.Paper08.corollaryD2_unconditional_parity` |
| L10511 | `theorem` | `DPTheory.Paper08.isStepShiftPureDP_iid_discLap` |
