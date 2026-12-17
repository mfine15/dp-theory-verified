# Kernel SpecAudit Ledger: `ShuffledBandedFTRL.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/ShuffledBandedFTRL.lean` |
| Module | `DPTheory.Papers.ShuffledBandedFTRL` |
| SHA-256 | `1a90678ac566079102c8d0476c1816df9a90f14f44a4a328704fb9dea71695b9` |
| Line Count | 4,784 |
| Total Local Kernel Declarations | 634 |
| User-Visible Declarations | 372 (372 public, 0 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 1 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 72 / 72 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 2 |
| Negative-Control / Anti-Gaming Theorems | 3 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (75)

### `DPTheory.ShuffledFTRL.hockey` (`def`, L91)

```lean
def DPTheory.ShuffledFTRL.hockey :
{Ω : Type} → [inst : MeasurableSpace Ω] → MeasureTheory.Measure Ω → MeasureTheory.Measure Ω → ℝ → ℝ
:=
fun {Ω} [MeasurableSpace Ω] P Q a => ⨆ S, P.real ↑S - a * Q.real ↑S
```

### `DPTheory.ShuffledFTRL.avg` (`def`, L248)

```lean
def DPTheory.ShuffledFTRL.avg :
{Ω : Type} →
  [inst : MeasurableSpace Ω] →
    {ι : Type} → [Fintype ι] → (ι → MeasureTheory.Measure Ω) → MeasureTheory.Measure Ω
:=
fun {Ω} [MeasurableSpace Ω] {ι} [Fintype ι] μ => (↑(Fintype.card ι))⁻¹ • ∑ i, μ i
```

### `DPTheory.ShuffledFTRL.reveal` (`def`, L278)

```lean
def DPTheory.ShuffledFTRL.reveal :
{Ω : Type} →
  [inst : MeasurableSpace Ω] →
    {ι : Type} →
      [Fintype ι] →
        [inst_2 : MeasurableSpace ι] → (ι → MeasureTheory.Measure Ω) → MeasureTheory.Measure (ι × Ω)
:=
fun {Ω} [MeasurableSpace Ω] {ι} [Fintype ι] [MeasurableSpace ι] μ =>
  DPTheory.ShuffledFTRL.avg fun i => MeasureTheory.Measure.map (Prod.mk i) (μ i)
```

### `DPTheory.ShuffledFTRL.γ` (`abbrev`, L342)

```lean
abbrev DPTheory.ShuffledFTRL.γ :
MeasureTheory.Measure ℝ
:=
ProbabilityTheory.gaussianReal 0 1
```

### `DPTheory.ShuffledFTRL.Y` (`def`, L345)

```lean
def DPTheory.ShuffledFTRL.Y :
ℝ → ℝ → ℝ
:=
fun μ z => Real.exp (μ * z - μ ^ 2 / 2)
```

### `DPTheory.ShuffledFTRL.prof` (`def`, L400)

```lean
def DPTheory.ShuffledFTRL.prof :
ℝ → ℝ → ℝ
:=
fun μ κ => ∫ (z : ℝ), max (DPTheory.ShuffledFTRL.Y μ z - κ) 0 ∂DPTheory.ShuffledFTRL.γ
```

### `DPTheory.ShuffledFTRL.swapX` (`def`, L436)

```lean
def DPTheory.ShuffledFTRL.swapX :
ℝ → ℝ → ℝ → ℝ
:=
fun l μ z =>
  max (DPTheory.ShuffledFTRL.Y μ z - l) 0 - max (l * DPTheory.ShuffledFTRL.Y μ (-z) - 1) 0
```

### `DPTheory.ShuffledFTRL.call` (`def`, L476)

```lean
def DPTheory.ShuffledFTRL.call :
ℝ → ℝ → ℝ → ℝ
:=
fun l μ t => ∫ (z : ℝ), max (DPTheory.ShuffledFTRL.swapX l μ z - t) 0 ∂DPTheory.ShuffledFTRL.γ
```

### `DPTheory.ShuffledFTRL.fairBound` (`def`, L545)

```lean
def DPTheory.ShuffledFTRL.fairBound :
ℝ → ℝ → ℝ → ℝ
:=
fun l μ₁ μ₂ =>
  (∫ (x : ℝ),
      ∫ (y : ℝ),
        max (DPTheory.ShuffledFTRL.swapX l μ₁ x + DPTheory.ShuffledFTRL.swapX l μ₂ y)
          0 ∂DPTheory.ShuffledFTRL.γ ∂DPTheory.ShuffledFTRL.γ) /
    2
```

### `DPTheory.ShuffledFTRL.Below` (`def`, L646)

```lean
def DPTheory.ShuffledFTRL.Below :
{U : Type} →
  [inst : MeasurableSpace U] → MeasureTheory.Measure U → MeasureTheory.Measure U → ℝ → Prop
:=
fun {U} [MeasurableSpace U] A B μ =>
  ∀ (κ : ℝ), 0 ≤ κ → DPTheory.ShuffledFTRL.hockey A B κ ≤ DPTheory.ShuffledFTRL.prof μ κ
```

### `DPTheory.ShuffledFTRL.Drift` (`abbrev`, L824)

```lean
abbrev DPTheory.ShuffledFTRL.Drift :
ℕ → Type → Type
:=
fun K α => (k : Fin K) → α → (Fin ↑k → ℝ) → ℝ
```

### `DPTheory.ShuffledFTRL.law` (`abbrev`, L829)

```lean
abbrev DPTheory.ShuffledFTRL.law :
{α : Type} → (K : ℕ) → DPTheory.ShuffledFTRL.Drift K α → α → MeasureTheory.Measure (Fin K → ℝ)
:=
fun {α} K q x => DPTheory.Paper17.adaptiveGaussKernel 1 K q x
```

### `DPTheory.ShuffledFTRL.pre` (`def`, L892)

```lean
def DPTheory.ShuffledFTRL.pre :
{α : Type} → {j r : ℕ} → DPTheory.ShuffledFTRL.Drift (j + r) α → DPTheory.ShuffledFTRL.Drift j α
:=
fun {α} {j r} q k => q (Fin.castAdd r k)
```

### `DPTheory.ShuffledFTRL.suf` (`def`, L895)

```lean
def DPTheory.ShuffledFTRL.suf :
{α : Type} →
  {j r : ℕ} → DPTheory.ShuffledFTRL.Drift (j + r) α → (Fin j → ℝ) → DPTheory.ShuffledFTRL.Drift r α
:=
fun {α} {j r} q u k x v => q (Fin.natAdd j k) x (Fin.append u v)
```

### `DPTheory.ShuffledFTRL.sufK` (`def`, L910)

```lean
def DPTheory.ShuffledFTRL.sufK :
{α : Type} →
  {j r : ℕ} →
    (q : DPTheory.ShuffledFTRL.Drift (j + r) α) →
      (∀ (k : Fin (j + r)) (z : α), Measurable (q k z)) →
        α → ProbabilityTheory.Kernel (Fin j → ℝ) (Fin r → ℝ)
:=
fun {α} {j r} q hq x =>
  { toFun := fun u => DPTheory.ShuffledFTRL.law r (DPTheory.ShuffledFTRL.suf q u) x,
    measurable' := ⋯ }
```

### `DPTheory.ShuffledFTRL.Query` (`structure`, L1096)

```lean
structure DPTheory.ShuffledFTRL.Query : (T : ℕ) → ℕ → Type → (Fin T → ℝ) → Type where
  .g : {T d : ℕ} →
  {X : Type} →
    {l : Fin T → ℝ} →
      DPTheory.ShuffledFTRL.Query T d X l → (j : Fin T) → X → (Fin (↑j * d) → ℝ) → Fin d → ℝ
  .meas : ∀ {T d : ℕ} {X : Type} {l : Fin T → ℝ} (self : DPTheory.ShuffledFTRL.Query T d X l) (j : Fin T)
  (x : X), Measurable (self.g j x)
  .radius : ∀ {T d : ℕ} {X : Type} {l : Fin T → ℝ} (self : DPTheory.ShuffledFTRL.Query T d X l) (j : Fin T)
  (x : X) (h : Fin (↑j * d) → ℝ), ∑ a, self.g j x h a ^ 2 ≤ (l j / 2) ^ 2
```

### `DPTheory.ShuffledFTRL.clip` (`def`, L1112)

```lean
def DPTheory.ShuffledFTRL.clip :
{k : ℕ} → (n : ℕ) → (Fin k → ℝ) → Fin n → ℝ
:=
fun {k} n h i => if hi : ↑i < k then h ⟨↑i, hi⟩ else 0
```

### `DPTheory.ShuffledFTRL.past` (`def`, L1123)

```lean
def DPTheory.ShuffledFTRL.past :
{T d : ℕ} → (j : Fin T) → (Fin (T * d) → ℝ) → Fin (↑j * d) → ℝ
:=
fun {T d} j y i => y ⟨↑i, ⋯⟩
```

### `DPTheory.ShuffledFTRL.mean` (`def`, L1129)

```lean
def DPTheory.ShuffledFTRL.mean :
{T d : ℕ} →
  {X Slot : Type} →
    [Fintype Slot] →
      Matrix (Fin T) (Fin T) ℝ →
        {l : Fin T → ℝ} →
          DPTheory.ShuffledFTRL.Query T d X l →
            (Slot → Fin T) → DPTheory.ShuffledFTRL.Drift (T * d) (Slot → X)
:=
fun {T d} {X Slot} [Fintype Slot] F {l} Q τ k z h =>
  ∑ u, F k.divNat (τ u) * Q.g (τ u) (z u) (DPTheory.ShuffledFTRL.clip (↑(τ u) * d) h) k.modNat
```

### `DPTheory.ShuffledFTRL.release` (`def`, L1136)

```lean
def DPTheory.ShuffledFTRL.release :
{T d : ℕ} →
  {X Slot : Type} →
    [Fintype Slot] →
      Matrix (Fin T) (Fin T) ℝ →
        {l : Fin T → ℝ} →
          DPTheory.ShuffledFTRL.Query T d X l →
            (Slot → Fin T) → (Slot → X) → MeasureTheory.Measure (Fin (T * d) → ℝ)
:=
fun {T d} {X Slot} [Fintype Slot] F {l} Q τ z =>
  DPTheory.ShuffledFTRL.law (T * d) (DPTheory.ShuffledFTRL.mean F Q τ) z
```

### `DPTheory.ShuffledFTRL.Banded` (`def`, L1151)

```lean
def DPTheory.ShuffledFTRL.Banded :
{T : ℕ} → ℕ → Matrix (Fin T) (Fin T) ℝ → Prop
:=
fun {T} b F => ∀ (t j : Fin T), F t j ≠ 0 → ↑j ≤ ↑t ∧ ↑t < ↑j + b
```

### `DPTheory.ShuffledFTRL.hidden` (`def`, L1342)

```lean
def DPTheory.ShuffledFTRL.hidden :
{T d n : ℕ} →
  {X Slot : Type} →
    [Fintype Slot] →
      [DecidableEq Slot] →
        {l : Fin T → ℝ} →
          Matrix (Fin T) (Fin T) ℝ →
            DPTheory.ShuffledFTRL.Query T d X l →
              (Slot → Fin T) → (Fin n → X) → MeasureTheory.Measure (Fin (T * d) → ℝ)
:=
fun {T d n} {X Slot} [Fintype Slot] [DecidableEq Slot] {l} F Q τ x =>
  DPTheory.ShuffledFTRL.avg fun ω => DPTheory.ShuffledFTRL.release F Q τ (x ∘ ⇑ω.symm)
```

### `DPTheory.ShuffledFTRL.disclosed` (`def`, L1348)

```lean
def DPTheory.ShuffledFTRL.disclosed :
{T d n : ℕ} →
  {X Slot : Type} →
    [Fintype Slot] →
      [DecidableEq Slot] →
        {l : Fin T → ℝ} →
          Matrix (Fin T) (Fin T) ℝ →
            DPTheory.ShuffledFTRL.Query T d X l →
              (Slot → Fin T) →
                (Fin n → X) → MeasureTheory.Measure ((Fin n ≃ Slot) × (Fin (T * d) → ℝ))
:=
fun {T d n} {X Slot} [Fintype Slot] [DecidableEq Slot] {l} F Q τ x =>
  DPTheory.ShuffledFTRL.reveal fun ω => DPTheory.ShuffledFTRL.release F Q τ (x ∘ ⇑ω.symm)
```

### `DPTheory.ShuffledFTRL.slotBound` (`def`, L1359)

```lean
def DPTheory.ShuffledFTRL.slotBound :
{T : ℕ} →
  {Slot : Type} → [DecidableEq Slot] → ℝ → (Fin T → ℝ) → (Slot → Fin T) → (Slot → Slot) → Slot → ℝ
:=
fun {T} {Slot} [DecidableEq Slot] lam μ τ σ u =>
  if σ u = u then DPTheory.ShuffledFTRL.prof (μ (τ u)) lam
  else DPTheory.ShuffledFTRL.fairBound lam (μ (τ u)) (μ (τ (σ u)))
```

### `DPTheory.ShuffledFTRL.residuePair` (`def`, L1477)

```lean
def DPTheory.ShuffledFTRL.residuePair :
{T : ℕ} → ℕ → Fin T → Fin T
:=
fun {T} b j => if ↑j / b % 2 = 0 then if h : ↑j + b < T then ⟨↑j + b, h⟩ else j else ⟨↑j - b, ⋯⟩
```

### `DPTheory.ShuffledFTRL.batch` (`abbrev`, L1514)

```lean
abbrev DPTheory.ShuffledFTRL.batch :
(T B : ℕ) → Fin T × Fin B → Fin T
:=
fun T B => Prod.fst
```

### `DPTheory.ShuffledFTRL.halfPair` (`def`, L1542)

```lean
def DPTheory.ShuffledFTRL.halfPair :
(k : ℕ) → Fin (2 * k) → Fin (2 * k)
:=
fun k j => if h : ↑j < k then ⟨↑j + k, ⋯⟩ else ⟨↑j - k, ⋯⟩
```

### `DPTheory.ShuffledFTRL.Dominated` (`def`, L1631)

```lean
def DPTheory.ShuffledFTRL.Dominated :
{Ω Ξ : Type} →
  [inst : MeasurableSpace Ω] →
    [inst_1 : MeasurableSpace Ξ] →
      MeasureTheory.Measure Ω →
        MeasureTheory.Measure Ω → MeasureTheory.Measure Ξ → MeasureTheory.Measure Ξ → Prop
:=
fun {Ω Ξ} [MeasurableSpace Ω] [MeasurableSpace Ξ] P Q U V =>
  ∀ (a : ℝ), 0 ≤ a → DPTheory.ShuffledFTRL.hockey P Q a ≤ DPTheory.ShuffledFTRL.hockey U V a
```

### `DPTheory.ShuffledFTRL.dens` (`def`, L1635)

```lean
def DPTheory.ShuffledFTRL.dens :
{Ω : Type} → [inst : MeasurableSpace Ω] → MeasureTheory.Measure Ω → MeasureTheory.Measure Ω → Ω → ℝ
:=
fun {Ω} [MeasurableSpace Ω] P ρ x => (P.rnDeriv ρ x).toReal
```

### `DPTheory.ShuffledFTRL.value` (`def`, L1648)

```lean
def DPTheory.ShuffledFTRL.value :
{Ω : Type} →
  [inst : MeasurableSpace Ω] → MeasureTheory.Measure Ω → MeasureTheory.Measure Ω → ℝ → ℝ → ℝ
:=
fun {Ω} [MeasurableSpace Ω] P Q a c =>
  ∫ (x : Ω),
    max (a * DPTheory.ShuffledFTRL.dens P (P + Q) x - c * DPTheory.ShuffledFTRL.dens Q (P + Q) x)
      0 ∂(P + Q)
```

### `DPTheory.ShuffledFTRL.Chord` (`structure`, L1915)

```lean
structure DPTheory.ShuffledFTRL.Chord : ℕ → Type where
  .node : {N : ℕ} → DPTheory.ShuffledFTRL.Chord N → Fin N → ℝ
  .q : {N : ℕ} → DPTheory.ShuffledFTRL.Chord N → Fin N → ℝ
  .top : {N : ℕ} → DPTheory.ShuffledFTRL.Chord N → ℝ
  .node_nonneg : ∀ {N : ℕ} (self : DPTheory.ShuffledFTRL.Chord N) (i : Fin N), 0 ≤ self.node i
  .q_nonneg : ∀ {N : ℕ} (self : DPTheory.ShuffledFTRL.Chord N) (i : Fin N), 0 ≤ self.q i
  .top_nonneg : ∀ {N : ℕ} (self : DPTheory.ShuffledFTRL.Chord N), 0 ≤ self.top
  .null_mass : ∀ {N : ℕ} (self : DPTheory.ShuffledFTRL.Chord N), ∑ i, self.q i ≤ 1
  .alt_mass : ∀ {N : ℕ} (self : DPTheory.ShuffledFTRL.Chord N), self.top + ∑ i, self.node i * self.q i = 1
```

### `DPTheory.ShuffledFTRL.Chord.curve` (`def`, L1931)

```lean
def DPTheory.ShuffledFTRL.Chord.curve :
{N : ℕ} → DPTheory.ShuffledFTRL.Chord N → ℝ → ℝ
:=
fun {N} c a => c.top + ∑ i, c.q i * max (c.node i - a) 0
```

### `DPTheory.ShuffledFTRL.Chord.Atom` (`abbrev`, L1934)

```lean
abbrev DPTheory.ShuffledFTRL.Chord.Atom :
ℕ → Type
:=
fun N => Fin N ⊕ Bool
```

### `DPTheory.ShuffledFTRL.Chord.altW` (`def`, L1941)

```lean
def DPTheory.ShuffledFTRL.Chord.altW :
{N : ℕ} → DPTheory.ShuffledFTRL.Chord N → DPTheory.ShuffledFTRL.Chord.Atom N → ℝ
:=
fun {N} c => Sum.elim (fun i => c.node i * c.q i) fun b => if b = true then c.top else 0
```

### `DPTheory.ShuffledFTRL.Chord.nullW` (`def`, L1942)

```lean
def DPTheory.ShuffledFTRL.Chord.nullW :
{N : ℕ} → DPTheory.ShuffledFTRL.Chord N → DPTheory.ShuffledFTRL.Chord.Atom N → ℝ
:=
fun {N} c => Sum.elim c.q fun b => if b = true then 0 else 1 - ∑ i, c.q i
```

### `DPTheory.ShuffledFTRL.Chord.law` (`def`, L1963)

```lean
def DPTheory.ShuffledFTRL.Chord.law :
{N : ℕ} →
  (DPTheory.ShuffledFTRL.Chord.Atom N → ℝ) →
    MeasureTheory.Measure (DPTheory.ShuffledFTRL.Chord.Atom N)
:=
fun {N} w => ∑ s, ENNReal.ofReal (w s) • MeasureTheory.Measure.dirac s
```

### `DPTheory.ShuffledFTRL.Chord.tail` (`def`, L2081)

```lean
def DPTheory.ShuffledFTRL.Chord.tail :
{N : ℕ} → DPTheory.ShuffledFTRL.Chord N → ℕ → ℝ → ℝ
:=
fun {N} c E a => ∑ s, max (∏ j, c.altW (s j) - a * ∏ j, c.nullW (s j)) 0
```

### `DPTheory.ShuffledFTRL.Program` (`structure`, L2173)

```lean
structure DPTheory.ShuffledFTRL.Program : (H : Type) → [MeasurableSpace H] → (T : ℕ) → ℕ → Type → (Fin T → ℝ) → Type where
  .ask : {H : Type} →
  [inst : MeasurableSpace H] →
    {T d : ℕ} →
      {X : Type} →
        {l : Fin T → ℝ} →
          DPTheory.ShuffledFTRL.Program H T d X l →
            (e : ℕ) → (Fin e → H) → DPTheory.ShuffledFTRL.Query T d X l
  .joint : ∀ {H : Type} [inst : MeasurableSpace H] {T d : ℕ} {X : Type} {l : Fin T → ℝ}
  (self : DPTheory.ShuffledFTRL.Program H T d X l) (e : ℕ) (j : Fin T) (x : X),
  Measurable fun p => (self.ask e p.1).g j x p.2
```

### `DPTheory.ShuffledFTRL.hiddenK` (`def`, L2198)

```lean
def DPTheory.ShuffledFTRL.hiddenK :
{T d n : ℕ} →
  {X Slot : Type} →
    [Fintype Slot] →
      [DecidableEq Slot] →
        {l : Fin T → ℝ} →
          (ℕ → Matrix (Fin T) (Fin T) ℝ) →
            DPTheory.ShuffledFTRL.Program (Fin (T * d) → ℝ) T d X l →
              (Slot → Fin T) →
                (e : ℕ) →
                  (Fin n → X) → ProbabilityTheory.Kernel (Fin e → Fin (T * d) → ℝ) (Fin (T * d) → ℝ)
:=
fun {T d n} {X Slot} [Fintype Slot] [DecidableEq Slot] {l} F A τ e x =>
  { toFun := fun w => DPTheory.ShuffledFTRL.hidden (F e) (A.ask e w) τ x, measurable' := ⋯ }
```

### `DPTheory.ShuffledFTRL.epochs` (`def`, L2209)

```lean
def DPTheory.ShuffledFTRL.epochs :
{T d n : ℕ} →
  {X Slot : Type} →
    [Fintype Slot] →
      [DecidableEq Slot] →
        {l : Fin T → ℝ} →
          (ℕ → Matrix (Fin T) (Fin T) ℝ) →
            DPTheory.ShuffledFTRL.Program (Fin (T * d) → ℝ) T d X l →
              (Slot → Fin T) →
                [Nonempty (Fin n ≃ Slot)] →
                  (E : ℕ) → (Fin n → X) → MeasureTheory.Measure (Fin E → Fin (T * d) → ℝ)
:=
fun {T d n} {X Slot} [Fintype Slot] [DecidableEq Slot] {l} F A τ [Nonempty (Fin n ≃ Slot)] E x =>
  DPTheory.adaptivePi (DPTheory.ShuffledFTRL.hiddenK F A τ) E x
```

### `DPTheory.ShuffledFTRL.crit` (`def`, L2475)

```lean
def DPTheory.ShuffledFTRL.crit :
ℝ → ℝ → ℝ
:=
fun ε q => if h : ∃ z, 0 < z ∧ DPTheory.ShuffledFTRL.prof (√z) (Real.exp ε) = q then h.choose else 0
```

### `DPTheory.ShuffledFTRL.errorSq` (`def`, L2500)

```lean
def DPTheory.ShuffledFTRL.errorSq :
{ι : Type} → [Fintype ι] → [DecidableEq ι] → Matrix ι ι ℝ → Matrix ι ι ℝ → ℝ
:=
fun {ι} [Fintype ι] [DecidableEq ι] A F => ∑ s, ∑ t, (A * F⁻¹) s t ^ 2
```

### `DPTheory.ShuffledFTRL.time` (`def`, L2614)

```lean
def DPTheory.ShuffledFTRL.time :
{E m : ℕ} → Fin E × Fin m → Fin (E * m)
:=
fun {E m} p => finProdFinEquiv p
```

### `DPTheory.ShuffledFTRL.slotTime` (`abbrev`, L2624)

```lean
abbrev DPTheory.ShuffledFTRL.slotTime :
(E m B : ℕ) → Fin E × Fin m × Fin B → Fin (E * m)
:=
fun E m B u => DPTheory.ShuffledFTRL.time (u.1, u.2.1)
```

### `DPTheory.ShuffledFTRL.run` (`def`, L2627)

```lean
def DPTheory.ShuffledFTRL.run :
{E m B n d : ℕ} →
  {X : Type} →
    Matrix (Fin (E * m)) (Fin (E * m)) ℝ →
      (DPTheory.ShuffledFTRL.Query (E * m) d X fun x => 1) →
        (Fin E → Fin n ≃ Fin m × Fin B) → (Fin n → X) → MeasureTheory.Measure (Fin (E * m * d) → ℝ)
:=
fun {E m B n d} {X} F Q ω x =>
  DPTheory.ShuffledFTRL.release F Q (DPTheory.ShuffledFTRL.slotTime E m B) fun u =>
    x ((ω u.1).symm u.2)
```

### `DPTheory.ShuffledFTRL.fixedOrder` (`def`, L2636)

```lean
def DPTheory.ShuffledFTRL.fixedOrder :
{E m B n d : ℕ} →
  {X : Type} →
    Matrix (Fin (E * m)) (Fin (E * m)) ℝ →
      (DPTheory.ShuffledFTRL.Query (E * m) d X fun x => 1) →
        Fin n ≃ Fin m × Fin B → (Fin n → X) → MeasureTheory.Measure (Fin (E * m * d) → ℝ)
:=
fun {E m B n d} {X} F Q o x => DPTheory.ShuffledFTRL.run F Q (fun x => o) x
```

### `DPTheory.ShuffledFTRL.publicOrder` (`def`, L2641)

```lean
def DPTheory.ShuffledFTRL.publicOrder :
{E m B n d : ℕ} →
  {X : Type} →
    Matrix (Fin (E * m)) (Fin (E * m)) ℝ →
      (DPTheory.ShuffledFTRL.Query (E * m) d X fun x => 1) →
        (Fin n → X) →
          MeasureTheory.Measure ((Fin E → Fin n ≃ Fin m × Fin B) × (Fin (E * m * d) → ℝ))
:=
fun {E m B n d} {X} F Q x => DPTheory.ShuffledFTRL.reveal fun ω => DPTheory.ShuffledFTRL.run F Q ω x
```

### `DPTheory.ShuffledFTRL.hiddenOrder` (`def`, L2646)

```lean
def DPTheory.ShuffledFTRL.hiddenOrder :
{E m n d : ℕ} →
  {X : Type} →
    ℕ →
      Matrix (Fin (E * m)) (Fin (E * m)) ℝ →
        (DPTheory.ShuffledFTRL.Query (E * m) d X fun x => 1) →
          (Fin n → X) → MeasureTheory.Measure (Fin (E * m * d) → ℝ)
:=
fun {E m n d} {X} B F Q x => DPTheory.ShuffledFTRL.avg fun ω => DPTheory.ShuffledFTRL.run F Q ω x
```

### `DPTheory.ShuffledFTRL.probe` (`def`, L2651)

```lean
def DPTheory.ShuffledFTRL.probe :
{E m d : ℕ} →
  {X : Type} →
    E ≤ d →
      (X → Bool) →
        (w : Fin (E * m) → ℝ) →
          (∀ (i : Fin (E * m)), w i ^ 2 ≤ 1) → DPTheory.ShuffledFTRL.Query (E * m) d X fun x => 1
:=
fun {E m d} {X} hd ρ w hw =>
  {
    g := fun t x x_1 a =>
      if a = Fin.castLE hd t.divNat then w t * if ρ x = true then 1 / 2 else -(1 / 2) else 0,
    meas := ⋯, radius := ⋯ }
```

### `DPTheory.ShuffledFTRL.pathDrift` (`def`, L2666)

```lean
def DPTheory.ShuffledFTRL.pathDrift :
{E m d : ℕ} →
  ℕ →
    E ≤ d →
      Matrix (Fin (E * m)) (Fin (E * m)) ℝ →
        (Fin (E * m) → ℝ) → DPTheory.ShuffledFTRL.Drift (E * m * d) (Option (Fin E → Fin m))
:=
fun {E m d} B hd F w k o x =>
  (∑ u,
      F k.divNat (DPTheory.ShuffledFTRL.slotTime E m B u) *
        if k.modNat = Fin.castLE hd u.1 then w (DPTheory.ShuffledFTRL.slotTime E m B u) * -(1 / 2)
        else 0) +
    o.elim 0 fun S =>
      ∑ e,
        if k.modNat = Fin.castLE hd e then
          F k.divNat (DPTheory.ShuffledFTRL.time (e, S e)) * w (DPTheory.ShuffledFTRL.time (e, S e))
        else 0
```

### `DPTheory.ShuffledFTRL.path` (`abbrev`, L2675)

```lean
abbrev DPTheory.ShuffledFTRL.path :
{E m B n : ℕ} → (Fin E → Fin n ≃ Fin m × Fin B) → Fin n → Fin E → Fin m
:=
fun {E m B n} ω r e => ((ω e) r).1
```

### `DPTheory.ShuffledFTRL.shiftSq` (`def`, L2724)

```lean
def DPTheory.ShuffledFTRL.shiftSq :
{E m : ℕ} → Matrix (Fin (E * m)) (Fin (E * m)) ℝ → (Fin (E * m) → ℝ) → (Fin E → Fin m) → ℝ
:=
fun {E m} F w S =>
  ∑ e,
    w (DPTheory.ShuffledFTRL.time (e, S e)) ^ 2 *
      (F.transpose * F) (DPTheory.ShuffledFTRL.time (e, S e)) (DPTheory.ShuffledFTRL.time (e, S e))
```

### `DPTheory.ShuffledFTRL.conj` (`def`, L2952)

```lean
def DPTheory.ShuffledFTRL.conj :
ℝ → ℝ → ℝ → ℝ → ℝ
:=
fun ε τ M y => ⨆ x, y * ↑x - τ * DPTheory.ShuffledFTRL.prof (√↑x) (Real.exp ε)
```

### `DPTheory.ShuffledFTRL.slope` (`def`, L3254)

```lean
def DPTheory.ShuffledFTRL.slope :
ℝ → ℝ → ℝ
:=
fun a x => DPTheory.Paper17.stdNormalPDF (√x / 2 - a / √x) / (2 * √x)
```

### `DPTheory.ShuffledFTRL.inflection` (`def`, L3300)

```lean
def DPTheory.ShuffledFTRL.inflection :
ℝ → ℝ
:=
fun a => 2 * (√(1 + a ^ 2) - 1)
```

### `DPTheory.ShuffledFTRL.overlap` (`def`, L3470)

```lean
def DPTheory.ShuffledFTRL.overlap :
ℕ → ℝ → ℝ
:=
fun b g => max (1 - g / ↑b) 0
```

### `DPTheory.ShuffledFTRL.totalOverlap` (`def`, L3508)

```lean
def DPTheory.ShuffledFTRL.totalOverlap :
ℕ → ℕ → ℕ → (ℕ → ℕ) → ℝ
:=
fun m b n S => ∑ e ∈ Finset.range n, DPTheory.ShuffledFTRL.overlap b (↑m + ↑(S (e + 1)) - ↑(S e))
```

### `DPTheory.ShuffledFTRL.vConst` (`def`, L3578)

```lean
def DPTheory.ShuffledFTRL.vConst :
ℝ → ℝ
:=
fun s => 2 * (Real.exp s - Real.exp (s / 2))
```

### `DPTheory.ShuffledFTRL.kConst` (`def`, L3580)

```lean
def DPTheory.ShuffledFTRL.kConst :
ℝ → ℝ
:=
fun s => Real.exp (6 * s) - 4 * Real.exp (3 * s) + 6 * Real.exp s - 3
```

### `DPTheory.ShuffledFTRL.uConst` (`def`, L3581)

```lean
def DPTheory.ShuffledFTRL.uConst :
ℕ → ℝ → ℝ
:=
fun k s =>
  (Real.exp s - 1 + (↑k - 1) * Real.exp s * DPTheory.ShuffledFTRL.vConst s) / ↑k ^ 2 +
    3 * √(DPTheory.ShuffledFTRL.kConst s) * (1 + 4 * (↑k - 1) * Real.exp (3 * s)) *
        √(Real.exp (6 * s) - 1) /
      ↑k ^ 2
```

### `DPTheory.ShuffledFTRL.signQuery` (`def`, L3645)

```lean
def DPTheory.ShuffledFTRL.signQuery :
(T : ℕ) → DPTheory.ShuffledFTRL.Query T 1 Bool fun x => 1
:=
fun T =>
  {
    g := fun x x_1 h x_2 =>
      (if 0 ≤ ∑ i, h i then 1 else -1) * if x_1 = true then 1 / 2 else -(1 / 2),
    meas := ⋯, radius := ⋯ }
```

### `DPTheory.ShuffledFTRL.F4` (`def`, L3736)

```lean
def DPTheory.ShuffledFTRL.F4 :
Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ
:=
!![3 / 5, 0, 0, 0; 4 / 5, 3 / 5, 0, 0; 0, 4 / 5, 3 / 5, 0; 0, 0, 4 / 5, 1]
```

### `DPTheory.ShuffledFTRL.x4` (`def`, L3758)

```lean
def DPTheory.ShuffledFTRL.x4 :
Fin 4 → Bool
:=
![true, false, true, false]
```

### `DPTheory.ShuffledFTRL.x4'` (`def`, L3760)

```lean
def DPTheory.ShuffledFTRL.x4' :
Fin 4 → Bool
:=
![false, false, true, false]
```

### `DPTheory.ShuffledFTRL.labelQuery` (`def`, L3802)

```lean
def DPTheory.ShuffledFTRL.labelQuery :
(T : ℕ) → DPTheory.ShuffledFTRL.Query T 1 Bool fun x => 1
:=
fun T =>
  { g := fun x x_1 x_2 x_3 => if x_1 = true then 1 / 2 else -(1 / 2), meas := ⋯, radius := ⋯ }
```

### `DPTheory.ShuffledFTRL.spike` (`def`, L3943)

```lean
def DPTheory.ShuffledFTRL.spike :
{T d : ℕ} → {X : Type} → 0 < d → (X → Bool) → Fin T → DPTheory.ShuffledFTRL.Query T d X fun x => 1
:=
fun {T d} {X} hd ρ j =>
  {
    g := fun t x x_1 a =>
      if t = j then if a = ⟨0, hd⟩ then if ρ x = true then 1 / 2 else -(1 / 2) else 0 else 0,
    meas := ⋯, radius := ⋯ }
```

### `DPTheory.ShuffledFTRL.spikeDrift` (`def`, L3951)

```lean
def DPTheory.ShuffledFTRL.spikeDrift :
{T d : ℕ} → 0 < d → Matrix (Fin T) (Fin T) ℝ → Fin T → DPTheory.ShuffledFTRL.Drift (T * d) ℝ
:=
fun {T d} hd F j k v x => if k.modNat = ⟨0, hd⟩ then F k.divNat j * v else 0
```

### `DPTheory.ShuffledFTRL.M8` (`def`, L4251)

```lean
def DPTheory.ShuffledFTRL.M8 :
Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℤ
:=
!![35, 0, 0, 0, 0, 0, 0, 0;
  24, 39, 0, 0, 0, 0, 0, 0;
  16, 20, 40, 0, 0, 0, 0, 0;
  21, 24, 30, 50, 0, 0, 0, 0;
  0, 0, 0, 0, 41, 0, 0, 0;
  0, 0, 0, 0, 23, 44, 0, 0;
  0, 0, 0, 0, 15, 21, 47, 0;
  0, 0, 0, 0, 8, 11, 17, 50]
```

### `DPTheory.ShuffledFTRL.N8` (`def`, L4257)

```lean
def DPTheory.ShuffledFTRL.N8 :
Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℤ
:=
!![33067320, 0, 0, 0, 0, 0, 0, 0;
  -20349120, 29675800, 0, 0, 0, 0, 0, 0;
  -3052368, -14837900, 28933905, 0, 0, 0, 0, 0;
  -2289276, -5341644, -17360343, 23147124, 0, 0, 0, 0;
  0, 0, 0, 0, 28228200, 0, 0, 0;
  0, 0, 0, 0, -14755650, 26303550, 0, 0;
  0, 0, 0, 0, -2416050, -11752650, 24624600, 0;
  0, 0, 0, 0, -448812, -1790880, -8372364, 23147124]
```

### `DPTheory.ShuffledFTRL.P8` (`def`, L4265)

```lean
def DPTheory.ShuffledFTRL.P8 :
Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℤ
:=
fun t j => if j ≤ t then 1 else 0
```

### `DPTheory.ShuffledFTRL.prefix8` (`def`, L4267)

```lean
def DPTheory.ShuffledFTRL.prefix8 :
Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℝ
:=
DPTheory.ShuffledFTRL.P8.map ⇑(Int.castRingHom ℝ)
```

### `DPTheory.ShuffledFTRL.F8` (`def`, L4273)

```lean
def DPTheory.ShuffledFTRL.F8 :
Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℝ
:=
(19 / 625) • DPTheory.ShuffledFTRL.M8.map ⇑(Int.castRingHom ℝ)
```

### `DPTheory.ShuffledFTRL.again` (`def`, L4437)

```lean
def DPTheory.ShuffledFTRL.again :
ℝ → (ℝ → ℝ) → ℝ → ℝ
:=
fun μ g lam =>
  ∫ (t : ℝ),
    DPTheory.ShuffledFTRL.Y μ t * g (lam / DPTheory.ShuffledFTRL.Y μ t) ∂DPTheory.ShuffledFTRL.γ
```

### `DPTheory.ShuffledFTRL.Curve` (`structure`, L4444)

```lean
structure DPTheory.ShuffledFTRL.Curve : (ℝ → ℝ) → Prop where
  .anti : ∀ {g : ℝ → ℝ}, DPTheory.ShuffledFTRL.Curve g → AntitoneOn g (Set.Ioi 0)
  .nonneg : ∀ {g : ℝ → ℝ}, DPTheory.ShuffledFTRL.Curve g → ∀ (a : ℝ), 0 < a → 0 ≤ g a
  .le_one : ∀ {g : ℝ → ℝ}, DPTheory.ShuffledFTRL.Curve g → ∀ (a : ℝ), 0 < a → g a ≤ 1
```

### `DPTheory.ShuffledFTRL.multi` (`def`, L4553)

```lean
def DPTheory.ShuffledFTRL.multi :
ℝ → ℕ → ℝ → ℝ
:=
fun μ x => Nat.brecOn (motive := fun x => ℝ → ℝ) x (DPTheory.ShuffledFTRL.multi._f μ)
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (289)

### `DPTheory.ShuffledFTRL.hockey_bdd` (`theorem`, L98)

```lean
theorem DPTheory.ShuffledFTRL.hockey_bdd :
∀ {Ω : Type} [inst : MeasurableSpace Ω] (P Q : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q] (a : ℝ),
  BddAbove (Set.range fun S => P.real ↑S - a * Q.real ↑S)
```

### `DPTheory.ShuffledFTRL.le_hockey` (`theorem`, L109)

```lean
theorem DPTheory.ShuffledFTRL.le_hockey :
∀ {Ω : Type} [inst : MeasurableSpace Ω] (P Q : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q] (a : ℝ) {S : Set Ω},
  MeasurableSet S → P.real S - a * Q.real S ≤ DPTheory.ShuffledFTRL.hockey P Q a
```

### `DPTheory.ShuffledFTRL.hockey_le` (`theorem`, L114)

```lean
theorem DPTheory.ShuffledFTRL.hockey_le :
∀ {Ω : Type} [inst : MeasurableSpace Ω] (P Q : MeasureTheory.Measure Ω) {a c : ℝ},
  (∀ (S : Set Ω), MeasurableSet S → P.real S - a * Q.real S ≤ c) →
    DPTheory.ShuffledFTRL.hockey P Q a ≤ c
```

### `DPTheory.ShuffledFTRL.hockey_nonneg` (`theorem`, L119)

```lean
theorem DPTheory.ShuffledFTRL.hockey_nonneg :
∀ {Ω : Type} [inst : MeasurableSpace Ω] (P Q : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q] (a : ℝ),
  0 ≤ DPTheory.ShuffledFTRL.hockey P Q a
```

### `DPTheory.ShuffledFTRL.one_sub_le_hockey` (`theorem`, L122)

```lean
theorem DPTheory.ShuffledFTRL.one_sub_le_hockey :
∀ {Ω : Type} [inst : MeasurableSpace Ω] (P Q : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q] (a : ℝ),
  1 - a ≤ DPTheory.ShuffledFTRL.hockey P Q a
```

### `DPTheory.ShuffledFTRL.hockey_le_one` (`theorem`, L126)

```lean
theorem DPTheory.ShuffledFTRL.hockey_le_one :
∀ {Ω : Type} [inst : MeasurableSpace Ω] (P Q : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure P] {a : ℝ}, 0 ≤ a → DPTheory.ShuffledFTRL.hockey P Q a ≤ 1
```

### `DPTheory.ShuffledFTRL.hockey_zero` (`theorem`, L131)

```lean
theorem DPTheory.ShuffledFTRL.hockey_zero :
∀ {Ω : Type} [inst : MeasurableSpace Ω] (P Q : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q],
  DPTheory.ShuffledFTRL.hockey P Q 0 = 1
```

### `DPTheory.ShuffledFTRL.hockey_antitone` (`theorem`, L134)

```lean
theorem DPTheory.ShuffledFTRL.hockey_antitone :
∀ {Ω : Type} [inst : MeasurableSpace Ω] (P Q : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q],
  Antitone (DPTheory.ShuffledFTRL.hockey P Q)
```

### `DPTheory.ShuffledFTRL.hockey_convexOn` (`theorem`, L139)

```lean
theorem DPTheory.ShuffledFTRL.hockey_convexOn :
∀ {Ω : Type} [inst : MeasurableSpace Ω] (P Q : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q],
  ConvexOn ℝ Set.univ (DPTheory.ShuffledFTRL.hockey P Q)
```

### `DPTheory.ShuffledFTRL.hockey_reverse` (`theorem`, L148)

```lean
theorem DPTheory.ShuffledFTRL.hockey_reverse :
∀ {Ω : Type} [inst : MeasurableSpace Ω] (P Q : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q] {a : ℝ},
  0 < a → DPTheory.ShuffledFTRL.hockey P Q a = 1 - a + a * DPTheory.ShuffledFTRL.hockey Q P a⁻¹
```

### `DPTheory.ShuffledFTRL.hockey_iff` (`theorem`, L168)

```lean
theorem DPTheory.ShuffledFTRL.hockey_iff :
∀ {Ω : Type} [inst : MeasurableSpace Ω] (P Q : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q] {ε δ : ℝ},
  0 ≤ δ → (DPTheory.ShuffledFTRL.hockey P Q (Real.exp ε) ≤ δ ↔ DPTheory.EpsDeltaClose P Q ε δ)
```

### `DPTheory.ShuffledFTRL.probApproxDP_iff_hockey` (`theorem`, L181)

```lean
theorem DPTheory.ShuffledFTRL.probApproxDP_iff_hockey :
∀ {Ω : Type} [inst : MeasurableSpace Ω] {X : Type} {M : X → MeasureTheory.Measure Ω}
  {Adj : X → X → Prop},
  (∀ (x : X), MeasureTheory.IsProbabilityMeasure (M x)) →
    ∀ {ε δ : ℝ},
      0 ≤ ε →
        0 ≤ δ →
          (DPTheory.ProbApproxDP M Adj ε δ ↔
            ∀ (x y : X), Adj x y → DPTheory.ShuffledFTRL.hockey (M x) (M y) (Real.exp ε) ≤ δ)
```

### `DPTheory.ShuffledFTRL.hockey_eq_gap` (`theorem`, L188)

```lean
theorem DPTheory.ShuffledFTRL.hockey_eq_gap :
∀ {Ω : Type} [inst : MeasurableSpace Ω] (P Q : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q],
  P.AbsolutelyContinuous Q →
    ∀ (a : ℝ),
      DPTheory.ShuffledFTRL.hockey P Q a = DPTheory.ExactContinualCountingConstants.gap P Q a
```

### `DPTheory.ShuffledFTRL.hockey_finite` (`theorem`, L194)

```lean
theorem DPTheory.ShuffledFTRL.hockey_finite :
∀ {Ω : Type} [inst : MeasurableSpace Ω] (P Q : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q] [inst_3 : Fintype Ω]
  [MeasurableSingletonClass Ω] (a : ℝ),
  DPTheory.ShuffledFTRL.hockey P Q a = ∑ i, max (P.real {i} - a * Q.real {i}) 0
```

### `DPTheory.ShuffledFTRL.hockey_map_le` (`theorem`, L218)

```lean
theorem DPTheory.ShuffledFTRL.hockey_map_le :
∀ {Ω Ξ : Type} [inst : MeasurableSpace Ω] [inst_1 : MeasurableSpace Ξ]
  (P Q : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
  [MeasureTheory.IsProbabilityMeasure Q] {f : Ω → Ξ},
  Measurable f →
    ∀ (a : ℝ),
      DPTheory.ShuffledFTRL.hockey (MeasureTheory.Measure.map f P) (MeasureTheory.Measure.map f Q)
          a ≤
        DPTheory.ShuffledFTRL.hockey P Q a
```

### `DPTheory.ShuffledFTRL.hockey_map_equiv` (`theorem`, L225)

```lean
theorem DPTheory.ShuffledFTRL.hockey_map_equiv :
∀ {Ω Ξ : Type} [inst : MeasurableSpace Ω] [inst_1 : MeasurableSpace Ξ]
  (P Q : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
  [MeasureTheory.IsProbabilityMeasure Q] (e : Ω ≃ᵐ Ξ) (a : ℝ),
  DPTheory.ShuffledFTRL.hockey (MeasureTheory.Measure.map (⇑e) P) (MeasureTheory.Measure.map (⇑e) Q)
      a =
    DPTheory.ShuffledFTRL.hockey P Q a
```

### `DPTheory.ShuffledFTRL.hockey_bind_le` (`theorem`, L232)

```lean
theorem DPTheory.ShuffledFTRL.hockey_bind_le :
∀ {Ω Ξ : Type} [inst : MeasurableSpace Ω] [inst_1 : MeasurableSpace Ξ]
  (P Q : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
  [MeasureTheory.IsProbabilityMeasure Q] (κ : ProbabilityTheory.Kernel Ω Ξ)
  [ProbabilityTheory.IsMarkovKernel κ] {a : ℝ},
  0 ≤ a →
    DPTheory.ShuffledFTRL.hockey (P.bind ⇑κ) (Q.bind ⇑κ) a ≤ DPTheory.ShuffledFTRL.hockey P Q a
```

### `DPTheory.ShuffledFTRL.avg_apply` (`theorem`, L252)

```lean
theorem DPTheory.ShuffledFTRL.avg_apply :
∀ {Ω : Type} [inst : MeasurableSpace Ω] {ι : Type} [inst_1 : Fintype ι]
  (μ : ι → MeasureTheory.Measure Ω) (S : Set Ω),
  (DPTheory.ShuffledFTRL.avg μ) S = (↑(Fintype.card ι))⁻¹ * ∑ i, (μ i) S
```

### `DPTheory.ShuffledFTRL.avg_prob` (`theorem`, L256)

```lean
theorem DPTheory.ShuffledFTRL.avg_prob :
∀ {Ω : Type} [inst : MeasurableSpace Ω] {ι : Type} [inst_1 : Fintype ι] [Nonempty ι]
  (μ : ι → MeasureTheory.Measure Ω) [∀ (i : ι), MeasureTheory.IsProbabilityMeasure (μ i)],
  MeasureTheory.IsProbabilityMeasure (DPTheory.ShuffledFTRL.avg μ)
```

### `DPTheory.ShuffledFTRL.avg_real` (`theorem`, L263)

```lean
theorem DPTheory.ShuffledFTRL.avg_real :
∀ {Ω : Type} [inst : MeasurableSpace Ω] {ι : Type} [inst_1 : Fintype ι]
  (μ : ι → MeasureTheory.Measure Ω) [∀ (i : ι), MeasureTheory.IsProbabilityMeasure (μ i)]
  (S : Set Ω), (DPTheory.ShuffledFTRL.avg μ).real S = (∑ i, (μ i).real S) / ↑(Fintype.card ι)
```

### `DPTheory.ShuffledFTRL.hockey_avg_le` (`theorem`, L270)

```lean
theorem DPTheory.ShuffledFTRL.hockey_avg_le :
∀ {Ω : Type} [inst : MeasurableSpace Ω] {ι : Type} [inst_1 : Fintype ι]
  (μ ν : ι → MeasureTheory.Measure Ω) [∀ (i : ι), MeasureTheory.IsProbabilityMeasure (μ i)]
  [∀ (i : ι), MeasureTheory.IsProbabilityMeasure (ν i)] (a : ℝ),
  DPTheory.ShuffledFTRL.hockey (DPTheory.ShuffledFTRL.avg μ) (DPTheory.ShuffledFTRL.avg ν) a ≤
    (∑ i, DPTheory.ShuffledFTRL.hockey (μ i) (ν i) a) / ↑(Fintype.card ι)
```

### `DPTheory.ShuffledFTRL.reveal_prob` (`theorem`, L285)

```lean
theorem DPTheory.ShuffledFTRL.reveal_prob :
∀ {Ω : Type} [inst : MeasurableSpace Ω] {ι : Type} [inst_1 : Fintype ι] [Nonempty ι]
  [inst_3 : MeasurableSpace ι] (μ : ι → MeasureTheory.Measure Ω)
  [∀ (i : ι), MeasureTheory.IsProbabilityMeasure (μ i)],
  MeasureTheory.IsProbabilityMeasure (DPTheory.ShuffledFTRL.reveal μ)
```

### `DPTheory.ShuffledFTRL.hockey_reveal` (`theorem`, L291)

```lean
theorem DPTheory.ShuffledFTRL.hockey_reveal :
∀ {Ω : Type} [inst : MeasurableSpace Ω] {ι : Type} [inst_1 : Fintype ι] [Nonempty ι]
  [inst_3 : MeasurableSpace ι] [MeasurableSingletonClass ι] (μ ν : ι → MeasureTheory.Measure Ω)
  [∀ (i : ι), MeasureTheory.IsProbabilityMeasure (μ i)]
  [∀ (i : ι), MeasureTheory.IsProbabilityMeasure (ν i)] (a : ℝ),
  DPTheory.ShuffledFTRL.hockey (DPTheory.ShuffledFTRL.reveal μ) (DPTheory.ShuffledFTRL.reveal ν) a =
    (∑ i, DPTheory.ShuffledFTRL.hockey (μ i) (ν i) a) / ↑(Fintype.card ι)
```

### `DPTheory.ShuffledFTRL.hidden_le_public` (`theorem`, L329)

```lean
theorem DPTheory.ShuffledFTRL.hidden_le_public :
∀ {Ω : Type} [inst : MeasurableSpace Ω] {ι : Type} [inst_1 : Fintype ι] [Nonempty ι]
  (μ ν : ι → MeasureTheory.Measure Ω) [∀ (i : ι), MeasureTheory.IsProbabilityMeasure (μ i)]
  [∀ (i : ι), MeasureTheory.IsProbabilityMeasure (ν i)] (a : ℝ) [inst_5 : MeasurableSpace ι]
  [MeasurableSingletonClass ι],
  DPTheory.ShuffledFTRL.hockey (DPTheory.ShuffledFTRL.avg μ) (DPTheory.ShuffledFTRL.avg ν) a ≤
    DPTheory.ShuffledFTRL.hockey (DPTheory.ShuffledFTRL.reveal μ) (DPTheory.ShuffledFTRL.reveal ν) a
```

### `DPTheory.ShuffledFTRL.Y_pos` (`theorem`, L348)

```lean
theorem DPTheory.ShuffledFTRL.Y_pos :
∀ (μ z : ℝ), 0 < DPTheory.ShuffledFTRL.Y μ z
```

### `DPTheory.ShuffledFTRL.Y_cont` (`theorem`, L349)

```lean
theorem DPTheory.ShuffledFTRL.Y_cont :
∀ (μ : ℝ), Continuous (DPTheory.ShuffledFTRL.Y μ)
```

### `DPTheory.ShuffledFTRL.Y_refl` (`theorem`, L351)

```lean
theorem DPTheory.ShuffledFTRL.Y_refl :
∀ (μ z : ℝ), DPTheory.ShuffledFTRL.Y μ z * DPTheory.ShuffledFTRL.Y μ (μ - z) = 1
```

### `DPTheory.ShuffledFTRL.Y_neg_mul` (`theorem`, L354)

```lean
theorem DPTheory.ShuffledFTRL.Y_neg_mul :
∀ (μ z : ℝ), DPTheory.ShuffledFTRL.Y μ z * DPTheory.ShuffledFTRL.Y μ (-z) ≤ 1
```

### `DPTheory.ShuffledFTRL.Y_density` (`theorem`, L357)

```lean
theorem DPTheory.ShuffledFTRL.Y_density :
∀ (μ : ℝ),
  (fun y =>
      ((ProbabilityTheory.gaussianReal μ 1).rnDeriv DPTheory.ShuffledFTRL.γ
          y).toReal) =ᵐ[DPTheory.ShuffledFTRL.γ]
    DPTheory.ShuffledFTRL.Y μ
```

### `DPTheory.ShuffledFTRL.shift_ac` (`theorem`, L368)

```lean
theorem DPTheory.ShuffledFTRL.shift_ac :
∀ (μ : ℝ), (ProbabilityTheory.gaussianReal μ 1).AbsolutelyContinuous DPTheory.ShuffledFTRL.γ
```

### `DPTheory.ShuffledFTRL.Y_int` (`theorem`, L370)

```lean
theorem DPTheory.ShuffledFTRL.Y_int :
∀ (μ : ℝ), MeasureTheory.Integrable (DPTheory.ShuffledFTRL.Y μ) DPTheory.ShuffledFTRL.γ
```

### `DPTheory.ShuffledFTRL.tilt` (`theorem`, L373)

```lean
theorem DPTheory.ShuffledFTRL.tilt :
∀ (μ : ℝ) (f : ℝ → ℝ),
  ∫ (z : ℝ), DPTheory.ShuffledFTRL.Y μ z * f z ∂DPTheory.ShuffledFTRL.γ =
    ∫ (z : ℝ), f z ∂ProbabilityTheory.gaussianReal μ 1
```

### `DPTheory.ShuffledFTRL.Y_mean` (`theorem`, L380)

```lean
theorem DPTheory.ShuffledFTRL.Y_mean :
∀ (μ : ℝ), ∫ (z : ℝ), DPTheory.ShuffledFTRL.Y μ z ∂DPTheory.ShuffledFTRL.γ = 1
```

### `DPTheory.ShuffledFTRL.neg_map` (`theorem`, L382)

```lean
theorem DPTheory.ShuffledFTRL.neg_map :
MeasureTheory.Measure.map (fun z => -z) DPTheory.ShuffledFTRL.γ = DPTheory.ShuffledFTRL.γ
```

### `DPTheory.ShuffledFTRL.integral_neg_gauss` (`theorem`, L385)

```lean
theorem DPTheory.ShuffledFTRL.integral_neg_gauss :
∀ (f : ℝ → ℝ), ∫ (z : ℝ), f (-z) ∂DPTheory.ShuffledFTRL.γ = ∫ (z : ℝ), f z ∂DPTheory.ShuffledFTRL.γ
```

### `DPTheory.ShuffledFTRL.reflect_map` (`theorem`, L389)

```lean
theorem DPTheory.ShuffledFTRL.reflect_map :
∀ (μ : ℝ),
  MeasureTheory.Measure.map (fun z => μ - z) DPTheory.ShuffledFTRL.γ =
    ProbabilityTheory.gaussianReal μ 1
```

### `DPTheory.ShuffledFTRL.swap_int` (`theorem`, L392)

```lean
theorem DPTheory.ShuffledFTRL.swap_int :
∀ {f : ℝ → ℝ},
  Continuous f →
    ∀ (μ : ℝ),
      ∫ (z : ℝ), f (μ - z) ∂ProbabilityTheory.gaussianReal μ 1 =
        ∫ (z : ℝ), f z ∂DPTheory.ShuffledFTRL.γ
```

### `DPTheory.ShuffledFTRL.pos_int` (`theorem`, L397)

```lean
theorem DPTheory.ShuffledFTRL.pos_int :
∀ {f : ℝ → ℝ} {ρ : MeasureTheory.Measure ℝ},
  MeasureTheory.Integrable f ρ → MeasureTheory.Integrable (fun z => max (f z) 0) ρ
```

### `DPTheory.ShuffledFTRL.prof_eq_hockey` (`theorem`, L403)

```lean
theorem DPTheory.ShuffledFTRL.prof_eq_hockey :
∀ (μ κ : ℝ),
  DPTheory.ShuffledFTRL.hockey (ProbabilityTheory.gaussianReal μ 1) DPTheory.ShuffledFTRL.γ κ =
    DPTheory.ShuffledFTRL.prof μ κ
```

### `DPTheory.ShuffledFTRL.prof_closed` (`theorem`, L409)

```lean
theorem DPTheory.ShuffledFTRL.prof_closed :
∀ {μ : ℝ},
  0 < μ →
    ∀ (ε : ℝ),
      DPTheory.ShuffledFTRL.prof μ (Real.exp ε) =
        DPTheory.ExactContinualCountingConstants.analyticDelta μ ε
```

### `DPTheory.ShuffledFTRL.prof_nonneg` (`theorem`, L413)

```lean
theorem DPTheory.ShuffledFTRL.prof_nonneg :
∀ (μ κ : ℝ), 0 ≤ DPTheory.ShuffledFTRL.prof μ κ
```

### `DPTheory.ShuffledFTRL.call_scale` (`theorem`, L415)

```lean
theorem DPTheory.ShuffledFTRL.call_scale :
∀ (μ : ℝ) {a : ℝ},
  0 < a →
    ∀ (c : ℝ),
      ∫ (z : ℝ), max (a * DPTheory.ShuffledFTRL.Y μ z - c) 0 ∂DPTheory.ShuffledFTRL.γ =
        a * DPTheory.ShuffledFTRL.prof μ (c / a)
```

### `DPTheory.ShuffledFTRL.put_call` (`theorem`, L423)

```lean
theorem DPTheory.ShuffledFTRL.put_call :
∀ (μ a c : ℝ),
  ∫ (z : ℝ), max (c - a * DPTheory.ShuffledFTRL.Y μ z) 0 ∂DPTheory.ShuffledFTRL.γ =
    ∫ (z : ℝ), max (c * DPTheory.ShuffledFTRL.Y μ z - a) 0 ∂DPTheory.ShuffledFTRL.γ
```

### `DPTheory.ShuffledFTRL.swapX_cont` (`theorem`, L442)

```lean
theorem DPTheory.ShuffledFTRL.swapX_cont :
∀ (l μ : ℝ), Continuous (DPTheory.ShuffledFTRL.swapX l μ)
```

### `DPTheory.ShuffledFTRL.swapX_int` (`theorem`, L446)

```lean
theorem DPTheory.ShuffledFTRL.swapX_int :
∀ (l μ : ℝ), MeasureTheory.Integrable (DPTheory.ShuffledFTRL.swapX l μ) DPTheory.ShuffledFTRL.γ
```

### `DPTheory.ShuffledFTRL.tails_disjoint` (`theorem`, L454)

```lean
theorem DPTheory.ShuffledFTRL.tails_disjoint :
∀ (l μ z : ℝ), DPTheory.ShuffledFTRL.Y μ z ≤ l ∨ l * DPTheory.ShuffledFTRL.Y μ (-z) ≤ 1
```

### `DPTheory.ShuffledFTRL.swapX_pos` (`theorem`, L460)

```lean
theorem DPTheory.ShuffledFTRL.swapX_pos :
∀ (l μ z : ℝ), max (DPTheory.ShuffledFTRL.swapX l μ z) 0 = max (DPTheory.ShuffledFTRL.Y μ z - l) 0
```

### `DPTheory.ShuffledFTRL.swapX_neg` (`theorem`, L468)

```lean
theorem DPTheory.ShuffledFTRL.swapX_neg :
∀ (l μ z : ℝ),
  max (-DPTheory.ShuffledFTRL.swapX l μ z) 0 = max (l * DPTheory.ShuffledFTRL.Y μ (-z) - 1) 0
```

### `DPTheory.ShuffledFTRL.call_int` (`theorem`, L479)

```lean
theorem DPTheory.ShuffledFTRL.call_int :
∀ (l μ t : ℝ),
  MeasureTheory.Integrable (fun z => max (DPTheory.ShuffledFTRL.swapX l μ z - t) 0)
    DPTheory.ShuffledFTRL.γ
```

### `DPTheory.ShuffledFTRL.call_nonneg` (`theorem`, L482)

```lean
theorem DPTheory.ShuffledFTRL.call_nonneg :
∀ (l μ t : ℝ), 0 ≤ DPTheory.ShuffledFTRL.call l μ t
```

### `DPTheory.ShuffledFTRL.call_of_nonneg` (`theorem`, L484)

```lean
theorem DPTheory.ShuffledFTRL.call_of_nonneg :
∀ (l μ : ℝ) {t : ℝ}, 0 ≤ t → DPTheory.ShuffledFTRL.call l μ t = DPTheory.ShuffledFTRL.prof μ (l + t)
```

### `DPTheory.ShuffledFTRL.swapX_mean` (`theorem`, L491)

```lean
theorem DPTheory.ShuffledFTRL.swapX_mean :
∀ (l μ : ℝ), ∫ (z : ℝ), DPTheory.ShuffledFTRL.swapX l μ z ∂DPTheory.ShuffledFTRL.γ = 1 - l
```

### `DPTheory.ShuffledFTRL.call_parity` (`theorem`, L507)

```lean
theorem DPTheory.ShuffledFTRL.call_parity :
∀ (l μ t : ℝ),
  DPTheory.ShuffledFTRL.call l μ t =
    1 - l - t + ∫ (z : ℝ), max (t - DPTheory.ShuffledFTRL.swapX l μ z) 0 ∂DPTheory.ShuffledFTRL.γ
```

### `DPTheory.ShuffledFTRL.call_of_nonpos` (`theorem`, L522)

```lean
theorem DPTheory.ShuffledFTRL.call_of_nonpos :
∀ (l μ : ℝ) {t : ℝ},
  t ≤ 0 → DPTheory.ShuffledFTRL.call l μ t = (1 - t) * DPTheory.ShuffledFTRL.prof μ (l / (1 - t))
```

### `DPTheory.ShuffledFTRL.fairBound_eq_call` (`theorem`, L549)

```lean
theorem DPTheory.ShuffledFTRL.fairBound_eq_call :
∀ (l μ₁ μ₂ : ℝ),
  DPTheory.ShuffledFTRL.fairBound l μ₁ μ₂ =
    (∫ (x : ℝ),
        DPTheory.ShuffledFTRL.call l μ₂
          (-DPTheory.ShuffledFTRL.swapX l μ₁ x) ∂DPTheory.ShuffledFTRL.γ) /
      2
```

### `DPTheory.ShuffledFTRL.pair_int` (`theorem`, L555)

```lean
theorem DPTheory.ShuffledFTRL.pair_int :
∀ (l μ₁ μ₂ : ℝ),
  MeasureTheory.Integrable
    (fun p => max (DPTheory.ShuffledFTRL.swapX l μ₁ p.1 + DPTheory.ShuffledFTRL.swapX l μ₂ p.2) 0)
    (DPTheory.ShuffledFTRL.γ.prod DPTheory.ShuffledFTRL.γ)
```

### `DPTheory.ShuffledFTRL.fairBound_nonneg` (`theorem`, L559)

```lean
theorem DPTheory.ShuffledFTRL.fairBound_nonneg :
∀ (l μ₁ μ₂ : ℝ), 0 ≤ DPTheory.ShuffledFTRL.fairBound l μ₁ μ₂
```

### `DPTheory.ShuffledFTRL.fairBound_prod` (`theorem`, L562)

```lean
theorem DPTheory.ShuffledFTRL.fairBound_prod :
∀ (l μ₁ μ₂ : ℝ),
  DPTheory.ShuffledFTRL.fairBound l μ₁ μ₂ =
    (∫ (p : ℝ × ℝ),
        max (DPTheory.ShuffledFTRL.swapX l μ₁ p.1 + DPTheory.ShuffledFTRL.swapX l μ₂ p.2)
          0 ∂DPTheory.ShuffledFTRL.γ.prod DPTheory.ShuffledFTRL.γ) /
      2
```

### `DPTheory.ShuffledFTRL.fairBound_comm` (`theorem`, L566)

```lean
theorem DPTheory.ShuffledFTRL.fairBound_comm :
∀ (l μ₁ μ₂ : ℝ), DPTheory.ShuffledFTRL.fairBound l μ₁ μ₂ = DPTheory.ShuffledFTRL.fairBound l μ₂ μ₁
```

### `DPTheory.ShuffledFTRL.gauss_open` (`theorem`, L571)

```lean
theorem DPTheory.ShuffledFTRL.gauss_open :
∀ {U : Set ℝ}, IsOpen U → U.Nonempty → 0 < DPTheory.ShuffledFTRL.γ U
```

### `DPTheory.ShuffledFTRL.fairBound_lt` (`theorem`, L576)

```lean
theorem DPTheory.ShuffledFTRL.fairBound_lt :
∀ {l : ℝ},
  0 < l →
    ∀ {μ₁ μ₂ : ℝ},
      0 < μ₁ →
        0 < μ₂ →
          DPTheory.ShuffledFTRL.fairBound l μ₁ μ₂ <
            (DPTheory.ShuffledFTRL.prof μ₁ l + DPTheory.ShuffledFTRL.prof μ₂ l) / 2
```

### `DPTheory.ShuffledFTRL.stop_loss_split` (`theorem`, L649)

```lean
theorem DPTheory.ShuffledFTRL.stop_loss_split :
∀ {U : Type} [inst : MeasurableSpace U] {A B R : MeasureTheory.Measure U}
  [MeasureTheory.IsProbabilityMeasure A] [MeasureTheory.IsProbabilityMeasure B]
  [MeasureTheory.IsProbabilityMeasure R] {l μ : ℝ},
  0 < l →
    DPTheory.ShuffledFTRL.Below A B μ →
      DPTheory.ShuffledFTRL.Below A R μ →
        DPTheory.ShuffledFTRL.Below R B μ →
          ∀ (t : ℝ) {S : Set U},
            MeasurableSet S →
              A.real S - l * B.real S - t * R.real S ≤ DPTheory.ShuffledFTRL.call l μ t
```

### `DPTheory.ShuffledFTRL.stop_loss_sharp` (`theorem`, L678)

```lean
theorem DPTheory.ShuffledFTRL.stop_loss_sharp :
∀ (l μ t : ℝ),
  ∃ A B R,
    MeasureTheory.IsProbabilityMeasure A ∧
      MeasureTheory.IsProbabilityMeasure B ∧
        MeasureTheory.IsProbabilityMeasure R ∧
          DPTheory.ShuffledFTRL.Below A B μ ∧
            (A = R ∨ B = R) ∧
              ∃ S,
                MeasurableSet S ∧
                  A.real S - l * B.real S - t * R.real S = DPTheory.ShuffledFTRL.call l μ t
```

### `DPTheory.ShuffledFTRL.likelihood_stop_loss` (`theorem`, L700)

```lean
theorem DPTheory.ShuffledFTRL.likelihood_stop_loss :
∀ {U : Type} [inst : MeasurableSpace U] {A B R : MeasureTheory.Measure U}
  [MeasureTheory.IsProbabilityMeasure A] [MeasureTheory.IsProbabilityMeasure B]
  [MeasureTheory.IsProbabilityMeasure R],
  A.AbsolutelyContinuous R →
    B.AbsolutelyContinuous R →
      ∀ {l μ : ℝ},
        0 < l →
          DPTheory.ShuffledFTRL.Below A B μ →
            DPTheory.ShuffledFTRL.Below A R μ →
              DPTheory.ShuffledFTRL.Below R B μ →
                ∀ (t : ℝ),
                  ∫ (u : U), max ((A.rnDeriv R u).toReal - l * (B.rnDeriv R u).toReal - t) 0 ∂R ≤
                    DPTheory.ShuffledFTRL.call l μ t
```

### `DPTheory.ShuffledFTRL.likelihood_mean` (`theorem`, L727)

```lean
theorem DPTheory.ShuffledFTRL.likelihood_mean :
∀ {U : Type} [inst : MeasurableSpace U] {A B R : MeasureTheory.Measure U}
  [MeasureTheory.IsProbabilityMeasure A] [MeasureTheory.IsProbabilityMeasure B]
  [MeasureTheory.IsProbabilityMeasure R],
  A.AbsolutelyContinuous R →
    B.AbsolutelyContinuous R →
      ∀ (l μ : ℝ),
        ∫ (u : U), (A.rnDeriv R u).toReal - l * (B.rnDeriv R u).toReal ∂R =
          ∫ (z : ℝ), DPTheory.ShuffledFTRL.swapX l μ z ∂DPTheory.ShuffledFTRL.γ
```

### `DPTheory.ShuffledFTRL.stop_loss_convolve` (`theorem`, L736)

```lean
theorem DPTheory.ShuffledFTRL.stop_loss_convolve :
∀ {U : Type} [inst : MeasurableSpace U] {R : MeasureTheory.Measure U}
  [MeasureTheory.IsProbabilityMeasure R] {D : U → ℝ},
  MeasureTheory.Integrable D R →
    ∀ {l μ₁ μ₂ : ℝ},
      (∀ (t : ℝ), ∫ (u : U), max (D u - t) 0 ∂R ≤ DPTheory.ShuffledFTRL.call l μ₁ t) →
        ∫ (u : U), DPTheory.ShuffledFTRL.call l μ₂ (-D u) ∂R ≤
          2 * DPTheory.ShuffledFTRL.fairBound l μ₁ μ₂
```

### `DPTheory.ShuffledFTRL.compProd_real` (`theorem`, L754)

```lean
theorem DPTheory.ShuffledFTRL.compProd_real :
∀ {U V : Type} [inst : MeasurableSpace U] [inst_1 : MeasurableSpace V] (A : MeasureTheory.Measure U)
  [MeasureTheory.IsProbabilityMeasure A] (κ : ProbabilityTheory.Kernel U V)
  [ProbabilityTheory.IsMarkovKernel κ] {S : Set (U × V)},
  MeasurableSet S → (A.compProd κ).real S = ∫ (u : U), (κ u).real (Prod.mk u ⁻¹' S) ∂A
```

### `DPTheory.ShuffledFTRL.two_interval_event` (`theorem`, L762)

```lean
theorem DPTheory.ShuffledFTRL.two_interval_event :
∀ {U V : Type} [inst : MeasurableSpace U] [inst_1 : MeasurableSpace V]
  {A B R : MeasureTheory.Measure U} [MeasureTheory.IsProbabilityMeasure A]
  [MeasureTheory.IsProbabilityMeasure B] [MeasureTheory.IsProbabilityMeasure R],
  A.AbsolutelyContinuous R →
    B.AbsolutelyContinuous R →
      ∀ {κr κa κb : ProbabilityTheory.Kernel U V} [ProbabilityTheory.IsMarkovKernel κr]
        [ProbabilityTheory.IsMarkovKernel κa] [ProbabilityTheory.IsMarkovKernel κb] {l μ₁ μ₂ : ℝ},
        0 < l →
          DPTheory.ShuffledFTRL.Below A B μ₁ →
            DPTheory.ShuffledFTRL.Below A R μ₁ →
              DPTheory.ShuffledFTRL.Below R B μ₁ →
                (∀ (u : U), DPTheory.ShuffledFTRL.Below (κa u) (κb u) μ₂) →
                  (∀ (u : U), DPTheory.ShuffledFTRL.Below (κa u) (κr u) μ₂) →
                    (∀ (u : U), DPTheory.ShuffledFTRL.Below (κr u) (κb u) μ₂) →
                      ∀ {S : Set (U × V)},
                        MeasurableSet S →
                          (A.compProd κr).real S + (R.compProd κa).real S -
                              l * ((B.compProd κr).real S + (R.compProd κb).real S) ≤
                            2 * DPTheory.ShuffledFTRL.fairBound l μ₁ μ₂
```

### `DPTheory.ShuffledFTRL.law_prob` (`theorem`, L833)

```lean
theorem DPTheory.ShuffledFTRL.law_prob :
∀ {α : Type} {K : ℕ} {q : DPTheory.ShuffledFTRL.Drift K α},
  (∀ (k : Fin K) (z : α), Measurable (q k z)) →
    ∀ (x : α), MeasureTheory.IsProbabilityMeasure (DPTheory.ShuffledFTRL.law K q x)
```

### `DPTheory.ShuffledFTRL.law_congr` (`theorem`, L836)

```lean
theorem DPTheory.ShuffledFTRL.law_congr :
∀ {α β : Type} {K : ℕ} {q : DPTheory.ShuffledFTRL.Drift K α} {q' : DPTheory.ShuffledFTRL.Drift K β}
  {x : α} {y : β},
  (∀ (k : Fin K) (h : Fin ↑k → ℝ), q k x h = q' k y h) →
    DPTheory.ShuffledFTRL.law K q x = DPTheory.ShuffledFTRL.law K q' y
```

### `DPTheory.ShuffledFTRL.snoc_measurable` (`theorem`, L847)

```lean
theorem DPTheory.ShuffledFTRL.snoc_measurable :
∀ {K : ℕ} (h : Fin K → ℝ), Measurable fun z => Fin.snoc h z
```

### `DPTheory.ShuffledFTRL.step_measurable` (`theorem`, L851)

```lean
theorem DPTheory.ShuffledFTRL.step_measurable :
∀ {W : Type} [inst : MeasurableSpace W] {K : ℕ} {m : W × (Fin K → ℝ) → ℝ},
  Measurable m →
    ∀ {S : Set (Fin (K + 1) → ℝ)},
      MeasurableSet S →
        Measurable fun p =>
          (MeasureTheory.Measure.map (fun z => Fin.snoc p.2 z)
              (ProbabilityTheory.gaussianReal (m p) (DPTheory.Paper17.nnSq 1)))
            S
```

### `DPTheory.ShuffledFTRL.law_measurable` (`theorem`, L867)

```lean
theorem DPTheory.ShuffledFTRL.law_measurable :
∀ {α W : Type} [inst : MeasurableSpace W] {K : ℕ} (Q : W → DPTheory.ShuffledFTRL.Drift K α) (x : α),
  (∀ (k : Fin K), Measurable fun p => Q p.1 k x p.2) →
    Measurable fun w => DPTheory.ShuffledFTRL.law K (Q w) x
```

### `DPTheory.ShuffledFTRL.append_measurable` (`theorem`, L899)

```lean
theorem DPTheory.ShuffledFTRL.append_measurable :
∀ (j r : ℕ), Measurable fun p => Fin.append p.1 p.2
```

### `DPTheory.ShuffledFTRL.suf_measurable` (`theorem`, L906)

```lean
theorem DPTheory.ShuffledFTRL.suf_measurable :
∀ {α : Type} {j r : ℕ} {q : DPTheory.ShuffledFTRL.Drift (j + r) α},
  (∀ (k : Fin (j + r)) (z : α), Measurable (q k z)) →
    ∀ (x : α) (k : Fin r), Measurable fun p => DPTheory.ShuffledFTRL.suf q p.1 k x p.2
```

### `DPTheory.ShuffledFTRL.suf_section` (`theorem`, L915)

```lean
theorem DPTheory.ShuffledFTRL.suf_section :
∀ {α : Type} {j r : ℕ} {q : DPTheory.ShuffledFTRL.Drift (j + r) α},
  (∀ (k : Fin (j + r)) (z : α), Measurable (q k z)) →
    ∀ (u : Fin j → ℝ) (k : Fin r) (z : α), Measurable (DPTheory.ShuffledFTRL.suf q u k z)
```

### `DPTheory.ShuffledFTRL.instIsMarkovKernelForallFinRealSufK` (`theorem`, L919)

```lean
theorem DPTheory.ShuffledFTRL.instIsMarkovKernelForallFinRealSufK :
∀ {α : Type} {j r : ℕ} (q : DPTheory.ShuffledFTRL.Drift (j + r) α)
  (hq : ∀ (k : Fin (j + r)) (z : α), Measurable (q k z)) (x : α),
  ProbabilityTheory.IsMarkovKernel (DPTheory.ShuffledFTRL.sufK q hq x)
```

### `DPTheory.ShuffledFTRL.law_split` (`theorem`, L922)

```lean
theorem DPTheory.ShuffledFTRL.law_split :
∀ {α : Type} {j r : ℕ} (q : DPTheory.ShuffledFTRL.Drift (j + r) α)
  (hq : ∀ (k : Fin (j + r)) (z : α), Measurable (q k z)) (x : α),
  DPTheory.ShuffledFTRL.law (j + r) q x =
    MeasureTheory.Measure.map (fun p => Fin.append p.1 p.2)
      ((DPTheory.ShuffledFTRL.law j (DPTheory.ShuffledFTRL.pre q) x).compProd
        (DPTheory.ShuffledFTRL.sufK q hq x))
```

### `DPTheory.ShuffledFTRL.law_below` (`theorem`, L984)

```lean
theorem DPTheory.ShuffledFTRL.law_below :
∀ {α : Type} {K : ℕ} {q : DPTheory.ShuffledFTRL.Drift K α},
  (∀ (k : Fin K) (z : α), Measurable (q k z)) →
    ∀ {μ : ℝ},
      0 ≤ μ →
        ∀ {x y : α},
          (∀ (h : Fin K → ℝ), DPTheory.Paper17.adaptiveQuadVar 1 K q x y h ≤ μ ^ 2) →
            DPTheory.ShuffledFTRL.Below (DPTheory.ShuffledFTRL.law K q x)
              (DPTheory.ShuffledFTRL.law K q y) μ
```

### `DPTheory.ShuffledFTRL.law_ac` (`theorem`, L1009)

```lean
theorem DPTheory.ShuffledFTRL.law_ac :
∀ {α : Type} {K : ℕ} {q : DPTheory.ShuffledFTRL.Drift K α},
  (∀ (k : Fin K) (z : α), Measurable (q k z)) →
    ∀ (x y : α),
      (DPTheory.ShuffledFTRL.law K q x).AbsolutelyContinuous (DPTheory.ShuffledFTRL.law K q y)
```

### `DPTheory.ShuffledFTRL.quadVar_split` (`theorem`, L1019)

```lean
theorem DPTheory.ShuffledFTRL.quadVar_split :
∀ {α : Type} {j r : ℕ} (q : DPTheory.ShuffledFTRL.Drift (j + r) α) (x y : α) (u : Fin j → ℝ)
  (v : Fin r → ℝ),
  DPTheory.Paper17.adaptiveQuadVar 1 (j + r) q x y (Fin.append u v) =
    DPTheory.Paper17.adaptiveQuadVar 1 j (DPTheory.ShuffledFTRL.pre q) x y u +
      DPTheory.Paper17.adaptiveQuadVar 1 r (DPTheory.ShuffledFTRL.suf q u) x y v
```

### `DPTheory.ShuffledFTRL.two_interval_process` (`theorem`, L1039)

```lean
theorem DPTheory.ShuffledFTRL.two_interval_process :
∀ {α : Type} {K j : ℕ},
  j ≤ K →
    ∀ {q : DPTheory.ShuffledFTRL.Drift K α},
      (∀ (k : Fin K) (z : α), Measurable (q k z)) →
        ∀ {r₀ a₁ b₁ a₂ b₂ : α},
          (∀ (k : Fin K), j ≤ ↑k → ∀ (h : Fin ↑k → ℝ), q k a₁ h = q k r₀ h ∧ q k b₁ h = q k r₀ h) →
            (∀ (k : Fin K),
                ↑k < j → ∀ (h : Fin ↑k → ℝ), q k a₂ h = q k r₀ h ∧ q k b₂ h = q k r₀ h) →
              ∀ {l μ₁ μ₂ : ℝ},
                0 < l →
                  0 ≤ μ₁ →
                    0 ≤ μ₂ →
                      (∀ (h : Fin K → ℝ), DPTheory.Paper17.adaptiveQuadVar 1 K q a₁ b₁ h ≤ μ₁ ^ 2) →
                        (∀ (h : Fin K → ℝ),
                            DPTheory.Paper17.adaptiveQuadVar 1 K q a₁ r₀ h ≤ μ₁ ^ 2) →
                          (∀ (h : Fin K → ℝ),
                              DPTheory.Paper17.adaptiveQuadVar 1 K q r₀ b₁ h ≤ μ₁ ^ 2) →
                            (∀ (h : Fin K → ℝ),
                                DPTheory.Paper17.adaptiveQuadVar 1 K q a₂ b₂ h ≤ μ₂ ^ 2) →
                              (∀ (h : Fin K → ℝ),
                                  DPTheory.Paper17.adaptiveQuadVar 1 K q a₂ r₀ h ≤ μ₂ ^ 2) →
                                (∀ (h : Fin K → ℝ),
                                    DPTheory.Paper17.adaptiveQuadVar 1 K q r₀ b₂ h ≤ μ₂ ^ 2) →
                                  ∀ {S : Set (Fin K → ℝ)},
                                    MeasurableSet S →
                                      (DPTheory.ShuffledFTRL.law K q a₁).real S +
                                            (DPTheory.ShuffledFTRL.law K q a₂).real S -
                                          l *
                                            ((DPTheory.ShuffledFTRL.law K q b₁).real S +
                                              (DPTheory.ShuffledFTRL.law K q b₂).real S) ≤
                                        2 * DPTheory.ShuffledFTRL.fairBound l μ₁ μ₂
```

### `DPTheory.ShuffledFTRL.Query.diam` (`theorem`, L1103)

```lean
theorem DPTheory.ShuffledFTRL.Query.diam :
∀ {T d : ℕ} {X : Type} {l : Fin T → ℝ} (Q : DPTheory.ShuffledFTRL.Query T d X l) (j : Fin T)
  (x x' : X) (h : Fin (↑j * d) → ℝ), ∑ a, (Q.g j x h a - Q.g j x' h a) ^ 2 ≤ l j ^ 2
```

### `DPTheory.ShuffledFTRL.clip_measurable` (`theorem`, L1116)

```lean
theorem DPTheory.ShuffledFTRL.clip_measurable :
∀ (k n : ℕ), Measurable (DPTheory.ShuffledFTRL.clip n)
```

### `DPTheory.ShuffledFTRL.mean_measurable` (`theorem`, L1142)

```lean
theorem DPTheory.ShuffledFTRL.mean_measurable :
∀ {T d : ℕ} {X Slot : Type} [inst : Fintype Slot] {l : Fin T → ℝ} (F : Matrix (Fin T) (Fin T) ℝ)
  (Q : DPTheory.ShuffledFTRL.Query T d X l) (τ : Slot → Fin T) (k : Fin (T * d)) (z : Slot → X),
  Measurable (DPTheory.ShuffledFTRL.mean F Q τ k z)
```

### `DPTheory.ShuffledFTRL.release_prob` (`theorem`, L1148)

```lean
theorem DPTheory.ShuffledFTRL.release_prob :
∀ {T d : ℕ} {X Slot : Type} [inst : Fintype Slot] {l : Fin T → ℝ} (F : Matrix (Fin T) (Fin T) ℝ)
  (Q : DPTheory.ShuffledFTRL.Query T d X l) (τ : Slot → Fin T) (z : Slot → X),
  MeasureTheory.IsProbabilityMeasure (DPTheory.ShuffledFTRL.release F Q τ z)
```

### `DPTheory.ShuffledFTRL.Banded.zero_above` (`theorem`, L1155)

```lean
theorem DPTheory.ShuffledFTRL.Banded.zero_above :
∀ {T : ℕ} {F : Matrix (Fin T) (Fin T) ℝ} {b : ℕ},
  DPTheory.ShuffledFTRL.Banded b F → ∀ {t j : Fin T}, ↑t < ↑j → F t j = 0
```

### `DPTheory.ShuffledFTRL.Banded.zero_below` (`theorem`, L1158)

```lean
theorem DPTheory.ShuffledFTRL.Banded.zero_below :
∀ {T : ℕ} {F : Matrix (Fin T) (Fin T) ℝ} {b : ℕ},
  DPTheory.ShuffledFTRL.Banded b F → ∀ {t j : Fin T}, ↑j + b ≤ ↑t → F t j = 0
```

### `DPTheory.ShuffledFTRL.Banded.gram` (`theorem`, L1162)

```lean
theorem DPTheory.ShuffledFTRL.Banded.gram :
∀ {T : ℕ} {F : Matrix (Fin T) (Fin T) ℝ} {b : ℕ},
  DPTheory.ShuffledFTRL.Banded b F →
    ∀ {i j : Fin T}, ↑i + b ≤ ↑j ∨ ↑j + b ≤ ↑i → (F.transpose * F) i j = 0
```

### `DPTheory.ShuffledFTRL.gram_diag` (`theorem`, L1173)

```lean
theorem DPTheory.ShuffledFTRL.gram_diag :
∀ {T : ℕ} (F : Matrix (Fin T) (Fin T) ℝ) (j : Fin T), (F.transpose * F) j j = ∑ t, F t j ^ 2
```

### `DPTheory.ShuffledFTRL.clip_past` (`theorem`, L1178)

```lean
theorem DPTheory.ShuffledFTRL.clip_past :
∀ {T d : ℕ} {j : Fin T} {k : Fin (T * d)},
  ↑j ≤ ↑k.divNat →
    ∀ (y : Fin (T * d) → ℝ),
      DPTheory.ShuffledFTRL.clip (↑j * d) (DPTheory.Paper17.prefixHist k y) =
        DPTheory.ShuffledFTRL.past j y
```

### `DPTheory.ShuffledFTRL.sum_coords` (`theorem`, L1184)

```lean
theorem DPTheory.ShuffledFTRL.sum_coords :
∀ {T d : ℕ} (φ : Fin T → Fin d → ℝ), ∑ k, φ k.divNat k.modNat = ∑ t, ∑ a, φ t a
```

### `DPTheory.ShuffledFTRL.energy_eq` (`theorem`, L1189)

```lean
theorem DPTheory.ShuffledFTRL.energy_eq :
∀ {T d : ℕ} {X Slot : Type} [inst : Fintype Slot] {F : Matrix (Fin T) (Fin T) ℝ} {l : Fin T → ℝ}
  {Q : DPTheory.ShuffledFTRL.Query T d X l} {τ : Slot → Fin T},
  (∀ (t j : Fin T), ↑t < ↑j → F t j = 0) →
    ∀ (z z' : Slot → X) (y : Fin (T * d) → ℝ),
      DPTheory.Paper17.adaptiveQuadVar 1 (T * d) (DPTheory.ShuffledFTRL.mean F Q τ) z z' y =
        ∑ t,
          ∑ a,
            (∑ u,
                F t (τ u) *
                  (Q.g (τ u) (z u) (DPTheory.ShuffledFTRL.past (τ u) y) a -
                    Q.g (τ u) (z' u) (DPTheory.ShuffledFTRL.past (τ u) y) a)) ^
              2
```

### `DPTheory.ShuffledFTRL.energy_single` (`theorem`, L1206)

```lean
theorem DPTheory.ShuffledFTRL.energy_single :
∀ {T d : ℕ} {X Slot : Type} [inst : Fintype Slot] {F : Matrix (Fin T) (Fin T) ℝ} {l : Fin T → ℝ}
  {Q : DPTheory.ShuffledFTRL.Query T d X l} {τ : Slot → Fin T},
  (∀ (t j : Fin T), ↑t < ↑j → F t j = 0) →
    ∀ {z z' : Slot → X} {u : Slot},
      (∀ (v : Slot), v ≠ u → z v = z' v) →
        ∀ (y : Fin (T * d) → ℝ),
          DPTheory.Paper17.adaptiveQuadVar 1 (T * d) (DPTheory.ShuffledFTRL.mean F Q τ) z z' y ≤
            (F.transpose * F) (τ u) (τ u) * l (τ u) ^ 2
```

### `DPTheory.ShuffledFTRL.single_below` (`theorem`, L1220)

```lean
theorem DPTheory.ShuffledFTRL.single_below :
∀ {T d : ℕ} {X Slot : Type} [inst : Fintype Slot] {F : Matrix (Fin T) (Fin T) ℝ} {l : Fin T → ℝ}
  {Q : DPTheory.ShuffledFTRL.Query T d X l} {τ : Slot → Fin T},
  (∀ (t j : Fin T), ↑t < ↑j → F t j = 0) →
    ∀ {z z' : Slot → X} {u : Slot},
      (∀ (v : Slot), v ≠ u → z v = z' v) →
        ∀ {μ : ℝ},
          0 ≤ μ →
            (F.transpose * F) (τ u) (τ u) * l (τ u) ^ 2 ≤ μ ^ 2 →
              DPTheory.ShuffledFTRL.Below (DPTheory.ShuffledFTRL.release F Q τ z)
                (DPTheory.ShuffledFTRL.release F Q τ z') μ
```

### `DPTheory.ShuffledFTRL.mean_congr` (`theorem`, L1227)

```lean
theorem DPTheory.ShuffledFTRL.mean_congr :
∀ {T d : ℕ} {X Slot : Type} [inst : Fintype Slot] {F : Matrix (Fin T) (Fin T) ℝ} {l : Fin T → ℝ}
  {Q : DPTheory.ShuffledFTRL.Query T d X l} {τ : Slot → Fin T} {z z' : Slot → X} {u : Slot},
  (∀ (v : Slot), v ≠ u → z v = z' v) →
    ∀ {k : Fin (T * d)},
      F k.divNat (τ u) = 0 →
        ∀ (h : Fin ↑k → ℝ),
          DPTheory.ShuffledFTRL.mean F Q τ k z h = DPTheory.ShuffledFTRL.mean F Q τ k z' h
```

### `DPTheory.ShuffledFTRL.fair_swap_event` (`theorem`, L1238)

```lean
theorem DPTheory.ShuffledFTRL.fair_swap_event :
∀ {T d : ℕ} {X Slot : Type} [inst : Fintype Slot] {F : Matrix (Fin T) (Fin T) ℝ} {l : Fin T → ℝ}
  {Q : DPTheory.ShuffledFTRL.Query T d X l} {τ : Slot → Fin T} [inst_1 : DecidableEq Slot] {b : ℕ},
  DPTheory.ShuffledFTRL.Banded b F →
    ∀ (z : Slot → X) {u v : Slot},
      ↑(τ u) + b ≤ ↑(τ v) →
        ∀ (a a' c : X) {lam μ₁ μ₂ : ℝ},
          0 < lam →
            0 ≤ μ₁ →
              0 ≤ μ₂ →
                (F.transpose * F) (τ u) (τ u) * l (τ u) ^ 2 ≤ μ₁ ^ 2 →
                  (F.transpose * F) (τ v) (τ v) * l (τ v) ^ 2 ≤ μ₂ ^ 2 →
                    ∀ {S : Set (Fin (T * d) → ℝ)},
                      MeasurableSet S →
                        have put := fun s t => Function.update (Function.update z u s) v t;
                        (DPTheory.ShuffledFTRL.release F Q τ (put a c)).real S +
                              (DPTheory.ShuffledFTRL.release F Q τ (put c a)).real S -
                            lam *
                              ((DPTheory.ShuffledFTRL.release F Q τ (put a' c)).real S +
                                (DPTheory.ShuffledFTRL.release F Q τ (put c a')).real S) ≤
                          2 * DPTheory.ShuffledFTRL.fairBound lam μ₁ μ₂
```

### `DPTheory.ShuffledFTRL.adaptive_swap` (`theorem`, L1274)

```lean
theorem DPTheory.ShuffledFTRL.adaptive_swap :
∀ {T d : ℕ} {X Slot : Type} [inst : Fintype Slot] {F : Matrix (Fin T) (Fin T) ℝ} {l : Fin T → ℝ}
  {Q : DPTheory.ShuffledFTRL.Query T d X l} {τ : Slot → Fin T} [inst_1 : DecidableEq Slot] {b : ℕ},
  DPTheory.ShuffledFTRL.Banded b F →
    ∀ (z : Slot → X) {u v : Slot},
      ↑(τ u) + b ≤ ↑(τ v) →
        ∀ (a a' c : X) {lam μ₁ μ₂ : ℝ},
          0 < lam →
            0 ≤ μ₁ →
              0 ≤ μ₂ →
                (F.transpose * F) (τ u) (τ u) * l (τ u) ^ 2 ≤ μ₁ ^ 2 →
                  (F.transpose * F) (τ v) (τ v) * l (τ v) ^ 2 ≤ μ₂ ^ 2 →
                    have put := fun s t => Function.update (Function.update z u s) v t;
                    DPTheory.ShuffledFTRL.hockey
                        (DPTheory.ShuffledFTRL.avg fun i =>
                          DPTheory.ShuffledFTRL.release F Q τ
                            (if i = true then put a c else put c a))
                        (DPTheory.ShuffledFTRL.avg fun i =>
                          DPTheory.ShuffledFTRL.release F Q τ
                            (if i = true then put a' c else put c a'))
                        lam ≤
                      DPTheory.ShuffledFTRL.fairBound lam μ₁ μ₂
```

### `DPTheory.ShuffledFTRL.sum_order` (`theorem`, L1302)

```lean
theorem DPTheory.ShuffledFTRL.sum_order :
∀ {n : ℕ} {Slot : Type} [inst : Fintype Slot] [inst_1 : DecidableEq Slot] [Nonempty (Fin n ≃ Slot)]
  [Nonempty Slot] (r : Fin n) (φ : Slot → ℝ),
  (∑ ω, φ (ω r)) / ↑(Fintype.card (Fin n ≃ Slot)) = (∑ u, φ u) / ↑(Fintype.card Slot)
```

### `DPTheory.ShuffledFTRL.instDiscreteMeasurableSpaceEquivFin_dPTheory` (`theorem`, L1340)

```lean
theorem DPTheory.ShuffledFTRL.instDiscreteMeasurableSpaceEquivFin_dPTheory :
∀ {n : ℕ} {Slot : Type}, DiscreteMeasurableSpace (Fin n ≃ Slot)
```

### `DPTheory.ShuffledFTRL.hidden_prob` (`theorem`, L1353)

```lean
theorem DPTheory.ShuffledFTRL.hidden_prob :
∀ {T d n : ℕ} {X Slot : Type} [inst : Fintype Slot] [inst_1 : DecidableEq Slot]
  {F : Matrix (Fin T) (Fin T) ℝ} {l : Fin T → ℝ} {Q : DPTheory.ShuffledFTRL.Query T d X l}
  {τ : Slot → Fin T} [Nonempty (Fin n ≃ Slot)] (x : Fin n → X),
  MeasureTheory.IsProbabilityMeasure (DPTheory.ShuffledFTRL.hidden F Q τ x)
```

### `DPTheory.ShuffledFTRL.disclosed_prob` (`theorem`, L1356)

```lean
theorem DPTheory.ShuffledFTRL.disclosed_prob :
∀ {T d n : ℕ} {X Slot : Type} [inst : Fintype Slot] [inst_1 : DecidableEq Slot]
  {F : Matrix (Fin T) (Fin T) ℝ} {l : Fin T → ℝ} {Q : DPTheory.ShuffledFTRL.Query T d X l}
  {τ : Slot → Fin T} [Nonempty (Fin n ≃ Slot)] (x : Fin n → X),
  MeasureTheory.IsProbabilityMeasure (DPTheory.ShuffledFTRL.disclosed F Q τ x)
```

### `DPTheory.ShuffledFTRL.exists_index` (`theorem`, L1363)

```lean
theorem DPTheory.ShuffledFTRL.exists_index :
∀ {n : ℕ} {X : Type} [inst : DecidableEq X],
  0 < n → ∀ {x x' : Fin n → X}, DPTheory.HammingAdj x x' → ∃ r, ∀ (i : Fin n), i ≠ r → x i = x' i
```

### `DPTheory.ShuffledFTRL.matched_shuffle` (`theorem`, L1372)

```lean
theorem DPTheory.ShuffledFTRL.matched_shuffle :
∀ {T d n : ℕ} {X Slot : Type} [inst : Fintype Slot] [inst_1 : DecidableEq Slot]
  {F : Matrix (Fin T) (Fin T) ℝ} {l : Fin T → ℝ} {Q : DPTheory.ShuffledFTRL.Query T d X l}
  {τ : Slot → Fin T} [Nonempty (Fin n ≃ Slot)] [Nonempty Slot] [inst_4 : DecidableEq X] {b : ℕ},
  DPTheory.ShuffledFTRL.Banded b F →
    ∀ {σ : Slot → Slot},
      Function.Involutive σ →
        (∀ (u : Slot), σ u ≠ u → ↑(τ u) + b ≤ ↑(τ (σ u)) ∨ ↑(τ (σ u)) + b ≤ ↑(τ u)) →
          ∀ {μ : Fin T → ℝ},
            (∀ (j : Fin T), 0 ≤ μ j) →
              (∀ (j : Fin T), (F.transpose * F) j j * l j ^ 2 ≤ μ j ^ 2) →
                ∀ {lam : ℝ},
                  0 < lam →
                    ∀ {x x' : Fin n → X},
                      DPTheory.HammingAdj x x' →
                        DPTheory.ShuffledFTRL.hockey (DPTheory.ShuffledFTRL.hidden F Q τ x)
                            (DPTheory.ShuffledFTRL.hidden F Q τ x') lam ≤
                          (∑ u, DPTheory.ShuffledFTRL.slotBound lam μ τ σ u) / ↑(Fintype.card Slot)
```

### `DPTheory.ShuffledFTRL.residue_disjoint` (`theorem`, L1470)

```lean
theorem DPTheory.ShuffledFTRL.residue_disjoint :
∀ {T : ℕ} {F : Matrix (Fin T) (Fin T) ℝ} {b : ℕ},
  DPTheory.ShuffledFTRL.Banded b F →
    ∀ {i j : Fin T},
      ↑i < ↑j → ↑i ≡ ↑j [MOD b] → ↑i + b ≤ ↑j ∧ ∀ (t t' : Fin T), F t i ≠ 0 → F t' j ≠ 0 → ↑t < ↑t'
```

### `DPTheory.ShuffledFTRL.residuePair_spec` (`theorem`, L1483)

```lean
theorem DPTheory.ShuffledFTRL.residuePair_spec :
∀ {T b : ℕ},
  0 < b →
    Function.Involutive (DPTheory.ShuffledFTRL.residuePair b) ∧
      ∀ (j : Fin T),
        DPTheory.ShuffledFTRL.residuePair b j ≠ j →
          ↑j + b ≤ ↑(DPTheory.ShuffledFTRL.residuePair b j) ∨
            ↑(DPTheory.ShuffledFTRL.residuePair b j) + b ≤ ↑j
```

### `DPTheory.ShuffledFTRL.residue_shuffle` (`theorem`, L1517)

```lean
theorem DPTheory.ShuffledFTRL.residue_shuffle :
∀ {T d n : ℕ} {X : Type} {F : Matrix (Fin T) (Fin T) ℝ} {l : Fin T → ℝ}
  {Q : DPTheory.ShuffledFTRL.Query T d X l} {B : ℕ} [Nonempty (Fin n ≃ Fin T × Fin B)]
  [Nonempty (Fin T × Fin B)] [inst : DecidableEq X] {b : ℕ},
  0 < b →
    DPTheory.ShuffledFTRL.Banded b F →
      ∀ {μ : Fin T → ℝ},
        (∀ (j : Fin T), 0 ≤ μ j) →
          (∀ (j : Fin T), (F.transpose * F) j j * l j ^ 2 ≤ μ j ^ 2) →
            ∀ {lam : ℝ},
              0 < lam →
                ∀ {x x' : Fin n → X},
                  DPTheory.HammingAdj x x' →
                    DPTheory.ShuffledFTRL.hockey
                        (DPTheory.ShuffledFTRL.hidden F Q (DPTheory.ShuffledFTRL.batch T B) x)
                        (DPTheory.ShuffledFTRL.hidden F Q (DPTheory.ShuffledFTRL.batch T B) x')
                        lam ≤
                      (∑ j,
                          DPTheory.ShuffledFTRL.slotBound lam μ id
                            (DPTheory.ShuffledFTRL.residuePair b) j) /
                        ↑T
```

### `DPTheory.ShuffledFTRL.halfPair_spec` (`theorem`, L1546)

```lean
theorem DPTheory.ShuffledFTRL.halfPair_spec :
∀ {k : ℕ},
  Function.Involutive (DPTheory.ShuffledFTRL.halfPair k) ∧
    ∀ (j : Fin (2 * k)),
      ↑j + k ≤ ↑(DPTheory.ShuffledFTRL.halfPair k j) ∨
        ↑(DPTheory.ShuffledFTRL.halfPair k j) + k ≤ ↑j
```

### `DPTheory.ShuffledFTRL.half_shuffle` (`theorem`, L1562)

```lean
theorem DPTheory.ShuffledFTRL.half_shuffle :
∀ {d n : ℕ} {X : Type} {k B : ℕ} {F : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ} {l : Fin (2 * k) → ℝ}
  {Q : DPTheory.ShuffledFTRL.Query (2 * k) d X l} [Nonempty (Fin n ≃ Fin (2 * k) × Fin B)]
  [Nonempty (Fin (2 * k) × Fin B)] [inst : DecidableEq X] {b : ℕ},
  b ≤ k →
    DPTheory.ShuffledFTRL.Banded b F →
      ∀ {μ : ℝ},
        0 ≤ μ →
          (∀ (j : Fin (2 * k)), (F.transpose * F) j j * l j ^ 2 ≤ μ ^ 2) →
            ∀ {lam : ℝ},
              0 < lam →
                ∀ {x x' : Fin n → X},
                  DPTheory.HammingAdj x x' →
                    DPTheory.ShuffledFTRL.hockey
                        (DPTheory.ShuffledFTRL.hidden F Q (DPTheory.ShuffledFTRL.batch (2 * k) B) x)
                        (DPTheory.ShuffledFTRL.hidden F Q (DPTheory.ShuffledFTRL.batch (2 * k) B)
                          x')
                        lam ≤
                      DPTheory.ShuffledFTRL.fairBound lam μ μ
```

### `DPTheory.ShuffledFTRL.disclosed_below` (`theorem`, L1594)

```lean
theorem DPTheory.ShuffledFTRL.disclosed_below :
∀ {T d n : ℕ} {X Slot : Type} [inst : Fintype Slot] [inst_1 : DecidableEq Slot]
  {F : Matrix (Fin T) (Fin T) ℝ} {l : Fin T → ℝ} {Q : DPTheory.ShuffledFTRL.Query T d X l}
  {τ : Slot → Fin T} [Nonempty (Fin n ≃ Slot)] [inst_3 : DecidableEq X],
  (∀ (t j : Fin T), ↑t < ↑j → F t j = 0) →
    ∀ {μ : ℝ},
      0 ≤ μ →
        (∀ (j : Fin T), (F.transpose * F) j j * l j ^ 2 ≤ μ ^ 2) →
          ∀ {x x' : Fin n → X},
            DPTheory.HammingAdj x x' →
              DPTheory.ShuffledFTRL.Below (DPTheory.ShuffledFTRL.disclosed F Q τ x)
                (DPTheory.ShuffledFTRL.disclosed F Q τ x') μ
```

### `DPTheory.ShuffledFTRL.hidden_below` (`theorem`, L1617)

```lean
theorem DPTheory.ShuffledFTRL.hidden_below :
∀ {T d n : ℕ} {X Slot : Type} [inst : Fintype Slot] [inst_1 : DecidableEq Slot]
  {F : Matrix (Fin T) (Fin T) ℝ} {l : Fin T → ℝ} {Q : DPTheory.ShuffledFTRL.Query T d X l}
  {τ : Slot → Fin T} [Nonempty (Fin n ≃ Slot)] [inst_3 : DecidableEq X],
  (∀ (t j : Fin T), ↑t < ↑j → F t j = 0) →
    ∀ {μ : ℝ},
      0 ≤ μ →
        (∀ (j : Fin T), (F.transpose * F) j j * l j ^ 2 ≤ μ ^ 2) →
          ∀ {x x' : Fin n → X},
            DPTheory.HammingAdj x x' →
              DPTheory.ShuffledFTRL.Below (DPTheory.ShuffledFTRL.hidden F Q τ x)
                (DPTheory.ShuffledFTRL.hidden F Q τ x') μ
```

### `DPTheory.ShuffledFTRL.dens_nonneg` (`theorem`, L1638)

```lean
theorem DPTheory.ShuffledFTRL.dens_nonneg :
∀ {Ω : Type} [inst : MeasurableSpace Ω] (P ρ : MeasureTheory.Measure Ω) (x : Ω),
  0 ≤ DPTheory.ShuffledFTRL.dens P ρ x
```

### `DPTheory.ShuffledFTRL.dens_measurable` (`theorem`, L1639)

```lean
theorem DPTheory.ShuffledFTRL.dens_measurable :
∀ {Ω : Type} [inst : MeasurableSpace Ω] (P ρ : MeasureTheory.Measure Ω),
  Measurable (DPTheory.ShuffledFTRL.dens P ρ)
```

### `DPTheory.ShuffledFTRL.dens_int` (`theorem`, L1641)

```lean
theorem DPTheory.ShuffledFTRL.dens_int :
∀ {Ω : Type} [inst : MeasurableSpace Ω] (P ρ : MeasureTheory.Measure Ω)
  [MeasureTheory.IsFiniteMeasure P], MeasureTheory.Integrable (DPTheory.ShuffledFTRL.dens P ρ) ρ
```

### `DPTheory.ShuffledFTRL.left_ac` (`theorem`, L1644)

```lean
theorem DPTheory.ShuffledFTRL.left_ac :
∀ {Ω : Type} [inst : MeasurableSpace Ω] (P Q : MeasureTheory.Measure Ω),
  P.AbsolutelyContinuous (P + Q)
```

### `DPTheory.ShuffledFTRL.right_ac` (`theorem`, L1645)

```lean
theorem DPTheory.ShuffledFTRL.right_ac :
∀ {Ω : Type} [inst : MeasurableSpace Ω] (P Q : MeasureTheory.Measure Ω),
  Q.AbsolutelyContinuous (P + Q)
```

### `DPTheory.ShuffledFTRL.value_int` (`theorem`, L1654)

```lean
theorem DPTheory.ShuffledFTRL.value_int :
∀ {Ω : Type} [inst : MeasurableSpace Ω] (P Q : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q] (a c : ℝ),
  MeasureTheory.Integrable
    (fun x =>
      a * DPTheory.ShuffledFTRL.dens P (P + Q) x - c * DPTheory.ShuffledFTRL.dens Q (P + Q) x)
    (P + Q)
```

### `DPTheory.ShuffledFTRL.value_event` (`theorem`, L1658)

```lean
theorem DPTheory.ShuffledFTRL.value_event :
∀ {Ω : Type} [inst : MeasurableSpace Ω] (P Q : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q] (a c : ℝ)
  (S : Set Ω),
  ∫ (x : Ω) in S,
      a * DPTheory.ShuffledFTRL.dens P (P + Q) x -
        c * DPTheory.ShuffledFTRL.dens Q (P + Q) x ∂(P + Q) =
    a * P.real S - c * Q.real S
```

### `DPTheory.ShuffledFTRL.le_value` (`theorem`, L1667)

```lean
theorem DPTheory.ShuffledFTRL.le_value :
∀ {Ω : Type} [inst : MeasurableSpace Ω] (P Q : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q] (a c : ℝ)
  (S : Set Ω), a * P.real S - c * Q.real S ≤ DPTheory.ShuffledFTRL.value P Q a c
```

### `DPTheory.ShuffledFTRL.value_attained` (`theorem`, L1673)

```lean
theorem DPTheory.ShuffledFTRL.value_attained :
∀ {Ω : Type} [inst : MeasurableSpace Ω] (P Q : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q] (a c : ℝ),
  ∃ S, MeasurableSet S ∧ DPTheory.ShuffledFTRL.value P Q a c = a * P.real S - c * Q.real S
```

### `DPTheory.ShuffledFTRL.value_eq` (`theorem`, L1685)

```lean
theorem DPTheory.ShuffledFTRL.value_eq :
∀ {Ω : Type} [inst : MeasurableSpace Ω] (P Q : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q] {a : ℝ},
  0 < a →
    ∀ (c : ℝ), DPTheory.ShuffledFTRL.value P Q a c = a * DPTheory.ShuffledFTRL.hockey P Q (c / a)
```

### `DPTheory.ShuffledFTRL.value_zero` (`theorem`, L1698)

```lean
theorem DPTheory.ShuffledFTRL.value_zero :
∀ {Ω : Type} [inst : MeasurableSpace Ω] (P Q : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q] {c : ℝ},
  0 ≤ c → DPTheory.ShuffledFTRL.value P Q 0 c = 0
```

### `DPTheory.ShuffledFTRL.Dominated.value_le` (`theorem`, L1707)

```lean
theorem DPTheory.ShuffledFTRL.Dominated.value_le :
∀ {Ω Ξ : Type} [inst : MeasurableSpace Ω] [inst_1 : MeasurableSpace Ξ]
  {P Q : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
  [MeasureTheory.IsProbabilityMeasure Q] {U V : MeasureTheory.Measure Ξ}
  [MeasureTheory.IsProbabilityMeasure U] [MeasureTheory.IsProbabilityMeasure V],
  DPTheory.ShuffledFTRL.Dominated P Q U V →
    ∀ {a c : ℝ},
      0 ≤ a → 0 ≤ c → DPTheory.ShuffledFTRL.value P Q a c ≤ DPTheory.ShuffledFTRL.value U V a c
```

### `DPTheory.ShuffledFTRL.compose_int` (`theorem`, L1715)

```lean
theorem DPTheory.ShuffledFTRL.compose_int :
∀ {Ω Ξ : Type} [inst : MeasurableSpace Ω] [inst_1 : MeasurableSpace Ξ]
  {P Q : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
  [MeasureTheory.IsProbabilityMeasure Q] {U V : MeasureTheory.Measure Ξ},
  MeasureTheory.IsFiniteMeasure U →
    MeasureTheory.IsFiniteMeasure V →
      ∀ (lam : ℝ),
        MeasureTheory.Integrable
          (fun p =>
            max
              (DPTheory.ShuffledFTRL.dens P (P + Q) p.1 * DPTheory.ShuffledFTRL.dens U (U + V) p.2 -
                lam *
                  (DPTheory.ShuffledFTRL.dens Q (P + Q) p.1 *
                    DPTheory.ShuffledFTRL.dens V (U + V) p.2))
              0)
          ((P + Q).prod (U + V))
```

### `DPTheory.ShuffledFTRL.compose_second` (`theorem`, L1721)

```lean
theorem DPTheory.ShuffledFTRL.compose_second :
∀ {Ω Ω' Ξ : Type} [inst : MeasurableSpace Ω] [inst_1 : MeasurableSpace Ω']
  [inst_2 : MeasurableSpace Ξ] {P Q : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q]
  {U V : MeasureTheory.Measure Ξ} [MeasureTheory.IsProbabilityMeasure U]
  [MeasureTheory.IsProbabilityMeasure V] {κ η : ProbabilityTheory.Kernel Ω Ω'}
  [ProbabilityTheory.IsMarkovKernel κ] [ProbabilityTheory.IsMarkovKernel η],
  (∀ (x : Ω), DPTheory.ShuffledFTRL.Dominated (κ x) (η x) U V) →
    ∀ {lam : ℝ},
      0 ≤ lam →
        DPTheory.ShuffledFTRL.hockey (P.compProd κ) (Q.compProd η) lam ≤
          ∫ (t : Ξ),
            DPTheory.ShuffledFTRL.value P Q (DPTheory.ShuffledFTRL.dens U (U + V) t)
              (lam * DPTheory.ShuffledFTRL.dens V (U + V) t) ∂(U + V)
```

### `DPTheory.ShuffledFTRL.value_prod` (`theorem`, L1765)

```lean
theorem DPTheory.ShuffledFTRL.value_prod :
∀ {Ω Ξ : Type} [inst : MeasurableSpace Ω] [inst_1 : MeasurableSpace Ξ]
  {P Q : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
  [MeasureTheory.IsProbabilityMeasure Q] {U V : MeasureTheory.Measure Ξ}
  [MeasureTheory.IsProbabilityMeasure U] [MeasureTheory.IsProbabilityMeasure V] (lam : ℝ),
  ∫ (t : Ξ),
      DPTheory.ShuffledFTRL.value P Q (DPTheory.ShuffledFTRL.dens U (U + V) t)
        (lam * DPTheory.ShuffledFTRL.dens V (U + V) t) ∂(U + V) ≤
    DPTheory.ShuffledFTRL.hockey (P.prod U) (Q.prod V) lam
```

### `DPTheory.ShuffledFTRL.Dominated.compProd` (`theorem`, L1814)

```lean
theorem DPTheory.ShuffledFTRL.Dominated.compProd :
∀ {Ω Ω' Ξ Ξ' : Type} [inst : MeasurableSpace Ω] [inst_1 : MeasurableSpace Ω']
  [inst_2 : MeasurableSpace Ξ] [inst_3 : MeasurableSpace Ξ'] {P Q : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q]
  {U V : MeasureTheory.Measure Ξ} [MeasureTheory.IsProbabilityMeasure U]
  [MeasureTheory.IsProbabilityMeasure V] {U' V' : MeasureTheory.Measure Ξ'}
  [MeasureTheory.IsProbabilityMeasure U'] [MeasureTheory.IsProbabilityMeasure V']
  {κ η : ProbabilityTheory.Kernel Ω Ω'} [ProbabilityTheory.IsMarkovKernel κ]
  [ProbabilityTheory.IsMarkovKernel η],
  DPTheory.ShuffledFTRL.Dominated P Q U' V' →
    (∀ (x : Ω), DPTheory.ShuffledFTRL.Dominated (κ x) (η x) U V) →
      DPTheory.ShuffledFTRL.Dominated (P.compProd κ) (Q.compProd η) (U'.prod U) (V'.prod V)
```

### `DPTheory.ShuffledFTRL.Dominated.trans` (`theorem`, L1845)

```lean
theorem DPTheory.ShuffledFTRL.Dominated.trans :
∀ {Ω Ξ Ξ' : Type} [inst : MeasurableSpace Ω] [inst_1 : MeasurableSpace Ξ]
  [inst_2 : MeasurableSpace Ξ'] {P Q : MeasureTheory.Measure Ω} {U V : MeasureTheory.Measure Ξ}
  {U' V' : MeasureTheory.Measure Ξ'},
  DPTheory.ShuffledFTRL.Dominated P Q U V →
    DPTheory.ShuffledFTRL.Dominated U V U' V' → DPTheory.ShuffledFTRL.Dominated P Q U' V'
```

### `DPTheory.ShuffledFTRL.Dominated.refl_left` (`theorem`, L1853)

```lean
theorem DPTheory.ShuffledFTRL.Dominated.refl_left :
∀ {Ω Ξ : Type} [inst : MeasurableSpace Ω] [inst_1 : MeasurableSpace Ξ] (P : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure P] (U V : MeasureTheory.Measure Ξ)
  [MeasureTheory.IsProbabilityMeasure U] [MeasureTheory.IsProbabilityMeasure V],
  DPTheory.ShuffledFTRL.Dominated P P U V
```

### `DPTheory.ShuffledFTRL.pi_snoc` (`theorem`, L1863)

```lean
theorem DPTheory.ShuffledFTRL.pi_snoc :
∀ {Ξ : Type} [inst : MeasurableSpace Ξ] {k : ℕ} (U : ℕ → MeasureTheory.Measure Ξ)
  [∀ (j : ℕ), MeasureTheory.IsProbabilityMeasure (U j)],
  MeasureTheory.Measure.map (fun p => Fin.snoc p.1 p.2)
      ((MeasureTheory.Measure.pi fun j => U ↑j).prod (U k)) =
    MeasureTheory.Measure.pi fun j => U ↑j
```

### `DPTheory.ShuffledFTRL.snoc_split_measurable` (`theorem`, L1876)

```lean
theorem DPTheory.ShuffledFTRL.snoc_split_measurable :
∀ {Ξ : Type} [inst : MeasurableSpace Ξ] {k : ℕ},
  Measurable fun f => (fun j => f j.castSucc, f (Fin.last k))
```

### `DPTheory.ShuffledFTRL.prod_dominated_pi` (`theorem`, L1880)

```lean
theorem DPTheory.ShuffledFTRL.prod_dominated_pi :
∀ {Ξ : Type} [inst : MeasurableSpace Ξ] {k : ℕ} (U V : ℕ → MeasureTheory.Measure Ξ)
  [∀ (j : ℕ), MeasureTheory.IsProbabilityMeasure (U j)]
  [∀ (j : ℕ), MeasureTheory.IsProbabilityMeasure (V j)],
  DPTheory.ShuffledFTRL.Dominated ((MeasureTheory.Measure.pi fun j => U ↑j).prod (U k))
    ((MeasureTheory.Measure.pi fun j => V ↑j).prod (V k)) (MeasureTheory.Measure.pi fun j => U ↑j)
    (MeasureTheory.Measure.pi fun j => V ↑j)
```

### `DPTheory.ShuffledFTRL.Dominated.adaptive` (`theorem`, L1898)

```lean
theorem DPTheory.ShuffledFTRL.Dominated.adaptive :
∀ {Ω Ξ : Type} [inst : MeasurableSpace Ω] [inst_1 : MeasurableSpace Ξ] {α : Type}
  {κ : (j : ℕ) → α → ProbabilityTheory.Kernel (Fin j → Ω) Ω}
  [∀ (j : ℕ) (x : α), ProbabilityTheory.IsMarkovKernel (κ j x)] {U V : ℕ → MeasureTheory.Measure Ξ}
  [∀ (j : ℕ), MeasureTheory.IsProbabilityMeasure (U j)]
  [∀ (j : ℕ), MeasureTheory.IsProbabilityMeasure (V j)] {x y : α},
  (∀ (j : ℕ) (w : Fin j → Ω), DPTheory.ShuffledFTRL.Dominated ((κ j x) w) ((κ j y) w) (U j) (V j)) →
    ∀ (k : ℕ),
      DPTheory.ShuffledFTRL.Dominated (DPTheory.adaptivePi κ k x) (DPTheory.adaptivePi κ k y)
        (MeasureTheory.Measure.pi fun j => U ↑j) (MeasureTheory.Measure.pi fun j => V ↑j)
```

### `DPTheory.ShuffledFTRL.Chord.instMeasurableSingletonClassAtom` (`theorem`, L1936)

```lean
theorem DPTheory.ShuffledFTRL.Chord.instMeasurableSingletonClassAtom :
∀ {N : ℕ}, MeasurableSingletonClass (DPTheory.ShuffledFTRL.Chord.Atom N)
```

### `DPTheory.ShuffledFTRL.Chord.altW_inl` (`theorem`, L1944)

```lean
theorem DPTheory.ShuffledFTRL.Chord.altW_inl :
∀ {N : ℕ} (c : DPTheory.ShuffledFTRL.Chord N) (i : Fin N), c.altW (Sum.inl i) = c.node i * c.q i
```

### `DPTheory.ShuffledFTRL.Chord.altW_top` (`theorem`, L1945)

```lean
theorem DPTheory.ShuffledFTRL.Chord.altW_top :
∀ {N : ℕ} (c : DPTheory.ShuffledFTRL.Chord N), c.altW (Sum.inr true) = c.top
```

### `DPTheory.ShuffledFTRL.Chord.altW_zero` (`theorem`, L1946)

```lean
theorem DPTheory.ShuffledFTRL.Chord.altW_zero :
∀ {N : ℕ} (c : DPTheory.ShuffledFTRL.Chord N), c.altW (Sum.inr false) = 0
```

### `DPTheory.ShuffledFTRL.Chord.nullW_inl` (`theorem`, L1947)

```lean
theorem DPTheory.ShuffledFTRL.Chord.nullW_inl :
∀ {N : ℕ} (c : DPTheory.ShuffledFTRL.Chord N) (i : Fin N), c.nullW (Sum.inl i) = c.q i
```

### `DPTheory.ShuffledFTRL.Chord.nullW_top` (`theorem`, L1948)

```lean
theorem DPTheory.ShuffledFTRL.Chord.nullW_top :
∀ {N : ℕ} (c : DPTheory.ShuffledFTRL.Chord N), c.nullW (Sum.inr true) = 0
```

### `DPTheory.ShuffledFTRL.Chord.nullW_zero` (`theorem`, L1949)

```lean
theorem DPTheory.ShuffledFTRL.Chord.nullW_zero :
∀ {N : ℕ} (c : DPTheory.ShuffledFTRL.Chord N), c.nullW (Sum.inr false) = 1 - ∑ i, c.q i
```

### `DPTheory.ShuffledFTRL.Chord.altW_nonneg` (`theorem`, L1951)

```lean
theorem DPTheory.ShuffledFTRL.Chord.altW_nonneg :
∀ {N : ℕ} (c : DPTheory.ShuffledFTRL.Chord N) (s : DPTheory.ShuffledFTRL.Chord.Atom N), 0 ≤ c.altW s
```

### `DPTheory.ShuffledFTRL.Chord.nullW_nonneg` (`theorem`, L1957)

```lean
theorem DPTheory.ShuffledFTRL.Chord.nullW_nonneg :
∀ {N : ℕ} (c : DPTheory.ShuffledFTRL.Chord N) (s : DPTheory.ShuffledFTRL.Chord.Atom N),
  0 ≤ c.nullW s
```

### `DPTheory.ShuffledFTRL.Chord.law_apply` (`theorem`, L1966)

```lean
theorem DPTheory.ShuffledFTRL.Chord.law_apply :
∀ {N : ℕ} {w : DPTheory.ShuffledFTRL.Chord.Atom N → ℝ} (s : DPTheory.ShuffledFTRL.Chord.Atom N),
  (DPTheory.ShuffledFTRL.Chord.law w) {s} = ENNReal.ofReal (w s)
```

### `DPTheory.ShuffledFTRL.Chord.law_prob` (`theorem`, L1974)

```lean
theorem DPTheory.ShuffledFTRL.Chord.law_prob :
∀ {N : ℕ} {w : DPTheory.ShuffledFTRL.Chord.Atom N → ℝ},
  (∀ (s : DPTheory.ShuffledFTRL.Chord.Atom N), 0 ≤ w s) →
    ∑ s, w s = 1 → MeasureTheory.IsProbabilityMeasure (DPTheory.ShuffledFTRL.Chord.law w)
```

### `DPTheory.ShuffledFTRL.Chord.alt_prob` (`theorem`, L1979)

```lean
theorem DPTheory.ShuffledFTRL.Chord.alt_prob :
∀ {N : ℕ} (c : DPTheory.ShuffledFTRL.Chord N),
  MeasureTheory.IsProbabilityMeasure (DPTheory.ShuffledFTRL.Chord.law c.altW)
```

### `DPTheory.ShuffledFTRL.Chord.null_prob` (`theorem`, L1983)

```lean
theorem DPTheory.ShuffledFTRL.Chord.null_prob :
∀ {N : ℕ} (c : DPTheory.ShuffledFTRL.Chord N),
  MeasureTheory.IsProbabilityMeasure (DPTheory.ShuffledFTRL.Chord.law c.nullW)
```

### `DPTheory.ShuffledFTRL.Chord.law_real` (`theorem`, L1986)

```lean
theorem DPTheory.ShuffledFTRL.Chord.law_real :
∀ {N : ℕ} {w : DPTheory.ShuffledFTRL.Chord.Atom N → ℝ},
  (∀ (s : DPTheory.ShuffledFTRL.Chord.Atom N), 0 ≤ w s) →
    ∀ (s : DPTheory.ShuffledFTRL.Chord.Atom N), (DPTheory.ShuffledFTRL.Chord.law w).real {s} = w s
```

### `DPTheory.ShuffledFTRL.Chord.hockey_eq` (`theorem`, L1989)

```lean
theorem DPTheory.ShuffledFTRL.Chord.hockey_eq :
∀ {N : ℕ} (c : DPTheory.ShuffledFTRL.Chord N) {a : ℝ},
  0 ≤ a →
    DPTheory.ShuffledFTRL.hockey (DPTheory.ShuffledFTRL.Chord.law c.altW)
        (DPTheory.ShuffledFTRL.Chord.law c.nullW) a =
      c.curve a
```

### `DPTheory.ShuffledFTRL.Chord.curve_zero` (`theorem`, L2003)

```lean
theorem DPTheory.ShuffledFTRL.Chord.curve_zero :
∀ {N : ℕ} (c : DPTheory.ShuffledFTRL.Chord N), c.curve 0 = 1
```

### `DPTheory.ShuffledFTRL.Chord.dominates` (`theorem`, L2009)

```lean
theorem DPTheory.ShuffledFTRL.Chord.dominates :
∀ {Ω : Type} [inst : MeasurableSpace Ω] {N : ℕ} (c : DPTheory.ShuffledFTRL.Chord N)
  {P Q : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
  [MeasureTheory.IsProbabilityMeasure Q],
  (∀ (i : Fin N), DPTheory.ShuffledFTRL.hockey P Q (c.node i) ≤ c.curve (c.node i)) →
    DPTheory.ShuffledFTRL.Dominated P Q (DPTheory.ShuffledFTRL.Chord.law c.altW)
      (DPTheory.ShuffledFTRL.Chord.law c.nullW)
```

### `DPTheory.ShuffledFTRL.Chord.tail_eq` (`theorem`, L2085)

```lean
theorem DPTheory.ShuffledFTRL.Chord.tail_eq :
∀ {N : ℕ} (c : DPTheory.ShuffledFTRL.Chord N) (E : ℕ) (a : ℝ),
  DPTheory.ShuffledFTRL.hockey
      (MeasureTheory.Measure.pi fun x => DPTheory.ShuffledFTRL.Chord.law c.altW)
      (MeasureTheory.Measure.pi fun x => DPTheory.ShuffledFTRL.Chord.law c.nullW) a =
    c.tail E a
```

### `DPTheory.ShuffledFTRL.Chord.tail_nonneg` (`theorem`, L2095)

```lean
theorem DPTheory.ShuffledFTRL.Chord.tail_nonneg :
∀ {N : ℕ} (c : DPTheory.ShuffledFTRL.Chord N) (E : ℕ) (a : ℝ), 0 ≤ c.tail E a
```

### `DPTheory.ShuffledFTRL.Chord.tail_le` (`theorem`, L2097)

```lean
theorem DPTheory.ShuffledFTRL.Chord.tail_le :
∀ {N : ℕ} (c : DPTheory.ShuffledFTRL.Chord N) (E : ℕ) {a : ℝ},
  0 ≤ a → c.tail E a ≤ ↑E * c.top + ∑ s, max (∏ j, c.node (s j) * c.q (s j) - a * ∏ j, c.q (s j)) 0
```

### `DPTheory.ShuffledFTRL.loosen` (`theorem`, L2163)

```lean
theorem DPTheory.ShuffledFTRL.loosen :
∀ {X Ω : Type} [inst : MeasurableSpace Ω] {M : X → MeasureTheory.Measure Ω} {Adj : X → X → Prop}
  {ε δ δ' : ℝ}, DPTheory.ProbApproxDP M Adj ε δ → δ ≤ δ' → DPTheory.ProbApproxDP M Adj ε δ'
```

### `DPTheory.ShuffledFTRL.avg_measurable` (`theorem`, L2179)

```lean
theorem DPTheory.ShuffledFTRL.avg_measurable :
∀ {ι W Ω : Type} [inst : Fintype ι] [inst_1 : MeasurableSpace W] [inst_2 : MeasurableSpace Ω]
  {μ : W → ι → MeasureTheory.Measure Ω},
  (∀ (i : ι), Measurable fun w => μ w i) → Measurable fun w => DPTheory.ShuffledFTRL.avg (μ w)
```

### `DPTheory.ShuffledFTRL.release_measurable` (`theorem`, L2188)

```lean
theorem DPTheory.ShuffledFTRL.release_measurable :
∀ {T d : ℕ} {X Slot : Type} [inst : Fintype Slot] {l : Fin T → ℝ} {W : Type}
  [inst_1 : MeasurableSpace W] (F : Matrix (Fin T) (Fin T) ℝ)
  (Q : W → DPTheory.ShuffledFTRL.Query T d X l) (τ : Slot → Fin T) (z : Slot → X),
  (∀ (j : Fin T) (x : X), Measurable fun p => (Q p.1).g j x p.2) →
    Measurable fun w => DPTheory.ShuffledFTRL.release F (Q w) τ z
```

### `DPTheory.ShuffledFTRL.instIsMarkovKernelForallFinForallHMulNatRealHiddenKOfNonemptyEquiv` (`theorem`, L2205)

```lean
theorem DPTheory.ShuffledFTRL.instIsMarkovKernelForallFinForallHMulNatRealHiddenKOfNonemptyEquiv :
∀ {T d n : ℕ} {X Slot : Type} [inst : Fintype Slot] [inst_1 : DecidableEq Slot] {l : Fin T → ℝ}
  (F : ℕ → Matrix (Fin T) (Fin T) ℝ) (A : DPTheory.ShuffledFTRL.Program (Fin (T * d) → ℝ) T d X l)
  (τ : Slot → Fin T) (e : ℕ) (x : Fin n → X) [Nonempty (Fin n ≃ Slot)],
  ProbabilityTheory.IsMarkovKernel (DPTheory.ShuffledFTRL.hiddenK F A τ e x)
```

### `DPTheory.ShuffledFTRL.one_epoch_dp` (`theorem`, L2221)

```lean
theorem DPTheory.ShuffledFTRL.one_epoch_dp :
∀ {k B d n : ℕ} {X : Type} {l : Fin (2 * k) → ℝ} [inst : DecidableEq X]
  [Nonempty (Fin n ≃ Fin (2 * k) × Fin B)] [Nonempty (Fin (2 * k) × Fin B)] {b : ℕ},
  b ≤ k →
    ∀ {F : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ},
      DPTheory.ShuffledFTRL.Banded b F →
        ∀ (Q : DPTheory.ShuffledFTRL.Query (2 * k) d X l) {μ : ℝ},
          0 ≤ μ →
            (∀ (j : Fin (2 * k)), (F.transpose * F) j j * l j ^ 2 ≤ μ ^ 2) →
              ∀ {ε : ℝ},
                0 ≤ ε →
                  DPTheory.ProbApproxDP
                    (DPTheory.ShuffledFTRL.hidden F Q (DPTheory.ShuffledFTRL.batch (2 * k) B))
                    DPTheory.HammingAdj ε (DPTheory.ShuffledFTRL.fairBound (Real.exp ε) μ μ)
```

### `DPTheory.ShuffledFTRL.multi_epoch_dp` (`theorem`, L2230)

```lean
theorem DPTheory.ShuffledFTRL.multi_epoch_dp :
∀ {k B d n : ℕ} {X : Type} {l : Fin (2 * k) → ℝ} [inst : DecidableEq X]
  [inst_1 : Nonempty (Fin n ≃ Fin (2 * k) × Fin B)] [Nonempty (Fin (2 * k) × Fin B)] {b N : ℕ},
  b ≤ k →
    ∀ {F : ℕ → Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ},
      (∀ (e : ℕ), DPTheory.ShuffledFTRL.Banded b (F e)) →
        ∀ (A : DPTheory.ShuffledFTRL.Program (Fin (2 * k * d) → ℝ) (2 * k) d X l) {μ : ℝ},
          0 ≤ μ →
            (∀ (e : ℕ) (j : Fin (2 * k)), ((F e).transpose * F e) j j * l j ^ 2 ≤ μ ^ 2) →
              ∀ (c : DPTheory.ShuffledFTRL.Chord N),
                (∀ (i : Fin N),
                    0 < c.node i →
                      DPTheory.ShuffledFTRL.fairBound (c.node i) μ μ ≤ c.curve (c.node i)) →
                  ∀ (E : ℕ) {ε : ℝ},
                    0 ≤ ε →
                      DPTheory.ProbApproxDP
                        (DPTheory.ShuffledFTRL.epochs F A (DPTheory.ShuffledFTRL.batch (2 * k) B) E)
                        DPTheory.HammingAdj ε (c.tail E (Real.exp ε))
```

### `DPTheory.ShuffledFTRL.multi_epoch_dp_nodes` (`theorem`, L2249)

```lean
theorem DPTheory.ShuffledFTRL.multi_epoch_dp_nodes :
∀ {k B d n : ℕ} {X : Type} {l : Fin (2 * k) → ℝ} [inst : DecidableEq X]
  [inst_1 : Nonempty (Fin n ≃ Fin (2 * k) × Fin B)] [Nonempty (Fin (2 * k) × Fin B)] {b N : ℕ},
  b ≤ k →
    ∀ {F : ℕ → Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ},
      (∀ (e : ℕ), DPTheory.ShuffledFTRL.Banded b (F e)) →
        ∀ (A : DPTheory.ShuffledFTRL.Program (Fin (2 * k * d) → ℝ) (2 * k) d X l) {μ : ℝ},
          0 ≤ μ →
            (∀ (e : ℕ) (j : Fin (2 * k)), ((F e).transpose * F e) j j * l j ^ 2 ≤ μ ^ 2) →
              ∀ (c : DPTheory.ShuffledFTRL.Chord N),
                (∀ (i : Fin N),
                    0 < c.node i →
                      DPTheory.ShuffledFTRL.fairBound (c.node i) μ μ ≤ c.curve (c.node i)) →
                  ∀ (E : ℕ) {ε : ℝ},
                    0 ≤ ε →
                      DPTheory.ProbApproxDP
                        (DPTheory.ShuffledFTRL.epochs F A (DPTheory.ShuffledFTRL.batch (2 * k) B) E)
                        DPTheory.HammingAdj ε
                        (↑E * c.top +
                          ∑ s, max (∏ j, c.node (s j) * c.q (s j) - Real.exp ε * ∏ j, c.q (s j)) 0)
```

### `DPTheory.ShuffledFTRL.fairBound_le_one` (`theorem`, L2279)

```lean
theorem DPTheory.ShuffledFTRL.fairBound_le_one :
∀ {lam : ℝ},
  0 < lam → ∀ {μ₁ μ₂ : ℝ}, 0 < μ₁ → 0 < μ₂ → DPTheory.ShuffledFTRL.fairBound lam μ₁ μ₂ ≤ 1
```

### `DPTheory.ShuffledFTRL.multi_epoch_dp_split` (`theorem`, L2288)

```lean
theorem DPTheory.ShuffledFTRL.multi_epoch_dp_split :
∀ {k B d n : ℕ} {X : Type} {l : Fin (2 * k) → ℝ} [inst : DecidableEq X]
  [inst_1 : Nonempty (Fin n ≃ Fin (2 * k) × Fin B)] [Nonempty (Fin (2 * k) × Fin B)] {b : ℕ},
  b ≤ k →
    ∀ {F : ℕ → Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ},
      (∀ (e : ℕ), DPTheory.ShuffledFTRL.Banded b (F e)) →
        ∀ (A : DPTheory.ShuffledFTRL.Program (Fin (2 * k * d) → ℝ) (2 * k) d X l) {μ : ℝ},
          0 < μ →
            (∀ (e : ℕ) (j : Fin (2 * k)), ((F e).transpose * F e) j j * l j ^ 2 ≤ μ ^ 2) →
              ∀ {E : ℕ},
                0 < E →
                  ∀ {ε : ℝ},
                    0 ≤ ε →
                      DPTheory.ProbApproxDP
                        (DPTheory.ShuffledFTRL.epochs F A (DPTheory.ShuffledFTRL.batch (2 * k) B) E)
                        DPTheory.HammingAdj ε
                        (↑E * DPTheory.ShuffledFTRL.fairBound (Real.exp (ε / ↑E)) μ μ)
```

### `DPTheory.ShuffledFTRL.martingale_measurable` (`theorem`, L2318)

```lean
theorem DPTheory.ShuffledFTRL.martingale_measurable :
∀ {α : Type} {K : ℕ} {q : DPTheory.ShuffledFTRL.Drift K α},
  (∀ (k : Fin K) (z : α), Measurable (q k z)) →
    ∀ (x y : α), Measurable (DPTheory.Paper17.adaptiveMartingale 1 K q x y)
```

### `DPTheory.ShuffledFTRL.martingale_law` (`theorem`, L2326)

```lean
theorem DPTheory.ShuffledFTRL.martingale_law :
∀ {α : Type} {K : ℕ} {q : DPTheory.ShuffledFTRL.Drift K α},
  (∀ (k : Fin K) (z : α), Measurable (q k z)) →
    ∀ {x y : α} {s : ℝ},
      (∀ (h : Fin K → ℝ), DPTheory.Paper17.adaptiveQuadVar 1 K q x y h = s ^ 2) →
        MeasureTheory.Measure.map (DPTheory.Paper17.adaptiveMartingale 1 K q x y)
            (DPTheory.ShuffledFTRL.law K q y) =
          MeasureTheory.Measure.map (fun z => s * z) DPTheory.ShuffledFTRL.γ
```

### `DPTheory.ShuffledFTRL.law_exact` (`theorem`, L2354)

```lean
theorem DPTheory.ShuffledFTRL.law_exact :
∀ {α : Type} {K : ℕ} {q : DPTheory.ShuffledFTRL.Drift K α},
  (∀ (k : Fin K) (z : α), Measurable (q k z)) →
    ∀ {x y : α} {s : ℝ},
      (∀ (h : Fin K → ℝ), DPTheory.Paper17.adaptiveQuadVar 1 K q x y h = s ^ 2) →
        ∀ (κ : ℝ),
          DPTheory.ShuffledFTRL.hockey (DPTheory.ShuffledFTRL.law K q x)
              (DPTheory.ShuffledFTRL.law K q y) κ =
            DPTheory.ShuffledFTRL.prof s κ
```

### `DPTheory.ShuffledFTRL.gauss_tail` (`theorem`, L2393)

```lean
theorem DPTheory.ShuffledFTRL.gauss_tail :
∀ (u z : ℝ),
  (ProbabilityTheory.gaussianReal u 1).real (Set.Ioi z) = DPTheory.Paper03.stdNormalCDF (u - z)
```

### `DPTheory.ShuffledFTRL.prof_lower` (`theorem`, L2402)

```lean
theorem DPTheory.ShuffledFTRL.prof_lower :
∀ (μ κ z : ℝ),
  DPTheory.Paper03.stdNormalCDF (μ - z) - κ * DPTheory.Paper03.stdNormalCDF (-z) ≤
    DPTheory.ShuffledFTRL.prof μ κ
```

### `DPTheory.ShuffledFTRL.prof_antitone` (`theorem`, L2407)

```lean
theorem DPTheory.ShuffledFTRL.prof_antitone :
∀ (μ : ℝ) {a b : ℝ}, a ≤ b → DPTheory.ShuffledFTRL.prof μ b ≤ DPTheory.ShuffledFTRL.prof μ a
```

### `DPTheory.ShuffledFTRL.prof_strict` (`theorem`, L2411)

```lean
theorem DPTheory.ShuffledFTRL.prof_strict :
∀ (ε : ℝ), StrictMonoOn (fun μ => DPTheory.ShuffledFTRL.prof μ (Real.exp ε)) (Set.Ioi 0)
```

### `DPTheory.ShuffledFTRL.prof_cont` (`theorem`, L2420)

```lean
theorem DPTheory.ShuffledFTRL.prof_cont :
∀ (ε : ℝ), ContinuousOn (fun μ => DPTheory.ShuffledFTRL.prof μ (Real.exp ε)) (Set.Ioi 0)
```

### `DPTheory.ShuffledFTRL.cdf_zero` (`theorem`, L2432)

```lean
theorem DPTheory.ShuffledFTRL.cdf_zero :
DPTheory.Paper03.stdNormalCDF 0 = 1 / 2
```

### `DPTheory.ShuffledFTRL.crit_exists` (`theorem`, L2437)

```lean
theorem DPTheory.ShuffledFTRL.crit_exists :
∀ {ε q : ℝ}, 0 ≤ ε → 0 < q → q < 1 → ∃! z, 0 < z ∧ DPTheory.ShuffledFTRL.prof (√z) (Real.exp ε) = q
```

### `DPTheory.ShuffledFTRL.crit_spec` (`theorem`, L2479)

```lean
theorem DPTheory.ShuffledFTRL.crit_spec :
∀ {ε q : ℝ},
  0 ≤ ε →
    0 < q →
      q < 1 →
        0 < DPTheory.ShuffledFTRL.crit ε q ∧
          DPTheory.ShuffledFTRL.prof (√(DPTheory.ShuffledFTRL.crit ε q)) (Real.exp ε) = q
```

### `DPTheory.ShuffledFTRL.prof_le_iff` (`theorem`, L2485)

```lean
theorem DPTheory.ShuffledFTRL.prof_le_iff :
∀ {ε q x : ℝ},
  0 ≤ ε →
    0 < q →
      q < 1 →
        0 < x →
          (DPTheory.ShuffledFTRL.prof (√x) (Real.exp ε) ≤ q ↔ x ≤ DPTheory.ShuffledFTRL.crit ε q)
```

### `DPTheory.ShuffledFTRL.frob_trace` (`theorem`, L2504)

```lean
theorem DPTheory.ShuffledFTRL.frob_trace :
∀ {ι : Type} [inst : Fintype ι] (G : Matrix ι ι ℝ), ∑ s, ∑ t, G s t ^ 2 = (G * G.transpose).trace
```

### `DPTheory.ShuffledFTRL.errorSq_eq_trace` (`theorem`, L2507)

```lean
theorem DPTheory.ShuffledFTRL.errorSq_eq_trace :
∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] (A F : Matrix ι ι ℝ),
  DPTheory.ShuffledFTRL.errorSq A F = (A.transpose * A * (F.transpose * F)⁻¹).trace
```

### `DPTheory.ShuffledFTRL.noise_var` (`theorem`, L2515)

```lean
theorem DPTheory.ShuffledFTRL.noise_var :
∀ {ι : Type} [inst : Fintype ι] (c : ι → ℝ),
  (∫ (z : ι → ℝ), (∑ t, c t * z t) ^ 2 ∂MeasureTheory.Measure.pi fun x => DPTheory.ShuffledFTRL.γ) =
    ∑ t, c t ^ 2
```

### `DPTheory.ShuffledFTRL.expected_error` (`theorem`, L2536)

```lean
theorem DPTheory.ShuffledFTRL.expected_error :
∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] (A F : Matrix ι ι ℝ),
  (∑ s,
      ∫ (z : ι → ℝ),
        (A * F⁻¹).mulVec z s ^ 2 ∂MeasureTheory.Measure.pi fun x => DPTheory.ShuffledFTRL.γ) =
    DPTheory.ShuffledFTRL.errorSq A F
```

### `DPTheory.ShuffledFTRL.factorization_error` (`theorem`, L2541)

```lean
theorem DPTheory.ShuffledFTRL.factorization_error :
∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {A B C : Matrix ι ι ℝ},
  IsUnit C.det →
    A = B * C →
      ∀ {σ : ℝ},
        σ ≠ 0 →
          DPTheory.ShuffledFTRL.errorSq A (σ⁻¹ • C) = σ ^ 2 * ∑ s, ∑ t, B s t ^ 2 ∧
            ∀ (j : ι), ((σ⁻¹ • C).transpose * σ⁻¹ • C) j j = (∑ t, C t j ^ 2) / σ ^ 2
```

### `DPTheory.ShuffledFTRL.utility_bound` (`theorem`, L2561)

```lean
theorem DPTheory.ShuffledFTRL.utility_bound :
∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {A F : Matrix ι ι ℝ},
  IsUnit F.det →
    ∀ (Q : Matrix ι ι ℝ),
      (∀ (v : ι → ℝ), ∑ i, Q.transpose.mulVec v i ^ 2 ≤ ∑ s, v s ^ 2) →
        ∀ {a : ι → ℝ},
          (∀ (i : ι), 0 ≤ a i) →
            (∀ (i : ι), a i ≤ (Q.transpose * A) i i) →
              ∑ i, a i ^ 2 / (F.transpose * F) i i ≤ DPTheory.ShuffledFTRL.errorSq A F
```

### `DPTheory.ShuffledFTRL.errorSq_diagonal` (`theorem`, L2583)

```lean
theorem DPTheory.ShuffledFTRL.errorSq_diagonal :
∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] (A : Matrix ι ι ℝ) {f : ι → ℝ},
  (∀ (i : ι), f i ≠ 0) →
    DPTheory.ShuffledFTRL.errorSq A (Matrix.diagonal f) = ∑ i, (A.transpose * A) i i / f i ^ 2
```

### `DPTheory.ShuffledFTRL.cauchy` (`theorem`, L2598)

```lean
theorem DPTheory.ShuffledFTRL.cauchy :
∀ {ι : Type} [inst : Fintype ι] {a x v : ι → ℝ},
  (∀ (i : ι), 0 < x i) →
    (∀ (i : ι), 0 ≤ v i) → (∑ i, a i * √(v i)) ^ 2 ≤ (∑ i, a i ^ 2 / x i) * ∑ i, v i * x i
```

### `DPTheory.ShuffledFTRL.time_div` (`theorem`, L2617)

```lean
theorem DPTheory.ShuffledFTRL.time_div :
∀ {E m : ℕ} (p : Fin E × Fin m), (DPTheory.ShuffledFTRL.time p).divNat = p.1
```

### `DPTheory.ShuffledFTRL.sum_time` (`theorem`, L2620)

```lean
theorem DPTheory.ShuffledFTRL.sum_time :
∀ {E m : ℕ} (φ : Fin (E * m) → ℝ), ∑ i, φ i = ∑ e, ∑ j, φ (DPTheory.ShuffledFTRL.time (e, j))
```

### `DPTheory.ShuffledFTRL.run_prob` (`theorem`, L2632)

```lean
theorem DPTheory.ShuffledFTRL.run_prob :
∀ {E m B n d : ℕ} {X : Type} (F : Matrix (Fin (E * m)) (Fin (E * m)) ℝ)
  (Q : DPTheory.ShuffledFTRL.Query (E * m) d X fun x => 1) (ω : Fin E → Fin n ≃ Fin m × Fin B)
  (x : Fin n → X), MeasureTheory.IsProbabilityMeasure (DPTheory.ShuffledFTRL.run F Q ω x)
```

### `DPTheory.ShuffledFTRL.run_null` (`theorem`, L2678)

```lean
theorem DPTheory.ShuffledFTRL.run_null :
∀ {E m B n d : ℕ} {X : Type} (F : Matrix (Fin (E * m)) (Fin (E * m)) ℝ) (hd : E ≤ d) {ρ : X → Bool}
  {c : X},
  ρ c = false →
    ∀ {w : Fin (E * m) → ℝ} (hw : ∀ (i : Fin (E * m)), w i ^ 2 ≤ 1)
      (ω : Fin E → Fin n ≃ Fin m × Fin B),
      (DPTheory.ShuffledFTRL.run F (DPTheory.ShuffledFTRL.probe hd ρ w hw) ω fun x => c) =
        DPTheory.ShuffledFTRL.law (E * m * d) (DPTheory.ShuffledFTRL.pathDrift B hd F w) none
```

### `DPTheory.ShuffledFTRL.run_path` (`theorem`, L2685)

```lean
theorem DPTheory.ShuffledFTRL.run_path :
∀ {E m B n d : ℕ} {X : Type} (F : Matrix (Fin (E * m)) (Fin (E * m)) ℝ) (hd : E ≤ d) {ρ : X → Bool}
  {a c : X},
  ρ a = true →
    ρ c = false →
      ∀ {w : Fin (E * m) → ℝ} (hw : ∀ (i : Fin (E * m)), w i ^ 2 ≤ 1)
        (ω : Fin E → Fin n ≃ Fin m × Fin B) (r : Fin n),
        DPTheory.ShuffledFTRL.run F (DPTheory.ShuffledFTRL.probe hd ρ w hw) ω
            (Function.update (fun x => c) r a) =
          DPTheory.ShuffledFTRL.law (E * m * d) (DPTheory.ShuffledFTRL.pathDrift B hd F w)
            (some (DPTheory.ShuffledFTRL.path ω r))
```

### `DPTheory.ShuffledFTRL.pathDrift_measurable` (`theorem`, L2705)

```lean
theorem DPTheory.ShuffledFTRL.pathDrift_measurable :
∀ {E m d : ℕ} (B : ℕ) (hd : E ≤ d) (F : Matrix (Fin (E * m)) (Fin (E * m)) ℝ) (w : Fin (E * m) → ℝ)
  (k : Fin (E * m * d)) (o : Option (Fin E → Fin m)),
  Measurable (DPTheory.ShuffledFTRL.pathDrift B hd F w k o)
```

### `DPTheory.ShuffledFTRL.orthogonal_sum` (`theorem`, L2709)

```lean
theorem DPTheory.ShuffledFTRL.orthogonal_sum :
∀ {ι κ : Type} [inst : Fintype ι] [inst_1 : Fintype κ] [inst_2 : DecidableEq κ] {f : ι → κ},
  Function.Injective f → ∀ (c : ι → ℝ), ∑ a, (∑ e, if a = f e then c e else 0) ^ 2 = ∑ e, c e ^ 2
```

### `DPTheory.ShuffledFTRL.shiftSq_nonneg` (`theorem`, L2728)

```lean
theorem DPTheory.ShuffledFTRL.shiftSq_nonneg :
∀ {E m : ℕ} (F : Matrix (Fin (E * m)) (Fin (E * m)) ℝ) (w : Fin (E * m) → ℝ) (S : Fin E → Fin m),
  0 ≤ DPTheory.ShuffledFTRL.shiftSq F w S
```

### `DPTheory.ShuffledFTRL.path_energy` (`theorem`, L2733)

```lean
theorem DPTheory.ShuffledFTRL.path_energy :
∀ {E m d : ℕ} (B : ℕ) (hd : E ≤ d) (F : Matrix (Fin (E * m)) (Fin (E * m)) ℝ) (w : Fin (E * m) → ℝ)
  (S : Fin E → Fin m) (h : Fin (E * m * d) → ℝ),
  DPTheory.Paper17.adaptiveQuadVar 1 (E * m * d) (DPTheory.ShuffledFTRL.pathDrift B hd F w) (some S)
      none h =
    √(DPTheory.ShuffledFTRL.shiftSq F w S) ^ 2
```

### `DPTheory.ShuffledFTRL.path_exact` (`theorem`, L2748)

```lean
theorem DPTheory.ShuffledFTRL.path_exact :
∀ {E m d : ℕ} (B : ℕ) (hd : E ≤ d) (F : Matrix (Fin (E * m)) (Fin (E * m)) ℝ) (w : Fin (E * m) → ℝ)
  (S : Fin E → Fin m) (κ : ℝ),
  DPTheory.ShuffledFTRL.hockey
      (DPTheory.ShuffledFTRL.law (E * m * d) (DPTheory.ShuffledFTRL.pathDrift B hd F w) (some S))
      (DPTheory.ShuffledFTRL.law (E * m * d) (DPTheory.ShuffledFTRL.pathDrift B hd F w) none) κ =
    DPTheory.ShuffledFTRL.prof (√(DPTheory.ShuffledFTRL.shiftSq F w S)) κ
```

### `DPTheory.ShuffledFTRL.sum_paths` (`theorem`, L2755)

```lean
theorem DPTheory.ShuffledFTRL.sum_paths :
∀ {E m B n : ℕ} [Nonempty (Fin n ≃ Fin m × Fin B)] [Nonempty (Fin m × Fin B)] (r : Fin n)
  (φ : (Fin E → Fin m) → ℝ),
  (∑ ω, φ (DPTheory.ShuffledFTRL.path ω r)) / ↑(Fintype.card (Fin E → Fin n ≃ Fin m × Fin B)) =
    (∑ S, φ S) / ↑m ^ E
```

### `DPTheory.ShuffledFTRL.union_test` (`theorem`, L2806)

```lean
theorem DPTheory.ShuffledFTRL.union_test :
∀ {ι Ω : Type} [inst : Fintype ι] [Nonempty ι] [inst_2 : MeasurableSpace Ω]
  (P : ι → MeasureTheory.Measure Ω) (Q : MeasureTheory.Measure Ω)
  [∀ (i : ι), MeasureTheory.IsProbabilityMeasure (P i)] [MeasureTheory.IsProbabilityMeasure Q],
  (∀ (i : ι), (P i).AbsolutelyContinuous Q) →
    ∀ {a : ℝ},
      0 ≤ a →
        (∑ i, DPTheory.ShuffledFTRL.hockey (P i) Q (↑(Fintype.card ι) * a)) / ↑(Fintype.card ι) ≤
          DPTheory.ShuffledFTRL.hockey (DPTheory.ShuffledFTRL.avg P) Q a
```

### `DPTheory.ShuffledFTRL.component_test` (`theorem`, L2828)

```lean
theorem DPTheory.ShuffledFTRL.component_test :
∀ {ι Ω : Type} [inst : Fintype ι] [inst_1 : MeasurableSpace Ω] (P : ι → MeasureTheory.Measure Ω)
  {P₁ Q : MeasureTheory.Measure Ω} [∀ (i : ι), MeasureTheory.IsProbabilityMeasure (P i)]
  [MeasureTheory.IsProbabilityMeasure Q] [MeasureTheory.IsProbabilityMeasure P₁] {a p : ℝ},
  0 < p →
    ∀ (s : Finset ι),
      (∀ i ∈ s, P i = P₁) →
        p * ↑(Fintype.card ι) ≤ ↑s.card →
          0 < Fintype.card ι →
            p * DPTheory.ShuffledFTRL.hockey P₁ Q (a / p) ≤
              DPTheory.ShuffledFTRL.hockey (DPTheory.ShuffledFTRL.avg P) Q a
```

### `DPTheory.ShuffledFTRL.probe_adj` (`theorem`, L2851)

```lean
theorem DPTheory.ShuffledFTRL.probe_adj :
∀ {n : ℕ} {X : Type} [inst : DecidableEq X] (r : Fin n) (a c : X),
  DPTheory.HammingAdj (Function.update (fun x => c) r a) fun x => c
```

### `DPTheory.ShuffledFTRL.gram_pos` (`theorem`, L2859)

```lean
theorem DPTheory.ShuffledFTRL.gram_pos :
∀ {E m : ℕ} {F : Matrix (Fin (E * m)) (Fin (E * m)) ℝ},
  IsUnit F.det → ∀ (i : Fin (E * m)), 0 < (F.transpose * F) i i
```

### `DPTheory.ShuffledFTRL.one_sq_le` (`theorem`, L2868)

```lean
theorem DPTheory.ShuffledFTRL.one_sq_le :
∀ {E m : ℕ} (i : Fin (E * m)), (fun x => 1) i ^ 2 ≤ 1
```

### `DPTheory.ShuffledFTRL.fixed_test` (`theorem`, L2870)

```lean
theorem DPTheory.ShuffledFTRL.fixed_test :
∀ {E m B n d : ℕ} {X : Type} [inst : DecidableEq X] {F : Matrix (Fin (E * m)) (Fin (E * m)) ℝ}
  {ε δ : ℝ} [Nontrivial X],
  E ≤ d →
    ∀ (o : Fin n ≃ Fin m × Fin B),
      (∀ (Q : DPTheory.ShuffledFTRL.Query (E * m) d X fun x => 1),
          DPTheory.ProbApproxDP (DPTheory.ShuffledFTRL.fixedOrder F Q o) DPTheory.HammingAdj ε δ) →
        ∀ (j : Fin m),
          0 < B →
            DPTheory.ShuffledFTRL.prof
                (√(∑ e,
                    (F.transpose * F) (DPTheory.ShuffledFTRL.time (e, j))
                      (DPTheory.ShuffledFTRL.time (e, j))))
                (Real.exp ε) ≤
              δ
```

### `DPTheory.ShuffledFTRL.floor_fixed` (`theorem`, L2886)

```lean
theorem DPTheory.ShuffledFTRL.floor_fixed :
∀ {E m B n d : ℕ} {X : Type} [inst : DecidableEq X] {F A : Matrix (Fin (E * m)) (Fin (E * m)) ℝ}
  {ε δ : ℝ} [Nontrivial X],
  E ≤ d →
    0 < E →
      0 < B →
        ∀ (o : Fin n ≃ Fin m × Fin B),
          IsUnit F.det →
            0 ≤ ε →
              0 < δ →
                δ < 1 →
                  (∀ (Q : DPTheory.ShuffledFTRL.Query (E * m) d X fun x => 1),
                      DPTheory.ProbApproxDP (DPTheory.ShuffledFTRL.fixedOrder F Q o)
                        DPTheory.HammingAdj ε δ) →
                    ∀ (Qs : Matrix (Fin (E * m)) (Fin (E * m)) ℝ),
                      (∀ (v : Fin (E * m) → ℝ), ∑ i, Qs.transpose.mulVec v i ^ 2 ≤ ∑ s, v s ^ 2) →
                        ∀ {a : Fin (E * m) → ℝ},
                          (∀ (i : Fin (E * m)), 0 ≤ a i) →
                            (∀ (i : Fin (E * m)), a i ≤ (Qs.transpose * A) i i) →
                              ∑ j,
                                  (∑ e, a (DPTheory.ShuffledFTRL.time (e, j))) ^ 2 /
                                    DPTheory.ShuffledFTRL.crit ε δ ≤
                                DPTheory.ShuffledFTRL.errorSq A F
```

### `DPTheory.ShuffledFTRL.sum_weighted` (`theorem`, L2906)

```lean
theorem DPTheory.ShuffledFTRL.sum_weighted :
∀ {E m : ℕ},
  ↑m ≠ 0 →
    ∀ {v : Fin E → Fin m → ℝ},
      (∀ (e : Fin E), ∑ j, v e j = ↑m) →
        ∀ (e₀ : Fin E) (x : Fin m → ℝ),
          (∑ S, (∏ e, v e (S e)) * x (S e₀)) / ↑m ^ E = (∑ j, v e₀ j * x j) / ↑m
```

### `DPTheory.ShuffledFTRL.sum_coordinate` (`theorem`, L2926)

```lean
theorem DPTheory.ShuffledFTRL.sum_coordinate :
∀ {E m : ℕ}, ↑m ≠ 0 → ∀ (e₀ : Fin E) (x : Fin m → ℝ), (∑ S, x (S e₀)) / ↑m ^ E = (∑ j, x j) / ↑m
```

### `DPTheory.ShuffledFTRL.public_test` (`theorem`, L2930)

```lean
theorem DPTheory.ShuffledFTRL.public_test :
∀ {E m B n d : ℕ} {X : Type} [inst : DecidableEq X] {F : Matrix (Fin (E * m)) (Fin (E * m)) ℝ}
  {ε δ : ℝ} [Nontrivial X] [Nonempty (Fin n ≃ Fin m × Fin B)] [Nonempty (Fin m × Fin B)],
  E ≤ d →
    (∀ (Q : DPTheory.ShuffledFTRL.Query (E * m) d X fun x => 1),
        DPTheory.ProbApproxDP (DPTheory.ShuffledFTRL.publicOrder F Q) DPTheory.HammingAdj ε δ) →
      (∑ S,
            DPTheory.ShuffledFTRL.prof (√(DPTheory.ShuffledFTRL.shiftSq F (fun x => 1) S))
              (Real.exp ε)) /
          ↑m ^ E ≤
        δ
```

### `DPTheory.ShuffledFTRL.le_conj` (`theorem`, L2955)

```lean
theorem DPTheory.ShuffledFTRL.le_conj :
∀ {ε τ M y x : ℝ},
  0 ≤ τ →
    0 ≤ y →
      x ∈ Set.Icc 0 M →
        y * x ≤
          DPTheory.ShuffledFTRL.conj ε τ M y + τ * DPTheory.ShuffledFTRL.prof (√x) (Real.exp ε)
```

### `DPTheory.ShuffledFTRL.diag_le_shift` (`theorem`, L2969)

```lean
theorem DPTheory.ShuffledFTRL.diag_le_shift :
∀ {E m : ℕ} (F : Matrix (Fin (E * m)) (Fin (E * m)) ℝ) (S : Fin E → Fin m) (e : Fin E),
  (F.transpose * F) (DPTheory.ShuffledFTRL.time (e, S e)) (DPTheory.ShuffledFTRL.time (e, S e)) ≤
    DPTheory.ShuffledFTRL.shiftSq F (fun x => 1) S
```

### `DPTheory.ShuffledFTRL.prof_sqrt_mono` (`theorem`, L2978)

```lean
theorem DPTheory.ShuffledFTRL.prof_sqrt_mono :
∀ {x y : ℝ},
  0 < x →
    x ≤ y →
      ∀ (ω : ℝ),
        DPTheory.ShuffledFTRL.prof (√x) (Real.exp ω) ≤ DPTheory.ShuffledFTRL.prof (√y) (Real.exp ω)
```

### `DPTheory.ShuffledFTRL.single_of_average` (`theorem`, L2982)

```lean
theorem DPTheory.ShuffledFTRL.single_of_average :
∀ {E m : ℕ} {F : Matrix (Fin (E * m)) (Fin (E * m)) ℝ} {δ : ℝ},
  ↑m ≠ 0 →
    IsUnit F.det →
      ∀ {ω : ℝ},
        (∑ S,
                DPTheory.ShuffledFTRL.prof (√(DPTheory.ShuffledFTRL.shiftSq F (fun x => 1) S))
                  (Real.exp ω)) /
              ↑m ^ E ≤
            δ →
          ∀ (e : Fin E) (j : Fin m),
            DPTheory.ShuffledFTRL.prof
                (√((F.transpose * F) (DPTheory.ShuffledFTRL.time (e, j))
                    (DPTheory.ShuffledFTRL.time (e, j))))
                (Real.exp ω) ≤
              ↑m * δ
```

### `DPTheory.ShuffledFTRL.floor_public` (`theorem`, L2999)

```lean
theorem DPTheory.ShuffledFTRL.floor_public :
∀ {E m B n d : ℕ} {X : Type} [inst : DecidableEq X] {F A : Matrix (Fin (E * m)) (Fin (E * m)) ℝ}
  {ε δ : ℝ} [Nontrivial X] [Nonempty (Fin n ≃ Fin m × Fin B)] [Nonempty (Fin m × Fin B)],
  E ≤ d →
    0 < E →
      IsUnit F.det →
        0 ≤ ε →
          0 < δ →
            ↑m * δ < 1 →
              (∀ (Q : DPTheory.ShuffledFTRL.Query (E * m) d X fun x => 1),
                  DPTheory.ProbApproxDP (DPTheory.ShuffledFTRL.publicOrder F Q) DPTheory.HammingAdj
                    ε δ) →
                ∀ (Qs : Matrix (Fin (E * m)) (Fin (E * m)) ℝ),
                  (∀ (v : Fin (E * m) → ℝ), ∑ i, Qs.transpose.mulVec v i ^ 2 ≤ ∑ s, v s ^ 2) →
                    ∀ {a : Fin (E * m) → ℝ},
                      (∀ (i : Fin (E * m)), 0 ≤ a i) →
                        (∀ (i : Fin (E * m)), a i ≤ (Qs.transpose * A) i i) →
                          ∀ {v : Fin E → Fin m → ℝ},
                            (∀ (e : Fin E) (j : Fin m), 0 < v e j) →
                              (∀ (e : Fin E), ∑ j, v e j = ↑m) →
                                ∀ {τ : ℝ},
                                  0 < τ →
                                    (∑ e, ∑ j, a (DPTheory.ShuffledFTRL.time (e, j)) * √(v e j)) ^
                                          2 /
                                        (↑m *
                                          (τ * δ +
                                            (∑ S,
                                                DPTheory.ShuffledFTRL.conj ε τ
                                                  (↑E * DPTheory.ShuffledFTRL.crit ε (↑m * δ))
                                                  (∏ e, v e (S e))) /
                                              ↑m ^ E)) ≤
                                      DPTheory.ShuffledFTRL.errorSq A F
```

### `DPTheory.ShuffledFTRL.hidden_mixture` (`theorem`, L3071)

```lean
theorem DPTheory.ShuffledFTRL.hidden_mixture :
∀ {E m B n : ℕ} [Nonempty (Fin n ≃ Fin m × Fin B)] [Nonempty (Fin m × Fin B)] (r : Fin n) {Ω : Type}
  [inst : MeasurableSpace Ω] (P : (Fin E → Fin m) → MeasureTheory.Measure Ω)
  [∀ (S : Fin E → Fin m), MeasureTheory.IsProbabilityMeasure (P S)] [Nonempty (Fin E → Fin m)],
  (DPTheory.ShuffledFTRL.avg fun ω => P (DPTheory.ShuffledFTRL.path ω r)) =
    DPTheory.ShuffledFTRL.avg P
```

### `DPTheory.ShuffledFTRL.hidden_pair` (`theorem`, L3081)

```lean
theorem DPTheory.ShuffledFTRL.hidden_pair :
∀ {E m B n d : ℕ} {X : Type} [inst : DecidableEq X] {F : Matrix (Fin (E * m)) (Fin (E * m)) ℝ}
  {ε δ : ℝ} [Nontrivial X] [Nonempty (Fin n ≃ Fin m × Fin B)] [Nonempty (Fin m × Fin B)]
  (hd : E ≤ d),
  (∀ (Q : DPTheory.ShuffledFTRL.Query (E * m) d X fun x => 1),
      DPTheory.ProbApproxDP (DPTheory.ShuffledFTRL.hiddenOrder B F Q) DPTheory.HammingAdj ε δ) →
    ∀ {w : Fin (E * m) → ℝ},
      (∀ (i : Fin (E * m)), w i ^ 2 ≤ 1) →
        DPTheory.ShuffledFTRL.hockey
            (DPTheory.ShuffledFTRL.avg fun S =>
              DPTheory.ShuffledFTRL.law (E * m * d) (DPTheory.ShuffledFTRL.pathDrift B hd F w)
                (some S))
            (DPTheory.ShuffledFTRL.law (E * m * d) (DPTheory.ShuffledFTRL.pathDrift B hd F w) none)
            (Real.exp ε) ≤
          δ
```

### `DPTheory.ShuffledFTRL.hidden_union` (`theorem`, L3112)

```lean
theorem DPTheory.ShuffledFTRL.hidden_union :
∀ {E m B n d : ℕ} {X : Type} [inst : DecidableEq X] {F : Matrix (Fin (E * m)) (Fin (E * m)) ℝ}
  {ε δ : ℝ} [Nontrivial X] [Nonempty (Fin n ≃ Fin m × Fin B)] [Nonempty (Fin m × Fin B)],
  E ≤ d →
    (∀ (Q : DPTheory.ShuffledFTRL.Query (E * m) d X fun x => 1),
        DPTheory.ProbApproxDP (DPTheory.ShuffledFTRL.hiddenOrder B F Q) DPTheory.HammingAdj ε δ) →
      (∑ S,
            DPTheory.ShuffledFTRL.prof (√(DPTheory.ShuffledFTRL.shiftSq F (fun x => 1) S))
              (Real.exp (ε + ↑E * Real.log ↑m))) /
          ↑m ^ E ≤
        δ
```

### `DPTheory.ShuffledFTRL.hidden_single` (`theorem`, L3135)

```lean
theorem DPTheory.ShuffledFTRL.hidden_single :
∀ {E m B n d : ℕ} {X : Type} [inst : DecidableEq X] {F : Matrix (Fin (E * m)) (Fin (E * m)) ℝ}
  {ε δ : ℝ} [Nontrivial X] [Nonempty (Fin n ≃ Fin m × Fin B)] [Nonempty (Fin m × Fin B)],
  E ≤ d →
    (∀ (Q : DPTheory.ShuffledFTRL.Query (E * m) d X fun x => 1),
        DPTheory.ProbApproxDP (DPTheory.ShuffledFTRL.hiddenOrder B F Q) DPTheory.HammingAdj ε δ) →
      ∀ (e : Fin E) (j : Fin m),
        DPTheory.ShuffledFTRL.prof
            (√((F.transpose * F) (DPTheory.ShuffledFTRL.time (e, j))
                (DPTheory.ShuffledFTRL.time (e, j))))
            (Real.exp (ε + Real.log ↑m)) ≤
          ↑m * δ
```

### `DPTheory.ShuffledFTRL.floor_independent` (`theorem`, L3185)

```lean
theorem DPTheory.ShuffledFTRL.floor_independent :
∀ {E m B n d : ℕ} {X : Type} [inst : DecidableEq X] {ε δ : ℝ} [Nontrivial X]
  [Nonempty (Fin n ≃ Fin m × Fin B)] [Nonempty (Fin m × Fin B)],
  E ≤ d →
    0 < E →
      ∀ {f : Fin (E * m) → ℝ},
        (∀ (i : Fin (E * m)), f i ≠ 0) →
          0 ≤ ε →
            0 < δ →
              ↑m * δ < 1 →
                (∀ (Q : DPTheory.ShuffledFTRL.Query (E * m) d X fun x => 1),
                    DPTheory.ProbApproxDP
                      (DPTheory.ShuffledFTRL.hiddenOrder B (Matrix.diagonal f) Q)
                      DPTheory.HammingAdj ε δ) →
                  ∀ (A : Matrix (Fin (E * m)) (Fin (E * m)) ℝ) {y κ : ℝ},
                    0 < κ →
                      (∀ x ∈ Set.Icc 0 (↑E * DPTheory.ShuffledFTRL.crit (ε + Real.log ↑m) (↑m * δ)),
                          δ + κ * (x - y) ≤
                            DPTheory.ShuffledFTRL.prof (√x) (Real.exp (ε + ↑E * Real.log ↑m))) →
                        (∑ i, √((A.transpose * A) i i)) ^ 2 / (↑m * y) ≤
                          DPTheory.ShuffledFTRL.errorSq A (Matrix.diagonal f)
```

### `DPTheory.ShuffledFTRL.slope_pos` (`theorem`, L3257)

```lean
theorem DPTheory.ShuffledFTRL.slope_pos :
∀ (a : ℝ) {x : ℝ}, 0 < x → 0 < DPTheory.ShuffledFTRL.slope a x
```

### `DPTheory.ShuffledFTRL.arg_deriv` (`theorem`, L3260)

```lean
theorem DPTheory.ShuffledFTRL.arg_deriv :
∀ (a c : ℝ) {s : ℝ}, 0 < s → HasDerivAt (fun s => c * s - a / s) (c + a / s ^ 2) s
```

### `DPTheory.ShuffledFTRL.pdf_symm` (`theorem`, L3268)

```lean
theorem DPTheory.ShuffledFTRL.pdf_symm :
∀ (a : ℝ) {s : ℝ},
  0 < s →
    Real.exp a * DPTheory.Paper17.stdNormalPDF (-(1 / 2) * s - a / s) =
      DPTheory.Paper17.stdNormalPDF (1 / 2 * s - a / s)
```

### `DPTheory.ShuffledFTRL.delta_deriv` (`theorem`, L3276)

```lean
theorem DPTheory.ShuffledFTRL.delta_deriv :
∀ (a : ℝ) {s : ℝ},
  0 < s →
    HasDerivAt (fun s => DPTheory.ExactContinualCountingConstants.analyticDelta s a)
      (DPTheory.Paper17.stdNormalPDF (1 / 2 * s - a / s)) s
```

### `DPTheory.ShuffledFTRL.prof_deriv` (`theorem`, L3292)

```lean
theorem DPTheory.ShuffledFTRL.prof_deriv :
∀ (a : ℝ) {x : ℝ},
  0 < x →
    HasDerivAt (fun x => DPTheory.ShuffledFTRL.prof (√x) (Real.exp a))
      (DPTheory.ShuffledFTRL.slope a x) x
```

### `DPTheory.ShuffledFTRL.slope_log` (`theorem`, L3303)

```lean
theorem DPTheory.ShuffledFTRL.slope_log :
∀ (a : ℝ) {x : ℝ},
  0 < x →
    DPTheory.ShuffledFTRL.slope a x =
      (√(2 * Real.pi))⁻¹ / 2 * Real.exp (a / 2) *
        Real.exp (-x / 8 - a ^ 2 / 2 * x⁻¹ - Real.log x / 2)
```

### `DPTheory.ShuffledFTRL.exponent_deriv` (`theorem`, L3316)

```lean
theorem DPTheory.ShuffledFTRL.exponent_deriv :
∀ (a : ℝ) {x : ℝ},
  0 < x →
    HasDerivAt (fun x => -x / 8 - a ^ 2 / 2 * x⁻¹ - Real.log x / 2)
      ((4 * (1 + a ^ 2) - (x + 2) ^ 2) / (8 * x ^ 2)) x
```

### `DPTheory.ShuffledFTRL.slope_le` (`theorem`, L3325)

```lean
theorem DPTheory.ShuffledFTRL.slope_le :
∀ {a x y : ℝ},
  -x / 8 - a ^ 2 / 2 * x⁻¹ - Real.log x / 2 ≤ -y / 8 - a ^ 2 / 2 * y⁻¹ - Real.log y / 2 →
    0 < x → 0 < y → DPTheory.ShuffledFTRL.slope a x ≤ DPTheory.ShuffledFTRL.slope a y
```

### `DPTheory.ShuffledFTRL.slope_mono` (`theorem`, L3330)

```lean
theorem DPTheory.ShuffledFTRL.slope_mono :
∀ {a x y : ℝ},
  0 < x →
    x ≤ y →
      y ≤ DPTheory.ShuffledFTRL.inflection a →
        DPTheory.ShuffledFTRL.slope a x ≤ DPTheory.ShuffledFTRL.slope a y
```

### `DPTheory.ShuffledFTRL.slope_anti` (`theorem`, L3346)

```lean
theorem DPTheory.ShuffledFTRL.slope_anti :
∀ {a x y : ℝ},
  0 < x →
    x ≤ y →
      DPTheory.ShuffledFTRL.inflection a ≤ x →
        DPTheory.ShuffledFTRL.slope a y ≤ DPTheory.ShuffledFTRL.slope a x
```

### `DPTheory.ShuffledFTRL.rise_ge` (`theorem`, L3362)

```lean
theorem DPTheory.ShuffledFTRL.rise_ge :
∀ {a u v c : ℝ},
  0 < u →
    u ≤ v →
      (∀ z ∈ Set.Icc u v, c ≤ DPTheory.ShuffledFTRL.slope a z) →
        c * (v - u) ≤
          DPTheory.ShuffledFTRL.prof (√v) (Real.exp a) -
            DPTheory.ShuffledFTRL.prof (√u) (Real.exp a)
```

### `DPTheory.ShuffledFTRL.rise_le` (`theorem`, L3372)

```lean
theorem DPTheory.ShuffledFTRL.rise_le :
∀ {a u v c : ℝ},
  0 < u →
    u ≤ v →
      (∀ z ∈ Set.Icc u v, DPTheory.ShuffledFTRL.slope a z ≤ c) →
        DPTheory.ShuffledFTRL.prof (√v) (Real.exp a) -
            DPTheory.ShuffledFTRL.prof (√u) (Real.exp a) ≤
          c * (v - u)
```

### `DPTheory.ShuffledFTRL.tangent_check` (`theorem`, L3382)

```lean
theorem DPTheory.ShuffledFTRL.tangent_check :
∀ {a y M : ℝ},
  0 ≤ a →
    0 < y →
      y ≤ DPTheory.ShuffledFTRL.inflection a →
        DPTheory.ShuffledFTRL.prof (√y) (Real.exp a) + DPTheory.ShuffledFTRL.slope a y * (M - y) ≤
            DPTheory.ShuffledFTRL.prof (√M) (Real.exp a) →
          ∀ x ∈ Set.Icc 0 M,
            DPTheory.ShuffledFTRL.prof (√y) (Real.exp a) +
                DPTheory.ShuffledFTRL.slope a y * (x - y) ≤
              DPTheory.ShuffledFTRL.prof (√x) (Real.exp a)
```

### `DPTheory.ShuffledFTRL.floor_independent_scalar` (`theorem`, L3426)

```lean
theorem DPTheory.ShuffledFTRL.floor_independent_scalar :
∀ {E m B n d : ℕ} {X : Type} [inst : DecidableEq X] {ε δ : ℝ} [Nontrivial X]
  [Nonempty (Fin n ≃ Fin m × Fin B)] [Nonempty (Fin m × Fin B)],
  E ≤ d →
    0 < E →
      ∀ {f : Fin (E * m) → ℝ},
        (∀ (i : Fin (E * m)), f i ≠ 0) →
          0 ≤ ε →
            0 < δ →
              ↑m * δ < 1 →
                (∀ (Q : DPTheory.ShuffledFTRL.Query (E * m) d X fun x => 1),
                    DPTheory.ProbApproxDP
                      (DPTheory.ShuffledFTRL.hiddenOrder B (Matrix.diagonal f) Q)
                      DPTheory.HammingAdj ε δ) →
                  ∀ (A : Matrix (Fin (E * m)) (Fin (E * m)) ℝ),
                    DPTheory.ShuffledFTRL.crit (ε + ↑E * Real.log ↑m) δ ≤
                        DPTheory.ShuffledFTRL.inflection (ε + ↑E * Real.log ↑m) →
                      δ +
                            DPTheory.ShuffledFTRL.slope (ε + ↑E * Real.log ↑m)
                                (DPTheory.ShuffledFTRL.crit (ε + ↑E * Real.log ↑m) δ) *
                              (↑E * DPTheory.ShuffledFTRL.crit (ε + Real.log ↑m) (↑m * δ) -
                                DPTheory.ShuffledFTRL.crit (ε + ↑E * Real.log ↑m) δ) ≤
                          DPTheory.ShuffledFTRL.prof
                            (√(↑E * DPTheory.ShuffledFTRL.crit (ε + Real.log ↑m) (↑m * δ)))
                            (Real.exp (ε + ↑E * Real.log ↑m)) →
                        (∑ i, √((A.transpose * A) i i)) ^ 2 /
                            (↑m * DPTheory.ShuffledFTRL.crit (ε + ↑E * Real.log ↑m) δ) ≤
                          DPTheory.ShuffledFTRL.errorSq A (Matrix.diagonal f)
```

### `DPTheory.ShuffledFTRL.collision_count` (`theorem`, L3455)

```lean
theorem DPTheory.ShuffledFTRL.collision_count :
∀ {m g : ℕ}, g < m → {p | m + ↑p.2 = ↑p.1 + g}.card = g
```

### `DPTheory.ShuffledFTRL.boundary_moment` (`theorem`, L3473)

```lean
theorem DPTheory.ShuffledFTRL.boundary_moment :
∀ {m b : ℕ},
  0 < b →
    b ≤ m →
      ∀ (c : ℝ),
        (∑ p, Real.exp (c * DPTheory.ShuffledFTRL.overlap b (↑m + ↑↑p.2 - ↑↑p.1))) / ↑m ^ 2 =
          1 + ∑ g ∈ Finset.Ico 1 b, ↑g / ↑m ^ 2 * (Real.exp (c * (1 - ↑g / ↑b)) - 1)
```

### `DPTheory.ShuffledFTRL.worst_overlap` (`theorem`, L3512)

```lean
theorem DPTheory.ShuffledFTRL.worst_overlap :
∀ {m b : ℕ},
  0 < b →
    b ≤ m →
      ∀ (n : ℕ),
        IsGreatest {r | ∃ S, (∀ (e : ℕ), S e < m) ∧ r = DPTheory.ShuffledFTRL.totalOverlap m b n S}
          (↑((n + 1) / 2) * (1 - 1 / ↑b))
```

### `DPTheory.ShuffledFTRL.vConst_mono` (`theorem`, L3585)

```lean
theorem DPTheory.ShuffledFTRL.vConst_mono :
∀ {s t : ℝ}, 0 ≤ s → s ≤ t → DPTheory.ShuffledFTRL.vConst s ≤ DPTheory.ShuffledFTRL.vConst t
```

### `DPTheory.ShuffledFTRL.kConst_mono` (`theorem`, L3593)

```lean
theorem DPTheory.ShuffledFTRL.kConst_mono :
∀ {s t : ℝ}, 0 ≤ s → s ≤ t → DPTheory.ShuffledFTRL.kConst s ≤ DPTheory.ShuffledFTRL.kConst t
```

### `DPTheory.ShuffledFTRL.uConst_mono` (`theorem`, L3620)

```lean
theorem DPTheory.ShuffledFTRL.uConst_mono :
∀ {k : ℕ},
  0 < k →
    ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → DPTheory.ShuffledFTRL.uConst k s ≤ DPTheory.ShuffledFTRL.uConst k t
```

### `DPTheory.ShuffledFTRL.signQuery_adaptive` (`theorem`, L3657)

```lean
theorem DPTheory.ShuffledFTRL.signQuery_adaptive :
∀ {T : ℕ} (j : Fin T),
  0 < ↑j →
    ∃ h h',
      (DPTheory.ShuffledFTRL.signQuery T).g j true h ≠
        (DPTheory.ShuffledFTRL.signQuery T).g j true h'
```

### `DPTheory.ShuffledFTRL.sign_energy` (`theorem`, L3672)

```lean
theorem DPTheory.ShuffledFTRL.sign_energy :
∀ {T : ℕ} {Slot : Type} [inst : Fintype Slot] {F : Matrix (Fin T) (Fin T) ℝ} {τ : Slot → Fin T},
  (∀ (t j : Fin T), ↑t < ↑j → F t j = 0) →
    ∀ {z z' : Slot → Bool} {u : Slot},
      (∀ (v : Slot), v ≠ u → z v = z' v) →
        z u ≠ z' u →
          ∀ (y : Fin (T * 1) → ℝ),
            DPTheory.Paper17.adaptiveQuadVar 1 (T * 1)
                (DPTheory.ShuffledFTRL.mean F (DPTheory.ShuffledFTRL.signQuery T) τ) z z' y =
              √((F.transpose * F) (τ u) (τ u)) ^ 2
```

### `DPTheory.ShuffledFTRL.disclosed_exact` (`theorem`, L3693)

```lean
theorem DPTheory.ShuffledFTRL.disclosed_exact :
∀ {T n : ℕ} {Slot : Type} [inst : Fintype Slot] [inst_1 : DecidableEq Slot]
  {F : Matrix (Fin T) (Fin T) ℝ} {τ : Slot → Fin T} [Nonempty (Fin n ≃ Slot)] [Nonempty Slot],
  (∀ (t j : Fin T), ↑t < ↑j → F t j = 0) →
    ∀ {x x' : Fin n → Bool} {r : Fin n},
      (∀ (i : Fin n), i ≠ r → x i = x' i) →
        x r ≠ x' r →
          ∀ (κ : ℝ),
            DPTheory.ShuffledFTRL.hockey
                (DPTheory.ShuffledFTRL.disclosed F (DPTheory.ShuffledFTRL.signQuery T) τ x)
                (DPTheory.ShuffledFTRL.disclosed F (DPTheory.ShuffledFTRL.signQuery T) τ x') κ =
              (∑ u, DPTheory.ShuffledFTRL.prof (√((F.transpose * F) (τ u) (τ u))) κ) /
                ↑(Fintype.card Slot)
```

### `DPTheory.ShuffledFTRL.hidden_lt_disclosed` (`theorem`, L3709)

```lean
theorem DPTheory.ShuffledFTRL.hidden_lt_disclosed :
∀ {n k B b : ℕ} {F : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ} [Nonempty (Fin n ≃ Fin (2 * k) × Fin B)]
  [Nonempty (Fin (2 * k) × Fin B)],
  b ≤ k →
    DPTheory.ShuffledFTRL.Banded b F →
      ∀ {μ : ℝ},
        0 < μ →
          (∀ (j : Fin (2 * k)), (F.transpose * F) j j = μ ^ 2) →
            ∀ {lam : ℝ},
              0 < lam →
                ∀ {x x' : Fin n → Bool} {r : Fin n},
                  (∀ (i : Fin n), i ≠ r → x i = x' i) →
                    x r ≠ x' r →
                      (∀ (Q : DPTheory.ShuffledFTRL.Query (2 * k) 1 Bool fun x => 1),
                          DPTheory.ShuffledFTRL.hockey
                              (DPTheory.ShuffledFTRL.hidden F Q
                                (DPTheory.ShuffledFTRL.batch (2 * k) B) x)
                              (DPTheory.ShuffledFTRL.hidden F Q
                                (DPTheory.ShuffledFTRL.batch (2 * k) B) x')
                              lam ≤
                            DPTheory.ShuffledFTRL.fairBound lam μ μ) ∧
                        DPTheory.ShuffledFTRL.fairBound lam μ μ < DPTheory.ShuffledFTRL.prof μ lam ∧
                          DPTheory.ShuffledFTRL.hockey
                              (DPTheory.ShuffledFTRL.disclosed F
                                (DPTheory.ShuffledFTRL.signQuery (2 * k))
                                (DPTheory.ShuffledFTRL.batch (2 * k) B) x)
                              (DPTheory.ShuffledFTRL.disclosed F
                                (DPTheory.ShuffledFTRL.signQuery (2 * k))
                                (DPTheory.ShuffledFTRL.batch (2 * k) B) x')
                              lam =
                            DPTheory.ShuffledFTRL.prof μ lam
```

### `DPTheory.ShuffledFTRL.F4_banded` (`theorem`, L3741)

```lean
theorem DPTheory.ShuffledFTRL.F4_banded :
DPTheory.ShuffledFTRL.Banded 2 DPTheory.ShuffledFTRL.F4
```

### `DPTheory.ShuffledFTRL.F4_columns` (`theorem`, L3745)

```lean
theorem DPTheory.ShuffledFTRL.F4_columns :
∀ (j : Fin (2 * 2)), (DPTheory.ShuffledFTRL.F4.transpose * DPTheory.ShuffledFTRL.F4) j j = 1 ^ 2
```

### `DPTheory.ShuffledFTRL.F4_overlap` (`theorem`, L3751)

```lean
theorem DPTheory.ShuffledFTRL.F4_overlap :
(DPTheory.ShuffledFTRL.F4.transpose * DPTheory.ShuffledFTRL.F4) 0 1 = 12 / 25
```

### `DPTheory.ShuffledFTRL.order4` (`theorem`, L3762)

```lean
theorem DPTheory.ShuffledFTRL.order4 :
Nonempty (Fin 4 ≃ Fin (2 * 2) × Fin 1)
```

### `DPTheory.ShuffledFTRL.slots4` (`theorem`, L3763)

```lean
theorem DPTheory.ShuffledFTRL.slots4 :
Nonempty (Fin (2 * 2) × Fin 1)
```

### `DPTheory.ShuffledFTRL.law_last` (`theorem`, L3810)

```lean
theorem DPTheory.ShuffledFTRL.law_last :
∀ {α : Type} {K : ℕ} {q : DPTheory.ShuffledFTRL.Drift (K + 1) α},
  (∀ (k : Fin (K + 1)) (z : α), Measurable (q k z)) →
    ∀ {x : α} {c : ℝ},
      (∀ (h : Fin ↑(Fin.last K) → ℝ), q (Fin.last K) x h = c) →
        ∀ (z : ℝ),
          (DPTheory.ShuffledFTRL.law (K + 1) q x).real {y | z < y (Fin.last K)} =
            DPTheory.Paper03.stdNormalCDF (c - z)
```

### `DPTheory.ShuffledFTRL.order2` (`theorem`, L3838)

```lean
theorem DPTheory.ShuffledFTRL.order2 :
Nonempty (Fin 2 ≃ Fin (2 * 1) × Fin 1)
```

### `DPTheory.ShuffledFTRL.slots2` (`theorem`, L3839)

```lean
theorem DPTheory.ShuffledFTRL.slots2 :
Nonempty (Fin (2 * 1) × Fin 1)
```

### `DPTheory.ShuffledFTRL.spike_release` (`theorem`, L3955)

```lean
theorem DPTheory.ShuffledFTRL.spike_release :
∀ {T d B : ℕ} {X : Type} (hd : 0 < d) (F : Matrix (Fin T) (Fin T) ℝ) (ρ : X → Bool) (j : Fin T)
  (z : Fin T × Fin B → X),
  DPTheory.ShuffledFTRL.release F (DPTheory.ShuffledFTRL.spike hd ρ j)
      (DPTheory.ShuffledFTRL.batch T B) z =
    DPTheory.ShuffledFTRL.law (T * d) (DPTheory.ShuffledFTRL.spikeDrift hd F j)
      (∑ b, if ρ (z (j, b)) = true then 1 / 2 else -(1 / 2))
```

### `DPTheory.ShuffledFTRL.spike_exact` (`theorem`, L3965)

```lean
theorem DPTheory.ShuffledFTRL.spike_exact :
∀ {T d : ℕ} (hd : 0 < d) (F : Matrix (Fin T) (Fin T) ℝ) (j : Fin T) {v v' : ℝ},
  v - v' = 1 →
    ∀ (κ : ℝ),
      DPTheory.ShuffledFTRL.hockey
          (DPTheory.ShuffledFTRL.law (T * d) (DPTheory.ShuffledFTRL.spikeDrift hd F j) v)
          (DPTheory.ShuffledFTRL.law (T * d) (DPTheory.ShuffledFTRL.spikeDrift hd F j) v') κ =
        DPTheory.ShuffledFTRL.prof (√((F.transpose * F) j j)) κ
```

### `DPTheory.ShuffledFTRL.one_time_test` (`theorem`, L3982)

```lean
theorem DPTheory.ShuffledFTRL.one_time_test :
∀ {T d B n : ℕ} {X : Type} [inst : DecidableEq X] [Nontrivial X] [Nonempty (Fin n ≃ Fin T × Fin B)]
  [Nonempty (Fin T × Fin B)],
  0 < d →
    ∀ {F : Matrix (Fin T) (Fin T) ℝ} {ε δ : ℝ},
      (∀ (Q : DPTheory.ShuffledFTRL.Query T d X fun x => 1),
          DPTheory.ProbApproxDP (DPTheory.ShuffledFTRL.hidden F Q (DPTheory.ShuffledFTRL.batch T B))
            DPTheory.HammingAdj ε δ) →
        ∀ (j : Fin T),
          DPTheory.ShuffledFTRL.prof (√((F.transpose * F) j j)) (Real.exp (ε + Real.log ↑T)) ≤
            ↑T * δ
```

### `DPTheory.ShuffledFTRL.tail_deriv` (`theorem`, L4060)

```lean
theorem DPTheory.ShuffledFTRL.tail_deriv :
∀ (t : ℝ),
  HasDerivAt (fun t => DPTheory.Paper17.stdNormalCDF (-t)) (-DPTheory.Paper17.stdNormalPDF t) t
```

### `DPTheory.ShuffledFTRL.pdf_deriv` (`theorem`, L4065)

```lean
theorem DPTheory.ShuffledFTRL.pdf_deriv :
∀ (t : ℝ), HasDerivAt DPTheory.Paper17.stdNormalPDF (-t * DPTheory.Paper17.stdNormalPDF t) t
```

### `DPTheory.ShuffledFTRL.tail_lim` (`theorem`, L4073)

```lean
theorem DPTheory.ShuffledFTRL.tail_lim :
Filter.Tendsto (fun t => DPTheory.Paper17.stdNormalCDF (-t)) Filter.atTop (nhds 0)
```

### `DPTheory.ShuffledFTRL.pdf_le_one` (`theorem`, L4076)

```lean
theorem DPTheory.ShuffledFTRL.pdf_le_one :
∀ (t : ℝ), DPTheory.Paper17.stdNormalPDF t ≤ 1
```

### `DPTheory.ShuffledFTRL.nonneg_of_decreasing` (`theorem`, L4082)

```lean
theorem DPTheory.ShuffledFTRL.nonneg_of_decreasing :
∀ {f f' : ℝ → ℝ} {a : ℝ},
  (∀ (t : ℝ), a ≤ t → HasDerivAt f (f' t) t) →
    (∀ (t : ℝ), a ≤ t → f' t ≤ 0) → Filter.Tendsto f Filter.atTop (nhds 0) → 0 ≤ f a
```

### `DPTheory.ShuffledFTRL.small_lim` (`theorem`, L4092)

```lean
theorem DPTheory.ShuffledFTRL.small_lim :
∀ {f : ℝ → ℝ},
  (∀ (t : ℝ), 1 ≤ t → 0 ≤ f t) →
    (∀ (t : ℝ), 1 ≤ t → f t ≤ 1 / t) → Filter.Tendsto f Filter.atTop (nhds 0)
```

### `DPTheory.ShuffledFTRL.tail_upper` (`theorem`, L4099)

```lean
theorem DPTheory.ShuffledFTRL.tail_upper :
∀ {t : ℝ}, 0 < t → DPTheory.Paper17.stdNormalCDF (-t) ≤ DPTheory.Paper17.stdNormalPDF t / t
```

### `DPTheory.ShuffledFTRL.tail_lower` (`theorem`, L4115)

```lean
theorem DPTheory.ShuffledFTRL.tail_lower :
∀ (t : ℝ), DPTheory.Paper17.stdNormalPDF t * (t / (1 + t ^ 2)) ≤ DPTheory.Paper17.stdNormalCDF (-t)
```

### `DPTheory.ShuffledFTRL.prof_tails` (`theorem`, L4138)

```lean
theorem DPTheory.ShuffledFTRL.prof_tails :
∀ {μ : ℝ},
  0 < μ →
    ∀ (a : ℝ),
      DPTheory.ShuffledFTRL.prof μ (Real.exp a) =
        DPTheory.Paper17.stdNormalCDF (-(a / μ - μ / 2)) -
          Real.exp a * DPTheory.Paper17.stdNormalCDF (-(a / μ + μ / 2))
```

### `DPTheory.ShuffledFTRL.pdf_shift` (`theorem`, L4147)

```lean
theorem DPTheory.ShuffledFTRL.pdf_shift :
∀ {μ : ℝ},
  0 < μ →
    ∀ (a : ℝ),
      Real.exp a * DPTheory.Paper17.stdNormalPDF (a / μ + μ / 2) =
        DPTheory.Paper17.stdNormalPDF (a / μ - μ / 2)
```

### `DPTheory.ShuffledFTRL.prof_upper` (`theorem`, L4154)

```lean
theorem DPTheory.ShuffledFTRL.prof_upper :
∀ {μ a : ℝ},
  0 < μ →
    0 < a / μ - μ / 2 →
      DPTheory.ShuffledFTRL.prof μ (Real.exp a) ≤
        DPTheory.Paper17.stdNormalPDF (a / μ - μ / 2) *
          (1 / (a / μ - μ / 2) - (a / μ + μ / 2) / (1 + (a / μ + μ / 2) ^ 2))
```

### `DPTheory.ShuffledFTRL.prof_lower_tail` (`theorem`, L4165)

```lean
theorem DPTheory.ShuffledFTRL.prof_lower_tail :
∀ {μ a : ℝ},
  0 < μ →
    0 < a / μ + μ / 2 →
      DPTheory.Paper17.stdNormalPDF (a / μ - μ / 2) *
          ((a / μ - μ / 2) / (1 + (a / μ - μ / 2) ^ 2) - 1 / (a / μ + μ / 2)) ≤
        DPTheory.ShuffledFTRL.prof μ (Real.exp a)
```

### `DPTheory.ShuffledFTRL.norm_const_bounds` (`theorem`, L4186)

```lean
theorem DPTheory.ShuffledFTRL.norm_const_bounds :
3984 / 10000 ≤ (√(2 * Real.pi))⁻¹ ∧ (√(2 * Real.pi))⁻¹ ≤ 2 / 5
```

### `DPTheory.ShuffledFTRL.certificate_upper` (`theorem`, L4197)

```lean
theorem DPTheory.ShuffledFTRL.certificate_upper :
DPTheory.ShuffledFTRL.prof (38 / 25) (Real.exp 8) ≤ 1 / 10 ^ 6
```

### `DPTheory.ShuffledFTRL.certificate_lower` (`theorem`, L4218)

```lean
theorem DPTheory.ShuffledFTRL.certificate_lower :
8 * (1 / 10 ^ 6) < DPTheory.ShuffledFTRL.prof (1003 / 500) (Real.exp (8 + Real.log 8))
```

### `DPTheory.ShuffledFTRL.prefix8_apply` (`theorem`, L4270)

```lean
theorem DPTheory.ShuffledFTRL.prefix8_apply :
∀ (t j : Fin (2 * 4)), DPTheory.ShuffledFTRL.prefix8 t j = if j ≤ t then 1 else 0
```

### `DPTheory.ShuffledFTRL.F8_banded` (`theorem`, L4276)

```lean
theorem DPTheory.ShuffledFTRL.F8_banded :
DPTheory.ShuffledFTRL.Banded 4 DPTheory.ShuffledFTRL.F8
```

### `DPTheory.ShuffledFTRL.F8_columns` (`theorem`, L4282)

```lean
theorem DPTheory.ShuffledFTRL.F8_columns :
∀ (j : Fin (2 * 4)),
  (DPTheory.ShuffledFTRL.F8.transpose * DPTheory.ShuffledFTRL.F8) j j ≤ (38 / 25) ^ 2
```

### `DPTheory.ShuffledFTRL.F8_right_inv` (`theorem`, L4293)

```lean
theorem DPTheory.ShuffledFTRL.F8_right_inv :
DPTheory.ShuffledFTRL.F8 *
    (625 / 19 / 1157356200) • DPTheory.ShuffledFTRL.N8.map ⇑(Int.castRingHom ℝ) =
  1
```

### `DPTheory.ShuffledFTRL.F8_error` (`theorem`, L4304)

```lean
theorem DPTheory.ShuffledFTRL.F8_error :
DPTheory.ShuffledFTRL.errorSq DPTheory.ShuffledFTRL.prefix8 DPTheory.ShuffledFTRL.F8 =
  (625 / 19 / 1157356200) ^ 2 * 11044090637604925
```

### `DPTheory.ShuffledFTRL.prefix8_gram` (`theorem`, L4316)

```lean
theorem DPTheory.ShuffledFTRL.prefix8_gram :
∑ i, (DPTheory.ShuffledFTRL.prefix8.transpose * DPTheory.ShuffledFTRL.prefix8) i i = 36
```

### `DPTheory.ShuffledFTRL.banded_private` (`theorem`, L4326)

```lean
theorem DPTheory.ShuffledFTRL.banded_private :
∀ {n B d : ℕ} {X : Type} [inst : DecidableEq X] [Nonempty (Fin n ≃ Fin (2 * 4) × Fin B)]
  [Nonempty (Fin (2 * 4) × Fin B)] (Q : DPTheory.ShuffledFTRL.Query (2 * 4) d X fun x => 1),
  DPTheory.ProbApproxDP
    (DPTheory.ShuffledFTRL.hidden DPTheory.ShuffledFTRL.F8 Q
      (DPTheory.ShuffledFTRL.batch (2 * 4) B))
    DPTheory.HammingAdj 8 (1 / 10 ^ 6)
```

### `DPTheory.ShuffledFTRL.independent_private` (`theorem`, L4335)

```lean
theorem DPTheory.ShuffledFTRL.independent_private :
∀ {n B d : ℕ} {X : Type} [inst : DecidableEq X] [Nonempty (Fin n ≃ Fin (2 * 4) × Fin B)]
  [Nonempty (Fin (2 * 4) × Fin B)] (Q : DPTheory.ShuffledFTRL.Query (2 * 4) d X fun x => 1),
  DPTheory.ProbApproxDP
    (DPTheory.ShuffledFTRL.hidden (Matrix.diagonal fun x => 38 / 25) Q
      (DPTheory.ShuffledFTRL.batch (2 * 4) B))
    DPTheory.HammingAdj 8 (1 / 10 ^ 6)
```

### `DPTheory.ShuffledFTRL.independent_cap` (`theorem`, L4348)

```lean
theorem DPTheory.ShuffledFTRL.independent_cap :
∀ {n B d : ℕ} {X : Type} [inst : DecidableEq X] [Nonempty (Fin n ≃ Fin (2 * 4) × Fin B)]
  [Nonempty (Fin (2 * 4) × Fin B)] [Nontrivial X],
  0 < d →
    ∀ {f : Fin (2 * 4) → ℝ},
      (∀ (Q : DPTheory.ShuffledFTRL.Query (2 * 4) d X fun x => 1),
          DPTheory.ProbApproxDP
            (DPTheory.ShuffledFTRL.hidden (Matrix.diagonal f) Q
              (DPTheory.ShuffledFTRL.batch (2 * 4) B))
            DPTheory.HammingAdj 8 (1 / 10 ^ 6)) →
        ∀ (j : Fin (2 * 4)), f j ^ 2 ≤ (1003 / 500) ^ 2
```

### `DPTheory.ShuffledFTRL.F8_error_lt` (`theorem`, L4364)

```lean
theorem DPTheory.ShuffledFTRL.F8_error_lt :
DPTheory.ShuffledFTRL.errorSq DPTheory.ShuffledFTRL.prefix8 DPTheory.ShuffledFTRL.F8 <
  36 / (1003 / 500) ^ 2
```

### `DPTheory.ShuffledFTRL.independent_error` (`theorem`, L4366)

```lean
theorem DPTheory.ShuffledFTRL.independent_error :
∀ {n B d : ℕ} {X : Type} [inst : DecidableEq X] [Nonempty (Fin n ≃ Fin (2 * 4) × Fin B)]
  [Nonempty (Fin (2 * 4) × Fin B)] [Nontrivial X],
  0 < d →
    ∀ {f : Fin (2 * 4) → ℝ},
      (∀ (i : Fin (2 * 4)), f i ≠ 0) →
        (∀ (Q : DPTheory.ShuffledFTRL.Query (2 * 4) d X fun x => 1),
            DPTheory.ProbApproxDP
              (DPTheory.ShuffledFTRL.hidden (Matrix.diagonal f) Q
                (DPTheory.ShuffledFTRL.batch (2 * 4) B))
              DPTheory.HammingAdj 8 (1 / 10 ^ 6)) →
          36 / (1003 / 500) ^ 2 ≤
            DPTheory.ShuffledFTRL.errorSq DPTheory.ShuffledFTRL.prefix8 (Matrix.diagonal f)
```

### `DPTheory.ShuffledFTRL.gaussian_compose` (`theorem`, L4414)

```lean
theorem DPTheory.ShuffledFTRL.gaussian_compose :
∀ {Ω : Type} [inst : MeasurableSpace Ω] (P Q : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q] (μ lam : ℝ),
  ∫ (t : ℝ),
      DPTheory.ShuffledFTRL.value P Q
        (DPTheory.ShuffledFTRL.dens (ProbabilityTheory.gaussianReal μ 1)
          (ProbabilityTheory.gaussianReal μ 1 + DPTheory.ShuffledFTRL.γ) t)
        (lam *
          DPTheory.ShuffledFTRL.dens DPTheory.ShuffledFTRL.γ
            (ProbabilityTheory.gaussianReal μ 1 + DPTheory.ShuffledFTRL.γ)
            t) ∂(ProbabilityTheory.gaussianReal μ 1 + DPTheory.ShuffledFTRL.γ) =
    ∫ (t : ℝ),
      DPTheory.ShuffledFTRL.Y μ t *
        DPTheory.ShuffledFTRL.hockey P Q
          (lam / DPTheory.ShuffledFTRL.Y μ t) ∂DPTheory.ShuffledFTRL.γ
```

### `DPTheory.ShuffledFTRL.Y_mono` (`theorem`, L4440)

```lean
theorem DPTheory.ShuffledFTRL.Y_mono :
∀ {μ : ℝ}, 0 ≤ μ → Monotone (DPTheory.ShuffledFTRL.Y μ)
```

### `DPTheory.ShuffledFTRL.hockey_curve` (`theorem`, L4450)

```lean
theorem DPTheory.ShuffledFTRL.hockey_curve :
∀ {Ω : Type} [inst : MeasurableSpace Ω] (P Q : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q],
  DPTheory.ShuffledFTRL.Curve (DPTheory.ShuffledFTRL.hockey P Q)
```

### `DPTheory.ShuffledFTRL.prof_curve` (`theorem`, L4455)

```lean
theorem DPTheory.ShuffledFTRL.prof_curve :
∀ (μ : ℝ), DPTheory.ShuffledFTRL.Curve (DPTheory.ShuffledFTRL.prof μ)
```

### `DPTheory.ShuffledFTRL.Curve.integrable` (`theorem`, L4459)

```lean
theorem DPTheory.ShuffledFTRL.Curve.integrable :
∀ {g : ℝ → ℝ},
  DPTheory.ShuffledFTRL.Curve g →
    ∀ {μ : ℝ},
      0 ≤ μ →
        ∀ {lam : ℝ},
          0 < lam →
            MeasureTheory.Integrable
              (fun t => DPTheory.ShuffledFTRL.Y μ t * g (lam / DPTheory.ShuffledFTRL.Y μ t))
              DPTheory.ShuffledFTRL.γ
```

### `DPTheory.ShuffledFTRL.Curve.again` (`theorem`, L4469)

```lean
theorem DPTheory.ShuffledFTRL.Curve.again :
∀ {g : ℝ → ℝ},
  DPTheory.ShuffledFTRL.Curve g →
    ∀ {μ : ℝ}, 0 ≤ μ → DPTheory.ShuffledFTRL.Curve (DPTheory.ShuffledFTRL.again μ g)
```

### `DPTheory.ShuffledFTRL.again_mono` (`theorem`, L4481)

```lean
theorem DPTheory.ShuffledFTRL.again_mono :
∀ {g h : ℝ → ℝ},
  DPTheory.ShuffledFTRL.Curve g →
    DPTheory.ShuffledFTRL.Curve h →
      ∀ {μ : ℝ},
        0 ≤ μ →
          (∀ (a : ℝ), 0 < a → g a ≤ h a) →
            ∀ {lam : ℝ},
              0 < lam → DPTheory.ShuffledFTRL.again μ g lam ≤ DPTheory.ShuffledFTRL.again μ h lam
```

### `DPTheory.ShuffledFTRL.again_lt` (`theorem`, L4486)

```lean
theorem DPTheory.ShuffledFTRL.again_lt :
∀ {g h : ℝ → ℝ},
  DPTheory.ShuffledFTRL.Curve g →
    DPTheory.ShuffledFTRL.Curve h →
      ∀ {μ : ℝ},
        0 ≤ μ →
          (∀ (a : ℝ), 0 < a → g a < h a) →
            ∀ {lam : ℝ},
              0 < lam → DPTheory.ShuffledFTRL.again μ g lam < DPTheory.ShuffledFTRL.again μ h lam
```

### `DPTheory.ShuffledFTRL.again_prof` (`theorem`, L4501)

```lean
theorem DPTheory.ShuffledFTRL.again_prof :
∀ (μ s : ℝ) {lam : ℝ},
  DPTheory.ShuffledFTRL.again μ (DPTheory.ShuffledFTRL.prof s) lam =
    DPTheory.ShuffledFTRL.prof (√(μ ^ 2 + s ^ 2)) lam
```

### `DPTheory.ShuffledFTRL.fairBound_curve` (`theorem`, L4540)

```lean
theorem DPTheory.ShuffledFTRL.fairBound_curve :
∀ {μ : ℝ}, 0 < μ → DPTheory.ShuffledFTRL.Curve fun lam => DPTheory.ShuffledFTRL.fairBound lam μ μ
```

### `DPTheory.ShuffledFTRL.multi_curve` (`theorem`, L4558)

```lean
theorem DPTheory.ShuffledFTRL.multi_curve :
∀ {μ : ℝ}, 0 < μ → ∀ (E : ℕ), DPTheory.ShuffledFTRL.Curve (DPTheory.ShuffledFTRL.multi μ E)
```

### `DPTheory.ShuffledFTRL.multi_lt` (`theorem`, L4562)

```lean
theorem DPTheory.ShuffledFTRL.multi_lt :
∀ {μ : ℝ},
  0 < μ →
    ∀ (E : ℕ) {lam : ℝ},
      0 < lam →
        DPTheory.ShuffledFTRL.multi μ E lam < DPTheory.ShuffledFTRL.prof (√(↑(E + 1) * μ ^ 2)) lam
```

### `DPTheory.ShuffledFTRL.multi_epoch_strict` (`theorem`, L4579)

```lean
theorem DPTheory.ShuffledFTRL.multi_epoch_strict :
∀ {k B d n : ℕ} {X : Type} {l : Fin (2 * k) → ℝ} [inst : DecidableEq X]
  [inst_1 : Nonempty (Fin n ≃ Fin (2 * k) × Fin B)] [Nonempty (Fin (2 * k) × Fin B)] {b : ℕ},
  b ≤ k →
    ∀ {F : ℕ → Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ},
      (∀ (e : ℕ), DPTheory.ShuffledFTRL.Banded b (F e)) →
        ∀ (A : DPTheory.ShuffledFTRL.Program (Fin (2 * k * d) → ℝ) (2 * k) d X l) {μ : ℝ},
          0 < μ →
            (∀ (e : ℕ) (j : Fin (2 * k)), ((F e).transpose * F e) j j * l j ^ 2 ≤ μ ^ 2) →
              ∀ (E : ℕ) {ε : ℝ},
                0 ≤ ε →
                  DPTheory.ProbApproxDP
                      (DPTheory.ShuffledFTRL.epochs F A (DPTheory.ShuffledFTRL.batch (2 * k) B)
                        (E + 1))
                      DPTheory.HammingAdj ε (DPTheory.ShuffledFTRL.multi μ E (Real.exp ε)) ∧
                    DPTheory.ShuffledFTRL.multi μ E (Real.exp ε) <
                      DPTheory.ShuffledFTRL.prof (√(↑(E + 1) * μ ^ 2)) (Real.exp ε)
```

### `DPTheory.ShuffledFTRL.public_exact` (`theorem`, L4630)

```lean
theorem DPTheory.ShuffledFTRL.public_exact :
∀ {E m B n d : ℕ} {X : Type} [Nonempty (Fin n ≃ Fin m × Fin B)] [Nonempty (Fin m × Fin B)]
  (hd : E ≤ d) (F : Matrix (Fin (E * m)) (Fin (E * m)) ℝ) {ρ : X → Bool} {a c : X},
  ρ a = true →
    ρ c = false →
      ∀ (r : Fin n) (κ : ℝ),
        DPTheory.ShuffledFTRL.hockey
            (DPTheory.ShuffledFTRL.publicOrder F (DPTheory.ShuffledFTRL.probe hd ρ (fun x => 1) ⋯)
              (Function.update (fun x => c) r a))
            (DPTheory.ShuffledFTRL.publicOrder F (DPTheory.ShuffledFTRL.probe hd ρ (fun x => 1) ⋯)
              fun x => c)
            κ =
          (∑ S, DPTheory.ShuffledFTRL.prof (√(DPTheory.ShuffledFTRL.shiftSq F (fun x => 1) S)) κ) /
            ↑m ^ E
```

### `DPTheory.ShuffledFTRL.public_exact_uniform` (`theorem`, L4645)

```lean
theorem DPTheory.ShuffledFTRL.public_exact_uniform :
∀ {E m B n d : ℕ} {X : Type} [Nonempty (Fin n ≃ Fin m × Fin B)] [Nonempty (Fin m × Fin B)]
  (hd : E ≤ d) {F : Matrix (Fin (E * m)) (Fin (E * m)) ℝ} {μ : ℝ},
  (∀ (i : Fin (E * m)), (F.transpose * F) i i = μ ^ 2) →
    ∀ {ρ : X → Bool} {a c : X},
      ρ a = true →
        ρ c = false →
          ∀ (r : Fin n) (κ : ℝ),
            DPTheory.ShuffledFTRL.hockey
                (DPTheory.ShuffledFTRL.publicOrder F
                  (DPTheory.ShuffledFTRL.probe hd ρ (fun x => 1) ⋯)
                  (Function.update (fun x => c) r a))
                (DPTheory.ShuffledFTRL.publicOrder F
                  (DPTheory.ShuffledFTRL.probe hd ρ (fun x => 1) ⋯) fun x => c)
                κ =
              DPTheory.ShuffledFTRL.prof (√(↑E * μ ^ 2)) κ
```

## 3. Compiled Non-Vacuity Witnesses (2)

### `DPTheory.ShuffledFTRL.witness_hidden_order` (`theorem`, L3765)

```lean
theorem DPTheory.ShuffledFTRL.witness_hidden_order :
∀ {ε : ℝ},
  0 ≤ ε →
    (∀ (Q : DPTheory.ShuffledFTRL.Query (2 * 2) 1 Bool fun x => 1),
        DPTheory.ProbApproxDP
          (DPTheory.ShuffledFTRL.hidden DPTheory.ShuffledFTRL.F4 Q
            (DPTheory.ShuffledFTRL.batch (2 * 2) 1))
          DPTheory.HammingAdj ε (DPTheory.ShuffledFTRL.fairBound (Real.exp ε) 1 1)) ∧
      DPTheory.ShuffledFTRL.fairBound (Real.exp ε) 1 1 <
          DPTheory.ExactContinualCountingConstants.analyticDelta 1 ε ∧
        DPTheory.ShuffledFTRL.hockey
            (DPTheory.ShuffledFTRL.disclosed DPTheory.ShuffledFTRL.F4
              (DPTheory.ShuffledFTRL.signQuery (2 * 2)) (DPTheory.ShuffledFTRL.batch (2 * 2) 1)
              DPTheory.ShuffledFTRL.x4)
            (DPTheory.ShuffledFTRL.disclosed DPTheory.ShuffledFTRL.F4
              (DPTheory.ShuffledFTRL.signQuery (2 * 2)) (DPTheory.ShuffledFTRL.batch (2 * 2) 1)
              DPTheory.ShuffledFTRL.x4')
            (Real.exp ε) =
          DPTheory.ExactContinualCountingConstants.analyticDelta 1 ε
```

### `DPTheory.ShuffledFTRL.witness_banded_beats_independent` (`theorem`, L4378)

```lean
theorem DPTheory.ShuffledFTRL.witness_banded_beats_independent :
∀ {n B d : ℕ} {X : Type} [inst : DecidableEq X] [Nonempty (Fin n ≃ Fin (2 * 4) × Fin B)]
  [Nonempty (Fin (2 * 4) × Fin B)] [Nontrivial X],
  0 < d →
    DPTheory.ShuffledFTRL.Banded 4 DPTheory.ShuffledFTRL.F8 ∧
      IsUnit DPTheory.ShuffledFTRL.F8.det ∧
        (∀ (Q : DPTheory.ShuffledFTRL.Query (2 * 4) d X fun x => 1),
            DPTheory.ProbApproxDP
              (DPTheory.ShuffledFTRL.hidden DPTheory.ShuffledFTRL.F8 Q
                (DPTheory.ShuffledFTRL.batch (2 * 4) B))
              DPTheory.HammingAdj 8 (1 / 10 ^ 6)) ∧
          ∀ (f : Fin (2 * 4) → ℝ),
            (∀ (i : Fin (2 * 4)), f i ≠ 0) →
              (∀ (Q : DPTheory.ShuffledFTRL.Query (2 * 4) d X fun x => 1),
                  DPTheory.ProbApproxDP
                    (DPTheory.ShuffledFTRL.hidden (Matrix.diagonal f) Q
                      (DPTheory.ShuffledFTRL.batch (2 * 4) B))
                    DPTheory.HammingAdj 8 (1 / 10 ^ 6)) →
                DPTheory.ShuffledFTRL.errorSq DPTheory.ShuffledFTRL.prefix8
                    DPTheory.ShuffledFTRL.F8 <
                  DPTheory.ShuffledFTRL.errorSq DPTheory.ShuffledFTRL.prefix8 (Matrix.diagonal f)
```

## 4. Negative-Control / Anti-Gaming Theorems (3)

### `DPTheory.ShuffledFTRL.control_disclosed` (`theorem`, L3783)

```lean
theorem DPTheory.ShuffledFTRL.control_disclosed :
∀ (ε : ℝ),
  ¬DPTheory.ProbApproxDP
      (DPTheory.ShuffledFTRL.disclosed DPTheory.ShuffledFTRL.F4
        (DPTheory.ShuffledFTRL.signQuery (2 * 2)) (DPTheory.ShuffledFTRL.batch (2 * 2) 1))
      DPTheory.HammingAdj ε (DPTheory.ShuffledFTRL.fairBound (Real.exp ε) 1 1)
```

### `DPTheory.ShuffledFTRL.control_no_separation` (`theorem`, L3841)

```lean
theorem DPTheory.ShuffledFTRL.control_no_separation :
∀ {μ lam : ℝ},
  0 < μ →
    0 < lam →
      ∃ F,
        IsUnit F.det ∧
          DPTheory.ShuffledFTRL.Banded 2 F ∧
            (∀ (j : Fin (2 * 1)), (F.transpose * F) j j = μ ^ 2) ∧
              ∃ x x',
                DPTheory.HammingAdj x x' ∧
                  DPTheory.ShuffledFTRL.fairBound lam μ μ <
                    DPTheory.ShuffledFTRL.hockey
                      (DPTheory.ShuffledFTRL.hidden F (DPTheory.ShuffledFTRL.labelQuery (2 * 1))
                        (DPTheory.ShuffledFTRL.batch (2 * 1) 1) x)
                      (DPTheory.ShuffledFTRL.hidden F (DPTheory.ShuffledFTRL.labelQuery (2 * 1))
                        (DPTheory.ShuffledFTRL.batch (2 * 1) 1) x')
                      lam
```

### `DPTheory.ShuffledFTRL.control_independent` (`theorem`, L4393)

```lean
theorem DPTheory.ShuffledFTRL.control_independent :
∀ {n B d : ℕ} {X : Type} [inst : DecidableEq X] [Nonempty (Fin n ≃ Fin (2 * 4) × Fin B)]
  [Nonempty (Fin (2 * 4) × Fin B)] [Nontrivial X],
  0 < d →
    DPTheory.ShuffledFTRL.errorSq DPTheory.ShuffledFTRL.prefix8
          (Matrix.diagonal fun x => 201 / 100) ≤
        DPTheory.ShuffledFTRL.errorSq DPTheory.ShuffledFTRL.prefix8 DPTheory.ShuffledFTRL.F8 ∧
      ¬∀ (Q : DPTheory.ShuffledFTRL.Query (2 * 4) d X fun x => 1),
          DPTheory.ProbApproxDP
            (DPTheory.ShuffledFTRL.hidden (Matrix.diagonal fun x => 201 / 100) Q
              (DPTheory.ShuffledFTRL.batch (2 * 4) B))
            DPTheory.HammingAdj 8 (1 / 10 ^ 6)
```

## 5. Index of Remaining Public Declarations (3)

| Line | Kind | Declaration |
|---:|---|---|
| L1339 | `def` | `DPTheory.ShuffledFTRL.orderSpace` |
| L2263 | `def` | `DPTheory.ShuffledFTRL.Chord.single` |
| L3835 | `def` | `DPTheory.ShuffledFTRL.F2` |
