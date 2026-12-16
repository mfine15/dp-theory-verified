# Kernel SpecAudit Ledger: `PrivateDistributionTesting.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/PrivateDistributionTesting.lean` |
| Module | `DPTheory.Papers.PrivateDistributionTesting` |
| SHA-256 | `95a538cbb313284ae373dfa35091089ecdaca0359eea6179fb960c8145840fbe` |
| Line Count | 3,964 |
| Total Local Kernel Declarations | 567 |
| User-Visible Declarations | 309 (309 public, 0 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 2 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 53 / 53 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 6 |
| Negative-Control / Anti-Gaming Theorems | 5 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (75)

### `DPTheory.PrivateDistributionTesting.Law` (`def`, L102)

```lean
def DPTheory.PrivateDistributionTesting.Law :
{A : Type u_1} → [Fintype A] → (A → ℝ) → Prop
:=
fun {A} [Fintype A] p => (∀ (a : A), 0 ≤ p a) ∧ ∑ a, p a = 1
```

### `DPTheory.PrivateDistributionTesting.avg` (`def`, L104)

```lean
def DPTheory.PrivateDistributionTesting.avg :
{A : Type u_1} → [Fintype A] → (A → ℝ) → (A → ℝ) → ℝ
:=
fun {A} [Fintype A] p f => ∑ a, p a * f a
```

### `DPTheory.PrivateDistributionTesting.iid` (`def`, L106)

```lean
def DPTheory.PrivateDistributionTesting.iid :
{A : Type u_1} → [Fintype A] → (A → ℝ) → (r : ℕ) → ((Fin r → A) → ℝ) → ℝ
:=
fun {A} [Fintype A] p x x_1 =>
  Nat.brecOn (motive := fun x => ((Fin x → A) → ℝ) → ℝ) x
    (DPTheory.PrivateDistributionTesting.iid._f p) x_1
```

### `DPTheory.PrivateDistributionTesting.Shift` (`def`, L169)

```lean
def DPTheory.PrivateDistributionTesting.Shift :
{A : Type u_1} → [Fintype A] → (A → ℝ) → (A → ℝ) → ℝ → Prop
:=
fun {A} [Fintype A] p q d =>
  ∀ (f : A → ℝ) (c : ℝ),
    (∀ (a b : A), f a - f b ≤ c) →
      DPTheory.PrivateDistributionTesting.avg p f - DPTheory.PrivateDistributionTesting.avg q f ≤
        d * c
```

### `DPTheory.PrivateDistributionTesting.observe` (`def`, L235)

```lean
def DPTheory.PrivateDistributionTesting.observe :
{A : Type u_1} →
  [Fintype A] →
    {n : ℕ} →
      {S : Type u_2} →
        [inst : MeasurableSpace S] → (A → ℝ) → ((Fin n → A) → MeasureTheory.Measure S) → (S → ℝ) → ℝ
:=
fun {A} [Fintype A] {n} {S} [MeasurableSpace S] p M g =>
  DPTheory.PrivateDistributionTesting.iid p n fun x => ∫ (s : S), g s ∂M x
```

### `DPTheory.PrivateDistributionTesting.Signs` (`abbrev`, L299)

```lean
abbrev DPTheory.PrivateDistributionTesting.Signs :
ℕ → Type
:=
fun m => Fin m → Bool
```

### `DPTheory.PrivateDistributionTesting.Alphabet` (`abbrev`, L300)

```lean
abbrev DPTheory.PrivateDistributionTesting.Alphabet :
ℕ → ℕ → Type
:=
fun m t => Fin m × Bool ⊕ Fin t
```

### `DPTheory.PrivateDistributionTesting.flipAt` (`def`, L302)

```lean
def DPTheory.PrivateDistributionTesting.flipAt :
{m : ℕ} → Fin m → Equiv.Perm (DPTheory.PrivateDistributionTesting.Signs m)
:=
fun {m} j => Function.Involutive.toPerm (fun z => Function.update z j !z j) ⋯
```

### `DPTheory.PrivateDistributionTesting.paninski` (`def`, L313)

```lean
def DPTheory.PrivateDistributionTesting.paninski :
{m : ℕ} →
  (t : ℕ) →
    ℝ →
      DPTheory.PrivateDistributionTesting.Signs m →
        DPTheory.PrivateDistributionTesting.Alphabet m t → ℝ
:=
fun {m} t α z x =>
  match x with
  | Sum.inl (i, b) => 1 / (2 * ↑m + ↑t) + if b = z i then α / ↑m else -(α / ↑m)
  | Sum.inr val => 1 / (2 * ↑m + ↑t)
```

### `DPTheory.PrivateDistributionTesting.signed` (`def`, L344)

```lean
def DPTheory.PrivateDistributionTesting.signed :
Bool → ℝ → ℝ
:=
fun b x => if b = true then x else -x
```

### `DPTheory.PrivateDistributionTesting.IsPosterior` (`def`, L346)

```lean
def DPTheory.PrivateDistributionTesting.IsPosterior :
{A : Type u_1} →
  [Fintype A] →
    {n : ℕ} →
      {S : Type u_2} →
        [inst : MeasurableSpace S] →
          {m : ℕ} →
            (DPTheory.PrivateDistributionTesting.Signs m → A → ℝ) →
              ((Fin n → A) → MeasureTheory.Measure S) → Fin m → (S → ℝ) → Prop
:=
fun {A} [Fintype A] {n} {S} [MeasurableSpace S] {m} p M j g =>
  Measurable g ∧
    (∀ (s : S), |g s| ≤ 1) ∧
      ∀ (u : S → ℝ),
        Measurable u →
          (∀ (s : S), |u s| ≤ 1) →
            (∑ z, DPTheory.PrivateDistributionTesting.observe (p z) M fun s => g s * u s) =
              ∑ z,
                DPTheory.PrivateDistributionTesting.observe (p z) M fun s =>
                  DPTheory.PrivateDistributionTesting.signed (z j) (u s)
```

### `DPTheory.PrivateDistributionTesting.secondMoment` (`def`, L355)

```lean
def DPTheory.PrivateDistributionTesting.secondMoment :
{A : Type u_1} →
  [Fintype A] →
    {n : ℕ} →
      {S : Type u_2} →
        [inst : MeasurableSpace S] →
          {m : ℕ} →
            (DPTheory.PrivateDistributionTesting.Signs m → A → ℝ) →
              ((Fin n → A) → MeasureTheory.Measure S) → (S → ℝ) → ℝ
:=
fun {A} [Fintype A] {n} {S} [MeasurableSpace S] {m} p M g =>
  (∑ z, DPTheory.PrivateDistributionTesting.observe (p z) M fun s => g s ^ 2) /
    ↑(Fintype.card (DPTheory.PrivateDistributionTesting.Signs m))
```

### `DPTheory.PrivateDistributionTesting.ψ` (`def`, L552)

```lean
def DPTheory.PrivateDistributionTesting.ψ :
ℤ → ℤ → ℤ → ℤ → ℤ
:=
fun x y u v => |x - u| + |y - v| - |x - y| - |u - v|
```

### `DPTheory.PrivateDistributionTesting.hist` (`def`, L583)

```lean
def DPTheory.PrivateDistributionTesting.hist :
{A : Type u_1} →
  {n : ℕ} → [DecidableEq A] → (Fin n → Fin 4) → (Fin n → A) → Finset (Fin n) → A → Fin 4 → ℤ
:=
fun {A} {n} [DecidableEq A] tag x s a b => ∑ i ∈ s, if x i = a ∧ tag i = b then 1 else 0
```

### `DPTheory.PrivateDistributionTesting.energyOn` (`def`, L586)

```lean
def DPTheory.PrivateDistributionTesting.energyOn :
{A : Type u_1} →
  [Fintype A] → {n : ℕ} → [DecidableEq A] → (Fin n → Fin 4) → (Fin n → A) → Finset (Fin n) → ℤ
:=
fun {A} [Fintype A] {n} [DecidableEq A] tag x s =>
  ∑ a,
    DPTheory.PrivateDistributionTesting.ψ (DPTheory.PrivateDistributionTesting.hist tag x s a 0)
      (DPTheory.PrivateDistributionTesting.hist tag x s a 1)
      (DPTheory.PrivateDistributionTesting.hist tag x s a 2)
      (DPTheory.PrivateDistributionTesting.hist tag x s a 3)
```

### `DPTheory.PrivateDistributionTesting.threshold` (`def`, L633)

```lean
def DPTheory.PrivateDistributionTesting.threshold :
ℤ → ℤ → Bool
:=
fun τ z => decide (τ ≤ z)
```

### `DPTheory.PrivateDistributionTesting.energyTester` (`def`, L635)

```lean
def DPTheory.PrivateDistributionTesting.energyTester :
{A : Type u_1} →
  [Fintype A] →
    {n : ℕ} →
      [DecidableEq A] →
        (Fin n → Fin 4) → ℤ → {ε : ℝ} → 0 < ε → (Fin n → A) → MeasureTheory.Measure Bool
:=
fun {A} [Fintype A] {n} [DecidableEq A] tag τ {ε} he x =>
  MeasureTheory.Measure.map (DPTheory.PrivateDistributionTesting.threshold τ)
    (DPTheory.discLapMech (fun y => DPTheory.PrivateDistributionTesting.energyOn tag y Finset.univ)
        4 DPTheory.PrivateDistributionTesting.energyTester._proof_1 ε he x).toMeasure
```

### `DPTheory.PrivateDistributionTesting.risk` (`def`, L668)

```lean
def DPTheory.PrivateDistributionTesting.risk :
{A : Type u_1} →
  [Fintype A] → {n : ℕ} → (A → ℝ) → ((Fin n → A) → MeasureTheory.Measure Bool) → Bool → ℝ
:=
fun {A} [Fintype A] {n} p M b => DPTheory.PrivateDistributionTesting.iid p n fun x => (M x).real {b}
```

### `DPTheory.PrivateDistributionTesting.tv` (`def`, L727)

```lean
def DPTheory.PrivateDistributionTesting.tv :
{A : Type u_1} → [Fintype A] → (A → ℝ) → (A → ℝ) → ℝ
:=
fun {A} [Fintype A] p q => (∑ a, |p a - q a|) / 2
```

### `DPTheory.PrivateDistributionTesting.coin` (`def`, L729)

```lean
def DPTheory.PrivateDistributionTesting.coin :
ℝ → Bool → ℝ
:=
fun a b => if b = true then a else 1 - a
```

### `DPTheory.PrivateDistributionTesting.pairRisk` (`def`, L765)

```lean
def DPTheory.PrivateDistributionTesting.pairRisk :
{A : Type u_1} →
  [Fintype A] →
    {n r : ℕ} → (A → ℝ) → (A → ℝ) → ((Fin (r + n) → A) → MeasureTheory.Measure Bool) → Bool → ℝ
:=
fun {A} [Fintype A] {n r} p q M b =>
  DPTheory.PrivateDistributionTesting.iid p r fun u =>
    DPTheory.PrivateDistributionTesting.risk q (fun x => M (Fin.append u x)) b
```

### `DPTheory.PrivateDistributionTesting.diagonal` (`def`, L791)

```lean
def DPTheory.PrivateDistributionTesting.diagonal :
ℝ → Bool × Bool → ℝ
:=
fun a x => if x.1 = x.2 then DPTheory.PrivateDistributionTesting.coin a x.1 else 0
```

### `DPTheory.PrivateDistributionTesting.product` (`def`, L792)

```lean
def DPTheory.PrivateDistributionTesting.product :
(Bool → ℝ) → (Bool → ℝ) → Bool × Bool → ℝ
:=
fun p q x => p x.1 * q x.2
```

### `DPTheory.PrivateDistributionTesting.score` (`def`, L848)

```lean
def DPTheory.PrivateDistributionTesting.score :
{A : Type u_1} → {n : ℕ} → (A → ℝ) → (Fin n → A) → ℝ
:=
fun {A} {n} f x => ∑ i, f (x i)
```

### `DPTheory.PrivateDistributionTesting.rejectProb` (`def`, L904)

```lean
def DPTheory.PrivateDistributionTesting.rejectProb :
ℝ → ℝ → ℝ
:=
fun B s => 1 / 6 + 2 / 3 * min 1 (2 * |s| / B)
```

### `DPTheory.PrivateDistributionTesting.meanPMF` (`def`, L913)

```lean
def DPTheory.PrivateDistributionTesting.meanPMF :
{A : Type u_1} → {n : ℕ} → (A → ℝ) → {B : ℝ} → 0 < B → (Fin n → A) → PMF Bool
:=
fun {A} {n} f {B} hb x =>
  PMF.ofFintype
    (fun b =>
      ENNReal.ofReal
        (DPTheory.PrivateDistributionTesting.coin
          (DPTheory.PrivateDistributionTesting.rejectProb B
            (DPTheory.PrivateDistributionTesting.score f x))
          b))
    ⋯
```

### `DPTheory.PrivateDistributionTesting.meanTest` (`def`, L919)

```lean
def DPTheory.PrivateDistributionTesting.meanTest :
{A : Type u_1} → {n : ℕ} → (A → ℝ) → {B : ℝ} → 0 < B → (Fin n → A) → MeasureTheory.Measure Bool
:=
fun {A} {n} f {B} hb x => (DPTheory.PrivateDistributionTesting.meanPMF f hb x).toMeasure
```

### `DPTheory.PrivateDistributionTesting.bias` (`def`, L1002)

```lean
def DPTheory.PrivateDistributionTesting.bias :
Bool → ℝ
:=
fun b => if b = true then 1 / 2 else -1 / 2
```

### `DPTheory.PrivateDistributionTesting.independentPair` (`def`, L1034)

```lean
def DPTheory.PrivateDistributionTesting.independentPair :
{A : Type u_1} → (A → ℝ) → (A → ℝ) → A × A → ℝ
:=
fun {A} p q x => p x.1 * q x.2
```

### `DPTheory.PrivateDistributionTesting.contrast` (`def`, L1042)

```lean
def DPTheory.PrivateDistributionTesting.contrast :
Bool × Bool → ℝ
:=
fun x => DPTheory.PrivateDistributionTesting.bias x.1 - DPTheory.PrivateDistributionTesting.bias x.2
```

### `DPTheory.PrivateDistributionTesting.Cell` (`abbrev`, L1079)

```lean
abbrev DPTheory.PrivateDistributionTesting.Cell :
Type
:=
Bool × Bool
```

### `DPTheory.PrivateDistributionTesting.zipBlocks` (`def`, L1188)

```lean
def DPTheory.PrivateDistributionTesting.zipBlocks :
{A : Type u_1} → {n r : ℕ} → n ≤ r → (Fin (r + n) → A) → Fin n → A × A
:=
fun {A} {n r} hr x i => (x (Fin.castAdd n (Fin.castLE hr i)), x (Fin.natAdd r i))
```

### `DPTheory.PrivateDistributionTesting.reports` (`def`, L1245)

```lean
def DPTheory.PrivateDistributionTesting.reports :
{n : ℕ} → ℝ → (Fin n → Bool) → MeasureTheory.Measure (Fin n → Bool)
:=
fun {n} ε x => MeasureTheory.Measure.pi fun i => (DPTheory.rrBoolPMF ε (x i)).toMeasure
```

### `DPTheory.PrivateDistributionTesting.intrusion` (`def`, L1261)

```lean
def DPTheory.PrivateDistributionTesting.intrusion :
{n : ℕ} → ℕ → (Fin n → Bool) → ℝ
:=
fun {n} τ y => ∑ i, if ↑i < τ then DPTheory.PrivateDistributionTesting.bias (y i) else 0
```

### `DPTheory.PrivateDistributionTesting.verdict` (`def`, L1264)

```lean
def DPTheory.PrivateDistributionTesting.verdict :
{n : ℕ} → ℝ → (Fin n → Bool) → Bool
:=
fun {n} B y =>
  decide
    (B ≤ |DPTheory.PrivateDistributionTesting.score DPTheory.PrivateDistributionTesting.bias y|)
```

### `DPTheory.PrivateDistributionTesting.panView` (`def`, L1266)

```lean
def DPTheory.PrivateDistributionTesting.panView :
{n : ℕ} → ℝ → ℝ → ℕ → (Fin n → Bool) → MeasureTheory.Measure (ℝ × Bool)
:=
fun {n} ε B τ x =>
  MeasureTheory.Measure.map
    (fun y =>
      (DPTheory.PrivateDistributionTesting.intrusion τ y,
        DPTheory.PrivateDistributionTesting.verdict B y))
    (DPTheory.PrivateDistributionTesting.reports ε x)
```

### `DPTheory.PrivateDistributionTesting.localTest` (`def`, L1269)

```lean
def DPTheory.PrivateDistributionTesting.localTest :
{n : ℕ} → ℝ → ℝ → (Fin n → Bool) → MeasureTheory.Measure Bool
:=
fun {n} ε B x =>
  MeasureTheory.Measure.map (DPTheory.PrivateDistributionTesting.verdict B)
    (DPTheory.PrivateDistributionTesting.reports ε x)
```

### `DPTheory.PrivateDistributionTesting.shuffleCount` (`def`, L1272)

```lean
def DPTheory.PrivateDistributionTesting.shuffleCount :
{n : ℕ} → ℝ → Finset (Fin n) → (Fin n → Bool) → MeasureTheory.Measure ℕ
:=
fun {n} ε H x =>
  MeasureTheory.Measure.map (fun y => {i ∈ H | y i = true}.card)
    (DPTheory.PrivateDistributionTesting.reports ε x)
```

### `DPTheory.PrivateDistributionTesting.rowLaw` (`def`, L1640)

```lean
def DPTheory.PrivateDistributionTesting.rowLaw :
ℝ → DPTheory.PrivateDistributionTesting.Cell → MeasureTheory.Measure (Bool × Bool)
:=
fun e x => (DPTheory.rrBoolPMF e x.1).toMeasure.prod (DPTheory.rrBoolPMF e x.2).toMeasure
```

### `DPTheory.PrivateDistributionTesting.rowReports` (`def`, L1643)

```lean
def DPTheory.PrivateDistributionTesting.rowReports :
{n : ℕ} →
  ℝ →
    (Fin n → DPTheory.PrivateDistributionTesting.Cell) → MeasureTheory.Measure (Fin n → Bool × Bool)
:=
fun {n} e x => MeasureTheory.Measure.pi fun i => DPTheory.PrivateDistributionTesting.rowLaw e (x i)
```

### `DPTheory.PrivateDistributionTesting.rowDecision` (`def`, L1665)

```lean
def DPTheory.PrivateDistributionTesting.rowDecision :
{n : ℕ} → ℝ → (Fin n → DPTheory.PrivateDistributionTesting.Cell) → Bool
:=
fun {n} B y =>
  decide
    (B ≤ |DPTheory.PrivateDistributionTesting.score DPTheory.PrivateDistributionTesting.contrast y|)
```

### `DPTheory.PrivateDistributionTesting.rowTest` (`def`, L1667)

```lean
def DPTheory.PrivateDistributionTesting.rowTest :
{n : ℕ} → ℝ → ℝ → (Fin n → DPTheory.PrivateDistributionTesting.Cell) → MeasureTheory.Measure Bool
:=
fun {n} e B x =>
  MeasureTheory.Measure.map (DPTheory.PrivateDistributionTesting.rowDecision B)
    (DPTheory.PrivateDistributionTesting.rowReports e x)
```

### `DPTheory.PrivateDistributionTesting.rowState` (`def`, L1669)

```lean
def DPTheory.PrivateDistributionTesting.rowState :
{n : ℕ} → ℕ → (Fin n → DPTheory.PrivateDistributionTesting.Cell) → ℝ
:=
fun {n} τ y =>
  (DPTheory.PrivateDistributionTesting.intrusion τ fun i => (y i).1) -
    DPTheory.PrivateDistributionTesting.intrusion (τ - n) fun i => (y i).2
```

### `DPTheory.PrivateDistributionTesting.closeView` (`def`, L1672)

```lean
def DPTheory.PrivateDistributionTesting.closeView :
(n : ℕ) → ℝ → ℝ → ℕ → (Fin (n + n) → Bool) → MeasureTheory.Measure (ℝ × Bool)
:=
fun n e B τ x =>
  MeasureTheory.Measure.map
    (fun y =>
      (DPTheory.PrivateDistributionTesting.rowState τ y,
        DPTheory.PrivateDistributionTesting.rowDecision B y))
    (DPTheory.PrivateDistributionTesting.rowReports e
      (DPTheory.PrivateDistributionTesting.zipBlocks ⋯ x))
```

### `DPTheory.PrivateDistributionTesting.closeOutput` (`def`, L1675)

```lean
def DPTheory.PrivateDistributionTesting.closeOutput :
(n : ℕ) → ℝ → ℝ → (Fin (n + n) → Bool) → MeasureTheory.Measure Bool
:=
fun n e B x =>
  DPTheory.PrivateDistributionTesting.rowTest e B
    (DPTheory.PrivateDistributionTesting.zipBlocks ⋯ x)
```

### `DPTheory.PrivateDistributionTesting.pairDistance` (`def`, L1845)

```lean
def DPTheory.PrivateDistributionTesting.pairDistance :
{n : ℕ} → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ
:=
fun {n} p q =>
  DPTheory.PrivateDistributionTesting.avg p fun x =>
    DPTheory.PrivateDistributionTesting.avg q fun y => |↑↑x - ↑↑y|
```

### `DPTheory.PrivateDistributionTesting.closeShuffle` (`def`, L1931)

```lean
def DPTheory.PrivateDistributionTesting.closeShuffle :
{n : ℕ} → ℝ → Finset (Fin n) → Finset (Fin n) → (Fin (n + n) → Bool) → MeasureTheory.Measure (ℕ × ℕ)
:=
fun {n} e H K x =>
  MeasureTheory.Measure.map
    (fun y => ({i ∈ H | (y i).1 = true}.card, {i ∈ K | (y i).2 = true}.card))
    (DPTheory.PrivateDistributionTesting.rowReports e
      (DPTheory.PrivateDistributionTesting.zipBlocks ⋯ x))
```

### `DPTheory.PrivateDistributionTesting.tensor` (`def`, L2099)

```lean
def DPTheory.PrivateDistributionTesting.tensor :
{A : Type u_1} → {B : Type u_2} → (A → ℝ) → (B → ℝ) → A × B → ℝ
:=
fun {A} {B} p q x => p x.1 * q x.2
```

### `DPTheory.PrivateDistributionTesting.CloseAcc` (`def`, L2181)

```lean
def DPTheory.PrivateDistributionTesting.CloseAcc :
{A : Type u_1} →
  [Fintype A] → (r n : ℕ) → ℝ → ((Fin (r + n) → A) → MeasureTheory.Measure Bool) → Prop
:=
fun {A} [Fintype A] r n α M =>
  (∀ (p : A → ℝ),
      DPTheory.PrivateDistributionTesting.Law p →
        DPTheory.PrivateDistributionTesting.pairRisk p p M true ≤ 1 / 3) ∧
    ∀ (p q : A → ℝ),
      DPTheory.PrivateDistributionTesting.Law p →
        DPTheory.PrivateDistributionTesting.Law q →
          α ≤ DPTheory.PrivateDistributionTesting.tv p q →
            DPTheory.PrivateDistributionTesting.pairRisk p q M false ≤ 1 / 3
```

### `DPTheory.PrivateDistributionTesting.IndepAcc` (`def`, L2185)

```lean
def DPTheory.PrivateDistributionTesting.IndepAcc :
{A : Type u_1} →
  [Fintype A] →
    {n : ℕ} →
      {B : Type u_2} → [Fintype B] → ℝ → ((Fin n → A × B) → MeasureTheory.Measure Bool) → Prop
:=
fun {A} [Fintype A] {n} {B} [Fintype B] α M =>
  (∀ (p : A → ℝ) (q : B → ℝ),
      DPTheory.PrivateDistributionTesting.Law p →
        DPTheory.PrivateDistributionTesting.Law q →
          DPTheory.PrivateDistributionTesting.risk (DPTheory.PrivateDistributionTesting.tensor p q)
              M true ≤
            1 / 3) ∧
    ∀ (P : A × B → ℝ),
      DPTheory.PrivateDistributionTesting.Law P →
        (∀ (p : A → ℝ) (q : B → ℝ),
            DPTheory.PrivateDistributionTesting.Law p →
              DPTheory.PrivateDistributionTesting.Law q →
                α ≤
                  DPTheory.PrivateDistributionTesting.tv P
                    (DPTheory.PrivateDistributionTesting.tensor p q)) →
          DPTheory.PrivateDistributionTesting.risk P M false ≤ 1 / 3
```

### `DPTheory.PrivateDistributionTesting.atom` (`def`, L2290)

```lean
def DPTheory.PrivateDistributionTesting.atom :
{A : Type u_1} → {B : Type u_2} → [DecidableEq B] → (A → B) → B → A → ℝ
:=
fun {A} {B} [DecidableEq B] u i a => if u a = i then 1 else 0
```

### `DPTheory.PrivateDistributionTesting.gap` (`def`, L2292)

```lean
def DPTheory.PrivateDistributionTesting.gap :
{A : Type u_1} → {B : Type u_2} → [DecidableEq B] → (A → B) → (A → B) → B → A → ℝ
:=
fun {A} {B} [DecidableEq B] u v i a =>
  DPTheory.PrivateDistributionTesting.atom u i a - DPTheory.PrivateDistributionTesting.atom v i a
```

### `DPTheory.PrivateDistributionTesting.distanceScore` (`def`, L2294)

```lean
def DPTheory.PrivateDistributionTesting.distanceScore :
{A : Type u_1} →
  {n : ℕ} → {B : Type u_2} → [Fintype B] → [DecidableEq B] → (A → B) → (A → B) → (Fin n → A) → ℝ
:=
fun {A} {n} {B} [Fintype B] [DecidableEq B] u v x =>
  (∑ i,
      |DPTheory.PrivateDistributionTesting.score (DPTheory.PrivateDistributionTesting.gap u v i)
          x|) /
    2
```

### `DPTheory.PrivateDistributionTesting.distancePMF` (`def`, L2372)

```lean
def DPTheory.PrivateDistributionTesting.distancePMF :
{T : ℝ} → 0 < T → ℝ → PMF Bool
:=
fun {T} hT s => DPTheory.PrivateDistributionTesting.meanPMF (fun x => s) hT fun x => ()
```

### `DPTheory.PrivateDistributionTesting.distanceTest` (`def`, L2379)

```lean
def DPTheory.PrivateDistributionTesting.distanceTest :
{A : Type u_1} →
  {n : ℕ} →
    {B : Type u_2} →
      [Fintype B] →
        [DecidableEq B] →
          (A → B) → (A → B) → {T : ℝ} → 0 < T → (Fin n → A) → MeasureTheory.Measure Bool
:=
fun {A} {n} {B} [Fintype B] [DecidableEq B] u v {T} hT x =>
  (DPTheory.PrivateDistributionTesting.distancePMF hT
      (DPTheory.PrivateDistributionTesting.distanceScore u v x)).toMeasure
```

### `DPTheory.PrivateDistributionTesting.ReportsPair` (`abbrev`, L2514)

```lean
abbrev DPTheory.PrivateDistributionTesting.ReportsPair :
ℕ → Type
:=
fun k => Fin k × Fin k
```

### `DPTheory.PrivateDistributionTesting.localRow` (`def`, L2516)

```lean
def DPTheory.PrivateDistributionTesting.localRow :
{A : Type u_1} →
  {k : ℕ} →
    [NeZero k] → (A → Fin k) → (A → Fin k) → ℝ → ℝ → A → MeasureTheory.Measure (Fin k × Fin k)
:=
fun {A} {k} [NeZero k] u v e d x =>
  (DPTheory.rrFinPMF e (u x)).toMeasure.prod (DPTheory.rrFinPMF d (v x)).toMeasure
```

### `DPTheory.PrivateDistributionTesting.localRows` (`def`, L2519)

```lean
def DPTheory.PrivateDistributionTesting.localRows :
{A : Type u_1} →
  {n k : ℕ} →
    [NeZero k] →
      (A → Fin k) →
        (A → Fin k) → ℝ → ℝ → (Fin n → A) → MeasureTheory.Measure (Fin n → Fin k × Fin k)
:=
fun {A} {n k} [NeZero k] u v e d x =>
  MeasureTheory.Measure.pi fun i => DPTheory.PrivateDistributionTesting.localRow u v e d (x i)
```

### `DPTheory.PrivateDistributionTesting.decideDistance` (`def`, L2554)

```lean
def DPTheory.PrivateDistributionTesting.decideDistance :
{n k : ℕ} → ℝ → (Fin n → DPTheory.PrivateDistributionTesting.ReportsPair k) → Bool
:=
fun {n k} T y =>
  decide (T / 2 ≤ DPTheory.PrivateDistributionTesting.distanceScore Prod.fst Prod.snd y)
```

### `DPTheory.PrivateDistributionTesting.sanitizedTest` (`def`, L2557)

```lean
def DPTheory.PrivateDistributionTesting.sanitizedTest :
{A : Type u_1} →
  {n k : ℕ} →
    [NeZero k] → (A → Fin k) → (A → Fin k) → ℝ → ℝ → ℝ → (Fin n → A) → MeasureTheory.Measure Bool
:=
fun {A} {n k} [NeZero k] u v e d T x =>
  MeasureTheory.Measure.map (DPTheory.PrivateDistributionTesting.decideDistance T)
    (DPTheory.PrivateDistributionTesting.localRows u v e d x)
```

### `DPTheory.PrivateDistributionTesting.attenuation` (`def`, L2597)

```lean
def DPTheory.PrivateDistributionTesting.attenuation :
ℕ → ℝ → ℝ
:=
fun k e => (Real.exp e - 1) / (Real.exp e + ↑k - 1)
```

### `DPTheory.PrivateDistributionTesting.flat` (`def`, L2694)

```lean
def DPTheory.PrivateDistributionTesting.flat :
(k : ℕ) → Fin k → ℝ
:=
fun k x => 1 / ↑k
```

### `DPTheory.PrivateDistributionTesting.reportCounts` (`def`, L2714)

```lean
def DPTheory.PrivateDistributionTesting.reportCounts :
{n k : ℕ} →
  Finset (Fin n) →
    Finset (Fin n) → (Fin n → DPTheory.PrivateDistributionTesting.ReportsPair k) → Fin k → ℝ
:=
fun {n k} H K y i =>
  ∑ j ∈ H, DPTheory.PrivateDistributionTesting.atom Prod.fst i (y j) -
    ∑ j ∈ K, DPTheory.PrivateDistributionTesting.atom Prod.snd i (y j)
```

### `DPTheory.PrivateDistributionTesting.reportView` (`def`, L2717)

```lean
def DPTheory.PrivateDistributionTesting.reportView :
{n k : ℕ} →
  Finset (Fin n) →
    Finset (Fin n) →
      ℝ → (Fin n → DPTheory.PrivateDistributionTesting.ReportsPair k) → (Fin k → ℝ) × Bool
:=
fun {n k} H K T y =>
  (DPTheory.PrivateDistributionTesting.reportCounts H K y,
    DPTheory.PrivateDistributionTesting.decideDistance T y)
```

### `DPTheory.PrivateDistributionTesting.finiteClose` (`def`, L2726)

```lean
def DPTheory.PrivateDistributionTesting.finiteClose :
{k : ℕ} → [NeZero k] → (n : ℕ) → ℝ → ℝ → (Fin (n + n) → Fin k) → MeasureTheory.Measure Bool
:=
fun {k} [NeZero k] n e T x =>
  DPTheory.PrivateDistributionTesting.sanitizedTest Prod.fst Prod.snd e e T
    (DPTheory.PrivateDistributionTesting.zipBlocks ⋯ x)
```

### `DPTheory.PrivateDistributionTesting.finiteView` (`def`, L2729)

```lean
def DPTheory.PrivateDistributionTesting.finiteView :
{n k : ℕ} →
  [NeZero k] →
    ℝ →
      ℝ →
        Finset (Fin n) →
          Finset (Fin n) → (Fin (n + n) → Fin k) → MeasureTheory.Measure ((Fin k → ℝ) × Bool)
:=
fun {n k} [NeZero k] e T H K x =>
  MeasureTheory.Measure.map (DPTheory.PrivateDistributionTesting.reportView H K T)
    (DPTheory.PrivateDistributionTesting.localRows Prod.fst Prod.snd e e
      (DPTheory.PrivateDistributionTesting.zipBlocks ⋯ x))
```

### `DPTheory.PrivateDistributionTesting.finiteShuffle` (`def`, L2742)

```lean
def DPTheory.PrivateDistributionTesting.finiteShuffle :
{n k : ℕ} →
  [NeZero k] →
    ℝ →
      Finset (Fin n) →
        Finset (Fin n) → (Fin (n + n) → Fin k) → MeasureTheory.Measure ((Fin k → ℝ) × (Fin k → ℝ))
:=
fun {n k} [NeZero k] e H K x =>
  MeasureTheory.Measure.map
    (fun y =>
      (DPTheory.PrivateDistributionTesting.reportCounts H ∅ y,
        DPTheory.PrivateDistributionTesting.reportCounts ∅ K y))
    (DPTheory.PrivateDistributionTesting.localRows Prod.fst Prod.snd e e
      (DPTheory.PrivateDistributionTesting.zipBlocks ⋯ x))
```

### `DPTheory.PrivateDistributionTesting.maskUsers` (`def`, L2832)

```lean
def DPTheory.PrivateDistributionTesting.maskUsers :
{A : Type u_1} → {n : ℕ} → Finset (Fin n) → (Fin n → A) → (Fin n → A) → Fin n → A
:=
fun {A} {n} H d x i => if i ∈ H then x i else d i
```

### `DPTheory.PrivateDistributionTesting.streamSlots` (`def`, L2883)

```lean
def DPTheory.PrivateDistributionTesting.streamSlots :
ℕ → ℝ → ℕ
:=
fun n γ => min n (2 * n - 2 * ⌈2 * γ * ↑n⌉₊)
```

### `DPTheory.PrivateDistributionTesting.baseline` (`def`, L2909)

```lean
def DPTheory.PrivateDistributionTesting.baseline :
(m t : ℕ) → DPTheory.PrivateDistributionTesting.Alphabet m t → ℝ
:=
fun m t x => 1 / (2 * ↑m + ↑t)
```

### `DPTheory.PrivateDistributionTesting.maskedAvg` (`def`, L3288)

```lean
def DPTheory.PrivateDistributionTesting.maskedAvg :
{A : Type u_1} → [Fintype A] → (A → ℝ) → (A → ℝ) → (r : ℕ) → (Fin r → Bool) → ((Fin r → A) → ℝ) → ℝ
:=
fun {A} [Fintype A] p q x x_1 x_2 =>
  Nat.brecOn (motive := fun x => (Fin x → Bool) → ((Fin x → A) → ℝ) → ℝ) x
    (DPTheory.PrivateDistributionTesting.maskedAvg._f p q) x_1 x_2
```

### `DPTheory.PrivateDistributionTesting.usedBit` (`def`, L3318)

```lean
def DPTheory.PrivateDistributionTesting.usedBit :
Bool → ℝ
:=
fun b => if b = true then 1 else 0
```

### `DPTheory.PrivateDistributionTesting.cappedRisk` (`def`, L3320)

```lean
def DPTheory.PrivateDistributionTesting.cappedRisk :
{A : Type u_1} →
  [Fintype A] →
    {n : ℕ} →
      (A → ℝ) → (A → ℝ) → ℝ → ℕ → ((Fin (n + n) → A) → MeasureTheory.Measure Bool) → Bool → ℝ
:=
fun {A} [Fintype A] {n} p q θ m M b =>
  DPTheory.PrivateDistributionTesting.iid (DPTheory.PrivateDistributionTesting.coin θ) n fun z =>
    if
        DPTheory.PrivateDistributionTesting.score DPTheory.PrivateDistributionTesting.usedBit z ≤
          ↑m then
      DPTheory.PrivateDistributionTesting.maskedAvg p q n z fun x =>
        DPTheory.PrivateDistributionTesting.risk q (fun y => M (Fin.append x y)) b
    else if b = true then 0 else 1
```

### `DPTheory.PrivateDistributionTesting.shuffleDecision` (`def`, L3450)

```lean
def DPTheory.PrivateDistributionTesting.shuffleDecision :
{k : ℕ} → ℝ → (Fin k → ℝ) × (Fin k → ℝ) → Bool
:=
fun {k} T s => if T / 2 ≤ (∑ i, |s.1 i + s.2 i|) / 2 then true else false
```

### `DPTheory.PrivateDistributionTesting.predictiveGap` (`def`, L3746)

```lean
def DPTheory.PrivateDistributionTesting.predictiveGap :
{n m t : ℕ} →
  {S : Type u_5} →
    [inst : MeasurableSpace S] →
      ℝ →
        ((Fin n → DPTheory.PrivateDistributionTesting.Alphabet m t) → MeasureTheory.Measure S) →
          (DPTheory.PrivateDistributionTesting.Alphabet m t → S → ℝ) → ℝ
:=
fun {n m t} {S} [MeasurableSpace S] α M F =>
  (∑ z,
      ((DPTheory.PrivateDistributionTesting.avg (DPTheory.PrivateDistributionTesting.paninski t α z)
          fun a =>
          DPTheory.PrivateDistributionTesting.observe
            (DPTheory.PrivateDistributionTesting.paninski t α z) M (F a)) -
        DPTheory.PrivateDistributionTesting.avg (DPTheory.PrivateDistributionTesting.baseline m t)
          fun a =>
          DPTheory.PrivateDistributionTesting.observe
            (DPTheory.PrivateDistributionTesting.paninski t α z) M (F a))) /
    ↑(Fintype.card (DPTheory.PrivateDistributionTesting.Signs m))
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (20)

### `DPTheory.PrivateDistributionTesting.observe_transfer` (`theorem`, L253)

```lean
theorem DPTheory.PrivateDistributionTesting.observe_transfer :
∀ {A : Type u_1} [inst : Fintype A] {n : ℕ} [inst_1 : DecidableEq A] {S : Type u_2}
  [inst_2 : MeasurableSpace S] {ε δ d : ℝ} {M : (Fin n → A) → MeasureTheory.Measure S},
  DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
    ε ≤ 1 →
      ∀ {p q : A → ℝ},
        DPTheory.PrivateDistributionTesting.Law p →
          DPTheory.PrivateDistributionTesting.Law q →
            DPTheory.PrivateDistributionTesting.Shift p q d →
              0 ≤ d →
                20 * ↑n * d * ε ≤ 1 →
                  ∀ {g : S → ℝ},
                    Measurable g →
                      (∀ (s : S), |g s| ≤ 1) →
                        ((DPTheory.PrivateDistributionTesting.observe p M fun s => max (g s) 0) -
                            DPTheory.PrivateDistributionTesting.observe q M fun s => max (g s) 0) ≤
                          (1 / 2 *
                                DPTheory.PrivateDistributionTesting.observe q M fun s => g s ^ 2) +
                              (12 * ↑n * d * ε) ^ 2 / 2 +
                            6 * ↑n * d * δ
```

### `DPTheory.PrivateDistributionTesting.posterior_coordinate` (`theorem`, L359)

```lean
theorem DPTheory.PrivateDistributionTesting.posterior_coordinate :
∀ {A : Type u_1} [inst : Fintype A] {n : ℕ} [inst_1 : DecidableEq A] {S : Type u_2}
  [inst_2 : MeasurableSpace S] {ε δ d : ℝ} {M : (Fin n → A) → MeasureTheory.Measure S} {m : ℕ},
  DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
    ε ≤ 1 →
      0 ≤ d →
        20 * ↑n * d * ε ≤ 1 →
          ∀ {p : DPTheory.PrivateDistributionTesting.Signs m → A → ℝ},
            (∀ (z : DPTheory.PrivateDistributionTesting.Signs m),
                DPTheory.PrivateDistributionTesting.Law (p z)) →
              ∀ (j : Fin m),
                (∀ (z : DPTheory.PrivateDistributionTesting.Signs m),
                    DPTheory.PrivateDistributionTesting.Shift (p z)
                      (p ((DPTheory.PrivateDistributionTesting.flipAt j) z)) d) →
                  ∀ {g : S → ℝ},
                    DPTheory.PrivateDistributionTesting.IsPosterior p M j g →
                      DPTheory.PrivateDistributionTesting.secondMoment p M g ≤
                        (12 * ↑n * d * ε) ^ 2 + 12 * ↑n * d * δ
```

### `DPTheory.PrivateDistributionTesting.approximate_posterior_correlation` (`theorem`, L411)

```lean
theorem DPTheory.PrivateDistributionTesting.approximate_posterior_correlation :
∀ {n m t : ℕ},
  0 < m →
    t ≤ 1 →
      ∀ {α ε δ : ℝ},
        0 ≤ α →
          α ≤ 1 / 4 →
            ∀ {S : Type u_2} [inst : MeasurableSpace S]
              {M :
                (Fin n → DPTheory.PrivateDistributionTesting.Alphabet m t) →
                  MeasureTheory.Measure S},
              DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
                ε ≤ 1 →
                  ↑n * α * ε / (2 * ↑m) ≤ 1 / 80 →
                    ∀ (g : Fin m → S → ℝ),
                      (∀ (j : Fin m),
                          DPTheory.PrivateDistributionTesting.IsPosterior
                            (DPTheory.PrivateDistributionTesting.paninski t α) M j (g j)) →
                        ∑ j,
                            DPTheory.PrivateDistributionTesting.secondMoment
                              (DPTheory.PrivateDistributionTesting.paninski t α) M (g j) ≤
                          1728 * ↑n ^ 2 * α ^ 2 * ε ^ 2 / (2 * ↑m + ↑t) + 24 * ↑n * α * δ
```

### `DPTheory.PrivateDistributionTesting.independence_lower` (`theorem`, L826)

```lean
theorem DPTheory.PrivateDistributionTesting.independence_lower :
∀ {n : ℕ} {α ε δ : ℝ},
  0 ≤ α →
    α ≤ 1 / 4 →
      ε ≤ 1 →
        ∀ {M : (Fin n → Bool × Bool) → MeasureTheory.Measure Bool},
          DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
            (∀ (p q : Bool → ℝ),
                DPTheory.PrivateDistributionTesting.Law p →
                  DPTheory.PrivateDistributionTesting.Law q →
                    DPTheory.PrivateDistributionTesting.risk
                        (DPTheory.PrivateDistributionTesting.product p q) M true ≤
                      1 / 3) →
              (∀ (P : Bool × Bool → ℝ),
                  DPTheory.PrivateDistributionTesting.Law P →
                    (∀ (p q : Bool → ℝ),
                        DPTheory.PrivateDistributionTesting.Law p →
                          DPTheory.PrivateDistributionTesting.Law q →
                            α ≤
                              DPTheory.PrivateDistributionTesting.tv P
                                (DPTheory.PrivateDistributionTesting.product p q)) →
                      DPTheory.PrivateDistributionTesting.risk P M false ≤ 1 / 3) →
                1 / 3 ≤ ↑n * (2 * α) * (2 * ε + δ)
```

### `DPTheory.PrivateDistributionTesting.paired_closeness_upper` (`theorem`, L1057)

```lean
theorem DPTheory.PrivateDistributionTesting.paired_closeness_upper :
∀ {n : ℕ} {α ε : ℝ},
  0 < α →
    0 ≤ ε →
      384 ≤ ↑n * α ^ 2 →
        16 ≤ ↑n * α * ε →
          ∃ M,
            DPTheory.ProbPureDP M DPTheory.HammingAdj ε ∧
              (∀ (p : Bool → ℝ),
                  DPTheory.PrivateDistributionTesting.Law p →
                    DPTheory.PrivateDistributionTesting.risk
                        (DPTheory.PrivateDistributionTesting.independentPair p p) M true ≤
                      1 / 3) ∧
                ∀ (p q : Bool → ℝ),
                  DPTheory.PrivateDistributionTesting.Law p →
                    DPTheory.PrivateDistributionTesting.Law q →
                      α ≤ DPTheory.PrivateDistributionTesting.tv p q →
                        DPTheory.PrivateDistributionTesting.risk
                            (DPTheory.PrivateDistributionTesting.independentPair p q) M false ≤
                          1 / 3
```

### `DPTheory.PrivateDistributionTesting.paired_independence_upper` (`theorem`, L1108)

```lean
theorem DPTheory.PrivateDistributionTesting.paired_independence_upper :
∀ {n : ℕ} {α ε : ℝ},
  0 < α →
    0 ≤ ε →
      1536 ≤ ↑n * α ^ 2 →
        32 ≤ ↑n * α * ε →
          ∃ M,
            DPTheory.ProbPureDP M DPTheory.HammingAdj ε ∧
              (∀ (u v : Bool → ℝ),
                  DPTheory.PrivateDistributionTesting.Law u →
                    DPTheory.PrivateDistributionTesting.Law v →
                      DPTheory.PrivateDistributionTesting.risk
                          (DPTheory.PrivateDistributionTesting.independentPair
                            (DPTheory.PrivateDistributionTesting.product u v)
                            (DPTheory.PrivateDistributionTesting.product u v))
                          M true ≤
                        1 / 3) ∧
                ∀ (p : Bool × Bool → ℝ),
                  DPTheory.PrivateDistributionTesting.Law p →
                    (∀ (u v : Bool → ℝ),
                        DPTheory.PrivateDistributionTesting.Law u →
                          DPTheory.PrivateDistributionTesting.Law v →
                            α ≤
                              DPTheory.PrivateDistributionTesting.tv p
                                (DPTheory.PrivateDistributionTesting.product u v)) →
                      DPTheory.PrivateDistributionTesting.risk
                          (DPTheory.PrivateDistributionTesting.independentPair p p) M false ≤
                        1 / 3
```

### `DPTheory.PrivateDistributionTesting.local_uniformity_upper` (`theorem`, L1391)

```lean
theorem DPTheory.PrivateDistributionTesting.local_uniformity_upper :
∀ {n : ℕ} {α ε : ℝ},
  0 < α →
    0 < ε →
      ε ≤ 1 →
        768 ≤ ↑n * α ^ 2 * ε ^ 2 →
          have B := ↑n * α * ε / 8;
          (∀ (τ : ℕ),
              DPTheory.ProbPureDP (DPTheory.PrivateDistributionTesting.panView ε B τ)
                DPTheory.HammingAdj ε) ∧
            (∀ (H : Finset (Fin n)),
                DPTheory.ProbPureDP (DPTheory.PrivateDistributionTesting.shuffleCount ε H)
                  DPTheory.HammingAdj ε) ∧
              DPTheory.PrivateDistributionTesting.risk
                    (DPTheory.PrivateDistributionTesting.coin (1 / 2))
                    (DPTheory.PrivateDistributionTesting.localTest ε B) true ≤
                  1 / 3 ∧
                ∀ (p : Bool → ℝ),
                  DPTheory.PrivateDistributionTesting.Law p →
                    α ≤
                        DPTheory.PrivateDistributionTesting.tv p
                          (DPTheory.PrivateDistributionTesting.coin (1 / 2)) →
                      DPTheory.PrivateDistributionTesting.risk p
                          (DPTheory.PrivateDistributionTesting.localTest ε B) false ≤
                        1 / 3
```

### `DPTheory.PrivateDistributionTesting.summary_uniformity_lower` (`theorem`, L1532)

```lean
theorem DPTheory.PrivateDistributionTesting.summary_uniformity_lower :
∀ {n : ℕ} {S : Type u_2} [inst : MeasurableSpace S] {M : (Fin n → Bool) → MeasureTheory.Measure S}
  {α ε δ : ℝ},
  0 ≤ α →
    α ≤ 1 / 4 →
      ε ≤ 1 →
        DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
          ∀ {f : S → Bool},
            Measurable f →
              DPTheory.PrivateDistributionTesting.risk
                    (DPTheory.PrivateDistributionTesting.coin (1 / 2))
                    (fun x => MeasureTheory.Measure.map f (M x)) true ≤
                  1 / 3 →
                (∀ (p : Bool → ℝ),
                    DPTheory.PrivateDistributionTesting.Law p →
                      α ≤
                          DPTheory.PrivateDistributionTesting.tv p
                            (DPTheory.PrivateDistributionTesting.coin (1 / 2)) →
                        DPTheory.PrivateDistributionTesting.risk p
                            (fun x => MeasureTheory.Measure.map f (M x)) false ≤
                          1 / 3) →
                  1 / 3 ≤ ↑n * α * (2 * ε + δ) ∧ 1 / 96 ≤ ↑n * α ^ 2
```

### `DPTheory.PrivateDistributionTesting.summary_closeness_lower` (`theorem`, L1547)

```lean
theorem DPTheory.PrivateDistributionTesting.summary_closeness_lower :
∀ {n r : ℕ} {S : Type u_2} [inst : MeasurableSpace S]
  {M : (Fin (r + n) → Bool) → MeasureTheory.Measure S} {α ε δ : ℝ},
  0 ≤ α →
    α ≤ 1 / 4 →
      ε ≤ 1 →
        DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
          ∀ {f : S → Bool},
            Measurable f →
              (∀ (p : Bool → ℝ),
                  DPTheory.PrivateDistributionTesting.Law p →
                    DPTheory.PrivateDistributionTesting.pairRisk p p
                        (fun x => MeasureTheory.Measure.map f (M x)) true ≤
                      1 / 3) →
                (∀ (p q : Bool → ℝ),
                    DPTheory.PrivateDistributionTesting.Law p →
                      DPTheory.PrivateDistributionTesting.Law q →
                        α ≤ DPTheory.PrivateDistributionTesting.tv p q →
                          DPTheory.PrivateDistributionTesting.pairRisk p q
                              (fun x => MeasureTheory.Measure.map f (M x)) false ≤
                            1 / 3) →
                  1 / 3 ≤ ↑n * α * (2 * ε + δ) ∧ 1 / 96 ≤ ↑n * α ^ 2
```

### `DPTheory.PrivateDistributionTesting.unequal_impossible` (`theorem`, L1603)

```lean
theorem DPTheory.PrivateDistributionTesting.unequal_impossible :
∀ (r : ℕ) {M : (Fin (r + 8) → Bool) → MeasureTheory.Measure Bool},
  DPTheory.ProbApproxDP M DPTheory.HammingAdj (1 / 32) (1 / 640) →
    (∀ (p : Bool → ℝ),
        DPTheory.PrivateDistributionTesting.Law p →
          DPTheory.PrivateDistributionTesting.pairRisk p p M true ≤ 1 / 3) →
      ¬∀ (p q : Bool → ℝ),
          DPTheory.PrivateDistributionTesting.Law p →
            DPTheory.PrivateDistributionTesting.Law q →
              1 / 4 ≤ DPTheory.PrivateDistributionTesting.tv p q →
                DPTheory.PrivateDistributionTesting.pairRisk p q M false ≤ 1 / 3
```

### `DPTheory.PrivateDistributionTesting.pan_closeness_upper` (`theorem`, L1799)

```lean
theorem DPTheory.PrivateDistributionTesting.pan_closeness_upper :
∀ {n : ℕ} {α ε : ℝ},
  0 < α →
    0 < ε →
      ε ≤ 1 →
        3072 ≤ ↑n * α ^ 2 * ε ^ 2 →
          have B := ↑n * α * ε / 16;
          (∀ (τ : ℕ),
              DPTheory.ProbPureDP (DPTheory.PrivateDistributionTesting.closeView n (ε / 2) B τ)
                DPTheory.HammingAdj ε) ∧
            (∀ (p : Bool → ℝ),
                DPTheory.PrivateDistributionTesting.Law p →
                  DPTheory.PrivateDistributionTesting.pairRisk p p
                      (DPTheory.PrivateDistributionTesting.closeOutput n (ε / 2) B) true ≤
                    1 / 3) ∧
              ∀ (p q : Bool → ℝ),
                DPTheory.PrivateDistributionTesting.Law p →
                  DPTheory.PrivateDistributionTesting.Law q →
                    α ≤ DPTheory.PrivateDistributionTesting.tv p q →
                      DPTheory.PrivateDistributionTesting.pairRisk p q
                          (DPTheory.PrivateDistributionTesting.closeOutput n (ε / 2) B) false ≤
                        1 / 3
```

### `DPTheory.PrivateDistributionTesting.independence_impossible` (`theorem`, L2062)

```lean
theorem DPTheory.PrivateDistributionTesting.independence_impossible :
∀ {M : (Fin 8 → DPTheory.PrivateDistributionTesting.Cell) → MeasureTheory.Measure Bool},
  DPTheory.ProbApproxDP M DPTheory.HammingAdj (1 / 32) (1 / 640) →
    (∀ (p q : Bool → ℝ),
        DPTheory.PrivateDistributionTesting.Law p →
          DPTheory.PrivateDistributionTesting.Law q →
            DPTheory.PrivateDistributionTesting.risk
                (DPTheory.PrivateDistributionTesting.product p q) M true ≤
              1 / 3) →
      ¬∀ (P : Bool × Bool → ℝ),
          DPTheory.PrivateDistributionTesting.Law P →
            (∀ (p q : Bool → ℝ),
                DPTheory.PrivateDistributionTesting.Law p →
                  DPTheory.PrivateDistributionTesting.Law q →
                    1 / 4 ≤
                      DPTheory.PrivateDistributionTesting.tv P
                        (DPTheory.PrivateDistributionTesting.product p q)) →
              DPTheory.PrivateDistributionTesting.risk P M false ≤ 1 / 3
```

### `DPTheory.PrivateDistributionTesting.intrusion_impossible` (`theorem`, L2071)

```lean
theorem DPTheory.PrivateDistributionTesting.intrusion_impossible :
∀ {S : Type u_2} [inst : MeasurableSpace S] {M : (Fin 8 → Bool) → MeasureTheory.Measure (S × Bool)},
  DPTheory.ProbApproxDP M DPTheory.HammingAdj (1 / 32) (1 / 640) →
    DPTheory.PrivateDistributionTesting.risk (DPTheory.PrivateDistributionTesting.coin (1 / 2))
          (fun x => MeasureTheory.Measure.map Prod.snd (M x)) true ≤
        1 / 3 →
      ¬∀ (p : Bool → ℝ),
          DPTheory.PrivateDistributionTesting.Law p →
            1 / 4 ≤
                DPTheory.PrivateDistributionTesting.tv p
                  (DPTheory.PrivateDistributionTesting.coin (1 / 2)) →
              DPTheory.PrivateDistributionTesting.risk p
                  (fun x => MeasureTheory.Measure.map Prod.snd (M x)) false ≤
                1 / 3
```

### `DPTheory.PrivateDistributionTesting.finite_pan_uniformity_upper` (`theorem`, L2775)

```lean
theorem DPTheory.PrivateDistributionTesting.finite_pan_uniformity_upper :
∀ {n k : ℕ} [inst : NeZero k] {α e : ℝ},
  0 < α →
    0 < e →
      12 * ↑k ≤ ↑n * (DPTheory.PrivateDistributionTesting.attenuation k e * α) ^ 2 →
        have T := ↑n * (DPTheory.PrivateDistributionTesting.attenuation k e * α);
        (∀ (H : Finset (Fin n)),
            DPTheory.ProbPureDP
              (fun x =>
                MeasureTheory.Measure.map (DPTheory.PrivateDistributionTesting.reportView H H T)
                  (DPTheory.PrivateDistributionTesting.localRows id id e 0 x))
              DPTheory.HammingAdj e) ∧
          ∀ (p : Fin k → ℝ),
            DPTheory.PrivateDistributionTesting.Law p →
              ∀ (b : Bool),
                (if b = true then p = DPTheory.PrivateDistributionTesting.flat k
                  else
                    α ≤
                      DPTheory.PrivateDistributionTesting.tv p
                        (DPTheory.PrivateDistributionTesting.flat k)) →
                  DPTheory.PrivateDistributionTesting.risk p
                      (DPTheory.PrivateDistributionTesting.sanitizedTest id id e 0 T) b ≤
                    1 / 3
```

### `DPTheory.PrivateDistributionTesting.four_closeness_impossible` (`theorem`, L2809)

```lean
theorem DPTheory.PrivateDistributionTesting.four_closeness_impossible :
∀ (r : ℕ) {M : (Fin (r + 32) → Fin 4) → MeasureTheory.Measure Bool},
  DPTheory.ProbApproxDP M DPTheory.HammingAdj (1 / 64) (1 / 1280) →
    ¬DPTheory.PrivateDistributionTesting.CloseAcc r 32 (1 / 4) M
```

### `DPTheory.PrivateDistributionTesting.four_independence_impossible` (`theorem`, L2821)

```lean
theorem DPTheory.PrivateDistributionTesting.four_independence_impossible :
∀ {M : (Fin 16 → Fin 4 × Fin 4) → MeasureTheory.Measure Bool},
  DPTheory.ProbApproxDP M DPTheory.HammingAdj (1 / 64) (1 / 1280) →
    ¬DPTheory.PrivateDistributionTesting.IndepAcc (1 / 4) M
```

### `DPTheory.PrivateDistributionTesting.paninski_hybrid_step` (`theorem`, L2926)

```lean
theorem DPTheory.PrivateDistributionTesting.paninski_hybrid_step :
∀ {n m t : ℕ},
  0 < m →
    ∀ {α c : ℝ},
      0 ≤ α →
        (∀ (z : DPTheory.PrivateDistributionTesting.Signs m),
            DPTheory.PrivateDistributionTesting.Law
              (DPTheory.PrivateDistributionTesting.paninski t α z)) →
          ∀ (f : (Fin (n + 1) → DPTheory.PrivateDistributionTesting.Alphabet m t) → ℝ),
            (∀ (x y : Fin (n + 1) → DPTheory.PrivateDistributionTesting.Alphabet m t),
                DPTheory.HammingAdj x y → f x - f y ≤ c) →
              ∑ z,
                  (DPTheory.PrivateDistributionTesting.iid
                      (DPTheory.PrivateDistributionTesting.paninski t α z) (n + 1) f -
                    DPTheory.PrivateDistributionTesting.iid
                      (DPTheory.PrivateDistributionTesting.paninski t α z) n fun x =>
                      DPTheory.PrivateDistributionTesting.avg
                        (DPTheory.PrivateDistributionTesting.baseline m t) fun a =>
                        f (Fin.cons a x)) ≤
                ↑(Fintype.card (DPTheory.PrivateDistributionTesting.Signs m)) *
                  (2 * ↑n * α ^ 2 * c / ↑m)
```

### `DPTheory.PrivateDistributionTesting.paninski_hybrid` (`theorem`, L2965)

```lean
theorem DPTheory.PrivateDistributionTesting.paninski_hybrid :
∀ {n m t : ℕ},
  0 < m →
    ∀ {α c : ℝ},
      0 ≤ α →
        0 ≤ c →
          (∀ (z : DPTheory.PrivateDistributionTesting.Signs m),
              DPTheory.PrivateDistributionTesting.Law
                (DPTheory.PrivateDistributionTesting.paninski t α z)) →
            ∀ (f : (Fin n → DPTheory.PrivateDistributionTesting.Alphabet m t) → ℝ),
              (∀ (x y : Fin n → DPTheory.PrivateDistributionTesting.Alphabet m t),
                  DPTheory.HammingAdj x y → f x - f y ≤ c) →
                ∑ z,
                    (DPTheory.PrivateDistributionTesting.iid
                        (DPTheory.PrivateDistributionTesting.paninski t α z) n f -
                      DPTheory.PrivateDistributionTesting.iid
                        (DPTheory.PrivateDistributionTesting.baseline m t) n f) ≤
                  ↑(Fintype.card (DPTheory.PrivateDistributionTesting.Signs m)) *
                    (↑n ^ 2 * α ^ 2 * c / ↑m)
```

### `DPTheory.PrivateDistributionTesting.finite_mixture_gap` (`theorem`, L3150)

```lean
theorem DPTheory.PrivateDistributionTesting.finite_mixture_gap :
∀ {n k : ℕ},
  2 ≤ k →
    ∀ {α c : ℝ},
      0 ≤ α →
        α ≤ 1 / 4 →
          0 ≤ c →
            ∀ (f : (Fin n → Fin k) → ℝ),
              (∀ (x y : Fin n → Fin k), DPTheory.HammingAdj x y → f x - f y ≤ c) →
                (∀ (x : Fin n → Fin k), 0 ≤ f x ∧ f x ≤ 1) →
                  DPTheory.PrivateDistributionTesting.iid
                        (DPTheory.PrivateDistributionTesting.flat k) n f ≤
                      1 / 3 →
                    (∀ (p : Fin k → ℝ),
                        DPTheory.PrivateDistributionTesting.Law p →
                          α ≤
                              DPTheory.PrivateDistributionTesting.tv p
                                (DPTheory.PrivateDistributionTesting.flat k) →
                            2 / 3 ≤ DPTheory.PrivateDistributionTesting.iid p n f) →
                      ↑k ≤ 9 * ↑n ^ 2 * α ^ 2 * c ∧ ↑k ≤ 1296 * ↑n ^ 2 * α ^ 4
```

### `DPTheory.PrivateDistributionTesting.posterior_predictive_bound` (`theorem`, L3754)

```lean
theorem DPTheory.PrivateDistributionTesting.posterior_predictive_bound :
∀ {n m t : ℕ} {S : Type u_5} [inst : MeasurableSpace S],
  0 < m →
    t ≤ 1 →
      ∀ {α ε δ : ℝ},
        0 ≤ α →
          α ≤ 1 / 4 →
            ∀
              {M :
                (Fin n → DPTheory.PrivateDistributionTesting.Alphabet m t) →
                  MeasureTheory.Measure S},
              DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
                ε ≤ 1 →
                  ↑n * α * ε / (2 * ↑m) ≤ 1 / 80 →
                    ∀ (g : Fin m → S → ℝ),
                      (∀ (j : Fin m),
                          DPTheory.PrivateDistributionTesting.IsPosterior
                            (DPTheory.PrivateDistributionTesting.paninski t α) M j (g j)) →
                        ∀ (F : DPTheory.PrivateDistributionTesting.Alphabet m t → S → ℝ),
                          (∀ (a : DPTheory.PrivateDistributionTesting.Alphabet m t),
                              Measurable (F a)) →
                            (∀ (a : DPTheory.PrivateDistributionTesting.Alphabet m t) (s : S),
                                F a s ∈ Set.Icc 0 1) →
                              ∀ (τ : ℝ),
                                2 * τ * DPTheory.PrivateDistributionTesting.predictiveGap α M F ≤
                                  α / ↑m *
                                    (1728 * ↑n ^ 2 * α ^ 2 * ε ^ 2 / (2 * ↑m + ↑t) +
                                        24 * ↑n * α * δ +
                                      ↑m * τ ^ 2)
```

## 3. Compiled Non-Vacuity Witnesses (6)

### `DPTheory.PrivateDistributionTesting.unequal_witness` (`theorem`, L1596)

```lean
theorem DPTheory.PrivateDistributionTesting.unequal_witness :
∃ M,
  DPTheory.ProbPureDP M DPTheory.HammingAdj (1 / 2) ∧
    (∀ (p : Bool → ℝ),
        DPTheory.PrivateDistributionTesting.Law p →
          DPTheory.PrivateDistributionTesting.pairRisk p p M true ≤ 1 / 3) ∧
      ∀ (p q : Bool → ℝ),
        DPTheory.PrivateDistributionTesting.Law p →
          DPTheory.PrivateDistributionTesting.Law q →
            1 / 4 ≤ DPTheory.PrivateDistributionTesting.tv p q →
              DPTheory.PrivateDistributionTesting.pairRisk p q M false ≤ 1 / 3
```

### `DPTheory.PrivateDistributionTesting.independence_witness` (`theorem`, L1612)

```lean
theorem DPTheory.PrivateDistributionTesting.independence_witness :
∃ M,
  DPTheory.ProbPureDP M DPTheory.HammingAdj (1 / 2) ∧
    (∀ (u v : Bool → ℝ),
        DPTheory.PrivateDistributionTesting.Law u →
          DPTheory.PrivateDistributionTesting.Law v →
            DPTheory.PrivateDistributionTesting.risk
                (DPTheory.PrivateDistributionTesting.independentPair
                  (DPTheory.PrivateDistributionTesting.product u v)
                  (DPTheory.PrivateDistributionTesting.product u v))
                M true ≤
              1 / 3) ∧
      DPTheory.PrivateDistributionTesting.risk
          (DPTheory.PrivateDistributionTesting.independentPair
            (DPTheory.PrivateDistributionTesting.diagonal (1 / 2))
            (DPTheory.PrivateDistributionTesting.diagonal (1 / 2)))
          M false ≤
        1 / 3
```

### `DPTheory.PrivateDistributionTesting.pan_shuffle_witness` (`theorem`, L1623)

```lean
theorem DPTheory.PrivateDistributionTesting.pan_shuffle_witness :
(∀ (τ : ℕ),
    DPTheory.ProbPureDP (DPTheory.PrivateDistributionTesting.panView (1 / 2) 768 τ)
      DPTheory.HammingAdj (1 / 2)) ∧
  (∀ (H : Finset (Fin 49152)),
      DPTheory.ProbPureDP (DPTheory.PrivateDistributionTesting.shuffleCount (1 / 2) H)
        DPTheory.HammingAdj (1 / 2)) ∧
    DPTheory.PrivateDistributionTesting.risk (DPTheory.PrivateDistributionTesting.coin (1 / 2))
          (DPTheory.PrivateDistributionTesting.localTest (1 / 2) 768) true ≤
        1 / 3 ∧
      ∀ (p : Bool → ℝ),
        DPTheory.PrivateDistributionTesting.Law p →
          1 / 4 ≤
              DPTheory.PrivateDistributionTesting.tv p
                (DPTheory.PrivateDistributionTesting.coin (1 / 2)) →
            DPTheory.PrivateDistributionTesting.risk p
                (DPTheory.PrivateDistributionTesting.localTest (1 / 2) 768) false ≤
              1 / 3
```

### `DPTheory.PrivateDistributionTesting.posterior_witness` (`theorem`, L2082)

```lean
theorem DPTheory.PrivateDistributionTesting.posterior_witness :
∀ {S : Type u_2} [inst : MeasurableSpace S]
  {M : (Fin 10 → DPTheory.PrivateDistributionTesting.Alphabet 50 1) → MeasureTheory.Measure S},
  DPTheory.ProbApproxDP M DPTheory.HammingAdj (1 / 100) (1 / 1000) →
    ∀ (g : Fin 50 → S → ℝ),
      (∀ (j : Fin 50),
          DPTheory.PrivateDistributionTesting.IsPosterior
            (DPTheory.PrivateDistributionTesting.paninski 1 (1 / 4)) M j (g j)) →
        ∑ j,
            DPTheory.PrivateDistributionTesting.secondMoment
              (DPTheory.PrivateDistributionTesting.paninski 1 (1 / 4)) M (g j) <
          1 / 10
```

### `DPTheory.PrivateDistributionTesting.four_closeness_witness` (`theorem`, L2804)

```lean
theorem DPTheory.PrivateDistributionTesting.four_closeness_witness :
∃ M,
  DPTheory.ProbPureDP M DPTheory.HammingAdj (1 / 64) ∧
    DPTheory.PrivateDistributionTesting.CloseAcc 8192 6144 (1 / 4) M
```

### `DPTheory.PrivateDistributionTesting.four_independence_witness` (`theorem`, L2816)

```lean
theorem DPTheory.PrivateDistributionTesting.four_independence_witness :
∃ M,
  DPTheory.ProbPureDP M DPTheory.HammingAdj (1 / 64) ∧
    DPTheory.PrivateDistributionTesting.IndepAcc (1 / 4) M
```

## 4. Negative-Control / Anti-Gaming Theorems (5)

### `DPTheory.PrivateDistributionTesting.reject_bounds` (`theorem`, L906)

```lean
theorem DPTheory.PrivateDistributionTesting.reject_bounds :
∀ {B : ℝ},
  0 < B →
    ∀ (s : ℝ),
      1 / 6 ≤ DPTheory.PrivateDistributionTesting.rejectProb B s ∧
        DPTheory.PrivateDistributionTesting.rejectProb B s ≤ 5 / 6
```

### `DPTheory.PrivateDistributionTesting.reject_diff` (`theorem`, L929)

```lean
theorem DPTheory.PrivateDistributionTesting.reject_diff :
∀ {B ε x y : ℝ},
  0 < B →
    0 ≤ ε →
      16 ≤ B * ε →
        |x - y| ≤ 2 →
          DPTheory.PrivateDistributionTesting.rejectProb B x -
              DPTheory.PrivateDistributionTesting.rejectProb B y ≤
            ε / 6
```

### `DPTheory.PrivateDistributionTesting.zero_rejected` (`theorem`, L1564)

```lean
theorem DPTheory.PrivateDistributionTesting.zero_rejected :
∀ (ε δ : ℝ), ¬DPTheory.ProbApproxDP (fun x => 0) DPTheory.HammingAdj ε δ
```

### `DPTheory.PrivateDistributionTesting.identity_rejected` (`theorem`, L1571)

```lean
theorem DPTheory.PrivateDistributionTesting.identity_rejected :
∀ (ε : ℝ) {δ : ℝ},
  δ < 1 → ¬DPTheory.ProbApproxDP (fun x => MeasureTheory.Measure.dirac x) DPTheory.HammingAdj ε δ
```

### `DPTheory.PrivateDistributionTesting.independent_rejected` (`theorem`, L1580)

```lean
theorem DPTheory.PrivateDistributionTesting.independent_rejected :
∀ {A : Type u_1} [inst : Fintype A] {n : ℕ} {p q : A → ℝ},
  DPTheory.PrivateDistributionTesting.Law p →
    DPTheory.PrivateDistributionTesting.Law q →
      ∀ {M : (Fin n → A) → MeasureTheory.Measure Bool},
        (∀ (x : Fin n → A), MeasureTheory.IsProbabilityMeasure (M x)) →
          (∀ (x y : Fin n → A), M x = M y) →
            ¬DPTheory.PrivateDistributionTesting.risk p M true +
                  DPTheory.PrivateDistributionTesting.risk q M false <
                1
```

## 5. Index of Remaining Public Declarations (203)

| Line | Kind | Declaration |
|---:|---|---|
| L110 | `theorem` | `DPTheory.PrivateDistributionTesting.avg_le` |
| L114 | `theorem` | `DPTheory.PrivateDistributionTesting.avg_affine` |
| L121 | `theorem` | `DPTheory.PrivateDistributionTesting.iid_le` |
| L127 | `theorem` | `DPTheory.PrivateDistributionTesting.iid_affine` |
| L135 | `theorem` | `DPTheory.PrivateDistributionTesting.iid_const` |
| L139 | `theorem` | `DPTheory.PrivateDistributionTesting.iid_sub` |
| L145 | `theorem` | `DPTheory.PrivateDistributionTesting.exp_budget` |
| L154 | `theorem` | `DPTheory.PrivateDistributionTesting.cons_adj` |
| L162 | `theorem` | `DPTheory.PrivateDistributionTesting.head_adj` |
| L174 | `theorem` | `DPTheory.PrivateDistributionTesting.Shift.symm` |
| L181 | `theorem` | `DPTheory.PrivateDistributionTesting.one_step` |
| L198 | `theorem` | `DPTheory.PrivateDistributionTesting.iid_private_transfer` |
| L239 | `theorem` | `DPTheory.PrivateDistributionTesting.observe_sub` |
| L308 | `theorem` | `DPTheory.PrivateDistributionTesting.flipAt_apply` |
| L317 | `theorem` | `DPTheory.PrivateDistributionTesting.paninski_law` |
| L330 | `theorem` | `DPTheory.PrivateDistributionTesting.paninski_shift` |
| L447 | `def` | `DPTheory.PrivateDistributionTesting.mass` |
| L449 | `theorem` | `DPTheory.PrivateDistributionTesting.mass_sum` |
| L451 | `theorem` | `DPTheory.PrivateDistributionTesting.mass_mean` |
| L460 | `theorem` | `DPTheory.PrivateDistributionTesting.recip_sum` |
| L471 | `theorem` | `DPTheory.PrivateDistributionTesting.mass_shift_three` |
| L480 | `theorem` | `DPTheory.PrivateDistributionTesting.poisson_cubic` |
| L499 | `theorem` | `DPTheory.PrivateDistributionTesting.poisson_recip_lower` |
| L517 | `theorem` | `DPTheory.PrivateDistributionTesting.poisson_factorial_decoupling` |
| L554 | `theorem` | `DPTheory.PrivateDistributionTesting.ψ_lipschitz` |
| L568 | `theorem` | `DPTheory.PrivateDistributionTesting.ψ_size` |
| L571 | `theorem` | `DPTheory.PrivateDistributionTesting.mlr_partition_nonneg` |
| L589 | `theorem` | `DPTheory.PrivateDistributionTesting.energy_insert` |
| L607 | `theorem` | `DPTheory.PrivateDistributionTesting.adjacent_except` |
| L615 | `theorem` | `DPTheory.PrivateDistributionTesting.energy_sensitivity` |
| L639 | `theorem` | `DPTheory.PrivateDistributionTesting.energyTester_private` |
| L646 | `theorem` | `DPTheory.PrivateDistributionTesting.energyTester_error` |
| L673 | `theorem` | `DPTheory.PrivateDistributionTesting.risk_sum` |
| L685 | `theorem` | `DPTheory.PrivateDistributionTesting.iid_oscillation` |
| L707 | `theorem` | `DPTheory.PrivateDistributionTesting.private_testing_lower` |
| L731 | `theorem` | `DPTheory.PrivateDistributionTesting.coin_law` |
| L736 | `theorem` | `DPTheory.PrivateDistributionTesting.coin_tv` |
| L740 | `theorem` | `DPTheory.PrivateDistributionTesting.coin_shift` |
| L745 | `theorem` | `DPTheory.PrivateDistributionTesting.uniformity_lower` |
| L758 | `theorem` | `DPTheory.PrivateDistributionTesting.append_adj` |
| L768 | `theorem` | `DPTheory.PrivateDistributionTesting.unequal_closeness_lower` |
| L794 | `theorem` | `DPTheory.PrivateDistributionTesting.diagonal_law` |
| L801 | `theorem` | `DPTheory.PrivateDistributionTesting.diagonal_far` |
| L851 | `theorem` | `DPTheory.PrivateDistributionTesting.score_cons` |
| L855 | `theorem` | `DPTheory.PrivateDistributionTesting.centered_moments` |
| L877 | `theorem` | `DPTheory.PrivateDistributionTesting.score_mse` |
| L893 | `theorem` | `DPTheory.PrivateDistributionTesting.score_sensitivity` |
| L923 | `theorem` | `DPTheory.PrivateDistributionTesting.meanPMF_real` |
| L942 | `theorem` | `DPTheory.PrivateDistributionTesting.meanTest_private` |
| L961 | `theorem` | `DPTheory.PrivateDistributionTesting.quadratic_envelope` |
| L987 | `theorem` | `DPTheory.PrivateDistributionTesting.meanTest_error` |
| L1004 | `theorem` | `DPTheory.PrivateDistributionTesting.uniformity_upper` |
| L1037 | `theorem` | `DPTheory.PrivateDistributionTesting.independentPair_law` |
| L1044 | `theorem` | `DPTheory.PrivateDistributionTesting.contrast_mean` |
| L1081 | `def` | `DPTheory.PrivateDistributionTesting.covarianceScore` |
| L1084 | `def` | `DPTheory.PrivateDistributionTesting.det` |
| L1086 | `theorem` | `DPTheory.PrivateDistributionTesting.covariance_mean` |
| L1091 | `theorem` | `DPTheory.PrivateDistributionTesting.far_det` |
| L1139 | `theorem` | `DPTheory.PrivateDistributionTesting.iid_avg` |
| L1151 | `theorem` | `DPTheory.PrivateDistributionTesting.iid_zip` |
| L1192 | `theorem` | `DPTheory.PrivateDistributionTesting.zipBlocks_adj` |
| L1204 | `theorem` | `DPTheory.PrivateDistributionTesting.pairRisk_zip` |
| L1213 | `theorem` | `DPTheory.PrivateDistributionTesting.unequal_closeness_upper` |
| L1231 | `theorem` | `DPTheory.PrivateDistributionTesting.iid_sum` |
| L1249 | `theorem` | `DPTheory.PrivateDistributionTesting.reports_private` |
| L1275 | `theorem` | `DPTheory.PrivateDistributionTesting.reports_map_private` |
| L1281 | `theorem` | `DPTheory.PrivateDistributionTesting.panView_private` |
| L1285 | `theorem` | `DPTheory.PrivateDistributionTesting.robust_shuffle_private` |
| L1289 | `theorem` | `DPTheory.PrivateDistributionTesting.pan_final` |
| L1294 | `theorem` | `DPTheory.PrivateDistributionTesting.shuffle_final` |
| L1309 | `def` | `DPTheory.PrivateDistributionTesting.channel` |
| L1312 | `theorem` | `DPTheory.PrivateDistributionTesting.local_risk` |
| L1340 | `theorem` | `DPTheory.PrivateDistributionTesting.channel_stats` |
| L1359 | `theorem` | `DPTheory.PrivateDistributionTesting.local_error` |
| L1434 | `theorem` | `DPTheory.PrivateDistributionTesting.likelihood_moment` |
| L1446 | `theorem` | `DPTheory.PrivateDistributionTesting.likelihood_change` |
| L1457 | `theorem` | `DPTheory.PrivateDistributionTesting.statistical_gap` |
| L1473 | `theorem` | `DPTheory.PrivateDistributionTesting.sample_necessity` |
| L1487 | `theorem` | `DPTheory.PrivateDistributionTesting.uniformity_statistical_lower` |
| L1500 | `theorem` | `DPTheory.PrivateDistributionTesting.unequal_statistical_lower` |
| L1646 | `theorem` | `DPTheory.PrivateDistributionTesting.rowReports_private` |
| L1678 | `theorem` | `DPTheory.PrivateDistributionTesting.close_final` |
| L1683 | `theorem` | `DPTheory.PrivateDistributionTesting.closeView_private` |
| L1691 | `theorem` | `DPTheory.PrivateDistributionTesting.row_probability` |
| L1707 | `theorem` | `DPTheory.PrivateDistributionTesting.row_risk` |
| L1736 | `theorem` | `DPTheory.PrivateDistributionTesting.row_error` |
| L1828 | `def` | `DPTheory.PrivateDistributionTesting.cut` |
| L1830 | `theorem` | `DPTheory.PrivateDistributionTesting.cut_sum` |
| L1835 | `theorem` | `DPTheory.PrivateDistributionTesting.cut_distance` |
| L1848 | `def` | `DPTheory.PrivateDistributionTesting.tailProb` |
| L1851 | `theorem` | `DPTheory.PrivateDistributionTesting.avg_sum` |
| L1856 | `theorem` | `DPTheory.PrivateDistributionTesting.pairDistance_sum` |
| L1874 | `theorem` | `DPTheory.PrivateDistributionTesting.finite_energy_identity` |
| L1883 | `theorem` | `DPTheory.PrivateDistributionTesting.paninski_tv` |
| L1898 | `theorem` | `DPTheory.PrivateDistributionTesting.intrusion_step` |
| L1909 | `theorem` | `DPTheory.PrivateDistributionTesting.intrusion_full` |
| L1913 | `theorem` | `DPTheory.PrivateDistributionTesting.rowState_step_first` |
| L1919 | `theorem` | `DPTheory.PrivateDistributionTesting.rowState_step_second` |
| L1926 | `theorem` | `DPTheory.PrivateDistributionTesting.rowState_final` |
| L1937 | `theorem` | `DPTheory.PrivateDistributionTesting.closeShuffle_private` |
| L1947 | `theorem` | `DPTheory.PrivateDistributionTesting.score_count` |
| L1955 | `theorem` | `DPTheory.PrivateDistributionTesting.closeShuffle_final` |
| L1972 | `theorem` | `DPTheory.PrivateDistributionTesting.iid_likelihood_bound` |
| L1997 | `theorem` | `DPTheory.PrivateDistributionTesting.singleton_tv` |
| L2007 | `def` | `DPTheory.PrivateDistributionTesting.corr` |
| L2009 | `theorem` | `DPTheory.PrivateDistributionTesting.corr_law` |
| L2014 | `theorem` | `DPTheory.PrivateDistributionTesting.corr_far` |
| L2034 | `theorem` | `DPTheory.PrivateDistributionTesting.independence_statistical_lower` |
| L2102 | `theorem` | `DPTheory.PrivateDistributionTesting.tensor_law` |
| L2107 | `def` | `DPTheory.PrivateDistributionTesting.pushLaw` |
| L2111 | `theorem` | `DPTheory.PrivateDistributionTesting.push_avg` |
| L2119 | `theorem` | `DPTheory.PrivateDistributionTesting.push_law` |
| L2124 | `theorem` | `DPTheory.PrivateDistributionTesting.push_iid` |
| L2135 | `theorem` | `DPTheory.PrivateDistributionTesting.push_tv` |
| L2150 | `theorem` | `DPTheory.PrivateDistributionTesting.push_tensor` |
| L2159 | `theorem` | `DPTheory.PrivateDistributionTesting.push_ext` |
| L2164 | `theorem` | `DPTheory.PrivateDistributionTesting.push_cancel` |
| L2171 | `theorem` | `DPTheory.PrivateDistributionTesting.recode_private` |
| L2189 | `def` | `DPTheory.PrivateDistributionTesting.bitCode` |
| L2192 | `def` | `DPTheory.PrivateDistributionTesting.bitRead` |
| L2194 | `theorem` | `DPTheory.PrivateDistributionTesting.bit_inverse` |
| L2197 | `theorem` | `DPTheory.PrivateDistributionTesting.finite_closeness_lower` |
| L2222 | `theorem` | `DPTheory.PrivateDistributionTesting.finite_independence_lower` |
| L2251 | `theorem` | `DPTheory.PrivateDistributionTesting.iid_variance` |
| L2298 | `theorem` | `DPTheory.PrivateDistributionTesting.gap_avg` |
| L2303 | `theorem` | `DPTheory.PrivateDistributionTesting.gap_mass` |
| L2310 | `theorem` | `DPTheory.PrivateDistributionTesting.distance_sensitivity` |
| L2330 | `theorem` | `DPTheory.PrivateDistributionTesting.distance_mse` |
| L2375 | `theorem` | `DPTheory.PrivateDistributionTesting.distancePMF_real` |
| L2383 | `theorem` | `DPTheory.PrivateDistributionTesting.distanceTest_private` |
| L2402 | `theorem` | `DPTheory.PrivateDistributionTesting.distanceTest_error` |
| L2432 | `theorem` | `DPTheory.PrivateDistributionTesting.tensor_left` |
| L2440 | `theorem` | `DPTheory.PrivateDistributionTesting.tensor_right` |
| L2448 | `theorem` | `DPTheory.PrivateDistributionTesting.iid_append` |
| L2457 | `theorem` | `DPTheory.PrivateDistributionTesting.finite_closeness_upper` |
| L2479 | `theorem` | `DPTheory.PrivateDistributionTesting.finite_independence_upper` |
| L2523 | `theorem` | `DPTheory.PrivateDistributionTesting.localRows_private` |
| L2544 | `theorem` | `DPTheory.PrivateDistributionTesting.localRows_map` |
| L2551 | `def` | `DPTheory.PrivateDistributionTesting.rowMix` |
| L2561 | `theorem` | `DPTheory.PrivateDistributionTesting.sanitized_risk` |
| L2589 | `def` | `DPTheory.PrivateDistributionTesting.rrWeight` |
| L2591 | `theorem` | `DPTheory.PrivateDistributionTesting.rrWeight_law` |
| L2600 | `theorem` | `DPTheory.PrivateDistributionTesting.rr_marginal` |
| L2615 | `theorem` | `DPTheory.PrivateDistributionTesting.rowMix_stats` |
| L2646 | `theorem` | `DPTheory.PrivateDistributionTesting.sanitized_error` |
| L2681 | `theorem` | `DPTheory.PrivateDistributionTesting.attenuation_pos` |
| L2686 | `theorem` | `DPTheory.PrivateDistributionTesting.sanitized_tv` |
| L2697 | `theorem` | `DPTheory.PrivateDistributionTesting.sanitized_uniform_tv` |
| L2721 | `theorem` | `DPTheory.PrivateDistributionTesting.counts_final` |
| L2732 | `theorem` | `DPTheory.PrivateDistributionTesting.finiteView_private` |
| L2737 | `theorem` | `DPTheory.PrivateDistributionTesting.finiteView_final` |
| L2746 | `theorem` | `DPTheory.PrivateDistributionTesting.finiteShuffle_private` |
| L2752 | `theorem` | `DPTheory.PrivateDistributionTesting.finite_pan_closeness_upper` |
| L2836 | `theorem` | `DPTheory.PrivateDistributionTesting.mask_adj` |
| L2847 | `theorem` | `DPTheory.PrivateDistributionTesting.shuffle_cut_private` |
| L2885 | `theorem` | `DPTheory.PrivateDistributionTesting.shuffle_capacity` |
| L2911 | `theorem` | `DPTheory.PrivateDistributionTesting.baseline_law` |
| L2916 | `theorem` | `DPTheory.PrivateDistributionTesting.paninski_expansion` |
| L2996 | `theorem` | `DPTheory.PrivateDistributionTesting.rejection_oscillation` |
| L3014 | `theorem` | `DPTheory.PrivateDistributionTesting.iid_sum_family` |
| L3020 | `theorem` | `DPTheory.PrivateDistributionTesting.mixture_second_lower` |
| L3065 | `def` | `DPTheory.PrivateDistributionTesting.signMatch` |
| L3067 | `theorem` | `DPTheory.PrivateDistributionTesting.sign_mgf` |
| L3079 | `def` | `DPTheory.PrivateDistributionTesting.ratio` |
| L3082 | `theorem` | `DPTheory.PrivateDistributionTesting.ratio_cross` |
| L3100 | `theorem` | `DPTheory.PrivateDistributionTesting.paninski_sampling` |
| L3145 | `theorem` | `DPTheory.PrivateDistributionTesting.iid_probability` |
| L3195 | `theorem` | `DPTheory.PrivateDistributionTesting.finite_uniformity_dimension_lower` |
| L3210 | `theorem` | `DPTheory.PrivateDistributionTesting.flat_law` |
| L3215 | `theorem` | `DPTheory.PrivateDistributionTesting.iid_swap` |
| L3222 | `theorem` | `DPTheory.PrivateDistributionTesting.finite_closeness_dimension_lower` |
| L3258 | `theorem` | `DPTheory.PrivateDistributionTesting.finite_summary_lower` |
| L3273 | `def` | `DPTheory.PrivateDistributionTesting.blend` |
| L3276 | `theorem` | `DPTheory.PrivateDistributionTesting.blend_law` |
| L3283 | `theorem` | `DPTheory.PrivateDistributionTesting.blend_tv` |
| L3296 | `theorem` | `DPTheory.PrivateDistributionTesting.uncap_expectation` |
| L3327 | `theorem` | `DPTheory.PrivateDistributionTesting.masked_nonneg` |
| L3339 | `theorem` | `DPTheory.PrivateDistributionTesting.shuffle_capped_error` |
| L3383 | `theorem` | `DPTheory.PrivateDistributionTesting.private_regime_size` |
| L3390 | `theorem` | `DPTheory.PrivateDistributionTesting.closeness_private_regime` |
| L3404 | `theorem` | `DPTheory.PrivateDistributionTesting.independence_private_regime` |
| L3420 | `theorem` | `DPTheory.PrivateDistributionTesting.shuffle_reduction_utility` |
| L3453 | `theorem` | `DPTheory.PrivateDistributionTesting.finiteShuffle_final` |
| L3472 | `abbrev` | `DPTheory.PrivateDistributionTesting.Side` |
| L3473 | `abbrev` | `DPTheory.PrivateDistributionTesting.Board` |
| L3475 | `def` | `DPTheory.PrivateDistributionTesting.squareCode` |
| L3488 | `def` | `DPTheory.PrivateDistributionTesting.boardLaw` |
| L3491 | `theorem` | `DPTheory.PrivateDistributionTesting.board_apply` |
| L3498 | `def` | `DPTheory.PrivateDistributionTesting.sideFlat` |
| L3500 | `theorem` | `DPTheory.PrivateDistributionTesting.sideFlat_law` |
| L3505 | `theorem` | `DPTheory.PrivateDistributionTesting.board_null` |
| L3514 | `theorem` | `DPTheory.PrivateDistributionTesting.board_marginals` |
| L3543 | `theorem` | `DPTheory.PrivateDistributionTesting.tv_tri` |
| L3549 | `theorem` | `DPTheory.PrivateDistributionTesting.tensor_tv` |
| L3559 | `theorem` | `DPTheory.PrivateDistributionTesting.board_far` |
| L3593 | `theorem` | `DPTheory.PrivateDistributionTesting.iid_tensor` |
| L3605 | `theorem` | `DPTheory.PrivateDistributionTesting.board_lower` |
| L3651 | `theorem` | `DPTheory.PrivateDistributionTesting.side_embedding` |
| L3658 | `theorem` | `DPTheory.PrivateDistributionTesting.finite_independence_dimension_lower` |
| L3693 | `theorem` | `DPTheory.PrivateDistributionTesting.probability_trivial_budget` |
| L3700 | `theorem` | `DPTheory.PrivateDistributionTesting.finite_closeness_sampling_lower` |
| L3706 | `theorem` | `DPTheory.PrivateDistributionTesting.finite_independence_sampling_lower` |
| L3718 | `theorem` | `DPTheory.PrivateDistributionTesting.posterior_young` |
