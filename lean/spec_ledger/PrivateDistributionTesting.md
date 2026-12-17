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
| Headline Transitive Local Defs Included | 95 / 95 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 6 |
| Negative-Control / Anti-Gaming Theorems | 5 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (95)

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

### `DPTheory.PrivateDistributionTesting.mass` (`def`, L447)

```lean
def DPTheory.PrivateDistributionTesting.mass :
NNReal → ℕ → ℝ
:=
fun r i => Real.exp (-↑r) * ↑r ^ i / ↑i.factorial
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

### `DPTheory.PrivateDistributionTesting.covarianceScore` (`def`, L1081)

```lean
def DPTheory.PrivateDistributionTesting.covarianceScore :
DPTheory.PrivateDistributionTesting.Cell × DPTheory.PrivateDistributionTesting.Cell → ℝ
:=
fun x => (if (x.1.1 && x.1.2) = true then 1 else 0) - if (x.1.1 && x.2.2) = true then 1 else 0
```

### `DPTheory.PrivateDistributionTesting.det` (`def`, L1084)

```lean
def DPTheory.PrivateDistributionTesting.det :
(DPTheory.PrivateDistributionTesting.Cell → ℝ) → ℝ
:=
fun p => p (true, true) * p (false, false) - p (true, false) * p (false, true)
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

### `DPTheory.PrivateDistributionTesting.channel` (`def`, L1309)

```lean
def DPTheory.PrivateDistributionTesting.channel :
ℝ → (Bool → ℝ) → Bool → ℝ
:=
fun ε p b => ∑ a, p a * ((DPTheory.rrBoolPMF ε a) b).toReal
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

### `DPTheory.PrivateDistributionTesting.cut` (`def`, L1828)

```lean
def DPTheory.PrivateDistributionTesting.cut :
ℕ → ℕ → ℝ
:=
fun t x => if t < x then 1 else 0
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

### `DPTheory.PrivateDistributionTesting.tailProb` (`def`, L1848)

```lean
def DPTheory.PrivateDistributionTesting.tailProb :
{n : ℕ} → (Fin (n + 1) → ℝ) → ℕ → ℝ
:=
fun {n} p t =>
  DPTheory.PrivateDistributionTesting.avg p fun x => DPTheory.PrivateDistributionTesting.cut t ↑x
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

### `DPTheory.PrivateDistributionTesting.corr` (`def`, L2007)

```lean
def DPTheory.PrivateDistributionTesting.corr :
ℝ → DPTheory.PrivateDistributionTesting.Cell → ℝ
:=
fun α x => if x.1 = x.2 then 1 / 4 + α else 1 / 4 - α
```

### `DPTheory.PrivateDistributionTesting.tensor` (`def`, L2099)

```lean
def DPTheory.PrivateDistributionTesting.tensor :
{A : Type u_1} → {B : Type u_2} → (A → ℝ) → (B → ℝ) → A × B → ℝ
:=
fun {A} {B} p q x => p x.1 * q x.2
```

### `DPTheory.PrivateDistributionTesting.pushLaw` (`def`, L2107)

```lean
def DPTheory.PrivateDistributionTesting.pushLaw :
{A : Type u_1} → [Fintype A] → {B : Type u_2} → [DecidableEq B] → (A → B) → (A → ℝ) → B → ℝ
:=
fun {A} [Fintype A] {B} [DecidableEq B] u p b => ∑ a, if u a = b then p a else 0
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

### `DPTheory.PrivateDistributionTesting.bitCode` (`def`, L2189)

```lean
def DPTheory.PrivateDistributionTesting.bitCode :
{k : ℕ} → 2 ≤ k → Bool → Fin k
:=
fun {k} hk b => if b = true then ⟨1, hk⟩ else ⟨0, ⋯⟩
```

### `DPTheory.PrivateDistributionTesting.bitRead` (`def`, L2192)

```lean
def DPTheory.PrivateDistributionTesting.bitRead :
{k : ℕ} → Fin k → Bool
:=
fun {k} i => decide (↑i = 1)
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

### `DPTheory.PrivateDistributionTesting.rowMix` (`def`, L2551)

```lean
def DPTheory.PrivateDistributionTesting.rowMix :
{A : Type u_1} →
  [Fintype A] →
    {k : ℕ} →
      [NeZero k] →
        (A → ℝ) →
          (A → Fin k) → (A → Fin k) → ℝ → ℝ → DPTheory.PrivateDistributionTesting.ReportsPair k → ℝ
:=
fun {A} [Fintype A] {k} [NeZero k] p u v e d y =>
  ∑ a, p a * (DPTheory.PrivateDistributionTesting.localRow u v e d a).real {y}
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

### `DPTheory.PrivateDistributionTesting.rrWeight` (`def`, L2589)

```lean
def DPTheory.PrivateDistributionTesting.rrWeight :
{k : ℕ} → [NeZero k] → ℝ → Fin k → Fin k → ℝ
:=
fun {k} [NeZero k] e a i => ((DPTheory.rrFinPMF e a) i).toReal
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

### `DPTheory.PrivateDistributionTesting.signMatch` (`def`, L3065)

```lean
def DPTheory.PrivateDistributionTesting.signMatch :
Bool → Bool → ℝ
:=
fun u v => if u = v then 1 else -1
```

### `DPTheory.PrivateDistributionTesting.ratio` (`def`, L3079)

```lean
def DPTheory.PrivateDistributionTesting.ratio :
{m : ℕ} →
  (t : ℕ) →
    ℝ →
      DPTheory.PrivateDistributionTesting.Signs m →
        DPTheory.PrivateDistributionTesting.Alphabet m t → ℝ
:=
fun {m} t α z a => (2 * ↑m + ↑t) * DPTheory.PrivateDistributionTesting.paninski t α z a
```

### `DPTheory.PrivateDistributionTesting.blend` (`def`, L3273)

```lean
def DPTheory.PrivateDistributionTesting.blend :
{A : Type u_1} → ℝ → (A → ℝ) → (A → ℝ) → A → ℝ
:=
fun {A} θ p q a => θ * p a + (1 - θ) * q a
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

### `DPTheory.PrivateDistributionTesting.Side` (`abbrev`, L3472)

```lean
abbrev DPTheory.PrivateDistributionTesting.Side :
ℕ → Type
:=
fun a => Fin a × Bool
```

### `DPTheory.PrivateDistributionTesting.Board` (`abbrev`, L3473)

```lean
abbrev DPTheory.PrivateDistributionTesting.Board :
ℕ → ℕ → Type
:=
fun a b => DPTheory.PrivateDistributionTesting.Side a × DPTheory.PrivateDistributionTesting.Side b
```

### `DPTheory.PrivateDistributionTesting.squareCode` (`def`, L3475)

```lean
def DPTheory.PrivateDistributionTesting.squareCode :
{a b m : ℕ} →
  Fin a × Fin b ≃ Fin m →
    DPTheory.PrivateDistributionTesting.Board a b ≃
      DPTheory.PrivateDistributionTesting.Alphabet m 0 × Bool
:=
fun {a b m} e =>
  { toFun := fun x => (Sum.inl (e (x.1.1, x.2.1), x.1.2 ^^ x.2.2), x.1.2),
    invFun := fun x =>
      match x with
      | (Sum.inl (i, s), r) => (((e.symm i).1, r), (e.symm i).2, r ^^ s)
      | (Sum.inr i, snd) => i.elim0,
    left_inv := ⋯, right_inv := ⋯ }
```

### `DPTheory.PrivateDistributionTesting.boardLaw` (`def`, L3488)

```lean
def DPTheory.PrivateDistributionTesting.boardLaw :
{a b m : ℕ} →
  Fin a × Fin b ≃ Fin m →
    (DPTheory.PrivateDistributionTesting.Alphabet m 0 → ℝ) →
      DPTheory.PrivateDistributionTesting.Board a b → ℝ
:=
fun {a b m} e p =>
  DPTheory.PrivateDistributionTesting.pushLaw
    (⇑(DPTheory.PrivateDistributionTesting.squareCode e).symm)
    (DPTheory.PrivateDistributionTesting.tensor p
      (DPTheory.PrivateDistributionTesting.coin (1 / 2)))
```

### `DPTheory.PrivateDistributionTesting.sideFlat` (`def`, L3498)

```lean
def DPTheory.PrivateDistributionTesting.sideFlat :
(a : ℕ) → DPTheory.PrivateDistributionTesting.Side a → ℝ
:=
fun a x => 1 / (2 * ↑a)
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

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (203)

### `DPTheory.PrivateDistributionTesting.avg_le` (`theorem`, L110)

```lean
theorem DPTheory.PrivateDistributionTesting.avg_le :
∀ {A : Type u_1} [inst : Fintype A] {p f g : A → ℝ},
  DPTheory.PrivateDistributionTesting.Law p →
    (∀ (a : A), f a ≤ g a) →
      DPTheory.PrivateDistributionTesting.avg p f ≤ DPTheory.PrivateDistributionTesting.avg p g
```

### `DPTheory.PrivateDistributionTesting.avg_affine` (`theorem`, L114)

```lean
theorem DPTheory.PrivateDistributionTesting.avg_affine :
∀ {A : Type u_1} [inst : Fintype A] {p : A → ℝ},
  DPTheory.PrivateDistributionTesting.Law p →
    ∀ (f : A → ℝ) (c d : ℝ),
      (DPTheory.PrivateDistributionTesting.avg p fun a => c * f a + d) =
        c * DPTheory.PrivateDistributionTesting.avg p f + d
```

### `DPTheory.PrivateDistributionTesting.iid_le` (`theorem`, L121)

```lean
theorem DPTheory.PrivateDistributionTesting.iid_le :
∀ {A : Type u_1} [inst : Fintype A] {n : ℕ} {p : A → ℝ},
  DPTheory.PrivateDistributionTesting.Law p →
    ∀ {f g : (Fin n → A) → ℝ},
      (∀ (x : Fin n → A), f x ≤ g x) →
        DPTheory.PrivateDistributionTesting.iid p n f ≤
          DPTheory.PrivateDistributionTesting.iid p n g
```

### `DPTheory.PrivateDistributionTesting.iid_affine` (`theorem`, L127)

```lean
theorem DPTheory.PrivateDistributionTesting.iid_affine :
∀ {A : Type u_1} [inst : Fintype A] {n : ℕ} {p : A → ℝ},
  DPTheory.PrivateDistributionTesting.Law p →
    ∀ (f : (Fin n → A) → ℝ) (c d : ℝ),
      (DPTheory.PrivateDistributionTesting.iid p n fun x => c * f x + d) =
        c * DPTheory.PrivateDistributionTesting.iid p n f + d
```

### `DPTheory.PrivateDistributionTesting.iid_const` (`theorem`, L135)

```lean
theorem DPTheory.PrivateDistributionTesting.iid_const :
∀ {A : Type u_1} [inst : Fintype A] {n : ℕ} {p : A → ℝ},
  DPTheory.PrivateDistributionTesting.Law p →
    ∀ (c : ℝ), (DPTheory.PrivateDistributionTesting.iid p n fun x => c) = c
```

### `DPTheory.PrivateDistributionTesting.iid_sub` (`theorem`, L139)

```lean
theorem DPTheory.PrivateDistributionTesting.iid_sub :
∀ {A : Type u_1} [inst : Fintype A] {n : ℕ} (p : A → ℝ) (f g : (Fin n → A) → ℝ),
  (DPTheory.PrivateDistributionTesting.iid p n fun x => f x - g x) =
    DPTheory.PrivateDistributionTesting.iid p n f - DPTheory.PrivateDistributionTesting.iid p n g
```

### `DPTheory.PrivateDistributionTesting.exp_budget` (`theorem`, L145)

```lean
theorem DPTheory.PrivateDistributionTesting.exp_budget :
∀ {ε : ℝ}, 0 ≤ ε → ε ≤ 1 → Real.exp ε - 1 ≤ 2 * ε
```

### `DPTheory.PrivateDistributionTesting.cons_adj` (`theorem`, L154)

```lean
theorem DPTheory.PrivateDistributionTesting.cons_adj :
∀ {A : Type u_1} {n : ℕ} [inst : DecidableEq A] (a : A) {x y : Fin n → A},
  DPTheory.HammingAdj x y → DPTheory.HammingAdj (Fin.cons a x) (Fin.cons a y)
```

### `DPTheory.PrivateDistributionTesting.head_adj` (`theorem`, L162)

```lean
theorem DPTheory.PrivateDistributionTesting.head_adj :
∀ {A : Type u_1} {n : ℕ} [inst : DecidableEq A] (a b : A) (x : Fin n → A),
  DPTheory.HammingAdj (Fin.cons a x) (Fin.cons b x)
```

### `DPTheory.PrivateDistributionTesting.Shift.symm` (`theorem`, L174)

```lean
theorem DPTheory.PrivateDistributionTesting.Shift.symm :
∀ {A : Type u_1} [inst : Fintype A] {p q : A → ℝ} {d : ℝ},
  DPTheory.PrivateDistributionTesting.Shift p q d → DPTheory.PrivateDistributionTesting.Shift q p d
```

### `DPTheory.PrivateDistributionTesting.one_step` (`theorem`, L181)

```lean
theorem DPTheory.PrivateDistributionTesting.one_step :
∀ {A : Type u_1} [inst : Fintype A] {p q f : A → ℝ} {d ε δ : ℝ},
  DPTheory.PrivateDistributionTesting.Law q →
    DPTheory.PrivateDistributionTesting.Shift p q d →
      0 ≤ d →
        0 ≤ ε →
          ε ≤ 1 →
            0 ≤ δ →
              (∀ (a : A), 0 ≤ f a) →
                (∀ (a b : A), f a ≤ Real.exp ε * f b + δ) →
                  DPTheory.PrivateDistributionTesting.avg p f ≤
                    (1 + 6 * d * ε) * DPTheory.PrivateDistributionTesting.avg q f + 3 * d * δ
```

### `DPTheory.PrivateDistributionTesting.iid_private_transfer` (`theorem`, L198)

```lean
theorem DPTheory.PrivateDistributionTesting.iid_private_transfer :
∀ {A : Type u_1} [inst : Fintype A] {n : ℕ} [inst_1 : DecidableEq A] {p q : A → ℝ} {d ε δ : ℝ},
  DPTheory.PrivateDistributionTesting.Law p →
    DPTheory.PrivateDistributionTesting.Law q →
      DPTheory.PrivateDistributionTesting.Shift p q d →
        0 ≤ d →
          0 ≤ ε →
            ε ≤ 1 →
              0 ≤ δ →
                20 * ↑n * d * ε ≤ 1 →
                  ∀ {f : (Fin n → A) → ℝ},
                    (∀ (x : Fin n → A), 0 ≤ f x) →
                      (∀ (x y : Fin n → A), DPTheory.HammingAdj x y → f x ≤ Real.exp ε * f y + δ) →
                        DPTheory.PrivateDistributionTesting.iid p n f ≤
                          (1 + 12 * ↑n * d * ε) * DPTheory.PrivateDistributionTesting.iid q n f +
                            6 * ↑n * d * δ
```

### `DPTheory.PrivateDistributionTesting.observe_sub` (`theorem`, L239)

```lean
theorem DPTheory.PrivateDistributionTesting.observe_sub :
∀ {A : Type u_1} [inst : Fintype A] {n : ℕ} {S : Type u_2} [inst_1 : MeasurableSpace S]
  {M : (Fin n → A) → MeasureTheory.Measure S} {p : A → ℝ},
  (∀ (x : Fin n → A), MeasureTheory.IsProbabilityMeasure (M x)) →
    ∀ {u v : S → ℝ},
      Measurable u →
        Measurable v →
          (∀ (s : S), |u s| ≤ 1) →
            (∀ (s : S), |v s| ≤ 1) →
              (DPTheory.PrivateDistributionTesting.observe p M fun s => u s - v s) =
                DPTheory.PrivateDistributionTesting.observe p M u -
                  DPTheory.PrivateDistributionTesting.observe p M v
```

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

### `DPTheory.PrivateDistributionTesting.flipAt_apply` (`theorem`, L308)

```lean
theorem DPTheory.PrivateDistributionTesting.flipAt_apply :
∀ {m : ℕ} (j : Fin m) (z : DPTheory.PrivateDistributionTesting.Signs m) (i : Fin m),
  (DPTheory.PrivateDistributionTesting.flipAt j) z i = if i = j then !z j else z i
```

### `DPTheory.PrivateDistributionTesting.paninski_law` (`theorem`, L317)

```lean
theorem DPTheory.PrivateDistributionTesting.paninski_law :
∀ {m t : ℕ},
  0 < m →
    ∀ {α : ℝ},
      0 ≤ α →
        α / ↑m ≤ 1 / (2 * ↑m + ↑t) →
          ∀ (z : DPTheory.PrivateDistributionTesting.Signs m),
            DPTheory.PrivateDistributionTesting.Law
              (DPTheory.PrivateDistributionTesting.paninski t α z)
```

### `DPTheory.PrivateDistributionTesting.paninski_shift` (`theorem`, L330)

```lean
theorem DPTheory.PrivateDistributionTesting.paninski_shift :
∀ {m : ℕ} (t : ℕ) {α : ℝ},
  0 ≤ α →
    ∀ (j : Fin m) (z : DPTheory.PrivateDistributionTesting.Signs m),
      DPTheory.PrivateDistributionTesting.Shift (DPTheory.PrivateDistributionTesting.paninski t α z)
        (DPTheory.PrivateDistributionTesting.paninski t α
          ((DPTheory.PrivateDistributionTesting.flipAt j) z))
        (2 * α / ↑m)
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

### `DPTheory.PrivateDistributionTesting.mass_sum` (`theorem`, L449)

```lean
theorem DPTheory.PrivateDistributionTesting.mass_sum :
∀ (r : NNReal), HasSum (DPTheory.PrivateDistributionTesting.mass r) 1
```

### `DPTheory.PrivateDistributionTesting.mass_mean` (`theorem`, L451)

```lean
theorem DPTheory.PrivateDistributionTesting.mass_mean :
∀ (r : NNReal), HasSum (fun i => DPTheory.PrivateDistributionTesting.mass r i * ↑i) ↑r
```

### `DPTheory.PrivateDistributionTesting.recip_sum` (`theorem`, L460)

```lean
theorem DPTheory.PrivateDistributionTesting.recip_sum :
∀ (r : NNReal) {v γ : ℝ},
  1 ≤ v →
    0 < γ →
      ∀ (k : ℕ),
        HasSum (fun i => DPTheory.PrivateDistributionTesting.mass r i * (1 / (v + γ * ↑i) ^ k))
          (∫ (i : ℕ), 1 / (v + γ * ↑i) ^ k ∂ProbabilityTheory.poissonMeasure r)
```

### `DPTheory.PrivateDistributionTesting.mass_shift_three` (`theorem`, L471)

```lean
theorem DPTheory.PrivateDistributionTesting.mass_shift_three :
∀ (r : NNReal) (i : ℕ),
  ↑r ^ 3 * DPTheory.PrivateDistributionTesting.mass r i =
    DPTheory.PrivateDistributionTesting.mass r (i + 3) * (↑i + 1) * (↑i + 2) * (↑i + 3)
```

### `DPTheory.PrivateDistributionTesting.poisson_cubic` (`theorem`, L480)

```lean
theorem DPTheory.PrivateDistributionTesting.poisson_cubic :
∀ (r : NNReal) {v γ : ℝ},
  1 ≤ v →
    0 < γ →
      γ ≤ 1 → (γ * ↑r) ^ 3 * ∫ (i : ℕ), 1 / (v + γ * ↑i) ^ 3 ∂ProbabilityTheory.poissonMeasure r ≤ 6
```

### `DPTheory.PrivateDistributionTesting.poisson_recip_lower` (`theorem`, L499)

```lean
theorem DPTheory.PrivateDistributionTesting.poisson_recip_lower :
∀ (r : NNReal) {v γ : ℝ},
  1 ≤ v → 0 < γ → 1 / (v + γ * ↑r) ≤ ∫ (i : ℕ), 1 / (v + γ * ↑i) ∂ProbabilityTheory.poissonMeasure r
```

### `DPTheory.PrivateDistributionTesting.poisson_factorial_decoupling` (`theorem`, L517)

```lean
theorem DPTheory.PrivateDistributionTesting.poisson_factorial_decoupling :
∀ (r : NNReal) {v γ : ℝ},
  1 ≤ v →
    0 < γ →
      γ ≤ 1 →
        γ * ↑r * ∫ (i : ℕ), 1 / (v + γ * ↑i) ^ 3 ∂ProbabilityTheory.poissonMeasure r ≤
            12 / (v + γ * ↑r) ∧
          12 / (v + γ * ↑r) ≤ 12 * ∫ (i : ℕ), 1 / (v + γ * ↑i) ∂ProbabilityTheory.poissonMeasure r
```

### `DPTheory.PrivateDistributionTesting.ψ_lipschitz` (`theorem`, L554)

```lean
theorem DPTheory.PrivateDistributionTesting.ψ_lipschitz :
∀ (x y u v a b c d : ℤ),
  |DPTheory.PrivateDistributionTesting.ψ x y u v - DPTheory.PrivateDistributionTesting.ψ a b c d| ≤
    2 * (|x - a| + |y - b| + |u - c| + |v - d|)
```

### `DPTheory.PrivateDistributionTesting.ψ_size` (`theorem`, L568)

```lean
theorem DPTheory.PrivateDistributionTesting.ψ_size :
∀ (x y u v : ℤ), |DPTheory.PrivateDistributionTesting.ψ x y u v| ≤ 2 * (|x| + |y| + |u| + |v|)
```

### `DPTheory.PrivateDistributionTesting.mlr_partition_nonneg` (`theorem`, L571)

```lean
theorem DPTheory.PrivateDistributionTesting.mlr_partition_nonneg :
∀ (p q : ℤ → ℝ),
  (∀ (a b : ℤ), a ≤ b → p b * q a ≤ q b * p a) →
    ∀ {a b c d : ℤ},
      a ≤ b →
        b ≤ c →
          c ≤ d →
            0 ≤
              4 * (p a * p b * q c * q d + q a * q b * p c * p d) -
                2 * (p a * q b + q a * p b) * (p c * q d + q c * p d)
```

### `DPTheory.PrivateDistributionTesting.energy_insert` (`theorem`, L589)

```lean
theorem DPTheory.PrivateDistributionTesting.energy_insert :
∀ {A : Type u_1} [inst : Fintype A] {n : ℕ} [inst_1 : DecidableEq A] (tag : Fin n → Fin 4)
  (x : Fin n → A) (s : Finset (Fin n)),
  ∀ i ∉ s,
    |DPTheory.PrivateDistributionTesting.energyOn tag x (insert i s) -
          DPTheory.PrivateDistributionTesting.energyOn tag x s| ≤
      2
```

### `DPTheory.PrivateDistributionTesting.adjacent_except` (`theorem`, L607)

```lean
theorem DPTheory.PrivateDistributionTesting.adjacent_except :
∀ {A : Type u_1} {n : ℕ} [inst : DecidableEq A] {x y : Fin n → A},
  DPTheory.HammingAdj x y → x ≠ y → ∃ i, ∀ (j : Fin n), j ≠ i → x j = y j
```

### `DPTheory.PrivateDistributionTesting.energy_sensitivity` (`theorem`, L615)

```lean
theorem DPTheory.PrivateDistributionTesting.energy_sensitivity :
∀ {A : Type u_1} [inst : Fintype A] {n : ℕ} [inst_1 : DecidableEq A] (tag : Fin n → Fin 4)
  (x y : Fin n → A),
  DPTheory.HammingAdj x y →
    |DPTheory.PrivateDistributionTesting.energyOn tag x Finset.univ -
          DPTheory.PrivateDistributionTesting.energyOn tag y Finset.univ| ≤
      4
```

### `DPTheory.PrivateDistributionTesting.energyTester_private` (`theorem`, L639)

```lean
theorem DPTheory.PrivateDistributionTesting.energyTester_private :
∀ {A : Type u_1} [inst : Fintype A] {n : ℕ} [inst_1 : DecidableEq A] (tag : Fin n → Fin 4) (τ : ℤ)
  {ε : ℝ} (he : 0 < ε),
  DPTheory.ProbPureDP (DPTheory.PrivateDistributionTesting.energyTester tag τ he)
    DPTheory.HammingAdj ε
```

### `DPTheory.PrivateDistributionTesting.energyTester_error` (`theorem`, L646)

```lean
theorem DPTheory.PrivateDistributionTesting.energyTester_error :
∀ {A : Type u_1} [inst : Fintype A] {n : ℕ} [inst_1 : DecidableEq A] (tag : Fin n → Fin 4) (τ : ℤ)
  {ε : ℝ} (he : 0 < ε) (x : Fin n → A) (b : Bool) (t : ℕ),
  (∀ (z : ℤ),
      |z| ≤ ↑t →
        DPTheory.PrivateDistributionTesting.threshold τ
            (DPTheory.PrivateDistributionTesting.energyOn tag x Finset.univ + z) =
          b) →
    (DPTheory.PrivateDistributionTesting.energyTester tag τ he x).real {!b} ≤
      Real.exp (-(ε / 4) * ↑t)
```

### `DPTheory.PrivateDistributionTesting.risk_sum` (`theorem`, L673)

```lean
theorem DPTheory.PrivateDistributionTesting.risk_sum :
∀ {A : Type u_1} [inst : Fintype A] {n : ℕ} {p : A → ℝ},
  DPTheory.PrivateDistributionTesting.Law p →
    ∀ {M : (Fin n → A) → MeasureTheory.Measure Bool},
      (∀ (x : Fin n → A), MeasureTheory.IsProbabilityMeasure (M x)) →
        DPTheory.PrivateDistributionTesting.risk p M true +
            DPTheory.PrivateDistributionTesting.risk p M false =
          1
```

### `DPTheory.PrivateDistributionTesting.iid_oscillation` (`theorem`, L685)

```lean
theorem DPTheory.PrivateDistributionTesting.iid_oscillation :
∀ {A : Type u_1} [inst : Fintype A] {n : ℕ} [inst_1 : DecidableEq A] {p q : A → ℝ},
  DPTheory.PrivateDistributionTesting.Law p →
    DPTheory.PrivateDistributionTesting.Law q →
      ∀ {d c : ℝ},
        DPTheory.PrivateDistributionTesting.Shift p q d →
          ∀ {f : (Fin n → A) → ℝ},
            (∀ (x y : Fin n → A), DPTheory.HammingAdj x y → f x - f y ≤ c) →
              DPTheory.PrivateDistributionTesting.iid p n f -
                  DPTheory.PrivateDistributionTesting.iid q n f ≤
                ↑n * d * c
```

### `DPTheory.PrivateDistributionTesting.private_testing_lower` (`theorem`, L707)

```lean
theorem DPTheory.PrivateDistributionTesting.private_testing_lower :
∀ {A : Type u_1} [inst : Fintype A] {n : ℕ} [inst_1 : DecidableEq A] {p q : A → ℝ},
  DPTheory.PrivateDistributionTesting.Law p →
    DPTheory.PrivateDistributionTesting.Law q →
      ∀ {d ε δ : ℝ},
        DPTheory.PrivateDistributionTesting.Shift p q d →
          ε ≤ 1 →
            ∀ {M : (Fin n → A) → MeasureTheory.Measure Bool},
              DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
                1 - ↑n * d * (2 * ε + δ) ≤
                  DPTheory.PrivateDistributionTesting.risk q M true +
                    DPTheory.PrivateDistributionTesting.risk p M false
```

### `DPTheory.PrivateDistributionTesting.coin_law` (`theorem`, L731)

```lean
theorem DPTheory.PrivateDistributionTesting.coin_law :
∀ {a : ℝ},
  0 ≤ a →
    a ≤ 1 → DPTheory.PrivateDistributionTesting.Law (DPTheory.PrivateDistributionTesting.coin a)
```

### `DPTheory.PrivateDistributionTesting.coin_tv` (`theorem`, L736)

```lean
theorem DPTheory.PrivateDistributionTesting.coin_tv :
∀ (a b : ℝ),
  DPTheory.PrivateDistributionTesting.tv (DPTheory.PrivateDistributionTesting.coin a)
      (DPTheory.PrivateDistributionTesting.coin b) =
    |a - b|
```

### `DPTheory.PrivateDistributionTesting.coin_shift` (`theorem`, L740)

```lean
theorem DPTheory.PrivateDistributionTesting.coin_shift :
∀ {a b : ℝ},
  b ≤ a →
    DPTheory.PrivateDistributionTesting.Shift (DPTheory.PrivateDistributionTesting.coin a)
      (DPTheory.PrivateDistributionTesting.coin b) (a - b)
```

### `DPTheory.PrivateDistributionTesting.uniformity_lower` (`theorem`, L745)

```lean
theorem DPTheory.PrivateDistributionTesting.uniformity_lower :
∀ {n : ℕ} {α ε δ : ℝ},
  0 ≤ α →
    α ≤ 1 / 4 →
      ε ≤ 1 →
        ∀ {M : (Fin n → Bool) → MeasureTheory.Measure Bool},
          DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
            DPTheory.PrivateDistributionTesting.risk
                  (DPTheory.PrivateDistributionTesting.coin (1 / 2)) M true ≤
                1 / 3 →
              (∀ (p : Bool → ℝ),
                  DPTheory.PrivateDistributionTesting.Law p →
                    α ≤
                        DPTheory.PrivateDistributionTesting.tv p
                          (DPTheory.PrivateDistributionTesting.coin (1 / 2)) →
                      DPTheory.PrivateDistributionTesting.risk p M false ≤ 1 / 3) →
                1 / 3 ≤ ↑n * α * (2 * ε + δ)
```

### `DPTheory.PrivateDistributionTesting.append_adj` (`theorem`, L758)

```lean
theorem DPTheory.PrivateDistributionTesting.append_adj :
∀ {A : Type u_1} {n : ℕ} [inst : DecidableEq A] {r : ℕ} (u : Fin r → A) {x y : Fin n → A},
  DPTheory.HammingAdj x y → DPTheory.HammingAdj (Fin.append u x) (Fin.append u y)
```

### `DPTheory.PrivateDistributionTesting.unequal_closeness_lower` (`theorem`, L768)

```lean
theorem DPTheory.PrivateDistributionTesting.unequal_closeness_lower :
∀ {n r : ℕ} {α ε δ : ℝ},
  0 ≤ α →
    α ≤ 1 / 4 →
      ε ≤ 1 →
        ∀ {M : (Fin (r + n) → Bool) → MeasureTheory.Measure Bool},
          DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
            (∀ (p : Bool → ℝ),
                DPTheory.PrivateDistributionTesting.Law p →
                  DPTheory.PrivateDistributionTesting.pairRisk p p M true ≤ 1 / 3) →
              (∀ (p q : Bool → ℝ),
                  DPTheory.PrivateDistributionTesting.Law p →
                    DPTheory.PrivateDistributionTesting.Law q →
                      α ≤ DPTheory.PrivateDistributionTesting.tv p q →
                        DPTheory.PrivateDistributionTesting.pairRisk p q M false ≤ 1 / 3) →
                1 / 3 ≤ ↑n * α * (2 * ε + δ)
```

### `DPTheory.PrivateDistributionTesting.diagonal_law` (`theorem`, L794)

```lean
theorem DPTheory.PrivateDistributionTesting.diagonal_law :
∀ {a : ℝ},
  0 ≤ a →
    a ≤ 1 → DPTheory.PrivateDistributionTesting.Law (DPTheory.PrivateDistributionTesting.diagonal a)
```

### `DPTheory.PrivateDistributionTesting.diagonal_far` (`theorem`, L801)

```lean
theorem DPTheory.PrivateDistributionTesting.diagonal_far :
∀ {α : ℝ},
  0 ≤ α →
    α ≤ 1 / 4 →
      ∀ {p q : Bool → ℝ},
        DPTheory.PrivateDistributionTesting.Law p →
          DPTheory.PrivateDistributionTesting.Law q →
            α ≤
              DPTheory.PrivateDistributionTesting.tv
                (DPTheory.PrivateDistributionTesting.diagonal (2 * α))
                (DPTheory.PrivateDistributionTesting.product p q)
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

### `DPTheory.PrivateDistributionTesting.score_cons` (`theorem`, L851)

```lean
theorem DPTheory.PrivateDistributionTesting.score_cons :
∀ {A : Type u_1} {n : ℕ} (f : A → ℝ) (a : A) (x : Fin n → A),
  DPTheory.PrivateDistributionTesting.score f (Fin.cons a x) =
    f a + DPTheory.PrivateDistributionTesting.score f x
```

### `DPTheory.PrivateDistributionTesting.centered_moments` (`theorem`, L855)

```lean
theorem DPTheory.PrivateDistributionTesting.centered_moments :
∀ {A : Type u_1} [inst : Fintype A] {p f : A → ℝ},
  DPTheory.PrivateDistributionTesting.Law p →
    DPTheory.PrivateDistributionTesting.avg p f = 0 →
      (∀ (a : A), |f a| ≤ 2) →
        ∀ (n : ℕ),
          DPTheory.PrivateDistributionTesting.iid p n
                (DPTheory.PrivateDistributionTesting.score f) =
              0 ∧
            (DPTheory.PrivateDistributionTesting.iid p n fun x =>
                DPTheory.PrivateDistributionTesting.score f x ^ 2) ≤
              4 * ↑n
```

### `DPTheory.PrivateDistributionTesting.score_mse` (`theorem`, L877)

```lean
theorem DPTheory.PrivateDistributionTesting.score_mse :
∀ {A : Type u_1} [inst : Fintype A] {p f : A → ℝ},
  DPTheory.PrivateDistributionTesting.Law p →
    (∀ (a : A), |f a| ≤ 1) →
      ∀ (n : ℕ),
        (DPTheory.PrivateDistributionTesting.iid p n fun x =>
            (DPTheory.PrivateDistributionTesting.score f x -
                ↑n * DPTheory.PrivateDistributionTesting.avg p f) ^
              2) ≤
          4 * ↑n
```

### `DPTheory.PrivateDistributionTesting.score_sensitivity` (`theorem`, L893)

```lean
theorem DPTheory.PrivateDistributionTesting.score_sensitivity :
∀ {A : Type u_1} {n : ℕ} [inst : DecidableEq A] {f : A → ℝ},
  (∀ (a : A), |f a| ≤ 1) →
    ∀ {x y : Fin n → A},
      DPTheory.HammingAdj x y →
        |DPTheory.PrivateDistributionTesting.score f x -
              DPTheory.PrivateDistributionTesting.score f y| ≤
          2
```

### `DPTheory.PrivateDistributionTesting.meanPMF_real` (`theorem`, L923)

```lean
theorem DPTheory.PrivateDistributionTesting.meanPMF_real :
∀ {A : Type u_1} {n : ℕ} (f : A → ℝ) {B : ℝ} (hb : 0 < B) (x : Fin n → A) (b : Bool),
  ((DPTheory.PrivateDistributionTesting.meanPMF f hb x) b).toReal =
    DPTheory.PrivateDistributionTesting.coin
      (DPTheory.PrivateDistributionTesting.rejectProb B
        (DPTheory.PrivateDistributionTesting.score f x))
      b
```

### `DPTheory.PrivateDistributionTesting.meanTest_private` (`theorem`, L942)

```lean
theorem DPTheory.PrivateDistributionTesting.meanTest_private :
∀ {A : Type u_1} {n : ℕ} [inst : DecidableEq A] {f : A → ℝ},
  (∀ (a : A), |f a| ≤ 1) →
    ∀ {B ε : ℝ} (hb : 0 < B),
      0 ≤ ε →
        16 ≤ B * ε →
          DPTheory.ProbPureDP (DPTheory.PrivateDistributionTesting.meanTest f hb)
            DPTheory.HammingAdj ε
```

### `DPTheory.PrivateDistributionTesting.quadratic_envelope` (`theorem`, L961)

```lean
theorem DPTheory.PrivateDistributionTesting.quadratic_envelope :
∀ {B : ℝ},
  0 < B →
    ∀ (s μ : ℝ) (b : Bool),
      (if b = true then μ = 0 else B ≤ |μ|) →
        DPTheory.PrivateDistributionTesting.coin
            (DPTheory.PrivateDistributionTesting.rejectProb B s) b ≤
          8 / B ^ 2 * (s - μ) ^ 2 + 1 / 4
```

### `DPTheory.PrivateDistributionTesting.meanTest_error` (`theorem`, L987)

```lean
theorem DPTheory.PrivateDistributionTesting.meanTest_error :
∀ {A : Type u_1} [inst : Fintype A] {n : ℕ} {p f : A → ℝ},
  DPTheory.PrivateDistributionTesting.Law p →
    (∀ (a : A), |f a| ≤ 1) →
      ∀ {B : ℝ} (hb : 0 < B),
        384 * ↑n ≤ B ^ 2 →
          ∀ (b : Bool),
            (if b = true then ↑n * DPTheory.PrivateDistributionTesting.avg p f = 0
              else B ≤ |↑n * DPTheory.PrivateDistributionTesting.avg p f|) →
              DPTheory.PrivateDistributionTesting.risk p
                  (DPTheory.PrivateDistributionTesting.meanTest f hb) b ≤
                1 / 3
```

### `DPTheory.PrivateDistributionTesting.uniformity_upper` (`theorem`, L1004)

```lean
theorem DPTheory.PrivateDistributionTesting.uniformity_upper :
∀ {n : ℕ} {α ε : ℝ},
  0 < α →
    0 ≤ ε →
      384 ≤ ↑n * α ^ 2 →
        16 ≤ ↑n * α * ε →
          ∃ M,
            DPTheory.ProbPureDP M DPTheory.HammingAdj ε ∧
              DPTheory.PrivateDistributionTesting.risk
                    (DPTheory.PrivateDistributionTesting.coin (1 / 2)) M true ≤
                  1 / 3 ∧
                ∀ (p : Bool → ℝ),
                  DPTheory.PrivateDistributionTesting.Law p →
                    α ≤
                        DPTheory.PrivateDistributionTesting.tv p
                          (DPTheory.PrivateDistributionTesting.coin (1 / 2)) →
                      DPTheory.PrivateDistributionTesting.risk p M false ≤ 1 / 3
```

### `DPTheory.PrivateDistributionTesting.independentPair_law` (`theorem`, L1037)

```lean
theorem DPTheory.PrivateDistributionTesting.independentPair_law :
∀ {A : Type u_1} [inst : Fintype A] {p q : A → ℝ},
  DPTheory.PrivateDistributionTesting.Law p →
    DPTheory.PrivateDistributionTesting.Law q →
      DPTheory.PrivateDistributionTesting.Law
        (DPTheory.PrivateDistributionTesting.independentPair p q)
```

### `DPTheory.PrivateDistributionTesting.contrast_mean` (`theorem`, L1044)

```lean
theorem DPTheory.PrivateDistributionTesting.contrast_mean :
∀ {p q : Bool → ℝ},
  DPTheory.PrivateDistributionTesting.Law p →
    DPTheory.PrivateDistributionTesting.Law q →
      |DPTheory.PrivateDistributionTesting.avg
            (DPTheory.PrivateDistributionTesting.independentPair p q)
            DPTheory.PrivateDistributionTesting.contrast| =
        DPTheory.PrivateDistributionTesting.tv p q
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

### `DPTheory.PrivateDistributionTesting.covariance_mean` (`theorem`, L1086)

```lean
theorem DPTheory.PrivateDistributionTesting.covariance_mean :
∀ (p : DPTheory.PrivateDistributionTesting.Cell → ℝ),
  DPTheory.PrivateDistributionTesting.avg (DPTheory.PrivateDistributionTesting.independentPair p p)
      DPTheory.PrivateDistributionTesting.covarianceScore =
    DPTheory.PrivateDistributionTesting.det p
```

### `DPTheory.PrivateDistributionTesting.far_det` (`theorem`, L1091)

```lean
theorem DPTheory.PrivateDistributionTesting.far_det :
∀ {p : DPTheory.PrivateDistributionTesting.Cell → ℝ},
  DPTheory.PrivateDistributionTesting.Law p →
    ∀ {α : ℝ},
      (∀ (u v : Bool → ℝ),
          DPTheory.PrivateDistributionTesting.Law u →
            DPTheory.PrivateDistributionTesting.Law v →
              α ≤
                DPTheory.PrivateDistributionTesting.tv p
                  (DPTheory.PrivateDistributionTesting.product u v)) →
        α ≤ 2 * |DPTheory.PrivateDistributionTesting.det p|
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

### `DPTheory.PrivateDistributionTesting.iid_avg` (`theorem`, L1139)

```lean
theorem DPTheory.PrivateDistributionTesting.iid_avg :
∀ {A : Type u_1} [inst : Fintype A] {n : ℕ} (p q : A → ℝ) (F : (Fin n → A) → A → ℝ),
  (DPTheory.PrivateDistributionTesting.iid p n fun x =>
      DPTheory.PrivateDistributionTesting.avg q (F x)) =
    DPTheory.PrivateDistributionTesting.avg q fun b =>
      DPTheory.PrivateDistributionTesting.iid p n fun x => F x b
```

### `DPTheory.PrivateDistributionTesting.iid_zip` (`theorem`, L1151)

```lean
theorem DPTheory.PrivateDistributionTesting.iid_zip :
∀ {A : Type u_1} [inst : Fintype A] {n r : ℕ} (hr : n ≤ r) {p : A → ℝ},
  DPTheory.PrivateDistributionTesting.Law p →
    ∀ (q : A → ℝ) (F : (Fin n → A × A) → ℝ),
      (DPTheory.PrivateDistributionTesting.iid p r fun x =>
          DPTheory.PrivateDistributionTesting.iid q n fun y =>
            F fun i => (x (Fin.castLE hr i), y i)) =
        DPTheory.PrivateDistributionTesting.iid
          (DPTheory.PrivateDistributionTesting.independentPair p q) n F
```

### `DPTheory.PrivateDistributionTesting.zipBlocks_adj` (`theorem`, L1192)

```lean
theorem DPTheory.PrivateDistributionTesting.zipBlocks_adj :
∀ {A : Type u_1} {n : ℕ} [inst : DecidableEq A] {r : ℕ} (hr : n ≤ r) {x y : Fin (r + n) → A},
  DPTheory.HammingAdj x y →
    DPTheory.HammingAdj (DPTheory.PrivateDistributionTesting.zipBlocks hr x)
      (DPTheory.PrivateDistributionTesting.zipBlocks hr y)
```

### `DPTheory.PrivateDistributionTesting.pairRisk_zip` (`theorem`, L1204)

```lean
theorem DPTheory.PrivateDistributionTesting.pairRisk_zip :
∀ {A : Type u_1} [inst : Fintype A] {n r : ℕ} (hr : n ≤ r) {p : A → ℝ},
  DPTheory.PrivateDistributionTesting.Law p →
    ∀ (q : A → ℝ) (M : (Fin n → A × A) → MeasureTheory.Measure Bool) (b : Bool),
      DPTheory.PrivateDistributionTesting.pairRisk p q
          (fun x => M (DPTheory.PrivateDistributionTesting.zipBlocks hr x)) b =
        DPTheory.PrivateDistributionTesting.risk
          (DPTheory.PrivateDistributionTesting.independentPair p q) M b
```

### `DPTheory.PrivateDistributionTesting.unequal_closeness_upper` (`theorem`, L1213)

```lean
theorem DPTheory.PrivateDistributionTesting.unequal_closeness_upper :
∀ {n r : ℕ},
  n ≤ r →
    ∀ {α ε : ℝ},
      0 < α →
        0 ≤ ε →
          384 ≤ ↑n * α ^ 2 →
            16 ≤ ↑n * α * ε →
              ∃ M,
                DPTheory.ProbPureDP M DPTheory.HammingAdj ε ∧
                  (∀ (p : Bool → ℝ),
                      DPTheory.PrivateDistributionTesting.Law p →
                        DPTheory.PrivateDistributionTesting.pairRisk p p M true ≤ 1 / 3) ∧
                    ∀ (p q : Bool → ℝ),
                      DPTheory.PrivateDistributionTesting.Law p →
                        DPTheory.PrivateDistributionTesting.Law q →
                          α ≤ DPTheory.PrivateDistributionTesting.tv p q →
                            DPTheory.PrivateDistributionTesting.pairRisk p q M false ≤ 1 / 3
```

### `DPTheory.PrivateDistributionTesting.iid_sum` (`theorem`, L1231)

```lean
theorem DPTheory.PrivateDistributionTesting.iid_sum :
∀ {A : Type u_1} [inst : Fintype A] {n : ℕ} (p : A → ℝ) (F : (Fin n → A) → ℝ),
  DPTheory.PrivateDistributionTesting.iid p n F = ∑ x, (∏ i, p (x i)) * F x
```

### `DPTheory.PrivateDistributionTesting.reports_private` (`theorem`, L1249)

```lean
theorem DPTheory.PrivateDistributionTesting.reports_private :
∀ {n : ℕ} {ε : ℝ},
  0 ≤ ε → DPTheory.ProbPureDP (DPTheory.PrivateDistributionTesting.reports ε) DPTheory.HammingAdj ε
```

### `DPTheory.PrivateDistributionTesting.reports_map_private` (`theorem`, L1275)

```lean
theorem DPTheory.PrivateDistributionTesting.reports_map_private :
∀ {n : ℕ} {ε : ℝ},
  0 ≤ ε →
    ∀ {Y : Type u_2} [inst : MeasurableSpace Y] (f : (Fin n → Bool) → Y),
      DPTheory.ProbPureDP
        (fun x => MeasureTheory.Measure.map f (DPTheory.PrivateDistributionTesting.reports ε x))
        DPTheory.HammingAdj ε
```

### `DPTheory.PrivateDistributionTesting.panView_private` (`theorem`, L1281)

```lean
theorem DPTheory.PrivateDistributionTesting.panView_private :
∀ {n : ℕ} {ε : ℝ},
  0 ≤ ε →
    ∀ (B : ℝ) (τ : ℕ),
      DPTheory.ProbPureDP (DPTheory.PrivateDistributionTesting.panView ε B τ) DPTheory.HammingAdj ε
```

### `DPTheory.PrivateDistributionTesting.robust_shuffle_private` (`theorem`, L1285)

```lean
theorem DPTheory.PrivateDistributionTesting.robust_shuffle_private :
∀ {n : ℕ} {ε : ℝ},
  0 ≤ ε →
    ∀ (H : Finset (Fin n)),
      DPTheory.ProbPureDP (DPTheory.PrivateDistributionTesting.shuffleCount ε H) DPTheory.HammingAdj
        ε
```

### `DPTheory.PrivateDistributionTesting.pan_final` (`theorem`, L1289)

```lean
theorem DPTheory.PrivateDistributionTesting.pan_final :
∀ {n : ℕ} (ε B : ℝ) (τ : ℕ) (x : Fin n → Bool),
  MeasureTheory.Measure.map Prod.snd (DPTheory.PrivateDistributionTesting.panView ε B τ x) =
    DPTheory.PrivateDistributionTesting.localTest ε B x
```

### `DPTheory.PrivateDistributionTesting.shuffle_final` (`theorem`, L1294)

```lean
theorem DPTheory.PrivateDistributionTesting.shuffle_final :
∀ {n : ℕ} (ε B : ℝ) (x : Fin n → Bool),
  MeasureTheory.Measure.map (fun c => decide (B ≤ |↑c - ↑n / 2|))
      (DPTheory.PrivateDistributionTesting.shuffleCount ε Finset.univ x) =
    DPTheory.PrivateDistributionTesting.localTest ε B x
```

### `DPTheory.PrivateDistributionTesting.local_risk` (`theorem`, L1312)

```lean
theorem DPTheory.PrivateDistributionTesting.local_risk :
∀ {n : ℕ} (ε B : ℝ) (p : Bool → ℝ) (b : Bool),
  DPTheory.PrivateDistributionTesting.risk p (DPTheory.PrivateDistributionTesting.localTest ε B) b =
    DPTheory.PrivateDistributionTesting.iid (DPTheory.PrivateDistributionTesting.channel ε p) n
      fun y => if DPTheory.PrivateDistributionTesting.verdict B y = b then 1 else 0
```

### `DPTheory.PrivateDistributionTesting.channel_stats` (`theorem`, L1340)

```lean
theorem DPTheory.PrivateDistributionTesting.channel_stats :
∀ (ε : ℝ) {p : Bool → ℝ},
  DPTheory.PrivateDistributionTesting.Law p →
    DPTheory.PrivateDistributionTesting.Law (DPTheory.PrivateDistributionTesting.channel ε p) ∧
      DPTheory.PrivateDistributionTesting.avg (DPTheory.PrivateDistributionTesting.channel ε p)
          DPTheory.PrivateDistributionTesting.bias =
        (Real.exp ε - 1) / (Real.exp ε + 1) * (p true - 1 / 2)
```

### `DPTheory.PrivateDistributionTesting.local_error` (`theorem`, L1359)

```lean
theorem DPTheory.PrivateDistributionTesting.local_error :
∀ {n : ℕ} {p : Bool → ℝ},
  DPTheory.PrivateDistributionTesting.Law p →
    ∀ {ε B : ℝ},
      0 < B →
        12 * ↑n ≤ B ^ 2 →
          ∀ (b : Bool),
            (if b = true then
                ↑n *
                    DPTheory.PrivateDistributionTesting.avg
                      (DPTheory.PrivateDistributionTesting.channel ε p)
                      DPTheory.PrivateDistributionTesting.bias =
                  0
              else
                2 * B ≤
                  |↑n *
                      DPTheory.PrivateDistributionTesting.avg
                        (DPTheory.PrivateDistributionTesting.channel ε p)
                        DPTheory.PrivateDistributionTesting.bias|) →
              DPTheory.PrivateDistributionTesting.risk p
                  (DPTheory.PrivateDistributionTesting.localTest ε B) b ≤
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

### `DPTheory.PrivateDistributionTesting.likelihood_moment` (`theorem`, L1434)

```lean
theorem DPTheory.PrivateDistributionTesting.likelihood_moment :
∀ (α : ℝ) (n : ℕ),
  (DPTheory.PrivateDistributionTesting.iid (DPTheory.PrivateDistributionTesting.coin (1 / 2)) n
      fun x => (∏ i, 2 * DPTheory.PrivateDistributionTesting.coin (1 / 2 + α) (x i)) ^ 2) =
    (1 + 4 * α ^ 2) ^ n
```

### `DPTheory.PrivateDistributionTesting.likelihood_change` (`theorem`, L1446)

```lean
theorem DPTheory.PrivateDistributionTesting.likelihood_change :
∀ {n : ℕ} (α : ℝ) (F : (Fin n → Bool) → ℝ),
  (DPTheory.PrivateDistributionTesting.iid (DPTheory.PrivateDistributionTesting.coin (1 / 2)) n
      fun x => (∏ i, 2 * DPTheory.PrivateDistributionTesting.coin (1 / 2 + α) (x i)) * F x) =
    DPTheory.PrivateDistributionTesting.iid (DPTheory.PrivateDistributionTesting.coin (1 / 2 + α)) n
      F
```

### `DPTheory.PrivateDistributionTesting.statistical_gap` (`theorem`, L1457)

```lean
theorem DPTheory.PrivateDistributionTesting.statistical_gap :
∀ {n : ℕ} {α : ℝ},
  0 ≤ α →
    α ≤ 1 / 4 →
      ∀ {F : (Fin n → Bool) → ℝ},
        (∀ (x : Fin n → Bool), 0 ≤ F x ∧ F x ≤ 1) →
          DPTheory.PrivateDistributionTesting.iid
                (DPTheory.PrivateDistributionTesting.coin (1 / 2 + α)) n F -
              DPTheory.PrivateDistributionTesting.iid
                (DPTheory.PrivateDistributionTesting.coin (1 / 2)) n F ≤
            (1 + 4 * α ^ 2) ^ n - 3 / 4
```

### `DPTheory.PrivateDistributionTesting.sample_necessity` (`theorem`, L1473)

```lean
theorem DPTheory.PrivateDistributionTesting.sample_necessity :
∀ {n : ℕ} {α : ℝ}, 1 / 3 ≤ (1 + 4 * α ^ 2) ^ n - 3 / 4 → 1 / 96 ≤ ↑n * α ^ 2
```

### `DPTheory.PrivateDistributionTesting.uniformity_statistical_lower` (`theorem`, L1487)

```lean
theorem DPTheory.PrivateDistributionTesting.uniformity_statistical_lower :
∀ {n : ℕ} {α : ℝ},
  0 ≤ α →
    α ≤ 1 / 4 →
      ∀ {M : (Fin n → Bool) → MeasureTheory.Measure Bool},
        (∀ (x : Fin n → Bool), MeasureTheory.IsProbabilityMeasure (M x)) →
          DPTheory.PrivateDistributionTesting.risk
                (DPTheory.PrivateDistributionTesting.coin (1 / 2)) M true ≤
              1 / 3 →
            (∀ (p : Bool → ℝ),
                DPTheory.PrivateDistributionTesting.Law p →
                  α ≤
                      DPTheory.PrivateDistributionTesting.tv p
                        (DPTheory.PrivateDistributionTesting.coin (1 / 2)) →
                    DPTheory.PrivateDistributionTesting.risk p M false ≤ 1 / 3) →
              1 / 96 ≤ ↑n * α ^ 2
```

### `DPTheory.PrivateDistributionTesting.unequal_statistical_lower` (`theorem`, L1500)

```lean
theorem DPTheory.PrivateDistributionTesting.unequal_statistical_lower :
∀ {n r : ℕ} {α : ℝ},
  0 ≤ α →
    α ≤ 1 / 4 →
      ∀ {M : (Fin (r + n) → Bool) → MeasureTheory.Measure Bool},
        (∀ (x : Fin (r + n) → Bool), MeasureTheory.IsProbabilityMeasure (M x)) →
          (∀ (p : Bool → ℝ),
              DPTheory.PrivateDistributionTesting.Law p →
                DPTheory.PrivateDistributionTesting.pairRisk p p M true ≤ 1 / 3) →
            (∀ (p q : Bool → ℝ),
                DPTheory.PrivateDistributionTesting.Law p →
                  DPTheory.PrivateDistributionTesting.Law q →
                    α ≤ DPTheory.PrivateDistributionTesting.tv p q →
                      DPTheory.PrivateDistributionTesting.pairRisk p q M false ≤ 1 / 3) →
              1 / 96 ≤ ↑n * α ^ 2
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

### `DPTheory.PrivateDistributionTesting.rowReports_private` (`theorem`, L1646)

```lean
theorem DPTheory.PrivateDistributionTesting.rowReports_private :
∀ {n : ℕ} {e : ℝ},
  0 ≤ e →
    DPTheory.ProbPureDP (DPTheory.PrivateDistributionTesting.rowReports e) DPTheory.HammingAdj
      (e + e)
```

### `DPTheory.PrivateDistributionTesting.close_final` (`theorem`, L1678)

```lean
theorem DPTheory.PrivateDistributionTesting.close_final :
∀ {n : ℕ} (e B : ℝ) (τ : ℕ) (x : Fin (n + n) → Bool),
  MeasureTheory.Measure.map Prod.snd (DPTheory.PrivateDistributionTesting.closeView n e B τ x) =
    DPTheory.PrivateDistributionTesting.closeOutput n e B x
```

### `DPTheory.PrivateDistributionTesting.closeView_private` (`theorem`, L1683)

```lean
theorem DPTheory.PrivateDistributionTesting.closeView_private :
∀ {n : ℕ} {e : ℝ},
  0 ≤ e →
    ∀ (B : ℝ) (τ : ℕ),
      DPTheory.ProbPureDP (DPTheory.PrivateDistributionTesting.closeView n e B τ)
        DPTheory.HammingAdj (e + e)
```

### `DPTheory.PrivateDistributionTesting.row_probability` (`theorem`, L1691)

```lean
theorem DPTheory.PrivateDistributionTesting.row_probability :
∀ (e : ℝ) (p q : Bool → ℝ) (y : DPTheory.PrivateDistributionTesting.Cell),
  ∑ a,
      DPTheory.PrivateDistributionTesting.independentPair p q a *
        (DPTheory.PrivateDistributionTesting.rowLaw e a).real {y} =
    DPTheory.PrivateDistributionTesting.independentPair
      (DPTheory.PrivateDistributionTesting.channel e p)
      (DPTheory.PrivateDistributionTesting.channel e q) y
```

### `DPTheory.PrivateDistributionTesting.row_risk` (`theorem`, L1707)

```lean
theorem DPTheory.PrivateDistributionTesting.row_risk :
∀ {n : ℕ} (e B : ℝ) (p q : Bool → ℝ) (b : Bool),
  DPTheory.PrivateDistributionTesting.risk (DPTheory.PrivateDistributionTesting.independentPair p q)
      (DPTheory.PrivateDistributionTesting.rowTest e B) b =
    DPTheory.PrivateDistributionTesting.iid
      (DPTheory.PrivateDistributionTesting.independentPair
        (DPTheory.PrivateDistributionTesting.channel e p)
        (DPTheory.PrivateDistributionTesting.channel e q))
      n fun y => if DPTheory.PrivateDistributionTesting.rowDecision B y = b then 1 else 0
```

### `DPTheory.PrivateDistributionTesting.row_error` (`theorem`, L1736)

```lean
theorem DPTheory.PrivateDistributionTesting.row_error :
∀ {n : ℕ} {p q : Bool → ℝ},
  DPTheory.PrivateDistributionTesting.Law p →
    DPTheory.PrivateDistributionTesting.Law q →
      ∀ {e B : ℝ},
        0 < B →
          12 * ↑n ≤ B ^ 2 →
            ∀ (b : Bool),
              (if b = true then p = q
                else
                  2 * B ≤
                    ↑n * ((Real.exp e - 1) / (Real.exp e + 1)) *
                      DPTheory.PrivateDistributionTesting.tv p q) →
                DPTheory.PrivateDistributionTesting.pairRisk p q
                    (DPTheory.PrivateDistributionTesting.closeOutput n e B) b ≤
                  1 / 3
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

### `DPTheory.PrivateDistributionTesting.cut_sum` (`theorem`, L1830)

```lean
theorem DPTheory.PrivateDistributionTesting.cut_sum :
∀ {n x : ℕ}, x ≤ n → ∑ t ∈ Finset.range n, DPTheory.PrivateDistributionTesting.cut t x = ↑x
```

### `DPTheory.PrivateDistributionTesting.cut_distance` (`theorem`, L1835)

```lean
theorem DPTheory.PrivateDistributionTesting.cut_distance :
∀ {n x y : ℕ},
  x ≤ n →
    y ≤ n →
      |↑x - ↑y| =
        ∑ t ∈ Finset.range n,
          (DPTheory.PrivateDistributionTesting.cut t x +
              DPTheory.PrivateDistributionTesting.cut t y -
            2 * DPTheory.PrivateDistributionTesting.cut t x *
              DPTheory.PrivateDistributionTesting.cut t y)
```

### `DPTheory.PrivateDistributionTesting.avg_sum` (`theorem`, L1851)

```lean
theorem DPTheory.PrivateDistributionTesting.avg_sum :
∀ {A : Type u_1} [inst : Fintype A] {n : ℕ} (p : A → ℝ) (f : A → ℕ → ℝ),
  (DPTheory.PrivateDistributionTesting.avg p fun x => ∑ i ∈ Finset.range n, f x i) =
    ∑ i ∈ Finset.range n, DPTheory.PrivateDistributionTesting.avg p fun x => f x i
```

### `DPTheory.PrivateDistributionTesting.pairDistance_sum` (`theorem`, L1856)

```lean
theorem DPTheory.PrivateDistributionTesting.pairDistance_sum :
∀ {n : ℕ} {p q : Fin (n + 1) → ℝ},
  DPTheory.PrivateDistributionTesting.Law p →
    DPTheory.PrivateDistributionTesting.Law q →
      DPTheory.PrivateDistributionTesting.pairDistance p q =
        ∑ t ∈ Finset.range n,
          (DPTheory.PrivateDistributionTesting.tailProb p t +
              DPTheory.PrivateDistributionTesting.tailProb q t -
            2 * DPTheory.PrivateDistributionTesting.tailProb p t *
              DPTheory.PrivateDistributionTesting.tailProb q t)
```

### `DPTheory.PrivateDistributionTesting.finite_energy_identity` (`theorem`, L1874)

```lean
theorem DPTheory.PrivateDistributionTesting.finite_energy_identity :
∀ {n : ℕ} {p q : Fin (n + 1) → ℝ},
  DPTheory.PrivateDistributionTesting.Law p →
    DPTheory.PrivateDistributionTesting.Law q →
      2 * DPTheory.PrivateDistributionTesting.pairDistance p q -
            DPTheory.PrivateDistributionTesting.pairDistance p p -
          DPTheory.PrivateDistributionTesting.pairDistance q q =
        2 *
          ∑ t ∈ Finset.range n,
            (DPTheory.PrivateDistributionTesting.tailProb p t -
                DPTheory.PrivateDistributionTesting.tailProb q t) ^
              2
```

### `DPTheory.PrivateDistributionTesting.paninski_tv` (`theorem`, L1883)

```lean
theorem DPTheory.PrivateDistributionTesting.paninski_tv :
∀ {m : ℕ},
  0 < m →
    ∀ (t : ℕ) {α : ℝ},
      0 ≤ α →
        ∀ (z : DPTheory.PrivateDistributionTesting.Signs m),
          (DPTheory.PrivateDistributionTesting.tv
              (DPTheory.PrivateDistributionTesting.paninski t α z) fun x => 1 / (2 * ↑m + ↑t)) =
            α
```

### `DPTheory.PrivateDistributionTesting.intrusion_step` (`theorem`, L1898)

```lean
theorem DPTheory.PrivateDistributionTesting.intrusion_step :
∀ {n : ℕ} (y : Fin n → Bool) (i : Fin n),
  DPTheory.PrivateDistributionTesting.intrusion (↑i + 1) y =
    DPTheory.PrivateDistributionTesting.intrusion (↑i) y +
      DPTheory.PrivateDistributionTesting.bias (y i)
```

### `DPTheory.PrivateDistributionTesting.intrusion_full` (`theorem`, L1909)

```lean
theorem DPTheory.PrivateDistributionTesting.intrusion_full :
∀ {n : ℕ} (y : Fin n → Bool) {τ : ℕ},
  n ≤ τ →
    DPTheory.PrivateDistributionTesting.intrusion τ y =
      DPTheory.PrivateDistributionTesting.score DPTheory.PrivateDistributionTesting.bias y
```

### `DPTheory.PrivateDistributionTesting.rowState_step_first` (`theorem`, L1913)

```lean
theorem DPTheory.PrivateDistributionTesting.rowState_step_first :
∀ {n : ℕ} (y : Fin n → DPTheory.PrivateDistributionTesting.Cell) (i : Fin n),
  DPTheory.PrivateDistributionTesting.rowState (↑i + 1) y =
    DPTheory.PrivateDistributionTesting.rowState (↑i) y +
      DPTheory.PrivateDistributionTesting.bias (y i).1
```

### `DPTheory.PrivateDistributionTesting.rowState_step_second` (`theorem`, L1919)

```lean
theorem DPTheory.PrivateDistributionTesting.rowState_step_second :
∀ {n : ℕ} (y : Fin n → DPTheory.PrivateDistributionTesting.Cell) (i : Fin n),
  DPTheory.PrivateDistributionTesting.rowState (n + ↑i + 1) y =
    DPTheory.PrivateDistributionTesting.rowState (n + ↑i) y -
      DPTheory.PrivateDistributionTesting.bias (y i).2
```

### `DPTheory.PrivateDistributionTesting.rowState_final` (`theorem`, L1926)

```lean
theorem DPTheory.PrivateDistributionTesting.rowState_final :
∀ {n : ℕ} (y : Fin n → DPTheory.PrivateDistributionTesting.Cell),
  DPTheory.PrivateDistributionTesting.rowState (n + n) y =
    DPTheory.PrivateDistributionTesting.score DPTheory.PrivateDistributionTesting.contrast y
```

### `DPTheory.PrivateDistributionTesting.closeShuffle_private` (`theorem`, L1937)

```lean
theorem DPTheory.PrivateDistributionTesting.closeShuffle_private :
∀ {n : ℕ} {e : ℝ},
  0 ≤ e →
    ∀ (H K : Finset (Fin n)),
      DPTheory.ProbPureDP (DPTheory.PrivateDistributionTesting.closeShuffle e H K)
        DPTheory.HammingAdj (e + e)
```

### `DPTheory.PrivateDistributionTesting.score_count` (`theorem`, L1947)

```lean
theorem DPTheory.PrivateDistributionTesting.score_count :
∀ {n : ℕ} (y : Fin n → Bool),
  DPTheory.PrivateDistributionTesting.score DPTheory.PrivateDistributionTesting.bias y =
    ↑{i | y i = true}.card - ↑n / 2
```

### `DPTheory.PrivateDistributionTesting.closeShuffle_final` (`theorem`, L1955)

```lean
theorem DPTheory.PrivateDistributionTesting.closeShuffle_final :
∀ {n : ℕ} (e B : ℝ) (x : Fin (n + n) → Bool),
  MeasureTheory.Measure.map (fun z => decide (B ≤ |↑z.1 - ↑z.2|))
      (DPTheory.PrivateDistributionTesting.closeShuffle e Finset.univ Finset.univ x) =
    DPTheory.PrivateDistributionTesting.closeOutput n e B x
```

### `DPTheory.PrivateDistributionTesting.iid_likelihood_bound` (`theorem`, L1972)

```lean
theorem DPTheory.PrivateDistributionTesting.iid_likelihood_bound :
∀ {A : Type u_1} [inst : Fintype A] {n : ℕ} {p q L : A → ℝ},
  DPTheory.PrivateDistributionTesting.Law p →
    DPTheory.PrivateDistributionTesting.Law q →
      (∀ (a : A), p a * L a = q a) →
        ∀ {F : (Fin n → A) → ℝ},
          (∀ (x : Fin n → A), 0 ≤ F x ∧ F x ≤ 1) →
            DPTheory.PrivateDistributionTesting.iid q n F -
                DPTheory.PrivateDistributionTesting.iid p n F ≤
              (∑ a, p a * L a ^ 2) ^ n - 3 / 4
```

### `DPTheory.PrivateDistributionTesting.singleton_tv` (`theorem`, L1997)

```lean
theorem DPTheory.PrivateDistributionTesting.singleton_tv :
∀ {A : Type u_1} [inst : Fintype A] [DecidableEq A] {p q : A → ℝ},
  DPTheory.PrivateDistributionTesting.Law p →
    DPTheory.PrivateDistributionTesting.Law q →
      ∀ (a : A), p a - q a ≤ DPTheory.PrivateDistributionTesting.tv p q
```

### `DPTheory.PrivateDistributionTesting.corr_law` (`theorem`, L2009)

```lean
theorem DPTheory.PrivateDistributionTesting.corr_law :
∀ {α : ℝ},
  0 ≤ α →
    α ≤ 1 / 4 → DPTheory.PrivateDistributionTesting.Law (DPTheory.PrivateDistributionTesting.corr α)
```

### `DPTheory.PrivateDistributionTesting.corr_far` (`theorem`, L2014)

```lean
theorem DPTheory.PrivateDistributionTesting.corr_far :
∀ {α : ℝ},
  0 ≤ α →
    α ≤ 1 / 4 →
      ∀ {p q : Bool → ℝ},
        DPTheory.PrivateDistributionTesting.Law p →
          DPTheory.PrivateDistributionTesting.Law q →
            α ≤
              DPTheory.PrivateDistributionTesting.tv (DPTheory.PrivateDistributionTesting.corr α)
                (DPTheory.PrivateDistributionTesting.product p q)
```

### `DPTheory.PrivateDistributionTesting.independence_statistical_lower` (`theorem`, L2034)

```lean
theorem DPTheory.PrivateDistributionTesting.independence_statistical_lower :
∀ {n : ℕ} {α : ℝ},
  0 ≤ α →
    α ≤ 1 / 4 →
      ∀ {M : (Fin n → DPTheory.PrivateDistributionTesting.Cell) → MeasureTheory.Measure Bool},
        (∀ (x : Fin n → DPTheory.PrivateDistributionTesting.Cell),
            MeasureTheory.IsProbabilityMeasure (M x)) →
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
              1 / 384 ≤ ↑n * α ^ 2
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

### `DPTheory.PrivateDistributionTesting.tensor_law` (`theorem`, L2102)

```lean
theorem DPTheory.PrivateDistributionTesting.tensor_law :
∀ {A : Type u_1} [inst : Fintype A] {B : Type u_2} [inst_1 : Fintype B] {p : A → ℝ} {q : B → ℝ},
  DPTheory.PrivateDistributionTesting.Law p →
    DPTheory.PrivateDistributionTesting.Law q →
      DPTheory.PrivateDistributionTesting.Law (DPTheory.PrivateDistributionTesting.tensor p q)
```

### `DPTheory.PrivateDistributionTesting.push_avg` (`theorem`, L2111)

```lean
theorem DPTheory.PrivateDistributionTesting.push_avg :
∀ {A : Type u_1} [inst : Fintype A] {B : Type u_2} [inst_1 : Fintype B] [inst_2 : DecidableEq B]
  (u : A → B) (p : A → ℝ) (f : B → ℝ),
  DPTheory.PrivateDistributionTesting.avg (DPTheory.PrivateDistributionTesting.pushLaw u p) f =
    DPTheory.PrivateDistributionTesting.avg p fun a => f (u a)
```

### `DPTheory.PrivateDistributionTesting.push_law` (`theorem`, L2119)

```lean
theorem DPTheory.PrivateDistributionTesting.push_law :
∀ {A : Type u_1} [inst : Fintype A] {B : Type u_2} [inst_1 : Fintype B] [inst_2 : DecidableEq B]
  (u : A → B) {p : A → ℝ},
  DPTheory.PrivateDistributionTesting.Law p →
    DPTheory.PrivateDistributionTesting.Law (DPTheory.PrivateDistributionTesting.pushLaw u p)
```

### `DPTheory.PrivateDistributionTesting.push_iid` (`theorem`, L2124)

```lean
theorem DPTheory.PrivateDistributionTesting.push_iid :
∀ {A : Type u_1} [inst : Fintype A] {n : ℕ} {B : Type u_2} [inst_1 : Fintype B]
  [inst_2 : DecidableEq B] (u : A → B) (p : A → ℝ) (f : (Fin n → B) → ℝ),
  DPTheory.PrivateDistributionTesting.iid (DPTheory.PrivateDistributionTesting.pushLaw u p) n f =
    DPTheory.PrivateDistributionTesting.iid p n fun x => f (u ∘ x)
```

### `DPTheory.PrivateDistributionTesting.push_tv` (`theorem`, L2135)

```lean
theorem DPTheory.PrivateDistributionTesting.push_tv :
∀ {A : Type u_1} [inst : Fintype A] {B : Type u_2} [inst_1 : Fintype B] [inst_2 : DecidableEq B]
  (u : A → B) (p q : A → ℝ),
  DPTheory.PrivateDistributionTesting.tv (DPTheory.PrivateDistributionTesting.pushLaw u p)
      (DPTheory.PrivateDistributionTesting.pushLaw u q) ≤
    DPTheory.PrivateDistributionTesting.tv p q
```

### `DPTheory.PrivateDistributionTesting.push_tensor` (`theorem`, L2150)

```lean
theorem DPTheory.PrivateDistributionTesting.push_tensor :
∀ {A : Type u_1} [inst : Fintype A] {B : Type u_2} {C : Type u_3} {D : Type u_4}
  [inst_1 : Fintype C] [inst_2 : DecidableEq B] [inst_3 : DecidableEq D] (u : A → B) (v : C → D)
  (p : A → ℝ) (q : C → ℝ),
  DPTheory.PrivateDistributionTesting.pushLaw (Prod.map u v)
      (DPTheory.PrivateDistributionTesting.tensor p q) =
    DPTheory.PrivateDistributionTesting.tensor (DPTheory.PrivateDistributionTesting.pushLaw u p)
      (DPTheory.PrivateDistributionTesting.pushLaw v q)
```

### `DPTheory.PrivateDistributionTesting.push_ext` (`theorem`, L2159)

```lean
theorem DPTheory.PrivateDistributionTesting.push_ext :
∀ {A : Type u_1} [inst : Fintype A] (p q : A → ℝ),
  (∀ (f : A → ℝ),
      DPTheory.PrivateDistributionTesting.avg p f = DPTheory.PrivateDistributionTesting.avg q f) →
    p = q
```

### `DPTheory.PrivateDistributionTesting.push_cancel` (`theorem`, L2164)

```lean
theorem DPTheory.PrivateDistributionTesting.push_cancel :
∀ {A : Type u_1} [inst : Fintype A] [inst_1 : DecidableEq A] {B : Type u_2} [inst_2 : Fintype B]
  [inst_3 : DecidableEq B] {u : A → B} {v : B → A},
  Function.LeftInverse v u →
    ∀ (p : A → ℝ),
      DPTheory.PrivateDistributionTesting.pushLaw v
          (DPTheory.PrivateDistributionTesting.pushLaw u p) =
        p
```

### `DPTheory.PrivateDistributionTesting.recode_private` (`theorem`, L2171)

```lean
theorem DPTheory.PrivateDistributionTesting.recode_private :
∀ {A : Type u_1} {n : ℕ} [inst : DecidableEq A] {B : Type u_2} [inst_1 : DecidableEq B] (u : A → B)
  {M : (Fin n → B) → MeasureTheory.Measure Bool} {ε δ : ℝ},
  DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
    DPTheory.ProbApproxDP (fun x => M (u ∘ x)) DPTheory.HammingAdj ε δ
```

### `DPTheory.PrivateDistributionTesting.bit_inverse` (`theorem`, L2194)

```lean
theorem DPTheory.PrivateDistributionTesting.bit_inverse :
∀ {k : ℕ} (hk : 2 ≤ k),
  Function.LeftInverse DPTheory.PrivateDistributionTesting.bitRead
    (DPTheory.PrivateDistributionTesting.bitCode hk)
```

### `DPTheory.PrivateDistributionTesting.finite_closeness_lower` (`theorem`, L2197)

```lean
theorem DPTheory.PrivateDistributionTesting.finite_closeness_lower :
∀ {n k r : ℕ},
  2 ≤ k →
    ∀ {α ε δ : ℝ},
      0 ≤ α →
        α ≤ 1 / 4 →
          ε ≤ 1 →
            ∀ {M : (Fin (r + n) → Fin k) → MeasureTheory.Measure Bool},
              DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
                DPTheory.PrivateDistributionTesting.CloseAcc r n α M →
                  1 / 3 ≤ ↑n * α * (2 * ε + δ) ∧ 1 / 96 ≤ ↑n * α ^ 2
```

### `DPTheory.PrivateDistributionTesting.finite_independence_lower` (`theorem`, L2222)

```lean
theorem DPTheory.PrivateDistributionTesting.finite_independence_lower :
∀ {n k l : ℕ},
  2 ≤ k →
    2 ≤ l →
      ∀ {α ε δ : ℝ},
        0 ≤ α →
          α ≤ 1 / 4 →
            ε ≤ 1 →
              ∀ {M : (Fin n → Fin k × Fin l) → MeasureTheory.Measure Bool},
                DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
                  DPTheory.PrivateDistributionTesting.IndepAcc α M →
                    1 / 3 ≤ ↑n * (2 * α) * (2 * ε + δ) ∧ 1 / 384 ≤ ↑n * α ^ 2
```

### `DPTheory.PrivateDistributionTesting.iid_variance` (`theorem`, L2251)

```lean
theorem DPTheory.PrivateDistributionTesting.iid_variance :
∀ {A : Type u_1} [inst : Fintype A] {p : A → ℝ},
  DPTheory.PrivateDistributionTesting.Law p →
    ∀ (f : A → ℝ) (n : ℕ),
      (DPTheory.PrivateDistributionTesting.iid p n fun x =>
          (DPTheory.PrivateDistributionTesting.score f x -
              ↑n * DPTheory.PrivateDistributionTesting.avg p f) ^
            2) ≤
        ↑n * DPTheory.PrivateDistributionTesting.avg p fun a => f a ^ 2
```

### `DPTheory.PrivateDistributionTesting.gap_avg` (`theorem`, L2298)

```lean
theorem DPTheory.PrivateDistributionTesting.gap_avg :
∀ {A : Type u_1} [inst : Fintype A] {B : Type u_2} [inst_1 : DecidableEq B] (p : A → ℝ)
  (u v : A → B) (i : B),
  DPTheory.PrivateDistributionTesting.avg p (DPTheory.PrivateDistributionTesting.gap u v i) =
    DPTheory.PrivateDistributionTesting.pushLaw u p i -
      DPTheory.PrivateDistributionTesting.pushLaw v p i
```

### `DPTheory.PrivateDistributionTesting.gap_mass` (`theorem`, L2303)

```lean
theorem DPTheory.PrivateDistributionTesting.gap_mass :
∀ {A : Type u_1} {B : Type u_2} [inst : Fintype B] [inst_1 : DecidableEq B] (u v : A → B) (a : A),
  ∑ i, |DPTheory.PrivateDistributionTesting.gap u v i a| ≤ 2
```

### `DPTheory.PrivateDistributionTesting.distance_sensitivity` (`theorem`, L2310)

```lean
theorem DPTheory.PrivateDistributionTesting.distance_sensitivity :
∀ {A : Type u_1} {n : ℕ} [inst : DecidableEq A] {B : Type u_2} [inst_1 : Fintype B]
  [inst_2 : DecidableEq B] (u v : A → B) {x y : Fin n → A},
  DPTheory.HammingAdj x y →
    |DPTheory.PrivateDistributionTesting.distanceScore u v x -
          DPTheory.PrivateDistributionTesting.distanceScore u v y| ≤
      2
```

### `DPTheory.PrivateDistributionTesting.distance_mse` (`theorem`, L2330)

```lean
theorem DPTheory.PrivateDistributionTesting.distance_mse :
∀ {A : Type u_1} [inst : Fintype A] {B : Type u_2} [inst_1 : Fintype B] [inst_2 : DecidableEq B]
  {p : A → ℝ},
  DPTheory.PrivateDistributionTesting.Law p →
    ∀ (u v : A → B) (n : ℕ),
      (DPTheory.PrivateDistributionTesting.iid p n fun x =>
          (DPTheory.PrivateDistributionTesting.distanceScore u v x -
              ↑n *
                DPTheory.PrivateDistributionTesting.tv
                  (DPTheory.PrivateDistributionTesting.pushLaw u p)
                  (DPTheory.PrivateDistributionTesting.pushLaw v p)) ^
            2) ≤
        ↑(Fintype.card B) * ↑n
```

### `DPTheory.PrivateDistributionTesting.distancePMF_real` (`theorem`, L2375)

```lean
theorem DPTheory.PrivateDistributionTesting.distancePMF_real :
∀ {T : ℝ} (hT : 0 < T) (s : ℝ) (b : Bool),
  ((DPTheory.PrivateDistributionTesting.distancePMF hT s) b).toReal =
    DPTheory.PrivateDistributionTesting.coin (DPTheory.PrivateDistributionTesting.rejectProb T s) b
```

### `DPTheory.PrivateDistributionTesting.distanceTest_private` (`theorem`, L2383)

```lean
theorem DPTheory.PrivateDistributionTesting.distanceTest_private :
∀ {A : Type u_1} {n : ℕ} [inst : DecidableEq A] {B : Type u_2} [inst_1 : Fintype B]
  [inst_2 : DecidableEq B] (u v : A → B) {T ε : ℝ} (hT : 0 < T),
  0 ≤ ε →
    16 ≤ T * ε →
      DPTheory.ProbPureDP (DPTheory.PrivateDistributionTesting.distanceTest u v hT)
        DPTheory.HammingAdj ε
```

### `DPTheory.PrivateDistributionTesting.distanceTest_error` (`theorem`, L2402)

```lean
theorem DPTheory.PrivateDistributionTesting.distanceTest_error :
∀ {A : Type u_1} [inst : Fintype A] {n : ℕ} {B : Type u_2} [inst_1 : Fintype B]
  [inst_2 : DecidableEq B] {p : A → ℝ},
  DPTheory.PrivateDistributionTesting.Law p →
    ∀ (u v : A → B) {α : ℝ} (ht : 0 < ↑n * α),
      96 * ↑(Fintype.card B) ≤ ↑n * α ^ 2 →
        ∀ (b : Bool),
          (if b = true then
              DPTheory.PrivateDistributionTesting.pushLaw u p =
                DPTheory.PrivateDistributionTesting.pushLaw v p
            else
              α ≤
                DPTheory.PrivateDistributionTesting.tv
                  (DPTheory.PrivateDistributionTesting.pushLaw u p)
                  (DPTheory.PrivateDistributionTesting.pushLaw v p)) →
            DPTheory.PrivateDistributionTesting.risk p
                (DPTheory.PrivateDistributionTesting.distanceTest u v ht) b ≤
              1 / 3
```

### `DPTheory.PrivateDistributionTesting.tensor_left` (`theorem`, L2432)

```lean
theorem DPTheory.PrivateDistributionTesting.tensor_left :
∀ {A : Type u_1} [inst : Fintype A] [inst_1 : DecidableEq A] {B : Type u_2} [inst_2 : Fintype B]
  {p : A → ℝ} {q : B → ℝ},
  DPTheory.PrivateDistributionTesting.Law q →
    DPTheory.PrivateDistributionTesting.pushLaw Prod.fst
        (DPTheory.PrivateDistributionTesting.tensor p q) =
      p
```

### `DPTheory.PrivateDistributionTesting.tensor_right` (`theorem`, L2440)

```lean
theorem DPTheory.PrivateDistributionTesting.tensor_right :
∀ {A : Type u_1} [inst : Fintype A] {B : Type u_2} [inst_1 : Fintype B] [inst_2 : DecidableEq B]
  {p : A → ℝ} {q : B → ℝ},
  DPTheory.PrivateDistributionTesting.Law p →
    DPTheory.PrivateDistributionTesting.pushLaw Prod.snd
        (DPTheory.PrivateDistributionTesting.tensor p q) =
      q
```

### `DPTheory.PrivateDistributionTesting.iid_append` (`theorem`, L2448)

```lean
theorem DPTheory.PrivateDistributionTesting.iid_append :
∀ {A : Type u_1} [inst : Fintype A] {n : ℕ} (p : A → ℝ) (r : ℕ) (f : (Fin (r + n) → A) → ℝ),
  DPTheory.PrivateDistributionTesting.iid p (r + n) f =
    DPTheory.PrivateDistributionTesting.iid p r fun x =>
      DPTheory.PrivateDistributionTesting.iid p n fun y => f (Fin.append x y)
```

### `DPTheory.PrivateDistributionTesting.finite_closeness_upper` (`theorem`, L2457)

```lean
theorem DPTheory.PrivateDistributionTesting.finite_closeness_upper :
∀ {n k r : ℕ},
  n ≤ r →
    ∀ {α ε : ℝ},
      0 < α →
        0 ≤ ε →
          96 * ↑k ≤ ↑n * α ^ 2 →
            16 ≤ ↑n * α * ε →
              ∃ M,
                DPTheory.ProbPureDP M DPTheory.HammingAdj ε ∧
                  DPTheory.PrivateDistributionTesting.CloseAcc r n α M
```

### `DPTheory.PrivateDistributionTesting.finite_independence_upper` (`theorem`, L2479)

```lean
theorem DPTheory.PrivateDistributionTesting.finite_independence_upper :
∀ {n k l : ℕ} {α ε : ℝ},
  0 < α →
    0 ≤ ε →
      96 * (↑k * ↑l) ≤ ↑n * α ^ 2 →
        16 ≤ ↑n * α * ε →
          ∃ M,
            DPTheory.ProbPureDP M DPTheory.HammingAdj ε ∧
              DPTheory.PrivateDistributionTesting.IndepAcc α M
```

### `DPTheory.PrivateDistributionTesting.localRows_private` (`theorem`, L2523)

```lean
theorem DPTheory.PrivateDistributionTesting.localRows_private :
∀ {A : Type u_1} {n : ℕ} [inst : DecidableEq A] {k : ℕ} [inst_1 : NeZero k] (u v : A → Fin k)
  {e d : ℝ},
  0 ≤ e →
    0 ≤ d →
      DPTheory.ProbPureDP (DPTheory.PrivateDistributionTesting.localRows u v e d)
        DPTheory.HammingAdj (e + d)
```

### `DPTheory.PrivateDistributionTesting.localRows_map` (`theorem`, L2544)

```lean
theorem DPTheory.PrivateDistributionTesting.localRows_map :
∀ {A : Type u_1} {n : ℕ} [inst : DecidableEq A] {k : ℕ} [inst_1 : NeZero k] (u v : A → Fin k)
  {e d : ℝ},
  0 ≤ e →
    0 ≤ d →
      ∀ {Y : Type u_5} [inst_2 : MeasurableSpace Y]
        (f : (Fin n → DPTheory.PrivateDistributionTesting.ReportsPair k) → Y),
        DPTheory.ProbPureDP
          (fun x =>
            MeasureTheory.Measure.map f (DPTheory.PrivateDistributionTesting.localRows u v e d x))
          DPTheory.HammingAdj (e + d)
```

### `DPTheory.PrivateDistributionTesting.sanitized_risk` (`theorem`, L2561)

```lean
theorem DPTheory.PrivateDistributionTesting.sanitized_risk :
∀ {A : Type u_1} [inst : Fintype A] {n k : ℕ} [inst_1 : NeZero k] (p : A → ℝ) (u v : A → Fin k)
  (e d T : ℝ) (b : Bool),
  DPTheory.PrivateDistributionTesting.risk p
      (DPTheory.PrivateDistributionTesting.sanitizedTest u v e d T) b =
    DPTheory.PrivateDistributionTesting.iid (DPTheory.PrivateDistributionTesting.rowMix p u v e d) n
      fun y => if DPTheory.PrivateDistributionTesting.decideDistance T y = b then 1 else 0
```

### `DPTheory.PrivateDistributionTesting.rrWeight_law` (`theorem`, L2591)

```lean
theorem DPTheory.PrivateDistributionTesting.rrWeight_law :
∀ {k : ℕ} [inst : NeZero k] (e : ℝ) (a : Fin k),
  DPTheory.PrivateDistributionTesting.Law (DPTheory.PrivateDistributionTesting.rrWeight e a)
```

### `DPTheory.PrivateDistributionTesting.rr_marginal` (`theorem`, L2600)

```lean
theorem DPTheory.PrivateDistributionTesting.rr_marginal :
∀ {A : Type u_1} [inst : Fintype A] {k : ℕ} [inst_1 : NeZero k] {p : A → ℝ},
  DPTheory.PrivateDistributionTesting.Law p →
    ∀ (u : A → Fin k) (e : ℝ) (i : Fin k),
      ∑ a, p a * DPTheory.PrivateDistributionTesting.rrWeight e (u a) i =
        1 / (Real.exp e + ↑k - 1) +
          DPTheory.PrivateDistributionTesting.attenuation k e *
            DPTheory.PrivateDistributionTesting.pushLaw u p i
```

### `DPTheory.PrivateDistributionTesting.rowMix_stats` (`theorem`, L2615)

```lean
theorem DPTheory.PrivateDistributionTesting.rowMix_stats :
∀ {A : Type u_1} [inst : Fintype A] {k : ℕ} [inst_1 : NeZero k] {p : A → ℝ},
  DPTheory.PrivateDistributionTesting.Law p →
    ∀ (u v : A → Fin k) (e d : ℝ),
      DPTheory.PrivateDistributionTesting.Law
          (DPTheory.PrivateDistributionTesting.rowMix p u v e d) ∧
        (∀ (i : Fin k),
            DPTheory.PrivateDistributionTesting.pushLaw Prod.fst
                (DPTheory.PrivateDistributionTesting.rowMix p u v e d) i =
              1 / (Real.exp e + ↑k - 1) +
                DPTheory.PrivateDistributionTesting.attenuation k e *
                  DPTheory.PrivateDistributionTesting.pushLaw u p i) ∧
          ∀ (i : Fin k),
            DPTheory.PrivateDistributionTesting.pushLaw Prod.snd
                (DPTheory.PrivateDistributionTesting.rowMix p u v e d) i =
              1 / (Real.exp d + ↑k - 1) +
                DPTheory.PrivateDistributionTesting.attenuation k d *
                  DPTheory.PrivateDistributionTesting.pushLaw v p i
```

### `DPTheory.PrivateDistributionTesting.sanitized_error` (`theorem`, L2646)

```lean
theorem DPTheory.PrivateDistributionTesting.sanitized_error :
∀ {n k : ℕ} {p : DPTheory.PrivateDistributionTesting.ReportsPair k → ℝ},
  DPTheory.PrivateDistributionTesting.Law p →
    ∀ {α : ℝ},
      0 < ↑n * α →
        12 * ↑k ≤ ↑n * α ^ 2 →
          ∀ (b : Bool),
            (if b = true then
                DPTheory.PrivateDistributionTesting.tv
                    (DPTheory.PrivateDistributionTesting.pushLaw Prod.fst p)
                    (DPTheory.PrivateDistributionTesting.pushLaw Prod.snd p) =
                  0
              else
                α ≤
                  DPTheory.PrivateDistributionTesting.tv
                    (DPTheory.PrivateDistributionTesting.pushLaw Prod.fst p)
                    (DPTheory.PrivateDistributionTesting.pushLaw Prod.snd p)) →
              (DPTheory.PrivateDistributionTesting.iid p n fun y =>
                  if DPTheory.PrivateDistributionTesting.decideDistance (↑n * α) y = b then 1
                  else 0) ≤
                1 / 3
```

### `DPTheory.PrivateDistributionTesting.attenuation_pos` (`theorem`, L2681)

```lean
theorem DPTheory.PrivateDistributionTesting.attenuation_pos :
∀ {k : ℕ} {e : ℝ}, 0 < e → 0 < DPTheory.PrivateDistributionTesting.attenuation k e
```

### `DPTheory.PrivateDistributionTesting.sanitized_tv` (`theorem`, L2686)

```lean
theorem DPTheory.PrivateDistributionTesting.sanitized_tv :
∀ {A : Type u_1} [inst : Fintype A] {k : ℕ} [inst_1 : NeZero k] {p : A → ℝ},
  DPTheory.PrivateDistributionTesting.Law p →
    ∀ (u v : A → Fin k) {e : ℝ},
      0 < e →
        DPTheory.PrivateDistributionTesting.tv
            (DPTheory.PrivateDistributionTesting.pushLaw Prod.fst
              (DPTheory.PrivateDistributionTesting.rowMix p u v e e))
            (DPTheory.PrivateDistributionTesting.pushLaw Prod.snd
              (DPTheory.PrivateDistributionTesting.rowMix p u v e e)) =
          DPTheory.PrivateDistributionTesting.attenuation k e *
            DPTheory.PrivateDistributionTesting.tv (DPTheory.PrivateDistributionTesting.pushLaw u p)
              (DPTheory.PrivateDistributionTesting.pushLaw v p)
```

### `DPTheory.PrivateDistributionTesting.sanitized_uniform_tv` (`theorem`, L2697)

```lean
theorem DPTheory.PrivateDistributionTesting.sanitized_uniform_tv :
∀ {A : Type u_1} [inst : Fintype A] {k : ℕ} [inst_1 : NeZero k] {p : A → ℝ},
  DPTheory.PrivateDistributionTesting.Law p →
    ∀ (u v : A → Fin k) {e : ℝ},
      0 < e →
        DPTheory.PrivateDistributionTesting.tv
            (DPTheory.PrivateDistributionTesting.pushLaw Prod.fst
              (DPTheory.PrivateDistributionTesting.rowMix p u v e 0))
            (DPTheory.PrivateDistributionTesting.pushLaw Prod.snd
              (DPTheory.PrivateDistributionTesting.rowMix p u v e 0)) =
          DPTheory.PrivateDistributionTesting.attenuation k e *
            DPTheory.PrivateDistributionTesting.tv (DPTheory.PrivateDistributionTesting.pushLaw u p)
              (DPTheory.PrivateDistributionTesting.flat k)
```

### `DPTheory.PrivateDistributionTesting.counts_final` (`theorem`, L2721)

```lean
theorem DPTheory.PrivateDistributionTesting.counts_final :
∀ {n k : ℕ} (T : ℝ) (y : Fin n → DPTheory.PrivateDistributionTesting.ReportsPair k),
  DPTheory.PrivateDistributionTesting.decideDistance T y =
    decide
      (T / 2 ≤
        (∑ i, |DPTheory.PrivateDistributionTesting.reportCounts Finset.univ Finset.univ y i|) / 2)
```

### `DPTheory.PrivateDistributionTesting.finiteView_private` (`theorem`, L2732)

```lean
theorem DPTheory.PrivateDistributionTesting.finiteView_private :
∀ {n k : ℕ} [inst : NeZero k] {e : ℝ},
  0 ≤ e →
    ∀ (T : ℝ) (H K : Finset (Fin n)),
      DPTheory.ProbPureDP (DPTheory.PrivateDistributionTesting.finiteView e T H K)
        DPTheory.HammingAdj (e + e)
```

### `DPTheory.PrivateDistributionTesting.finiteView_final` (`theorem`, L2737)

```lean
theorem DPTheory.PrivateDistributionTesting.finiteView_final :
∀ {n k : ℕ} [inst : NeZero k] (e T : ℝ) (H K : Finset (Fin n)) (x : Fin (n + n) → Fin k),
  MeasureTheory.Measure.map Prod.snd (DPTheory.PrivateDistributionTesting.finiteView e T H K x) =
    DPTheory.PrivateDistributionTesting.finiteClose n e T x
```

### `DPTheory.PrivateDistributionTesting.finiteShuffle_private` (`theorem`, L2746)

```lean
theorem DPTheory.PrivateDistributionTesting.finiteShuffle_private :
∀ {n k : ℕ} [inst : NeZero k] {e : ℝ},
  0 ≤ e →
    ∀ (H K : Finset (Fin n)),
      DPTheory.ProbPureDP (DPTheory.PrivateDistributionTesting.finiteShuffle e H K)
        DPTheory.HammingAdj (e + e)
```

### `DPTheory.PrivateDistributionTesting.finite_pan_closeness_upper` (`theorem`, L2752)

```lean
theorem DPTheory.PrivateDistributionTesting.finite_pan_closeness_upper :
∀ {n k : ℕ} [inst : NeZero k] {α e : ℝ},
  0 < α →
    0 < e →
      12 * ↑k ≤ ↑n * (DPTheory.PrivateDistributionTesting.attenuation k e * α) ^ 2 →
        DPTheory.PrivateDistributionTesting.CloseAcc n n α
          (DPTheory.PrivateDistributionTesting.finiteClose n e
            (↑n * (DPTheory.PrivateDistributionTesting.attenuation k e * α)))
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

### `DPTheory.PrivateDistributionTesting.mask_adj` (`theorem`, L2836)

```lean
theorem DPTheory.PrivateDistributionTesting.mask_adj :
∀ {A : Type u_1} {n : ℕ} [inst : DecidableEq A] (H : Finset (Fin n)) (d : Fin n → A)
  {x y : Fin n → A},
  DPTheory.HammingAdj x y →
    DPTheory.HammingAdj (DPTheory.PrivateDistributionTesting.maskUsers H d x)
      (DPTheory.PrivateDistributionTesting.maskUsers H d y)
```

### `DPTheory.PrivateDistributionTesting.shuffle_cut_private` (`theorem`, L2847)

```lean
theorem DPTheory.PrivateDistributionTesting.shuffle_cut_private :
∀ {A : Type u_1} {n : ℕ} [inst : DecidableEq A] {S : Type u_5} [inst_1 : MeasurableSpace S]
  (R : Finset (Fin (2 * n)) → (Fin (2 * n) → A) → MeasureTheory.Measure S) {ε δ γ : ℝ},
  (∀ (H : Finset (Fin (2 * n))),
      ⌈2 * γ * ↑n⌉₊ ≤ H.card → DPTheory.ProbApproxDP (R H) DPTheory.HammingAdj ε δ) →
    ∀ (d : Fin (2 * n) → A) (H : Finset (Fin (2 * n))),
      ⌈2 * γ * ↑n⌉₊ ≤ H.card →
        ⌈2 * γ * ↑n⌉₊ ≤ Hᶜ.card →
          ∀ (f : S × S → Bool),
            Measurable f →
              DPTheory.ProbApproxDP
                (fun x =>
                  MeasureTheory.Measure.map (fun z => (z.1, f z))
                    ((R H (DPTheory.PrivateDistributionTesting.maskUsers H d x)).prod
                      (R Hᶜ (DPTheory.PrivateDistributionTesting.maskUsers Hᶜ d x))))
                DPTheory.HammingAdj ε δ
```

### `DPTheory.PrivateDistributionTesting.shuffle_capacity` (`theorem`, L2885)

```lean
theorem DPTheory.PrivateDistributionTesting.shuffle_capacity :
∀ {n : ℕ} {γ : ℝ},
  0 ≤ γ →
    2 ≤ (1 - 2 * γ) * ↑n →
      (1 - 2 * γ) * ↑n ≤ ↑(DPTheory.PrivateDistributionTesting.streamSlots n γ) ∧
        ∀ τ ≤ DPTheory.PrivateDistributionTesting.streamSlots n γ,
          ∃ H, H.card = ⌈2 * γ * ↑n⌉₊ + τ ∧ ⌈2 * γ * ↑n⌉₊ ≤ Hᶜ.card
```

### `DPTheory.PrivateDistributionTesting.baseline_law` (`theorem`, L2911)

```lean
theorem DPTheory.PrivateDistributionTesting.baseline_law :
∀ {m : ℕ},
  0 < m →
    ∀ (t : ℕ),
      DPTheory.PrivateDistributionTesting.Law (DPTheory.PrivateDistributionTesting.baseline m t)
```

### `DPTheory.PrivateDistributionTesting.paninski_expansion` (`theorem`, L2916)

```lean
theorem DPTheory.PrivateDistributionTesting.paninski_expansion :
∀ {m : ℕ} (t : ℕ) (α : ℝ) (z : DPTheory.PrivateDistributionTesting.Signs m)
  (f : DPTheory.PrivateDistributionTesting.Alphabet m t → ℝ),
  DPTheory.PrivateDistributionTesting.avg (DPTheory.PrivateDistributionTesting.paninski t α z) f -
      DPTheory.PrivateDistributionTesting.avg (DPTheory.PrivateDistributionTesting.baseline m t) f =
    ∑ i, α / ↑m * (f (Sum.inl (i, z i)) - f (Sum.inl (i, !z i)))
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

### `DPTheory.PrivateDistributionTesting.rejection_oscillation` (`theorem`, L2996)

```lean
theorem DPTheory.PrivateDistributionTesting.rejection_oscillation :
∀ {A : Type u_1} {n : ℕ} [inst : DecidableEq A] {M : (Fin n → A) → MeasureTheory.Measure Bool}
  {ε δ : ℝ},
  DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
    ε ≤ 1 →
      ∀ (x y : Fin n → A),
        DPTheory.HammingAdj x y → (M x).real {true} - (M y).real {true} ≤ 2 * ε + δ
```

### `DPTheory.PrivateDistributionTesting.iid_sum_family` (`theorem`, L3014)

```lean
theorem DPTheory.PrivateDistributionTesting.iid_sum_family :
∀ {A : Type u_1} [inst : Fintype A] {n : ℕ} {B : Type u_2} [inst_1 : Fintype B] (p : A → ℝ)
  (f : B → (Fin n → A) → ℝ),
  (DPTheory.PrivateDistributionTesting.iid p n fun x => ∑ z, f z x) =
    ∑ z, DPTheory.PrivateDistributionTesting.iid p n (f z)
```

### `DPTheory.PrivateDistributionTesting.mixture_second_lower` (`theorem`, L3020)

```lean
theorem DPTheory.PrivateDistributionTesting.mixture_second_lower :
∀ {A : Type u_1} [inst : Fintype A] {n : ℕ} {B : Type u_2} [inst_1 : Fintype B] {p : A → ℝ},
  DPTheory.PrivateDistributionTesting.Law p →
    ∀ (q : B → A → ℝ),
      (∀ (z : B), DPTheory.PrivateDistributionTesting.Law (q z)) →
        ∀ (L : B → A → ℝ),
          (∀ (z : B) (a : A), p a * L z a = q z a) →
            ∀ {F : (Fin n → A) → ℝ},
              (∀ (x : Fin n → A), 0 ≤ F x ∧ F x ≤ 1) →
                (∀ (z : B),
                    1 / 3 ≤
                      DPTheory.PrivateDistributionTesting.iid (q z) n F -
                        DPTheory.PrivateDistributionTesting.iid p n F) →
                  13 / 12 * ↑(Fintype.card B) ^ 2 ≤ ∑ z, ∑ w, (∑ a, p a * (L z a * L w a)) ^ n
```

### `DPTheory.PrivateDistributionTesting.sign_mgf` (`theorem`, L3067)

```lean
theorem DPTheory.PrivateDistributionTesting.sign_mgf :
∀ {m : ℕ} (z : DPTheory.PrivateDistributionTesting.Signs m) (x : ℝ),
  ∑ w, Real.exp (x * ∑ i, DPTheory.PrivateDistributionTesting.signMatch (z i) (w i)) ≤
    ↑(Fintype.card (DPTheory.PrivateDistributionTesting.Signs m)) * Real.exp (↑m * (x ^ 2 / 2))
```

### `DPTheory.PrivateDistributionTesting.ratio_cross` (`theorem`, L3082)

```lean
theorem DPTheory.PrivateDistributionTesting.ratio_cross :
∀ {m : ℕ},
  0 < m →
    ∀ (t : ℕ) (α : ℝ) (z w : DPTheory.PrivateDistributionTesting.Signs m),
      ∑ a,
          DPTheory.PrivateDistributionTesting.baseline m t a *
            (DPTheory.PrivateDistributionTesting.ratio t α z a *
              DPTheory.PrivateDistributionTesting.ratio t α w a) =
        1 +
          2 * (2 * ↑m + ↑t) * (α / ↑m) ^ 2 *
            ∑ i, DPTheory.PrivateDistributionTesting.signMatch (z i) (w i)
```

### `DPTheory.PrivateDistributionTesting.paninski_sampling` (`theorem`, L3100)

```lean
theorem DPTheory.PrivateDistributionTesting.paninski_sampling :
∀ {n m t : ℕ},
  0 < m →
    t ≤ 1 →
      ∀ {α : ℝ},
        (∀ (z : DPTheory.PrivateDistributionTesting.Signs m),
            DPTheory.PrivateDistributionTesting.Law
              (DPTheory.PrivateDistributionTesting.paninski t α z)) →
          ∀ {F : (Fin n → DPTheory.PrivateDistributionTesting.Alphabet m t) → ℝ},
            (∀ (x : Fin n → DPTheory.PrivateDistributionTesting.Alphabet m t), 0 ≤ F x ∧ F x ≤ 1) →
              (∀ (z : DPTheory.PrivateDistributionTesting.Signs m),
                  1 / 3 ≤
                    DPTheory.PrivateDistributionTesting.iid
                        (DPTheory.PrivateDistributionTesting.paninski t α z) n F -
                      DPTheory.PrivateDistributionTesting.iid
                        (DPTheory.PrivateDistributionTesting.baseline m t) n F) →
                ↑m ≤ 432 * ↑n ^ 2 * α ^ 4
```

### `DPTheory.PrivateDistributionTesting.iid_probability` (`theorem`, L3145)

```lean
theorem DPTheory.PrivateDistributionTesting.iid_probability :
∀ {A : Type u_1} [inst : Fintype A] {n : ℕ} {p : A → ℝ},
  DPTheory.PrivateDistributionTesting.Law p →
    ∀ {f : (Fin n → A) → ℝ},
      (∀ (x : Fin n → A), 0 ≤ f x ∧ f x ≤ 1) →
        0 ≤ DPTheory.PrivateDistributionTesting.iid p n f ∧
          DPTheory.PrivateDistributionTesting.iid p n f ≤ 1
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

### `DPTheory.PrivateDistributionTesting.finite_uniformity_dimension_lower` (`theorem`, L3195)

```lean
theorem DPTheory.PrivateDistributionTesting.finite_uniformity_dimension_lower :
∀ {n k : ℕ},
  2 ≤ k →
    ∀ {α ε δ : ℝ},
      0 ≤ α →
        α ≤ 1 / 4 →
          ε ≤ 1 →
            ∀ {M : (Fin n → Fin k) → MeasureTheory.Measure Bool},
              DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
                DPTheory.PrivateDistributionTesting.risk
                      (DPTheory.PrivateDistributionTesting.flat k) M true ≤
                    1 / 3 →
                  (∀ (p : Fin k → ℝ),
                      DPTheory.PrivateDistributionTesting.Law p →
                        α ≤
                            DPTheory.PrivateDistributionTesting.tv p
                              (DPTheory.PrivateDistributionTesting.flat k) →
                          DPTheory.PrivateDistributionTesting.risk p M false ≤ 1 / 3) →
                    ↑k ≤ 9 * ↑n ^ 2 * α ^ 2 * (2 * ε + δ) ∧ ↑k ≤ 1296 * ↑n ^ 2 * α ^ 4
```

### `DPTheory.PrivateDistributionTesting.flat_law` (`theorem`, L3210)

```lean
theorem DPTheory.PrivateDistributionTesting.flat_law :
∀ {k : ℕ},
  0 < k → DPTheory.PrivateDistributionTesting.Law (DPTheory.PrivateDistributionTesting.flat k)
```

### `DPTheory.PrivateDistributionTesting.iid_swap` (`theorem`, L3215)

```lean
theorem DPTheory.PrivateDistributionTesting.iid_swap :
∀ {A : Type u_1} [inst : Fintype A] {n r : ℕ} (p q : A → ℝ) (F : (Fin r → A) → (Fin n → A) → ℝ),
  (DPTheory.PrivateDistributionTesting.iid p r fun x =>
      DPTheory.PrivateDistributionTesting.iid q n (F x)) =
    DPTheory.PrivateDistributionTesting.iid q n fun y =>
      DPTheory.PrivateDistributionTesting.iid p r fun x => F x y
```

### `DPTheory.PrivateDistributionTesting.finite_closeness_dimension_lower` (`theorem`, L3222)

```lean
theorem DPTheory.PrivateDistributionTesting.finite_closeness_dimension_lower :
∀ {n k r : ℕ},
  2 ≤ k →
    ∀ {α ε δ : ℝ},
      0 ≤ α →
        α ≤ 1 / 4 →
          ε ≤ 1 →
            ∀ {M : (Fin (r + n) → Fin k) → MeasureTheory.Measure Bool},
              DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
                DPTheory.PrivateDistributionTesting.CloseAcc r n α M →
                  ↑k ≤ 9 * ↑n ^ 2 * α ^ 2 * (2 * ε + δ) ∧ ↑k ≤ 1296 * ↑n ^ 2 * α ^ 4
```

### `DPTheory.PrivateDistributionTesting.finite_summary_lower` (`theorem`, L3258)

```lean
theorem DPTheory.PrivateDistributionTesting.finite_summary_lower :
∀ {n : ℕ} {S : Type u_5} [inst : MeasurableSpace S] {k r : ℕ},
  2 ≤ k →
    ∀ {α ε δ : ℝ},
      0 ≤ α →
        α ≤ 1 / 4 →
          ε ≤ 1 →
            ∀ {M : (Fin (r + n) → Fin k) → MeasureTheory.Measure S},
              DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
                ∀ {f : S → Bool},
                  Measurable f →
                    (DPTheory.PrivateDistributionTesting.CloseAcc r n α fun x =>
                        MeasureTheory.Measure.map f (M x)) →
                      (↑k ≤ 9 * ↑n ^ 2 * α ^ 2 * (2 * ε + δ) ∧ ↑k ≤ 1296 * ↑n ^ 2 * α ^ 4) ∧
                        1 / 3 ≤ ↑n * α * (2 * ε + δ) ∧ 1 / 96 ≤ ↑n * α ^ 2
```

### `DPTheory.PrivateDistributionTesting.blend_law` (`theorem`, L3276)

```lean
theorem DPTheory.PrivateDistributionTesting.blend_law :
∀ {A : Type u_1} [inst : Fintype A] {p q : A → ℝ},
  DPTheory.PrivateDistributionTesting.Law p →
    DPTheory.PrivateDistributionTesting.Law q →
      ∀ {θ : ℝ},
        0 ≤ θ →
          θ ≤ 1 →
            DPTheory.PrivateDistributionTesting.Law
              (DPTheory.PrivateDistributionTesting.blend θ p q)
```

### `DPTheory.PrivateDistributionTesting.blend_tv` (`theorem`, L3283)

```lean
theorem DPTheory.PrivateDistributionTesting.blend_tv :
∀ {A : Type u_1} [inst : Fintype A] (p q : A → ℝ) {θ : ℝ},
  0 ≤ θ →
    DPTheory.PrivateDistributionTesting.tv (DPTheory.PrivateDistributionTesting.blend θ p q) q =
      θ * DPTheory.PrivateDistributionTesting.tv p q
```

### `DPTheory.PrivateDistributionTesting.uncap_expectation` (`theorem`, L3296)

```lean
theorem DPTheory.PrivateDistributionTesting.uncap_expectation :
∀ {A : Type u_1} [inst : Fintype A] {n : ℕ} (p q : A → ℝ) (θ : ℝ) (f : (Fin n → A) → ℝ),
  (DPTheory.PrivateDistributionTesting.iid (DPTheory.PrivateDistributionTesting.coin θ) n fun z =>
      DPTheory.PrivateDistributionTesting.maskedAvg p q n z f) =
    DPTheory.PrivateDistributionTesting.iid (DPTheory.PrivateDistributionTesting.blend θ p q) n f
```

### `DPTheory.PrivateDistributionTesting.masked_nonneg` (`theorem`, L3327)

```lean
theorem DPTheory.PrivateDistributionTesting.masked_nonneg :
∀ {A : Type u_1} [inst : Fintype A] {n : ℕ} {p q : A → ℝ},
  DPTheory.PrivateDistributionTesting.Law p →
    DPTheory.PrivateDistributionTesting.Law q →
      ∀ (z : Fin n → Bool) {f : (Fin n → A) → ℝ},
        (∀ (x : Fin n → A), 0 ≤ f x) → 0 ≤ DPTheory.PrivateDistributionTesting.maskedAvg p q n z f
```

### `DPTheory.PrivateDistributionTesting.shuffle_capped_error` (`theorem`, L3339)

```lean
theorem DPTheory.PrivateDistributionTesting.shuffle_capped_error :
∀ {A : Type u_1} [inst : Fintype A] {n : ℕ} {p q : A → ℝ},
  DPTheory.PrivateDistributionTesting.Law p →
    DPTheory.PrivateDistributionTesting.Law q →
      ∀ {θ : ℝ},
        0 < θ →
          θ ≤ 1 / 2 →
            10 ≤ ↑n * θ ^ 2 →
              ∀ {m : ℕ},
                2 * θ * ↑n ≤ ↑m →
                  ∀ (M : (Fin (n + n) → A) → MeasureTheory.Measure Bool) (b : Bool),
                    DPTheory.PrivateDistributionTesting.cappedRisk p q θ m M b -
                        DPTheory.PrivateDistributionTesting.pairRisk
                          (DPTheory.PrivateDistributionTesting.blend θ p q) q M b ≤
                      if b = true then 0 else 1 / 12
```

### `DPTheory.PrivateDistributionTesting.private_regime_size` (`theorem`, L3383)

```lean
theorem DPTheory.PrivateDistributionTesting.private_regime_size :
∀ {n : ℕ} {d α ε : ℝ}, 0 ≤ d → 0 < ε → 6 * d * ε ≤ α → 16 ≤ ↑n * α * ε → 96 * d ≤ ↑n * α ^ 2
```

### `DPTheory.PrivateDistributionTesting.closeness_private_regime` (`theorem`, L3390)

```lean
theorem DPTheory.PrivateDistributionTesting.closeness_private_regime :
∀ {n k r : ℕ},
  2 ≤ k →
    n ≤ r →
      ∀ {α ε δ : ℝ},
        0 < α →
          α ≤ 1 / 4 →
            0 < ε →
              6 * ↑k * ε ≤ α →
                δ ≤ ε / 20 →
                  (16 ≤ ↑n * α * ε →
                      ∃ M,
                        DPTheory.ProbPureDP M DPTheory.HammingAdj ε ∧
                          DPTheory.PrivateDistributionTesting.CloseAcc r n α M) ∧
                    ∀ (M : (Fin (r + n) → Fin k) → MeasureTheory.Measure Bool),
                      DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
                        DPTheory.PrivateDistributionTesting.CloseAcc r n α M → 1 / 7 ≤ ↑n * α * ε
```

### `DPTheory.PrivateDistributionTesting.independence_private_regime` (`theorem`, L3404)

```lean
theorem DPTheory.PrivateDistributionTesting.independence_private_regime :
∀ {n k l : ℕ},
  2 ≤ k →
    2 ≤ l →
      ∀ {α ε δ : ℝ},
        0 < α →
          α ≤ 1 / 4 →
            0 < ε →
              6 * (↑k * ↑l) * ε ≤ α →
                δ ≤ ε / 20 →
                  (16 ≤ ↑n * α * ε →
                      ∃ M,
                        DPTheory.ProbPureDP M DPTheory.HammingAdj ε ∧
                          DPTheory.PrivateDistributionTesting.IndepAcc α M) ∧
                    ∀ (M : (Fin n → Fin k × Fin l) → MeasureTheory.Measure Bool),
                      DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
                        DPTheory.PrivateDistributionTesting.IndepAcc α M → 1 / 14 ≤ ↑n * α * ε
```

### `DPTheory.PrivateDistributionTesting.shuffle_reduction_utility` (`theorem`, L3420)

```lean
theorem DPTheory.PrivateDistributionTesting.shuffle_reduction_utility :
∀ {A : Type u_1} [inst : Fintype A] {n : ℕ} {γ α : ℝ},
  0 ≤ γ →
    γ < 1 / 2 →
      10 ≤ ↑n * ((1 - 2 * γ) / 2) ^ 2 →
        ∀ {M : (Fin (n + n) → A) → MeasureTheory.Measure Bool},
          DPTheory.PrivateDistributionTesting.CloseAcc n n α M →
            ∀ {p q : A → ℝ},
              DPTheory.PrivateDistributionTesting.Law p →
                DPTheory.PrivateDistributionTesting.Law q →
                  α ≤ (1 - 2 * γ) / 2 * DPTheory.PrivateDistributionTesting.tv p q →
                    DPTheory.PrivateDistributionTesting.cappedRisk q q ((1 - 2 * γ) / 2)
                          (DPTheory.PrivateDistributionTesting.streamSlots n γ) M true ≤
                        1 / 3 ∧
                      DPTheory.PrivateDistributionTesting.cappedRisk p q ((1 - 2 * γ) / 2)
                          (DPTheory.PrivateDistributionTesting.streamSlots n γ) M false ≤
                        5 / 12
```

### `DPTheory.PrivateDistributionTesting.finiteShuffle_final` (`theorem`, L3453)

```lean
theorem DPTheory.PrivateDistributionTesting.finiteShuffle_final :
∀ {n k : ℕ} [inst : NeZero k] (e T : ℝ) (x : Fin (n + n) → Fin k),
  MeasureTheory.Measure.map (DPTheory.PrivateDistributionTesting.shuffleDecision T)
      (DPTheory.PrivateDistributionTesting.finiteShuffle e Finset.univ Finset.univ x) =
    DPTheory.PrivateDistributionTesting.finiteClose n e T x
```

### `DPTheory.PrivateDistributionTesting.board_apply` (`theorem`, L3491)

```lean
theorem DPTheory.PrivateDistributionTesting.board_apply :
∀ {a b m : ℕ} (e : Fin a × Fin b ≃ Fin m) (p : DPTheory.PrivateDistributionTesting.Alphabet m 0 → ℝ)
  (i : Fin a) (r : Bool) (j : Fin b) (s : Bool),
  DPTheory.PrivateDistributionTesting.boardLaw e p ((i, r), j, s) =
    p (Sum.inl (e (i, j), r ^^ s)) * (1 / 2)
```

### `DPTheory.PrivateDistributionTesting.sideFlat_law` (`theorem`, L3500)

```lean
theorem DPTheory.PrivateDistributionTesting.sideFlat_law :
∀ {a : ℕ},
  0 < a → DPTheory.PrivateDistributionTesting.Law (DPTheory.PrivateDistributionTesting.sideFlat a)
```

### `DPTheory.PrivateDistributionTesting.board_null` (`theorem`, L3505)

```lean
theorem DPTheory.PrivateDistributionTesting.board_null :
∀ {a b m : ℕ} (e : Fin a × Fin b ≃ Fin m),
  DPTheory.PrivateDistributionTesting.boardLaw e
      (DPTheory.PrivateDistributionTesting.baseline m 0) =
    DPTheory.PrivateDistributionTesting.tensor (DPTheory.PrivateDistributionTesting.sideFlat a)
      (DPTheory.PrivateDistributionTesting.sideFlat b)
```

### `DPTheory.PrivateDistributionTesting.board_marginals` (`theorem`, L3514)

```lean
theorem DPTheory.PrivateDistributionTesting.board_marginals :
∀ {a b m : ℕ} (e : Fin a × Fin b ≃ Fin m) (z : DPTheory.PrivateDistributionTesting.Signs m) (α : ℝ),
  DPTheory.PrivateDistributionTesting.pushLaw Prod.fst
        (DPTheory.PrivateDistributionTesting.boardLaw e
          (DPTheory.PrivateDistributionTesting.paninski 0 α z)) =
      DPTheory.PrivateDistributionTesting.pushLaw Prod.fst
        (DPTheory.PrivateDistributionTesting.boardLaw e
          (DPTheory.PrivateDistributionTesting.baseline m 0)) ∧
    DPTheory.PrivateDistributionTesting.pushLaw Prod.snd
        (DPTheory.PrivateDistributionTesting.boardLaw e
          (DPTheory.PrivateDistributionTesting.paninski 0 α z)) =
      DPTheory.PrivateDistributionTesting.pushLaw Prod.snd
        (DPTheory.PrivateDistributionTesting.boardLaw e
          (DPTheory.PrivateDistributionTesting.baseline m 0))
```

### `DPTheory.PrivateDistributionTesting.tv_tri` (`theorem`, L3543)

```lean
theorem DPTheory.PrivateDistributionTesting.tv_tri :
∀ {A : Type u_1} [inst : Fintype A] (p q r : A → ℝ),
  DPTheory.PrivateDistributionTesting.tv p r ≤
    DPTheory.PrivateDistributionTesting.tv p q + DPTheory.PrivateDistributionTesting.tv q r
```

### `DPTheory.PrivateDistributionTesting.tensor_tv` (`theorem`, L3549)

```lean
theorem DPTheory.PrivateDistributionTesting.tensor_tv :
∀ {A : Type u_1} [inst : Fintype A] {B : Type u_2} [inst_1 : Fintype B] {p u : A → ℝ} {q v : B → ℝ},
  DPTheory.PrivateDistributionTesting.Law u →
    DPTheory.PrivateDistributionTesting.Law q →
      DPTheory.PrivateDistributionTesting.tv (DPTheory.PrivateDistributionTesting.tensor p q)
          (DPTheory.PrivateDistributionTesting.tensor u v) ≤
        DPTheory.PrivateDistributionTesting.tv p u + DPTheory.PrivateDistributionTesting.tv q v
```

### `DPTheory.PrivateDistributionTesting.board_far` (`theorem`, L3559)

```lean
theorem DPTheory.PrivateDistributionTesting.board_far :
∀ {a b m : ℕ},
  0 < a →
    0 < b →
      0 < m →
        ∀ (e : Fin a × Fin b ≃ Fin m) (z : DPTheory.PrivateDistributionTesting.Signs m) {α : ℝ},
          0 ≤ α →
            ∀ {p : DPTheory.PrivateDistributionTesting.Side a → ℝ}
              {q : DPTheory.PrivateDistributionTesting.Side b → ℝ},
              DPTheory.PrivateDistributionTesting.Law p →
                DPTheory.PrivateDistributionTesting.Law q →
                  α ≤
                    DPTheory.PrivateDistributionTesting.tv
                      (DPTheory.PrivateDistributionTesting.boardLaw e
                        (DPTheory.PrivateDistributionTesting.paninski 0 (3 * α) z))
                      (DPTheory.PrivateDistributionTesting.tensor p q)
```

### `DPTheory.PrivateDistributionTesting.iid_tensor` (`theorem`, L3593)

```lean
theorem DPTheory.PrivateDistributionTesting.iid_tensor :
∀ {A : Type u_1} [inst : Fintype A] {n : ℕ} {B : Type u_2} [inst_1 : Fintype B] (p : A → ℝ)
  (q : B → ℝ) (f : (Fin n → A × B) → ℝ),
  DPTheory.PrivateDistributionTesting.iid (DPTheory.PrivateDistributionTesting.tensor p q) n f =
    DPTheory.PrivateDistributionTesting.iid p n fun x =>
      DPTheory.PrivateDistributionTesting.iid q n fun y => f fun i => (x i, y i)
```

### `DPTheory.PrivateDistributionTesting.board_lower` (`theorem`, L3605)

```lean
theorem DPTheory.PrivateDistributionTesting.board_lower :
∀ {n a b m : ℕ},
  0 < a →
    0 < b →
      0 < m →
        ∀ (e : Fin a × Fin b ≃ Fin m) {α ε δ : ℝ},
          0 ≤ α →
            α ≤ 1 / 6 →
              ε ≤ 1 →
                ∀
                  {M :
                    (Fin n → DPTheory.PrivateDistributionTesting.Board a b) →
                      MeasureTheory.Measure Bool},
                  DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
                    DPTheory.PrivateDistributionTesting.IndepAcc α M →
                      ↑m ≤ 27 * ↑n ^ 2 * α ^ 2 * (2 * ε + δ) ∧ ↑m ≤ 34992 * ↑n ^ 2 * α ^ 4
```

### `DPTheory.PrivateDistributionTesting.side_embedding` (`theorem`, L3651)

```lean
theorem DPTheory.PrivateDistributionTesting.side_embedding :
∀ {k : ℕ}, 2 ≤ k → ∃ u v, Function.LeftInverse v u
```

### `DPTheory.PrivateDistributionTesting.finite_independence_dimension_lower` (`theorem`, L3658)

```lean
theorem DPTheory.PrivateDistributionTesting.finite_independence_dimension_lower :
∀ {n k l : ℕ},
  2 ≤ k →
    2 ≤ l →
      ∀ {α ε δ : ℝ},
        0 ≤ α →
          α ≤ 1 / 6 →
            ε ≤ 1 →
              ∀ {M : (Fin n → Fin k × Fin l) → MeasureTheory.Measure Bool},
                DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
                  DPTheory.PrivateDistributionTesting.IndepAcc α M →
                    ↑k * ↑l ≤ 243 * ↑n ^ 2 * α ^ 2 * (2 * ε + δ) ∧ ↑k * ↑l ≤ 314928 * ↑n ^ 2 * α ^ 4
```

### `DPTheory.PrivateDistributionTesting.probability_trivial_budget` (`theorem`, L3693)

```lean
theorem DPTheory.PrivateDistributionTesting.probability_trivial_budget :
∀ {A : Type u_1} {n : ℕ} [inst : DecidableEq A] {M : (Fin n → A) → MeasureTheory.Measure Bool},
  (∀ (x : Fin n → A), MeasureTheory.IsProbabilityMeasure (M x)) →
    DPTheory.ProbApproxDP M DPTheory.HammingAdj 0 1
```

### `DPTheory.PrivateDistributionTesting.finite_closeness_sampling_lower` (`theorem`, L3700)

```lean
theorem DPTheory.PrivateDistributionTesting.finite_closeness_sampling_lower :
∀ {n k r : ℕ},
  2 ≤ k →
    ∀ {α : ℝ},
      0 ≤ α →
        α ≤ 1 / 4 →
          ∀ {M : (Fin (r + n) → Fin k) → MeasureTheory.Measure Bool},
            (∀ (x : Fin (r + n) → Fin k), MeasureTheory.IsProbabilityMeasure (M x)) →
              DPTheory.PrivateDistributionTesting.CloseAcc r n α M → ↑k ≤ 1296 * ↑n ^ 2 * α ^ 4
```

### `DPTheory.PrivateDistributionTesting.finite_independence_sampling_lower` (`theorem`, L3706)

```lean
theorem DPTheory.PrivateDistributionTesting.finite_independence_sampling_lower :
∀ {n k l : ℕ},
  2 ≤ k →
    2 ≤ l →
      ∀ {α : ℝ},
        0 ≤ α →
          α ≤ 1 / 6 →
            ∀ {M : (Fin n → Fin k × Fin l) → MeasureTheory.Measure Bool},
              (∀ (x : Fin n → Fin k × Fin l), MeasureTheory.IsProbabilityMeasure (M x)) →
                DPTheory.PrivateDistributionTesting.IndepAcc α M → ↑k * ↑l ≤ 314928 * ↑n ^ 2 * α ^ 4
```

### `DPTheory.PrivateDistributionTesting.posterior_young` (`theorem`, L3718)

```lean
theorem DPTheory.PrivateDistributionTesting.posterior_young :
∀ {A : Type u_1} [inst : Fintype A] {n : ℕ} {S : Type u_5} [inst_1 : MeasurableSpace S] {p : A → ℝ},
  DPTheory.PrivateDistributionTesting.Law p →
    ∀ {M : (Fin n → A) → MeasureTheory.Measure S},
      (∀ (x : Fin n → A), MeasureTheory.IsProbabilityMeasure (M x)) →
        ∀ {g u : S → ℝ},
          Measurable g →
            Measurable u →
              (∀ (s : S), |g s| ≤ 1) →
                (∀ (s : S), |u s| ≤ 1) →
                  ∀ (τ : ℝ),
                    (2 * τ * DPTheory.PrivateDistributionTesting.observe p M fun s => g s * u s) ≤
                      (DPTheory.PrivateDistributionTesting.observe p M fun s => g s ^ 2) + τ ^ 2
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

## 5. Index of Remaining Public Declarations (0)

_None._
