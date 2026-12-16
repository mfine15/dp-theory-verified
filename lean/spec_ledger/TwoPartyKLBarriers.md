# Kernel SpecAudit Ledger: `TwoPartyKLBarriers.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/TwoPartyKLBarriers.lean` |
| Module | `DPTheory.Papers.TwoPartyKLBarriers` |
| SHA-256 | `a0e58df59869712aa4a109203001f8e92a047dac3852ee03e100b3c5a7cc2c8c` |
| Line Count | 1,344 |
| Total Local Kernel Declarations | 410 |
| User-Visible Declarations | 132 (132 public, 0 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 3 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 4 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 3 |
| Headline Transitive Local Defs Included | 52 / 52 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 2 |
| Negative-Control / Anti-Gaming Theorems | 3 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (56)

### `DPTheory.Papers.TwoPartyKLBarriers.Law` (`def`, L63)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.Law :
{Ω : Type} → [Fintype Ω] → (Ω → ℝ) → Prop
:=
fun {Ω} [Fintype Ω] p => (∀ (x : Ω), 0 ≤ p x) ∧ ∑ x, p x = 1
```

### `DPTheory.Papers.TwoPartyKLBarriers.iid` (`def`, L65)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.iid :
{Ω : Type} → (n : ℕ) → (Ω → ℝ) → (Fin n → Ω) → ℝ
:=
fun {Ω} n p x => ∏ i, p (x i)
```

### `DPTheory.Papers.TwoPartyKLBarriers.bern` (`def`, L110)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.bern :
ℝ → Bool → ℝ
:=
fun v b => if b = true then v else 1 - v
```

### `DPTheory.Papers.TwoPartyKLBarriers.mix` (`def`, L118)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.mix :
{Ω : Type} → ℝ → (Ω → ℝ) → (Ω → ℝ) → Ω → ℝ
:=
fun {Ω} q a b i => q * a i + (1 - q) * b i
```

### `DPTheory.Papers.TwoPartyKLBarriers.post` (`def`, L154)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.post :
ℝ → ℝ → ℝ
:=
fun v r => v * (1 + r) / (1 + (2 * v - 1) * r)
```

### `DPTheory.Papers.TwoPartyKLBarriers.repeated` (`def`, L215)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.repeated :
(n : ℕ) → ℝ → ℝ → ℝ → (Fin n → Bool) → ℝ
:=
fun n v r q =>
  DPTheory.Papers.TwoPartyKLBarriers.mix q
    (DPTheory.Papers.TwoPartyKLBarriers.iid n
      (DPTheory.Papers.TwoPartyKLBarriers.bern (DPTheory.Papers.TwoPartyKLBarriers.post v r)))
    (DPTheory.Papers.TwoPartyKLBarriers.iid n
      (DPTheory.Papers.TwoPartyKLBarriers.bern (DPTheory.Papers.TwoPartyKLBarriers.post v (-r))))
```

### `DPTheory.Papers.TwoPartyKLBarriers.mismatch` (`def`, L272)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.mismatch :
ℝ → ℝ → ℝ
:=
fun p v => v * p / (v * p + (1 - v) * (1 - p))
```

### `DPTheory.Papers.TwoPartyKLBarriers.interval` (`def`, L289)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.interval :
ℕ → ℕ → Bool → ℕ × ℕ
:=
fun k a flip => if flip = true then (0, a) else (a, 2 ^ k)
```

### `DPTheory.Papers.TwoPartyKLBarriers.bucket` (`def`, L299)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.bucket :
ℕ → (m : ℕ) → Fin m → ℕ
:=
fun B m i => B / m + if ↑i < B % m then 1 else 0
```

### `DPTheory.Papers.TwoPartyKLBarriers.independent` (`def`, L382)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.independent :
{A B : Type} → (A → ℝ) → (B → ℝ) → A × B → ℝ
:=
fun {A B} a b x => a x.1 * b x.2
```

### `DPTheory.Papers.TwoPartyKLBarriers.expVal` (`def`, L392)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.expVal :
{Ω : Type} → [Fintype Ω] → (Ω → ℝ) → (Ω → ℝ) → ℝ
:=
fun {Ω} [Fintype Ω] p f => ∑ x, p x * f x
```

### `DPTheory.Papers.TwoPartyKLBarriers.splitRows` (`def`, L403)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.splitRows :
{A B : Type} → (t : ℕ) → (Fin t → A × B) ≃ (Fin t → A) × (Fin t → B)
:=
fun {A B} t =>
  { toFun := fun x => (fun i => (x i).1, fun i => (x i).2), invFun := fun x i => (x.1 i, x.2 i),
    left_inv := ⋯, right_inv := ⋯ }
```

### `DPTheory.Papers.TwoPartyKLBarriers.Tree` (`inductive`, L426)

```lean
inductive DPTheory.Papers.TwoPartyKLBarriers.Tree : Type → Type → ℕ → ℕ → Type
  | DPTheory.Papers.TwoPartyKLBarriers.Tree.leaf : {X Y : Type} →
  {t m : ℕ} →
    ((Fin m → X) → Bool) → ((Fin m → Y) → Bool) → DPTheory.Papers.TwoPartyKLBarriers.Tree X Y t m
  | DPTheory.Papers.TwoPartyKLBarriers.Tree.start : {X Y : Type} →
  {t m : ℕ} →
    m < t →
      DPTheory.Papers.TwoPartyKLBarriers.Tree X Y t (m + 1) →
        DPTheory.Papers.TwoPartyKLBarriers.Tree X Y t m
  | DPTheory.Papers.TwoPartyKLBarriers.Tree.alice : {X Y : Type} →
  {t m : ℕ} →
    ((Fin m → X) → Bool) →
      (Bool → DPTheory.Papers.TwoPartyKLBarriers.Tree X Y t m) →
        DPTheory.Papers.TwoPartyKLBarriers.Tree X Y t m
  | DPTheory.Papers.TwoPartyKLBarriers.Tree.bob : {X Y : Type} →
  {t m : ℕ} →
    (Bool → (Fin m → Y) → Bool) →
      (Bool → DPTheory.Papers.TwoPartyKLBarriers.Tree X Y t m) →
        DPTheory.Papers.TwoPartyKLBarriers.Tree X Y t m
```

### `DPTheory.Papers.TwoPartyKLBarriers.startedRows` (`def`, L432)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.startedRows :
{X : Type} → {m t : ℕ} → m ≤ t → (Fin t → X) → Fin m → X
:=
fun {X} {m t} h x i => x (Fin.castLE h i)
```

### `DPTheory.Papers.TwoPartyKLBarriers.hit` (`def`, L435)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.hit :
Bool → Bool → ℝ
:=
fun x y => if x = y then 1 else 0
```

### `DPTheory.Papers.TwoPartyKLBarriers.best` (`def`, L437)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.best :
{A : Type} → [Fintype A] → (A → ℝ) → (A → Bool) → Bool
:=
fun {A} [Fintype A] a f =>
  if
      ∑ i, a i * DPTheory.Papers.TwoPartyKLBarriers.hit (f i) false ≤
        ∑ i, a i * DPTheory.Papers.TwoPartyKLBarriers.hit (f i) true then
    true
  else false
```

### `DPTheory.Papers.TwoPartyKLBarriers.restrictWeight` (`def`, L445)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.restrictWeight :
{X : Type} → (X → ℝ) → (X → Bool) → Bool → X → ℝ
:=
fun {X} a s c x => if s x = c then a x else 0
```

### `DPTheory.Papers.TwoPartyKLBarriers.Result` (`structure`, L448)

```lean
structure DPTheory.Papers.TwoPartyKLBarriers.Result : Type where
  .started : DPTheory.Papers.TwoPartyKLBarriers.Result → ℕ
  .target : DPTheory.Papers.TwoPartyKLBarriers.Result → Bool
  .decoded : DPTheory.Papers.TwoPartyKLBarriers.Result → Bool
  .predicted : DPTheory.Papers.TwoPartyKLBarriers.Result → Bool
```

### `DPTheory.Papers.TwoPartyKLBarriers.play` (`def`, L456)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.play :
{A B : Type} →
  [Fintype A] →
    {t m : ℕ} →
      ((Fin t → A) → ℝ) →
        Bool →
          (Fin t → A) →
            (Fin t → B) →
              DPTheory.Papers.TwoPartyKLBarriers.Tree A B t m →
                m ≤ t → DPTheory.Papers.TwoPartyKLBarriers.Result
:=
fun {A B} [inst : Fintype A] {t m} a branch x y T h =>
  DPTheory.Papers.TwoPartyKLBarriers.Tree.brecOn (motive := fun {m} T =>
    ((Fin t → A) → ℝ) → m ≤ t → DPTheory.Papers.TwoPartyKLBarriers.Result) T
    (@DPTheory.Papers.TwoPartyKLBarriers.play._f A B inst t branch x y) a h
```

### `DPTheory.Papers.TwoPartyKLBarriers.run` (`def`, L535)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.run :
{A B : Type} →
  [Fintype A] →
    {t : ℕ} →
      DPTheory.Papers.TwoPartyKLBarriers.Tree A B t 0 →
        (A → ℝ) → Bool → (Fin t → A × B) → DPTheory.Papers.TwoPartyKLBarriers.Result
:=
fun {A B} [Fintype A] {t} T a branch x =>
  DPTheory.Papers.TwoPartyKLBarriers.play (DPTheory.Papers.TwoPartyKLBarriers.iid t a) branch
    ((DPTheory.Papers.TwoPartyKLBarriers.splitRows t) x).1
    ((DPTheory.Papers.TwoPartyKLBarriers.splitRows t) x).2 T ⋯
```

### `DPTheory.Papers.TwoPartyKLBarriers.success` (`def`, L538)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.success :
{A B : Type} →
  [Fintype A] →
    [Fintype B] →
      {t : ℕ} → DPTheory.Papers.TwoPartyKLBarriers.Tree A B t 0 → (A × B → ℝ) → (A → ℝ) → ℝ
:=
fun {A B} [Fintype A] [Fintype B] {t} T p a =>
  DPTheory.Papers.TwoPartyKLBarriers.expVal (DPTheory.Papers.TwoPartyKLBarriers.iid t p) fun x =>
    have r := DPTheory.Papers.TwoPartyKLBarriers.run T a false x;
    DPTheory.Papers.TwoPartyKLBarriers.hit r.target r.decoded
```

### `DPTheory.Papers.TwoPartyKLBarriers.predict` (`def`, L543)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.predict :
{A B : Type} →
  [Fintype A] →
    [Fintype B] →
      {t : ℕ} → DPTheory.Papers.TwoPartyKLBarriers.Tree A B t 0 → (A × B → ℝ) → (A → ℝ) → Bool → ℝ
:=
fun {A B} [Fintype A] [Fintype B] {t} T p a branch =>
  DPTheory.Papers.TwoPartyKLBarriers.expVal (DPTheory.Papers.TwoPartyKLBarriers.iid t p) fun x =>
    have r := DPTheory.Papers.TwoPartyKLBarriers.run T a branch x;
    DPTheory.Papers.TwoPartyKLBarriers.hit r.target r.predicted
```

### `DPTheory.Papers.TwoPartyKLBarriers.Cube` (`abbrev`, L575)

```lean
abbrev DPTheory.Papers.TwoPartyKLBarriers.Cube :
ℕ → Type
:=
fun n => Fin n → Bool
```

### `DPTheory.Papers.TwoPartyKLBarriers.uniformInputs` (`def`, L578)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.uniformInputs :
(n : ℕ) →
  PMF (DPTheory.Papers.TwoPartyKLBarriers.Cube n × DPTheory.Papers.TwoPartyKLBarriers.Cube n)
:=
fun n => PMF.ofFintype (fun x => ENNReal.ofReal (1 / (2 ^ n * 2 ^ n))) ⋯
```

### `DPTheory.Papers.TwoPartyKLBarriers.contribution` (`def`, L584)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.contribution :
Bool → Bool → Bool → ℤ
:=
fun sign x y => if (if sign = true then x == y else x && y) = true then 1 else 0
```

### `DPTheory.Papers.TwoPartyKLBarriers.count` (`def`, L587)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.count :
{n : ℕ} →
  Bool → DPTheory.Papers.TwoPartyKLBarriers.Cube n → DPTheory.Papers.TwoPartyKLBarriers.Cube n → ℤ
:=
fun {n} sign y x => ∑ i, DPTheory.Papers.TwoPartyKLBarriers.contribution sign (x i) (y i)
```

### `DPTheory.Papers.TwoPartyKLBarriers.estimate` (`def`, L589)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.estimate :
Bool → ℕ → ℤ → ℤ
:=
fun sign n w => if sign = true then 2 * w - ↑n else w
```

### `DPTheory.Papers.TwoPartyKLBarriers.aliceView` (`def`, L616)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.aliceView :
{n : ℕ} →
  ℝ →
    DPTheory.Papers.TwoPartyKLBarriers.Cube n →
      DPTheory.Papers.TwoPartyKLBarriers.Cube n →
        MeasureTheory.Measure
          (DPTheory.Papers.TwoPartyKLBarriers.Cube n × DPTheory.Papers.TwoPartyKLBarriers.Cube n)
:=
fun {n} η x y =>
  MeasureTheory.Measure.map (Prod.mk x)
    (MeasureTheory.Measure.pi fun i => (DPTheory.rrBoolPMF η (y i)).toMeasure)
```

### `DPTheory.Papers.TwoPartyKLBarriers.bobView` (`def`, L619)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.bobView :
{n : ℕ} →
  Bool →
    {ε : ℝ} →
      0 < ε →
        DPTheory.Papers.TwoPartyKLBarriers.Cube n →
          DPTheory.Papers.TwoPartyKLBarriers.Cube n →
            MeasureTheory.Measure (DPTheory.Papers.TwoPartyKLBarriers.Cube n × ℤ)
:=
fun {n} sign {ε} he x y =>
  (PMF.map (fun w => (y, DPTheory.Papers.TwoPartyKLBarriers.estimate sign n w))
      (DPTheory.discLapMech (DPTheory.Papers.TwoPartyKLBarriers.count sign y) 1
        DPTheory.Papers.TwoPartyKLBarriers.bobView._proof_1 ε he x)).toMeasure
```

### `DPTheory.Papers.TwoPartyKLBarriers.channel` (`def`, L632)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.channel :
{n : ℕ} →
  Bool →
    ℝ →
      {ε : ℝ} →
        0 < ε →
          DPTheory.Papers.TwoPartyKLBarriers.Cube n →
            DPTheory.Papers.TwoPartyKLBarriers.Cube n →
              MeasureTheory.Measure
                ((DPTheory.Papers.TwoPartyKLBarriers.Cube n ×
                    DPTheory.Papers.TwoPartyKLBarriers.Cube n) ×
                  DPTheory.Papers.TwoPartyKLBarriers.Cube n × ℤ)
:=
fun {n} sign η {ε} he x y =>
  (DPTheory.Papers.TwoPartyKLBarriers.aliceView η x y).prod
    (DPTheory.Papers.TwoPartyKLBarriers.bobView sign he x y)
```

### `DPTheory.Papers.TwoPartyKLBarriers.Forced` (`inductive`, L680)

```lean
inductive DPTheory.Papers.TwoPartyKLBarriers.Forced : Type → ℕ → Type
  | DPTheory.Papers.TwoPartyKLBarriers.Forced.done : {X : Type} → {s : ℕ} → DPTheory.Papers.TwoPartyKLBarriers.Forced X s
  | DPTheory.Papers.TwoPartyKLBarriers.Forced.reveal : {X : Type} →
  {s : ℕ} →
    (X → Bool) →
      (Bool → DPTheory.Papers.TwoPartyKLBarriers.Forced X s) →
        DPTheory.Papers.TwoPartyKLBarriers.Forced X s
  | DPTheory.Papers.TwoPartyKLBarriers.Forced.extra : {X : Type} →
  {s : ℕ} →
    (X → Bool) →
      (Bool → DPTheory.Papers.TwoPartyKLBarriers.Forced X s) →
        DPTheory.Papers.TwoPartyKLBarriers.Forced X (s + 1)
```

### `DPTheory.Papers.TwoPartyKLBarriers.mass` (`def`, L685)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.mass :
{A : Type} → [Fintype A] → (A → ℝ) → ℝ
:=
fun {A} [Fintype A] a => ∑ x, a x
```

### `DPTheory.Papers.TwoPartyKLBarriers.normalize` (`def`, L686)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.normalize :
{A : Type} → [Fintype A] → (A → ℝ) → A → ℝ
:=
fun {A} [Fintype A] a x => a x / DPTheory.Papers.TwoPartyKLBarriers.mass a
```

### `DPTheory.Papers.TwoPartyKLBarriers.SubLaw` (`def`, L696)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.SubLaw :
{X : Type} → (X → ℝ) → (X → ℝ) → Prop
:=
fun {X} a p => ∀ (i : X), 0 ≤ p i ∧ (a i = 0 ∨ a i = p i)
```

### `DPTheory.Papers.TwoPartyKLBarriers.forcedKL` (`def`, L752)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.forcedKL :
{A : Type} →
  [Fintype A] → {s : ℕ} → DPTheory.Papers.TwoPartyKLBarriers.Forced A s → (A → ℝ) → (A → ℝ) → ℝ
:=
fun {A} [inst : Fintype A] {s} T a p =>
  DPTheory.Papers.TwoPartyKLBarriers.Forced.brecOn (motive := fun {s} T => (A → ℝ) → (A → ℝ) → ℝ) T
    (@DPTheory.Papers.TwoPartyKLBarriers.forcedKL._f A inst) a p
```

### `DPTheory.Papers.TwoPartyKLBarriers.asPMF` (`def`, L796)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.asPMF :
{Ω : Type} → [inst : Fintype Ω] → (p : Ω → ℝ) → DPTheory.Papers.TwoPartyKLBarriers.Law p → PMF Ω
:=
fun {Ω} [Fintype Ω] p hp => PMF.ofFintype (fun i => ENNReal.ofReal (p i)) ⋯
```

### `DPTheory.Papers.TwoPartyKLBarriers.mutualInfo` (`def`, L808)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.mutualInfo :
{A B : Type} → [Fintype A] → [Fintype B] → (A × B → ℝ) → ℝ
:=
fun {A B} [Fintype A] [Fintype B] p =>
  DPTheory.klDivFin p
    (DPTheory.Papers.TwoPartyKLBarriers.independent (fun x => ∑ y, p (x, y)) fun y => ∑ x, p (x, y))
```

### `DPTheory.Papers.TwoPartyKLBarriers.fair` (`def`, L811)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.fair :
Bool → ℝ
:=
DPTheory.Papers.TwoPartyKLBarriers.bern (1 / 2)
```

### `DPTheory.Papers.TwoPartyKLBarriers.trials` (`def`, L817)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.trials :
(n : ℕ) → ℝ → ℝ → Bool → (Fin n → Bool) → ℝ
:=
fun n v r i => DPTheory.Papers.TwoPartyKLBarriers.repeated n v r (if i = true then 1 else 0)
```

### `DPTheory.Papers.TwoPartyKLBarriers.signalRow` (`def`, L820)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.signalRow :
(n : ℕ) → ℝ → ℝ → Bool × DPTheory.Papers.TwoPartyKLBarriers.Cube n → ℝ
:=
fun n v r z =>
  DPTheory.Papers.TwoPartyKLBarriers.fair z.1 *
    DPTheory.Papers.TwoPartyKLBarriers.trials n v r z.1 z.2
```

### `DPTheory.Papers.TwoPartyKLBarriers.Sender` (`abbrev`, L889)

```lean
abbrev DPTheory.Papers.TwoPartyKLBarriers.Sender :
ℕ → Type → Type
:=
fun n R => DPTheory.Papers.TwoPartyKLBarriers.Cube n × DPTheory.Papers.TwoPartyKLBarriers.Cube n × R
```

### `DPTheory.Papers.TwoPartyKLBarriers.Tape` (`abbrev`, L890)

```lean
abbrev DPTheory.Papers.TwoPartyKLBarriers.Tape :
ℕ → ℕ → Type → Type
:=
fun n k S => DPTheory.Papers.TwoPartyKLBarriers.Cube n × (Fin n → Fin (2 ^ k)) × S
```

### `DPTheory.Papers.TwoPartyKLBarriers.Receiver` (`abbrev`, L891)

```lean
abbrev DPTheory.Papers.TwoPartyKLBarriers.Receiver :
ℕ → ℕ → Type → Type → Type
:=
fun n k S Z => DPTheory.Papers.TwoPartyKLBarriers.Tape n k S × Z
```

### `DPTheory.Papers.TwoPartyKLBarriers.report` (`def`, L893)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.report :
{k : ℕ} → Fin (2 ^ k + 1) → Bool → Fin (2 ^ k) → Bool
:=
fun {k} a y tape => y ^^ decide (↑tape < ↑a)
```

### `DPTheory.Papers.TwoPartyKLBarriers.Addresses` (`abbrev`, L896)

```lean
abbrev DPTheory.Papers.TwoPartyKLBarriers.Addresses :
ℕ → Type
:=
fun n => Finset (ℕ × Fin n)
```

### `DPTheory.Papers.TwoPartyKLBarriers.holes` (`def`, L898)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.holes :
{n : ℕ} →
  DPTheory.Papers.TwoPartyKLBarriers.Addresses n →
    DPTheory.Papers.TwoPartyKLBarriers.Addresses n → ℕ → ℕ
:=
fun {n} X Y r => {i | (r, i) ∉ X ∧ (r, i) ∉ Y}.card
```

### `DPTheory.Papers.TwoPartyKLBarriers.Reveal` (`inductive`, L901)

```lean
inductive DPTheory.Papers.TwoPartyKLBarriers.Reveal : (n : ℕ) →
  ℕ →
    ℕ →
      ℕ →
        ℕ →
          Type →
            Type →
              Type →
                ℕ →
                  ℕ →
                    ℕ →
                      ℕ →
                        DPTheory.Papers.TwoPartyKLBarriers.Addresses n →
                          DPTheory.Papers.TwoPartyKLBarriers.Addresses n → Type
  | DPTheory.Papers.TwoPartyKLBarriers.Reveal.leaf : {n k t s₀ h : ℕ} →
  {R S Z : Type} →
    {m s b j : ℕ} →
      {X Y : DPTheory.Papers.TwoPartyKLBarriers.Addresses n} →
        (∀ r < m, DPTheory.Papers.TwoPartyKLBarriers.holes X Y r ≤ h) →
          ((Fin m → DPTheory.Papers.TwoPartyKLBarriers.Sender n R) → Bool) →
            ((Fin m → DPTheory.Papers.TwoPartyKLBarriers.Receiver n k S Z) → Bool) →
              DPTheory.Papers.TwoPartyKLBarriers.Reveal n k t s₀ h R S Z m s b j X Y
  | DPTheory.Papers.TwoPartyKLBarriers.Reveal.start : {n k t s₀ h : ℕ} →
  {R S Z : Type} →
    {m s b j : ℕ} →
      {X Y : DPTheory.Papers.TwoPartyKLBarriers.Addresses n} →
        m < t →
          DPTheory.Papers.TwoPartyKLBarriers.Reveal n k t s₀ h R S Z (m + 1) s b j X Y →
            DPTheory.Papers.TwoPartyKLBarriers.Reveal n k t s₀ h R S Z m s b j X Y
  | DPTheory.Papers.TwoPartyKLBarriers.Reveal.sendX : {n k t s₀ h : ℕ} →
  {R S Z : Type} →
    {m s b j : ℕ} →
      {X Y : DPTheory.Papers.TwoPartyKLBarriers.Addresses n} →
        j ≤ s₀ →
          (r : Fin m) →
            (i : Fin n) →
              (↑r, i) ∉ X →
                (Bool →
                    DPTheory.Papers.TwoPartyKLBarriers.Reveal n k t s₀ h R S Z m s b j
                      (insert (↑r, i) X) Y) →
                  DPTheory.Papers.TwoPartyKLBarriers.Reveal n k t s₀ h R S Z m s b j X Y
  | DPTheory.Papers.TwoPartyKLBarriers.Reveal.sendY : {n k t s₀ h : ℕ} →
  {R S Z : Type} →
    {m s b j : ℕ} →
      {X Y : DPTheory.Papers.TwoPartyKLBarriers.Addresses n} →
        j ≤ s₀ →
          (r : Fin m) →
            (i : Fin n) →
              (↑r, i) ∉ Y →
                ((Fin m → DPTheory.Papers.TwoPartyKLBarriers.Receiver n k S Z) → Bool) →
                  (Bool →
                      DPTheory.Papers.TwoPartyKLBarriers.Reveal n k t s₀ h R S Z m s b j X
                        (insert (↑r, i) Y)) →
                    DPTheory.Papers.TwoPartyKLBarriers.Reveal n k t s₀ h R S Z m s b j X Y
  | DPTheory.Papers.TwoPartyKLBarriers.Reveal.extraA : {n k t s₀ h : ℕ} →
  {R S Z : Type} →
    {m s b j : ℕ} →
      {X Y : DPTheory.Papers.TwoPartyKLBarriers.Addresses n} →
        ((Fin m → DPTheory.Papers.TwoPartyKLBarriers.Sender n R) → Bool) →
          (Bool → DPTheory.Papers.TwoPartyKLBarriers.Reveal n k t s₀ h R S Z m s b (j + 1) X Y) →
            DPTheory.Papers.TwoPartyKLBarriers.Reveal n k t s₀ h R S Z m (s + 1) b j X Y
  | DPTheory.Papers.TwoPartyKLBarriers.Reveal.extraB : {n k t s₀ h : ℕ} →
  {R S Z : Type} →
    {m s b j : ℕ} →
      {X Y : DPTheory.Papers.TwoPartyKLBarriers.Addresses n} →
        ((Fin m → DPTheory.Papers.TwoPartyKLBarriers.Tape n k S) → Bool) →
          ((Fin m → DPTheory.Papers.TwoPartyKLBarriers.Receiver n k S Z) → Bool) →
            (Bool → DPTheory.Papers.TwoPartyKLBarriers.Reveal n k t s₀ h R S Z m s b j X Y) →
              DPTheory.Papers.TwoPartyKLBarriers.Reveal n k t s₀ h R S Z m s (b + 1) j X Y
```

### `DPTheory.Papers.TwoPartyKLBarriers.Reveal.tree` (`def`, L929)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.Reveal.tree :
{t n : ℕ} →
  {R S Z : Type} →
    {k s₀ h : ℕ} →
      Fin (2 ^ k + 1) →
        {m s b j : ℕ} →
          {X Y : DPTheory.Papers.TwoPartyKLBarriers.Addresses n} →
            DPTheory.Papers.TwoPartyKLBarriers.Reveal n k t s₀ h R S Z m s b j X Y →
              DPTheory.Papers.TwoPartyKLBarriers.Tree
                (DPTheory.Papers.TwoPartyKLBarriers.Sender n R)
                (DPTheory.Papers.TwoPartyKLBarriers.Receiver n k S Z) t m
:=
fun {t n} {R S Z} {k s₀ h} a {m s b j} {X Y} T =>
  DPTheory.Papers.TwoPartyKLBarriers.Reveal.brecOn T
    (@DPTheory.Papers.TwoPartyKLBarriers.Reveal.tree._f t n R S Z k s₀ h a)
```

### `DPTheory.Papers.TwoPartyKLBarriers.Reveal.freeze` (`def`, L943)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.Reveal.freeze :
{t n : ℕ} →
  {R S Z : Type} →
    {k s₀ h : ℕ} →
      (Fin t → DPTheory.Papers.TwoPartyKLBarriers.Receiver n k S Z) →
        {m s b j : ℕ} →
          {X Y : DPTheory.Papers.TwoPartyKLBarriers.Addresses n} →
            DPTheory.Papers.TwoPartyKLBarriers.Reveal n k t s₀ h R S Z m s b j X Y →
              m ≤ t →
                DPTheory.Papers.TwoPartyKLBarriers.Forced
                  (Fin t → DPTheory.Papers.TwoPartyKLBarriers.Sender n R) s
:=
fun {t n} {R S Z} {k s₀ h} y {m s b j} {X Y} T hm =>
  DPTheory.Papers.TwoPartyKLBarriers.Reveal.brecOn (motive := fun {m s b j} {X Y} T =>
    m ≤ t →
      DPTheory.Papers.TwoPartyKLBarriers.Forced
        (Fin t → DPTheory.Papers.TwoPartyKLBarriers.Sender n R) s)
    T (@DPTheory.Papers.TwoPartyKLBarriers.Reveal.freeze._f t n R S Z k s₀ h y) hm
```

### `DPTheory.Papers.TwoPartyKLBarriers.overlap` (`def`, L982)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.overlap :
{A : Type} → [Fintype A] → {K : ℕ} → (A → ℝ) → (Fin K → A → ℝ) → Fin K → Fin K → ℝ
:=
fun {A} [Fintype A] {K} w r i j => ∑ v, w v * r i v * r j v
```

### `DPTheory.Papers.TwoPartyKLBarriers.coin` (`def`, L1162)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.coin :
Bool → Bool → ℝ
:=
fun x y => if x = y then 33 / 64 else 31 / 64
```

### `DPTheory.Papers.TwoPartyKLBarriers.Pair` (`abbrev`, L1167)

```lean
abbrev DPTheory.Papers.TwoPartyKLBarriers.Pair :
Type
:=
Bool × Bool
```

### `DPTheory.Papers.TwoPartyKLBarriers.row` (`def`, L1169)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.row :
DPTheory.Papers.TwoPartyKLBarriers.Pair × DPTheory.Papers.TwoPartyKLBarriers.Pair → ℝ
:=
fun v =>
  1 / 4 * DPTheory.Papers.TwoPartyKLBarriers.coin v.2.1 v.1.2 *
    DPTheory.Papers.TwoPartyKLBarriers.coin (v.1.1 && v.2.1) v.2.2
```

### `DPTheory.Papers.TwoPartyKLBarriers.flat` (`def`, L1172)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.flat :
DPTheory.Papers.TwoPartyKLBarriers.Pair → ℝ
:=
fun x => 1 / 4
```

### `DPTheory.Papers.TwoPartyKLBarriers.rowPMF` (`def`, L1186)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.rowPMF :
PMF (DPTheory.Papers.TwoPartyKLBarriers.Pair × DPTheory.Papers.TwoPartyKLBarriers.Pair)
:=
DPTheory.Papers.TwoPartyKLBarriers.asPMF DPTheory.Papers.TwoPartyKLBarriers.row
  DPTheory.Papers.TwoPartyKLBarriers.rowLaw
```

### `DPTheory.Papers.TwoPartyKLBarriers.coinPMF` (`def`, L1188)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.coinPMF :
Bool → PMF Bool
:=
fun x => DPTheory.Papers.TwoPartyKLBarriers.asPMF (DPTheory.Papers.TwoPartyKLBarriers.coin x) ⋯
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (20)

### `DPTheory.Papers.TwoPartyKLBarriers.chi_repeat` (`theorem`, L93)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.chi_repeat :
∀ {Ω : Type} [inst : Fintype Ω] {p q : Ω → ℝ},
  DPTheory.Papers.TwoPartyKLBarriers.Law p →
    DPTheory.Papers.TwoPartyKLBarriers.Law q →
      (∀ (i : Ω), 0 < q i) →
        ∀ {r : ℝ},
          DPTheory.chiSqFin p q ≤ 25 * r ^ 2 →
            ∀ {n : ℕ},
              25 * ↑n * r ^ 2 ≤ 1 →
                DPTheory.chiSqFin (DPTheory.Papers.TwoPartyKLBarriers.iid n p)
                    (DPTheory.Papers.TwoPartyKLBarriers.iid n q) ≤
                  50 * ↑n * r ^ 2
```

### `DPTheory.Papers.TwoPartyKLBarriers.repeated_posterior_KL` (`theorem`, L218)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.repeated_posterior_KL :
∀ {v r q u : ℝ} {n : ℕ},
  v ∈ Set.Icc 0 1 →
    |r| ≤ 1 / 4 →
      q ∈ Set.Icc 0 1 →
        u ∈ Set.Icc 0 1 →
          (∀ (i : Bool),
              DPTheory.Papers.TwoPartyKLBarriers.bern q i = 0 →
                DPTheory.Papers.TwoPartyKLBarriers.bern u i = 0) →
            25 * ↑n * r ^ 2 ≤ 1 →
              DPTheory.klDivFin (DPTheory.Papers.TwoPartyKLBarriers.repeated n v r u)
                  (DPTheory.Papers.TwoPartyKLBarriers.repeated n v r q) ≤
                25 * ↑n * r ^ 2 *
                  DPTheory.klDivFin (DPTheory.Papers.TwoPartyKLBarriers.bern u)
                    (DPTheory.Papers.TwoPartyKLBarriers.bern q)
```

### `DPTheory.Papers.TwoPartyKLBarriers.tape_interval` (`theorem`, L293)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.tape_interval :
∀ (k a : ℕ),
  a ≤ 2 ^ k →
    ∀ (flip : Bool),
      (DPTheory.Papers.TwoPartyKLBarriers.interval k a flip).2 -
            (DPTheory.Papers.TwoPartyKLBarriers.interval k a flip).1 ≤
          2 ^ k ∧
        ∀ (x : Fin (2 ^ k)),
          decide (↑x < a) = flip ↔
            (DPTheory.Papers.TwoPartyKLBarriers.interval k a flip).1 ≤ ↑x ∧
              ↑x < (DPTheory.Papers.TwoPartyKLBarriers.interval k a flip).2
```

### `DPTheory.Papers.TwoPartyKLBarriers.iid_KL` (`theorem`, L364)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.iid_KL :
∀ {Ω : Type} [inst : Fintype Ω] {p q : Ω → ℝ},
  DPTheory.Papers.TwoPartyKLBarriers.Law p →
    (∀ (i : Ω), 0 < q i) →
      ∀ (n : ℕ),
        DPTheory.klDivFin (DPTheory.Papers.TwoPartyKLBarriers.iid n p)
            (DPTheory.Papers.TwoPartyKLBarriers.iid n q) =
          ↑n * DPTheory.klDivFin p q
```

### `DPTheory.Papers.TwoPartyKLBarriers.independent_sum` (`theorem`, L410)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.independent_sum :
∀ {A B : Type} [inst : Fintype A] [inst_1 : Fintype B] (a : A → ℝ) (b : B → ℝ) (t : ℕ)
  (f : (Fin t → A) → (Fin t → B) → ℝ),
  (DPTheory.Papers.TwoPartyKLBarriers.expVal
      (DPTheory.Papers.TwoPartyKLBarriers.iid t
        (DPTheory.Papers.TwoPartyKLBarriers.independent a b))
      fun x =>
      f ((DPTheory.Papers.TwoPartyKLBarriers.splitRows t) x).1
        ((DPTheory.Papers.TwoPartyKLBarriers.splitRows t) x).2) =
    ∑ x,
      ∑ y,
        DPTheory.Papers.TwoPartyKLBarriers.iid t a x *
            DPTheory.Papers.TwoPartyKLBarriers.iid t b y *
          f x y
```

### `DPTheory.Papers.TwoPartyKLBarriers.finite_call_barrier` (`theorem`, L548)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.finite_call_barrier :
∀ {A B : Type} [inst : Fintype A] [inst_1 : Fintype B] {t : ℕ}
  (T : DPTheory.Papers.TwoPartyKLBarriers.Tree A B t 0) {p : A × B → ℝ} {a : A → ℝ} {b : B → ℝ},
  DPTheory.Papers.TwoPartyKLBarriers.Law p →
    DPTheory.Papers.TwoPartyKLBarriers.Law a →
      DPTheory.Papers.TwoPartyKLBarriers.Law b →
        (∀ (i : A), 0 < a i) →
          (∀ (i : B), 0 < b i) →
            DPTheory.Papers.TwoPartyKLBarriers.success T p a ≤
              |DPTheory.Papers.TwoPartyKLBarriers.predict T p a false -
                      DPTheory.Papers.TwoPartyKLBarriers.predict T p a true| +
                  DPTheory.Papers.TwoPartyKLBarriers.predict T p a true +
                √(2 * ↑t * DPTheory.klDivFin p (DPTheory.Papers.TwoPartyKLBarriers.independent a b))
```

### `DPTheory.Papers.TwoPartyKLBarriers.adjacent_cases` (`theorem`, L593)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.adjacent_cases :
∀ {n : ℕ} {x y : DPTheory.Papers.TwoPartyKLBarriers.Cube n},
  DPTheory.HammingAdj x y → (∀ (i : Fin n), x i = y i) ∨ ∃ i, ∀ (j : Fin n), j ≠ i → x j = y j
```

### `DPTheory.Papers.TwoPartyKLBarriers.sensitivity` (`theorem`, L604)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.sensitivity :
∀ {n : ℕ} (sign : Bool) (y x x' : DPTheory.Papers.TwoPartyKLBarriers.Cube n),
  DPTheory.HammingAdj x x' →
    |DPTheory.Papers.TwoPartyKLBarriers.count sign y x -
          DPTheory.Papers.TwoPartyKLBarriers.count sign y x'| ≤
      ↑1
```

### `DPTheory.Papers.TwoPartyKLBarriers.asymmetric_privacy` (`theorem`, L636)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.asymmetric_privacy :
∀ {n : ℕ} (sign : Bool) {η ε : ℝ},
  0 ≤ η →
    ∀ (he : 0 < ε) (x y : DPTheory.Papers.TwoPartyKLBarriers.Cube n),
      DPTheory.ProbPureDP (fun v => (DPTheory.Papers.TwoPartyKLBarriers.channel sign η he x v).fst)
          DPTheory.HammingAdj η ∧
        DPTheory.ProbPureDP
          (fun u => (DPTheory.Papers.TwoPartyKLBarriers.channel sign η he u y).snd)
          DPTheory.HammingAdj ε
```

### `DPTheory.Papers.TwoPartyKLBarriers.forced_leaf` (`theorem`, L726)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.forced_leaf :
∀ {A : Type} [inst : Fintype A] {a p : A → ℝ},
  DPTheory.Papers.TwoPartyKLBarriers.SubLaw a p →
    0 < DPTheory.Papers.TwoPartyKLBarriers.mass a →
      DPTheory.Papers.TwoPartyKLBarriers.Law (DPTheory.Papers.TwoPartyKLBarriers.normalize a) ∧
        DPTheory.Papers.TwoPartyKLBarriers.Law (DPTheory.Papers.TwoPartyKLBarriers.normalize p) ∧
          (∀ (i : A),
              DPTheory.Papers.TwoPartyKLBarriers.normalize p i = 0 →
                DPTheory.Papers.TwoPartyKLBarriers.normalize a i = 0) ∧
            DPTheory.klDivFin (DPTheory.Papers.TwoPartyKLBarriers.normalize a)
                (DPTheory.Papers.TwoPartyKLBarriers.normalize p) =
              Real.log
                (DPTheory.Papers.TwoPartyKLBarriers.mass p /
                  DPTheory.Papers.TwoPartyKLBarriers.mass a)
```

### `DPTheory.Papers.TwoPartyKLBarriers.forced_potential` (`theorem`, L758)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.forced_potential :
∀ {A : Type} [inst : Fintype A] {s : ℕ} (T : DPTheory.Papers.TwoPartyKLBarriers.Forced A s)
  {a p : A → ℝ},
  DPTheory.Papers.TwoPartyKLBarriers.SubLaw a p →
    ∀ {d : ℝ},
      0 < d →
        DPTheory.Papers.TwoPartyKLBarriers.forcedKL T a p ≤
          DPTheory.Papers.TwoPartyKLBarriers.mass a * (↑s * Real.log 2 + Real.log d) +
              DPTheory.Papers.TwoPartyKLBarriers.mass p / d -
            DPTheory.Papers.TwoPartyKLBarriers.mass a
```

### `DPTheory.Papers.TwoPartyKLBarriers.signal_marginals` (`theorem`, L832)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.signal_marginals :
∀ {v r : ℝ},
  v ∈ Set.Ioo 0 1 →
    |r| ≤ 1 / 4 →
      ∀ (n : ℕ),
        DPTheory.Papers.TwoPartyKLBarriers.Law
            (DPTheory.Papers.TwoPartyKLBarriers.signalRow n v r) ∧
          (fun x => ∑ y, DPTheory.Papers.TwoPartyKLBarriers.signalRow n v r (x, y)) =
              DPTheory.Papers.TwoPartyKLBarriers.fair ∧
            (fun y => ∑ x, DPTheory.Papers.TwoPartyKLBarriers.signalRow n v r (x, y)) =
              DPTheory.Papers.TwoPartyKLBarriers.repeated n v r (1 / 2)
```

### `DPTheory.Papers.TwoPartyKLBarriers.posterior_call_barrier` (`theorem`, L873)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.posterior_call_barrier :
∀ {t n : ℕ}
  (T : DPTheory.Papers.TwoPartyKLBarriers.Tree Bool (DPTheory.Papers.TwoPartyKLBarriers.Cube n) t 0)
  {v r : ℝ},
  v ∈ Set.Ioo 0 1 →
    |r| ≤ 1 / 4 →
      25 * ↑n * r ^ 2 ≤ 1 →
        DPTheory.Papers.TwoPartyKLBarriers.success T
            (DPTheory.Papers.TwoPartyKLBarriers.signalRow n v r)
            DPTheory.Papers.TwoPartyKLBarriers.fair ≤
          |DPTheory.Papers.TwoPartyKLBarriers.predict T
                    (DPTheory.Papers.TwoPartyKLBarriers.signalRow n v r)
                    DPTheory.Papers.TwoPartyKLBarriers.fair false -
                  DPTheory.Papers.TwoPartyKLBarriers.predict T
                    (DPTheory.Papers.TwoPartyKLBarriers.signalRow n v r)
                    DPTheory.Papers.TwoPartyKLBarriers.fair true| +
              DPTheory.Papers.TwoPartyKLBarriers.predict T
                (DPTheory.Papers.TwoPartyKLBarriers.signalRow n v r)
                DPTheory.Papers.TwoPartyKLBarriers.fair true +
            √(2 * ↑t * (25 * ↑n * r ^ 2 * Real.log 2))
```

### `DPTheory.Papers.TwoPartyKLBarriers.reveal_forced_budget` (`theorem`, L957)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.reveal_forced_budget :
∀ {t n : ℕ} {R S Z : Type} {k s₀ h : ℕ} [inst : Fintype R] {s b : ℕ}
  (T : DPTheory.Papers.TwoPartyKLBarriers.Reveal n k t s₀ h R S Z 0 s b 0 ∅ ∅)
  (y : Fin t → DPTheory.Papers.TwoPartyKLBarriers.Receiver n k S Z)
  {p : (Fin t → DPTheory.Papers.TwoPartyKLBarriers.Sender n R) → ℝ},
  DPTheory.Papers.TwoPartyKLBarriers.Law p →
    DPTheory.Papers.TwoPartyKLBarriers.forcedKL
        (DPTheory.Papers.TwoPartyKLBarriers.Reveal.freeze y T ⋯) p p ≤
      ↑s * Real.log 2
```

### `DPTheory.Papers.TwoPartyKLBarriers.reveal_information_barrier` (`theorem`, L964)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.reveal_information_barrier :
∀ {t n : ℕ} {R S Z : Type} {k s₀ h : ℕ} [inst : Fintype R] [inst_1 : Fintype S] [inst_2 : Fintype Z]
  {s b : ℕ} (T : DPTheory.Papers.TwoPartyKLBarriers.Reveal n k t s₀ h R S Z 0 s b 0 ∅ ∅)
  (a : Fin (2 ^ k + 1))
  (p :
    DPTheory.Papers.TwoPartyKLBarriers.Sender n R ×
        DPTheory.Papers.TwoPartyKLBarriers.Receiver n k S Z →
      ℝ),
  DPTheory.Papers.TwoPartyKLBarriers.Law p →
    (∀ (i : DPTheory.Papers.TwoPartyKLBarriers.Sender n R), 0 < ∑ j, p (i, j)) →
      (∀ (j : DPTheory.Papers.TwoPartyKLBarriers.Receiver n k S Z), 0 < ∑ i, p (i, j)) →
        have l := fun i => ∑ j, p (i, j);
        DPTheory.Papers.TwoPartyKLBarriers.success
            (DPTheory.Papers.TwoPartyKLBarriers.Reveal.tree a T) p l ≤
          |DPTheory.Papers.TwoPartyKLBarriers.predict
                    (DPTheory.Papers.TwoPartyKLBarriers.Reveal.tree a T) p l false -
                  DPTheory.Papers.TwoPartyKLBarriers.predict
                    (DPTheory.Papers.TwoPartyKLBarriers.Reveal.tree a T) p l true| +
              DPTheory.Papers.TwoPartyKLBarriers.predict
                (DPTheory.Papers.TwoPartyKLBarriers.Reveal.tree a T) p l true +
            √(2 * ↑t * DPTheory.Papers.TwoPartyKLBarriers.mutualInfo p)
```

### `DPTheory.Papers.TwoPartyKLBarriers.delivery_overlap` (`theorem`, L990)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.delivery_overlap :
∀ {A : Type} [inst : Fintype A] {K : ℕ},
  1 < K →
    ∀ {W : ℝ},
      0 < W →
        ∀ (w : A → ℝ) (r : Fin K → A → ℝ),
          (∀ (v : A), 0 ≤ w v) →
            ∑ v, w v ≤ W →
              (∀ (i : Fin K) (v : A), r i v ∈ Set.Icc 0 1) →
                (∀ (i : Fin K), ∑ v, w v * r i v = 1) →
                  ∃ i j,
                    i < j ∧
                      (↑K / W - 1) / (↑K - 1) ≤ DPTheory.Papers.TwoPartyKLBarriers.overlap w r i j
```

### `DPTheory.Papers.TwoPartyKLBarriers.coin_privacy` (`theorem`, L1194)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.coin_privacy :
DPTheory.ProbPureDP (fun x => (DPTheory.Papers.TwoPartyKLBarriers.coinPMF x).toMeasure)
  (fun x x_1 => True) (Real.log (33 / 31))
```

### `DPTheory.Papers.TwoPartyKLBarriers.row_cost` (`theorem`, L1210)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.row_cost :
DPTheory.klDivFin DPTheory.Papers.TwoPartyKLBarriers.row
    (DPTheory.Papers.TwoPartyKLBarriers.independent DPTheory.Papers.TwoPartyKLBarriers.flat
      DPTheory.Papers.TwoPartyKLBarriers.flat) ≤
  1 / 256
```

### `DPTheory.Papers.TwoPartyKLBarriers.eight_call_exclusion` (`theorem`, L1216)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.eight_call_exclusion :
∀
  (T :
    DPTheory.Papers.TwoPartyKLBarriers.Tree DPTheory.Papers.TwoPartyKLBarriers.Pair
      DPTheory.Papers.TwoPartyKLBarriers.Pair 8 0),
  ¬(19 / 20 ≤
        DPTheory.Papers.TwoPartyKLBarriers.success T DPTheory.Papers.TwoPartyKLBarriers.row
          DPTheory.Papers.TwoPartyKLBarriers.flat ∧
      |DPTheory.Papers.TwoPartyKLBarriers.predict T DPTheory.Papers.TwoPartyKLBarriers.row
                DPTheory.Papers.TwoPartyKLBarriers.flat false -
              DPTheory.Papers.TwoPartyKLBarriers.predict T DPTheory.Papers.TwoPartyKLBarriers.row
                DPTheory.Papers.TwoPartyKLBarriers.flat true| ≤
          1 / 20 ∧
        DPTheory.Papers.TwoPartyKLBarriers.predict T DPTheory.Papers.TwoPartyKLBarriers.row
            DPTheory.Papers.TwoPartyKLBarriers.flat true ≤
          11 / 20)
```

### `DPTheory.Papers.TwoPartyKLBarriers.contracted_exclusion` (`theorem`, L1232)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.contracted_exclusion :
∀
  (T :
    DPTheory.Papers.TwoPartyKLBarriers.Tree Bool (DPTheory.Papers.TwoPartyKLBarriers.Cube 4) 8 0),
  have p := DPTheory.Papers.TwoPartyKLBarriers.signalRow 4 (1 / 3) (1 / 256);
  ¬(19 / 20 ≤
        DPTheory.Papers.TwoPartyKLBarriers.success T p DPTheory.Papers.TwoPartyKLBarriers.fair ∧
      |DPTheory.Papers.TwoPartyKLBarriers.predict T p DPTheory.Papers.TwoPartyKLBarriers.fair
                false -
              DPTheory.Papers.TwoPartyKLBarriers.predict T p DPTheory.Papers.TwoPartyKLBarriers.fair
                true| ≤
          1 / 20 ∧
        DPTheory.Papers.TwoPartyKLBarriers.predict T p DPTheory.Papers.TwoPartyKLBarriers.fair
            true ≤
          11 / 20)
```

## 3. Compiled Non-Vacuity Witnesses (2)

### `DPTheory.Papers.TwoPartyKLBarriers.mismatch_witness` (`theorem`, L1142)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.mismatch_witness :
DPTheory.Papers.TwoPartyKLBarriers.mismatch (1 / 8) (5 / 8) = 5 / 26 ∧ 5 / 26 < 5 / 3 * (1 / 8)
```

### `DPTheory.Papers.TwoPartyKLBarriers.contraction_witness` (`theorem`, L1146)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.contraction_witness :
DPTheory.klDivFin (DPTheory.Papers.TwoPartyKLBarriers.repeated 4 (1 / 2) (1 / 20) (3 / 4))
      (DPTheory.Papers.TwoPartyKLBarriers.repeated 4 (1 / 2) (1 / 20) (1 / 2)) ≤
    1 / 4 *
      DPTheory.klDivFin (DPTheory.Papers.TwoPartyKLBarriers.bern (3 / 4))
        (DPTheory.Papers.TwoPartyKLBarriers.bern (1 / 2)) ∧
  1 / 8 ≤
    DPTheory.klDivFin (DPTheory.Papers.TwoPartyKLBarriers.bern (3 / 4))
      (DPTheory.Papers.TwoPartyKLBarriers.bern (1 / 2))
```

## 4. Negative-Control / Anti-Gaming Theorems (3)

### `DPTheory.Papers.TwoPartyKLBarriers.zero_rejected` (`theorem`, L1124)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.zero_rejected :
∀ (ε δ : ℝ), ¬DPTheory.ProbApproxDP (fun x => 0) (fun x x_1 => True) ε δ
```

### `DPTheory.Papers.TwoPartyKLBarriers.identity_rejected` (`theorem`, L1130)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.identity_rejected :
∀ (ε : ℝ) {δ : ℝ},
  δ < 1 → ¬DPTheory.ProbApproxDP (fun x => MeasureTheory.Measure.dirac x) (fun x x_1 => True) ε δ
```

### `DPTheory.Papers.TwoPartyKLBarriers.full_reveal_rejected` (`theorem`, L1136)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.full_reveal_rejected :
∀ (ε : ℝ) {δ : ℝ},
  δ < 1 →
    ∀ (f : Bool → Bool),
      ¬DPTheory.ProbApproxDP (fun x => MeasureTheory.Measure.dirac (f x, x)) (fun x x_1 => True) ε δ
```

## 5. Index of Remaining Public Declarations (51)

| Line | Kind | Declaration |
|---:|---|---|
| L67 | `theorem` | `DPTheory.Papers.TwoPartyKLBarriers.sum_iid` |
| L71 | `theorem` | `DPTheory.Papers.TwoPartyKLBarriers.Law.iidLaw` |
| L75 | `theorem` | `DPTheory.Papers.TwoPartyKLBarriers.iid_pos` |
| L78 | `theorem` | `DPTheory.Papers.TwoPartyKLBarriers.chi_second` |
| L87 | `theorem` | `DPTheory.Papers.TwoPartyKLBarriers.chi_product` |
| L112 | `theorem` | `DPTheory.Papers.TwoPartyKLBarriers.bernLaw` |
| L120 | `theorem` | `DPTheory.Papers.TwoPartyKLBarriers.mixLaw` |
| L127 | `theorem` | `DPTheory.Papers.TwoPartyKLBarriers.mix_pos` |
| L135 | `theorem` | `DPTheory.Papers.TwoPartyKLBarriers.chi_mix` |
| L156 | `theorem` | `DPTheory.Papers.TwoPartyKLBarriers.post_bounds` |
| L173 | `theorem` | `DPTheory.Papers.TwoPartyKLBarriers.chi_post` |
| L275 | `theorem` | `DPTheory.Papers.TwoPartyKLBarriers.posterior_mismatch` |
| L303 | `theorem` | `DPTheory.Papers.TwoPartyKLBarriers.bucket_sum` |
| L314 | `def` | `DPTheory.Papers.TwoPartyKLBarriers.rounded` |
| L316 | `theorem` | `DPTheory.Papers.TwoPartyKLBarriers.roundedLaw` |
| L321 | `theorem` | `DPTheory.Papers.TwoPartyKLBarriers.bucket_error` |
| L339 | `theorem` | `DPTheory.Papers.TwoPartyKLBarriers.threshold_interval_budget` |
| L351 | `theorem` | `DPTheory.Papers.TwoPartyKLBarriers.iid_expect` |
| L387 | `theorem` | `DPTheory.Papers.TwoPartyKLBarriers.independentLaw` |
| L394 | `theorem` | `DPTheory.Papers.TwoPartyKLBarriers.transfer` |
| L440 | `theorem` | `DPTheory.Papers.TwoPartyKLBarriers.best_spec` |
| L468 | `def` | `DPTheory.Papers.TwoPartyKLBarriers.Result.gap` |
| L470 | `theorem` | `DPTheory.Papers.TwoPartyKLBarriers.Result.bound` |
| L475 | `theorem` | `DPTheory.Papers.TwoPartyKLBarriers.public_count` |
| L486 | `theorem` | `DPTheory.Papers.TwoPartyKLBarriers.split_alice` |
| L494 | `theorem` | `DPTheory.Papers.TwoPartyKLBarriers.split_bob` |
| L505 | `theorem` | `DPTheory.Papers.TwoPartyKLBarriers.independent_prediction` |
| L591 | `def` | `DPTheory.Papers.TwoPartyKLBarriers.inner` |
| L624 | `theorem` | `DPTheory.Papers.TwoPartyKLBarriers.alice_prob` |
| L629 | `theorem` | `DPTheory.Papers.TwoPartyKLBarriers.bob_prob` |
| L654 | `theorem` | `DPTheory.Papers.TwoPartyKLBarriers.estimate_tail` |
| L688 | `theorem` | `DPTheory.Papers.TwoPartyKLBarriers.split_mass` |
| L700 | `theorem` | `DPTheory.Papers.TwoPartyKLBarriers.SubLaw.split` |
| L709 | `theorem` | `DPTheory.Papers.TwoPartyKLBarriers.SubLaw.bounds` |
| L719 | `theorem` | `DPTheory.Papers.TwoPartyKLBarriers.normalized_law` |
| L790 | `theorem` | `DPTheory.Papers.TwoPartyKLBarriers.forced_tree_KL` |
| L801 | `theorem` | `DPTheory.Papers.TwoPartyKLBarriers.asPMF_real` |
| L813 | `theorem` | `DPTheory.Papers.TwoPartyKLBarriers.fair_law` |
| L815 | `theorem` | `DPTheory.Papers.TwoPartyKLBarriers.fair_pos` |
| L823 | `theorem` | `DPTheory.Papers.TwoPartyKLBarriers.trials_law` |
| L845 | `theorem` | `DPTheory.Papers.TwoPartyKLBarriers.signal_mutual_information` |
| L985 | `theorem` | `DPTheory.Papers.TwoPartyKLBarriers.overlap_comm` |
| L1061 | `def` | `DPTheory.Papers.TwoPartyKLBarriers.flips` |
| L1062 | `def` | `DPTheory.Papers.TwoPartyKLBarriers.bits` |
| L1064 | `theorem` | `DPTheory.Papers.TwoPartyKLBarriers.bits_law` |
| L1071 | `theorem` | `DPTheory.Papers.TwoPartyKLBarriers.flip_tail` |
| L1097 | `theorem` | `DPTheory.Papers.TwoPartyKLBarriers.mismatch_range` |
| L1108 | `theorem` | `DPTheory.Papers.TwoPartyKLBarriers.posterior_distance_tail` |
| L1174 | `theorem` | `DPTheory.Papers.TwoPartyKLBarriers.flatLaw` |
| L1179 | `theorem` | `DPTheory.Papers.TwoPartyKLBarriers.rowLaw` |
| L1205 | `theorem` | `DPTheory.Papers.TwoPartyKLBarriers.row_factor` |
