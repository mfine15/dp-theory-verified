# Kernel SpecAudit Ledger: `TwoPartyKLBarriers.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/TwoPartyKLBarriers.lean` |
| Module | `DPTheory.Papers.TwoPartyKLBarriers` |
| SHA-256 | `05a1cb6ef70ec781ac9319efa993588b53e673ceb600b37b8635fceb55f3f331` |
| Line Count | 2,135 |
| Total Local Kernel Declarations | 570 |
| User-Visible Declarations | 212 (212 public, 0 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 3 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 5 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 3 |
| Headline Transitive Local Defs Included | 89 / 89 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 3 |
| Negative-Control / Anti-Gaming Theorems | 3 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (90)

### `DPTheory.Papers.TwoPartyKLBarriers.Law` (`def`, L70)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.Law :
{Ω : Type} → [Fintype Ω] → (Ω → ℝ) → Prop
:=
fun {Ω} [Fintype Ω] p => (∀ (x : Ω), 0 ≤ p x) ∧ ∑ x, p x = 1
```

### `DPTheory.Papers.TwoPartyKLBarriers.iid` (`def`, L72)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.iid :
{Ω : Type} → (n : ℕ) → (Ω → ℝ) → (Fin n → Ω) → ℝ
:=
fun {Ω} n p x => ∏ i, p (x i)
```

### `DPTheory.Papers.TwoPartyKLBarriers.bern` (`def`, L117)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.bern :
ℝ → Bool → ℝ
:=
fun v b => if b = true then v else 1 - v
```

### `DPTheory.Papers.TwoPartyKLBarriers.mix` (`def`, L125)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.mix :
{Ω : Type} → ℝ → (Ω → ℝ) → (Ω → ℝ) → Ω → ℝ
:=
fun {Ω} q a b i => q * a i + (1 - q) * b i
```

### `DPTheory.Papers.TwoPartyKLBarriers.post` (`def`, L161)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.post :
ℝ → ℝ → ℝ
:=
fun v r => v * (1 + r) / (1 + (2 * v - 1) * r)
```

### `DPTheory.Papers.TwoPartyKLBarriers.repeated` (`def`, L222)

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

### `DPTheory.Papers.TwoPartyKLBarriers.mismatch` (`def`, L279)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.mismatch :
ℝ → ℝ → ℝ
:=
fun p v => v * p / (v * p + (1 - v) * (1 - p))
```

### `DPTheory.Papers.TwoPartyKLBarriers.interval` (`def`, L296)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.interval :
ℕ → ℕ → Bool → ℕ × ℕ
:=
fun k a flip => if flip = true then (0, a) else (a, 2 ^ k)
```

### `DPTheory.Papers.TwoPartyKLBarriers.bucket` (`def`, L306)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.bucket :
ℕ → (m : ℕ) → Fin m → ℕ
:=
fun B m i => B / m + if ↑i < B % m then 1 else 0
```

### `DPTheory.Papers.TwoPartyKLBarriers.rounded` (`def`, L321)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.rounded :
ℕ → (m : ℕ) → Fin m → ℝ
:=
fun B m i => ↑(DPTheory.Papers.TwoPartyKLBarriers.bucket B m i) / ↑B
```

### `DPTheory.Papers.TwoPartyKLBarriers.independent` (`def`, L389)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.independent :
{A B : Type} → (A → ℝ) → (B → ℝ) → A × B → ℝ
:=
fun {A B} a b x => a x.1 * b x.2
```

### `DPTheory.Papers.TwoPartyKLBarriers.expVal` (`def`, L399)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.expVal :
{Ω : Type} → [Fintype Ω] → (Ω → ℝ) → (Ω → ℝ) → ℝ
:=
fun {Ω} [Fintype Ω] p f => ∑ x, p x * f x
```

### `DPTheory.Papers.TwoPartyKLBarriers.splitRows` (`def`, L410)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.splitRows :
{A B : Type} → (t : ℕ) → (Fin t → A × B) ≃ (Fin t → A) × (Fin t → B)
:=
fun {A B} t =>
  { toFun := fun x => (fun i => (x i).1, fun i => (x i).2), invFun := fun x i => (x.1 i, x.2 i),
    left_inv := ⋯, right_inv := ⋯ }
```

### `DPTheory.Papers.TwoPartyKLBarriers.Tree` (`inductive`, L433)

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

### `DPTheory.Papers.TwoPartyKLBarriers.startedRows` (`def`, L439)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.startedRows :
{X : Type} → {m t : ℕ} → m ≤ t → (Fin t → X) → Fin m → X
:=
fun {X} {m t} h x i => x (Fin.castLE h i)
```

### `DPTheory.Papers.TwoPartyKLBarriers.hit` (`def`, L442)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.hit :
Bool → Bool → ℝ
:=
fun x y => if x = y then 1 else 0
```

### `DPTheory.Papers.TwoPartyKLBarriers.best` (`def`, L444)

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

### `DPTheory.Papers.TwoPartyKLBarriers.restrictWeight` (`def`, L452)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.restrictWeight :
{X : Type} → (X → ℝ) → (X → Bool) → Bool → X → ℝ
:=
fun {X} a s c x => if s x = c then a x else 0
```

### `DPTheory.Papers.TwoPartyKLBarriers.Result` (`structure`, L455)

```lean
structure DPTheory.Papers.TwoPartyKLBarriers.Result : Type where
  .started : DPTheory.Papers.TwoPartyKLBarriers.Result → ℕ
  .target : DPTheory.Papers.TwoPartyKLBarriers.Result → Bool
  .decoded : DPTheory.Papers.TwoPartyKLBarriers.Result → Bool
  .predicted : DPTheory.Papers.TwoPartyKLBarriers.Result → Bool
```

### `DPTheory.Papers.TwoPartyKLBarriers.play` (`def`, L463)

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

### `DPTheory.Papers.TwoPartyKLBarriers.Result.gap` (`def`, L475)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.Result.gap :
DPTheory.Papers.TwoPartyKLBarriers.Result → ℝ
:=
fun r =>
  DPTheory.Papers.TwoPartyKLBarriers.hit r.target r.decoded -
    DPTheory.Papers.TwoPartyKLBarriers.hit r.target r.predicted
```

### `DPTheory.Papers.TwoPartyKLBarriers.run` (`def`, L542)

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

### `DPTheory.Papers.TwoPartyKLBarriers.success` (`def`, L545)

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

### `DPTheory.Papers.TwoPartyKLBarriers.predict` (`def`, L550)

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

### `DPTheory.Papers.TwoPartyKLBarriers.Cube` (`abbrev`, L582)

```lean
abbrev DPTheory.Papers.TwoPartyKLBarriers.Cube :
ℕ → Type
:=
fun n => Fin n → Bool
```

### `DPTheory.Papers.TwoPartyKLBarriers.uniformInputs` (`def`, L585)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.uniformInputs :
(n : ℕ) →
  PMF (DPTheory.Papers.TwoPartyKLBarriers.Cube n × DPTheory.Papers.TwoPartyKLBarriers.Cube n)
:=
fun n => PMF.ofFintype (fun x => ENNReal.ofReal (1 / (2 ^ n * 2 ^ n))) ⋯
```

### `DPTheory.Papers.TwoPartyKLBarriers.contribution` (`def`, L591)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.contribution :
Bool → Bool → Bool → ℤ
:=
fun sign x y => if (if sign = true then x == y else x && y) = true then 1 else 0
```

### `DPTheory.Papers.TwoPartyKLBarriers.count` (`def`, L594)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.count :
{n : ℕ} →
  Bool → DPTheory.Papers.TwoPartyKLBarriers.Cube n → DPTheory.Papers.TwoPartyKLBarriers.Cube n → ℤ
:=
fun {n} sign y x => ∑ i, DPTheory.Papers.TwoPartyKLBarriers.contribution sign (x i) (y i)
```

### `DPTheory.Papers.TwoPartyKLBarriers.estimate` (`def`, L596)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.estimate :
Bool → ℕ → ℤ → ℤ
:=
fun sign n w => if sign = true then 2 * w - ↑n else w
```

### `DPTheory.Papers.TwoPartyKLBarriers.inner` (`def`, L598)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.inner :
{n : ℕ} →
  Bool → DPTheory.Papers.TwoPartyKLBarriers.Cube n → DPTheory.Papers.TwoPartyKLBarriers.Cube n → ℤ
:=
fun {n} sign x y =>
  DPTheory.Papers.TwoPartyKLBarriers.estimate sign n
    (DPTheory.Papers.TwoPartyKLBarriers.count sign y x)
```

### `DPTheory.Papers.TwoPartyKLBarriers.aliceView` (`def`, L623)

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

### `DPTheory.Papers.TwoPartyKLBarriers.bobView` (`def`, L626)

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

### `DPTheory.Papers.TwoPartyKLBarriers.channel` (`def`, L639)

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

### `DPTheory.Papers.TwoPartyKLBarriers.Forced` (`inductive`, L687)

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

### `DPTheory.Papers.TwoPartyKLBarriers.mass` (`def`, L692)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.mass :
{A : Type} → [Fintype A] → (A → ℝ) → ℝ
:=
fun {A} [Fintype A] a => ∑ x, a x
```

### `DPTheory.Papers.TwoPartyKLBarriers.normalize` (`def`, L693)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.normalize :
{A : Type} → [Fintype A] → (A → ℝ) → A → ℝ
:=
fun {A} [Fintype A] a x => a x / DPTheory.Papers.TwoPartyKLBarriers.mass a
```

### `DPTheory.Papers.TwoPartyKLBarriers.SubLaw` (`def`, L703)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.SubLaw :
{X : Type} → (X → ℝ) → (X → ℝ) → Prop
:=
fun {X} a p => ∀ (i : X), 0 ≤ p i ∧ (a i = 0 ∨ a i = p i)
```

### `DPTheory.Papers.TwoPartyKLBarriers.forcedKL` (`def`, L759)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.forcedKL :
{A : Type} →
  [Fintype A] → {s : ℕ} → DPTheory.Papers.TwoPartyKLBarriers.Forced A s → (A → ℝ) → (A → ℝ) → ℝ
:=
fun {A} [inst : Fintype A] {s} T a p =>
  DPTheory.Papers.TwoPartyKLBarriers.Forced.brecOn (motive := fun {s} T => (A → ℝ) → (A → ℝ) → ℝ) T
    (@DPTheory.Papers.TwoPartyKLBarriers.forcedKL._f A inst) a p
```

### `DPTheory.Papers.TwoPartyKLBarriers.asPMF` (`def`, L803)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.asPMF :
{Ω : Type} → [inst : Fintype Ω] → (p : Ω → ℝ) → DPTheory.Papers.TwoPartyKLBarriers.Law p → PMF Ω
:=
fun {Ω} [Fintype Ω] p hp => PMF.ofFintype (fun i => ENNReal.ofReal (p i)) ⋯
```

### `DPTheory.Papers.TwoPartyKLBarriers.mutualInfo` (`def`, L815)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.mutualInfo :
{A B : Type} → [Fintype A] → [Fintype B] → (A × B → ℝ) → ℝ
:=
fun {A B} [Fintype A] [Fintype B] p =>
  DPTheory.klDivFin p
    (DPTheory.Papers.TwoPartyKLBarriers.independent (fun x => ∑ y, p (x, y)) fun y => ∑ x, p (x, y))
```

### `DPTheory.Papers.TwoPartyKLBarriers.fair` (`def`, L818)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.fair :
Bool → ℝ
:=
DPTheory.Papers.TwoPartyKLBarriers.bern (1 / 2)
```

### `DPTheory.Papers.TwoPartyKLBarriers.trials` (`def`, L824)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.trials :
(n : ℕ) → ℝ → ℝ → Bool → (Fin n → Bool) → ℝ
:=
fun n v r i => DPTheory.Papers.TwoPartyKLBarriers.repeated n v r (if i = true then 1 else 0)
```

### `DPTheory.Papers.TwoPartyKLBarriers.signalRow` (`def`, L827)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.signalRow :
(n : ℕ) → ℝ → ℝ → Bool × DPTheory.Papers.TwoPartyKLBarriers.Cube n → ℝ
:=
fun n v r z =>
  DPTheory.Papers.TwoPartyKLBarriers.fair z.1 *
    DPTheory.Papers.TwoPartyKLBarriers.trials n v r z.1 z.2
```

### `DPTheory.Papers.TwoPartyKLBarriers.Sender` (`abbrev`, L896)

```lean
abbrev DPTheory.Papers.TwoPartyKLBarriers.Sender :
ℕ → Type → Type
:=
fun n R => DPTheory.Papers.TwoPartyKLBarriers.Cube n × DPTheory.Papers.TwoPartyKLBarriers.Cube n × R
```

### `DPTheory.Papers.TwoPartyKLBarriers.Tape` (`abbrev`, L897)

```lean
abbrev DPTheory.Papers.TwoPartyKLBarriers.Tape :
ℕ → ℕ → Type → Type
:=
fun n k S => DPTheory.Papers.TwoPartyKLBarriers.Cube n × (Fin n → Fin (2 ^ k)) × S
```

### `DPTheory.Papers.TwoPartyKLBarriers.Receiver` (`abbrev`, L898)

```lean
abbrev DPTheory.Papers.TwoPartyKLBarriers.Receiver :
ℕ → ℕ → Type → Type → Type
:=
fun n k S Z => DPTheory.Papers.TwoPartyKLBarriers.Tape n k S × Z
```

### `DPTheory.Papers.TwoPartyKLBarriers.report` (`def`, L900)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.report :
{k : ℕ} → Fin (2 ^ k + 1) → Bool → Fin (2 ^ k) → Bool
:=
fun {k} a y tape => y ^^ decide (↑tape < ↑a)
```

### `DPTheory.Papers.TwoPartyKLBarriers.Addresses` (`abbrev`, L903)

```lean
abbrev DPTheory.Papers.TwoPartyKLBarriers.Addresses :
ℕ → Type
:=
fun n => Finset (ℕ × Fin n)
```

### `DPTheory.Papers.TwoPartyKLBarriers.holes` (`def`, L905)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.holes :
{n : ℕ} →
  DPTheory.Papers.TwoPartyKLBarriers.Addresses n →
    DPTheory.Papers.TwoPartyKLBarriers.Addresses n → ℕ → ℕ
:=
fun {n} X Y r => {i | (r, i) ∉ X ∧ (r, i) ∉ Y}.card
```

### `DPTheory.Papers.TwoPartyKLBarriers.Reveal` (`inductive`, L908)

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

### `DPTheory.Papers.TwoPartyKLBarriers.Reveal.tree` (`def`, L936)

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

### `DPTheory.Papers.TwoPartyKLBarriers.Reveal.freeze` (`def`, L950)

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

### `DPTheory.Papers.TwoPartyKLBarriers.overlap` (`def`, L989)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.overlap :
{A : Type} → [Fintype A] → {K : ℕ} → (A → ℝ) → (Fin K → A → ℝ) → Fin K → Fin K → ℝ
:=
fun {A} [Fintype A] {K} w r i j => ∑ v, w v * r i v * r j v
```

### `DPTheory.Papers.TwoPartyKLBarriers.flips` (`def`, L1068)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.flips :
{n : ℕ} → DPTheory.Papers.TwoPartyKLBarriers.Cube n → ℝ
:=
fun {n} x => ∑ i, if x i = true then 1 else 0
```

### `DPTheory.Papers.TwoPartyKLBarriers.bits` (`def`, L1069)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.bits :
{n : ℕ} → (Fin n → ℝ) → DPTheory.Papers.TwoPartyKLBarriers.Cube n → ℝ
:=
fun {n} p x => ∏ i, DPTheory.Papers.TwoPartyKLBarriers.bern (p i) (x i)
```

### `DPTheory.Papers.TwoPartyKLBarriers.coin` (`def`, L1169)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.coin :
Bool → Bool → ℝ
:=
fun x y => if x = y then 33 / 64 else 31 / 64
```

### `DPTheory.Papers.TwoPartyKLBarriers.Pair` (`abbrev`, L1174)

```lean
abbrev DPTheory.Papers.TwoPartyKLBarriers.Pair :
Type
:=
Bool × Bool
```

### `DPTheory.Papers.TwoPartyKLBarriers.row` (`def`, L1176)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.row :
DPTheory.Papers.TwoPartyKLBarriers.Pair × DPTheory.Papers.TwoPartyKLBarriers.Pair → ℝ
:=
fun v =>
  1 / 4 * DPTheory.Papers.TwoPartyKLBarriers.coin v.2.1 v.1.2 *
    DPTheory.Papers.TwoPartyKLBarriers.coin (v.1.1 && v.2.1) v.2.2
```

### `DPTheory.Papers.TwoPartyKLBarriers.flat` (`def`, L1179)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.flat :
DPTheory.Papers.TwoPartyKLBarriers.Pair → ℝ
:=
fun x => 1 / 4
```

### `DPTheory.Papers.TwoPartyKLBarriers.rowPMF` (`def`, L1193)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.rowPMF :
PMF (DPTheory.Papers.TwoPartyKLBarriers.Pair × DPTheory.Papers.TwoPartyKLBarriers.Pair)
:=
DPTheory.Papers.TwoPartyKLBarriers.asPMF DPTheory.Papers.TwoPartyKLBarriers.row
  DPTheory.Papers.TwoPartyKLBarriers.rowLaw
```

### `DPTheory.Papers.TwoPartyKLBarriers.coinPMF` (`def`, L1195)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.coinPMF :
Bool → PMF Bool
:=
fun x => DPTheory.Papers.TwoPartyKLBarriers.asPMF (DPTheory.Papers.TwoPartyKLBarriers.coin x) ⋯
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.Cube` (`abbrev`, L1283)

```lean
abbrev DPTheory.Papers.TwoPartyKLBarriers.Compiler.Cube :
ℕ → Type
:=
fun d => Fin d → Bool
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.signBit` (`def`, L1286)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.Compiler.signBit :
Bool → ℝ
:=
fun b => if b = true then -1 else 1
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.walsh` (`def`, L1288)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.Compiler.walsh :
{d : ℕ} →
  DPTheory.Papers.TwoPartyKLBarriers.Compiler.Cube d →
    DPTheory.Papers.TwoPartyKLBarriers.Compiler.Cube d → ℝ
:=
fun {d} w s => ∏ i, DPTheory.Papers.TwoPartyKLBarriers.Compiler.signBit (w i && s i)
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.coeff` (`def`, L1290)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.Compiler.coeff :
{d : ℕ} →
  (DPTheory.Papers.TwoPartyKLBarriers.Compiler.Cube d → ℝ) →
    DPTheory.Papers.TwoPartyKLBarriers.Compiler.Cube d → ℝ
:=
fun {d} g w =>
  (↑(Fintype.card (DPTheory.Papers.TwoPartyKLBarriers.Compiler.Cube d)))⁻¹ *
    ∑ s, DPTheory.Papers.TwoPartyKLBarriers.Compiler.walsh w s * g s
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.single` (`def`, L1339)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.Compiler.single :
{d : ℕ} → Fin d → DPTheory.Papers.TwoPartyKLBarriers.Compiler.Cube d
:=
fun {d} j i => decide (i = j)
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.singletonCoeff` (`def`, L1349)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.Compiler.singletonCoeff :
{d : ℕ} → (DPTheory.Papers.TwoPartyKLBarriers.Compiler.Cube d → ℂ) → Fin d → ℂ
:=
fun {d} g j =>
  (↑(Fintype.card (DPTheory.Papers.TwoPartyKLBarriers.Compiler.Cube d)))⁻¹ *
    ∑ s, ↑(DPTheory.Papers.TwoPartyKLBarriers.Compiler.signBit (s j)) * g s
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.constantCoeff` (`def`, L1352)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.Compiler.constantCoeff :
{d : ℕ} → (DPTheory.Papers.TwoPartyKLBarriers.Compiler.Cube d → ℂ) → ℂ
:=
fun {d} g => (↑(Fintype.card (DPTheory.Papers.TwoPartyKLBarriers.Compiler.Cube d)))⁻¹ * ∑ s, g s
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.flipSign` (`def`, L1380)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.Compiler.flipSign :
{d : ℕ} →
  DPTheory.Papers.TwoPartyKLBarriers.Compiler.Cube d →
    Fin d → DPTheory.Papers.TwoPartyKLBarriers.Compiler.Cube d
:=
fun {d} z j i => if i = j then !z i else z i
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.dotSigns` (`def`, L1382)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.Compiler.dotSigns :
{d : ℕ} →
  DPTheory.Papers.TwoPartyKLBarriers.Compiler.Cube d →
    DPTheory.Papers.TwoPartyKLBarriers.Compiler.Cube d → ℝ
:=
fun {d} z s =>
  ∑ i,
    DPTheory.Papers.TwoPartyKLBarriers.Compiler.signBit (z i) *
      DPTheory.Papers.TwoPartyKLBarriers.Compiler.signBit (s i)
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.phase` (`def`, L1384)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.Compiler.phase :
{d : ℕ} →
  (DPTheory.Papers.TwoPartyKLBarriers.Compiler.Cube d → ℝ) →
    ℝ →
      DPTheory.Papers.TwoPartyKLBarriers.Compiler.Cube d →
        DPTheory.Papers.TwoPartyKLBarriers.Compiler.Cube d → ℂ
:=
fun {d} f t z s =>
  Complex.exp (↑(t * (f s - DPTheory.Papers.TwoPartyKLBarriers.Compiler.dotSigns z s)) * Complex.I)
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.hashBit` (`def`, L1634)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.Compiler.hashBit :
{d : ℕ} →
  DPTheory.Papers.TwoPartyKLBarriers.Compiler.Cube d →
    DPTheory.Papers.TwoPartyKLBarriers.Compiler.Cube d → Bool
:=
fun {d} w s => decide (DPTheory.Papers.TwoPartyKLBarriers.Compiler.walsh w s = -1)
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.pairTest` (`def`, L1696)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.Compiler.pairTest :
{Ω : Type} → [Fintype Ω] → (Ω → ℝ) → (Ω → ℝ) → (Ω → Ω → ℝ) → ℝ
:=
fun {Ω} [Fintype Ω] p q D => ∑ i, p i * ∑ j, q j * D i j
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.ciphertext` (`def`, L1724)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.Compiler.ciphertext :
(Bool → Bool) → (Bool → Bool) → Bool → Bool → Bool → Bool
:=
fun x A c C i => x i ^^ A (i ^^ (c ^^ C))
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.shares` (`def`, L1739)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.Compiler.shares :
Bool → Bool → Bool → Fin 3 → Bool
:=
fun x a b => ![a, b, x ^^ a ^^ b]
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.parity` (`def`, L1741)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.Compiler.parity :
(Fin 3 → Bool) → Bool
:=
fun v => v 0 ^^ v 1 ^^ v 2
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.selectShare` (`def`, L1752)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.Compiler.selectShare :
Bool → Bool → (Fin 3 → Bool) → (Fin 3 → Bool) → Fin 3 → Bool
:=
fun x₀ x₁ u c j => u j ^^ c j && (x₀ ^^ x₁)
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.majority` (`def`, L1800)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.Compiler.majority :
Bool → Bool → Bool → Bool
:=
fun a b c => a && b || a && c || b && c
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.markWeight` (`def`, L1805)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.Compiler.markWeight :
ℝ → Bool → ℝ
:=
fun p b => if b = true then p else 1 - p
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.tripleRisk` (`def`, L1807)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.Compiler.tripleRisk :
ℝ → ℝ → ℝ → (Bool → Bool → Bool → Bool) → ℝ
:=
fun p q r bad =>
  ∑ a,
    ∑ b,
      ∑ c,
        if bad a b c = true then
          DPTheory.Papers.TwoPartyKLBarriers.Compiler.markWeight p a *
              DPTheory.Papers.TwoPartyKLBarriers.Compiler.markWeight q b *
            DPTheory.Papers.TwoPartyKLBarriers.Compiler.markWeight r c
        else 0
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.Bounds` (`structure`, L1828)

```lean
structure DPTheory.Papers.TwoPartyKLBarriers.Compiler.Bounds : Type where
  .p : DPTheory.Papers.TwoPartyKLBarriers.Compiler.Bounds → ℝ
  .q : DPTheory.Papers.TwoPartyKLBarriers.Compiler.Bounds → ℝ
  .r : DPTheory.Papers.TwoPartyKLBarriers.Compiler.Bounds → ℝ
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.messageSharing` (`def`, L1833)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.Compiler.messageSharing :
DPTheory.Papers.TwoPartyKLBarriers.Compiler.Bounds →
  DPTheory.Papers.TwoPartyKLBarriers.Compiler.Bounds
:=
fun b => { p := 3 * b.p, q := b.q ^ 3, r := 3 * b.r }
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.choiceSharing` (`def`, L1834)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.Compiler.choiceSharing :
DPTheory.Papers.TwoPartyKLBarriers.Compiler.Bounds →
  DPTheory.Papers.TwoPartyKLBarriers.Compiler.Bounds
:=
fun b => { p := b.p ^ 3, q := 3 * b.q, r := 3 * b.r }
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.correctErrors` (`def`, L1835)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.Compiler.correctErrors :
DPTheory.Papers.TwoPartyKLBarriers.Compiler.Bounds →
  DPTheory.Papers.TwoPartyKLBarriers.Compiler.Bounds
:=
fun b => { p := 3 * b.p, q := 3 * b.q, r := 3 * b.r ^ 2 }
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.amplify` (`def`, L1836)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.Compiler.amplify :
DPTheory.Papers.TwoPartyKLBarriers.Compiler.Bounds →
  DPTheory.Papers.TwoPartyKLBarriers.Compiler.Bounds
:=
fun b =>
  DPTheory.Papers.TwoPartyKLBarriers.Compiler.correctErrors
    (DPTheory.Papers.TwoPartyKLBarriers.Compiler.choiceSharing
      (DPTheory.Papers.TwoPartyKLBarriers.Compiler.messageSharing b))
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.initial` (`def`, L1843)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.Compiler.initial :
DPTheory.Papers.TwoPartyKLBarriers.Compiler.Bounds
:=
{ p := 3e-3, q := 41e-3, r := 2e-3 }
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.levels` (`def`, L1845)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.Compiler.levels :
ℕ → DPTheory.Papers.TwoPartyKLBarriers.Compiler.Bounds
:=
fun x => Nat.brecOn x DPTheory.Papers.TwoPartyKLBarriers.Compiler.levels._f
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.rate` (`def`, L1849)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.Compiler.rate :
ℕ → ℝ
:=
fun t => (1 / 2) ^ 2 ^ t
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.depth` (`def`, L1880)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.Compiler.depth :
ℕ → ℕ
:=
fun κ => (Nat.log 2 κ).succ
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.leaves` (`def`, L1881)

```lean
def DPTheory.Papers.TwoPartyKLBarriers.Compiler.leaves :
ℕ → ℕ
:=
fun t => 27 ^ t
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (116)

### `DPTheory.Papers.TwoPartyKLBarriers.sum_iid` (`theorem`, L74)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.sum_iid :
∀ {Ω : Type} [inst : Fintype Ω] (n : ℕ) (p : Ω → ℝ),
  ∑ x, DPTheory.Papers.TwoPartyKLBarriers.iid n p x = (∑ i, p i) ^ n
```

### `DPTheory.Papers.TwoPartyKLBarriers.Law.iidLaw` (`theorem`, L78)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Law.iidLaw :
∀ {Ω : Type} [inst : Fintype Ω] {p : Ω → ℝ},
  DPTheory.Papers.TwoPartyKLBarriers.Law p →
    ∀ (n : ℕ), DPTheory.Papers.TwoPartyKLBarriers.Law (DPTheory.Papers.TwoPartyKLBarriers.iid n p)
```

### `DPTheory.Papers.TwoPartyKLBarriers.iid_pos` (`theorem`, L82)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.iid_pos :
∀ {Ω : Type} {p : Ω → ℝ},
  (∀ (i : Ω), 0 < p i) → ∀ (n : ℕ) (x : Fin n → Ω), 0 < DPTheory.Papers.TwoPartyKLBarriers.iid n p x
```

### `DPTheory.Papers.TwoPartyKLBarriers.chi_second` (`theorem`, L85)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.chi_second :
∀ {Ω : Type} [inst : Fintype Ω] {p q : Ω → ℝ},
  DPTheory.Papers.TwoPartyKLBarriers.Law p →
    DPTheory.Papers.TwoPartyKLBarriers.Law q →
      (∀ (i : Ω), 0 < q i) → 1 + DPTheory.chiSqFin p q = ∑ i, p i ^ 2 / q i
```

### `DPTheory.Papers.TwoPartyKLBarriers.chi_product` (`theorem`, L94)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.chi_product :
∀ {Ω : Type} [inst : Fintype Ω] {p q : Ω → ℝ},
  DPTheory.Papers.TwoPartyKLBarriers.Law p →
    DPTheory.Papers.TwoPartyKLBarriers.Law q →
      (∀ (i : Ω), 0 < q i) →
        ∀ (n : ℕ),
          1 +
              DPTheory.chiSqFin (DPTheory.Papers.TwoPartyKLBarriers.iid n p)
                (DPTheory.Papers.TwoPartyKLBarriers.iid n q) =
            (1 + DPTheory.chiSqFin p q) ^ n
```

### `DPTheory.Papers.TwoPartyKLBarriers.chi_repeat` (`theorem`, L100)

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

### `DPTheory.Papers.TwoPartyKLBarriers.bernLaw` (`theorem`, L119)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.bernLaw :
∀ {v : ℝ},
  v ∈ Set.Icc 0 1 →
    DPTheory.Papers.TwoPartyKLBarriers.Law (DPTheory.Papers.TwoPartyKLBarriers.bern v)
```

### `DPTheory.Papers.TwoPartyKLBarriers.mixLaw` (`theorem`, L127)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.mixLaw :
∀ {Ω : Type} [inst : Fintype Ω] {a b : Ω → ℝ},
  DPTheory.Papers.TwoPartyKLBarriers.Law a →
    DPTheory.Papers.TwoPartyKLBarriers.Law b →
      ∀ {q : ℝ},
        q ∈ Set.Icc 0 1 →
          DPTheory.Papers.TwoPartyKLBarriers.Law (DPTheory.Papers.TwoPartyKLBarriers.mix q a b)
```

### `DPTheory.Papers.TwoPartyKLBarriers.mix_pos` (`theorem`, L134)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.mix_pos :
∀ {Ω : Type} {a b : Ω → ℝ},
  (∀ (i : Ω), 0 < a i) →
    (∀ (i : Ω), 0 < b i) →
      ∀ {q : ℝ}, q ∈ Set.Icc 0 1 → ∀ (i : Ω), 0 < DPTheory.Papers.TwoPartyKLBarriers.mix q a b i
```

### `DPTheory.Papers.TwoPartyKLBarriers.chi_mix` (`theorem`, L142)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.chi_mix :
∀ {Ω : Type} [inst : Fintype Ω] {a b : Ω → ℝ},
  (∀ (i : Ω), 0 < a i) →
    (∀ (i : Ω), 0 < b i) →
      ∀ {q : ℝ},
        q ∈ Set.Icc 0 1 →
          ∀ (u : ℝ),
            DPTheory.chiSqFin (DPTheory.Papers.TwoPartyKLBarriers.mix u a b)
                (DPTheory.Papers.TwoPartyKLBarriers.mix q a b) ≤
              (u - q) ^ 2 * (q * DPTheory.chiSqFin b a + (1 - q) * DPTheory.chiSqFin a b)
```

### `DPTheory.Papers.TwoPartyKLBarriers.post_bounds` (`theorem`, L163)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.post_bounds :
∀ {v r : ℝ},
  v ∈ Set.Ioo 0 1 →
    |r| ≤ 1 / 4 →
      3 / 4 ≤ 1 + (2 * v - 1) * r ∧
        ∀ (i : Bool),
          0 <
            DPTheory.Papers.TwoPartyKLBarriers.bern (DPTheory.Papers.TwoPartyKLBarriers.post v r) i
```

### `DPTheory.Papers.TwoPartyKLBarriers.chi_post` (`theorem`, L180)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.chi_post :
∀ {v r : ℝ},
  v ∈ Set.Ioo 0 1 →
    |r| ≤ 1 / 4 →
      DPTheory.chiSqFin
          (DPTheory.Papers.TwoPartyKLBarriers.bern (DPTheory.Papers.TwoPartyKLBarriers.post v r))
          (DPTheory.Papers.TwoPartyKLBarriers.bern
            (DPTheory.Papers.TwoPartyKLBarriers.post v (-r))) ≤
        25 * r ^ 2
```

### `DPTheory.Papers.TwoPartyKLBarriers.repeated_posterior_KL` (`theorem`, L225)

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

### `DPTheory.Papers.TwoPartyKLBarriers.posterior_mismatch` (`theorem`, L282)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.posterior_mismatch :
∀ {p r : ℝ},
  p ∈ Set.Icc 0 1 →
    |r| ≤ 1 / 4 →
      DPTheory.Papers.TwoPartyKLBarriers.mismatch p ((1 + r) / 2) ≤ 5 * p / (3 + 2 * p) ∧
        5 * p / (3 + 2 * p) ≤ 5 / 3 * p
```

### `DPTheory.Papers.TwoPartyKLBarriers.tape_interval` (`theorem`, L300)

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

### `DPTheory.Papers.TwoPartyKLBarriers.bucket_sum` (`theorem`, L310)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.bucket_sum :
∀ (B m : ℕ), 0 < m → ∑ i, DPTheory.Papers.TwoPartyKLBarriers.bucket B m i = B
```

### `DPTheory.Papers.TwoPartyKLBarriers.roundedLaw` (`theorem`, L323)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.roundedLaw :
∀ {B m : ℕ},
  0 < B →
    0 < m → DPTheory.Papers.TwoPartyKLBarriers.Law (DPTheory.Papers.TwoPartyKLBarriers.rounded B m)
```

### `DPTheory.Papers.TwoPartyKLBarriers.bucket_error` (`theorem`, L328)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.bucket_error :
∀ {B m : ℕ},
  0 < B →
    0 < m → ∀ (i : Fin m), |DPTheory.Papers.TwoPartyKLBarriers.rounded B m i - 1 / ↑m| ≤ 1 / ↑B
```

### `DPTheory.Papers.TwoPartyKLBarriers.threshold_interval_budget` (`theorem`, L346)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.threshold_interval_budget :
∀ {m k : ℕ},
  0 < m →
    m ≤ 2 ^ k →
      ∀ (n : ℕ),
        DPTheory.Papers.TwoPartyKLBarriers.Law
            (DPTheory.Papers.TwoPartyKLBarriers.rounded (2 ^ (k + n ^ 2)) m) ∧
          ∑ i, |DPTheory.Papers.TwoPartyKLBarriers.rounded (2 ^ (k + n ^ 2)) m i - 1 / ↑m| ≤
            1 / 2 ^ n ^ 2
```

### `DPTheory.Papers.TwoPartyKLBarriers.iid_expect` (`theorem`, L358)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.iid_expect :
∀ {Ω : Type} [inst : Fintype Ω] {p : Ω → ℝ},
  DPTheory.Papers.TwoPartyKLBarriers.Law p →
    ∀ {n : ℕ} (i : Fin n) (f : Ω → ℝ),
      ∑ x, DPTheory.Papers.TwoPartyKLBarriers.iid n p x * f (x i) = ∑ a, p a * f a
```

### `DPTheory.Papers.TwoPartyKLBarriers.iid_KL` (`theorem`, L371)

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

### `DPTheory.Papers.TwoPartyKLBarriers.independentLaw` (`theorem`, L394)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.independentLaw :
∀ {A B : Type} [inst : Fintype A] [inst_1 : Fintype B] {a : A → ℝ} {b : B → ℝ},
  DPTheory.Papers.TwoPartyKLBarriers.Law a →
    DPTheory.Papers.TwoPartyKLBarriers.Law b →
      DPTheory.Papers.TwoPartyKLBarriers.Law (DPTheory.Papers.TwoPartyKLBarriers.independent a b)
```

### `DPTheory.Papers.TwoPartyKLBarriers.transfer` (`theorem`, L401)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.transfer :
∀ {Ω : Type} [inst : Fintype Ω] {p q f : Ω → ℝ},
  (∀ (x : Ω), |f x| ≤ 1) →
    DPTheory.Papers.TwoPartyKLBarriers.expVal p f - DPTheory.Papers.TwoPartyKLBarriers.expVal q f ≤
      2 * DPTheory.tvFin p q
```

### `DPTheory.Papers.TwoPartyKLBarriers.independent_sum` (`theorem`, L417)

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

### `DPTheory.Papers.TwoPartyKLBarriers.best_spec` (`theorem`, L447)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.best_spec :
∀ {A : Type} [inst : Fintype A] (a : A → ℝ) (f : A → Bool) (b : Bool),
  ∑ i, a i * DPTheory.Papers.TwoPartyKLBarriers.hit (f i) b ≤
    ∑ i,
      a i *
        DPTheory.Papers.TwoPartyKLBarriers.hit (f i) (DPTheory.Papers.TwoPartyKLBarriers.best a f)
```

### `DPTheory.Papers.TwoPartyKLBarriers.Result.bound` (`theorem`, L477)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Result.bound :
∀ (r : DPTheory.Papers.TwoPartyKLBarriers.Result), |r.gap| ≤ 1
```

### `DPTheory.Papers.TwoPartyKLBarriers.public_count` (`theorem`, L482)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.public_count :
∀ {A B : Type} [inst : Fintype A] {t m : ℕ} (a : (Fin t → A) → ℝ) (branch : Bool) (x : Fin t → A)
  (y : Fin t → B) (T : DPTheory.Papers.TwoPartyKLBarriers.Tree A B t m) (h : m ≤ t),
  m ≤ (DPTheory.Papers.TwoPartyKLBarriers.play a branch x y T h).started ∧
    (DPTheory.Papers.TwoPartyKLBarriers.play a branch x y T h).started ≤ t
```

### `DPTheory.Papers.TwoPartyKLBarriers.split_alice` (`theorem`, L493)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.split_alice :
∀ {A B : Type} [inst : Fintype A] [inst_1 : Fintype B] (a : A → ℝ) (b : B → ℝ) (s : A → Bool)
  (f : Bool → A → B → ℝ),
  ∑ x, ∑ y, a x * b y * f (s x) x y =
    ∑ c, ∑ x, ∑ y, DPTheory.Papers.TwoPartyKLBarriers.restrictWeight a s c x * b y * f c x y
```

### `DPTheory.Papers.TwoPartyKLBarriers.split_bob` (`theorem`, L501)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.split_bob :
∀ {A B : Type} [inst : Fintype A] [inst_1 : Fintype B] (a : A → ℝ) (b : B → ℝ) (s : B → Bool)
  (f : Bool → A → B → ℝ),
  ∑ x, ∑ y, a x * b y * f (s y) x y =
    ∑ c, ∑ x, ∑ y, a x * DPTheory.Papers.TwoPartyKLBarriers.restrictWeight b s c y * f c x y
```

### `DPTheory.Papers.TwoPartyKLBarriers.independent_prediction` (`theorem`, L512)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.independent_prediction :
∀ {A B : Type} [inst : Fintype A] [inst_1 : Fintype B] {t m : ℕ}
  (T : DPTheory.Papers.TwoPartyKLBarriers.Tree A B t m) (h : m ≤ t) (a : (Fin t → A) → ℝ)
  (b : (Fin t → B) → ℝ),
  (∀ (i : Fin t → B), 0 ≤ b i) →
    ∑ x, ∑ y, a x * b y * (DPTheory.Papers.TwoPartyKLBarriers.play a false x y T h).gap ≤ 0
```

### `DPTheory.Papers.TwoPartyKLBarriers.finite_call_barrier` (`theorem`, L555)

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

### `DPTheory.Papers.TwoPartyKLBarriers.adjacent_cases` (`theorem`, L600)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.adjacent_cases :
∀ {n : ℕ} {x y : DPTheory.Papers.TwoPartyKLBarriers.Cube n},
  DPTheory.HammingAdj x y → (∀ (i : Fin n), x i = y i) ∨ ∃ i, ∀ (j : Fin n), j ≠ i → x j = y j
```

### `DPTheory.Papers.TwoPartyKLBarriers.sensitivity` (`theorem`, L611)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.sensitivity :
∀ {n : ℕ} (sign : Bool) (y x x' : DPTheory.Papers.TwoPartyKLBarriers.Cube n),
  DPTheory.HammingAdj x x' →
    |DPTheory.Papers.TwoPartyKLBarriers.count sign y x -
          DPTheory.Papers.TwoPartyKLBarriers.count sign y x'| ≤
      ↑1
```

### `DPTheory.Papers.TwoPartyKLBarriers.alice_prob` (`theorem`, L631)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.alice_prob :
∀ {n : ℕ} (η : ℝ) (x y : DPTheory.Papers.TwoPartyKLBarriers.Cube n),
  MeasureTheory.IsProbabilityMeasure (DPTheory.Papers.TwoPartyKLBarriers.aliceView η x y)
```

### `DPTheory.Papers.TwoPartyKLBarriers.bob_prob` (`theorem`, L636)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.bob_prob :
∀ {n : ℕ} (sign : Bool) {ε : ℝ} (he : 0 < ε) (x y : DPTheory.Papers.TwoPartyKLBarriers.Cube n),
  MeasureTheory.IsProbabilityMeasure (DPTheory.Papers.TwoPartyKLBarriers.bobView sign he x y)
```

### `DPTheory.Papers.TwoPartyKLBarriers.asymmetric_privacy` (`theorem`, L643)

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

### `DPTheory.Papers.TwoPartyKLBarriers.estimate_tail` (`theorem`, L661)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.estimate_tail :
∀ {n : ℕ} (sign : Bool) {ε : ℝ} (he : 0 < ε) (x y : DPTheory.Papers.TwoPartyKLBarriers.Cube n)
  (k : ℕ),
  (DPTheory.Papers.TwoPartyKLBarriers.bobView sign he x y)
      {v | 2 * ↑k < |v.2 - DPTheory.Papers.TwoPartyKLBarriers.inner sign x y|} ≤
    ENNReal.ofReal (Real.exp (-ε * ↑k))
```

### `DPTheory.Papers.TwoPartyKLBarriers.split_mass` (`theorem`, L695)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.split_mass :
∀ {A : Type} [inst : Fintype A] (a : A → ℝ) (s : A → Bool),
  DPTheory.Papers.TwoPartyKLBarriers.mass
        (DPTheory.Papers.TwoPartyKLBarriers.restrictWeight a s true) +
      DPTheory.Papers.TwoPartyKLBarriers.mass
        (DPTheory.Papers.TwoPartyKLBarriers.restrictWeight a s false) =
    DPTheory.Papers.TwoPartyKLBarriers.mass a
```

### `DPTheory.Papers.TwoPartyKLBarriers.SubLaw.split` (`theorem`, L707)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.SubLaw.split :
∀ {A : Type} {a p : A → ℝ},
  DPTheory.Papers.TwoPartyKLBarriers.SubLaw a p →
    ∀ (f : A → Bool) (c : Bool),
      DPTheory.Papers.TwoPartyKLBarriers.SubLaw
          (DPTheory.Papers.TwoPartyKLBarriers.restrictWeight a f c)
          (DPTheory.Papers.TwoPartyKLBarriers.restrictWeight p f c) ∧
        DPTheory.Papers.TwoPartyKLBarriers.SubLaw
          (DPTheory.Papers.TwoPartyKLBarriers.restrictWeight a f c) p
```

### `DPTheory.Papers.TwoPartyKLBarriers.SubLaw.bounds` (`theorem`, L716)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.SubLaw.bounds :
∀ {A : Type} [inst : Fintype A] {a p : A → ℝ},
  DPTheory.Papers.TwoPartyKLBarriers.SubLaw a p →
    0 ≤ DPTheory.Papers.TwoPartyKLBarriers.mass a ∧
      DPTheory.Papers.TwoPartyKLBarriers.mass a ≤ DPTheory.Papers.TwoPartyKLBarriers.mass p
```

### `DPTheory.Papers.TwoPartyKLBarriers.normalized_law` (`theorem`, L726)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.normalized_law :
∀ {A : Type} [inst : Fintype A] {a : A → ℝ},
  (∀ (i : A), 0 ≤ a i) →
    0 < DPTheory.Papers.TwoPartyKLBarriers.mass a →
      DPTheory.Papers.TwoPartyKLBarriers.Law (DPTheory.Papers.TwoPartyKLBarriers.normalize a)
```

### `DPTheory.Papers.TwoPartyKLBarriers.forced_leaf` (`theorem`, L733)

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

### `DPTheory.Papers.TwoPartyKLBarriers.forced_potential` (`theorem`, L765)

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

### `DPTheory.Papers.TwoPartyKLBarriers.forced_tree_KL` (`theorem`, L797)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.forced_tree_KL :
∀ {A : Type} [inst : Fintype A] {s : ℕ} (T : DPTheory.Papers.TwoPartyKLBarriers.Forced A s)
  {p : A → ℝ},
  DPTheory.Papers.TwoPartyKLBarriers.Law p →
    DPTheory.Papers.TwoPartyKLBarriers.forcedKL T p p ≤ ↑s * Real.log 2
```

### `DPTheory.Papers.TwoPartyKLBarriers.asPMF_real` (`theorem`, L808)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.asPMF_real :
∀ {Ω : Type} [inst : Fintype Ω] {p : Ω → ℝ} (hp : DPTheory.Papers.TwoPartyKLBarriers.Law p) (x : Ω),
  ((DPTheory.Papers.TwoPartyKLBarriers.asPMF p hp) x).toReal = p x
```

### `DPTheory.Papers.TwoPartyKLBarriers.fair_law` (`theorem`, L820)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.fair_law :
DPTheory.Papers.TwoPartyKLBarriers.Law DPTheory.Papers.TwoPartyKLBarriers.fair
```

### `DPTheory.Papers.TwoPartyKLBarriers.fair_pos` (`theorem`, L822)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.fair_pos :
∀ (i : Bool), 0 < DPTheory.Papers.TwoPartyKLBarriers.fair i
```

### `DPTheory.Papers.TwoPartyKLBarriers.trials_law` (`theorem`, L830)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.trials_law :
∀ {v r : ℝ},
  v ∈ Set.Ioo 0 1 →
    |r| ≤ 1 / 4 →
      ∀ (n : ℕ),
        ∀ u ∈ Set.Icc 0 1,
          DPTheory.Papers.TwoPartyKLBarriers.Law
              (DPTheory.Papers.TwoPartyKLBarriers.repeated n v r u) ∧
            ∀ (z : Fin n → Bool), 0 < DPTheory.Papers.TwoPartyKLBarriers.repeated n v r u z
```

### `DPTheory.Papers.TwoPartyKLBarriers.signal_marginals` (`theorem`, L839)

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

### `DPTheory.Papers.TwoPartyKLBarriers.signal_mutual_information` (`theorem`, L852)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.signal_mutual_information :
∀ {n : ℕ} {v r : ℝ},
  v ∈ Set.Ioo 0 1 →
    |r| ≤ 1 / 4 →
      25 * ↑n * r ^ 2 ≤ 1 →
        DPTheory.Papers.TwoPartyKLBarriers.mutualInfo
            (DPTheory.Papers.TwoPartyKLBarriers.signalRow n v r) ≤
          25 * ↑n * r ^ 2 * Real.log 2
```

### `DPTheory.Papers.TwoPartyKLBarriers.posterior_call_barrier` (`theorem`, L880)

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

### `DPTheory.Papers.TwoPartyKLBarriers.reveal_forced_budget` (`theorem`, L964)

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

### `DPTheory.Papers.TwoPartyKLBarriers.reveal_information_barrier` (`theorem`, L971)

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

### `DPTheory.Papers.TwoPartyKLBarriers.overlap_comm` (`theorem`, L992)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.overlap_comm :
∀ {A : Type} [inst : Fintype A] {K : ℕ} (w : A → ℝ) (r : Fin K → A → ℝ) (i j : Fin K),
  DPTheory.Papers.TwoPartyKLBarriers.overlap w r i j =
    DPTheory.Papers.TwoPartyKLBarriers.overlap w r j i
```

### `DPTheory.Papers.TwoPartyKLBarriers.delivery_overlap` (`theorem`, L997)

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

### `DPTheory.Papers.TwoPartyKLBarriers.bits_law` (`theorem`, L1071)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.bits_law :
∀ {n : ℕ} {p : Fin n → ℝ},
  (∀ (i : Fin n), p i ∈ Set.Icc 0 1) →
    DPTheory.Papers.TwoPartyKLBarriers.Law (DPTheory.Papers.TwoPartyKLBarriers.bits p)
```

### `DPTheory.Papers.TwoPartyKLBarriers.flip_tail` (`theorem`, L1078)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.flip_tail :
∀ {n : ℕ} {p : Fin n → ℝ},
  (∀ (i : Fin n), p i ∈ Set.Icc 0 1) →
    ∀ (J : ℝ),
      (∑ x,
          if J < DPTheory.Papers.TwoPartyKLBarriers.flips x then
            DPTheory.Papers.TwoPartyKLBarriers.bits p x
          else 0) ≤
        Real.exp (2 * ∑ i, p i - J)
```

### `DPTheory.Papers.TwoPartyKLBarriers.mismatch_range` (`theorem`, L1104)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.mismatch_range :
∀ {p v : ℝ},
  p ∈ Set.Icc 0 1 → v ∈ Set.Icc 0 1 → DPTheory.Papers.TwoPartyKLBarriers.mismatch p v ∈ Set.Icc 0 1
```

### `DPTheory.Papers.TwoPartyKLBarriers.posterior_distance_tail` (`theorem`, L1115)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.posterior_distance_tail :
∀ {n : ℕ} {p : ℝ},
  p ∈ Set.Icc 0 1 →
    ∀ (r : Fin n → ℝ),
      (∀ (i : Fin n), |r i| ≤ 1 / 4) →
        ∀ (J : ℝ),
          (∑ x,
              if J < DPTheory.Papers.TwoPartyKLBarriers.flips x then
                DPTheory.Papers.TwoPartyKLBarriers.bits
                  (fun i => DPTheory.Papers.TwoPartyKLBarriers.mismatch p ((1 + r i) / 2)) x
              else 0) ≤
            Real.exp (6 * ↑n * p - J)
```

### `DPTheory.Papers.TwoPartyKLBarriers.flatLaw` (`theorem`, L1181)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.flatLaw :
DPTheory.Papers.TwoPartyKLBarriers.Law DPTheory.Papers.TwoPartyKLBarriers.flat
```

### `DPTheory.Papers.TwoPartyKLBarriers.rowLaw` (`theorem`, L1186)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.rowLaw :
DPTheory.Papers.TwoPartyKLBarriers.Law DPTheory.Papers.TwoPartyKLBarriers.row
```

### `DPTheory.Papers.TwoPartyKLBarriers.coin_privacy` (`theorem`, L1201)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.coin_privacy :
DPTheory.ProbPureDP (fun x => (DPTheory.Papers.TwoPartyKLBarriers.coinPMF x).toMeasure)
  (fun x x_1 => True) (Real.log (33 / 31))
```

### `DPTheory.Papers.TwoPartyKLBarriers.row_factor` (`theorem`, L1212)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.row_factor :
∀ (x y u z : Bool),
  (DPTheory.Papers.TwoPartyKLBarriers.rowPMF ((x, u), y, z)).toReal =
    1 / 4 * ((DPTheory.Papers.TwoPartyKLBarriers.coinPMF y) u).toReal *
      ((DPTheory.Papers.TwoPartyKLBarriers.coinPMF (x && y)) z).toReal
```

### `DPTheory.Papers.TwoPartyKLBarriers.row_cost` (`theorem`, L1217)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.row_cost :
DPTheory.klDivFin DPTheory.Papers.TwoPartyKLBarriers.row
    (DPTheory.Papers.TwoPartyKLBarriers.independent DPTheory.Papers.TwoPartyKLBarriers.flat
      DPTheory.Papers.TwoPartyKLBarriers.flat) ≤
  1 / 256
```

### `DPTheory.Papers.TwoPartyKLBarriers.eight_call_exclusion` (`theorem`, L1223)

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

### `DPTheory.Papers.TwoPartyKLBarriers.contracted_exclusion` (`theorem`, L1239)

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

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.quarter_power_budget` (`theorem`, L1259)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.quarter_power_budget :
∀ {D E L n : ℝ},
  1 ≤ D →
    D ≤ E →
      E ≤ 4 * D ^ 2 →
        1 ≤ L →
          (200 * 10 ^ 19) ^ 4 * D ^ 6 * L ^ 4 ≤ n →
            have k := 10 ^ 38 * E * L ^ 2;
            1 ≤ k ∧ (5000 * D * k) ^ 2 ≤ n ∧ 10 ^ 30 * D * (1000 * L) ^ 2 ≤ k / 4
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.walsh_orthogonal` (`theorem`, L1293)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.walsh_orthogonal :
∀ {d : ℕ} (s t : DPTheory.Papers.TwoPartyKLBarriers.Compiler.Cube d),
  ∑ w,
      DPTheory.Papers.TwoPartyKLBarriers.Compiler.walsh w s *
        DPTheory.Papers.TwoPartyKLBarriers.Compiler.walsh w t =
    if s = t then ↑(Fintype.card (DPTheory.Papers.TwoPartyKLBarriers.Compiler.Cube d)) else 0
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.walsh_parseval` (`theorem`, L1310)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.walsh_parseval :
∀ {d : ℕ} (g : DPTheory.Papers.TwoPartyKLBarriers.Compiler.Cube d → ℝ),
  ∑ w, DPTheory.Papers.TwoPartyKLBarriers.Compiler.coeff g w ^ 2 =
    (↑(Fintype.card (DPTheory.Papers.TwoPartyKLBarriers.Compiler.Cube d)))⁻¹ * ∑ s, g s ^ 2
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.walsh_single` (`theorem`, L1341)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.walsh_single :
∀ {d : ℕ} (j : Fin d) (s : DPTheory.Papers.TwoPartyKLBarriers.Compiler.Cube d),
  DPTheory.Papers.TwoPartyKLBarriers.Compiler.walsh
      (DPTheory.Papers.TwoPartyKLBarriers.Compiler.single j) s =
    DPTheory.Papers.TwoPartyKLBarriers.Compiler.signBit (s j)
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.singleton_parseval` (`theorem`, L1355)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.singleton_parseval :
∀ {d : ℕ} (g : DPTheory.Papers.TwoPartyKLBarriers.Compiler.Cube d → ℂ),
  (∀ (s : DPTheory.Papers.TwoPartyKLBarriers.Compiler.Cube d), ‖g s‖ = 1) →
    ∑ j, ‖DPTheory.Papers.TwoPartyKLBarriers.Compiler.singletonCoeff g j‖ ^ 2 ≤ 1
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.fourier_flip` (`theorem`, L1387)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.fourier_flip :
∀ {d : ℕ} (f : DPTheory.Papers.TwoPartyKLBarriers.Compiler.Cube d → ℝ) (t : ℝ)
  (z : DPTheory.Papers.TwoPartyKLBarriers.Compiler.Cube d) (j : Fin d),
  DPTheory.Papers.TwoPartyKLBarriers.Compiler.singletonCoeff
      (DPTheory.Papers.TwoPartyKLBarriers.Compiler.phase f t
        (DPTheory.Papers.TwoPartyKLBarriers.Compiler.flipSign z j))
      j =
    ↑(Real.cos (2 * t)) *
        DPTheory.Papers.TwoPartyKLBarriers.Compiler.singletonCoeff
          (DPTheory.Papers.TwoPartyKLBarriers.Compiler.phase f t z) j +
      Complex.I * ↑(DPTheory.Papers.TwoPartyKLBarriers.Compiler.signBit (z j)) *
          ↑(Real.sin (2 * t)) *
        DPTheory.Papers.TwoPartyKLBarriers.Compiler.constantCoeff
          (DPTheory.Papers.TwoPartyKLBarriers.Compiler.phase f t z)
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.flip_separation` (`theorem`, L1419)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.flip_separation :
∀ {B C : ℂ} {t h : ℝ} (z : Bool),
  0 < h →
    ‖B‖ ≤ 3 * h →
      8 * h ≤ |Real.sin (2 * t)| * ‖C‖ →
        h <
          ‖↑(Real.cos (2 * t)) * B +
              Complex.I * ↑(DPTheory.Papers.TwoPartyKLBarriers.Compiler.signBit z) *
                  ↑(Real.sin (2 * t)) *
                C‖
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.sin_frequency` (`theorem`, L1430)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.sin_frequency :
∀ {t : ℝ}, |t| ≤ 1 → 0.8 * |t| ≤ |Real.sin (2 * t)|
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.flipped_acceptance` (`theorem`, L1443)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.flipped_acceptance :
∀ {d : ℕ} (f : DPTheory.Papers.TwoPartyKLBarriers.Compiler.Cube d → ℝ)
  (z : DPTheory.Papers.TwoPartyKLBarriers.Compiler.Cube d) (j : Fin d) {t a : ℝ},
  1 ≤ a →
    |t| ≤ 1 →
      10 ^ (-5) / a ≤ |t| →
        ∀ (B C : ℂ),
          ‖B‖ ≤ 2 * (10 ^ (-10) / a) →
            15e-5 ≤ ‖C‖ →
              ‖DPTheory.Papers.TwoPartyKLBarriers.Compiler.singletonCoeff
                        (DPTheory.Papers.TwoPartyKLBarriers.Compiler.phase f t z) j -
                      B‖ ≤
                  10 ^ (-10) / a →
                ‖C -
                        DPTheory.Papers.TwoPartyKLBarriers.Compiler.constantCoeff
                          (DPTheory.Papers.TwoPartyKLBarriers.Compiler.phase f t z)‖ ≤
                    10 ^ (-10) / a →
                  10 ^ (-10) / a <
                    ‖DPTheory.Papers.TwoPartyKLBarriers.Compiler.singletonCoeff
                        (DPTheory.Papers.TwoPartyKLBarriers.Compiler.phase f t
                          (DPTheory.Papers.TwoPartyKLBarriers.Compiler.flipSign z j))
                        j‖
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.difference_kernel` (`theorem`, L1467)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.difference_kernel :
∀ {Ω : Type} [inst : Fintype Ω] {p : Ω → ℝ} (x : Ω → ℝ),
  ∑ u, p u * ∑ v, p v * Real.cos (x u - x v) =
    (∑ u, p u * Real.cos (x u)) ^ 2 + (∑ u, p u * Real.sin (x u)) ^ 2
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.small_ball_kernel` (`theorem`, L1474)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.small_ball_kernel :
∀ {Ω : Type} [inst : Fintype Ω] {p : Ω → ℝ},
  DPTheory.Papers.TwoPartyKLBarriers.Law p →
    ∀ (x : Ω → ℝ) (close : Prop) [inst_1 : Decidable close],
      (close → ∀ (u v : Ω), |x u - x v| ≤ 1) →
        (if close then 1 / 2 else 0) ≤ ∑ u, p u * ∑ v, p v * Real.cos (x u - x v)
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.small_ball_mass` (`theorem`, L1492)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.small_ball_mass :
∀ {Ω : Type} [inst : Fintype Ω] {p : Ω → ℝ},
  DPTheory.Papers.TwoPartyKLBarriers.Law p →
    ∀ (C : Ω → ℂ),
      (∀ (i : Ω), ‖C i‖ ≤ 1) →
        9e-4 / 2 ≤ ∑ i, p i * (C i).re → 25e-5 ≤ ∑ i, p i * if 2e-4 ≤ ‖C i‖ then 1 else 0
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.singleton_tail` (`theorem`, L1503)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.singleton_tail :
∀ {d : ℕ} (g : DPTheory.Papers.TwoPartyKLBarriers.Compiler.Cube d → ℂ),
  (∀ (s : DPTheory.Papers.TwoPartyKLBarriers.Compiler.Cube d), ‖g s‖ = 1) →
    ∀ {h : ℝ},
      0 < h →
        ↑{j | h < ‖DPTheory.Papers.TwoPartyKLBarriers.Compiler.singletonCoeff g j‖}.card * h ^ 2 ≤ 1
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.small_ball_fourier` (`theorem`, L1513)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.small_ball_fourier :
∀ {Ω : Type} [inst : Fintype Ω] {d : ℕ} {p : Ω → ℝ},
  DPTheory.Papers.TwoPartyKLBarriers.Law p →
    ∀ (freq : Ω → ℝ) (f : DPTheory.Papers.TwoPartyKLBarriers.Compiler.Cube d → ℝ)
      (z : DPTheory.Papers.TwoPartyKLBarriers.Compiler.Cube d) (a : ℝ),
      (∀ (u v : Ω), |freq u - freq v| * a ≤ 1) →
        ((↑(Fintype.card (DPTheory.Papers.TwoPartyKLBarriers.Compiler.Cube d)))⁻¹ *
            ∑ s,
              if |f s - DPTheory.Papers.TwoPartyKLBarriers.Compiler.dotSigns z s| ≤ a then 1 / 2
              else 0) ≤
          ∑ u,
            p u *
              ∑ v,
                p v *
                  (DPTheory.Papers.TwoPartyKLBarriers.Compiler.constantCoeff
                      (DPTheory.Papers.TwoPartyKLBarriers.Compiler.phase f (freq u - freq v) z)).re
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.reconstruction_gap` (`theorem`, L1541)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.reconstruction_gap :
∀ {a E m realAcc flipAcc : ℝ},
  1 ≤ a →
    1 ≤ E →
      10 ^ 30 * E * a ^ 2 ≤ m →
        25e-5 - 23e-6 - (1 / (m * (10 ^ (-10) / a) ^ 2) + 1 / m) ≤ realAcc →
          flipAcc ≤ 1 / (m * (10 ^ (-10) / a) ^ 2) + 1 / m → 1 / m ≤ realAcc - E * flipAcc
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.erasure_simulation` (`theorem`, L1565)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.erasure_simulation :
∀ {d : ℕ} {H U : Finset (Fin d)},
  H ⊆ U →
    ∀ (x y s : DPTheory.Papers.TwoPartyKLBarriers.Compiler.Cube d)
      (estimate : DPTheory.Papers.TwoPartyKLBarriers.Compiler.Cube d → ℝ),
      have y' := fun i => if i ∈ H then s i else y i;
      estimate y' -
            ∑ i ∈ U \ H,
              DPTheory.Papers.TwoPartyKLBarriers.Compiler.signBit (x i) *
                DPTheory.Papers.TwoPartyKLBarriers.Compiler.signBit (y i) -
          ∑ i ∈ H,
            DPTheory.Papers.TwoPartyKLBarriers.Compiler.signBit (x i) *
              DPTheory.Papers.TwoPartyKLBarriers.Compiler.signBit (s i) =
        estimate y' -
          ∑ i ∈ U,
            DPTheory.Papers.TwoPartyKLBarriers.Compiler.signBit (x i) *
              DPTheory.Papers.TwoPartyKLBarriers.Compiler.signBit (y' i)
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.erasure_accuracy` (`theorem`, L1580)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.erasure_accuracy :
∀ {success fail simulated : ℝ},
  1e-3 < success → fail ≤ 1e-4 → success - fail ≤ simulated → 9e-4 < simulated
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.erasure_privacy_gap` (`theorem`, L1584)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.erasure_privacy_gap :
∀ {n m E δ realAcc flipAcc : ℝ},
  0 < n →
    0 < m →
      δ ≤ 1 / (3 * n) →
        1 / m ≤ realAcc - E * flipAcc →
          1 / (2 * n) - 1 / (3 * n) = 1 / (6 * n) ∧
            1 / (6 * n) ≤ m / (2 * n) * realAcc - E * (m / (2 * n) * flipAcc) - δ
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.local_to_global` (`theorem`, L1594)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.local_to_global :
∀ {n m : ℕ},
  0 < m →
    ∀ (H : Fin m ↪ Fin n) (accept : Fin n → ℝ),
      (∑ i, if i ∈ Finset.image (⇑H) Finset.univ then accept i / 2 else 0) / ↑n =
        ↑m / (2 * ↑n) * ((∑ j, accept (H j)) / ↑m)
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.erased_value_security` (`theorem`, L1607)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.erased_value_security :
∀ {n m E a δ success fail simulated realAcc flipAcc : ℝ},
  0 < n →
    1 ≤ a →
      1 ≤ E →
        10 ^ 30 * E * a ^ 2 ≤ m →
          δ ≤ 1 / (3 * n) →
            fail ≤ 1e-4 →
              success - fail ≤ simulated →
                (9e-4 < simulated →
                    25e-5 - 23e-6 - (1 / (m * (10 ^ (-10) / a) ^ 2) + 1 / m) ≤ realAcc ∧
                      flipAcc ≤ 1 / (m * (10 ^ (-10) / a) ^ 2) + 1 / m) →
                  m / (2 * n) * realAcc ≤ E * (m / (2 * n) * flipAcc) + δ → success ≤ 1e-3
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.decoder_law` (`theorem`, L1626)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.decoder_law :
∀ {d : ℕ} (predict : DPTheory.Papers.TwoPartyKLBarriers.Compiler.Cube d → Bool),
  DPTheory.Papers.TwoPartyKLBarriers.Law fun w =>
    DPTheory.Papers.TwoPartyKLBarriers.Compiler.coeff
        (fun s => DPTheory.Papers.TwoPartyKLBarriers.Compiler.signBit (predict s)) w ^
      2
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.walsh_sign` (`theorem`, L1636)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.walsh_sign :
∀ {d : ℕ} (w s : DPTheory.Papers.TwoPartyKLBarriers.Compiler.Cube d),
  DPTheory.Papers.TwoPartyKLBarriers.Compiler.walsh w s = 1 ∨
    DPTheory.Papers.TwoPartyKLBarriers.Compiler.walsh w s = -1
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.coefficient_bias` (`theorem`, L1646)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.coefficient_bias :
∀ {d : ℕ} (predict : DPTheory.Papers.TwoPartyKLBarriers.Compiler.Cube d → Bool)
  (w : DPTheory.Papers.TwoPartyKLBarriers.Compiler.Cube d),
  DPTheory.Papers.TwoPartyKLBarriers.Compiler.coeff
      (fun s => DPTheory.Papers.TwoPartyKLBarriers.Compiler.signBit (predict s)) w =
    2 *
        ((↑(Fintype.card (DPTheory.Papers.TwoPartyKLBarriers.Compiler.Cube d)))⁻¹ *
          ∑ s,
            if predict s = DPTheory.Papers.TwoPartyKLBarriers.Compiler.hashBit w s then 1 else 0) -
      1
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.squared_bias_success` (`theorem`, L1660)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.squared_bias_success :
∀ {Ω : Type} [inst : Fintype Ω] {p : Ω → ℝ},
  DPTheory.Papers.TwoPartyKLBarriers.Law p →
    ∀ (b : Ω → ℝ), (∑ i, p i * b i) ^ 2 ≤ ∑ i, p i * b i ^ 2
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.erased_bit_bias` (`theorem`, L1670)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.erased_bit_bias :
∀ {Ω : Type} [inst : Fintype Ω] {d : ℕ} {p : Ω → ℝ},
  DPTheory.Papers.TwoPartyKLBarriers.Law p →
    ∀ (predict : Ω → DPTheory.Papers.TwoPartyKLBarriers.Compiler.Cube d → Bool)
      (w : Ω → DPTheory.Papers.TwoPartyKLBarriers.Compiler.Cube d),
      ∑ i,
            p i *
              DPTheory.Papers.TwoPartyKLBarriers.Compiler.coeff
                  (fun s => DPTheory.Papers.TwoPartyKLBarriers.Compiler.signBit (predict i s))
                  (w i) ^
                2 ≤
          1e-3 →
        |∑ i,
              p i *
                DPTheory.Papers.TwoPartyKLBarriers.Compiler.coeff
                  (fun s => DPTheory.Papers.TwoPartyKLBarriers.Compiler.signBit (predict i s))
                  (w i)| ≤
          4e-2
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.bin_accuracy` (`theorem`, L1679)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.bin_accuracy :
∀ {L Δ err : ℝ}, 0 < L → Δ ≤ L → err ≤ 1e-3 → err + Δ / (1000 * L) ≤ 2e-3
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.bin_recovery` (`theorem`, L1684)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.bin_recovery :
∀ (x u M : ℤ), 0 < M → |x - ((x + u) / M * M - u)| < M
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.average_abs` (`theorem`, L1690)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.average_abs :
∀ {Ω : Type} [inst : Fintype Ω] {p : Ω → ℝ},
  DPTheory.Papers.TwoPartyKLBarriers.Law p →
    ∀ {f : Ω → ℝ} {a : ℝ}, (∀ (i : Ω), |f i| ≤ a) → |∑ i, p i * f i| ≤ a
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.orientation_hybrid` (`theorem`, L1698)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.orientation_hybrid :
∀ {Ω : Type} [inst : Fintype Ω] {p₀ p₁ : Ω → ℝ},
  DPTheory.Papers.TwoPartyKLBarriers.Law p₁ →
    ∀ (D : Ω → Ω → ℝ),
      (∀ (j : Ω), |∑ i, p₀ i * D i j - ∑ i, p₁ i * D i j| ≤ 1e-3) →
        (∀ (i : Ω), |∑ j, p₁ j * D i j - ∑ j, p₀ j * D i j| ≤ 1e-3) →
          |DPTheory.Papers.TwoPartyKLBarriers.Compiler.pairTest p₀ p₁ D -
                DPTheory.Papers.TwoPartyKLBarriers.Compiler.pairTest p₁ p₀ D| ≤
            2e-3
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.chosen_input_bias` (`theorem`, L1714)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.chosen_input_bias :
∀ {Ω : Type} [inst : Fintype Ω] {S V : Type} [inst_1 : Fintype S] {p : S → ℝ},
  DPTheory.Papers.TwoPartyKLBarriers.Law p →
    ∀ (q : Ω → ℝ) (erased : Ω → Bool) (view : Ω → V) (chosen : S → Bool),
      (∀ (g : V → Bool),
          |∑ j,
                q j *
                  (DPTheory.Papers.TwoPartyKLBarriers.Compiler.signBit (erased j) *
                    DPTheory.Papers.TwoPartyKLBarriers.Compiler.signBit (g (view j)))| ≤
            4e-2) →
        ∀ (test : S → Bool → V → Bool),
          |∑ i,
                p i *
                  ∑ j,
                    q j *
                      (DPTheory.Papers.TwoPartyKLBarriers.Compiler.signBit (erased j) *
                        DPTheory.Papers.TwoPartyKLBarriers.Compiler.signBit
                          (test i (chosen i) (view j)))| ≤
            4e-2
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.chosen_input_correct` (`theorem`, L1726)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.chosen_input_correct :
∀ (x A : Bool → Bool) (c C B : Bool),
  ((DPTheory.Papers.TwoPartyKLBarriers.Compiler.ciphertext x A c C c ^^ decide (B = x c)) = true ↔
      B = A C) ∧
    (DPTheory.Papers.TwoPartyKLBarriers.Compiler.ciphertext x A c C !c) = (x !c ^^ A !C)
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.fair_mask` (`theorem`, L1732)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.fair_mask :
∀ (test : Bool → ℝ) (x y : Bool), ∑ b, test (x ^^ b) = ∑ b, test (y ^^ b)
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.share_correct` (`theorem`, L1743)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.share_correct :
∀ (x a b : Bool),
  DPTheory.Papers.TwoPartyKLBarriers.Compiler.parity
      (DPTheory.Papers.TwoPartyKLBarriers.Compiler.shares x a b) =
    x
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.strict_subset_parity` (`theorem`, L1745)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.strict_subset_parity :
∀ (x : Bool) (j : Fin 3) (test : Bool → Bool → ℝ),
  ∑ a,
      ∑ b,
        test (DPTheory.Papers.TwoPartyKLBarriers.Compiler.shares x a b (j + 1))
          (DPTheory.Papers.TwoPartyKLBarriers.Compiler.shares x a b (j + 2)) =
    ∑ a, ∑ b, test a b
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.choice_share_correct` (`theorem`, L1755)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.choice_share_correct :
∀ (x₀ x₁ a b : Bool) (c : Fin 3 → Bool),
  DPTheory.Papers.TwoPartyKLBarriers.Compiler.selectShare x₀ x₁
      (DPTheory.Papers.TwoPartyKLBarriers.Compiler.shares x₀ a b) c =
    DPTheory.Papers.TwoPartyKLBarriers.Compiler.shares
      (if DPTheory.Papers.TwoPartyKLBarriers.Compiler.parity c = true then x₁ else x₀)
      (a ^^ c 0 && (x₀ ^^ x₁)) (b ^^ c 1 && (x₀ ^^ x₁))
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.choice_share_uniform` (`theorem`, L1766)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.choice_share_uniform :
∀ (x₀ x₁ : Bool) (c : Fin 3 → Bool) (test : (Fin 3 → Bool) → ℝ),
  ∑ a,
      ∑ b,
        test
          (DPTheory.Papers.TwoPartyKLBarriers.Compiler.selectShare x₀ x₁
            (DPTheory.Papers.TwoPartyKLBarriers.Compiler.shares x₀ a b) c) =
    ∑ a,
      ∑ b,
        test
          (DPTheory.Papers.TwoPartyKLBarriers.Compiler.shares
            (if DPTheory.Papers.TwoPartyKLBarriers.Compiler.parity c = true then x₁ else x₀) a b)
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.model_test_gap` (`theorem`, L1774)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.model_test_gap :
∀ {Ω : Type} [inst : Fintype Ω] (p H h : Ω → ℝ) (D : Ω → Bool → ℝ) {τ : ℝ},
  |∑ i, p i * ((H i - h i) * ((D i true - D i false) / 2))| ≤ τ →
    |∑ i, p i * ((1 + H i) / 2 * D i true + (1 - H i) / 2 * D i false) -
          ∑ i, p i * ((1 + h i) / 2 * D i true + (1 - h i) / 2 * D i false)| ≤
      τ
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.model_energy_drop` (`theorem`, L1784)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.model_energy_drop :
∀ {Ω : Type} [inst : Fintype Ω] {p : Ω → ℝ},
  DPTheory.Papers.TwoPartyKLBarriers.Law p →
    ∀ (H h f next : Ω → ℝ) {τ : ℝ},
      0 < τ →
        (∀ (i : Ω), |f i| ≤ 1) →
          (∀ (i : Ω), (H i - next i) ^ 2 ≤ (H i - (h i + τ * f i)) ^ 2) →
            τ < ∑ i, p i * ((H i - h i) * f i) →
              ∑ i, p i * (H i - next i) ^ 2 < ∑ i, p i * (H i - h i) ^ 2 - τ ^ 2
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.majority_errors` (`theorem`, L1802)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.majority_errors :
∀ (x a b c : Bool),
  (DPTheory.Papers.TwoPartyKLBarriers.Compiler.majority a b c ^^ x) =
    DPTheory.Papers.TwoPartyKLBarriers.Compiler.majority (a ^^ x) (b ^^ x) (c ^^ x)
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.triple_bounds` (`theorem`, L1810)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.triple_bounds :
∀ {p q r u : ℝ},
  0 ≤ p →
    0 ≤ q →
      0 ≤ r →
        p ≤ u →
          q ≤ u →
            r ≤ u →
              r ≤ 1 →
                (DPTheory.Papers.TwoPartyKLBarriers.Compiler.tripleRisk p q r fun a b c =>
                      a || b || c) ≤
                    3 * u ∧
                  (DPTheory.Papers.TwoPartyKLBarriers.Compiler.tripleRisk p q r fun a b c =>
                        a && b && c) ≤
                      u ^ 3 ∧
                    DPTheory.Papers.TwoPartyKLBarriers.Compiler.tripleRisk p q r
                        DPTheory.Papers.TwoPartyKLBarriers.Compiler.majority ≤
                      3 * u ^ 2
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.amplification_step` (`theorem`, L1838)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.amplification_step :
∀ (b : DPTheory.Papers.TwoPartyKLBarriers.Compiler.Bounds),
  DPTheory.Papers.TwoPartyKLBarriers.Compiler.amplify b =
    { p := 81 * b.p ^ 3, q := 9 * b.q ^ 3, r := 243 * b.r ^ 2 }
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.rate_half` (`theorem`, L1851)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.rate_half :
∀ (t : ℕ),
  0 < DPTheory.Papers.TwoPartyKLBarriers.Compiler.rate t ∧
    DPTheory.Papers.TwoPartyKLBarriers.Compiler.rate t ≤ 1 / 2
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.amplification_decay` (`theorem`, L1855)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.amplification_decay :
∀ (t : ℕ),
  0 ≤ 9 * (DPTheory.Papers.TwoPartyKLBarriers.Compiler.levels t).p ∧
    9 * (DPTheory.Papers.TwoPartyKLBarriers.Compiler.levels t).p <
        DPTheory.Papers.TwoPartyKLBarriers.Compiler.rate t ∧
      0 ≤ 3 * (DPTheory.Papers.TwoPartyKLBarriers.Compiler.levels t).q ∧
        3 * (DPTheory.Papers.TwoPartyKLBarriers.Compiler.levels t).q <
            DPTheory.Papers.TwoPartyKLBarriers.Compiler.rate t ∧
          0 ≤ 243 * (DPTheory.Papers.TwoPartyKLBarriers.Compiler.levels t).r ∧
            243 * (DPTheory.Papers.TwoPartyKLBarriers.Compiler.levels t).r <
              DPTheory.Papers.TwoPartyKLBarriers.Compiler.rate t
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.polynomial_overhead` (`theorem`, L1883)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.polynomial_overhead :
∀ (κ : ℕ),
  DPTheory.Papers.TwoPartyKLBarriers.Compiler.leaves
        (DPTheory.Papers.TwoPartyKLBarriers.Compiler.depth κ) ≤
      (2 * (κ + 1)) ^ 5 ∧
    DPTheory.Papers.TwoPartyKLBarriers.Compiler.rate
        (DPTheory.Papers.TwoPartyKLBarriers.Compiler.depth κ) <
      (1 / 2) ^ κ
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.mark_mixture` (`theorem`, L1897)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.mark_mixture :
∀ (h : ℝ), |h| ≤ 1 → 0 ≤ 1 - |h| ∧ (|h| * if 0 ≤ h then 1 else 0) + (1 - |h|) / 2 = (1 + h) / 2
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.mark_bound` (`theorem`, L1906)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.mark_bound :
∀ {Ω : Type} [inst : Fintype Ω] (p H h : Ω → ℝ) {b τ : ℝ},
  (∀ (g : Ω → Bool),
      |∑ i, p i * (H i * DPTheory.Papers.TwoPartyKLBarriers.Compiler.signBit (g i))| ≤ b) →
    ∑ i,
          p i *
            ((h i - H i) * DPTheory.Papers.TwoPartyKLBarriers.Compiler.signBit (decide (h i < 0))) ≤
        τ →
      ∑ i, p i * |h i| ≤ b + τ
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.leaf_bounds` (`theorem`, L1919)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.leaf_bounds :
∀ {p q r τ : ℝ},
  p ≤ 2e-3 + τ →
    q ≤ 4e-2 + τ →
      r ≤ 1e-3 + 1e-3 →
        τ ≤ 1e-3 →
          p ≤ DPTheory.Papers.TwoPartyKLBarriers.Compiler.initial.p ∧
            q ≤ DPTheory.Papers.TwoPartyKLBarriers.Compiler.initial.q ∧
              r ≤ DPTheory.Papers.TwoPartyKLBarriers.Compiler.initial.r
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.compiler_convergence` (`theorem`, L1925)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.compiler_convergence :
∀ (κ : ℕ),
  DPTheory.Papers.TwoPartyKLBarriers.Compiler.leaves
        (DPTheory.Papers.TwoPartyKLBarriers.Compiler.depth κ) ≤
      (2 * (κ + 1)) ^ 5 ∧
    (DPTheory.Papers.TwoPartyKLBarriers.Compiler.levels
            (DPTheory.Papers.TwoPartyKLBarriers.Compiler.depth κ)).p <
        (1 / 2) ^ κ ∧
      (DPTheory.Papers.TwoPartyKLBarriers.Compiler.levels
              (DPTheory.Papers.TwoPartyKLBarriers.Compiler.depth κ)).q <
          (1 / 2) ^ κ ∧
        (DPTheory.Papers.TwoPartyKLBarriers.Compiler.levels
              (DPTheory.Papers.TwoPartyKLBarriers.Compiler.depth κ)).r <
          (1 / 2) ^ κ
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.recursive_security` (`theorem`, L1935)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.recursive_security :
∀ (b : ℕ → DPTheory.Papers.TwoPartyKLBarriers.Compiler.Bounds),
  (∀ (t : ℕ), 0 ≤ (b t).p ∧ 0 ≤ (b t).q ∧ 0 ≤ (b t).r) →
    (b 0).p ≤ DPTheory.Papers.TwoPartyKLBarriers.Compiler.initial.p ∧
        (b 0).q ≤ DPTheory.Papers.TwoPartyKLBarriers.Compiler.initial.q ∧
          (b 0).r ≤ DPTheory.Papers.TwoPartyKLBarriers.Compiler.initial.r →
      (∀ (t : ℕ),
          (b (t + 1)).p ≤ (DPTheory.Papers.TwoPartyKLBarriers.Compiler.amplify (b t)).p ∧
            (b (t + 1)).q ≤ (DPTheory.Papers.TwoPartyKLBarriers.Compiler.amplify (b t)).q ∧
              (b (t + 1)).r ≤ (DPTheory.Papers.TwoPartyKLBarriers.Compiler.amplify (b t)).r) →
        ∀ (κ : ℕ),
          (b (DPTheory.Papers.TwoPartyKLBarriers.Compiler.depth κ)).p < (1 / 2) ^ κ ∧
            (b (DPTheory.Papers.TwoPartyKLBarriers.Compiler.depth κ)).q < (1 / 2) ^ κ ∧
              (b (DPTheory.Papers.TwoPartyKLBarriers.Compiler.depth κ)).r < (1 / 2) ^ κ
```

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.replacement_hybrid` (`theorem`, L1961)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.replacement_hybrid :
∀ {N : ℕ} (a b : ℕ → ℝ) {τ η : ℝ},
  (∀ i < N, |a i - a (i + 1)| ≤ τ) →
    (∀ i < N, |b i - b (i + 1)| ≤ τ) → |a N - b N| ≤ η → |a 0 - b 0| ≤ 2 * ↑N * τ + η
```

## 3. Compiled Non-Vacuity Witnesses (3)

### `DPTheory.Papers.TwoPartyKLBarriers.mismatch_witness` (`theorem`, L1149)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.mismatch_witness :
DPTheory.Papers.TwoPartyKLBarriers.mismatch (1 / 8) (5 / 8) = 5 / 26 ∧ 5 / 26 < 5 / 3 * (1 / 8)
```

### `DPTheory.Papers.TwoPartyKLBarriers.contraction_witness` (`theorem`, L1153)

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

### `DPTheory.Papers.TwoPartyKLBarriers.Compiler.compiler_witness` (`theorem`, L1976)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.Compiler.compiler_witness :
∃ n L k m,
  n = 2 ^ 400 ∧
    L = 400 ∧
      k = 10 ^ 38 * L ^ 2 ∧
        4 * m = k ∧
          0 < m ∧
            (5000 * k) ^ 2 ≤ n ∧
              10 ^ 30 * (1000 * L) ^ 2 ≤ m ∧
                (400 * 10 ^ 19 * L) ^ 4 ≤ n ∧
                  ∀ (κ : ℕ),
                    DPTheory.Papers.TwoPartyKLBarriers.Compiler.leaves
                          (DPTheory.Papers.TwoPartyKLBarriers.Compiler.depth κ) ≤
                        (2 * (κ + 1)) ^ 5 ∧
                      (DPTheory.Papers.TwoPartyKLBarriers.Compiler.levels
                              (DPTheory.Papers.TwoPartyKLBarriers.Compiler.depth κ)).p <
                          (1 / 2) ^ κ ∧
                        (DPTheory.Papers.TwoPartyKLBarriers.Compiler.levels
                                (DPTheory.Papers.TwoPartyKLBarriers.Compiler.depth κ)).q <
                            (1 / 2) ^ κ ∧
                          (DPTheory.Papers.TwoPartyKLBarriers.Compiler.levels
                                (DPTheory.Papers.TwoPartyKLBarriers.Compiler.depth κ)).r <
                            (1 / 2) ^ κ
```

## 4. Negative-Control / Anti-Gaming Theorems (3)

### `DPTheory.Papers.TwoPartyKLBarriers.zero_rejected` (`theorem`, L1131)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.zero_rejected :
∀ (ε δ : ℝ), ¬DPTheory.ProbApproxDP (fun x => 0) (fun x x_1 => True) ε δ
```

### `DPTheory.Papers.TwoPartyKLBarriers.identity_rejected` (`theorem`, L1137)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.identity_rejected :
∀ (ε : ℝ) {δ : ℝ},
  δ < 1 → ¬DPTheory.ProbApproxDP (fun x => MeasureTheory.Measure.dirac x) (fun x x_1 => True) ε δ
```

### `DPTheory.Papers.TwoPartyKLBarriers.full_reveal_rejected` (`theorem`, L1143)

```lean
theorem DPTheory.Papers.TwoPartyKLBarriers.full_reveal_rejected :
∀ (ε : ℝ) {δ : ℝ},
  δ < 1 →
    ∀ (f : Bool → Bool),
      ¬DPTheory.ProbApproxDP (fun x => MeasureTheory.Measure.dirac (f x, x)) (fun x x_1 => True) ε δ
```

## 5. Index of Remaining Public Declarations (0)

_None._
