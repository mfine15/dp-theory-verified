# Kernel SpecAudit Ledger: `ThresholdsVC1.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/ThresholdsVC1.lean` |
| Module | `DPTheory.Papers.ThresholdsVC1` |
| SHA-256 | `a9fbe76658bb3d7e7213d6bd3c14ba4fbdbffff5ece1d0b418b605c88a9ec551` |
| Line Count | 7,938 |
| Total Local Kernel Declarations | 1,249 |
| User-Visible Declarations | 566 (566 public, 0 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 9 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 170 / 170 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 18 |
| Negative-Control / Anti-Gaming Theorems | 6 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (172)

### `DPTheory.ThresholdsVC1.tower` (`def`, L167)

```lean
def DPTheory.ThresholdsVC1.tower :
ℕ → ℕ
:=
fun x => Nat.brecOn x DPTheory.ThresholdsVC1.tower._f
```

### `DPTheory.ThresholdsVC1.logStar` (`def`, L176)

```lean
def DPTheory.ThresholdsVC1.logStar :
ℕ → ℕ
:=
fun M => Nat.find ⋯
```

### `DPTheory.ThresholdsVC1.shrink` (`def`, L186)

```lean
def DPTheory.ThresholdsVC1.shrink :
ℕ → ℕ
:=
fun M => 1 + Nat.clog 2 M
```

### `DPTheory.ThresholdsVC1.depth` (`def`, L204)

```lean
def DPTheory.ThresholdsVC1.depth :
ℕ → ℕ
:=
fun M => Nat.find ⋯
```

### `DPTheory.ThresholdsVC1.countRows` (`def`, L222)

```lean
def DPTheory.ThresholdsVC1.countRows :
{n : ℕ} → {X : Type} → (Fin n → X) → (p : X → Prop) → [DecidablePred p] → ℕ
:=
fun {n} {X} x p [DecidablePred p] => {i | p (x i)}.card
```

### `DPTheory.ThresholdsVC1.score` (`def`, L239)

```lean
def DPTheory.ThresholdsVC1.score :
{n : ℕ} → {X : Type} → [LinearOrder X] → (Fin n → X) → X → ℝ
:=
fun {n} {X} [LinearOrder X] x z =>
  ↑(min (DPTheory.ThresholdsVC1.countRows x fun x => x ≤ z)
      (DPTheory.ThresholdsVC1.countRows x fun x => z ≤ x))
```

### `DPTheory.ThresholdsVC1.Interior` (`def`, L242)

```lean
def DPTheory.ThresholdsVC1.Interior :
{n : ℕ} → {X : Type} → [LinearOrder X] → (Fin n → X) → X → Prop
:=
fun {n} {X} [LinearOrder X] x z => (∃ i, x i ≤ z) ∧ ∃ j, z ≤ x j
```

### `DPTheory.ThresholdsVC1.ip` (`def`, L285)

```lean
def DPTheory.ThresholdsVC1.ip :
{n : ℕ} →
  {X : Type} →
    [LinearOrder X] →
      [Fintype X] →
        [Nonempty X] → [inst : MeasurableSpace X] → ℝ → (Fin n → X) → MeasureTheory.Measure X
:=
fun {n} {X} [LinearOrder X] [Fintype X] [Nonempty X] [MeasurableSpace X] ε x =>
  (DPTheory.expMechPMF DPTheory.ThresholdsVC1.score 1 ε x).toMeasure
```

### `DPTheory.ThresholdsVC1.IPAcc` (`def`, L313)

```lean
def DPTheory.ThresholdsVC1.IPAcc :
{n : ℕ} →
  {X : Type} →
    [LinearOrder X] →
      [inst : MeasurableSpace X] → ((Fin n → X) → MeasureTheory.Measure X) → ℝ → Prop
:=
fun {n} {X} [LinearOrder X] [MeasurableSpace X] M β =>
  ∀ (x : Fin n → X), ENNReal.ofReal (1 - β) ≤ (M x) {z | DPTheory.ThresholdsVC1.Interior x z}
```

### `DPTheory.ThresholdsVC1.labeled` (`def`, L333)

```lean
def DPTheory.ThresholdsVC1.labeled :
{n : ℕ} → {X H : Type} → (H → X → Bool) → H → (Fin n → X) → Fin n → X × Bool
:=
fun {n} {X H} f t s i => (s i, f t (s i))
```

### `DPTheory.ThresholdsVC1.quality` (`def`, L336)

```lean
def DPTheory.ThresholdsVC1.quality :
{n : ℕ} → {X H : Type} → (H → X → Bool) → (Fin n → X × Bool) → H → ℝ
:=
fun {n} {X H} f s h => -↑(DPTheory.ThresholdsVC1.countRows s fun a => f h a.1 ≠ a.2)
```

### `DPTheory.ThresholdsVC1.learn` (`def`, L339)

```lean
def DPTheory.ThresholdsVC1.learn :
{n : ℕ} →
  {X H : Type} → [Fintype H] → [Nonempty H] → (H → X → Bool) → ℝ → (Fin n → X × Bool) → PMF H
:=
fun {n} {X H} [Fintype H] [Nonempty H] f ε s =>
  DPTheory.expMechPMF (DPTheory.ThresholdsVC1.quality f) 1 ε s
```

### `DPTheory.ThresholdsVC1.risk` (`def`, L362)

```lean
def DPTheory.ThresholdsVC1.risk :
{X : Type} → [Fintype X] → PMF X → (X → Bool) → (X → Bool) → ℝ
:=
fun {X} [Fintype X] p g t => ∑ x, if g x ≠ t x then (p x).toReal else 0
```

### `DPTheory.ThresholdsVC1.iid` (`def`, L365)

```lean
def DPTheory.ThresholdsVC1.iid :
{n : ℕ} → {X : Type} → PMF X → (Fin n → X) → ℝ
:=
fun {n} {X} p s => ∏ i, (p (s i)).toReal
```

### `DPTheory.ThresholdsVC1.failure` (`def`, L372)

```lean
def DPTheory.ThresholdsVC1.failure :
{n : ℕ} →
  {X H : Type} →
    [Fintype X] → [Fintype H] → (H → X → Bool) → ((Fin n → X × Bool) → PMF H) → PMF X → H → ℝ → ℝ
:=
fun {n} {X H} [Fintype X] [Fintype H] f A p t α =>
  ∑ h,
    if α < DPTheory.ThresholdsVC1.risk p (f h) (f t) then
      ∑ s, DPTheory.ThresholdsVC1.iid p s * ((A (DPTheory.ThresholdsVC1.labeled f t s)) h).toReal
    else 0
```

### `DPTheory.ThresholdsVC1.PAC` (`def`, L378)

```lean
def DPTheory.ThresholdsVC1.PAC :
{n : ℕ} →
  {X H : Type} →
    [Fintype X] → [Fintype H] → (H → X → Bool) → ((Fin n → X × Bool) → PMF H) → ℝ → ℝ → Prop
:=
fun {n} {X H} [Fintype X] [Fintype H] f A α β =>
  ∀ (p : PMF X) (t : H), DPTheory.ThresholdsVC1.failure f A p t α ≤ β
```

### `DPTheory.ThresholdsVC1.decay` (`def`, L400)

```lean
def DPTheory.ThresholdsVC1.decay :
ℝ → ℝ
:=
fun ε => 1 - Real.exp (-(ε / 2))
```

### `DPTheory.ThresholdsVC1.threshold` (`def`, L447)

```lean
def DPTheory.ThresholdsVC1.threshold :
{N : ℕ} → Fin (N + 1) → Fin N → Bool
:=
fun {N} a x => decide (↑x < ↑a)
```

### `DPTheory.ThresholdsVC1.VCOne` (`def`, L458)

```lean
def DPTheory.ThresholdsVC1.VCOne :
{X H : Type} → (H → X → Bool) → Prop
:=
fun {X H} f => ∀ (x y : X), x ≠ y → ¬∀ (a b : Bool), ∃ h, f h x = a ∧ f h y = b
```

### `DPTheory.ThresholdsVC1.supportAt` (`def`, L469)

```lean
def DPTheory.ThresholdsVC1.supportAt :
{X H : Type} → (H → X → Bool) → H → X → Set H
:=
fun {X H} f base x => {h | f h x ≠ f base x}
```

### `DPTheory.ThresholdsVC1.ShattersTree` (`def`, L501)

```lean
def DPTheory.ThresholdsVC1.ShattersTree :
{X H : Type} → (H → X → Bool) → ℕ → Set H → Prop
:=
fun {X H} f x x_1 =>
  Nat.brecOn (motive := fun x => Set H → Prop) x (DPTheory.ThresholdsVC1.ShattersTree._f f) x_1
```

### `DPTheory.ThresholdsVC1.eventMass` (`def`, L645)

```lean
def DPTheory.ThresholdsVC1.eventMass :
{Y : Type} → [Fintype Y] → PMF Y → (P : Y → Prop) → [DecidablePred P] → ℝ
:=
fun {Y} [Fintype Y] q P [DecidablePred P] => ∑ y, if P y then (q y).toReal else 0
```

### `DPTheory.ThresholdsVC1.randomBits` (`def`, L665)

```lean
def DPTheory.ThresholdsVC1.randomBits :
(X : Type) → [Fintype X] → [DecidableEq X] → PMF (X → Bool)
:=
fun X [Fintype X] [DecidableEq X] => DPTheory.ThresholdsVC1.learn id 0 Fin.elim0
```

### `DPTheory.ThresholdsVC1.ramsey` (`def`, L831)

```lean
def DPTheory.ThresholdsVC1.ramsey :
ℕ → ℕ → ℕ → ℕ
:=
fun s c x => Nat.brecOn x (DPTheory.ThresholdsVC1.ramsey._f s c)
```

### `DPTheory.ThresholdsVC1.appendPoint` (`def`, L838)

```lean
def DPTheory.ThresholdsVC1.appendPoint :
{X : Type} → {j : ℕ} → (Fin j → X) → X → Fin (j + 1) → X
:=
fun {X} {j} a x => Fin.snoc a x
```

### `DPTheory.ThresholdsVC1.gap` (`def`, L965)

```lean
def DPTheory.ThresholdsVC1.gap :
{N m : ℕ} → (Fin (m + 1) → Fin N) → Fin m → Set (Fin N)
:=
fun {N m} x i => Set.Icc (x i.castSucc) (x i.succ)
```

### `DPTheory.ThresholdsVC1.slide` (`def`, L1002)

```lean
def DPTheory.ThresholdsVC1.slide :
{m K : ℕ} → Fin m → Fin K → Fin (m + 1) → Fin (m + 1 + 2 * K)
:=
fun {m K} i k j => ⟨if ↑j < ↑i then ↑j else if ↑j ≤ ↑i + 1 then ↑j + 2 * ↑k else ↑j + 2 * K, ⋯⟩
```

### `DPTheory.ThresholdsVC1.flat` (`def`, L1334)

```lean
def DPTheory.ThresholdsVC1.flat :
(X : Type) → [Fintype X] → [Nonempty X] → PMF X
:=
fun X [Fintype X] [Nonempty X] => DPTheory.weightedPMF (fun x => 1) ⋯ ⋯
```

### `DPTheory.ThresholdsVC1.middle` (`def`, L1350)

```lean
def DPTheory.ThresholdsVC1.middle :
{N m : ℕ} → (Fin (m + 1) → Fin N) → Fin (N + 1)
:=
fun {N m} x => (x ⟨m / 2, ⋯⟩).succ
```

### `DPTheory.ThresholdsVC1.liftPoints` (`def`, L1353)

```lean
def DPTheory.ThresholdsVC1.liftPoints :
{N m : ℕ} → (Fin (m + 1) → Fin N) → Fin (m + 1) → Fin (N + 1)
:=
fun {N m} x j => (x j).castSucc
```

### `DPTheory.ThresholdsVC1.training` (`def`, L1407)

```lean
def DPTheory.ThresholdsVC1.training :
{n N m : ℕ} → (Fin (m + 1) → Fin N) → (Fin n → Fin (m + 1)) → Fin n → Fin N × Bool
:=
fun {n N m} x w i => (x (w i), decide (↑(w i) ≤ m / 2))
```

### `DPTheory.ThresholdsVC1.Learner` (`abbrev`, L1410)

```lean
abbrev DPTheory.ThresholdsVC1.Learner :
ℕ → ℕ → Type
:=
fun n N => (Fin n → Fin N × Bool) → PMF (Fin (N + 1))
```

### `DPTheory.ThresholdsVC1.law` (`def`, L1412)

```lean
def DPTheory.ThresholdsVC1.law :
{n N m : ℕ} → {Y : Type} → ((Fin n → Fin N × Bool) → PMF Y) → (Fin (m + 1) → Fin N) → Y → ℝ
:=
fun {n N m} {Y} A x a =>
  ∑ w,
    DPTheory.ThresholdsVC1.iid (DPTheory.ThresholdsVC1.flat (Fin (m + 1))) w *
      ((A (DPTheory.ThresholdsVC1.training x w)) a).toReal
```

### `DPTheory.ThresholdsVC1.gapProb` (`def`, L1428)

```lean
def DPTheory.ThresholdsVC1.gapProb :
{n N m : ℕ} → DPTheory.ThresholdsVC1.Learner n N → (Fin (m + 1) → Fin N) → Fin m → ℝ
:=
fun {n N m} A x i =>
  ∑ w,
    DPTheory.ThresholdsVC1.iid (DPTheory.ThresholdsVC1.flat (Fin (m + 1))) w *
      ((A (DPTheory.ThresholdsVC1.training x w)).toMeasure
          (DPTheory.ThresholdsVC1.gap (DPTheory.ThresholdsVC1.liftPoints x) i)).toReal
```

### `DPTheory.ThresholdsVC1.hits` (`def`, L1497)

```lean
def DPTheory.ThresholdsVC1.hits :
{n m : ℕ} → Fin m → (Fin n → Fin (m + 1)) → ℕ
:=
fun {n m} i w => DPTheory.ThresholdsVC1.countRows w fun z => z = i.castSucc ∨ z = i.succ
```

### `DPTheory.ThresholdsVC1.LdimLE` (`def`, L1759)

```lean
def DPTheory.ThresholdsVC1.LdimLE :
{H X : Type} → (H → X → Bool) → ℕ → Prop
:=
fun {H X} f L => ¬DPTheory.ThresholdsVC1.ShattersTree f (L + 1) Set.univ
```

### `DPTheory.ThresholdsVC1.Improper` (`abbrev`, L1816)

```lean
abbrev DPTheory.ThresholdsVC1.Improper :
ℕ → ℕ → Type
:=
fun n N => (Fin n → Fin N × Bool) → PMF (Fin N → Bool)
```

### `DPTheory.ThresholdsVC1.AgreesPAC` (`def`, L1818)

```lean
def DPTheory.ThresholdsVC1.AgreesPAC :
{n N : ℕ} → DPTheory.ThresholdsVC1.Improper n N → Prop
:=
fun {n N} A =>
  ∀ (p : PMF (Fin N)) (t : Fin (N + 1)),
    (∑ g,
        if 1 / 4 < DPTheory.ThresholdsVC1.risk p g (DPTheory.ThresholdsVC1.threshold t) then
          ∑ s,
            DPTheory.ThresholdsVC1.iid p s *
              ((A (DPTheory.ThresholdsVC1.labeled DPTheory.ThresholdsVC1.threshold t s)) g).toReal
        else 0) ≤
      1 / 4
```

### `DPTheory.ThresholdsVC1.diff` (`def`, L1823)

```lean
def DPTheory.ThresholdsVC1.diff :
{N : ℕ} → Fin N → Fin N → Set (Fin N → Bool)
:=
fun {N} a b => {g | g a ≠ g b}
```

### `DPTheory.ThresholdsVC1.cutEvent` (`def`, L1825)

```lean
def DPTheory.ThresholdsVC1.cutEvent :
{N m : ℕ} → (Fin (m + 1) → Fin N) → Fin m → Set (Fin N → Bool)
:=
fun {N m} x i => DPTheory.ThresholdsVC1.diff (x i.castSucc) (x i.succ)
```

### `DPTheory.ThresholdsVC1.cutProb` (`def`, L1868)

```lean
def DPTheory.ThresholdsVC1.cutProb :
{n N m : ℕ} → DPTheory.ThresholdsVC1.Improper n N → (Fin (m + 1) → Fin N) → Fin m → ℝ
:=
fun {n N m} A x i =>
  ∑ w,
    DPTheory.ThresholdsVC1.iid (DPTheory.ThresholdsVC1.flat (Fin (m + 1))) w *
      ((A (DPTheory.ThresholdsVC1.training x w)).toMeasure
          (DPTheory.ThresholdsVC1.cutEvent x i)).toReal
```

### `DPTheory.ThresholdsVC1.erased` (`def`, L1926)

```lean
def DPTheory.ThresholdsVC1.erased :
{n N m : ℕ} →
  [NeZero N] → (Fin (m + 1) → Fin N) → Fin m → (Fin n → Fin (m + 1)) → Fin n → Fin N × Bool
:=
fun {n N m} [NeZero N] x i w j =>
  if w j = i.castSucc ∨ w j = i.succ then (0, true) else DPTheory.ThresholdsVC1.training x w j
```

### `DPTheory.ThresholdsVC1.twoSlots` (`def`, L1965)

```lean
def DPTheory.ThresholdsVC1.twoSlots :
{m K : ℕ} → Fin m → Fin K → Fin K → Fin (m + 1) → Fin (m + 1 + K)
:=
fun {m K} i a b j =>
  ⟨if ↑j < ↑i then ↑j else if ↑j = ↑i then ↑i + ↑a else if ↑j = ↑i + 1 then ↑i + ↑b else ↑j + K, ⋯⟩
```

### `DPTheory.ThresholdsVC1.VCAtMost` (`def`, L2033)

```lean
def DPTheory.ThresholdsVC1.VCAtMost :
{N : ℕ} → Finset (Fin N → Bool) → ℕ → Prop
:=
fun {N} F v => ¬∃ x, ∀ (b : Fin (v + 1) → Bool), ∃ g ∈ F, g ∘ x = b
```

### `DPTheory.ThresholdsVC1.column` (`def`, L2036)

```lean
def DPTheory.ThresholdsVC1.column :
{N s : ℕ} → Finset (Fin N → Bool) → (Fin s → Fin N → Bool) → Fin N → Finset (Fin s)
:=
fun {N s} F r x => {i | r i ∈ F ∧ r i x = true}
```

### `DPTheory.ThresholdsVC1.singletonClass` (`def`, L2338)

```lean
def DPTheory.ThresholdsVC1.singletonClass :
Fin 3 → Fin 3 → Bool
:=
fun h x => decide (x = h)
```

### `DPTheory.ThresholdsVC1.firstRanks` (`def`, L2447)

```lean
def DPTheory.ThresholdsVC1.firstRanks :
{X : Type} → [LinearOrder X] → ℕ → Multiset X → Multiset X
:=
fun {X} [LinearOrder X] r s => ↑(List.take r (s.sort fun x1 x2 => x1 ≤ x2))
```

### `DPTheory.ThresholdsVC1.RankAdj` (`def`, L2489)

```lean
def DPTheory.ThresholdsVC1.RankAdj :
{X : Type} → Multiset X → Multiset X → Prop
:=
fun {X} s t => s = t ∨ ∃ u a b, s = a ::ₘ u ∧ t = b ::ₘ u
```

### `DPTheory.ThresholdsVC1.padRanks` (`def`, L2511)

```lean
def DPTheory.ThresholdsVC1.padRanks :
{X : Type} → [LinearOrder X] → ℕ → X → Multiset X → Multiset X
:=
fun {X} [LinearOrder X] r m s => DPTheory.ThresholdsVC1.firstRanks r (s + Multiset.replicate r m)
```

### `DPTheory.ThresholdsVC1.bandAdj` (`def`, L2545)

```lean
def DPTheory.ThresholdsVC1.bandAdj :
{X : Type} → ℕ → Multiset X → Multiset X → Prop
:=
fun {X} r s t => DPTheory.AddRemoveAdj s t ∧ s.card ∈ Set.Icc r (r + 4) ∧ t.card ∈ Set.Icc r (r + 4)
```

### `DPTheory.ThresholdsVC1.twiceSlack` (`def`, L2548)

```lean
def DPTheory.ThresholdsVC1.twiceSlack :
ℝ → ℝ → ℝ
:=
fun ε δ => Real.exp ε * δ + δ
```

### `DPTheory.ThresholdsVC1.rows` (`def`, L2574)

```lean
def DPTheory.ThresholdsVC1.rows :
{n : ℕ} → {Z : Type} → (Fin n → Z) → Multiset Z
:=
fun {n} {Z} x => Multiset.map x Finset.univ.val
```

### `DPTheory.ThresholdsVC1.bagScore` (`def`, L2581)

```lean
def DPTheory.ThresholdsVC1.bagScore :
{X : Type} → [LinearOrder X] → Multiset X → X → ℝ
:=
fun {X} [LinearOrder X] s z =>
  ↑(min (Multiset.countP (fun x => x ≤ z) s) (Multiset.countP (fun x => z ≤ x) s))
```

### `DPTheory.ThresholdsVC1.BagInterior` (`def`, L2584)

```lean
def DPTheory.ThresholdsVC1.BagInterior :
{X : Type} → [LinearOrder X] → Multiset X → X → Prop
:=
fun {X} [LinearOrder X] s z => (∃ x ∈ s, x ≤ z) ∧ ∃ y ∈ s, z ≤ y
```

### `DPTheory.ThresholdsVC1.bagIP` (`def`, L2610)

```lean
def DPTheory.ThresholdsVC1.bagIP :
{X : Type} → [LinearOrder X] → [Fintype X] → [Nonempty X] → ℝ → Multiset X → PMF X
:=
fun {X} [LinearOrder X] [Fintype X] [Nonempty X] ε s =>
  DPTheory.expMechPMF DPTheory.ThresholdsVC1.bagScore 1 ε s
```

### `DPTheory.ThresholdsVC1.posCut` (`def`, L2701)

```lean
def DPTheory.ThresholdsVC1.posCut :
{N : ℕ} → Fin N × Bool → Fin (N + 1)
:=
fun {N} z => if z.2 = true then z.1.succ else 0
```

### `DPTheory.ThresholdsVC1.negCut` (`def`, L2702)

```lean
def DPTheory.ThresholdsVC1.negCut :
{N : ℕ} → Fin N × Bool → Fin (N + 1)
:=
fun {N} z => if z.2 = true then Fin.last N else z.1.castSucc
```

### `DPTheory.ThresholdsVC1.positives` (`def`, L2704)

```lean
def DPTheory.ThresholdsVC1.positives :
{n N : ℕ} → ℕ → (Fin n → Fin N × Bool) → Multiset (Fin (N + 1))
:=
fun {n N} r s =>
  DPTheory.ThresholdsVC1.padRanks r 0
    (Multiset.map DPTheory.ThresholdsVC1.posCut (DPTheory.ThresholdsVC1.rows s))
```

### `DPTheory.ThresholdsVC1.negatives` (`def`, L2707)

```lean
def DPTheory.ThresholdsVC1.negatives :
{n N : ℕ} → ℕ → (Fin n → Fin N × Bool) → Multiset (Fin (N + 1))
:=
fun {n N} r s =>
  DPTheory.ThresholdsVC1.padRanks r (Fin.last N)
    (Multiset.map DPTheory.ThresholdsVC1.negCut (DPTheory.ThresholdsVC1.rows s))
```

### `DPTheory.ThresholdsVC1.cutInput` (`def`, L2710)

```lean
def DPTheory.ThresholdsVC1.cutInput :
{n N : ℕ} → ℕ → (Fin n → Fin N × Bool) → Multiset (Fin (N + 1))
:=
fun {n N} r s => DPTheory.ThresholdsVC1.positives r s + DPTheory.ThresholdsVC1.negatives r s
```

### `DPTheory.ThresholdsVC1.fromIP` (`def`, L2717)

```lean
def DPTheory.ThresholdsVC1.fromIP :
{n N : ℕ} →
  ℕ → (Multiset (Fin (N + 1)) → PMF (Fin (N + 1))) → (Fin n → Fin N × Bool) → PMF (Fin (N + 1))
:=
fun {n N} r A s => A (DPTheory.ThresholdsVC1.cutInput r s)
```

### `DPTheory.ThresholdsVC1.errors` (`def`, L2780)

```lean
def DPTheory.ThresholdsVC1.errors :
{n N : ℕ} → Fin (N + 1) → Fin (N + 1) → (Fin n → Fin N) → ℕ
:=
fun {n N} t a s =>
  DPTheory.ThresholdsVC1.countRows s fun x =>
    DPTheory.ThresholdsVC1.threshold a x ≠ DPTheory.ThresholdsVC1.threshold t x
```

### `DPTheory.ThresholdsVC1.uniformRow` (`def`, L3004)

```lean
def DPTheory.ThresholdsVC1.uniformRow :
{X : Type} → [LinearOrder X] → [Fintype X] → [Nonempty X] → Multiset X → PMF X
:=
fun {X} [LinearOrder X] [Fintype X] [Nonempty X] s =>
  if h : 0 < s.card then DPTheory.weightedPMF (fun x => ↑(Multiset.count x s)) ⋯ ⋯
  else PMF.pure (Classical.arbitrary X)
```

### `DPTheory.ThresholdsVC1.discard` (`def`, L3179)

```lean
def DPTheory.ThresholdsVC1.discard :
{X : Type} → [LinearOrder X] → ℕ → Multiset X → Multiset X
:=
fun {X} [LinearOrder X] k s => ↑(List.drop k (s.sort fun x1 x2 => x1 ≤ x2))
```

### `DPTheory.ThresholdsVC1.bufferLaw` (`def`, L3237)

```lean
def DPTheory.ThresholdsVC1.bufferLaw :
ℝ → (t : ℕ) → PMF (Fin (2 * t + 1))
:=
fun b t => DPTheory.boltzmannPMF b (fun x j => -|↑↑j - ↑t|) ()
```

### `DPTheory.ThresholdsVC1.laplaceQuantile` (`def`, L3261)

```lean
def DPTheory.ThresholdsVC1.laplaceQuantile :
ℝ → ℝ → ℝ
:=
fun b u => if u ≤ 1 / 2 then Real.log (2 * u) / b else -Real.log (2 * (1 - u)) / b
```

### `DPTheory.ThresholdsVC1.StopTable` (`abbrev`, L3269)

```lean
abbrev DPTheory.ThresholdsVC1.StopTable :
ℕ → ℕ → Type
:=
fun D n => Fin D → Fin (n + 1) → Bool
```

### `DPTheory.ThresholdsVC1.stopTable` (`def`, L3271)

```lean
def DPTheory.ThresholdsVC1.stopTable :
(D n : ℕ) → ℕ → ℝ → (Option (Fin D) → ℝ) → DPTheory.ThresholdsVC1.StopTable D n
:=
fun D n t b u i k =>
  if
      3 * ↑t / 4 + DPTheory.ThresholdsVC1.laplaceQuantile b (u none) ≤
        ↑↑k + DPTheory.ThresholdsVC1.laplaceQuantile b (u (some i)) then
    true
  else false
```

### `DPTheory.ThresholdsVC1.stopLaw` (`def`, L3284)

```lean
def DPTheory.ThresholdsVC1.stopLaw :
(D n : ℕ) → ℕ → ℝ → PMF (DPTheory.ThresholdsVC1.StopTable D n)
:=
fun D n t b =>
  let μ := MeasureTheory.volume.restrict (Set.Icc 0 1);
  let ν := MeasureTheory.Measure.pi fun x => μ;
  (MeasureTheory.Measure.map (DPTheory.ThresholdsVC1.stopTable D n t b) ν).toPMF
```

### `DPTheory.ThresholdsVC1.treeHeight` (`def`, L3300)

```lean
def DPTheory.ThresholdsVC1.treeHeight :
ℕ → ℕ
:=
fun M => Nat.clog 2 (M + 1)
```

### `DPTheory.ThresholdsVC1.clampLeaf` (`def`, L3302)

```lean
def DPTheory.ThresholdsVC1.clampLeaf :
(M : ℕ) → ℕ → Fin (M + 1)
:=
fun M x => ⟨min x M, ⋯⟩
```

### `DPTheory.ThresholdsVC1.nodeMass` (`def`, L3304)

```lean
def DPTheory.ThresholdsVC1.nodeMass :
{M : ℕ} → Multiset (Fin (M + 1)) → ℕ → ℕ → ℕ
:=
fun {M} s d v => Multiset.countP (fun x => ↑x / 2 ^ (DPTheory.ThresholdsVC1.treeHeight M - d) = v) s
```

### `DPTheory.ThresholdsVC1.splitMass` (`def`, L3309)

```lean
def DPTheory.ThresholdsVC1.splitMass :
{M : ℕ} → Multiset (Fin (M + 1)) → ℕ → ℕ → ℕ
:=
fun {M} s d v =>
  min (DPTheory.ThresholdsVC1.nodeMass s (d + 1) (2 * v))
    (DPTheory.ThresholdsVC1.nodeMass s (d + 1) (2 * v + 1))
```

### `DPTheory.ThresholdsVC1.NodeAddr` (`abbrev`, L3312)

```lean
abbrev DPTheory.ThresholdsVC1.NodeAddr :
ℕ → Type
:=
fun M => Fin (DPTheory.ThresholdsVC1.treeHeight M) × Fin (2 ^ DPTheory.ThresholdsVC1.treeHeight M)
```

### `DPTheory.ThresholdsVC1.nodeQuality` (`def`, L3314)

```lean
def DPTheory.ThresholdsVC1.nodeQuality :
{M : ℕ} → Multiset (Fin (M + 1)) → DPTheory.ThresholdsVC1.NodeAddr M → ℕ
:=
fun {M} s v => DPTheory.ThresholdsVC1.splitMass s ↑v.1 ↑v.2
```

### `DPTheory.ThresholdsVC1.heavyScore` (`def`, L3317)

```lean
def DPTheory.ThresholdsVC1.heavyScore :
{M : ℕ} → Multiset (Fin (M + 1)) → ℕ
:=
fun {M} s => Finset.univ.sup (DPTheory.ThresholdsVC1.nodeQuality s)
```

### `DPTheory.ThresholdsVC1.pathAddr` (`def`, L3319)

```lean
def DPTheory.ThresholdsVC1.pathAddr :
{M : ℕ} → Multiset (Fin (M + 1)) → ℕ → ℕ
:=
fun {M} s x => Nat.brecOn x (DPTheory.ThresholdsVC1.pathAddr._f s)
```

### `DPTheory.ThresholdsVC1.branchDepth` (`def`, L3325)

```lean
def DPTheory.ThresholdsVC1.branchDepth :
{M : ℕ} → Multiset (Fin (M + 1)) → Fin (M + 1) → Fin (DPTheory.ThresholdsVC1.treeHeight M + 1)
:=
fun {M} s x =>
  {d |
        ↑x / 2 ^ (DPTheory.ThresholdsVC1.treeHeight M - ↑d) =
          DPTheory.ThresholdsVC1.pathAddr s ↑d}.sup
    id
```

### `DPTheory.ThresholdsVC1.depthInput` (`def`, L3329)

```lean
def DPTheory.ThresholdsVC1.depthInput :
{M : ℕ} → ℕ → Multiset (Fin (M + 1)) → Multiset (Fin (DPTheory.ThresholdsVC1.treeHeight M + 1))
:=
fun {M} t s =>
  DPTheory.ThresholdsVC1.discard (2 * t) (Multiset.map (DPTheory.ThresholdsVC1.branchDepth s) s)
```

### `DPTheory.ThresholdsVC1.middleLeaf` (`def`, L3332)

```lean
def DPTheory.ThresholdsVC1.middleLeaf :
(M : ℕ) → ℕ → ℕ → Fin (M + 1)
:=
fun M d v =>
  DPTheory.ThresholdsVC1.clampLeaf M
    ((2 * v + 1) * 2 ^ (DPTheory.ThresholdsVC1.treeHeight M - (d + 1)) - 1)
```

### `DPTheory.ThresholdsVC1.heavyDraw` (`def`, L3335)

```lean
def DPTheory.ThresholdsVC1.heavyDraw :
{M : ℕ} → ℝ → Multiset (Fin (M + 1)) → PMF (Fin (M + 1))
:=
fun {M} b s =>
  let V := { v // 0 < DPTheory.ThresholdsVC1.nodeQuality s v };
  if h : Nonempty V then
    PMF.map (fun v => DPTheory.ThresholdsVC1.middleLeaf M ↑(↑v).1 ↑(↑v).2)
      (DPTheory.boltzmannPMF b (fun x v => ↑(DPTheory.ThresholdsVC1.nodeQuality s ↑v)) ())
  else PMF.pure 0
```

### `DPTheory.ThresholdsVC1.liftDraw` (`def`, L3344)

```lean
def DPTheory.ThresholdsVC1.liftDraw :
{M : ℕ} →
  ℝ →
    Multiset (Fin (M + 1)) →
      Multiset (Fin (M + 1)) → Fin (DPTheory.ThresholdsVC1.treeHeight M + 1) → PMF (Fin (M + 1))
:=
fun {M} b s c d =>
  have v := DPTheory.ThresholdsVC1.pathAddr s ↑d;
  have w := 2 ^ (DPTheory.ThresholdsVC1.treeHeight M - ↑d);
  let k := if ↑d < DPTheory.ThresholdsVC1.treeHeight M then 2 else 1;
  have leaf := fun i =>
    if ↑i = 0 then DPTheory.ThresholdsVC1.clampLeaf M (v * w)
    else
      if ↑i = 1 then DPTheory.ThresholdsVC1.clampLeaf M ((v + 1) * w - 1)
      else DPTheory.ThresholdsVC1.middleLeaf M (↑d) v;
  PMF.map leaf (DPTheory.boltzmannPMF b (fun x i => DPTheory.ThresholdsVC1.bagScore c (leaf i)) ())
```

### `DPTheory.ThresholdsVC1.rightDiscard` (`def`, L3355)

```lean
def DPTheory.ThresholdsVC1.rightDiscard :
{M : ℕ} → ℕ → Multiset (Fin (M + 1)) → Multiset (Fin (M + 1))
:=
fun {M} k s => DPTheory.ThresholdsVC1.discard k s
```

### `DPTheory.ThresholdsVC1.coreRows` (`def`, L3358)

```lean
def DPTheory.ThresholdsVC1.coreRows :
{M : ℕ} → ℕ → ℕ → ℕ → Multiset (Fin (M + 1)) → Multiset (Fin (M + 1))
:=
fun {M} t j k s =>
  DPTheory.ThresholdsVC1.rightDiscard (t + k) (DPTheory.ThresholdsVC1.discard (t + j) s)
```

### `DPTheory.ThresholdsVC1.scoringRows` (`def`, L3361)

```lean
def DPTheory.ThresholdsVC1.scoringRows :
{M : ℕ} → ℕ → ℕ → Multiset (Fin (M + 1)) → Multiset (Fin (M + 1))
:=
fun {M} t j s =>
  DPTheory.ThresholdsVC1.firstRanks t s +
    have this := DPTheory.ThresholdsVC1.firstRanks t (DPTheory.ThresholdsVC1.discard (t + j) s);
    this
```

### `DPTheory.ThresholdsVC1.runIP` (`def`, L3386)

```lean
def DPTheory.ThresholdsVC1.runIP :
ℝ →
  ℕ →
    (n D M : ℕ) → DPTheory.ThresholdsVC1.StopTable D n → Multiset (Fin (M + 1)) → PMF (Fin (M + 1))
:=
fun b t n x x_1 x_2 x_3 =>
  Nat.brecOn (motive := fun x =>
    (x_4 : ℕ) →
      DPTheory.ThresholdsVC1.StopTable x n → Multiset (Fin (x_4 + 1)) → PMF (Fin (x_4 + 1)))
    x (DPTheory.ThresholdsVC1.runIP._f b t n) x_1 x_2 x_3
```

### `DPTheory.ThresholdsVC1.recIP` (`def`, L3400)

```lean
def DPTheory.ThresholdsVC1.recIP :
{M : ℕ} → ℝ → ℕ → Multiset (Fin (M + 1)) → PMF (Fin (M + 1))
:=
fun {M} b t s =>
  have D := DPTheory.ThresholdsVC1.depth (M + 1);
  (DPTheory.ThresholdsVC1.stopLaw D s.card t b).bind fun table =>
    DPTheory.ThresholdsVC1.runIP b t s.card D M table s
```

### `DPTheory.ThresholdsVC1.rankWindow` (`def`, L3470)

```lean
def DPTheory.ThresholdsVC1.rankWindow :
{X : Type} → [LinearOrder X] → X → ℕ → Multiset X → Multiset X
:=
fun {X} [LinearOrder X] m r s =>
  DPTheory.ThresholdsVC1.padRanks r m (DPTheory.ThresholdsVC1.discard r s)
```

### `DPTheory.ThresholdsVC1.prefixWindow` (`def`, L3494)

```lean
def DPTheory.ThresholdsVC1.prefixWindow :
{n N : ℕ} → {Z : Type} → ℕ → (Z → Fin (N + 1)) → (Fin n → Z) → Multiset (Fin (N + 1))
:=
fun {n N} {Z} r g s => DPTheory.ThresholdsVC1.rankWindow 0 r (DPTheory.ThresholdsVC1.rows (g ∘ s))
```

### `DPTheory.ThresholdsVC1.fpRegion` (`def`, L3521)

```lean
def DPTheory.ThresholdsVC1.fpRegion :
{X H : Type} → [Fintype X] → (H → X → Bool) → H → H → Set H → Finset X
:=
fun {X H} [Fintype X] f base t U =>
  {x |
    t ∉ DPTheory.ThresholdsVC1.supportAt f base x ∧
      ∃ h ∈ U, h ∈ DPTheory.ThresholdsVC1.supportAt f base x}
```

### `DPTheory.ThresholdsVC1.fpCost` (`def`, L3530)

```lean
def DPTheory.ThresholdsVC1.fpCost :
{X H : Type} → [Fintype X] → (H → X → Bool) → H → H → PMF X → Set H → ℝ
:=
fun {X H} [Fintype X] f base t p U => ∑ x ∈ DPTheory.ThresholdsVC1.fpRegion f base t U, (p x).toReal
```

### `DPTheory.ThresholdsVC1.ExtensionSpec` (`def`, L3585)

```lean
def DPTheory.ThresholdsVC1.ExtensionSpec :
{X H : Type} → [Fintype X] → (H → X → Bool) → H → Set H → ℕ → Finset H → Prop
:=
fun {X H} [Fintype X] f base U J L =>
  ↑L ⊆ U ∧
    L.Nonempty ∧
      L.card ≤ 2 ^ J ∧
        ∀ t ∈ U,
          ∀ (p : PMF X),
            ∃ h ∈ L,
              (↑J + 1) * DPTheory.ThresholdsVC1.fpCost f base t p {h} ≤
                DPTheory.ThresholdsVC1.fpCost f base t p U
```

### `DPTheory.ThresholdsVC1.missedPrefix` (`def`, L3651)

```lean
def DPTheory.ThresholdsVC1.missedPrefix :
{X H : Type} → [Fintype X] → (H → X → Bool) → H → H → PMF X → Set H → ℝ
:=
fun {X H} [Fintype X] f base t p U =>
  ∑ x,
    if
        t ∈ DPTheory.ThresholdsVC1.supportAt f base x ∧
          ¬U ⊆ DPTheory.ThresholdsVC1.supportAt f base x then
      (p x).toReal
    else 0
```

### `DPTheory.ThresholdsVC1.lossBit` (`def`, L3700)

```lean
def DPTheory.ThresholdsVC1.lossBit :
{X : Type} → (X → Bool) → (X → Bool) → X → ℝ
:=
fun {X} g y x => if g x ≠ y x then 1 else 0
```

### `DPTheory.ThresholdsVC1.confidenceScale` (`def`, L3858)

```lean
def DPTheory.ThresholdsVC1.confidenceScale :
ℕ → ℝ → ℝ → ℝ → ℝ
:=
fun M ε δ β => 10 ^ 6 * (↑(DPTheory.ThresholdsVC1.depth M) + 1) / (β * min δ ε)
```

### `DPTheory.ThresholdsVC1.blockSize` (`def`, L3861)

```lean
def DPTheory.ThresholdsVC1.blockSize :
ℕ → ℝ → ℝ → ℝ → ℕ
:=
fun M ε δ β => ⌈64 * Real.log (DPTheory.ThresholdsVC1.confidenceScale M ε δ β) / (ε / 40)⌉₊
```

### `DPTheory.ThresholdsVC1.scheduledRows` (`def`, L3864)

```lean
def DPTheory.ThresholdsVC1.scheduledRows :
ℕ → ℝ → ℝ → ℝ → ℕ
:=
fun M ε δ β => (8 * DPTheory.ThresholdsVC1.depth M + 2) * DPTheory.ThresholdsVC1.blockSize M ε δ β
```

### `DPTheory.ThresholdsVC1.along` (`def`, L4003)

```lean
def DPTheory.ThresholdsVC1.along :
{M : ℕ} →
  ℕ →
    Multiset (Fin (M + 1)) →
      Multiset (Fin (M + 1)) → Multiset (Fin (DPTheory.ThresholdsVC1.treeHeight M + 1))ᵒᵈ
:=
fun {M} t s p =>
  DPTheory.ThresholdsVC1.discard (2 * t) (Multiset.map (DPTheory.ThresholdsVC1.branchDepth p) s)
```

### `DPTheory.ThresholdsVC1.liftLeaf` (`def`, L4122)

```lean
def DPTheory.ThresholdsVC1.liftLeaf :
{M : ℕ} →
  Multiset (Fin (M + 1)) →
    (d : Fin (DPTheory.ThresholdsVC1.treeHeight M + 1)) →
      Fin ((if ↑d < DPTheory.ThresholdsVC1.treeHeight M then 2 else 1) + 1) → Fin (M + 1)
:=
fun {M} a d i =>
  have v := DPTheory.ThresholdsVC1.pathAddr a ↑d;
  have w := 2 ^ (DPTheory.ThresholdsVC1.treeHeight M - ↑d);
  if ↑i = 0 then DPTheory.ThresholdsVC1.clampLeaf M (v * w)
  else
    if ↑i = 1 then DPTheory.ThresholdsVC1.clampLeaf M ((v + 1) * w - 1)
    else DPTheory.ThresholdsVC1.middleLeaf M (↑d) v
```

### `DPTheory.ThresholdsVC1.safeStops` (`def`, L4303)

```lean
def DPTheory.ThresholdsVC1.safeStops :
{D n : ℕ} → DPTheory.ThresholdsVC1.StopTable D n → Prop
:=
fun {D n} T => ∀ (i : Fin D), T i 0 = false
```

### `DPTheory.ThresholdsVC1.shiftBuffer` (`def`, L4524)

```lean
def DPTheory.ThresholdsVC1.shiftBuffer :
{X : Type} → [LinearOrder X] → {t : ℕ} → Multiset X → Multiset X → Fin (2 * t + 1) → Fin (2 * t + 1)
:=
fun {X} [LinearOrder X] {t} s u j =>
  if DPTheory.ThresholdsVC1.firstRanks t s = DPTheory.ThresholdsVC1.firstRanks t u then j
  else DPTheory.ThresholdsVC1.clampLeaf (2 * t) (↑j + u.card - s.card)
```

### `DPTheory.ThresholdsVC1.Cuts` (`abbrev`, L4575)

```lean
abbrev DPTheory.ThresholdsVC1.Cuts :
ℕ → Type
:=
fun t => Fin (2 * t + 1) × Fin (2 * t + 1)
```

### `DPTheory.ThresholdsVC1.insideCuts` (`def`, L4577)

```lean
def DPTheory.ThresholdsVC1.insideCuts :
{t : ℕ} → DPTheory.ThresholdsVC1.Cuts t → Prop
:=
fun {t} c => (0 < ↑c.1 ∧ ↑c.1 < 2 * t) ∧ 0 < ↑c.2 ∧ ↑c.2 < 2 * t
```

### `DPTheory.ThresholdsVC1.cutWeight` (`def`, L4580)

```lean
def DPTheory.ThresholdsVC1.cutWeight :
{t : ℕ} → ℝ → DPTheory.ThresholdsVC1.Cuts t → ENNReal
:=
fun {t} b c =>
  (DPTheory.ThresholdsVC1.bufferLaw b t) c.1 * (DPTheory.ThresholdsVC1.bufferLaw b t) c.2
```

### `DPTheory.ThresholdsVC1.restRows` (`def`, L4582)

```lean
def DPTheory.ThresholdsVC1.restRows :
{M t : ℕ} → Multiset (Fin (M + 1)) → Fin (2 * t + 1) → Multiset (Fin (M + 1))
:=
fun {M t} s j => DPTheory.ThresholdsVC1.discard (t + ↑j) s
```

### `DPTheory.ThresholdsVC1.shiftCuts` (`def`, L4585)

```lean
def DPTheory.ThresholdsVC1.shiftCuts :
{M t : ℕ} →
  Multiset (Fin (M + 1)) →
    Multiset (Fin (M + 1)) → DPTheory.ThresholdsVC1.Cuts t → DPTheory.ThresholdsVC1.Cuts t
:=
fun {M t} s u c =>
  have j := DPTheory.ThresholdsVC1.shiftBuffer s u c.1;
  (j,
    DPTheory.ThresholdsVC1.shiftBuffer (DPTheory.ThresholdsVC1.restRows s c.1)
      (DPTheory.ThresholdsVC1.restRows u j) c.2)
```

### `DPTheory.ThresholdsVC1.cutCore` (`def`, L4592)

```lean
def DPTheory.ThresholdsVC1.cutCore :
{M t : ℕ} → Multiset (Fin (M + 1)) → DPTheory.ThresholdsVC1.Cuts t → Multiset (Fin (M + 1))
:=
fun {M t} s c => DPTheory.ThresholdsVC1.coreRows t (↑c.1) (↑c.2) s
```

### `DPTheory.ThresholdsVC1.cutScores` (`def`, L4595)

```lean
def DPTheory.ThresholdsVC1.cutScores :
{M t : ℕ} → Multiset (Fin (M + 1)) → DPTheory.ThresholdsVC1.Cuts t → Multiset (Fin (M + 1))
:=
fun {M t} s c => DPTheory.ThresholdsVC1.scoringRows t (↑c.1) s
```

### `DPTheory.ThresholdsVC1.nextRows` (`def`, L4661)

```lean
def DPTheory.ThresholdsVC1.nextRows :
{M t : ℕ} →
  Multiset (Fin (M + 1)) →
    DPTheory.ThresholdsVC1.Cuts t → Multiset (Fin (DPTheory.ThresholdsVC1.treeHeight M + 1))
:=
fun {M t} s c => DPTheory.ThresholdsVC1.depthInput t (DPTheory.ThresholdsVC1.cutCore s c)
```

### `DPTheory.ThresholdsVC1.lightPrefix` (`def`, L4664)

```lean
def DPTheory.ThresholdsVC1.lightPrefix :
{t M : ℕ} → Multiset (Fin (M + 1)) → List (DPTheory.ThresholdsVC1.Cuts t) → Prop
:=
fun {t} x x_1 x_2 =>
  List.brecOn (motive := fun x => (x : ℕ) → Multiset (Fin (x + 1)) → Prop) x_2
    DPTheory.ThresholdsVC1.lightPrefix._f x x_1
```

### `DPTheory.ThresholdsVC1.shiftTrace` (`def`, L4671)

```lean
def DPTheory.ThresholdsVC1.shiftTrace :
{t M : ℕ} →
  Multiset (Fin (M + 1)) →
    Multiset (Fin (M + 1)) →
      List (DPTheory.ThresholdsVC1.Cuts t) → List (DPTheory.ThresholdsVC1.Cuts t)
:=
fun {t} x x_1 x_2 x_3 =>
  List.brecOn (motive := fun x =>
    (x : ℕ) →
      Multiset (Fin (x + 1)) → Multiset (Fin (x + 1)) → List (DPTheory.ThresholdsVC1.Cuts t))
    x_3 DPTheory.ThresholdsVC1.shiftTrace._f x x_1 x_2
```

### `DPTheory.ThresholdsVC1.traceWeight` (`def`, L4678)

```lean
def DPTheory.ThresholdsVC1.traceWeight :
{t : ℕ} → ℝ → List (DPTheory.ThresholdsVC1.Cuts t) → ENNReal
:=
fun {t} b cs => (List.map (DPTheory.ThresholdsVC1.cutWeight b) cs).prod
```

### `DPTheory.ThresholdsVC1.alignedTrace` (`def`, L4680)

```lean
def DPTheory.ThresholdsVC1.alignedTrace :
{t M : ℕ} →
  Multiset (Fin (M + 1)) →
    Multiset (Fin (M + 1)) →
      List (DPTheory.ThresholdsVC1.Cuts t) → List (DPTheory.ThresholdsVC1.Cuts t) → Prop
:=
fun {t} x x_1 x_2 x_3 x_4 =>
  List.brecOn (motive := fun x =>
    (x : ℕ) →
      Multiset (Fin (x + 1)) → Multiset (Fin (x + 1)) → List (DPTheory.ThresholdsVC1.Cuts t) → Prop)
    x_3 DPTheory.ThresholdsVC1.alignedTrace._f x x_1 x_2 x_4
```

### `DPTheory.ThresholdsVC1.followsStops` (`def`, L4771)

```lean
def DPTheory.ThresholdsVC1.followsStops :
{t : ℕ} →
  Bool →
    ℝ → {M : ℕ} → Multiset (Fin (M + 1)) → List (DPTheory.ThresholdsVC1.Cuts t) → (ℕ → ℝ) → Prop
:=
fun {t} heavy R x x_1 x_2 x_3 =>
  List.brecOn (motive := fun x => (x : ℕ) → Multiset (Fin (x + 1)) → (ℕ → ℝ) → Prop) x_2
    (DPTheory.ThresholdsVC1.followsStops._f heavy R) x x_1 x_3
```

### `DPTheory.ThresholdsVC1.shiftStop` (`def`, L4781)

```lean
def DPTheory.ThresholdsVC1.shiftStop :
Bool → ℕ → (ℕ → ℝ) → ℕ → ℝ
:=
fun heavy l Z i => if heavy = true ∧ i + 1 = l then Z i + 2 else Z i
```

### `DPTheory.ThresholdsVC1.Occupied` (`abbrev`, L4910)

```lean
abbrev DPTheory.ThresholdsVC1.Occupied :
{M : ℕ} → Multiset (Fin (M + 1)) → Type
:=
fun {M} s => { v // 0 < DPTheory.ThresholdsVC1.nodeQuality s v }
```

### `DPTheory.ThresholdsVC1.straddles` (`def`, L4924)

```lean
def DPTheory.ThresholdsVC1.straddles :
{M : ℕ} → DPTheory.ThresholdsVC1.NodeAddr M → Fin (M + 1) → Fin (M + 1) → Prop
:=
fun {M} v x y =>
  ↑x / 2 ^ (DPTheory.ThresholdsVC1.treeHeight M - (↑v.1 + 1)) = 2 * ↑v.2 ∧
    ↑y / 2 ^ (DPTheory.ThresholdsVC1.treeHeight M - (↑v.1 + 1)) = 2 * ↑v.2 + 1
```

### `DPTheory.ThresholdsVC1.heavyIndexLaw` (`def`, L4972)

```lean
def DPTheory.ThresholdsVC1.heavyIndexLaw :
{M : ℕ} →
  ℝ →
    (s : Multiset (Fin (M + 1))) →
      [Nonempty (DPTheory.ThresholdsVC1.Occupied s)] → PMF (DPTheory.ThresholdsVC1.Occupied s)
:=
fun {M} b s [Nonempty (DPTheory.ThresholdsVC1.Occupied s)] =>
  DPTheory.boltzmannPMF b (fun x v => ↑(DPTheory.ThresholdsVC1.nodeQuality s ↑v)) ()
```

### `DPTheory.ThresholdsVC1.heavyPartition` (`def`, L5008)

```lean
def DPTheory.ThresholdsVC1.heavyPartition :
{M : ℕ} → ℝ → Multiset (Fin (M + 1)) → ℝ
:=
fun {M} b s => DPTheory.expPartition b (fun x v => ↑(DPTheory.ThresholdsVC1.nodeQuality s ↑v)) ()
```

### `DPTheory.ThresholdsVC1.heavyFactor` (`def`, L5011)

```lean
def DPTheory.ThresholdsVC1.heavyFactor :
{M : ℕ} → ℝ → Multiset (Fin (M + 1)) → Multiset (Fin (M + 1)) → ENNReal
:=
fun {M} b s u =>
  ENNReal.ofReal
    (Real.exp b * DPTheory.ThresholdsVC1.heavyPartition b u /
      DPTheory.ThresholdsVC1.heavyPartition b s)
```

### `DPTheory.ThresholdsVC1.heavyBad` (`def`, L5014)

```lean
def DPTheory.ThresholdsVC1.heavyBad :
{M : ℕ} → ℝ → Multiset (Fin (M + 1)) → ℝ
:=
fun {M} b s => ↑s.card ^ 2 * Real.exp (b * (1 - ↑(DPTheory.ThresholdsVC1.heavyScore s)))
```

### `DPTheory.ThresholdsVC1.ancestorMargin` (`def`, L5132)

```lean
def DPTheory.ThresholdsVC1.ancestorMargin :
{n : ℕ} → {K : Type} → [DecidableEq K] → (Fin n → Option K) → K → ℝ
:=
fun {n} {K} [DecidableEq K] s k =>
  ↑(DPTheory.ThresholdsVC1.countRows s fun x => x = some k) -
    ↑(DPTheory.ThresholdsVC1.countRows s fun a => a ≠ none ∧ a ≠ some k)
```

### `DPTheory.ThresholdsVC1.majorityKey` (`def`, L5159)

```lean
def DPTheory.ThresholdsVC1.majorityKey :
{n : ℕ} → {K : Type} → [DecidableEq K] → (Fin n → Option K) → Option K
:=
fun {n} {K} [DecidableEq K] s =>
  if h : ∃ k, 0 < DPTheory.ThresholdsVC1.ancestorMargin s k then some h.choose else none
```

### `DPTheory.ThresholdsVC1.majorityGap` (`def`, L5170)

```lean
def DPTheory.ThresholdsVC1.majorityGap :
{n : ℕ} → {K : Type} → [DecidableEq K] → (Fin n → Option K) → ℝ
:=
fun {n} {K} [DecidableEq K] s =>
  match DPTheory.ThresholdsVC1.majorityKey s with
  | none => 0
  | some k => DPTheory.ThresholdsVC1.ancestorMargin s k
```

### `DPTheory.ThresholdsVC1.gapScore` (`def`, L5208)

```lean
def DPTheory.ThresholdsVC1.gapScore :
{n : ℕ} → {K : Type} → [DecidableEq K] → ℝ → (Fin n → Option K) → Bool → ℝ
:=
fun {n} {K} [DecidableEq K] τ s i => if i = true then DPTheory.ThresholdsVC1.majorityGap s else τ
```

### `DPTheory.ThresholdsVC1.ancestorHistogram` (`def`, L5211)

```lean
def DPTheory.ThresholdsVC1.ancestorHistogram :
{n : ℕ} → {K : Type} → [DecidableEq K] → ℝ → ℝ → (Fin n → Option K) → PMF (Option K)
:=
fun {n} {K} [DecidableEq K] b τ s =>
  PMF.map (fun i => if i = true then DPTheory.ThresholdsVC1.majorityKey s else none)
    (DPTheory.expMechPMF (DPTheory.ThresholdsVC1.gapScore τ) 2 (4 * b) s)
```

### `DPTheory.ThresholdsVC1.supportPath` (`def`, L5318)

```lean
def DPTheory.ThresholdsVC1.supportPath :
{X H : Type} → [Fintype X] → (H → X → Bool) → H → Set H → Finset (Set H)
:=
fun {X H} [Fintype X] f base U =>
  {V ∈ Finset.image (DPTheory.ThresholdsVC1.supportAt f base) Finset.univ | U ⊆ V}
```

### `DPTheory.ThresholdsVC1.level` (`def`, L5321)

```lean
def DPTheory.ThresholdsVC1.level :
{X H : Type} → [Fintype X] → (H → X → Bool) → H → Set H → ℕ
:=
fun {X H} [Fintype X] f base U => (DPTheory.ThresholdsVC1.supportPath f base U).card
```

### `DPTheory.ThresholdsVC1.ancestorKey` (`def`, L5370)

```lean
def DPTheory.ThresholdsVC1.ancestorKey :
{X H : Type} → [Fintype X] → (H → X → Bool) → H → ℕ → X × Bool → Option (Set H)
:=
fun {X H} [Fintype X] f base d z =>
  if z.2 ≠ f base z.1 ∧ 0 < d then
    if h :
        ∃
          V ∈
            DPTheory.ThresholdsVC1.supportPath f base (DPTheory.ThresholdsVC1.supportAt f base z.1),
          DPTheory.ThresholdsVC1.level f base V = d then
      some h.choose
    else none
  else none
```

### `DPTheory.ThresholdsVC1.reaches` (`def`, L5415)

```lean
def DPTheory.ThresholdsVC1.reaches :
{X H : Type} → [Fintype X] → (H → X → Bool) → H → H → ℕ → X → Prop
:=
fun {X H} [Fintype X] f base t d x =>
  t ∈ DPTheory.ThresholdsVC1.supportAt f base x ∧
    d ≤ DPTheory.ThresholdsVC1.level f base (DPTheory.ThresholdsVC1.supportAt f base x)
```

### `DPTheory.ThresholdsVC1.beyondMass` (`def`, L5418)

```lean
def DPTheory.ThresholdsVC1.beyondMass :
{X H : Type} → [Fintype X] → (H → X → Bool) → H → H → ℕ → PMF X → ℝ
:=
fun {X H} [Fintype X] f base t d p =>
  ∑ x, if DPTheory.ThresholdsVC1.reaches f base t (d + 1) x then (p x).toReal else 0
```

### `DPTheory.ThresholdsVC1.selectedSpace` (`def`, L5421)

```lean
def DPTheory.ThresholdsVC1.selectedSpace :
{H : Type} → Option (Set H) → Set H
:=
fun {H} v => v.getD Set.univ
```

### `DPTheory.ThresholdsVC1.vcAncestor` (`def`, L5437)

```lean
def DPTheory.ThresholdsVC1.vcAncestor :
{n : ℕ} →
  {X H : Type} →
    [Fintype X] → (H → X → Bool) → H → ℕ → ℝ → ℝ → (Fin n → X × Bool) → PMF (Option (Set H))
:=
fun {n} {X H} [Fintype X] f base d b τ s =>
  DPTheory.ThresholdsVC1.ancestorHistogram b τ (DPTheory.ThresholdsVC1.ancestorKey f base d ∘ s)
```

### `DPTheory.ThresholdsVC1.squareSlack` (`def`, L5503)

```lean
def DPTheory.ThresholdsVC1.squareSlack :
ℕ → ℝ
:=
fun n => 1 / (100 * ↑n ^ 2)
```

### `DPTheory.ThresholdsVC1.centeredClass` (`def`, L5557)

```lean
def DPTheory.ThresholdsVC1.centeredClass :
{H X : Type} → (H → X → Bool) → H → H → X → Bool
:=
fun {H X} f base h x => decide (h ∈ DPTheory.ThresholdsVC1.supportAt f base x)
```

### `DPTheory.ThresholdsVC1.depthRow` (`def`, L5666)

```lean
def DPTheory.ThresholdsVC1.depthRow :
{X H : Type} → [Fintype X] → (H → X → Bool) → H → (N : ℕ) → X × Bool → Fin (N + 1)
:=
fun {X H} [Fintype X] f base N z =>
  if z.2 ≠ f base z.1 ∧ (DPTheory.ThresholdsVC1.supportAt f base z.1).Nonempty then
    DPTheory.ThresholdsVC1.clampLeaf N
      (DPTheory.ThresholdsVC1.level f base (DPTheory.ThresholdsVC1.supportAt f base z.1))
  else 0
```

### `DPTheory.ThresholdsVC1.prefixChoice` (`def`, L5714)

```lean
def DPTheory.ThresholdsVC1.prefixChoice :
{n N : ℕ} →
  {X H : Type} →
    [Fintype X] →
      (H → X → Bool) → H → ℝ → ℝ → (Fin n → X × Bool) → Fin (N + 1) → PMF (Option (Set H))
:=
fun {n N} {X H} [Fintype X] f base b τ s d =>
  if ↑d = 0 then PMF.pure none else DPTheory.ThresholdsVC1.vcAncestor f base (↑d) b τ s
```

### `DPTheory.ThresholdsVC1.vcPrefix` (`def`, L5718)

```lean
def DPTheory.ThresholdsVC1.vcPrefix :
{n N : ℕ} →
  {X H : Type} →
    [Fintype X] →
      (H → X → Bool) →
        H →
          ℕ →
            ℝ →
              ℝ →
                (Multiset (Fin (N + 1)) → PMF (Fin (N + 1))) →
                  (Fin n → X × Bool) → PMF (Option (Set H))
:=
fun {n N} {X H} [Fintype X] f base r b τ A s =>
  (A (DPTheory.ThresholdsVC1.prefixWindow r (DPTheory.ThresholdsVC1.depthRow f base N) s)).bind
    (DPTheory.ThresholdsVC1.prefixChoice f base b τ s)
```

### `DPTheory.ThresholdsVC1.badVersion` (`def`, L5747)

```lean
def DPTheory.ThresholdsVC1.badVersion :
{X H : Type} → [Fintype X] → (H → X → Bool) → H → H → PMF X → ℝ → Set (Option (Set H))
:=
fun {X H} [Fintype X] f base t p α =>
  {v |
    t ∉ DPTheory.ThresholdsVC1.selectedSpace v ∨
      α < DPTheory.ThresholdsVC1.missedPrefix f base t p (DPTheory.ThresholdsVC1.selectedSpace v)}
```

### `DPTheory.ThresholdsVC1.missedWindow` (`def`, L5750)

```lean
def DPTheory.ThresholdsVC1.missedWindow :
{n : ℕ} →
  {X H : Type} → [Fintype X] → ℕ → ℕ → (H → X → Bool) → H → H → PMF X → ℝ → (Fin n → X) → Prop
:=
fun {n} {X H} [Fintype X] N r f base t p α s =>
  ∃ d,
    α < DPTheory.ThresholdsVC1.beyondMass f base t (↑d) p ∧
      DPTheory.ThresholdsVC1.countRows s (DPTheory.ThresholdsVC1.reaches f base t (↑d + 1)) < 2 * r
```

### `DPTheory.ThresholdsVC1.splitLearn` (`def`, L5917)

```lean
def DPTheory.ThresholdsVC1.splitLearn :
{n : ℕ} →
  {X H V : Type} →
    {m : ℕ} →
      ((Fin n → X × Bool) → PMF V) →
        (V → (Fin m → X × Bool) → PMF H) → (Fin (n + m) → X × Bool) → PMF H
:=
fun {n} {X H V} {m} A B s =>
  (A fun i => s (Fin.castAdd m i)).bind fun v => B v fun i => s (Fin.natAdd n i)
```

### `DPTheory.ThresholdsVC1.unitLaw` (`def`, L6145)

```lean
def DPTheory.ThresholdsVC1.unitLaw :
MeasureTheory.Measure ℝ
:=
MeasureTheory.volume.restrict (Set.Icc 0 1)
```

### `DPTheory.ThresholdsVC1.noiseLaw` (`def`, L6149)

```lean
def DPTheory.ThresholdsVC1.noiseLaw :
ℝ → MeasureTheory.Measure ℝ
:=
fun b =>
  MeasureTheory.Measure.map (DPTheory.ThresholdsVC1.laplaceQuantile b)
    DPTheory.ThresholdsVC1.unitLaw
```

### `DPTheory.ThresholdsVC1.noiseDensity` (`def`, L6211)

```lean
def DPTheory.ThresholdsVC1.noiseDensity :
ℝ → ℝ → ENNReal
:=
fun b x => ENNReal.ofReal (b / 2) * ENNReal.ofReal (Real.exp (-b * |x|))
```

### `DPTheory.ThresholdsVC1.rawTable` (`def`, L6282)

```lean
def DPTheory.ThresholdsVC1.rawTable :
(D n : ℕ) → ℕ → ℝ → (Fin D → ℝ) → DPTheory.ThresholdsVC1.StopTable D n
:=
fun D n t R Z i k => if 3 * ↑t / 4 + R ≤ ↑↑k + Z i then true else false
```

### `DPTheory.ThresholdsVC1.noiseVector` (`def`, L6292)

```lean
def DPTheory.ThresholdsVC1.noiseVector :
ℝ → (D : ℕ) → MeasureTheory.Measure (Fin D → ℝ)
:=
fun b D => MeasureTheory.Measure.pi fun x => DPTheory.ThresholdsVC1.noiseLaw b
```

### `DPTheory.ThresholdsVC1.testMass` (`def`, L6332)

```lean
def DPTheory.ThresholdsVC1.testMass :
{X : Type} → [Fintype X] → PMF X → (X → ENNReal) → ENNReal
:=
fun {X} [Fintype X] p f => ∑ x, p x * f x
```

### `DPTheory.ThresholdsVC1.conditionalRun` (`def`, L6415)

```lean
def DPTheory.ThresholdsVC1.conditionalRun :
{M : ℕ} → ℝ → ℕ → ℕ → ℕ → ℝ → Multiset (Fin (M + 1)) → (Fin (M + 1) → ENNReal) → ENNReal
:=
fun {M} b t n D R s f =>
  ∫⁻ (Z : Fin D → ℝ),
    DPTheory.ThresholdsVC1.testMass
      (DPTheory.ThresholdsVC1.runIP b t n D M (DPTheory.ThresholdsVC1.rawTable D n t R Z) s)
      f ∂DPTheory.ThresholdsVC1.noiseVector b D
```

### `DPTheory.ThresholdsVC1.stopSet` (`def`, L6462)

```lean
def DPTheory.ThresholdsVC1.stopSet :
ℕ → ℕ → ℝ → Set ℝ
:=
fun t G R => {z | 3 * ↑t / 4 + R ≤ ↑G + z}
```

### `DPTheory.ThresholdsVC1.mixStop` (`def`, L6467)

```lean
def DPTheory.ThresholdsVC1.mixStop :
ℝ → ℕ → ℕ → ℝ → ENNReal → ENNReal → ENNReal
:=
fun b t G R H F =>
  (DPTheory.ThresholdsVC1.noiseLaw b) (DPTheory.ThresholdsVC1.stopSet t G R) * H +
    (DPTheory.ThresholdsVC1.noiseLaw b) (DPTheory.ThresholdsVC1.stopSet t G R)ᶜ * F
```

### `DPTheory.ThresholdsVC1.atCut` (`def`, L6480)

```lean
def DPTheory.ThresholdsVC1.atCut :
{M : ℕ} →
  ℝ →
    (t : ℕ) →
      ℕ →
        ℕ →
          ℝ →
            Multiset (Fin (M + 1)) →
              (Fin (M + 1) → ENNReal) → DPTheory.ThresholdsVC1.Cuts t → ENNReal
:=
fun {M} b t n D R s f c =>
  DPTheory.ThresholdsVC1.mixStop b t
    (DPTheory.ThresholdsVC1.heavyScore (DPTheory.ThresholdsVC1.cutCore s c)) R
    (DPTheory.ThresholdsVC1.testMass
      (DPTheory.ThresholdsVC1.heavyDraw b (DPTheory.ThresholdsVC1.cutCore s c)) f)
    (DPTheory.ThresholdsVC1.conditionalRun b t n D R (DPTheory.ThresholdsVC1.nextRows s c) fun d =>
      DPTheory.ThresholdsVC1.testMass
        (DPTheory.ThresholdsVC1.liftDraw b (DPTheory.ThresholdsVC1.cutCore s c)
          (DPTheory.ThresholdsVC1.cutScores s c) d)
        f)
```

### `DPTheory.ThresholdsVC1.tableCut` (`def`, L6487)

```lean
def DPTheory.ThresholdsVC1.tableCut :
{M : ℕ} →
  ℝ →
    (t n D : ℕ) →
      Multiset (Fin (M + 1)) →
        (Fin (M + 1) → ENNReal) →
          DPTheory.ThresholdsVC1.Cuts t → DPTheory.ThresholdsVC1.StopTable (D + 1) n → ENNReal
:=
fun {M} b t n D s f c T =>
  have a := DPTheory.ThresholdsVC1.cutCore s c;
  if T 0 (DPTheory.ThresholdsVC1.clampLeaf n (DPTheory.ThresholdsVC1.heavyScore a)) = true then
    DPTheory.ThresholdsVC1.testMass (DPTheory.ThresholdsVC1.heavyDraw b a) f
  else
    DPTheory.ThresholdsVC1.testMass
      (DPTheory.ThresholdsVC1.runIP b t n D (DPTheory.ThresholdsVC1.treeHeight M)
        (fun i => T i.succ) (DPTheory.ThresholdsVC1.nextRows s c))
      fun d =>
      DPTheory.ThresholdsVC1.testMass
        (DPTheory.ThresholdsVC1.liftDraw b a (DPTheory.ThresholdsVC1.cutScores s c) d) f
```

### `DPTheory.ThresholdsVC1.price` (`def`, L6559)

```lean
def DPTheory.ThresholdsVC1.price :
ℝ → ℝ → ENNReal
:=
fun b k => ENNReal.ofReal (Real.exp (k * b))
```

### `DPTheory.ThresholdsVC1.rare` (`def`, L6560)

```lean
def DPTheory.ThresholdsVC1.rare :
ℝ → ℕ → ENNReal
:=
fun b t => ENNReal.ofReal (Real.exp (-(b * (↑t / 10))))
```

### `DPTheory.ThresholdsVC1.cutLoss` (`def`, L6704)

```lean
def DPTheory.ThresholdsVC1.cutLoss :
ℝ → ℕ → ENNReal
:=
fun b t => ↑(Fintype.card (DPTheory.ThresholdsVC1.Cuts t)) * DPTheory.ThresholdsVC1.rare b t
```

### `DPTheory.ThresholdsVC1.pairPrice` (`def`, L6742)

```lean
def DPTheory.ThresholdsVC1.pairPrice :
{M : ℕ} → ℝ → Multiset (Fin (M + 1)) → Multiset (Fin (M + 1)) → ENNReal
:=
fun {M} b s u =>
  if s = u then DPTheory.ThresholdsVC1.price b 4 else DPTheory.ThresholdsVC1.price b 7
```

### `DPTheory.ThresholdsVC1.liftCharge` (`def`, L6745)

```lean
def DPTheory.ThresholdsVC1.liftCharge :
{M : ℕ} → Multiset (Fin (M + 1)) → Multiset (Fin (M + 1)) → ℝ
:=
fun {M} s u => if s = u then 0 else 2
```

### `DPTheory.ThresholdsVC1.heavyLoss` (`def`, L6747)

```lean
def DPTheory.ThresholdsVC1.heavyLoss :
ℝ → ℕ → ℕ → ENNReal
:=
fun b t B => 2 * ↑B ^ 2 * DPTheory.ThresholdsVC1.rare b t
```

### `DPTheory.ThresholdsVC1.returnLoss` (`def`, L6749)

```lean
def DPTheory.ThresholdsVC1.returnLoss :
ℝ → ℕ → ENNReal
:=
fun b t => DPTheory.ThresholdsVC1.price b 7 * (3 * DPTheory.ThresholdsVC1.rare b t)
```

### `DPTheory.ThresholdsVC1.stepLoss` (`def`, L6751)

```lean
def DPTheory.ThresholdsVC1.stepLoss :
ℝ → ℕ → ℕ → ENNReal
:=
fun b t B =>
  DPTheory.ThresholdsVC1.heavyLoss b t B + DPTheory.ThresholdsVC1.returnLoss b t +
    2 * DPTheory.ThresholdsVC1.rare b t
```

### `DPTheory.ThresholdsVC1.depthLoss` (`def`, L6754)

```lean
def DPTheory.ThresholdsVC1.depthLoss :
ℝ → ℕ → ℕ → ℕ → ENNReal
:=
fun b t B D =>
  8 * DPTheory.ThresholdsVC1.rare b t +
    ↑D * (DPTheory.ThresholdsVC1.stepLoss b t B + DPTheory.ThresholdsVC1.cutLoss b t)
```

### `DPTheory.ThresholdsVC1.returnTest` (`def`, L6792)

```lean
def DPTheory.ThresholdsVC1.returnTest :
{M t : ℕ} →
  ℝ →
    Multiset (Fin (M + 1)) →
      DPTheory.ThresholdsVC1.Cuts t →
        (Fin (M + 1) → ENNReal) → Fin (DPTheory.ThresholdsVC1.treeHeight M + 1) → ENNReal
:=
fun {M t} b s c f d =>
  DPTheory.ThresholdsVC1.testMass
    (DPTheory.ThresholdsVC1.liftDraw b (DPTheory.ThresholdsVC1.cutCore s c)
      (DPTheory.ThresholdsVC1.cutScores s c) d)
    f
```

### `DPTheory.ThresholdsVC1.RunComparison` (`def`, L6824)

```lean
def DPTheory.ThresholdsVC1.RunComparison :
ℝ → ℕ → ℕ → ℕ → ℝ → Prop
:=
fun b t B D R =>
  ∀ {M n n' : ℕ} {s u : Multiset (Fin (M + 1))},
    DPTheory.AddRemoveAdj s u →
      DPTheory.ThresholdsVC1.shrink^[D] (M + 1) ≤ 8 →
        s.card ≤ n →
          u.card ≤ n' →
            s.card ≤ B →
              u.card ≤ B →
                (8 * D + 2) * t ≤ s.card →
                  (8 * D + 2) * t ≤ u.card →
                    ∀ (f g : Fin (M + 1) → ENNReal),
                      (∀ (x : Fin (M + 1)), f x ≤ 1) →
                        (∀ (x : Fin (M + 1)), g x ≤ 1) →
                          (∀ (x : Fin (M + 1)),
                              DPTheory.ThresholdsVC1.BagInterior s x → f x ≤ g x) →
                            DPTheory.ThresholdsVC1.conditionalRun b t n D R s f ≤
                              DPTheory.ThresholdsVC1.pairPrice b s u *
                                  DPTheory.ThresholdsVC1.conditionalRun b t n' D (R + 1) u g +
                                DPTheory.ThresholdsVC1.depthLoss b t B D
```

### `DPTheory.ThresholdsVC1.totalLoss` (`def`, L7018)

```lean
def DPTheory.ThresholdsVC1.totalLoss :
ℝ → ℕ → ℕ → ℕ → ENNReal
:=
fun b t B D => DPTheory.ThresholdsVC1.depthLoss b t B D + 2 * DPTheory.ThresholdsVC1.rare b t
```

### `DPTheory.ThresholdsVC1.privacyLoss` (`def`, L7042)

```lean
def DPTheory.ThresholdsVC1.privacyLoss :
ℝ → ℕ → ℕ → ℕ → ℝ
:=
fun b t B D =>
  (10 + ↑D * (2 * ↑B ^ 2 + Real.exp (7 * b) * 3 + 2 + (2 * ↑t + 1) ^ 2)) *
    Real.exp (-(b * (↑t / 10)))
```

### `DPTheory.ThresholdsVC1.sampleRate` (`def`, L7413)

```lean
def DPTheory.ThresholdsVC1.sampleRate :
ℕ → ℝ
:=
fun k => ↑k * Real.log ↑k
```

### `DPTheory.ThresholdsVC1.powerSlack` (`def`, L7414)

```lean
def DPTheory.ThresholdsVC1.powerSlack :
ℝ → ℝ → ℕ → ℝ
:=
fun c γ n => c / ↑n ^ (1 + γ)
```

### `DPTheory.ThresholdsVC1.schedulePower` (`def`, L7415)

```lean
def DPTheory.ThresholdsVC1.schedulePower :
ℝ → ℕ
:=
fun γ => ⌈3 * (1 + γ) + 1⌉₊
```

### `DPTheory.ThresholdsVC1.rateSlack` (`def`, L7416)

```lean
def DPTheory.ThresholdsVC1.rateSlack :
ℝ → ℝ → ℕ → ℝ
:=
fun ε γ M => ε / (↑(DPTheory.ThresholdsVC1.logStar M) + 1) ^ DPTheory.ThresholdsVC1.schedulePower γ
```

### `DPTheory.ThresholdsVC1.upperConstant` (`def`, L7418)

```lean
def DPTheory.ThresholdsVC1.upperConstant :
ℝ → ℝ → ℝ
:=
fun ε γ =>
  8192 *
    (64 * (Real.log (10 ^ 6 / (1 / 16 * ε)) + 2 * (↑(DPTheory.ThresholdsVC1.schedulePower γ) + 1)) /
        (ε / 40) +
      1)
```

### `DPTheory.ThresholdsVC1.lowerConstant` (`def`, L7421)

```lean
def DPTheory.ThresholdsVC1.lowerConstant :
ℝ → ℝ
:=
fun γ => min γ 1 / (64 * Real.log 81)
```

### `DPTheory.ThresholdsVC1.rateStart` (`def`, L7423)

```lean
def DPTheory.ThresholdsVC1.rateStart :
ℝ → ℝ → ℝ → ℕ
:=
fun ε c γ =>
  max 1024
    ⌈max (DPTheory.ThresholdsVC1.upperConstant ε γ)
        (max (1 / c) (Real.exp (4 * Real.log 81 / min γ 1)))⌉₊
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (368)

### `DPTheory.ThresholdsVC1.tower_strict` (`theorem`, L171)

```lean
theorem DPTheory.ThresholdsVC1.tower_strict :
StrictMono DPTheory.ThresholdsVC1.tower
```

### `DPTheory.ThresholdsVC1.tower_exists` (`theorem`, L174)

```lean
theorem DPTheory.ThresholdsVC1.tower_exists :
∀ (M : ℕ), ∃ j, M ≤ DPTheory.ThresholdsVC1.tower j
```

### `DPTheory.ThresholdsVC1.logStar_le` (`theorem`, L178)

```lean
theorem DPTheory.ThresholdsVC1.logStar_le :
∀ {M j : ℕ}, DPTheory.ThresholdsVC1.logStar M ≤ j ↔ M ≤ DPTheory.ThresholdsVC1.tower j
```

### `DPTheory.ThresholdsVC1.logStar_tower` (`theorem`, L182)

```lean
theorem DPTheory.ThresholdsVC1.logStar_tower :
∀ (j : ℕ), DPTheory.ThresholdsVC1.logStar (DPTheory.ThresholdsVC1.tower j) = j
```

### `DPTheory.ThresholdsVC1.shrink_steps` (`theorem`, L188)

```lean
theorem DPTheory.ThresholdsVC1.shrink_steps :
∀ (j M : ℕ), M ≤ 2 * DPTheory.ThresholdsVC1.tower j → DPTheory.ThresholdsVC1.shrink^[j] M ≤ 8
```

### `DPTheory.ThresholdsVC1.depth_bound` (`theorem`, L207)

```lean
theorem DPTheory.ThresholdsVC1.depth_bound :
∀ (M : ℕ),
  DPTheory.ThresholdsVC1.shrink^[DPTheory.ThresholdsVC1.depth M] M ≤ 8 ∧
    DPTheory.ThresholdsVC1.depth M ≤ DPTheory.ThresholdsVC1.logStar M
```

### `DPTheory.ThresholdsVC1.size_invariant` (`theorem`, L212)

```lean
theorem DPTheory.ThresholdsVC1.size_invariant :
∀ {D i t n : ℕ},
  i < D →
    (8 * D + 2) * t ≤ n + 8 * i * t →
      4 * t ≤ n - 6 * t ∧ (8 * (D - (i + 1)) + 2) * t ≤ n - 6 * t - 2 * t
```

### `DPTheory.ThresholdsVC1.count_change` (`theorem`, L225)

```lean
theorem DPTheory.ThresholdsVC1.count_change :
∀ {n : ℕ} {X : Type} [inst : DecidableEq X] {x y : Fin n → X},
  DPTheory.HammingAdj x y →
    ∀ (p : X → Prop) [inst : DecidablePred p],
      DPTheory.ThresholdsVC1.countRows x p ≤ DPTheory.ThresholdsVC1.countRows y p + 1
```

### `DPTheory.ThresholdsVC1.score_change` (`theorem`, L245)

```lean
theorem DPTheory.ThresholdsVC1.score_change :
∀ {n : ℕ} {X : Type} [inst : LinearOrder X] {x y : Fin n → X},
  DPTheory.HammingAdj x y →
    ∀ (z : X), DPTheory.ThresholdsVC1.score x z ≤ DPTheory.ThresholdsVC1.score y z + 1
```

### `DPTheory.ThresholdsVC1.median_score` (`theorem`, L256)

```lean
theorem DPTheory.ThresholdsVC1.median_score :
∀ {n : ℕ} {X : Type} [inst : LinearOrder X] [inst_1 : Fintype X] [inst_2 : Nonempty X]
  (x : Fin n → X), ↑n / 2 ≤ DPTheory.optScore DPTheory.ThresholdsVC1.score x
```

### `DPTheory.ThresholdsVC1.ip_private` (`theorem`, L287)

```lean
theorem DPTheory.ThresholdsVC1.ip_private :
∀ {n : ℕ} {ε δ : ℝ} {X : Type} [inst : LinearOrder X] [inst_1 : Fintype X] [inst_2 : Nonempty X]
  [inst_3 : MeasurableSpace X] [MeasurableSingletonClass X],
  0 ≤ ε → 0 ≤ δ → DPTheory.ProbApproxDP (DPTheory.ThresholdsVC1.ip ε) DPTheory.HammingAdj ε δ
```

### `DPTheory.ThresholdsVC1.ip_tail` (`theorem`, L295)

```lean
theorem DPTheory.ThresholdsVC1.ip_tail :
∀ {n : ℕ} {ε : ℝ} {X : Type} [inst : LinearOrder X] [inst_1 : Fintype X] [inst_2 : Nonempty X]
  [inst_3 : MeasurableSpace X] [MeasurableSingletonClass X],
  0 ≤ ε →
    ∀ (x : Fin n → X),
      (DPTheory.ThresholdsVC1.ip ε x) {z | ¬DPTheory.ThresholdsVC1.Interior x z} ≤
        ENNReal.ofReal (↑(Fintype.card X) * Real.exp (-(ε * ↑n / 4)))
```

### `DPTheory.ThresholdsVC1.ip_packing` (`theorem`, L316)

```lean
theorem DPTheory.ThresholdsVC1.ip_packing :
∀ {n : ℕ} {ε δ β : ℝ} {X : Type} [inst : LinearOrder X] [inst_1 : Fintype X] [Nonempty X]
  [inst_3 : MeasurableSpace X] [MeasurableSingletonClass X]
  {M : (Fin n → X) → MeasureTheory.Measure X},
  DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
    DPTheory.ThresholdsVC1.IPAcc M β →
      ↑(Fintype.card X) * (1 - β - (∑ j ∈ Finset.range n, Real.exp (↑j * ε)) * δ) ≤
        Real.exp (↑n * ε)
```

### `DPTheory.ThresholdsVC1.learn_private` (`theorem`, L343)

```lean
theorem DPTheory.ThresholdsVC1.learn_private :
∀ {n : ℕ} {ε δ : ℝ} {X H : Type} [inst : Fintype H] [inst_1 : Nonempty H] [inst_2 : DecidableEq X]
  [inst_3 : MeasurableSpace H] [MeasurableSingletonClass H] (f : H → X → Bool),
  0 ≤ ε →
    0 ≤ δ →
      DPTheory.ProbApproxDP (fun s => (DPTheory.ThresholdsVC1.learn f ε s).toMeasure)
        DPTheory.HammingAdj ε δ
```

### `DPTheory.ThresholdsVC1.mass_one` (`theorem`, L356)

```lean
theorem DPTheory.ThresholdsVC1.mass_one :
∀ {X : Type} [inst : Fintype X] (p : PMF X), ∑ x, (p x).toReal = 1
```

### `DPTheory.ThresholdsVC1.iid_mass` (`theorem`, L367)

```lean
theorem DPTheory.ThresholdsVC1.iid_mass :
∀ {n : ℕ} {X : Type} [inst : Fintype X] (p : PMF X), ∑ s, DPTheory.ThresholdsVC1.iid p s = 1
```

### `DPTheory.ThresholdsVC1.realizable_atom` (`theorem`, L382)

```lean
theorem DPTheory.ThresholdsVC1.realizable_atom :
∀ {n : ℕ} {ε : ℝ} {X H : Type} [inst : Fintype H] [inst_1 : Nonempty H] (f : H → X → Bool) (t h : H)
  (s : Fin n → X),
  ((DPTheory.ThresholdsVC1.learn f ε (DPTheory.ThresholdsVC1.labeled f t s)) h).toReal ≤
    ∏ i, if f h (s i) ≠ f t (s i) then Real.exp (-(ε / 2)) else 1
```

### `DPTheory.ThresholdsVC1.mean_atom` (`theorem`, L402)

```lean
theorem DPTheory.ThresholdsVC1.mean_atom :
∀ {n : ℕ} {ε : ℝ} {X H : Type} [inst : Fintype X] [inst_1 : Fintype H] [inst_2 : Nonempty H]
  (f : H → X → Bool) (t h : H) (p : PMF X),
  ∑ s,
      DPTheory.ThresholdsVC1.iid p s *
        ((DPTheory.ThresholdsVC1.learn f ε (DPTheory.ThresholdsVC1.labeled f t s)) h).toReal ≤
    Real.exp (-(↑n * DPTheory.ThresholdsVC1.decay ε * DPTheory.ThresholdsVC1.risk p (f h) (f t)))
```

### `DPTheory.ThresholdsVC1.finite_pac` (`theorem`, L431)

```lean
theorem DPTheory.ThresholdsVC1.finite_pac :
∀ {n : ℕ} {ε β α : ℝ} {X H : Type} [inst : Fintype X] [inst_1 : Fintype H] [inst_2 : Nonempty H]
  (f : H → X → Bool),
  0 ≤ ε →
    ↑(Fintype.card H) * Real.exp (-(↑n * DPTheory.ThresholdsVC1.decay ε * α)) ≤ β →
      DPTheory.ThresholdsVC1.PAC f (DPTheory.ThresholdsVC1.learn f ε) α β
```

### `DPTheory.ThresholdsVC1.threshold_pac` (`theorem`, L449)

```lean
theorem DPTheory.ThresholdsVC1.threshold_pac :
∀ {n N : ℕ} {ε δ β α : ℝ},
  0 ≤ ε →
    0 ≤ δ →
      (↑N + 1) * Real.exp (-(↑n * DPTheory.ThresholdsVC1.decay ε * α)) ≤ β →
        DPTheory.ProbApproxDP
            (fun s => (DPTheory.ThresholdsVC1.learn DPTheory.ThresholdsVC1.threshold ε s).toMeasure)
            DPTheory.HammingAdj ε δ ∧
          DPTheory.ThresholdsVC1.PAC DPTheory.ThresholdsVC1.threshold
            (DPTheory.ThresholdsVC1.learn DPTheory.ThresholdsVC1.threshold ε) α β
```

### `DPTheory.ThresholdsVC1.threshold_vc` (`theorem`, L462)

```lean
theorem DPTheory.ThresholdsVC1.threshold_vc :
∀ {N : ℕ}, DPTheory.ThresholdsVC1.VCOne DPTheory.ThresholdsVC1.threshold
```

### `DPTheory.ThresholdsVC1.bool_other` (`theorem`, L472)

```lean
theorem DPTheory.ThresholdsVC1.bool_other :
∀ (a b c : Bool), a ≠ b → b ≠ c → a = c
```

### `DPTheory.ThresholdsVC1.laminar` (`theorem`, L474)

```lean
theorem DPTheory.ThresholdsVC1.laminar :
∀ {X H : Type} {f : H → X → Bool},
  DPTheory.ThresholdsVC1.VCOne f →
    ∀ (base : H) (x y : X),
      (DPTheory.ThresholdsVC1.supportAt f base x ∩
            DPTheory.ThresholdsVC1.supportAt f base y).Nonempty →
        DPTheory.ThresholdsVC1.supportAt f base x ⊆ DPTheory.ThresholdsVC1.supportAt f base y ∨
          DPTheory.ThresholdsVC1.supportAt f base y ⊆ DPTheory.ThresholdsVC1.supportAt f base x
```

### `DPTheory.ThresholdsVC1.chain_identifies` (`theorem`, L493)

```lean
theorem DPTheory.ThresholdsVC1.chain_identifies :
∀ {X H : Type} {f : H → X → Bool},
  Function.Injective f →
    ∀ (base h g : H),
      (∀ (x : X),
          h ∈ DPTheory.ThresholdsVC1.supportAt f base x ↔
            g ∈ DPTheory.ThresholdsVC1.supportAt f base x) →
        h = g
```

### `DPTheory.ThresholdsVC1.binary_search` (`theorem`, L506)

```lean
theorem DPTheory.ThresholdsVC1.binary_search :
∀ {X H : Type} (f : H → X → Bool) (d : ℕ) (C : Set H) (g : ℕ → H),
  (∀ j < 2 ^ d, g j ∈ C) →
    (∀ (i : ℕ), 0 < i → i < 2 ^ d → ∃ x, ∀ j < 2 ^ d, f (g j) x = decide (i ≤ j)) →
      DPTheory.ThresholdsVC1.ShattersTree f d C
```

### `DPTheory.ThresholdsVC1.pac_packing` (`theorem`, L573)

```lean
theorem DPTheory.ThresholdsVC1.pac_packing :
∀ {n : ℕ} {ε δ β α : ℝ} {X H : Type} [inst : Fintype X] [inst_1 : Fintype H] [Nonempty X]
  [inst_3 : DecidableEq X] [inst_4 : MeasurableSpace H] [MeasurableSingletonClass H]
  {f : H → X → Bool} {A : (Fin n → X × Bool) → PMF H},
  DPTheory.ProbApproxDP (fun s => (A s).toMeasure) DPTheory.HammingAdj ε δ →
    DPTheory.ThresholdsVC1.PAC f A α β →
      (∀ (t : H), ∃ p, ∀ (h : H), h ≠ t → α < DPTheory.ThresholdsVC1.risk p (f h) (f t)) →
        ↑(Fintype.card H) * (1 - β - (∑ j ∈ Finset.range n, Real.exp (↑j * ε)) * δ) ≤
          Real.exp (↑n * ε)
```

### `DPTheory.ThresholdsVC1.two_points` (`theorem`, L592)

```lean
theorem DPTheory.ThresholdsVC1.two_points :
∀ {X : Type} [inst : Fintype X] [DecidableEq X] (x y : X),
  ∃ p, ∀ (g t : X → Bool), g x ≠ t x ∨ g y ≠ t y → 1 / 2 ≤ DPTheory.ThresholdsVC1.risk p g t
```

### `DPTheory.ThresholdsVC1.threshold_packing` (`theorem`, L611)

```lean
theorem DPTheory.ThresholdsVC1.threshold_packing :
∀ {n N : ℕ} {ε δ β α : ℝ} [NeZero N] {A : (Fin n → Fin N × Bool) → PMF (Fin (N + 1))},
  DPTheory.ProbApproxDP (fun s => (A s).toMeasure) DPTheory.HammingAdj ε δ →
    DPTheory.ThresholdsVC1.PAC DPTheory.ThresholdsVC1.threshold A α β →
      α < 1 / 2 →
        (↑N + 1) * (1 - β - (∑ j ∈ Finset.range n, Real.exp (↑j * ε)) * δ) ≤ Real.exp (↑n * ε)
```

### `DPTheory.ThresholdsVC1.paired_mass` (`theorem`, L648)

```lean
theorem DPTheory.ThresholdsVC1.paired_mass :
∀ {Y : Type} [inst : Fintype Y] (q : PMF Y) (P : Y → Prop) [inst_1 : DecidablePred P]
  (e : Equiv.Perm Y) (c : ℝ),
  0 ≤ c →
    (∀ (y : Y), P (e y) ↔ ¬P y) →
      (∀ (y : Y), P y → (q (e y)).toReal = c * (q y).toReal) →
        DPTheory.ThresholdsVC1.eventMass q P = 1 / (1 + c)
```

### `DPTheory.ThresholdsVC1.randomBits_private` (`theorem`, L669)

```lean
theorem DPTheory.ThresholdsVC1.randomBits_private :
∀ {n : ℕ} {X : Type} [inst : Fintype X] [inst_1 : DecidableEq X]
  [inst_2 : MeasurableSpace (X → Bool)] [MeasurableSingletonClass (X → Bool)],
  DPTheory.ProbApproxDP (fun x => (DPTheory.ThresholdsVC1.randomBits X).toMeasure)
    DPTheory.HammingAdj 0 0
```

### `DPTheory.ThresholdsVC1.randomBits_separation` (`theorem`, L675)

```lean
theorem DPTheory.ThresholdsVC1.randomBits_separation :
∀ {X : Type} [inst : Fintype X] [inst_1 : DecidableEq X] {x y : X},
  x ≠ y →
    (DPTheory.ThresholdsVC1.eventMass (DPTheory.ThresholdsVC1.randomBits X) fun g => g x ≠ g y) =
      1 / 2
```

### `DPTheory.ThresholdsVC1.pointwise_private` (`theorem`, L685)

```lean
theorem DPTheory.ThresholdsVC1.pointwise_private :
∀ {n : ℕ} {ε : ℝ} {X : Type} [inst : Fintype X] [inst_1 : DecidableEq X]
  [inst_2 : MeasurableSpace (X → Bool)] [MeasurableSingletonClass (X → Bool)],
  0 ≤ ε →
    DPTheory.ProbApproxDP (fun s => (DPTheory.ThresholdsVC1.learn id ε s).toMeasure)
      DPTheory.HammingAdj ε 0
```

### `DPTheory.ThresholdsVC1.pointwise_error` (`theorem`, L691)

```lean
theorem DPTheory.ThresholdsVC1.pointwise_error :
∀ {n : ℕ} {ε : ℝ} {X : Type} [inst : Fintype X] [inst_1 : DecidableEq X] (s : Fin n → X × Bool)
  (x : X) (b : Bool),
  (∀ (i : Fin n), (s i).1 = x → (s i).2 = b) →
    (DPTheory.ThresholdsVC1.eventMass (DPTheory.ThresholdsVC1.learn id ε s) fun g => g x ≠ b) =
      1 / (1 + Real.exp (ε / 2 * ↑(DPTheory.ThresholdsVC1.countRows s fun x_1 => x_1.1 = x)))
```

### `DPTheory.ThresholdsVC1.ip_upper` (`theorem`, L718)

```lean
theorem DPTheory.ThresholdsVC1.ip_upper :
∀ {n : ℕ} {ε δ β : ℝ} {X : Type} [inst : LinearOrder X] [inst_1 : Fintype X] [inst_2 : Nonempty X]
  [inst_3 : MeasurableSpace X] [MeasurableSingletonClass X],
  0 ≤ ε →
    0 ≤ δ →
      ↑(Fintype.card X) * Real.exp (-(ε * ↑n / 4)) ≤ β →
        DPTheory.ProbApproxDP (DPTheory.ThresholdsVC1.ip ε) DPTheory.HammingAdj ε δ ∧
          DPTheory.ThresholdsVC1.IPAcc (DPTheory.ThresholdsVC1.ip ε) β
```

### `DPTheory.ThresholdsVC1.exp_four` (`theorem`, L778)

```lean
theorem DPTheory.ThresholdsVC1.exp_four :
4 * Real.exp (-4) ≤ 1 / 4
```

### `DPTheory.ThresholdsVC1.pac_numerics` (`theorem`, L792)

```lean
theorem DPTheory.ThresholdsVC1.pac_numerics :
(3 + 1) * Real.exp (-(↑48 * DPTheory.ThresholdsVC1.decay 1 * (1 / 4))) ≤ 1 / 4
```

### `DPTheory.ThresholdsVC1.append_cast` (`theorem`, L842)

```lean
theorem DPTheory.ThresholdsVC1.append_cast :
∀ {X : Type} {j : ℕ} (a : Fin j → X) (x : X) (i : Fin j),
  DPTheory.ThresholdsVC1.appendPoint a x i.castSucc = a i
```

### `DPTheory.ThresholdsVC1.append_last` (`theorem`, L846)

```lean
theorem DPTheory.ThresholdsVC1.append_last :
∀ {X : Type} {j : ℕ} (a : Fin j → X) (x : X),
  DPTheory.ThresholdsVC1.appendPoint a x (Fin.last j) = x
```

### `DPTheory.ThresholdsVC1.reservoir` (`theorem`, L849)

```lean
theorem DPTheory.ThresholdsVC1.reservoir :
∀ {X C : Type} [inst : LinearOrder X] [inst_1 : Fintype C] [Nonempty C] {j r : ℕ}
  [inst_3 : Fintype X],
  0 < j →
    ∀ (f : (Fin (j + 1) → X) → C),
      (r + 1) * (Fintype.card C ^ r ^ j) ^ r ≤ Fintype.card X →
        ∀ t ≤ r,
          ∃ a P,
            StrictMono a ∧
              (r - t + 1) * (Fintype.card C ^ r ^ j) ^ (r - t) ≤ P.card ∧
                (∀ (i : Fin t), ∀ z ∈ P, a i < z) ∧
                  (∀ (u : Fin j → Fin t),
                      ∀ z ∈ P,
                        ∀ w ∈ P,
                          f (DPTheory.ThresholdsVC1.appendPoint (a ∘ u) z) =
                            f (DPTheory.ThresholdsVC1.appendPoint (a ∘ u) w)) ∧
                    ∀ (u : Fin j → Fin t) (k : Fin t),
                      (∀ (i : Fin j), u i < k) →
                        ∀ z ∈ P,
                          f (DPTheory.ThresholdsVC1.appendPoint (a ∘ u) (a k)) =
                            f (DPTheory.ThresholdsVC1.appendPoint (a ∘ u) z)
```

### `DPTheory.ThresholdsVC1.finite_ramsey` (`theorem`, L915)

```lean
theorem DPTheory.ThresholdsVC1.finite_ramsey :
∀ {X C : Type} [inst : LinearOrder X] [inst_1 : Fintype C] [Nonempty C] {j s : ℕ}
  [inst_3 : Fintype X] (f : (Fin j → X) → C),
  DPTheory.ThresholdsVC1.ramsey s (Fintype.card C) j ≤ Fintype.card X →
    ∃ a c, StrictMono a ∧ ∀ (u : Fin j → Fin s), StrictMono u → f (a ∘ u) = c
```

### `DPTheory.ThresholdsVC1.gaps_cover` (`theorem`, L968)

```lean
theorem DPTheory.ThresholdsVC1.gaps_cover :
∀ {n N m : ℕ} [NeZero m] (x : Fin (m + 1) → Fin N),
  StrictMono x →
    ∀ (w : Fin n → Fin (m + 1)),
      {z | DPTheory.ThresholdsVC1.Interior (x ∘ w) z} ⊆ ⋃ i, DPTheory.ThresholdsVC1.gap x i
```

### `DPTheory.ThresholdsVC1.heavy_gap` (`theorem`, L985)

```lean
theorem DPTheory.ThresholdsVC1.heavy_gap :
∀ {n N m : ℕ} [NeZero m] {M : (Fin n → Fin N) → MeasureTheory.Measure (Fin N)},
  DPTheory.ThresholdsVC1.IPAcc M (1 / 4) →
    ∀ (x : Fin (m + 1) → Fin N),
      StrictMono x →
        ∀ (w : Fin n → Fin (m + 1)),
          ∃ i, ENNReal.ofReal (3 / (4 * ↑m)) ≤ (M (x ∘ w)) (DPTheory.ThresholdsVC1.gap x i)
```

### `DPTheory.ThresholdsVC1.slide_mono` (`theorem`, L1007)

```lean
theorem DPTheory.ThresholdsVC1.slide_mono :
∀ {m K : ℕ} (i : Fin m) (k : Fin K), StrictMono (DPTheory.ThresholdsVC1.slide i k)
```

### `DPTheory.ThresholdsVC1.gaps_disjoint` (`theorem`, L1013)

```lean
theorem DPTheory.ThresholdsVC1.gaps_disjoint :
∀ {N m K : ℕ} (a : Fin (m + 1 + 2 * K) → Fin N),
  StrictMono a →
    ∀ (i : Fin m),
      Pairwise fun k l =>
        Disjoint (DPTheory.ThresholdsVC1.gap (a ∘ DPTheory.ThresholdsVC1.slide i k) i)
          (DPTheory.ThresholdsVC1.gap (a ∘ DPTheory.ThresholdsVC1.slide i l) i)
```

### `DPTheory.ThresholdsVC1.block_word` (`theorem`, L1025)

```lean
theorem DPTheory.ThresholdsVC1.block_word :
∀ {n m u : ℕ}, n ≤ (m + 1) * u → ∃ w, ∀ (j : Fin (m + 1)), {b | w b = j}.card ≤ u
```

### `DPTheory.ThresholdsVC1.erasure_packing` (`theorem`, L1039)

```lean
theorem DPTheory.ThresholdsVC1.erasure_packing :
∀ {n N : ℕ} {ε δ : ℝ} {m K u : ℕ} [NeZero m] [NeZero K]
  {M : (Fin n → Fin N) → MeasureTheory.Measure (Fin N)},
  DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
    DPTheory.ThresholdsVC1.IPAcc M (1 / 4) →
      n ≤ (m + 1) * u →
        DPTheory.ThresholdsVC1.ramsey (m + 1 + 2 * K) m (m + 1) ≤ N →
          ↑K * (3 / (4 * ↑m) - (∑ j ∈ Finset.range (2 * u), Real.exp (↑j * ε)) * δ) ≤
            Real.exp (↑(2 * u) * ε)
```

### `DPTheory.ThresholdsVC1.square_le_pow` (`theorem`, L1082)

```lean
theorem DPTheory.ThresholdsVC1.square_le_pow :
∀ (a : ℕ), 4 ≤ a → a * a ≤ 2 ^ a
```

### `DPTheory.ThresholdsVC1.tower_mul` (`theorem`, L1087)

```lean
theorem DPTheory.ThresholdsVC1.tower_mul :
∀ {d a b : ℕ},
  2 ≤ d →
    a ≤ DPTheory.ThresholdsVC1.tower d →
      b ≤ DPTheory.ThresholdsVC1.tower d → a * b ≤ DPTheory.ThresholdsVC1.tower (d + 1)
```

### `DPTheory.ThresholdsVC1.tower_pow` (`theorem`, L1091)

```lean
theorem DPTheory.ThresholdsVC1.tower_pow :
∀ {d a b : ℕ},
  2 ≤ d →
    a ≤ DPTheory.ThresholdsVC1.tower d →
      b ≤ DPTheory.ThresholdsVC1.tower d → a ^ b ≤ DPTheory.ThresholdsVC1.tower (d + 2)
```

### `DPTheory.ThresholdsVC1.ramsey_tower` (`theorem`, L1099)

```lean
theorem DPTheory.ThresholdsVC1.ramsey_tower :
∀ {s c j d : ℕ},
  2 ≤ d →
    s ≤ DPTheory.ThresholdsVC1.tower d →
      c ≤ DPTheory.ThresholdsVC1.tower d →
        j ≤ DPTheory.ThresholdsVC1.tower d →
          DPTheory.ThresholdsVC1.ramsey s c j ≤ DPTheory.ThresholdsVC1.tower (d + 6 * j)
```

### `DPTheory.ThresholdsVC1.ramsey_fits` (`theorem`, L1121)

```lean
theorem DPTheory.ThresholdsVC1.ramsey_fits :
∀ {N m u : ℕ},
  2 ≤ m →
    u ≤ m →
      16 * m ≤ DPTheory.ThresholdsVC1.logStar N →
        DPTheory.ThresholdsVC1.ramsey (m + 1 + 2 * (2 * m * 9 ^ u + 1)) m (m + 1) ≤ N
```

### `DPTheory.ThresholdsVC1.group_cost` (`theorem`, L1145)

```lean
theorem DPTheory.ThresholdsVC1.group_cost :
∀ (u : ℕ), Real.exp (↑(2 * u) * 1) ≤ 9 ^ u ∧ ∑ j ∈ Finset.range (2 * u), Real.exp (↑j * 1) ≤ 9 ^ u
```

### `DPTheory.ThresholdsVC1.block_lower` (`theorem`, L1158)

```lean
theorem DPTheory.ThresholdsVC1.block_lower :
∀ {n N : ℕ} {ε δ : ℝ} {m u : ℕ} {M : (Fin n → Fin N) → MeasureTheory.Measure (Fin N)},
  DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
    DPTheory.ThresholdsVC1.IPAcc M (1 / 4) →
      ε ≤ 1 →
        2 ≤ m →
          u ≤ m →
            16 * m ≤ DPTheory.ThresholdsVC1.logStar N → 9 ^ u * δ ≤ 1 / (4 * ↑m) → (m + 1) * u < n
```

### `DPTheory.ThresholdsVC1.ip_linear` (`theorem`, L1181)

```lean
theorem DPTheory.ThresholdsVC1.ip_linear :
∀ {n N : ℕ} {ε δ : ℝ} {M : (Fin n → Fin N) → MeasureTheory.Measure (Fin N)},
  DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
    DPTheory.ThresholdsVC1.IPAcc M (1 / 4) →
      ε ≤ 1 →
        0 < n →
          32 ≤ DPTheory.ThresholdsVC1.logStar N →
            δ ≤ 1 / (100 * ↑n) → DPTheory.ThresholdsVC1.logStar N / 16 ≤ n
```

### `DPTheory.ThresholdsVC1.ip_log_lower` (`theorem`, L1212)

```lean
theorem DPTheory.ThresholdsVC1.ip_log_lower :
∀ {n N : ℕ} {ε δ : ℝ} {M : (Fin n → Fin N) → MeasureTheory.Measure (Fin N)},
  DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
    DPTheory.ThresholdsVC1.IPAcc M (1 / 4) →
      ε ≤ 1 →
        0 < n →
          32 ≤ DPTheory.ThresholdsVC1.logStar N →
            δ ≤ 1 / (100 * ↑n ^ 2) →
              (DPTheory.ThresholdsVC1.logStar N / 16 + 1) *
                  Nat.log 9 (DPTheory.ThresholdsVC1.logStar N / 16) <
                n
```

### `DPTheory.ThresholdsVC1.ip_power_lower` (`theorem`, L1232)

```lean
theorem DPTheory.ThresholdsVC1.ip_power_lower :
∀ {n N : ℕ} {ε δ : ℝ} {M : (Fin n → Fin N) → MeasureTheory.Measure (Fin N)} {γ : ℝ},
  DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
    DPTheory.ThresholdsVC1.IPAcc M (1 / 4) →
      ε ≤ 1 →
        0 < n →
          32 ≤ DPTheory.ThresholdsVC1.logStar N →
            0 < γ →
              δ ≤ 1 / (100 * ↑n ^ (1 + γ)) →
                have m := DPTheory.ThresholdsVC1.logStar N / 16;
                (m + 1) * ⌊Real.log ↑m * min γ 1 / Real.log 9⌋₊ < n
```

### `DPTheory.ThresholdsVC1.map_average` (`theorem`, L1290)

```lean
theorem DPTheory.ThresholdsVC1.map_average :
∀ {X Y : Type} [inst : Fintype X] [inst_1 : Fintype Y] (p : PMF X) (x : X → Y) (g : Y → ℝ),
  ∑ y, ((PMF.map x p) y).toReal * g y = ∑ i, (p i).toReal * g (x i)
```

### `DPTheory.ThresholdsVC1.iid_map` (`theorem`, L1306)

```lean
theorem DPTheory.ThresholdsVC1.iid_map :
∀ {n : ℕ} {X Y : Type} [inst : Fintype X] [inst_1 : Fintype Y] (p : PMF X) (x : X → Y)
  (g : (Fin n → Y) → ℝ),
  ∑ s, DPTheory.ThresholdsVC1.iid (PMF.map x p) s * g s =
    ∑ w, DPTheory.ThresholdsVC1.iid p w * g (x ∘ w)
```

### `DPTheory.ThresholdsVC1.flat_mass` (`theorem`, L1337)

```lean
theorem DPTheory.ThresholdsVC1.flat_mass :
∀ {X : Type} [inst : Fintype X] [inst_1 : Nonempty X] (x : X),
  ((DPTheory.ThresholdsVC1.flat X) x).toReal = 1 / ↑(Fintype.card X)
```

### `DPTheory.ThresholdsVC1.risk_map` (`theorem`, L1342)

```lean
theorem DPTheory.ThresholdsVC1.risk_map :
∀ {X Y : Type} [inst : Fintype X] [inst_1 : Fintype Y] (p : PMF X) (x : X → Y) (g t : Y → Bool),
  DPTheory.ThresholdsVC1.risk (PMF.map x p) g t = DPTheory.ThresholdsVC1.risk p (g ∘ x) (t ∘ x)
```

### `DPTheory.ThresholdsVC1.middle_labels` (`theorem`, L1355)

```lean
theorem DPTheory.ThresholdsVC1.middle_labels :
∀ {N m : ℕ} (x : Fin (m + 1) → Fin N),
  StrictMono x →
    ∀ (j : Fin (m + 1)),
      DPTheory.ThresholdsVC1.threshold (DPTheory.ThresholdsVC1.middle x) (x j) = decide (↑j ≤ m / 2)
```

### `DPTheory.ThresholdsVC1.outside_risk` (`theorem`, L1363)

```lean
theorem DPTheory.ThresholdsVC1.outside_risk :
∀ {N m : ℕ},
  4 ≤ m →
    ∀ (x : Fin (m + 1) → Fin N),
      StrictMono x →
        ∀ (a : Fin (N + 1)),
          ((∀ (j : Fin (m + 1)), ↑a ≤ ↑(x j)) ∨ ∀ (j : Fin (m + 1)), ↑(x j) < ↑a) →
            1 / 4 <
              DPTheory.ThresholdsVC1.risk (PMF.map x (DPTheory.ThresholdsVC1.flat (Fin (m + 1))))
                (DPTheory.ThresholdsVC1.threshold a)
                (DPTheory.ThresholdsVC1.threshold (DPTheory.ThresholdsVC1.middle x))
```

### `DPTheory.ThresholdsVC1.law_pac` (`theorem`, L1415)

```lean
theorem DPTheory.ThresholdsVC1.law_pac :
∀ {n N m : ℕ} (A : DPTheory.ThresholdsVC1.Learner n N),
  DPTheory.ThresholdsVC1.PAC DPTheory.ThresholdsVC1.threshold A (1 / 4) (1 / 4) →
    ∀ (x : Fin (m + 1) → Fin N),
      StrictMono x →
        (∑ a,
            if
                1 / 4 <
                  DPTheory.ThresholdsVC1.risk
                    (PMF.map x (DPTheory.ThresholdsVC1.flat (Fin (m + 1))))
                    (DPTheory.ThresholdsVC1.threshold a)
                    (DPTheory.ThresholdsVC1.threshold (DPTheory.ThresholdsVC1.middle x)) then
              DPTheory.ThresholdsVC1.law A x a
            else 0) ≤
          1 / 4
```

### `DPTheory.ThresholdsVC1.lift_mono` (`theorem`, L1432)

```lean
theorem DPTheory.ThresholdsVC1.lift_mono :
∀ {N m : ℕ} {x : Fin (m + 1) → Fin N},
  StrictMono x → StrictMono (DPTheory.ThresholdsVC1.liftPoints x)
```

### `DPTheory.ThresholdsVC1.pac_gap` (`theorem`, L1435)

```lean
theorem DPTheory.ThresholdsVC1.pac_gap :
∀ {n N m : ℕ},
  4 ≤ m →
    ∀ (A : DPTheory.ThresholdsVC1.Learner n N),
      DPTheory.ThresholdsVC1.PAC DPTheory.ThresholdsVC1.threshold A (1 / 4) (1 / 4) →
        ∀ (x : Fin (m + 1) → Fin N),
          StrictMono x → ∃ i, 3 / (4 * ↑m) ≤ DPTheory.ThresholdsVC1.gapProb A x i
```

### `DPTheory.ThresholdsVC1.moment` (`theorem`, L1500)

```lean
theorem DPTheory.ThresholdsVC1.moment :
∀ {n m u : ℕ} (i : Fin m),
  n ≤ (m + 1) * u →
    ∑ w,
        DPTheory.ThresholdsVC1.iid (DPTheory.ThresholdsVC1.flat (Fin (m + 1))) w *
          Real.exp ↑(DPTheory.ThresholdsVC1.hits i w) ≤
      60 ^ u
```

### `DPTheory.ThresholdsVC1.sum_group` (`theorem`, L1539)

```lean
theorem DPTheory.ThresholdsVC1.sum_group :
∀ {n N : ℕ} {δ : ℝ} {K : ℕ} {Y : Type} [inst : MeasurableSpace Y] [MeasurableSingletonClass Y]
  [Fintype Y] {A : (Fin n → Fin N × Bool) → PMF Y},
  DPTheory.ProbApproxDP (fun s => (A s).toMeasure) DPTheory.HammingAdj 1 δ →
    ∀ (D : Fin K → Fin n → Fin N × Bool) (B : Fin n → Fin N × Bool) (d : ℕ),
      (∀ (i : Fin K), DPTheory.HammingDist (D i) B ≤ d) →
        ∀ (E : Fin K → Set Y),
          (Pairwise fun i j => Disjoint (E i) (E j)) →
            ∑ i, ((A (D i)).toMeasure (E i)).toReal ≤ Real.exp ↑d * (1 + ↑K * δ)
```

### `DPTheory.ThresholdsVC1.threshold_erasure` (`theorem`, L1573)

```lean
theorem DPTheory.ThresholdsVC1.threshold_erasure :
∀ {n N : ℕ} {δ : ℝ} {m K u : ℕ} [NeZero K],
  4 ≤ m →
    ∀ {A : DPTheory.ThresholdsVC1.Learner n N},
      DPTheory.ProbApproxDP (fun s => (A s).toMeasure) DPTheory.HammingAdj 1 δ →
        DPTheory.ThresholdsVC1.PAC DPTheory.ThresholdsVC1.threshold A (1 / 4) (1 / 4) →
          n ≤ (m + 1) * u →
            DPTheory.ThresholdsVC1.ramsey (m + 1 + 2 * K) m (m + 1) ≤ N →
              ↑K * (3 / (4 * ↑m)) ≤ 60 ^ u * (1 + ↑K * δ)
```

### `DPTheory.ThresholdsVC1.threshold_block_lower` (`theorem`, L1624)

```lean
theorem DPTheory.ThresholdsVC1.threshold_block_lower :
∀ {n N : ℕ} {ε δ : ℝ} {m u : ℕ} {A : DPTheory.ThresholdsVC1.Learner n N},
  DPTheory.ProbApproxDP (fun s => (A s).toMeasure) DPTheory.HammingAdj ε δ →
    DPTheory.ThresholdsVC1.PAC DPTheory.ThresholdsVC1.threshold A (1 / 4) (1 / 4) →
      ε ≤ 1 →
        4 ≤ m →
          2 * u + 1 ≤ m →
            16 * m ≤ DPTheory.ThresholdsVC1.logStar N → 60 ^ u * δ ≤ 3 / (5 * ↑m) → (m + 1) * u < n
```

### `DPTheory.ThresholdsVC1.threshold_linear` (`theorem`, L1651)

```lean
theorem DPTheory.ThresholdsVC1.threshold_linear :
∀ {n N : ℕ} {ε δ : ℝ} {A : DPTheory.ThresholdsVC1.Learner n N},
  DPTheory.ProbApproxDP (fun s => (A s).toMeasure) DPTheory.HammingAdj ε δ →
    DPTheory.ThresholdsVC1.PAC DPTheory.ThresholdsVC1.threshold A (1 / 4) (1 / 4) →
      ε ≤ 1 →
        0 < n →
          64 ≤ DPTheory.ThresholdsVC1.logStar N →
            δ ≤ 1 / (100 * ↑n) → DPTheory.ThresholdsVC1.logStar N / 16 ≤ n
```

### `DPTheory.ThresholdsVC1.threshold_power_lower` (`theorem`, L1692)

```lean
theorem DPTheory.ThresholdsVC1.threshold_power_lower :
∀ {n N : ℕ} {ε δ : ℝ} {A : DPTheory.ThresholdsVC1.Learner n N} {γ : ℝ},
  DPTheory.ProbApproxDP (fun s => (A s).toMeasure) DPTheory.HammingAdj ε δ →
    DPTheory.ThresholdsVC1.PAC DPTheory.ThresholdsVC1.threshold A (1 / 4) (1 / 4) →
      ε ≤ 1 →
        0 < n →
          64 ≤ DPTheory.ThresholdsVC1.logStar N →
            0 < γ →
              δ ≤ 1 / (100 * ↑n ^ (1 + γ)) →
                have m := DPTheory.ThresholdsVC1.logStar N / 16;
                (m + 1) * ⌊Real.log ↑m * min γ 1 / Real.log 81⌋₊ < n
```

### `DPTheory.ThresholdsVC1.tree_card` (`theorem`, L1741)

```lean
theorem DPTheory.ThresholdsVC1.tree_card :
∀ {H X : Type} [Fintype H] (f : H → X → Bool) (d : ℕ) (C : Set H),
  DPTheory.ThresholdsVC1.ShattersTree f d C → 2 ^ d ≤ C.ncard
```

### `DPTheory.ThresholdsVC1.threshold_Ldim` (`theorem`, L1762)

```lean
theorem DPTheory.ThresholdsVC1.threshold_Ldim :
∀ (N : ℕ), DPTheory.ThresholdsVC1.LdimLE DPTheory.ThresholdsVC1.threshold (Nat.log 2 (N + 1))
```

### `DPTheory.ThresholdsVC1.vc_one_lower` (`theorem`, L1768)

```lean
theorem DPTheory.ThresholdsVC1.vc_one_lower :
∀ {n : ℕ} {ε δ : ℝ} (L : ℕ),
  64 ≤ DPTheory.ThresholdsVC1.logStar L →
    0 < n →
      ε ≤ 1 →
        ∀ {γ : ℝ},
          0 < γ →
            δ ≤ 1 / (100 * ↑n ^ (1 + γ)) →
              ∃ f,
                DPTheory.ThresholdsVC1.VCOne f ∧
                  DPTheory.ThresholdsVC1.LdimLE f L ∧
                    ∀ (A : DPTheory.ThresholdsVC1.Learner n L),
                      DPTheory.ProbApproxDP (fun s => (A s).toMeasure) DPTheory.HammingAdj ε δ →
                        DPTheory.ThresholdsVC1.PAC f A (1 / 4) (1 / 4) →
                          have m := DPTheory.ThresholdsVC1.logStar L / 16;
                          (m + 1) * ⌊Real.log ↑m * min γ 1 / Real.log 81⌋₊ < n
```

### `DPTheory.ThresholdsVC1.good_cut` (`theorem`, L1828)

```lean
theorem DPTheory.ThresholdsVC1.good_cut :
∀ {N m : ℕ},
  4 ≤ m →
    ∀ (x : Fin (m + 1) → Fin N),
      StrictMono x →
        ∀ (g : Fin N → Bool),
          ¬1 / 4 <
                DPTheory.ThresholdsVC1.risk (PMF.map x (DPTheory.ThresholdsVC1.flat (Fin (m + 1))))
                  g (DPTheory.ThresholdsVC1.threshold (DPTheory.ThresholdsVC1.middle x)) →
            ∃ i, g ∈ DPTheory.ThresholdsVC1.cutEvent x i
```

### `DPTheory.ThresholdsVC1.improper_law_pac` (`theorem`, L1855)

```lean
theorem DPTheory.ThresholdsVC1.improper_law_pac :
∀ {n N m : ℕ} (A : DPTheory.ThresholdsVC1.Improper n N),
  DPTheory.ThresholdsVC1.AgreesPAC A →
    ∀ (x : Fin (m + 1) → Fin N),
      StrictMono x →
        (∑ a,
            if
                1 / 4 <
                  DPTheory.ThresholdsVC1.risk
                    (PMF.map x (DPTheory.ThresholdsVC1.flat (Fin (m + 1)))) a
                    (DPTheory.ThresholdsVC1.threshold (DPTheory.ThresholdsVC1.middle x)) then
              DPTheory.ThresholdsVC1.law A x a
            else 0) ≤
          1 / 4
```

### `DPTheory.ThresholdsVC1.pac_cut` (`theorem`, L1872)

```lean
theorem DPTheory.ThresholdsVC1.pac_cut :
∀ {n N m : ℕ},
  4 ≤ m →
    ∀ (A : DPTheory.ThresholdsVC1.Improper n N),
      DPTheory.ThresholdsVC1.AgreesPAC A →
        ∀ (x : Fin (m + 1) → Fin N),
          StrictMono x → ∃ i, 3 / (4 * ↑m) ≤ DPTheory.ThresholdsVC1.cutProb A x i
```

### `DPTheory.ThresholdsVC1.slots_mono` (`theorem`, L1969)

```lean
theorem DPTheory.ThresholdsVC1.slots_mono :
∀ {m K : ℕ} (i : Fin m) {a b : Fin K}, a < b → StrictMono (DPTheory.ThresholdsVC1.twoSlots i a b)
```

### `DPTheory.ThresholdsVC1.single_database` (`theorem`, L1974)

```lean
theorem DPTheory.ThresholdsVC1.single_database :
∀ {n N : ℕ} {ε δ : ℝ} {m K u : ℕ} {η : ℝ} [NeZero N],
  4 ≤ m →
    2 ≤ K →
      ∀ {A : DPTheory.ThresholdsVC1.Improper n N},
        DPTheory.ProbApproxDP (fun s => (A s).toMeasure) DPTheory.HammingAdj ε δ →
          ε ≤ 1 →
            DPTheory.ThresholdsVC1.AgreesPAC A →
              n ≤ (m + 1) * u →
                0 ≤ η →
                  60 ^ u * (η + δ) < 3 / (4 * ↑m) →
                    DPTheory.ThresholdsVC1.ramsey (m + 1 + K) (m * (m + 1) ^ n) (m + 1) ≤ N →
                      ∃ S t W,
                        (∀ (j : Fin n), DPTheory.ThresholdsVC1.threshold t (S j).1 = (S j).2) ∧
                          StrictMono W ∧
                            ∀ (a b : Fin K),
                              a < b →
                                η ≤
                                  ((A S).toMeasure (DPTheory.ThresholdsVC1.diff (W a) (W b))).toReal
```

### `DPTheory.ThresholdsVC1.dual_dimension` (`theorem`, L2039)

```lean
theorem DPTheory.ThresholdsVC1.dual_dimension :
∀ {N s v K : ℕ} (F : Finset (Fin N → Bool)),
  DPTheory.ThresholdsVC1.VCAtMost F v →
    ∀ (r : Fin s → Fin N → Bool) (W : Fin K → Fin N) (S : Finset (Fin s)),
      (Finset.image (DPTheory.ThresholdsVC1.column F r ∘ W) Finset.univ).Shatters S →
        S.card < 2 ^ (v + 1)
```

### `DPTheory.ThresholdsVC1.padded_subsets` (`theorem`, L2075)

```lean
theorem DPTheory.ThresholdsVC1.padded_subsets :
∀ {s d : ℕ} (C : Finset (Finset (Fin s))), (∀ S ∈ C, S.card ≤ d) → C.card ≤ (s + 1) ^ d
```

### `DPTheory.ThresholdsVC1.column_bound` (`theorem`, L2100)

```lean
theorem DPTheory.ThresholdsVC1.column_bound :
∀ {N s v K : ℕ} (F : Finset (Fin N → Bool)),
  DPTheory.ThresholdsVC1.VCAtMost F v →
    ∀ (r : Fin s → Fin N → Bool) (W : Fin K → Fin N),
      Function.Injective (DPTheory.ThresholdsVC1.column F r ∘ W) → K ≤ (s + 1) ^ 2 ^ (v + 1)
```

### `DPTheory.ThresholdsVC1.iid_event` (`theorem`, L2111)

```lean
theorem DPTheory.ThresholdsVC1.iid_event :
∀ {s : ℕ} {Y : Type} [inst : Fintype Y] [inst_1 : MeasurableSpace Y] [MeasurableSingletonClass Y]
  (q : PMF Y) (E : Set Y) [inst_3 : DecidablePred fun x => x ∈ E],
  (∑ r, if ∀ (j : Fin s), r j ∈ E then DPTheory.ThresholdsVC1.iid q r else 0) =
    q.toMeasure.real E ^ s
```

### `DPTheory.ThresholdsVC1.separating_rows` (`theorem`, L2126)

```lean
theorem DPTheory.ThresholdsVC1.separating_rows :
∀ {N s K : ℕ} {η : ℝ} (q : PMF (Fin N → Bool)) (W : Fin K → Fin N),
  (∀ (a b : Fin K), a < b → η ≤ q.toMeasure.real (DPTheory.ThresholdsVC1.diff (W a) (W b))) →
    ∀ (F : Finset (Fin N → Bool)),
      1 - η / 2 ≤ q.toMeasure.real ↑F →
        ↑K ^ 2 * Real.exp (-(↑s * η / 2)) < 1 →
          ∃ r, Function.Injective (DPTheory.ThresholdsVC1.column F r ∘ W)
```

### `DPTheory.ThresholdsVC1.vc_obstruction` (`theorem`, L2182)

```lean
theorem DPTheory.ThresholdsVC1.vc_obstruction :
∀ {n N : ℕ} {ε δ : ℝ} {s v K : ℕ} {η : ℝ} {m u : ℕ} [NeZero N],
  4 ≤ m →
    2 ≤ K →
      ∀ {A : DPTheory.ThresholdsVC1.Improper n N},
        DPTheory.ProbApproxDP (fun s => (A s).toMeasure) DPTheory.HammingAdj ε δ →
          ε ≤ 1 →
            DPTheory.ThresholdsVC1.AgreesPAC A →
              n ≤ (m + 1) * u →
                0 ≤ η →
                  60 ^ u * (η + δ) < 3 / (4 * ↑m) →
                    DPTheory.ThresholdsVC1.ramsey (m + 1 + K) (m * (m + 1) ^ n) (m + 1) ≤ N →
                      ↑K ^ 2 * Real.exp (-(↑s * η / 2)) < 1 →
                        (s + 1) ^ 2 ^ (v + 1) < K →
                          ∃ S t,
                            (∀ (j : Fin n), DPTheory.ThresholdsVC1.threshold t (S j).1 = (S j).2) ∧
                              ∀ (F : Finset (Fin N → Bool)),
                                DPTheory.ThresholdsVC1.VCAtMost F v →
                                  (A S).toMeasure.real ↑F < 1 - η / 2
```

### `DPTheory.ThresholdsVC1.tower_add` (`theorem`, L2201)

```lean
theorem DPTheory.ThresholdsVC1.tower_add :
∀ {d a b : ℕ},
  2 ≤ d →
    a ≤ DPTheory.ThresholdsVC1.tower d →
      b ≤ DPTheory.ThresholdsVC1.tower d → a + b ≤ DPTheory.ThresholdsVC1.tower (d + 1)
```

### `DPTheory.ThresholdsVC1.obstruction_fits` (`theorem`, L2206)

```lean
theorem DPTheory.ThresholdsVC1.obstruction_fits :
∀ {n N m u : ℕ},
  4 ≤ m →
    16 * m ≤ DPTheory.ThresholdsVC1.logStar N →
      n ≤ (m + 1) * u →
        u ≤ m →
          have B := DPTheory.ThresholdsVC1.tower (DPTheory.ThresholdsVC1.logStar N / 3 + 2);
          DPTheory.ThresholdsVC1.ramsey (m + 1 + 2 ^ B ^ 2) (m * (m + 1) ^ n) (m + 1) ≤ N
```

### `DPTheory.ThresholdsVC1.dimension_room` (`theorem`, L2229)

```lean
theorem DPTheory.ThresholdsVC1.dimension_room :
∀ {d : ℕ},
  8 ≤ d →
    have B := DPTheory.ThresholdsVC1.tower (d + 2);
    (B ^ 4 + 1) ^ 2 ^ (DPTheory.ThresholdsVC1.tower d + 1) < 2 ^ B ^ 2
```

### `DPTheory.ThresholdsVC1.sampling_room` (`theorem`, L2248)

```lean
theorem DPTheory.ThresholdsVC1.sampling_room :
∀ {m u B : ℕ},
  4 ≤ m →
    5 * m ≤ B →
      60 ^ u ≤ m → ↑(2 ^ B ^ 2) ^ 2 * Real.exp (-(↑(B ^ 4) * (1 / (4 * ↑m * 60 ^ u)) / 2)) < 1
```

### `DPTheory.ThresholdsVC1.tower_obstruction` (`theorem`, L2271)

```lean
theorem DPTheory.ThresholdsVC1.tower_obstruction :
∀ {n N : ℕ} {ε δ : ℝ} {m u : ℕ} [NeZero N] {A : DPTheory.ThresholdsVC1.Improper n N},
  DPTheory.ProbApproxDP (fun s => (A s).toMeasure) DPTheory.HammingAdj ε δ →
    ε ≤ 1 →
      DPTheory.ThresholdsVC1.AgreesPAC A →
        4 ≤ m →
          16 * m ≤ DPTheory.ThresholdsVC1.logStar N →
            n ≤ (m + 1) * u →
              60 ^ u ≤ m →
                60 ^ u * δ ≤ 1 / (4 * ↑m) →
                  ∃ S t,
                    (∀ (j : Fin n), DPTheory.ThresholdsVC1.threshold t (S j).1 = (S j).2) ∧
                      ∀ (F : Finset (Fin N → Bool)),
                        DPTheory.ThresholdsVC1.VCAtMost F
                            (DPTheory.ThresholdsVC1.tower (DPTheory.ThresholdsVC1.logStar N / 3)) →
                          (A S).toMeasure.real ↑F < 1 - 1 / (4 * ↑m * 60 ^ u) / 2
```

### `DPTheory.ThresholdsVC1.power_obstruction` (`theorem`, L2297)

```lean
theorem DPTheory.ThresholdsVC1.power_obstruction :
∀ {n N : ℕ} {ε δ : ℝ} {m : ℕ} [NeZero N] {A : DPTheory.ThresholdsVC1.Improper n N} {γ : ℝ},
  DPTheory.ProbApproxDP (fun s => (A s).toMeasure) DPTheory.HammingAdj ε δ →
    ε ≤ 1 →
      DPTheory.ThresholdsVC1.AgreesPAC A →
        4 ≤ m →
          16 * m ≤ DPTheory.ThresholdsVC1.logStar N →
            m ≤ n →
              0 < γ →
                δ ≤ 1 / (100 * ↑n ^ (1 + γ)) →
                  n ≤ (m + 1) * ⌊Real.log ↑m * min γ 1 / Real.log 60⌋₊ →
                    ∃ S t,
                      (∀ (j : Fin n), DPTheory.ThresholdsVC1.threshold t (S j).1 = (S j).2) ∧
                        ∀ (F : Finset (Fin N → Bool)),
                          DPTheory.ThresholdsVC1.VCAtMost F
                              (DPTheory.ThresholdsVC1.tower
                                (DPTheory.ThresholdsVC1.logStar N / 3)) →
                            (A S).toMeasure.real ↑F < 1 - 1 / (8 * ↑m ^ 2)
```

### `DPTheory.ThresholdsVC1.singleton_vc` (`theorem`, L2340)

```lean
theorem DPTheory.ThresholdsVC1.singleton_vc :
DPTheory.ThresholdsVC1.VCOne DPTheory.ThresholdsVC1.singletonClass
```

### `DPTheory.ThresholdsVC1.exponential_budget` (`theorem`, L2399)

```lean
theorem DPTheory.ThresholdsVC1.exponential_budget :
∀ {β C t : ℝ}, 0 < C → 0 < β → Real.log (C / β) ≤ t → C * Real.exp (-t) ≤ β
```

### `DPTheory.ThresholdsVC1.ip_sample_bound` (`theorem`, L2404)

```lean
theorem DPTheory.ThresholdsVC1.ip_sample_bound :
∀ {n N : ℕ} {ε β : ℝ} [inst : NeZero N],
  0 < ε →
    0 < β →
      4 * Real.log (↑N / β) / ε ≤ ↑n →
        DPTheory.ProbApproxDP (DPTheory.ThresholdsVC1.ip ε) DPTheory.HammingAdj ε 0 ∧
          DPTheory.ThresholdsVC1.IPAcc (DPTheory.ThresholdsVC1.ip ε) β
```

### `DPTheory.ThresholdsVC1.class_sample_bound` (`theorem`, L2414)

```lean
theorem DPTheory.ThresholdsVC1.class_sample_bound :
∀ {n : ℕ} {ε β α : ℝ} {X H : Type} [inst : Fintype X] [inst_1 : DecidableEq X] [inst_2 : Fintype H]
  [inst_3 : Nonempty H] [inst_4 : MeasurableSpace H] [MeasurableSingletonClass H]
  (f : H → X → Bool),
  0 < ε →
    0 < α →
      0 < β →
        Real.log (↑(Fintype.card H) / β) / (DPTheory.ThresholdsVC1.decay ε * α) ≤ ↑n →
          DPTheory.ProbApproxDP (fun s => (DPTheory.ThresholdsVC1.learn f ε s).toMeasure)
              DPTheory.HammingAdj ε 0 ∧
            DPTheory.ThresholdsVC1.PAC f (DPTheory.ThresholdsVC1.learn f ε) α β
```

### `DPTheory.ThresholdsVC1.pac_mono` (`theorem`, L2426)

```lean
theorem DPTheory.ThresholdsVC1.pac_mono :
∀ {n : ℕ} {β α : ℝ} {X H : Type} [inst : Fintype X] [inst_1 : Fintype H] {f : H → X → Bool}
  {A : (Fin n → X × Bool) → PMF H},
  DPTheory.ThresholdsVC1.PAC f A α β →
    ∀ {a b : ℝ}, α ≤ a → β ≤ b → DPTheory.ThresholdsVC1.PAC f A a b
```

### `DPTheory.ThresholdsVC1.firstRanks_card` (`theorem`, L2449)

```lean
theorem DPTheory.ThresholdsVC1.firstRanks_card :
∀ {X : Type} [inst : LinearOrder X] {r : ℕ} (s : Multiset X),
  r ≤ s.card → (DPTheory.ThresholdsVC1.firstRanks r s).card = r
```

### `DPTheory.ThresholdsVC1.firstRanks_le` (`theorem`, L2452)

```lean
theorem DPTheory.ThresholdsVC1.firstRanks_le :
∀ {X : Type} [inst : LinearOrder X] (r : ℕ) (s : Multiset X),
  DPTheory.ThresholdsVC1.firstRanks r s ≤ s
```

### `DPTheory.ThresholdsVC1.ranks_insert_list` (`theorem`, L2456)

```lean
theorem DPTheory.ThresholdsVC1.ranks_insert_list :
∀ {X : Type} [inst : LinearOrder X] (x : X) (l : List X) (r : ℕ),
  (List.take r l).Sublist (List.take (r + 1) (List.orderedInsert (fun x1 x2 => x1 ≤ x2) x l))
```

### `DPTheory.ThresholdsVC1.sort_insert` (`theorem`, L2469)

```lean
theorem DPTheory.ThresholdsVC1.sort_insert :
∀ {X : Type} [inst : LinearOrder X] (x : X) (s : Multiset X),
  ((x ::ₘ s).sort fun x1 x2 => x1 ≤ x2) =
    List.orderedInsert (fun x1 x2 => x1 ≤ x2) x (s.sort fun x1 x2 => x1 ≤ x2)
```

### `DPTheory.ThresholdsVC1.ranks_insert` (`theorem`, L2476)

```lean
theorem DPTheory.ThresholdsVC1.ranks_insert :
∀ {X : Type} [inst : LinearOrder X] (x : X) (s : Multiset X) (r : ℕ),
  DPTheory.ThresholdsVC1.firstRanks r s ≤ DPTheory.ThresholdsVC1.firstRanks (r + 1) (x ::ₘ s)
```

### `DPTheory.ThresholdsVC1.one_more` (`theorem`, L2483)

```lean
theorem DPTheory.ThresholdsVC1.one_more :
∀ {X : Type} {s t : Multiset X}, s ≤ t → t.card = s.card + 1 → ∃ a, t = a ::ₘ s
```

### `DPTheory.ThresholdsVC1.RankAdj.symm` (`theorem`, L2493)

```lean
theorem DPTheory.ThresholdsVC1.RankAdj.symm :
∀ {X : Type} {s t : Multiset X},
  DPTheory.ThresholdsVC1.RankAdj s t → DPTheory.ThresholdsVC1.RankAdj t s
```

### `DPTheory.ThresholdsVC1.ranks_stable` (`theorem`, L2498)

```lean
theorem DPTheory.ThresholdsVC1.ranks_stable :
∀ {X : Type} [inst : LinearOrder X] {r : ℕ} (x : X) (s : Multiset X),
  r ≤ s.card →
    DPTheory.ThresholdsVC1.RankAdj (DPTheory.ThresholdsVC1.firstRanks r (x ::ₘ s))
      (DPTheory.ThresholdsVC1.firstRanks r s)
```

### `DPTheory.ThresholdsVC1.padRanks_card` (`theorem`, L2514)

```lean
theorem DPTheory.ThresholdsVC1.padRanks_card :
∀ {X : Type} [inst : LinearOrder X] (r : ℕ) (m : X) (s : Multiset X),
  (DPTheory.ThresholdsVC1.padRanks r m s).card = r
```

### `DPTheory.ThresholdsVC1.padRanks_stable` (`theorem`, L2517)

```lean
theorem DPTheory.ThresholdsVC1.padRanks_stable :
∀ {X : Type} [inst : LinearOrder X] (r : ℕ) (m : X) {s t : Multiset X},
  DPTheory.AddRemoveAdj s t →
    DPTheory.ThresholdsVC1.RankAdj (DPTheory.ThresholdsVC1.padRanks r m s)
      (DPTheory.ThresholdsVC1.padRanks r m t)
```

### `DPTheory.ThresholdsVC1.padRanks_sort` (`theorem`, L2527)

```lean
theorem DPTheory.ThresholdsVC1.padRanks_sort :
∀ {X : Type} [inst : LinearOrder X] (r : ℕ) (m : X),
  (∀ (x : X), x ≤ m) →
    ∀ (s : Multiset X),
      ((s + Multiset.replicate r m).sort fun x1 x2 => x1 ≤ x2) =
        (s.sort fun x1 x2 => x1 ≤ x2) ++ List.replicate r m
```

### `DPTheory.ThresholdsVC1.padRanks_exact` (`theorem`, L2539)

```lean
theorem DPTheory.ThresholdsVC1.padRanks_exact :
∀ {X : Type} [inst : LinearOrder X] {r : ℕ} (m : X),
  (∀ (x : X), x ≤ m) → ∀ (s : Multiset X), s.card = r → DPTheory.ThresholdsVC1.padRanks r m s = s
```

### `DPTheory.ThresholdsVC1.band_substitution` (`theorem`, L2553)

```lean
theorem DPTheory.ThresholdsVC1.band_substitution :
∀ {ε δ : ℝ} {X : Type} {r : ℕ} {Y : Type} [inst : MeasurableSpace Y]
  {A : Multiset X → MeasureTheory.Measure Y},
  DPTheory.ProbApproxDP A (DPTheory.ThresholdsVC1.bandAdj r) ε δ →
    ∀ {s t : Multiset X},
      s.card = r →
        DPTheory.ThresholdsVC1.RankAdj s t →
          DPTheory.EpsDeltaClose (A s) (A t) (ε + ε) (DPTheory.ThresholdsVC1.twiceSlack ε δ)
```

### `DPTheory.ThresholdsVC1.all_sizes_private` (`theorem`, L2567)

```lean
theorem DPTheory.ThresholdsVC1.all_sizes_private :
∀ {ε δ : ℝ} {X : Type} [inst : LinearOrder X] {r : ℕ} {Y : Type} [inst_1 : MeasurableSpace Y]
  {A : Multiset X → MeasureTheory.Measure Y} (m : X),
  DPTheory.ProbApproxDP A (DPTheory.ThresholdsVC1.bandAdj r) ε δ →
    DPTheory.ProbApproxDP (fun s => A (DPTheory.ThresholdsVC1.padRanks r m s)) DPTheory.AddRemoveAdj
      (ε + ε) (DPTheory.ThresholdsVC1.twiceSlack ε δ)
```

### `DPTheory.ThresholdsVC1.rows_count` (`theorem`, L2576)

```lean
theorem DPTheory.ThresholdsVC1.rows_count :
∀ {n : ℕ} {Z : Type} (x : Fin n → Z) (p : Z → Prop) [inst : DecidablePred p],
  Multiset.countP p (DPTheory.ThresholdsVC1.rows x) = DPTheory.ThresholdsVC1.countRows x p
```

### `DPTheory.ThresholdsVC1.bagScore_change` (`theorem`, L2587)

```lean
theorem DPTheory.ThresholdsVC1.bagScore_change :
∀ {X : Type} [inst : LinearOrder X] {s t : Multiset X},
  DPTheory.AddRemoveAdj s t →
    ∀ (z : X), DPTheory.ThresholdsVC1.bagScore s z ≤ DPTheory.ThresholdsVC1.bagScore t z + 1
```

### `DPTheory.ThresholdsVC1.bag_median` (`theorem`, L2597)

```lean
theorem DPTheory.ThresholdsVC1.bag_median :
∀ {X : Type} [inst : LinearOrder X] [inst_1 : Fintype X] [inst_2 : Nonempty X] (s : Multiset X),
  ↑s.card / 2 ≤ DPTheory.optScore DPTheory.ThresholdsVC1.bagScore s
```

### `DPTheory.ThresholdsVC1.bagIP_private` (`theorem`, L2614)

```lean
theorem DPTheory.ThresholdsVC1.bagIP_private :
∀ {ε : ℝ} {X : Type} [inst : LinearOrder X] [inst_1 : Fintype X] [inst_2 : Nonempty X]
  [inst_3 : MeasurableSpace X] [MeasurableSingletonClass X],
  0 ≤ ε →
    DPTheory.ProbApproxDP (fun s => (DPTheory.ThresholdsVC1.bagIP ε s).toMeasure)
      DPTheory.AddRemoveAdj ε 0
```

### `DPTheory.ThresholdsVC1.bagIP_tail` (`theorem`, L2622)

```lean
theorem DPTheory.ThresholdsVC1.bagIP_tail :
∀ {ε : ℝ} {X : Type} [inst : LinearOrder X] [inst_1 : Fintype X] [inst_2 : Nonempty X]
  [inst_3 : MeasurableSpace X] [MeasurableSingletonClass X],
  0 ≤ ε →
    ∀ (s : Multiset X),
      (DPTheory.ThresholdsVC1.bagIP ε s).toMeasure {z | ¬DPTheory.ThresholdsVC1.BagInterior s z} ≤
        ENNReal.ofReal (↑(Fintype.card X) * Real.exp (-(ε * ↑s.card / 4)))
```

### `DPTheory.ThresholdsVC1.padded_ip_upper` (`theorem`, L2638)

```lean
theorem DPTheory.ThresholdsVC1.padded_ip_upper :
∀ {ε β : ℝ} {X : Type} [inst : LinearOrder X] {r : ℕ} [inst_1 : Fintype X] [inst_2 : Nonempty X]
  [inst_3 : MeasurableSpace X] [MeasurableSingletonClass X] (m : X),
  (∀ (x : X), x ≤ m) →
    0 ≤ ε →
      ↑(Fintype.card X) * Real.exp (-(ε * ↑r / 4)) ≤ β →
        DPTheory.ProbApproxDP
            (fun s =>
              (DPTheory.ThresholdsVC1.bagIP ε (DPTheory.ThresholdsVC1.padRanks r m s)).toMeasure)
            DPTheory.AddRemoveAdj (ε + ε) 0 ∧
          ∀ (s : Multiset X),
            s.card = r →
              (DPTheory.ThresholdsVC1.bagIP ε (DPTheory.ThresholdsVC1.padRanks r m s)).toMeasure
                  {z | ¬DPTheory.ThresholdsVC1.BagInterior s z} ≤
                ENNReal.ofReal β
```

### `DPTheory.ThresholdsVC1.rows_change` (`theorem`, L2658)

```lean
theorem DPTheory.ThresholdsVC1.rows_change :
∀ {n : ℕ} {Z : Type} [inst : DecidableEq Z] {s t : Fin n → Z},
  DPTheory.HammingAdj s t →
    DPTheory.ThresholdsVC1.RankAdj (DPTheory.ThresholdsVC1.rows s) (DPTheory.ThresholdsVC1.rows t)
```

### `DPTheory.ThresholdsVC1.mapped_ranks` (`theorem`, L2677)

```lean
theorem DPTheory.ThresholdsVC1.mapped_ranks :
∀ {X Z : Type} [inst : LinearOrder X] (g : Z → X) (m : X) (r : ℕ) {s t : Multiset Z},
  DPTheory.ThresholdsVC1.RankAdj s t →
    DPTheory.ThresholdsVC1.RankAdj (DPTheory.ThresholdsVC1.padRanks r m (Multiset.map g s))
      (DPTheory.ThresholdsVC1.padRanks r m (Multiset.map g t))
```

### `DPTheory.ThresholdsVC1.RankAdj.add_right` (`theorem`, L2695)

```lean
theorem DPTheory.ThresholdsVC1.RankAdj.add_right :
∀ {X : Type} {s t : Multiset X},
  DPTheory.ThresholdsVC1.RankAdj s t →
    ∀ (u : Multiset X), DPTheory.ThresholdsVC1.RankAdj (s + u) (t + u)
```

### `DPTheory.ThresholdsVC1.cutInput_card` (`theorem`, L2712)

```lean
theorem DPTheory.ThresholdsVC1.cutInput_card :
∀ {n N : ℕ} (r : ℕ) (s : Fin n → Fin N × Bool), (DPTheory.ThresholdsVC1.cutInput r s).card = r + r
```

### `DPTheory.ThresholdsVC1.fromIP_private` (`theorem`, L2720)

```lean
theorem DPTheory.ThresholdsVC1.fromIP_private :
∀ {n N : ℕ} {ε δ : ℝ} {r : ℕ} {A : Multiset (Fin (N + 1)) → PMF (Fin (N + 1))},
  DPTheory.ProbApproxDP (fun s => (A s).toMeasure) (DPTheory.ThresholdsVC1.bandAdj (r + r)) ε δ →
    DPTheory.ProbApproxDP (fun s => (DPTheory.ThresholdsVC1.fromIP r A s).toMeasure)
      DPTheory.HammingAdj (ε + ε + (ε + ε))
      (DPTheory.ThresholdsVC1.twiceSlack (ε + ε) (DPTheory.ThresholdsVC1.twiceSlack ε δ))
```

### `DPTheory.ThresholdsVC1.ranks_before` (`theorem`, L2749)

```lean
theorem DPTheory.ThresholdsVC1.ranks_before :
∀ {r : ℕ} {X : Type} [inst : LinearOrder X] {z : X} {s : Multiset X},
  z ∈ DPTheory.ThresholdsVC1.firstRanks r s → Multiset.countP (fun x => x < z) s < r
```

### `DPTheory.ThresholdsVC1.padded_before` (`theorem`, L2768)

```lean
theorem DPTheory.ThresholdsVC1.padded_before :
∀ {r : ℕ} {X : Type} [inst : LinearOrder X] {m z : X} {s : Multiset X},
  z ∈ DPTheory.ThresholdsVC1.padRanks r m s → Multiset.countP (fun x => x < z) s < r
```

### `DPTheory.ThresholdsVC1.padded_all` (`theorem`, L2772)

```lean
theorem DPTheory.ThresholdsVC1.padded_all :
∀ {r : ℕ} {X : Type} [inst : LinearOrder X] {m z : X} {s : Multiset X},
  z ∈ DPTheory.ThresholdsVC1.padRanks r m s → ∀ {P : X → Prop}, P m → (∀ a ∈ s, P a) → P z
```

### `DPTheory.ThresholdsVC1.few_left` (`theorem`, L2783)

```lean
theorem DPTheory.ThresholdsVC1.few_left :
∀ {n N r : ℕ} {t a b : Fin (N + 1)} {s : Fin n → Fin N},
  a ≤ b →
    b < t →
      DPTheory.ThresholdsVC1.BagInterior
          (DPTheory.ThresholdsVC1.cutInput r
            (DPTheory.ThresholdsVC1.labeled DPTheory.ThresholdsVC1.threshold t s))
          a →
        DPTheory.ThresholdsVC1.errors t b s < r
```

### `DPTheory.ThresholdsVC1.few_right` (`theorem`, L2808)

```lean
theorem DPTheory.ThresholdsVC1.few_right :
∀ {n N r : ℕ} {t a b : Fin (N + 1)} {s : Fin n → Fin N},
  b ≤ a →
    t < b →
      DPTheory.ThresholdsVC1.BagInterior
          (DPTheory.ThresholdsVC1.cutInput r
            (DPTheory.ThresholdsVC1.labeled DPTheory.ThresholdsVC1.threshold t s))
          a →
        DPTheory.ThresholdsVC1.errors t b s < r
```

### `DPTheory.ThresholdsVC1.errors_tail` (`theorem`, L2838)

```lean
theorem DPTheory.ThresholdsVC1.errors_tail :
∀ {n N : ℕ} {α : ℝ} {r : ℕ} (p : PMF (Fin N)) (t b : Fin (N + 1)),
  α <
      DPTheory.ThresholdsVC1.risk p (DPTheory.ThresholdsVC1.threshold b)
        (DPTheory.ThresholdsVC1.threshold t) →
    (∑ s, if DPTheory.ThresholdsVC1.errors t b s < r then DPTheory.ThresholdsVC1.iid p s else 0) ≤
      Real.exp (↑r - ↑n * (1 - Real.exp (-1)) * α)
```

### `DPTheory.ThresholdsVC1.cut_witnesses` (`theorem`, L2877)

```lean
theorem DPTheory.ThresholdsVC1.cut_witnesses :
∀ {n N : ℕ} {α : ℝ} {r : ℕ} (p : PMF (Fin N)) (t : Fin (N + 1)),
  0 ≤ α →
    ∃ B,
      B.card ≤ 2 ∧
        (∀ b ∈ B,
            α <
              DPTheory.ThresholdsVC1.risk p (DPTheory.ThresholdsVC1.threshold b)
                (DPTheory.ThresholdsVC1.threshold t)) ∧
          ∀ (s : Fin n → Fin N) (a : Fin (N + 1)),
            α <
                DPTheory.ThresholdsVC1.risk p (DPTheory.ThresholdsVC1.threshold a)
                  (DPTheory.ThresholdsVC1.threshold t) →
              DPTheory.ThresholdsVC1.BagInterior
                  (DPTheory.ThresholdsVC1.cutInput r
                    (DPTheory.ThresholdsVC1.labeled DPTheory.ThresholdsVC1.threshold t s))
                  a →
                ∃ b ∈ B, DPTheory.ThresholdsVC1.errors t b s < r
```

### `DPTheory.ThresholdsVC1.pmf_event_real` (`theorem`, L2916)

```lean
theorem DPTheory.ThresholdsVC1.pmf_event_real :
∀ {X : Type} [inst : Fintype X] [inst_1 : MeasurableSpace X] [MeasurableSingletonClass X]
  (q : PMF X) (P : X → Prop) [inst_3 : DecidablePred P],
  (q.toMeasure {x | P x}).toReal = DPTheory.ThresholdsVC1.eventMass q P
```

### `DPTheory.ThresholdsVC1.fromIP_pac` (`theorem`, L2926)

```lean
theorem DPTheory.ThresholdsVC1.fromIP_pac :
∀ {n N : ℕ} {β α : ℝ} {r : ℕ} {A : Multiset (Fin (N + 1)) → PMF (Fin (N + 1))},
  0 ≤ α →
    0 ≤ β →
      (∀ (s : Multiset (Fin (N + 1))),
          s.card = r + r →
            (A s).toMeasure {z | ¬DPTheory.ThresholdsVC1.BagInterior s z} ≤ ENNReal.ofReal β) →
        DPTheory.ThresholdsVC1.PAC DPTheory.ThresholdsVC1.threshold
          (DPTheory.ThresholdsVC1.fromIP r A) α
          (β + 2 * Real.exp (↑r - ↑n * (1 - Real.exp (-1)) * α))
```

### `DPTheory.ThresholdsVC1.bag_threshold_upper` (`theorem`, L2981)

```lean
theorem DPTheory.ThresholdsVC1.bag_threshold_upper :
∀ {n N : ℕ} {ε α : ℝ} (r : ℕ),
  0 ≤ ε →
    0 ≤ α →
      DPTheory.ProbApproxDP
          (fun s => (DPTheory.ThresholdsVC1.fromIP r (DPTheory.ThresholdsVC1.bagIP ε) s).toMeasure)
          DPTheory.HammingAdj (4 * ε) 0 ∧
        DPTheory.ThresholdsVC1.PAC DPTheory.ThresholdsVC1.threshold
          (DPTheory.ThresholdsVC1.fromIP r (DPTheory.ThresholdsVC1.bagIP ε)) α
          ((↑N + 1) * Real.exp (-(ε * ↑(r + r) / 4)) +
            2 * Real.exp (↑r - ↑n * (1 - Real.exp (-1)) * α))
```

### `DPTheory.ThresholdsVC1.count_mass` (`theorem`, L3001)

```lean
theorem DPTheory.ThresholdsVC1.count_mass :
∀ {X : Type} [inst : LinearOrder X] [inst_1 : Fintype X] (s : Multiset X),
  ∑ x, ↑(Multiset.count x s) = ↑s.card
```

### `DPTheory.ThresholdsVC1.uniformRow_event` (`theorem`, L3012)

```lean
theorem DPTheory.ThresholdsVC1.uniformRow_event :
∀ {X : Type} [inst : LinearOrder X] [inst_1 : Fintype X] [inst_2 : Nonempty X]
  [inst_3 : MeasurableSpace X] [MeasurableSingletonClass X] (s : Multiset X),
  0 < s.card →
    ∀ (E : Set X) [inst_5 : DecidablePred fun x => x ∈ E],
      (DPTheory.ThresholdsVC1.uniformRow s).toMeasure E =
        ENNReal.ofReal (↑(Multiset.countP (fun x => x ∈ E) s) / ↑s.card)
```

### `DPTheory.ThresholdsVC1.uniformRow_exact` (`theorem`, L3040)

```lean
theorem DPTheory.ThresholdsVC1.uniformRow_exact :
∀ {X : Type} [inst : LinearOrder X] [inst_1 : Fintype X] [inst_2 : Nonempty X]
  [inst_3 : MeasurableSpace X] [MeasurableSingletonClass X] (s : Multiset X),
  0 < s.card →
    (DPTheory.ThresholdsVC1.uniformRow s).toMeasure {z | ¬DPTheory.ThresholdsVC1.BagInterior s z} =
      0
```

### `DPTheory.ThresholdsVC1.uniformRow_close` (`theorem`, L3048)

```lean
theorem DPTheory.ThresholdsVC1.uniformRow_close :
∀ {X : Type} [inst : LinearOrder X] [inst_1 : Fintype X] [inst_2 : Nonempty X] {r : ℕ}
  [inst_3 : MeasurableSpace X] [MeasurableSingletonClass X] {s t : Multiset X},
  0 < r →
    r ≤ s.card →
      r ≤ t.card →
        (∀ (P : X → Prop) [inst : DecidablePred P], Multiset.countP P s ≤ Multiset.countP P t + 1) →
          t.card ≤ s.card ∨ s ≤ t ∧ t.card ≤ s.card + 1 →
            DPTheory.EpsDeltaClose (DPTheory.ThresholdsVC1.uniformRow s).toMeasure
              (DPTheory.ThresholdsVC1.uniformRow t).toMeasure 0 (1 / ↑r)
```

### `DPTheory.ThresholdsVC1.uniformRow_band` (`theorem`, L3083)

```lean
theorem DPTheory.ThresholdsVC1.uniformRow_band :
∀ {X : Type} [inst : LinearOrder X] [inst_1 : Fintype X] [inst_2 : Nonempty X] {r : ℕ}
  [inst_3 : MeasurableSpace X] [MeasurableSingletonClass X],
  0 < r →
    DPTheory.ProbApproxDP (fun s => (DPTheory.ThresholdsVC1.uniformRow s).toMeasure)
      (DPTheory.ThresholdsVC1.bandAdj r) 0 (1 / ↑r)
```

### `DPTheory.ThresholdsVC1.uniformRow_wrapper` (`theorem`, L3097)

```lean
theorem DPTheory.ThresholdsVC1.uniformRow_wrapper :
∀ {X : Type} [inst : LinearOrder X] [inst_1 : Fintype X] [inst_2 : Nonempty X] {r : ℕ}
  [inst_3 : MeasurableSpace X] [MeasurableSingletonClass X] (m : X),
  (∀ (x : X), x ≤ m) →
    0 < r →
      DPTheory.ProbApproxDP
          (fun s =>
            (DPTheory.ThresholdsVC1.uniformRow (DPTheory.ThresholdsVC1.padRanks r m s)).toMeasure)
          DPTheory.AddRemoveAdj 0 (1 / ↑r) ∧
        ∀ (s : Multiset X),
          s.card = r →
            (DPTheory.ThresholdsVC1.uniformRow (DPTheory.ThresholdsVC1.padRanks r m s)).toMeasure
                {z | ¬DPTheory.ThresholdsVC1.BagInterior s z} =
              0
```

### `DPTheory.ThresholdsVC1.row_threshold_upper` (`theorem`, L3116)

```lean
theorem DPTheory.ThresholdsVC1.row_threshold_upper :
∀ {n N : ℕ} {α : ℝ} {r : ℕ},
  0 < r →
    0 ≤ α →
      DPTheory.ProbApproxDP
          (fun s => (DPTheory.ThresholdsVC1.fromIP r DPTheory.ThresholdsVC1.uniformRow s).toMeasure)
          DPTheory.HammingAdj 0 (2 / ↑r) ∧
        DPTheory.ThresholdsVC1.PAC DPTheory.ThresholdsVC1.threshold
          (DPTheory.ThresholdsVC1.fromIP r DPTheory.ThresholdsVC1.uniformRow) α
          (2 * Real.exp (↑r - ↑n * (1 - Real.exp (-1)) * α))
```

### `DPTheory.ThresholdsVC1.discard_card` (`theorem`, L3181)

```lean
theorem DPTheory.ThresholdsVC1.discard_card :
∀ {X : Type} [inst : LinearOrder X] (k : ℕ) (s : Multiset X),
  (DPTheory.ThresholdsVC1.discard k s).card = s.card - k
```

### `DPTheory.ThresholdsVC1.discard_insertion` (`theorem`, L3184)

```lean
theorem DPTheory.ThresholdsVC1.discard_insertion :
∀ {X : Type} [inst : LinearOrder X] (x : X) (s : Multiset X) {k : ℕ},
  k ≤ s.card →
    ∃ a, DPTheory.ThresholdsVC1.discard k (x ::ₘ s) = a ::ₘ DPTheory.ThresholdsVC1.discard k s
```

### `DPTheory.ThresholdsVC1.inserted_prefix` (`theorem`, L3203)

```lean
theorem DPTheory.ThresholdsVC1.inserted_prefix :
∀ {X : Type} [inst : LinearOrder X] (x : X) (l : List X) (t : ℕ),
  List.take t (List.orderedInsert (fun x1 x2 => x1 ≤ x2) x l) = List.take t l ∨
    List.drop (t + 1) (List.orderedInsert (fun x1 x2 => x1 ≤ x2) x l) = List.drop t l
```

### `DPTheory.ThresholdsVC1.buffer_sync` (`theorem`, L3219)

```lean
theorem DPTheory.ThresholdsVC1.buffer_sync :
∀ {X : Type} [inst : LinearOrder X] (x : X) (s : Multiset X) {t j : ℕ},
  3 * t ≤ s.card →
    j < 2 * t →
      (DPTheory.ThresholdsVC1.firstRanks t (x ::ₘ s) = DPTheory.ThresholdsVC1.firstRanks t s ∧
          ∃ a,
            DPTheory.ThresholdsVC1.discard (t + j) (x ::ₘ s) =
              a ::ₘ DPTheory.ThresholdsVC1.discard (t + j) s) ∨
        DPTheory.ThresholdsVC1.firstRanks t (x ::ₘ s) ≠ DPTheory.ThresholdsVC1.firstRanks t s ∧
          DPTheory.ThresholdsVC1.RankAdj (DPTheory.ThresholdsVC1.firstRanks t (x ::ₘ s))
              (DPTheory.ThresholdsVC1.firstRanks t s) ∧
            DPTheory.ThresholdsVC1.discard (t + (j + 1)) (x ::ₘ s) =
              DPTheory.ThresholdsVC1.discard (t + j) s
```

### `DPTheory.ThresholdsVC1.buffer_ratio` (`theorem`, L3240)

```lean
theorem DPTheory.ThresholdsVC1.buffer_ratio :
∀ {b : ℝ},
  0 ≤ b →
    ∀ {t : ℕ} (i j : Fin (2 * t + 1)),
      ↑i ≤ ↑j + 1 →
        ↑j ≤ ↑i + 1 →
          (DPTheory.ThresholdsVC1.bufferLaw b t) i ≤
            ENNReal.ofReal (Real.exp b) * (DPTheory.ThresholdsVC1.bufferLaw b t) j
```

### `DPTheory.ThresholdsVC1.laplaceQuantile_measurable` (`theorem`, L3265)

```lean
theorem DPTheory.ThresholdsVC1.laplaceQuantile_measurable :
∀ (b : ℝ), Measurable (DPTheory.ThresholdsVC1.laplaceQuantile b)
```

### `DPTheory.ThresholdsVC1.stopTable_measurable` (`theorem`, L3277)

```lean
theorem DPTheory.ThresholdsVC1.stopTable_measurable :
∀ (D n t : ℕ) (b : ℝ), Measurable (DPTheory.ThresholdsVC1.stopTable D n t b)
```

### `DPTheory.ThresholdsVC1.core_card` (`theorem`, L3365)

```lean
theorem DPTheory.ThresholdsVC1.core_card :
∀ {M : ℕ} (s : Multiset (Fin (M + 1))) (t j k : ℕ),
  (DPTheory.ThresholdsVC1.coreRows t j k s).card = s.card - (2 * t + j + k)
```

### `DPTheory.ThresholdsVC1.depthInput_card` (`theorem`, L3372)

```lean
theorem DPTheory.ThresholdsVC1.depthInput_card :
∀ {M : ℕ} (s : Multiset (Fin (M + 1))) (t : ℕ),
  (DPTheory.ThresholdsVC1.depthInput t s).card = s.card - 2 * t
```

### `DPTheory.ThresholdsVC1.recursive_size` (`theorem`, L3377)

```lean
theorem DPTheory.ThresholdsVC1.recursive_size :
∀ {M : ℕ} (s : Multiset (Fin (M + 1))) {D t : ℕ} (j k : Fin (2 * t + 1)),
  (8 * (D + 1) + 2) * t ≤ s.card →
    4 * t ≤ (DPTheory.ThresholdsVC1.coreRows t (↑j) (↑k) s).card ∧
      (8 * D + 2) * t ≤
        (DPTheory.ThresholdsVC1.depthInput t (DPTheory.ThresholdsVC1.coreRows t (↑j) (↑k) s)).card
```

### `DPTheory.ThresholdsVC1.recIP_probability` (`theorem`, L3404)

```lean
theorem DPTheory.ThresholdsVC1.recIP_probability :
∀ {M : ℕ} (b : ℝ) (t : ℕ) (s : Multiset (Fin (M + 1))),
  MeasureTheory.IsProbabilityMeasure (DPTheory.ThresholdsVC1.recIP b t s).toMeasure
```

### `DPTheory.ThresholdsVC1.recIP_base` (`theorem`, L3407)

```lean
theorem DPTheory.ThresholdsVC1.recIP_base :
∀ {M : ℕ} (b : ℝ) (t : ℕ) (s : Multiset (Fin (M + 1))),
  M + 1 ≤ 8 → DPTheory.ThresholdsVC1.recIP b t s = DPTheory.ThresholdsVC1.bagIP (2 * b) s
```

### `DPTheory.ThresholdsVC1.nodeMass_change` (`theorem`, L3419)

```lean
theorem DPTheory.ThresholdsVC1.nodeMass_change :
∀ {M : ℕ} {s t : Multiset (Fin (M + 1))},
  DPTheory.AddRemoveAdj s t →
    ∀ (d v : ℕ), DPTheory.ThresholdsVC1.nodeMass s d v ≤ DPTheory.ThresholdsVC1.nodeMass t d v + 1
```

### `DPTheory.ThresholdsVC1.heavyScore_change` (`theorem`, L3426)

```lean
theorem DPTheory.ThresholdsVC1.heavyScore_change :
∀ {M : ℕ} {s t : Multiset (Fin (M + 1))},
  DPTheory.AddRemoveAdj s t →
    DPTheory.ThresholdsVC1.heavyScore s ≤ DPTheory.ThresholdsVC1.heavyScore t + 1
```

### `DPTheory.ThresholdsVC1.heavyScore_le` (`theorem`, L3435)

```lean
theorem DPTheory.ThresholdsVC1.heavyScore_le :
∀ {M : ℕ} (s : Multiset (Fin (M + 1))), DPTheory.ThresholdsVC1.heavyScore s ≤ s.card
```

### `DPTheory.ThresholdsVC1.heavy_stop_shift` (`theorem`, L3439)

```lean
theorem DPTheory.ThresholdsVC1.heavy_stop_shift :
∀ {M : ℕ} {s t : Multiset (Fin (M + 1))},
  DPTheory.AddRemoveAdj s t →
    ∀ (R Z c : ℝ),
      (↑(DPTheory.ThresholdsVC1.heavyScore s) + Z < c + R →
          ↑(DPTheory.ThresholdsVC1.heavyScore t) + Z < c + (R + 1)) ∧
        (c + R ≤ ↑(DPTheory.ThresholdsVC1.heavyScore s) + Z →
          c + (R + 1) ≤ ↑(DPTheory.ThresholdsVC1.heavyScore t) + (Z + 2))
```

### `DPTheory.ThresholdsVC1.recIP_base_upper` (`theorem`, L3450)

```lean
theorem DPTheory.ThresholdsVC1.recIP_base_upper :
∀ {M : ℕ} {b : ℝ} (t : ℕ),
  M + 1 ≤ 8 →
    0 ≤ b →
      DPTheory.ProbApproxDP (fun s => (DPTheory.ThresholdsVC1.recIP b t s).toMeasure)
          DPTheory.AddRemoveAdj (2 * b) 0 ∧
        ∀ (s : Multiset (Fin (M + 1))),
          2 * t ≤ s.card →
            (DPTheory.ThresholdsVC1.recIP b t s).toMeasure
                {z | ¬DPTheory.ThresholdsVC1.BagInterior s z} ≤
              ENNReal.ofReal (8 * Real.exp (-(b * ↑t)))
```

### `DPTheory.ThresholdsVC1.rankWindow_exact` (`theorem`, L3474)

```lean
theorem DPTheory.ThresholdsVC1.rankWindow_exact :
∀ {X : Type} [inst : LinearOrder X] {r : ℕ} (m : X),
  (∀ (x : X), x ≤ m) →
    ∀ (s : Multiset X),
      2 * r ≤ s.card →
        DPTheory.ThresholdsVC1.rankWindow m r s =
          DPTheory.ThresholdsVC1.firstRanks r (DPTheory.ThresholdsVC1.discard r s)
```

### `DPTheory.ThresholdsVC1.rankWindow_stable` (`theorem`, L3480)

```lean
theorem DPTheory.ThresholdsVC1.rankWindow_stable :
∀ {X : Type} [inst : LinearOrder X] {r : ℕ} (m : X) {s t : Multiset X},
  DPTheory.ThresholdsVC1.RankAdj s t →
    2 * r ≤ s.card →
      DPTheory.ThresholdsVC1.RankAdj (DPTheory.ThresholdsVC1.rankWindow m r s)
        (DPTheory.ThresholdsVC1.rankWindow m r t)
```

### `DPTheory.ThresholdsVC1.prefixWindow_private` (`theorem`, L3497)

```lean
theorem DPTheory.ThresholdsVC1.prefixWindow_private :
∀ {n N : ℕ} {ε δ : ℝ} {Z : Type} {r : ℕ} [inst : DecidableEq Z] (g : Z → Fin (N + 1)),
  2 * r ≤ n →
    ∀ {A : Multiset (Fin (N + 1)) → PMF (Fin (N + 1))},
      DPTheory.ProbApproxDP (fun s => (A s).toMeasure) (DPTheory.ThresholdsVC1.bandAdj r) ε δ →
        DPTheory.ProbApproxDP (fun s => (A (DPTheory.ThresholdsVC1.prefixWindow r g s)).toMeasure)
          DPTheory.HammingAdj (ε + ε) (DPTheory.ThresholdsVC1.twiceSlack ε δ)
```

### `DPTheory.ThresholdsVC1.mem_fpRegion` (`theorem`, L3526)

```lean
theorem DPTheory.ThresholdsVC1.mem_fpRegion :
∀ {X H : Type} [inst : Fintype X] {f : H → X → Bool} {base t : H} {U : Set H} {x : X},
  x ∈ DPTheory.ThresholdsVC1.fpRegion f base t U ↔
    t ∉ DPTheory.ThresholdsVC1.supportAt f base x ∧
      ∃ h ∈ U, h ∈ DPTheory.ThresholdsVC1.supportAt f base x
```

### `DPTheory.ThresholdsVC1.fpCost_mono` (`theorem`, L3533)

```lean
theorem DPTheory.ThresholdsVC1.fpCost_mono :
∀ {X H : Type} [inst : Fintype X] {f : H → X → Bool} (base t : H) (p : PMF X) {U V : Set H},
  U ⊆ V → DPTheory.ThresholdsVC1.fpCost f base t p U ≤ DPTheory.ThresholdsVC1.fpCost f base t p V
```

### `DPTheory.ThresholdsVC1.fpCost_add` (`theorem`, L3540)

```lean
theorem DPTheory.ThresholdsVC1.fpCost_add :
∀ {X H : Type} [inst : Fintype X] {f : H → X → Bool} (base t : H) (p : PMF X) {U V : Set H},
  Disjoint (DPTheory.ThresholdsVC1.fpRegion f base t U)
      (DPTheory.ThresholdsVC1.fpRegion f base t V) →
    DPTheory.ThresholdsVC1.fpCost f base t p U + DPTheory.ThresholdsVC1.fpCost f base t p V ≤
      DPTheory.ThresholdsVC1.fpCost f base t p (U ∪ V)
```

### `DPTheory.ThresholdsVC1.laminar_split` (`theorem`, L3553)

```lean
theorem DPTheory.ThresholdsVC1.laminar_split :
∀ {X H : Type} [inst : Fintype X] {f : H → X → Bool} [Fintype H],
  DPTheory.ThresholdsVC1.VCOne f →
    ∀ (base : H) (U : Set H),
      (∃ x,
          (U ∩ DPTheory.ThresholdsVC1.supportAt f base x).Nonempty ∧
            ¬U ⊆ DPTheory.ThresholdsVC1.supportAt f base x) →
        ∃ V W,
          V.Nonempty ∧
            W.Nonempty ∧
              V ∪ W = U ∧
                ∀ t ∈ U,
                  Disjoint (DPTheory.ThresholdsVC1.fpRegion f base t V)
                    (DPTheory.ThresholdsVC1.fpRegion f base t W)
```

### `DPTheory.ThresholdsVC1.extension_step` (`theorem`, L3592)

```lean
theorem DPTheory.ThresholdsVC1.extension_step :
∀ {X H : Type} [inst : Fintype X] {f : H → X → Bool} {U V : Set H} {base t : H} {J : ℕ}
  {L K : Finset H},
  DPTheory.ThresholdsVC1.ExtensionSpec f base U J L →
    DPTheory.ThresholdsVC1.ExtensionSpec f base V J K →
      t ∈ U →
        ∀ (p : PMF X),
          Disjoint (DPTheory.ThresholdsVC1.fpRegion f base t U)
              (DPTheory.ThresholdsVC1.fpRegion f base t V) →
            ∃ h ∈ L ∪ K,
              (↑(J + 1) + 1) * DPTheory.ThresholdsVC1.fpCost f base t p {h} ≤
                DPTheory.ThresholdsVC1.fpCost f base t p (U ∪ V)
```

### `DPTheory.ThresholdsVC1.extension_exists` (`theorem`, L3610)

```lean
theorem DPTheory.ThresholdsVC1.extension_exists :
∀ {X H : Type} [inst : Fintype X] {f : H → X → Bool} [Fintype H],
  DPTheory.ThresholdsVC1.VCOne f →
    ∀ (base : H) (J : ℕ) (U : Set H),
      U.Nonempty → ∃ L, DPTheory.ThresholdsVC1.ExtensionSpec f base U J L
```

### `DPTheory.ThresholdsVC1.extension_risk` (`theorem`, L3654)

```lean
theorem DPTheory.ThresholdsVC1.extension_risk :
∀ {X H : Type} [inst : Fintype X] {f : H → X → Bool} (base t : H) (p : PMF X) {U : Set H} {h : H},
  h ∈ U →
    DPTheory.ThresholdsVC1.risk p (f h) (f t) ≤
      DPTheory.ThresholdsVC1.missedPrefix f base t p U +
        DPTheory.ThresholdsVC1.fpCost f base t p {h}
```

### `DPTheory.ThresholdsVC1.vc_extension` (`theorem`, L3679)

```lean
theorem DPTheory.ThresholdsVC1.vc_extension :
∀ {X H : Type} [inst : Fintype X] {f : H → X → Bool} [Fintype H],
  DPTheory.ThresholdsVC1.VCOne f →
    ∀ (base : H) {U : Set H},
      U.Nonempty →
        ∀ (J : ℕ),
          ∃ L,
            ↑L ⊆ U ∧
              L.Nonempty ∧
                L.card ≤ 2 ^ J ∧
                  ∀ t ∈ U,
                    ∀ (p : PMF X),
                      ∃ h ∈ L,
                        DPTheory.ThresholdsVC1.risk p (f h) (f t) ≤
                          DPTheory.ThresholdsVC1.missedPrefix f base t p U + 1 / (↑J + 1)
```

### `DPTheory.ThresholdsVC1.validation_atom` (`theorem`, L3703)

```lean
theorem DPTheory.ThresholdsVC1.validation_atom :
∀ {n : ℕ} {X H : Type} [inst : Fintype H] [inst_1 : Nonempty H] {b : ℝ} (f : H → X → Bool)
  (y : X → Bool) (g h : H) (s : Fin n → X),
  ((DPTheory.ThresholdsVC1.learn f (2 * b) fun i => (s i, y (s i))) h).toReal ≤
    ∏ i,
      Real.exp
        (b *
          (DPTheory.ThresholdsVC1.lossBit (f g) y (s i) -
            DPTheory.ThresholdsVC1.lossBit (f h) y (s i)))
```

### `DPTheory.ThresholdsVC1.loss_mean` (`theorem`, L3722)

```lean
theorem DPTheory.ThresholdsVC1.loss_mean :
∀ {α : ℝ} {X : Type} [inst : Fintype X] {b : ℝ} (g h y : X → Bool) (p : PMF X),
  0 ≤ b →
    b ≤ 1 / 2 →
      0 ≤ α →
        DPTheory.ThresholdsVC1.risk p g y ≤ α / 4 →
          α < DPTheory.ThresholdsVC1.risk p h y →
            ∑ x,
                (p x).toReal *
                  Real.exp
                    (b *
                      (DPTheory.ThresholdsVC1.lossBit g y x -
                        DPTheory.ThresholdsVC1.lossBit h y x)) ≤
              Real.exp (-(b * α / 4))
```

### `DPTheory.ThresholdsVC1.validation_tail` (`theorem`, L3752)

```lean
theorem DPTheory.ThresholdsVC1.validation_tail :
∀ {n : ℕ} {α : ℝ} {X H : Type} [inst : Fintype X] [inst_1 : Fintype H] [inst_2 : Nonempty H] {b : ℝ}
  (f : H → X → Bool) (y : X → Bool) (p : PMF X),
  0 ≤ b →
    b ≤ 1 / 2 →
      0 ≤ α →
        (∃ g, DPTheory.ThresholdsVC1.risk p (f g) y ≤ α / 4) →
          (∑ h,
              if α < DPTheory.ThresholdsVC1.risk p (f h) y then
                ∑ s,
                  DPTheory.ThresholdsVC1.iid p s *
                    ((DPTheory.ThresholdsVC1.learn f (2 * b) fun i => (s i, y (s i))) h).toReal
              else 0) ≤
            ↑(Fintype.card H) * Real.exp (-(↑n * b * α / 4))
```

### `DPTheory.ThresholdsVC1.vc_extension_validation` (`theorem`, L3781)

```lean
theorem DPTheory.ThresholdsVC1.vc_extension_validation :
∀ {n : ℕ} {α : ℝ} {X H : Type} [inst : Fintype X] [inst_1 : DecidableEq X] [Fintype H]
  [inst_3 : MeasurableSpace H] [MeasurableSingletonClass H] {f : H → X → Bool},
  DPTheory.ThresholdsVC1.VCOne f →
    ∀ (base : H) {U : Set H},
      U.Nonempty →
        ∀ {J : ℕ} {b : ℝ},
          0 ≤ b →
            b ≤ 1 / 2 →
              0 ≤ α →
                1 / (↑J + 1) ≤ α / 8 →
                  ∃ L,
                    ↑L ⊆ U ∧
                      L.card ≤ 2 ^ J ∧
                        ∃ A,
                          DPTheory.ProbApproxDP (fun s => (A s).toMeasure) DPTheory.HammingAdj
                              (2 * b) 0 ∧
                            ∀ t ∈ U,
                              ∀ (p : PMF X),
                                DPTheory.ThresholdsVC1.missedPrefix f base t p U ≤ α / 8 →
                                  (∑ h,
                                      if α < DPTheory.ThresholdsVC1.risk p (f ↑h) (f t) then
                                        ∑ s,
                                          DPTheory.ThresholdsVC1.iid p s *
                                            ((A (DPTheory.ThresholdsVC1.labeled f t s)) h).toReal
                                      else 0) ≤
                                    2 ^ J * Real.exp (-(↑n * b * α / 4))
```

### `DPTheory.ThresholdsVC1.rows_interior` (`theorem`, L3812)

```lean
theorem DPTheory.ThresholdsVC1.rows_interior :
∀ {n : ℕ} {X : Type} [inst : LinearOrder X] (x : Fin n → X) (z : X),
  DPTheory.ThresholdsVC1.BagInterior (DPTheory.ThresholdsVC1.rows x) z ↔
    DPTheory.ThresholdsVC1.Interior x z
```

### `DPTheory.ThresholdsVC1.band_to_replacement` (`theorem`, L3815)

```lean
theorem DPTheory.ThresholdsVC1.band_to_replacement :
∀ {n : ℕ} {ε δ β : ℝ} {X : Type} [inst : LinearOrder X] [Fintype X] [inst_2 : MeasurableSpace X]
  [MeasurableSingletonClass X] {A : Multiset X → PMF X},
  DPTheory.ProbApproxDP (fun s => (A s).toMeasure) (DPTheory.ThresholdsVC1.bandAdj n) ε δ →
    0 ≤ β →
      (∀ (s : Multiset X),
          s.card = n →
            (A s).toMeasure {z | ¬DPTheory.ThresholdsVC1.BagInterior s z} ≤ ENNReal.ofReal β) →
        DPTheory.ProbApproxDP (fun x => (A (DPTheory.ThresholdsVC1.rows x)).toMeasure)
            DPTheory.SubstAdj (ε + ε) (DPTheory.ThresholdsVC1.twiceSlack ε δ) ∧
          DPTheory.ThresholdsVC1.IPAcc (fun x => (A (DPTheory.ThresholdsVC1.rows x)).toMeasure) β
```

### `DPTheory.ThresholdsVC1.schedule_bound` (`theorem`, L3867)

```lean
theorem DPTheory.ThresholdsVC1.schedule_bound :
∀ {ε β : ℝ} (M p : ℕ),
  0 < ε →
    ε ≤ 1 →
      0 < β →
        β ≤ 1 →
          have k := ↑(DPTheory.ThresholdsVC1.logStar M) + 1;
          have δ := ε / k ^ p;
          ↑(DPTheory.ThresholdsVC1.scheduledRows M ε δ β) ≤
            8 * k * (64 * (Real.log (10 ^ 6 / (β * ε)) + ↑(p + 1) * Real.log k) / (ε / 40) + 1)
```

### `DPTheory.ThresholdsVC1.ranks_discard` (`theorem`, L3912)

```lean
theorem DPTheory.ThresholdsVC1.ranks_discard :
∀ {X : Type} [inst : LinearOrder X] (k : ℕ) (s : Multiset X),
  DPTheory.ThresholdsVC1.firstRanks k s + DPTheory.ThresholdsVC1.discard k s = s
```

### `DPTheory.ThresholdsVC1.discard_le` (`theorem`, L3917)

```lean
theorem DPTheory.ThresholdsVC1.discard_le :
∀ {X : Type} [inst : LinearOrder X] (k : ℕ) (s : Multiset X), DPTheory.ThresholdsVC1.discard k s ≤ s
```

### `DPTheory.ThresholdsVC1.ranks_separate` (`theorem`, L3921)

```lean
theorem DPTheory.ThresholdsVC1.ranks_separate :
∀ {X : Type} [inst : LinearOrder X] {k l : ℕ} {s : Multiset X},
  k ≤ l →
    ∀ {x y : X},
      x ∈ DPTheory.ThresholdsVC1.firstRanks k s → y ∈ DPTheory.ThresholdsVC1.discard l s → x ≤ y
```

### `DPTheory.ThresholdsVC1.discard_count` (`theorem`, L3929)

```lean
theorem DPTheory.ThresholdsVC1.discard_count :
∀ {X : Type} [inst : LinearOrder X] (s : Multiset X) (k : ℕ) (d : X),
  Multiset.countP (fun x => x ≤ d) (DPTheory.ThresholdsVC1.discard k s) =
    Multiset.countP (fun x => x ≤ d) s - k
```

### `DPTheory.ThresholdsVC1.depth_counts_ext` (`theorem`, L3946)

```lean
theorem DPTheory.ThresholdsVC1.depth_counts_ext :
∀ {H : ℕ} {a b : Multiset (Fin (H + 1))},
  (∀ (d : Fin (H + 1)), Multiset.countP (fun x => d ≤ x) a = Multiset.countP (fun x => d ≤ x) b) →
    a = b
```

### `DPTheory.ThresholdsVC1.path_parent` (`theorem`, L3970)

```lean
theorem DPTheory.ThresholdsVC1.path_parent :
∀ {M : ℕ} (s : Multiset (Fin (M + 1))) (d : ℕ),
  DPTheory.ThresholdsVC1.pathAddr s (d + 1) / 2 = DPTheory.ThresholdsVC1.pathAddr s d
```

### `DPTheory.ThresholdsVC1.addr_parent` (`theorem`, L3976)

```lean
theorem DPTheory.ThresholdsVC1.addr_parent :
∀ {M : ℕ} (x : Fin (M + 1)) {d : ℕ},
  d < DPTheory.ThresholdsVC1.treeHeight M →
    ↑x / 2 ^ (DPTheory.ThresholdsVC1.treeHeight M - (d + 1)) / 2 =
      ↑x / 2 ^ (DPTheory.ThresholdsVC1.treeHeight M - d)
```

### `DPTheory.ThresholdsVC1.path_prefix` (`theorem`, L3980)

```lean
theorem DPTheory.ThresholdsVC1.path_prefix :
∀ {M : ℕ} (s : Multiset (Fin (M + 1))) (x : Fin (M + 1)) {i j : ℕ},
  i ≤ j →
    j ≤ DPTheory.ThresholdsVC1.treeHeight M →
      ↑x / 2 ^ (DPTheory.ThresholdsVC1.treeHeight M - j) = DPTheory.ThresholdsVC1.pathAddr s j →
        ↑x / 2 ^ (DPTheory.ThresholdsVC1.treeHeight M - i) = DPTheory.ThresholdsVC1.pathAddr s i
```

### `DPTheory.ThresholdsVC1.branchDepth_ge` (`theorem`, L3990)

```lean
theorem DPTheory.ThresholdsVC1.branchDepth_ge :
∀ {M : ℕ} (s : Multiset (Fin (M + 1))) (x : Fin (M + 1))
  (d : Fin (DPTheory.ThresholdsVC1.treeHeight M + 1)),
  d ≤ DPTheory.ThresholdsVC1.branchDepth s x ↔
    ↑x / 2 ^ (DPTheory.ThresholdsVC1.treeHeight M - ↑d) = DPTheory.ThresholdsVC1.pathAddr s ↑d
```

### `DPTheory.ThresholdsVC1.along_count` (`theorem`, L4006)

```lean
theorem DPTheory.ThresholdsVC1.along_count :
∀ {M : ℕ} (s p : Multiset (Fin (M + 1))) (t : ℕ)
  (d : Fin (DPTheory.ThresholdsVC1.treeHeight M + 1)),
  Multiset.countP (fun x => d ≤ x)
      (have this := DPTheory.ThresholdsVC1.along t s p;
      this) =
    DPTheory.ThresholdsVC1.nodeMass s (↑d) (DPTheory.ThresholdsVC1.pathAddr p ↑d) - 2 * t
```

### `DPTheory.ThresholdsVC1.split_lt` (`theorem`, L4015)

```lean
theorem DPTheory.ThresholdsVC1.split_lt :
∀ {M t : ℕ} {a : Multiset (Fin (M + 1))},
  DPTheory.ThresholdsVC1.heavyScore a < t →
    ∀ {d v : ℕ},
      d < DPTheory.ThresholdsVC1.treeHeight M → DPTheory.ThresholdsVC1.splitMass a d v < t
```

### `DPTheory.ThresholdsVC1.path_forced` (`theorem`, L4030)

```lean
theorem DPTheory.ThresholdsVC1.path_forced :
∀ {M t : ℕ} {a : Multiset (Fin (M + 1))},
  DPTheory.ThresholdsVC1.heavyScore a < t →
    ∀ {d v : ℕ},
      d < DPTheory.ThresholdsVC1.treeHeight M →
        v / 2 = DPTheory.ThresholdsVC1.pathAddr a d →
          t ≤ DPTheory.ThresholdsVC1.nodeMass a (d + 1) v →
            DPTheory.ThresholdsVC1.pathAddr a (d + 1) = v
```

### `DPTheory.ThresholdsVC1.path_agree` (`theorem`, L4040)

```lean
theorem DPTheory.ThresholdsVC1.path_agree :
∀ {M t : ℕ} {a b : Multiset (Fin (M + 1))} (p : Multiset (Fin (M + 1))),
  DPTheory.AddRemoveAdj a b →
    DPTheory.ThresholdsVC1.heavyScore b < t →
      ∀ {d : ℕ},
        d ≤ DPTheory.ThresholdsVC1.treeHeight M →
          2 * t < DPTheory.ThresholdsVC1.nodeMass a d (DPTheory.ThresholdsVC1.pathAddr p d) →
            DPTheory.ThresholdsVC1.pathAddr b d = DPTheory.ThresholdsVC1.pathAddr p d
```

### `DPTheory.ThresholdsVC1.depth_path_invariant` (`theorem`, L4060)

```lean
theorem DPTheory.ThresholdsVC1.depth_path_invariant :
∀ {M t : ℕ} {a b : Multiset (Fin (M + 1))},
  DPTheory.AddRemoveAdj a b →
    DPTheory.ThresholdsVC1.heavyScore a < t →
      DPTheory.ThresholdsVC1.heavyScore b < t →
        DPTheory.ThresholdsVC1.depthInput t a = DPTheory.ThresholdsVC1.along t a b
```

### `DPTheory.ThresholdsVC1.interior_path_agree` (`theorem`, L4076)

```lean
theorem DPTheory.ThresholdsVC1.interior_path_agree :
∀ {M t : ℕ} {a b : Multiset (Fin (M + 1))},
  DPTheory.AddRemoveAdj a b →
    DPTheory.ThresholdsVC1.heavyScore b < t →
      ∀ {d : Fin (DPTheory.ThresholdsVC1.treeHeight M + 1)},
        DPTheory.ThresholdsVC1.BagInterior (DPTheory.ThresholdsVC1.depthInput t a) d →
          DPTheory.ThresholdsVC1.pathAddr a ↑d = DPTheory.ThresholdsVC1.pathAddr b ↑d
```

### `DPTheory.ThresholdsVC1.depth_stability` (`theorem`, L4083)

```lean
theorem DPTheory.ThresholdsVC1.depth_stability :
∀ {M t : ℕ} {a b : Multiset (Fin (M + 1))},
  DPTheory.AddRemoveAdj a b →
    DPTheory.ThresholdsVC1.heavyScore a < t →
      DPTheory.ThresholdsVC1.heavyScore b < t →
        2 * t ≤ a.card →
          2 * t ≤ b.card →
            DPTheory.AddRemoveAdj (DPTheory.ThresholdsVC1.depthInput t a)
                (DPTheory.ThresholdsVC1.depthInput t b) ∧
              ∀ (d : Fin (DPTheory.ThresholdsVC1.treeHeight M + 1)),
                DPTheory.ThresholdsVC1.BagInterior (DPTheory.ThresholdsVC1.depthInput t a) d ∨
                    DPTheory.ThresholdsVC1.BagInterior (DPTheory.ThresholdsVC1.depthInput t b) d →
                  DPTheory.ThresholdsVC1.pathAddr a ↑d = DPTheory.ThresholdsVC1.pathAddr b ↑d
```

### `DPTheory.ThresholdsVC1.addr_bounds` (`theorem`, L4108)

```lean
theorem DPTheory.ThresholdsVC1.addr_bounds :
∀ {x w v : ℕ}, 0 < w → x / w = v → v * w ≤ x ∧ x < (v + 1) * w
```

### `DPTheory.ThresholdsVC1.middle_interior` (`theorem`, L4112)

```lean
theorem DPTheory.ThresholdsVC1.middle_interior :
∀ {M : ℕ} {a : Multiset (Fin (M + 1))} {d v : ℕ},
  0 < DPTheory.ThresholdsVC1.splitMass a d v →
    DPTheory.ThresholdsVC1.BagInterior a (DPTheory.ThresholdsVC1.middleLeaf M d v)
```

### `DPTheory.ThresholdsVC1.depth_record` (`theorem`, L4130)

```lean
theorem DPTheory.ThresholdsVC1.depth_record :
∀ {M t : ℕ} {a : Multiset (Fin (M + 1))} {d : Fin (DPTheory.ThresholdsVC1.treeHeight M + 1)},
  d ∈ DPTheory.ThresholdsVC1.depthInput t a → ∃ x ∈ a, DPTheory.ThresholdsVC1.branchDepth a x = d
```

### `DPTheory.ThresholdsVC1.split_at_branch` (`theorem`, L4135)

```lean
theorem DPTheory.ThresholdsVC1.split_at_branch :
∀ {M : ℕ} {a : Multiset (Fin (M + 1))} {d : Fin (DPTheory.ThresholdsVC1.treeHeight M + 1)},
  ↑d < DPTheory.ThresholdsVC1.treeHeight M →
    ∀ {x : Fin (M + 1)},
      x ∈ a →
        DPTheory.ThresholdsVC1.branchDepth a x = d →
          0 < DPTheory.ThresholdsVC1.splitMass a (↑d) (DPTheory.ThresholdsVC1.pathAddr a ↑d)
```

### `DPTheory.ThresholdsVC1.lift_candidate` (`theorem`, L4152)

```lean
theorem DPTheory.ThresholdsVC1.lift_candidate :
∀ {M t : ℕ} {a : Multiset (Fin (M + 1))} {d : Fin (DPTheory.ThresholdsVC1.treeHeight M + 1)},
  DPTheory.ThresholdsVC1.BagInterior (DPTheory.ThresholdsVC1.depthInput t a) d →
    ∃ i, DPTheory.ThresholdsVC1.BagInterior a (DPTheory.ThresholdsVC1.liftLeaf a d i)
```

### `DPTheory.ThresholdsVC1.scoring_lower` (`theorem`, L4182)

```lean
theorem DPTheory.ThresholdsVC1.scoring_lower :
∀ {M t : ℕ} {s : Multiset (Fin (M + 1))} {j k : ℕ},
  2 * t + j ≤ s.card →
    ∀ {z : Fin (M + 1)},
      DPTheory.ThresholdsVC1.BagInterior (DPTheory.ThresholdsVC1.coreRows t j k s) z →
        ↑t ≤ DPTheory.ThresholdsVC1.bagScore (DPTheory.ThresholdsVC1.scoringRows t j s) z
```

### `DPTheory.ThresholdsVC1.bind_bound` (`theorem`, L4212)

```lean
theorem DPTheory.ThresholdsVC1.bind_bound :
∀ {X Y : Type} [inst : MeasurableSpace Y] [MeasurableSingletonClass Y] [Finite Y] (p : PMF X)
  (f : X → PMF Y) (E : Set Y) {c : ENNReal},
  (∀ (x : X), (f x).toMeasure E ≤ c) → (p.bind f).toMeasure E ≤ c
```

### `DPTheory.ThresholdsVC1.bind_bad` (`theorem`, L4220)

```lean
theorem DPTheory.ThresholdsVC1.bind_bad :
∀ {X Y : Type} [inst : MeasurableSpace Y] [MeasurableSingletonClass Y] [Finite Y]
  [inst_3 : MeasurableSpace X] [MeasurableSingletonClass X] [Finite X] (p : PMF X) (f : X → PMF Y)
  (E : Set Y) (B : Set X) {c : ENNReal},
  (∀ x ∉ B, (f x).toMeasure E ≤ c) → (p.bind f).toMeasure E ≤ p.toMeasure B + c
```

### `DPTheory.ThresholdsVC1.core_sub` (`theorem`, L4242)

```lean
theorem DPTheory.ThresholdsVC1.core_sub :
∀ {M : ℕ} (s : Multiset (Fin (M + 1))) (t j k : ℕ), DPTheory.ThresholdsVC1.coreRows t j k s ≤ s
```

### `DPTheory.ThresholdsVC1.scoring_sub` (`theorem`, L4246)

```lean
theorem DPTheory.ThresholdsVC1.scoring_sub :
∀ {M : ℕ} (s : Multiset (Fin (M + 1))) (t j : ℕ), DPTheory.ThresholdsVC1.scoringRows t j s ≤ s
```

### `DPTheory.ThresholdsVC1.interior_mono` (`theorem`, L4252)

```lean
theorem DPTheory.ThresholdsVC1.interior_mono :
∀ {M : ℕ} {a s : Multiset (Fin (M + 1))},
  a ≤ s →
    ∀ {z : Fin (M + 1)},
      DPTheory.ThresholdsVC1.BagInterior a z → DPTheory.ThresholdsVC1.BagInterior s z
```

### `DPTheory.ThresholdsVC1.heavyDraw_exact` (`theorem`, L4256)

```lean
theorem DPTheory.ThresholdsVC1.heavyDraw_exact :
∀ {M : ℕ} {a s : Multiset (Fin (M + 1))} (b : ℝ),
  0 < DPTheory.ThresholdsVC1.heavyScore a →
    a ≤ s →
      (DPTheory.ThresholdsVC1.heavyDraw b a).toMeasure
          {z | ¬DPTheory.ThresholdsVC1.BagInterior s z} =
        0
```

### `DPTheory.ThresholdsVC1.liftDraw_tail` (`theorem`, L4270)

```lean
theorem DPTheory.ThresholdsVC1.liftDraw_tail :
∀ {M t : ℕ} {s : Multiset (Fin (M + 1))} {b : ℝ},
  0 ≤ b →
    ∀ {j k : ℕ},
      2 * t + j ≤ s.card →
        ∀ {d : Fin (DPTheory.ThresholdsVC1.treeHeight M + 1)},
          DPTheory.ThresholdsVC1.BagInterior
              (DPTheory.ThresholdsVC1.depthInput t (DPTheory.ThresholdsVC1.coreRows t j k s)) d →
            (DPTheory.ThresholdsVC1.liftDraw b (DPTheory.ThresholdsVC1.coreRows t j k s)
                    (DPTheory.ThresholdsVC1.scoringRows t j s) d).toMeasure
                {z | ¬DPTheory.ThresholdsVC1.BagInterior s z} ≤
              ENNReal.ofReal (3 * Real.exp (-(b * ↑t)))
```

### `DPTheory.ThresholdsVC1.runIP_tail` (`theorem`, L4305)

```lean
theorem DPTheory.ThresholdsVC1.runIP_tail :
∀ {n M D t : ℕ} {b : ℝ},
  0 ≤ b →
    ∀ (T : DPTheory.ThresholdsVC1.StopTable D n),
      DPTheory.ThresholdsVC1.safeStops T →
        ∀ (s : Multiset (Fin (M + 1))),
          DPTheory.ThresholdsVC1.shrink^[D] (M + 1) ≤ 8 →
            (8 * D + 2) * t ≤ s.card →
              (DPTheory.ThresholdsVC1.runIP b t n D M T s).toMeasure
                  {z | ¬DPTheory.ThresholdsVC1.BagInterior s z} ≤
                ENNReal.ofReal ((8 + 3 * ↑D) * Real.exp (-(b * ↑t)))
```

### `DPTheory.ThresholdsVC1.laplace_central` (`theorem`, L4360)

```lean
theorem DPTheory.ThresholdsVC1.laplace_central :
∀ {b u r : ℝ},
  0 < b →
    0 ≤ r →
      Real.exp (-(b * r)) / 2 ≤ u →
        u ≤ 1 - Real.exp (-(b * r)) / 2 →
          -r ≤ DPTheory.ThresholdsVC1.laplaceQuantile b u ∧
            DPTheory.ThresholdsVC1.laplaceQuantile b u ≤ r
```

### `DPTheory.ThresholdsVC1.unit_tails` (`theorem`, L4378)

```lean
theorem DPTheory.ThresholdsVC1.unit_tails :
∀ {q : ℝ},
  0 ≤ q →
    (MeasureTheory.volume.restrict (Set.Icc 0 1)) (Set.Icc q (1 - q))ᶜ ≤ ENNReal.ofReal (2 * q)
```

### `DPTheory.ThresholdsVC1.stopLaw_tail` (`theorem`, L4390)

```lean
theorem DPTheory.ThresholdsVC1.stopLaw_tail :
∀ (D n : ℕ) {b : ℝ} {t : ℕ},
  0 < b →
    0 < t →
      (DPTheory.ThresholdsVC1.stopLaw D n t b).toMeasure {T | ¬DPTheory.ThresholdsVC1.safeStops T} ≤
        ENNReal.ofReal ((↑D + 1) * Real.exp (-(b * (↑t / 4))))
```

### `DPTheory.ThresholdsVC1.recIP_tail` (`theorem`, L4434)

```lean
theorem DPTheory.ThresholdsVC1.recIP_tail :
∀ {M t : ℕ} {b : ℝ},
  0 < b →
    0 < t →
      ∀ (s : Multiset (Fin (M + 1))),
        (8 * DPTheory.ThresholdsVC1.depth (M + 1) + 2) * t ≤ s.card →
          (DPTheory.ThresholdsVC1.recIP b t s).toMeasure
              {z | ¬DPTheory.ThresholdsVC1.BagInterior s z} ≤
            ENNReal.ofReal
              ((9 + 4 * ↑(DPTheory.ThresholdsVC1.depth (M + 1))) * Real.exp (-(b * (↑t / 4))))
```

### `DPTheory.ThresholdsVC1.recIP_scheduled_accuracy` (`theorem`, L4455)

```lean
theorem DPTheory.ThresholdsVC1.recIP_scheduled_accuracy :
∀ {ε δ β : ℝ} {M : ℕ},
  0 < ε →
    ε ≤ 1 →
      0 < δ →
        0 < β →
          β ≤ 1 →
            ∀ (s : Multiset (Fin (M + 1))),
              DPTheory.ThresholdsVC1.scheduledRows (M + 1) ε δ β ≤ s.card →
                (DPTheory.ThresholdsVC1.recIP (ε / 40)
                        (DPTheory.ThresholdsVC1.blockSize (M + 1) ε δ β) s).toMeasure
                    {z | ¬DPTheory.ThresholdsVC1.BagInterior s z} ≤
                  ENNReal.ofReal β
```

### `DPTheory.ThresholdsVC1.recIP_rows_accuracy` (`theorem`, L4498)

```lean
theorem DPTheory.ThresholdsVC1.recIP_rows_accuracy :
∀ {n N : ℕ} {ε δ β : ℝ},
  0 < ε →
    ε ≤ 1 →
      0 < δ →
        0 < β →
          β ≤ 1 →
            DPTheory.ThresholdsVC1.scheduledRows (N + 1) ε δ β ≤ n →
              DPTheory.ThresholdsVC1.IPAcc
                (fun x =>
                  (DPTheory.ThresholdsVC1.recIP (ε / 40)
                      (DPTheory.ThresholdsVC1.blockSize (N + 1) ε δ β)
                      (DPTheory.ThresholdsVC1.rows x)).toMeasure)
                β
```

### `DPTheory.ThresholdsVC1.recIP_threshold_pac` (`theorem`, L4510)

```lean
theorem DPTheory.ThresholdsVC1.recIP_threshold_pac :
∀ {n N : ℕ} {ε δ β α : ℝ} {r : ℕ},
  0 < ε →
    ε ≤ 1 →
      0 < δ →
        0 < β →
          β ≤ 1 →
            0 ≤ α →
              DPTheory.ThresholdsVC1.scheduledRows (N + 1) ε δ β ≤ r + r →
                DPTheory.ThresholdsVC1.PAC DPTheory.ThresholdsVC1.threshold
                  (DPTheory.ThresholdsVC1.fromIP r
                    (DPTheory.ThresholdsVC1.recIP (ε / 40)
                      (DPTheory.ThresholdsVC1.blockSize (N + 1) ε δ β)))
                  α (β + 2 * Real.exp (↑r - ↑n * (1 - Real.exp (-1)) * α))
```

### `DPTheory.ThresholdsVC1.shiftBuffer_step` (`theorem`, L4528)

```lean
theorem DPTheory.ThresholdsVC1.shiftBuffer_step :
∀ {X : Type} [inst : LinearOrder X] {t : ℕ} {s u : Multiset X},
  DPTheory.AddRemoveAdj s u →
    3 * t ≤ s.card →
      3 * t ≤ u.card →
        ∀ (j : Fin (2 * t + 1)),
          0 < ↑j →
            ↑j < 2 * t →
              have i := DPTheory.ThresholdsVC1.shiftBuffer s u j;
              DPTheory.ThresholdsVC1.shiftBuffer u s i = j ∧
                ↑i ≤ ↑j + 1 ∧
                  ↑j ≤ ↑i + 1 ∧
                    (i = j ∧
                        DPTheory.ThresholdsVC1.firstRanks t s =
                            DPTheory.ThresholdsVC1.firstRanks t u ∧
                          DPTheory.AddRemoveAdj (DPTheory.ThresholdsVC1.discard (t + ↑j) s)
                            (DPTheory.ThresholdsVC1.discard (t + ↑i) u) ∨
                      DPTheory.ThresholdsVC1.RankAdj (DPTheory.ThresholdsVC1.firstRanks t s)
                          (DPTheory.ThresholdsVC1.firstRanks t u) ∧
                        DPTheory.ThresholdsVC1.discard (t + ↑j) s =
                          DPTheory.ThresholdsVC1.discard (t + ↑i) u)
```

### `DPTheory.ThresholdsVC1.shiftCuts_self` (`theorem`, L4589)

```lean
theorem DPTheory.ThresholdsVC1.shiftCuts_self :
∀ {M t : ℕ} (s : Multiset (Fin (M + 1))) (c : DPTheory.ThresholdsVC1.Cuts t),
  DPTheory.ThresholdsVC1.shiftCuts s s c = c
```

### `DPTheory.ThresholdsVC1.joint_buffer_sync` (`theorem`, L4598)

```lean
theorem DPTheory.ThresholdsVC1.joint_buffer_sync :
∀ {M t : ℕ} {s u : Multiset (Fin (M + 1))} {b : ℝ},
  0 ≤ b →
    DPTheory.AddRemoveAdj s u →
      6 * t ≤ s.card →
        6 * t ≤ u.card →
          ∀ {c : DPTheory.ThresholdsVC1.Cuts t},
            DPTheory.ThresholdsVC1.insideCuts c →
              have e := DPTheory.ThresholdsVC1.shiftCuts s u c;
              DPTheory.ThresholdsVC1.shiftCuts u s e = c ∧
                (e = c ∧
                    DPTheory.ThresholdsVC1.cutScores s c = DPTheory.ThresholdsVC1.cutScores u e ∧
                      DPTheory.AddRemoveAdj (DPTheory.ThresholdsVC1.cutCore s c)
                        (DPTheory.ThresholdsVC1.cutCore u e) ∨
                  DPTheory.ThresholdsVC1.cutWeight b c ≤
                      ENNReal.ofReal (Real.exp b) * DPTheory.ThresholdsVC1.cutWeight b e ∧
                    DPTheory.ThresholdsVC1.RankAdj (DPTheory.ThresholdsVC1.cutScores s c)
                        (DPTheory.ThresholdsVC1.cutScores u e) ∧
                      DPTheory.ThresholdsVC1.cutCore s c = DPTheory.ThresholdsVC1.cutCore u e)
```

### `DPTheory.ThresholdsVC1.shiftTrace_self` (`theorem`, L4695)

```lean
theorem DPTheory.ThresholdsVC1.shiftTrace_self :
∀ {M t : ℕ} (s : Multiset (Fin (M + 1))) (cs : List (DPTheory.ThresholdsVC1.Cuts t)),
  DPTheory.ThresholdsVC1.shiftTrace s s cs = cs
```

### `DPTheory.ThresholdsVC1.traceWeight_cons` (`theorem`, L4701)

```lean
theorem DPTheory.ThresholdsVC1.traceWeight_cons :
∀ {t : ℕ} (b : ℝ) (c : DPTheory.ThresholdsVC1.Cuts t) (cs : List (DPTheory.ThresholdsVC1.Cuts t)),
  DPTheory.ThresholdsVC1.traceWeight b (c :: cs) =
    DPTheory.ThresholdsVC1.cutWeight b c * DPTheory.ThresholdsVC1.traceWeight b cs
```

### `DPTheory.ThresholdsVC1.traceWeight_relax` (`theorem`, L4705)

```lean
theorem DPTheory.ThresholdsVC1.traceWeight_relax :
∀ {b : ℝ}, 0 ≤ b → ∀ (x : ENNReal), x ≤ ENNReal.ofReal (Real.exp b) * x
```

### `DPTheory.ThresholdsVC1.buffer_trajectory` (`theorem`, L4709)

```lean
theorem DPTheory.ThresholdsVC1.buffer_trajectory :
∀ {M t : ℕ} {s u : Multiset (Fin (M + 1))} {b : ℝ},
  0 ≤ b →
    DPTheory.AddRemoveAdj s u →
      ∀ (cs : List (DPTheory.ThresholdsVC1.Cuts t)),
        (8 * cs.length + 2) * t ≤ s.card →
          (8 * cs.length + 2) * t ≤ u.card →
            DPTheory.ThresholdsVC1.lightPrefix s cs →
              have es := DPTheory.ThresholdsVC1.shiftTrace s u cs;
              DPTheory.ThresholdsVC1.shiftTrace u s es = cs ∧
                DPTheory.ThresholdsVC1.alignedTrace s u cs es ∧
                  DPTheory.ThresholdsVC1.traceWeight b cs ≤
                    ENNReal.ofReal (Real.exp b) * DPTheory.ThresholdsVC1.traceWeight b es
```

### `DPTheory.ThresholdsVC1.shiftStop_injective` (`theorem`, L4784)

```lean
theorem DPTheory.ThresholdsVC1.shiftStop_injective :
∀ (heavy : Bool) (l : ℕ), Function.Injective (DPTheory.ThresholdsVC1.shiftStop heavy l)
```

### `DPTheory.ThresholdsVC1.aligned_stops` (`theorem`, L4792)

```lean
theorem DPTheory.ThresholdsVC1.aligned_stops :
∀ {M t : ℕ} {s u : Multiset (Fin (M + 1))} {cs es : List (DPTheory.ThresholdsVC1.Cuts t)},
  DPTheory.ThresholdsVC1.alignedTrace s u cs es →
    ∀ {heavy : Bool} {R : ℝ} {Z : ℕ → ℝ},
      DPTheory.ThresholdsVC1.followsStops heavy R s cs Z →
        DPTheory.ThresholdsVC1.followsStops heavy (R + 1) u es
          (DPTheory.ThresholdsVC1.shiftStop heavy cs.length Z)
```

### `DPTheory.ThresholdsVC1.light_of_stops` (`theorem`, L4829)

```lean
theorem DPTheory.ThresholdsVC1.light_of_stops :
∀ {M t : ℕ} {s : Multiset (Fin (M + 1))} {cs : List (DPTheory.ThresholdsVC1.Cuts t)} {heavy : Bool}
  {R : ℝ} {Z : ℕ → ℝ},
  8 ≤ t →
    (∀ c ∈ cs, DPTheory.ThresholdsVC1.insideCuts c) →
      R ≤ ↑t / 16 →
        (∀ i < cs.length, -↑t / 16 ≤ Z i) →
          DPTheory.ThresholdsVC1.followsStops heavy R s cs Z →
            DPTheory.ThresholdsVC1.lightPrefix s cs
```

### `DPTheory.ThresholdsVC1.stopping_trajectory` (`theorem`, L4849)

```lean
theorem DPTheory.ThresholdsVC1.stopping_trajectory :
∀ {M t : ℕ} {s u : Multiset (Fin (M + 1))} {b : ℝ},
  0 ≤ b →
    DPTheory.AddRemoveAdj s u →
      ∀ (cs : List (DPTheory.ThresholdsVC1.Cuts t)),
        (8 * cs.length + 2) * t ≤ s.card →
          (8 * cs.length + 2) * t ≤ u.card →
            ∀ {heavy : Bool} {R : ℝ} {Z : ℕ → ℝ},
              8 ≤ t →
                (∀ c ∈ cs, DPTheory.ThresholdsVC1.insideCuts c) →
                  R ≤ ↑t / 16 →
                    (∀ i < cs.length, -↑t / 16 ≤ Z i) →
                      DPTheory.ThresholdsVC1.followsStops heavy R s cs Z →
                        have es := DPTheory.ThresholdsVC1.shiftTrace s u cs;
                        DPTheory.ThresholdsVC1.shiftTrace u s es = cs ∧
                          DPTheory.ThresholdsVC1.alignedTrace s u cs es ∧
                            DPTheory.ThresholdsVC1.traceWeight b cs ≤
                                ENNReal.ofReal (Real.exp b) *
                                  DPTheory.ThresholdsVC1.traceWeight b es ∧
                              DPTheory.ThresholdsVC1.followsStops heavy (R + 1) u es
                                (DPTheory.ThresholdsVC1.shiftStop heavy cs.length Z)
```

### `DPTheory.ThresholdsVC1.bagScore_rank` (`theorem`, L4867)

```lean
theorem DPTheory.ThresholdsVC1.bagScore_rank :
∀ {M : ℕ} {s u : Multiset (Fin (M + 1))},
  DPTheory.ThresholdsVC1.RankAdj s u →
    ∀ (z : Fin (M + 1)),
      |DPTheory.ThresholdsVC1.bagScore s z - DPTheory.ThresholdsVC1.bagScore u z| ≤ 1
```

### `DPTheory.ThresholdsVC1.liftDraw_private` (`theorem`, L4877)

```lean
theorem DPTheory.ThresholdsVC1.liftDraw_private :
∀ {M : ℕ} {a a' s u : Multiset (Fin (M + 1))} {b : ℝ},
  0 ≤ b →
    DPTheory.ThresholdsVC1.RankAdj s u →
      ∀ (d : Fin (DPTheory.ThresholdsVC1.treeHeight M + 1)),
        DPTheory.ThresholdsVC1.liftLeaf a d = DPTheory.ThresholdsVC1.liftLeaf a' d →
          ∀ (E : Set (Fin (M + 1))),
            (DPTheory.ThresholdsVC1.liftDraw b a s d).toMeasure E ≤
              ENNReal.ofReal (Real.exp (2 * b)) *
                (DPTheory.ThresholdsVC1.liftDraw b a' u d).toMeasure E
```

### `DPTheory.ThresholdsVC1.liftDraw_stable` (`theorem`, L4898)

```lean
theorem DPTheory.ThresholdsVC1.liftDraw_stable :
∀ {M : ℕ} {a a' s : Multiset (Fin (M + 1))} {b : ℝ} {t : ℕ},
  DPTheory.AddRemoveAdj a a' →
    DPTheory.ThresholdsVC1.heavyScore a' < t →
      ∀ {d : Fin (DPTheory.ThresholdsVC1.treeHeight M + 1)},
        DPTheory.ThresholdsVC1.BagInterior (DPTheory.ThresholdsVC1.depthInput t a) d →
          DPTheory.ThresholdsVC1.liftDraw b a s d = DPTheory.ThresholdsVC1.liftDraw b a' s d
```

### `DPTheory.ThresholdsVC1.nodeQuality_change` (`theorem`, L4912)

```lean
theorem DPTheory.ThresholdsVC1.nodeQuality_change :
∀ {M : ℕ} {a a' : Multiset (Fin (M + 1))},
  DPTheory.AddRemoveAdj a a' →
    ∀ (v : DPTheory.ThresholdsVC1.NodeAddr M),
      DPTheory.ThresholdsVC1.nodeQuality a v ≤ DPTheory.ThresholdsVC1.nodeQuality a' v + 1
```

### `DPTheory.ThresholdsVC1.occupied_neighbor` (`theorem`, L4919)

```lean
theorem DPTheory.ThresholdsVC1.occupied_neighbor :
∀ {M : ℕ} {a a' : Multiset (Fin (M + 1))},
  DPTheory.AddRemoveAdj a a' →
    ∀ (v : DPTheory.ThresholdsVC1.Occupied a),
      2 ≤ DPTheory.ThresholdsVC1.nodeQuality a ↑v → 0 < DPTheory.ThresholdsVC1.nodeQuality a' ↑v
```

### `DPTheory.ThresholdsVC1.common_ancestor` (`theorem`, L4928)

```lean
theorem DPTheory.ThresholdsVC1.common_ancestor :
∀ {M : ℕ} {x y : Fin (M + 1)} {i j : ℕ},
  i ≤ j →
    j ≤ DPTheory.ThresholdsVC1.treeHeight M →
      ↑x / 2 ^ (DPTheory.ThresholdsVC1.treeHeight M - j) =
          ↑y / 2 ^ (DPTheory.ThresholdsVC1.treeHeight M - j) →
        ↑x / 2 ^ (DPTheory.ThresholdsVC1.treeHeight M - i) =
          ↑y / 2 ^ (DPTheory.ThresholdsVC1.treeHeight M - i)
```

### `DPTheory.ThresholdsVC1.straddles_depth` (`theorem`, L4938)

```lean
theorem DPTheory.ThresholdsVC1.straddles_depth :
∀ {M : ℕ} {x y : Fin (M + 1)} {v w : DPTheory.ThresholdsVC1.NodeAddr M},
  DPTheory.ThresholdsVC1.straddles v x y → DPTheory.ThresholdsVC1.straddles w x y → ↑w.1 ≤ ↑v.1
```

### `DPTheory.ThresholdsVC1.occupied_card` (`theorem`, L4948)

```lean
theorem DPTheory.ThresholdsVC1.occupied_card :
∀ {M : ℕ} (s : Multiset (Fin (M + 1))),
  Fintype.card (DPTheory.ThresholdsVC1.Occupied s) ≤ s.card ^ 2
```

### `DPTheory.ThresholdsVC1.heavyIndex_tail` (`theorem`, L4975)

```lean
theorem DPTheory.ThresholdsVC1.heavyIndex_tail :
∀ {M : ℕ} {b : ℝ},
  0 ≤ b →
    ∀ (s : Multiset (Fin (M + 1))) [inst : Nonempty (DPTheory.ThresholdsVC1.Occupied s)],
      (DPTheory.ThresholdsVC1.heavyIndexLaw b s).toMeasure
          {v | DPTheory.ThresholdsVC1.nodeQuality s ↑v ≤ 1} ≤
        ENNReal.ofReal (↑s.card ^ 2 * Real.exp (b * (1 - ↑(DPTheory.ThresholdsVC1.heavyScore s))))
```

### `DPTheory.ThresholdsVC1.heavy_atom` (`theorem`, L5017)

```lean
theorem DPTheory.ThresholdsVC1.heavy_atom :
∀ {M : ℕ} {a a' : Multiset (Fin (M + 1))} {b : ℝ}
  [inst : Nonempty (DPTheory.ThresholdsVC1.Occupied a)]
  [inst_1 : Nonempty (DPTheory.ThresholdsVC1.Occupied a')],
  0 ≤ b →
    DPTheory.AddRemoveAdj a a' →
      ∀ (v : DPTheory.ThresholdsVC1.Occupied a) (w : DPTheory.ThresholdsVC1.Occupied a'),
        ↑v = ↑w →
          (DPTheory.ThresholdsVC1.heavyIndexLaw b a) v ≤
            DPTheory.ThresholdsVC1.heavyFactor b a a' *
              (DPTheory.ThresholdsVC1.heavyIndexLaw b a') w
```

### `DPTheory.ThresholdsVC1.heavy_good` (`theorem`, L5035)

```lean
theorem DPTheory.ThresholdsVC1.heavy_good :
∀ {M : ℕ} {a a' : Multiset (Fin (M + 1))} {b : ℝ}
  [inst : Nonempty (DPTheory.ThresholdsVC1.Occupied a)]
  [inst_1 : Nonempty (DPTheory.ThresholdsVC1.Occupied a')],
  0 ≤ b →
    DPTheory.AddRemoveAdj a a' →
      ∀ (E : Set (DPTheory.ThresholdsVC1.NodeAddr M)),
        (DPTheory.ThresholdsVC1.heavyIndexLaw b a).toMeasure
            {v | ↑v ∈ E ∧ 2 ≤ DPTheory.ThresholdsVC1.nodeQuality a ↑v} ≤
          DPTheory.ThresholdsVC1.heavyFactor b a a' *
            (DPTheory.ThresholdsVC1.heavyIndexLaw b a').toMeasure {w | ↑w ∈ E}
```

### `DPTheory.ThresholdsVC1.heavy_split` (`theorem`, L5055)

```lean
theorem DPTheory.ThresholdsVC1.heavy_split :
∀ {M : ℕ} {a : Multiset (Fin (M + 1))} {b : ℝ}
  [inst : Nonempty (DPTheory.ThresholdsVC1.Occupied a)],
  0 ≤ b →
    ∀ (E : Set (DPTheory.ThresholdsVC1.NodeAddr M)),
      (DPTheory.ThresholdsVC1.heavyIndexLaw b a).toMeasure {v | ↑v ∈ E} ≤
        (DPTheory.ThresholdsVC1.heavyIndexLaw b a).toMeasure
            {v | ↑v ∈ E ∧ 2 ≤ DPTheory.ThresholdsVC1.nodeQuality a ↑v} +
          ENNReal.ofReal (DPTheory.ThresholdsVC1.heavyBad b a)
```

### `DPTheory.ThresholdsVC1.heavyIndex_private` (`theorem`, L5066)

```lean
theorem DPTheory.ThresholdsVC1.heavyIndex_private :
∀ {M : ℕ} {a a' : Multiset (Fin (M + 1))} {b : ℝ}
  [inst : Nonempty (DPTheory.ThresholdsVC1.Occupied a)]
  [inst_1 : Nonempty (DPTheory.ThresholdsVC1.Occupied a')],
  0 ≤ b →
    DPTheory.AddRemoveAdj a a' →
      ∀ (E : Set (DPTheory.ThresholdsVC1.NodeAddr M)),
        (DPTheory.ThresholdsVC1.heavyIndexLaw b a).toMeasure {v | ↑v ∈ E} ≤
          ENNReal.ofReal (Real.exp (2 * b)) *
              (DPTheory.ThresholdsVC1.heavyIndexLaw b a').toMeasure {w | ↑w ∈ E} +
            ENNReal.ofReal
              (DPTheory.ThresholdsVC1.heavyBad b a + DPTheory.ThresholdsVC1.heavyBad b a')
```

### `DPTheory.ThresholdsVC1.occupied_nonempty` (`theorem`, L5104)

```lean
theorem DPTheory.ThresholdsVC1.occupied_nonempty :
∀ {M : ℕ} {a : Multiset (Fin (M + 1))},
  0 < DPTheory.ThresholdsVC1.heavyScore a → Nonempty (DPTheory.ThresholdsVC1.Occupied a)
```

### `DPTheory.ThresholdsVC1.heavyDraw_law` (`theorem`, L5108)

```lean
theorem DPTheory.ThresholdsVC1.heavyDraw_law :
∀ {M : ℕ} (b : ℝ) (s : Multiset (Fin (M + 1))) [h : Nonempty (DPTheory.ThresholdsVC1.Occupied s)],
  DPTheory.ThresholdsVC1.heavyDraw b s =
    PMF.map (fun v => DPTheory.ThresholdsVC1.middleLeaf M ↑(↑v).1 ↑(↑v).2)
      (DPTheory.ThresholdsVC1.heavyIndexLaw b s)
```

### `DPTheory.ThresholdsVC1.heavyDraw_private` (`theorem`, L5115)

```lean
theorem DPTheory.ThresholdsVC1.heavyDraw_private :
∀ {M : ℕ} {a a' : Multiset (Fin (M + 1))} {b : ℝ},
  0 ≤ b →
    DPTheory.AddRemoveAdj a a' →
      0 < DPTheory.ThresholdsVC1.heavyScore a →
        0 < DPTheory.ThresholdsVC1.heavyScore a' →
          DPTheory.EpsDeltaClose (DPTheory.ThresholdsVC1.heavyDraw b a).toMeasure
            (DPTheory.ThresholdsVC1.heavyDraw b a').toMeasure (2 * b)
            (DPTheory.ThresholdsVC1.heavyBad b a + DPTheory.ThresholdsVC1.heavyBad b a')
```

### `DPTheory.ThresholdsVC1.ancestorMargin_change` (`theorem`, L5136)

```lean
theorem DPTheory.ThresholdsVC1.ancestorMargin_change :
∀ {n : ℕ} {K : Type} [inst : DecidableEq K] {s u : Fin n → Option K},
  DPTheory.HammingAdj s u →
    ∀ (k : K),
      DPTheory.ThresholdsVC1.ancestorMargin s k ≤ DPTheory.ThresholdsVC1.ancestorMargin u k + 2
```

### `DPTheory.ThresholdsVC1.ancestorMargin_unique` (`theorem`, L5146)

```lean
theorem DPTheory.ThresholdsVC1.ancestorMargin_unique :
∀ {n : ℕ} {K : Type} [inst : DecidableEq K] {s : Fin n → Option K} {k l : K},
  0 < DPTheory.ThresholdsVC1.ancestorMargin s k →
    0 < DPTheory.ThresholdsVC1.ancestorMargin s l → k = l
```

### `DPTheory.ThresholdsVC1.majorityKey_eq` (`theorem`, L5163)

```lean
theorem DPTheory.ThresholdsVC1.majorityKey_eq :
∀ {n : ℕ} {K : Type} [inst : DecidableEq K] {s : Fin n → Option K} {k : K},
  0 < DPTheory.ThresholdsVC1.ancestorMargin s k → DPTheory.ThresholdsVC1.majorityKey s = some k
```

### `DPTheory.ThresholdsVC1.gap_dominates` (`theorem`, L5175)

```lean
theorem DPTheory.ThresholdsVC1.gap_dominates :
∀ {n : ℕ} {K : Type} [inst : DecidableEq K] (s : Fin n → Option K) (k : K),
  DPTheory.ThresholdsVC1.ancestorMargin s k ≤ DPTheory.ThresholdsVC1.majorityGap s
```

### `DPTheory.ThresholdsVC1.gap_nonneg` (`theorem`, L5186)

```lean
theorem DPTheory.ThresholdsVC1.gap_nonneg :
∀ {n : ℕ} {K : Type} [inst : DecidableEq K] (s : Fin n → Option K),
  0 ≤ DPTheory.ThresholdsVC1.majorityGap s
```

### `DPTheory.ThresholdsVC1.gap_change` (`theorem`, L5191)

```lean
theorem DPTheory.ThresholdsVC1.gap_change :
∀ {n : ℕ} {K : Type} [inst : DecidableEq K] {s u : Fin n → Option K},
  DPTheory.HammingAdj s u →
    DPTheory.ThresholdsVC1.majorityGap s ≤ DPTheory.ThresholdsVC1.majorityGap u + 2
```

### `DPTheory.ThresholdsVC1.gap_small` (`theorem`, L5198)

```lean
theorem DPTheory.ThresholdsVC1.gap_small :
∀ {n : ℕ} {K : Type} [inst : DecidableEq K] {s u : Fin n → Option K},
  DPTheory.HammingAdj s u →
    DPTheory.ThresholdsVC1.majorityKey s ≠ DPTheory.ThresholdsVC1.majorityKey u →
      DPTheory.ThresholdsVC1.majorityGap s ≤ 2
```

### `DPTheory.ThresholdsVC1.gap_private` (`theorem`, L5214)

```lean
theorem DPTheory.ThresholdsVC1.gap_private :
∀ {n : ℕ} {K : Type} [inst : DecidableEq K] {b : ℝ},
  0 ≤ b →
    ∀ (τ : ℝ),
      DPTheory.PureDP
        (fun s => (DPTheory.expMechPMF (DPTheory.ThresholdsVC1.gapScore τ) 2 (4 * b) s).toMeasure)
        DPTheory.HammingAdj (4 * b)
```

### `DPTheory.ThresholdsVC1.gap_tail` (`theorem`, L5225)

```lean
theorem DPTheory.ThresholdsVC1.gap_tail :
∀ {n : ℕ} {K : Type} [inst : DecidableEq K] {b : ℝ},
  0 ≤ b →
    ∀ (s : Fin n → Option K) (τ : ℝ) (i : Bool),
      (DPTheory.expMechPMF (DPTheory.ThresholdsVC1.gapScore τ) 2 (4 * b) s).toMeasure {i} ≤
        ENNReal.ofReal
          (2 *
            Real.exp
              (b *
                (DPTheory.ThresholdsVC1.gapScore τ s i - DPTheory.ThresholdsVC1.gapScore τ s !i)))
```

### `DPTheory.ThresholdsVC1.ancestorHistogram_private` (`theorem`, L5245)

```lean
theorem DPTheory.ThresholdsVC1.ancestorHistogram_private :
∀ {n : ℕ} {K : Type} [inst : DecidableEq K] [inst_1 : MeasurableSpace (Option K)] {b : ℝ},
  0 ≤ b →
    ∀ (τ : ℝ),
      DPTheory.ProbApproxDP (fun s => (DPTheory.ThresholdsVC1.ancestorHistogram b τ s).toMeasure)
        DPTheory.HammingAdj (4 * b) (2 * Real.exp (b * (2 - τ)))
```

### `DPTheory.ThresholdsVC1.ancestorHistogram_tail` (`theorem`, L5270)

```lean
theorem DPTheory.ThresholdsVC1.ancestorHistogram_tail :
∀ {n : ℕ} {K : Type} [inst : DecidableEq K] [inst_1 : MeasurableSpace (Option K)] {b τ : ℝ}
  [Fintype K] [MeasurableSingletonClass (Option K)],
  0 ≤ b →
    ∀ (s : Fin n → Option K) (k : K) {r : ℕ},
      0 < r →
        (r ≤ DPTheory.ThresholdsVC1.countRows s fun x => x = some k) →
          (∀ (i : Fin n), s i = none ∨ s i = some k) →
            (DPTheory.ThresholdsVC1.ancestorHistogram b τ s).toMeasure {v | v ≠ some k} ≤
              ENNReal.ofReal (2 * Real.exp (b * (τ - ↑r)))
```

### `DPTheory.ThresholdsVC1.mappedHistogram_private` (`theorem`, L5298)

```lean
theorem DPTheory.ThresholdsVC1.mappedHistogram_private :
∀ {n : ℕ} {K : Type} [inst : DecidableEq K] [inst_1 : MeasurableSpace (Option K)] {b : ℝ} {Z : Type}
  [inst_2 : DecidableEq Z] (g : Z → Option K),
  0 ≤ b →
    ∀ (τ : ℝ),
      DPTheory.ProbApproxDP
        (fun s => (DPTheory.ThresholdsVC1.ancestorHistogram b τ (g ∘ s)).toMeasure)
        DPTheory.HammingAdj (4 * b) (2 * Real.exp (b * (2 - τ)))
```

### `DPTheory.ThresholdsVC1.path_mem` (`theorem`, L5324)

```lean
theorem DPTheory.ThresholdsVC1.path_mem :
∀ {X H : Type} [inst : Fintype X] {f : H → X → Bool} {base : H} {U V : Set H},
  V ∈ DPTheory.ThresholdsVC1.supportPath f base U ↔
    (∃ x, DPTheory.ThresholdsVC1.supportAt f base x = V) ∧ U ⊆ V
```

### `DPTheory.ThresholdsVC1.level_strict` (`theorem`, L5328)

```lean
theorem DPTheory.ThresholdsVC1.level_strict :
∀ {X H : Type} [inst : Fintype X] {f : H → X → Bool} {base : H} {U V : Set H},
  (∃ x, DPTheory.ThresholdsVC1.supportAt f base x = U) →
    U ⊂ V → DPTheory.ThresholdsVC1.level f base V < DPTheory.ThresholdsVC1.level f base U
```

### `DPTheory.ThresholdsVC1.level_order` (`theorem`, L5336)

```lean
theorem DPTheory.ThresholdsVC1.level_order :
∀ {X H : Type} [inst : Fintype X] {f : H → X → Bool} {base t : H},
  DPTheory.ThresholdsVC1.VCOne f →
    ∀ {U V : Set H},
      (∃ x, DPTheory.ThresholdsVC1.supportAt f base x = U) →
        (∃ x, DPTheory.ThresholdsVC1.supportAt f base x = V) →
          t ∈ U →
            t ∈ V →
              DPTheory.ThresholdsVC1.level f base V ≤ DPTheory.ThresholdsVC1.level f base U → U ⊆ V
```

### `DPTheory.ThresholdsVC1.ancestor_exists` (`theorem`, L5345)

```lean
theorem DPTheory.ThresholdsVC1.ancestor_exists :
∀ {X H : Type} [inst : Fintype X] {f : H → X → Bool} {base t : H},
  DPTheory.ThresholdsVC1.VCOne f →
    ∀ {U : Set H},
      t ∈ U →
        ∀ {d : ℕ},
          0 < d →
            d ≤ DPTheory.ThresholdsVC1.level f base U →
              ∃ V ∈ DPTheory.ThresholdsVC1.supportPath f base U,
                DPTheory.ThresholdsVC1.level f base V = d
```

### `DPTheory.ThresholdsVC1.ancestorKey_spec` (`theorem`, L5377)

```lean
theorem DPTheory.ThresholdsVC1.ancestorKey_spec :
∀ {X H : Type} [inst : Fintype X] {f : H → X → Bool} {base t : H} {x : X} {d : ℕ} {V : Set H},
  DPTheory.ThresholdsVC1.ancestorKey f base d (x, f t x) = some V →
    (∃ y, DPTheory.ThresholdsVC1.supportAt f base y = V) ∧
      t ∈ V ∧ DPTheory.ThresholdsVC1.level f base V = d
```

### `DPTheory.ThresholdsVC1.ancestorKey_unique` (`theorem`, L5393)

```lean
theorem DPTheory.ThresholdsVC1.ancestorKey_unique :
∀ {X H : Type} [inst : Fintype X] {f : H → X → Bool} {base t : H},
  DPTheory.ThresholdsVC1.VCOne f →
    ∀ {x y : X} {d : ℕ} {U V : Set H},
      DPTheory.ThresholdsVC1.ancestorKey f base d (x, f t x) = some U →
        DPTheory.ThresholdsVC1.ancestorKey f base d (y, f t y) = some V → U = V
```

### `DPTheory.ThresholdsVC1.ancestorKey_present` (`theorem`, L5401)

```lean
theorem DPTheory.ThresholdsVC1.ancestorKey_present :
∀ {X H : Type} [inst : Fintype X] {f : H → X → Bool} {base t : H},
  DPTheory.ThresholdsVC1.VCOne f →
    ∀ {x : X} {d : ℕ},
      0 < d →
        t ∈ DPTheory.ThresholdsVC1.supportAt f base x →
          d ≤ DPTheory.ThresholdsVC1.level f base (DPTheory.ThresholdsVC1.supportAt f base x) →
            ∃ V, DPTheory.ThresholdsVC1.ancestorKey f base d (x, f t x) = some V
```

### `DPTheory.ThresholdsVC1.key_missed` (`theorem`, L5423)

```lean
theorem DPTheory.ThresholdsVC1.key_missed :
∀ {X H : Type} [inst : Fintype X] {f : H → X → Bool} {base t : H} {d : ℕ},
  DPTheory.ThresholdsVC1.VCOne f →
    ∀ {x : X} {V : Set H},
      DPTheory.ThresholdsVC1.ancestorKey f base d (x, f t x) = some V →
        ∀ (p : PMF X),
          DPTheory.ThresholdsVC1.missedPrefix f base t p V ≤
            DPTheory.ThresholdsVC1.beyondMass f base t d p
```

### `DPTheory.ThresholdsVC1.vcAncestor_private` (`theorem`, L5443)

```lean
theorem DPTheory.ThresholdsVC1.vcAncestor_private :
∀ {n : ℕ} {X H : Type} [inst : Fintype X] {b : ℝ} [inst_1 : MeasurableSpace (Option (Set H))]
  [inst_2 : DecidableEq X] (f : H → X → Bool) (base : H) (d : ℕ),
  0 ≤ b →
    ∀ (τ : ℝ),
      DPTheory.ProbApproxDP (fun s => (DPTheory.ThresholdsVC1.vcAncestor f base d b τ s).toMeasure)
        DPTheory.HammingAdj (4 * b) (2 * Real.exp (b * (2 - τ)))
```

### `DPTheory.ThresholdsVC1.vcAncestor_tail` (`theorem`, L5451)

```lean
theorem DPTheory.ThresholdsVC1.vcAncestor_tail :
∀ {n : ℕ} {X H : Type} [inst : Fintype X] {f : H → X → Bool} {base t : H} {d r : ℕ} {b τ : ℝ}
  [inst_1 : MeasurableSpace (Option (Set H))] [Fintype H]
  [MeasurableSingletonClass (Option (Set H))],
  DPTheory.ThresholdsVC1.VCOne f →
    0 ≤ b →
      ∀ (s : Fin n → X),
        0 < d →
          0 < r →
            r ≤ DPTheory.ThresholdsVC1.countRows s (DPTheory.ThresholdsVC1.reaches f base t d) →
              ∀ (p : PMF X),
                (DPTheory.ThresholdsVC1.vcAncestor f base d b τ
                        (DPTheory.ThresholdsVC1.labeled f t s)).toMeasure
                    {v |
                      t ∉ DPTheory.ThresholdsVC1.selectedSpace v ∨
                        DPTheory.ThresholdsVC1.beyondMass f base t d p <
                          DPTheory.ThresholdsVC1.missedPrefix f base t p
                            (DPTheory.ThresholdsVC1.selectedSpace v)} ≤
                  ENNReal.ofReal (2 * Real.exp (b * (τ - ↑r)))
```

### `DPTheory.ThresholdsVC1.depth_three` (`theorem`, L5483)

```lean
theorem DPTheory.ThresholdsVC1.depth_three :
∀ {M : ℕ}, Nat.clog 2 M = 2147483648 → DPTheory.ThresholdsVC1.depth M = 3
```

### `DPTheory.ThresholdsVC1.centered_tree` (`theorem`, L5560)

```lean
theorem DPTheory.ThresholdsVC1.centered_tree :
∀ {H X : Type} {f : H → X → Bool} {d : ℕ} (base : H) {C : Set H},
  DPTheory.ThresholdsVC1.ShattersTree (DPTheory.ThresholdsVC1.centeredClass f base) d C →
    DPTheory.ThresholdsVC1.ShattersTree f d C
```

### `DPTheory.ThresholdsVC1.vc_level_bound` (`theorem`, L5581)

```lean
theorem DPTheory.ThresholdsVC1.vc_level_bound :
∀ {H X : Type} {f : H → X → Bool} [inst : Fintype X] {L : ℕ},
  DPTheory.ThresholdsVC1.VCOne f →
    DPTheory.ThresholdsVC1.LdimLE f L →
      ∀ (base : H) {U : Set H}, U.Nonempty → DPTheory.ThresholdsVC1.level f base U < 2 ^ (L + 1)
```

### `DPTheory.ThresholdsVC1.rank_window_counts` (`theorem`, L5631)

```lean
theorem DPTheory.ThresholdsVC1.rank_window_counts :
∀ {r : ℕ} {X : Type} [inst : LinearOrder X] (s : Multiset X) (m : X),
  (∀ (x : X), x ≤ m) →
    2 * r ≤ s.card →
      ∀ (z : X),
        DPTheory.ThresholdsVC1.BagInterior (DPTheory.ThresholdsVC1.rankWindow m r s) z →
          r < Multiset.countP (fun x => x ≤ z) s ∧ Multiset.countP (fun x => x < z) s < 2 * r
```

### `DPTheory.ThresholdsVC1.prefixWindow_counts` (`theorem`, L5652)

```lean
theorem DPTheory.ThresholdsVC1.prefixWindow_counts :
∀ {n N r : ℕ} {Z : Type} (g : Z → Fin (N + 1)) (s : Fin n → Z),
  2 * r ≤ n →
    ∀ {d : Fin (N + 1)},
      DPTheory.ThresholdsVC1.BagInterior (DPTheory.ThresholdsVC1.prefixWindow r g s) d →
        (r < DPTheory.ThresholdsVC1.countRows (g ∘ s) fun x => d ≤ x) ∧
          (DPTheory.ThresholdsVC1.countRows (g ∘ s) fun x => d < x) < 2 * r
```

### `DPTheory.ThresholdsVC1.depthRow_reaches` (`theorem`, L5671)

```lean
theorem DPTheory.ThresholdsVC1.depthRow_reaches :
∀ {N : ℕ} {X H : Type} [inst : Fintype X] {f : H → X → Bool} {base t : H} {d : Fin (N + 1)} {x : X},
  0 < ↑d →
    (d ≤ DPTheory.ThresholdsVC1.depthRow f base N (x, f t x) ↔
      DPTheory.ThresholdsVC1.reaches f base t (↑d) x)
```

### `DPTheory.ThresholdsVC1.depthRow_beyond` (`theorem`, L5682)

```lean
theorem DPTheory.ThresholdsVC1.depthRow_beyond :
∀ {N : ℕ} {X H : Type} [inst : Fintype X] {f : H → X → Bool} {base t : H} {d : Fin (N + 1)} {L : ℕ},
  DPTheory.ThresholdsVC1.VCOne f →
    DPTheory.ThresholdsVC1.LdimLE f L →
      2 ^ (L + 1) ≤ N + 1 →
        ∀ {x : X},
          d < DPTheory.ThresholdsVC1.depthRow f base N (x, f t x) ↔
            DPTheory.ThresholdsVC1.reaches f base t (↑d + 1) x
```

### `DPTheory.ThresholdsVC1.vc_window_counts` (`theorem`, L5694)

```lean
theorem DPTheory.ThresholdsVC1.vc_window_counts :
∀ {n N : ℕ} {X H : Type} [inst : Fintype X] {f : H → X → Bool} {base t : H} {d : Fin (N + 1)}
  {r L : ℕ},
  DPTheory.ThresholdsVC1.VCOne f →
    DPTheory.ThresholdsVC1.LdimLE f L →
      2 ^ (L + 1) ≤ N + 1 →
        ∀ {s : Fin n → X},
          2 * r ≤ n →
            DPTheory.ThresholdsVC1.BagInterior
                (DPTheory.ThresholdsVC1.prefixWindow r (DPTheory.ThresholdsVC1.depthRow f base N)
                  (DPTheory.ThresholdsVC1.labeled f t s))
                d →
              (0 < ↑d →
                  r <
                    DPTheory.ThresholdsVC1.countRows s
                      (DPTheory.ThresholdsVC1.reaches f base t ↑d)) ∧
                DPTheory.ThresholdsVC1.countRows s
                    (DPTheory.ThresholdsVC1.reaches f base t (↑d + 1)) <
                  2 * r
```

### `DPTheory.ThresholdsVC1.vcPrefix_private` (`theorem`, L5724)

```lean
theorem DPTheory.ThresholdsVC1.vcPrefix_private :
∀ {n N : ℕ} {ε δ : ℝ} {X H : Type} [inst : Fintype X] {r : ℕ} {b : ℝ}
  [inst_1 : MeasurableSpace (Option (Set H))] [inst_2 : DecidableEq X]
  [DiscreteMeasurableSpace (Option (Set H))] (f : H → X → Bool) (base : H),
  0 ≤ b →
    ∀ (τ : ℝ),
      2 * r ≤ n →
        ∀ {A : Multiset (Fin (N + 1)) → PMF (Fin (N + 1))},
          DPTheory.ProbApproxDP (fun s => (A s).toMeasure) (DPTheory.ThresholdsVC1.bandAdj r) ε δ →
            DPTheory.ProbApproxDP
              (fun s => (DPTheory.ThresholdsVC1.vcPrefix f base r b τ A s).toMeasure)
              DPTheory.HammingAdj (ε + ε + 4 * b)
              (DPTheory.ThresholdsVC1.twiceSlack ε δ + 2 * Real.exp (b * (2 - τ)))
```

### `DPTheory.ThresholdsVC1.prefixChoice_tail` (`theorem`, L5757)

```lean
theorem DPTheory.ThresholdsVC1.prefixChoice_tail :
∀ {n N : ℕ} {α : ℝ} {X H : Type} [inst : Fintype X] {f : H → X → Bool} {base t : H} {r L : ℕ}
  {b τ : ℝ} [inst_1 : MeasurableSpace (Option (Set H))] [Fintype H]
  [MeasurableSingletonClass (Option (Set H))],
  DPTheory.ThresholdsVC1.VCOne f →
    DPTheory.ThresholdsVC1.LdimLE f L →
      2 ^ (L + 1) ≤ N + 1 →
        0 ≤ b →
          0 < r →
            2 * r ≤ n →
              ∀ (p : PMF X) (s : Fin n → X),
                ¬DPTheory.ThresholdsVC1.missedWindow N r f base t p α s →
                  ∀ {d : Fin (N + 1)},
                    DPTheory.ThresholdsVC1.BagInterior
                        (DPTheory.ThresholdsVC1.prefixWindow r
                          (DPTheory.ThresholdsVC1.depthRow f base N)
                          (DPTheory.ThresholdsVC1.labeled f t s))
                        d →
                      (DPTheory.ThresholdsVC1.prefixChoice f base b τ
                              (DPTheory.ThresholdsVC1.labeled f t s) d).toMeasure
                          (DPTheory.ThresholdsVC1.badVersion f base t p α) ≤
                        ENNReal.ofReal (2 * Real.exp (b * (τ - ↑r)))
```

### `DPTheory.ThresholdsVC1.countRows_tail` (`theorem`, L5795)

```lean
theorem DPTheory.ThresholdsVC1.countRows_tail :
∀ {n : ℕ} {α : ℝ} {r : ℕ} {X : Type} [inst : Fintype X] (p : PMF X) (P : X → Prop)
  [inst_1 : DecidablePred P],
  (α < ∑ x, if P x then (p x).toReal else 0) →
    (∑ s, if DPTheory.ThresholdsVC1.countRows s P < r then DPTheory.ThresholdsVC1.iid p s else 0) ≤
      Real.exp (↑r - ↑n * (1 - Real.exp (-1)) * α)
```

### `DPTheory.ThresholdsVC1.missedWindow_tail` (`theorem`, L5834)

```lean
theorem DPTheory.ThresholdsVC1.missedWindow_tail :
∀ {n : ℕ} {X H : Type} [inst : Fintype X] (N : ℕ) (f : H → X → Bool) (base t : H) (p : PMF X)
  (r : ℕ) (α : ℝ),
  (∑ s,
      if DPTheory.ThresholdsVC1.missedWindow N r f base t p α s then DPTheory.ThresholdsVC1.iid p s
      else 0) ≤
    Real.exp (↑(2 * r) - ↑n * (1 - Real.exp (-1)) * α)
```

### `DPTheory.ThresholdsVC1.recIP_vc_prefix` (`theorem`, L5871)

```lean
theorem DPTheory.ThresholdsVC1.recIP_vc_prefix :
∀ {n N : ℕ} {ε δ β α : ℝ} {X H : Type} [inst : Fintype X] [Fintype H]
  [inst_2 : MeasurableSpace (Option (Set H))] [MeasurableSingletonClass (Option (Set H))]
  {f : H → X → Bool} {r L : ℕ} {τ : ℝ},
  DPTheory.ThresholdsVC1.VCOne f →
    DPTheory.ThresholdsVC1.LdimLE f L →
      2 ^ (L + 1) ≤ N + 1 →
        ∀ (base t : H) (p : PMF X),
          0 < ε →
            ε ≤ 1 →
              0 < δ →
                0 < β →
                  β ≤ 1 →
                    0 < r →
                      2 * r ≤ n →
                        DPTheory.ThresholdsVC1.scheduledRows (N + 1) ε δ β ≤ r →
                          ∑ s,
                              DPTheory.ThresholdsVC1.iid p s *
                                ((DPTheory.ThresholdsVC1.vcPrefix f base r (ε / 40) τ
                                        (DPTheory.ThresholdsVC1.recIP (ε / 40)
                                          (DPTheory.ThresholdsVC1.blockSize (N + 1) ε δ β))
                                        (DPTheory.ThresholdsVC1.labeled f t s)).toMeasure
                                    (DPTheory.ThresholdsVC1.badVersion f base t p α)).toReal ≤
                            β + 2 * Real.exp (ε / 40 * (τ - ↑r)) +
                              Real.exp (↑(2 * r) - ↑n * (1 - Real.exp (-1)) * α)
```

### `DPTheory.ThresholdsVC1.iid_append` (`theorem`, L5922)

```lean
theorem DPTheory.ThresholdsVC1.iid_append :
∀ {n : ℕ} {X : Type} {m : ℕ} (p : PMF X) (s : Fin n → X) (u : Fin m → X),
  DPTheory.ThresholdsVC1.iid p (Fin.append s u) =
    DPTheory.ThresholdsVC1.iid p s * DPTheory.ThresholdsVC1.iid p u
```

### `DPTheory.ThresholdsVC1.mass_bind` (`theorem`, L5928)

```lean
theorem DPTheory.ThresholdsVC1.mass_bind :
∀ {H V : Type} [inst : Fintype H] [inst_1 : Fintype V] (q : PMF V) (B : V → PMF H) (P : H → Prop)
  [inst_2 : DecidablePred P],
  DPTheory.ThresholdsVC1.eventMass (q.bind B) P =
    ∑ v, (q v).toReal * DPTheory.ThresholdsVC1.eventMass (B v) P
```

### `DPTheory.ThresholdsVC1.failure_rows` (`theorem`, L5943)

```lean
theorem DPTheory.ThresholdsVC1.failure_rows :
∀ {n : ℕ} {X H : Type} [inst : Fintype X] [inst_1 : Fintype H] (f : H → X → Bool)
  (A : (Fin n → X × Bool) → PMF H) (p : PMF X) (t : H) (α : ℝ),
  DPTheory.ThresholdsVC1.failure f A p t α =
    ∑ s,
      DPTheory.ThresholdsVC1.iid p s *
        DPTheory.ThresholdsVC1.eventMass (A (DPTheory.ThresholdsVC1.labeled f t s)) fun h =>
          α < DPTheory.ThresholdsVC1.risk p (f h) (f t)
```

### `DPTheory.ThresholdsVC1.failure_le_one` (`theorem`, L5954)

```lean
theorem DPTheory.ThresholdsVC1.failure_le_one :
∀ {n : ℕ} {X H : Type} [inst : Fintype X] [inst_1 : Fintype H] (f : H → X → Bool)
  (A : (Fin n → X × Bool) → PMF H) (p : PMF X) (t : H) (α : ℝ),
  DPTheory.ThresholdsVC1.failure f A p t α ≤ 1
```

### `DPTheory.ThresholdsVC1.split_failure` (`theorem`, L5963)

```lean
theorem DPTheory.ThresholdsVC1.split_failure :
∀ {n : ℕ} {X H V : Type} [inst : Fintype X] [inst_1 : Fintype H] [inst_2 : Fintype V] {m : ℕ}
  (f : H → X → Bool) (A : (Fin n → X × Bool) → PMF V) (B : V → (Fin m → X × Bool) → PMF H)
  (p : PMF X) (t : H) (α : ℝ),
  DPTheory.ThresholdsVC1.failure f (DPTheory.ThresholdsVC1.splitLearn A B) p t α =
    ∑ s,
      DPTheory.ThresholdsVC1.iid p s *
        ∑ v,
          ((A (DPTheory.ThresholdsVC1.labeled f t s)) v).toReal *
            DPTheory.ThresholdsVC1.failure f (B v) p t α
```

### `DPTheory.ThresholdsVC1.split_pac` (`theorem`, L5982)

```lean
theorem DPTheory.ThresholdsVC1.split_pac :
∀ {n : ℕ} {β α : ℝ} {X H V : Type} [inst : Fintype X] [inst_1 : Fintype H] [Fintype V] {m : ℕ}
  [inst_3 : MeasurableSpace V] [MeasurableSingletonClass V] {f : H → X → Bool}
  {A : (Fin n → X × Bool) → PMF V} {B : V → (Fin m → X × Bool) → PMF H} {η : ℝ},
  0 ≤ η →
    ∀ (bad : H → PMF X → Set V),
      (∀ (t : H) (p : PMF X),
          ∑ s,
              DPTheory.ThresholdsVC1.iid p s *
                ((A (DPTheory.ThresholdsVC1.labeled f t s)).toMeasure (bad t p)).toReal ≤
            β) →
        (∀ (v : V) (t : H) (p : PMF X),
            v ∉ bad t p → DPTheory.ThresholdsVC1.failure f (B v) p t α ≤ η) →
          DPTheory.ThresholdsVC1.PAC f (DPTheory.ThresholdsVC1.splitLearn A B) α (β + η)
```

### `DPTheory.ThresholdsVC1.hamming_reindex` (`theorem`, L6021)

```lean
theorem DPTheory.ThresholdsVC1.hamming_reindex :
∀ {n m : ℕ} {Z : Type} [inst : DecidableEq Z] {s u : Fin n → Z},
  DPTheory.HammingAdj s u →
    ∀ {g : Fin m → Fin n}, Function.Injective g → DPTheory.HammingAdj (s ∘ g) (u ∘ g)
```

### `DPTheory.ThresholdsVC1.split_private` (`theorem`, L6033)

```lean
theorem DPTheory.ThresholdsVC1.split_private :
∀ {n : ℕ} {ε δ : ℝ} {X H V : Type} {m : ℕ} [inst : DecidableEq X] [inst_1 : MeasurableSpace V]
  [DiscreteMeasurableSpace V] [inst_3 : MeasurableSpace H] [DiscreteMeasurableSpace H]
  {A : (Fin n → X × Bool) → PMF V} {B : V → (Fin m → X × Bool) → PMF H} {ε' δ' : ℝ},
  DPTheory.ProbApproxDP (fun s => (A s).toMeasure) DPTheory.HammingAdj ε δ →
    0 ≤ ε' →
      0 ≤ δ' →
        (∀ (v : V), DPTheory.ProbApproxDP (fun s => (B v s).toMeasure) DPTheory.HammingAdj ε' δ') →
          DPTheory.ProbApproxDP (fun s => (DPTheory.ThresholdsVC1.splitLearn A B s).toMeasure)
            DPTheory.HammingAdj (ε + ε') (δ + δ')
```

### `DPTheory.ThresholdsVC1.properValidators` (`theorem`, L6054)

```lean
theorem DPTheory.ThresholdsVC1.properValidators :
∀ {n : ℕ} {α : ℝ} {X H : Type} [inst : Fintype X] [inst_1 : DecidableEq X] [inst_2 : Fintype H]
  [inst_3 : MeasurableSpace H] [DiscreteMeasurableSpace H] {f : H → X → Bool} {J : ℕ} {b : ℝ},
  DPTheory.ThresholdsVC1.VCOne f →
    ∀ (base : H),
      0 ≤ b →
        b ≤ 1 / 2 →
          0 ≤ α →
            1 / (↑J + 1) ≤ α / 8 →
              ∃ B,
                (∀ (v : Option (Set H)),
                    DPTheory.ProbApproxDP (fun s => (B v s).toMeasure) DPTheory.HammingAdj (2 * b)
                      0) ∧
                  ∀ (v : Option (Set H)) (t : H) (p : PMF X),
                    v ∉ DPTheory.ThresholdsVC1.badVersion f base t p (α / 8) →
                      DPTheory.ThresholdsVC1.failure f (B v) p t α ≤
                        2 ^ J * Real.exp (-(↑n * b * α / 4))
```

### `DPTheory.ThresholdsVC1.recIP_vc_pac` (`theorem`, L6107)

```lean
theorem DPTheory.ThresholdsVC1.recIP_vc_pac :
∀ {n N : ℕ} {ε δ β α : ℝ} {X H : Type} [inst : Fintype X] [inst_1 : DecidableEq X]
  [inst_2 : Fintype H] [inst_3 : MeasurableSpace H] [DiscreteMeasurableSpace H] {f : H → X → Bool}
  {J m r L : ℕ},
  DPTheory.ThresholdsVC1.VCOne f →
    DPTheory.ThresholdsVC1.LdimLE f L →
      2 ^ (L + 1) ≤ N + 1 →
        ∀ (base : H) (τ : ℝ),
          0 < ε →
            ε ≤ 1 →
              0 < δ →
                0 < β →
                  β ≤ 1 →
                    0 < r →
                      2 * r ≤ n →
                        DPTheory.ThresholdsVC1.scheduledRows (N + 1) ε δ β ≤ r →
                          0 ≤ α →
                            1 / (↑J + 1) ≤ α / 8 →
                              have b := ε / 40;
                              ∃ B,
                                DPTheory.ThresholdsVC1.PAC f
                                    (DPTheory.ThresholdsVC1.splitLearn
                                      (DPTheory.ThresholdsVC1.vcPrefix f base r b τ
                                        (DPTheory.ThresholdsVC1.recIP b
                                          (DPTheory.ThresholdsVC1.blockSize (N + 1) ε δ β)))
                                      B)
                                    α
                                    (β + 2 * Real.exp (b * (τ - ↑r)) +
                                        Real.exp (↑(2 * r) - ↑n * (1 - Real.exp (-1)) * (α / 8)) +
                                      2 ^ J * Real.exp (-(↑m * b * α / 4))) ∧
                                  ∀ (A : Multiset (Fin (N + 1)) → PMF (Fin (N + 1))) (e d : ℝ),
                                    DPTheory.ProbApproxDP (fun s => (A s).toMeasure)
                                        (DPTheory.ThresholdsVC1.bandAdj r) e d →
                                      DPTheory.ProbApproxDP
                                        (fun s =>
                                          (DPTheory.ThresholdsVC1.splitLearn
                                              (DPTheory.ThresholdsVC1.vcPrefix f base r b τ A) B
                                              s).toMeasure)
                                        DPTheory.HammingAdj (e + e + 4 * b + 2 * b)
                                        (DPTheory.ThresholdsVC1.twiceSlack e d +
                                          2 * Real.exp (b * (2 - τ)))
```

### `DPTheory.ThresholdsVC1.unitLaw_probability` (`theorem`, L6147)

```lean
theorem DPTheory.ThresholdsVC1.unitLaw_probability :
MeasureTheory.IsProbabilityMeasure DPTheory.ThresholdsVC1.unitLaw
```

### `DPTheory.ThresholdsVC1.noiseLaw_probability` (`theorem`, L6151)

```lean
theorem DPTheory.ThresholdsVC1.noiseLaw_probability :
∀ (b : ℝ), MeasureTheory.IsProbabilityMeasure (DPTheory.ThresholdsVC1.noiseLaw b)
```

### `DPTheory.ThresholdsVC1.quantile_left` (`theorem`, L6156)

```lean
theorem DPTheory.ThresholdsVC1.quantile_left :
∀ {b c : ℝ},
  0 < b →
    c ≤ 0 → (DPTheory.ThresholdsVC1.noiseLaw b) (Set.Iic c) = ENNReal.ofReal (Real.exp (b * c) / 2)
```

### `DPTheory.ThresholdsVC1.quantile_right` (`theorem`, L6183)

```lean
theorem DPTheory.ThresholdsVC1.quantile_right :
∀ {b c : ℝ},
  0 < b →
    0 ≤ c → (DPTheory.ThresholdsVC1.noiseLaw b) (Set.Ioi c) = ENNReal.ofReal (Real.exp (-b * c) / 2)
```

### `DPTheory.ThresholdsVC1.density_left` (`theorem`, L6213)

```lean
theorem DPTheory.ThresholdsVC1.density_left :
∀ {b c : ℝ},
  0 < b →
    c ≤ 0 →
      (MeasureTheory.volume.withDensity (DPTheory.ThresholdsVC1.noiseDensity b)) (Set.Iic c) =
        (DPTheory.ThresholdsVC1.noiseLaw b) (Set.Iic c)
```

### `DPTheory.ThresholdsVC1.density_right` (`theorem`, L6227)

```lean
theorem DPTheory.ThresholdsVC1.density_right :
∀ {b c : ℝ},
  0 < b →
    0 ≤ c →
      (MeasureTheory.volume.withDensity (DPTheory.ThresholdsVC1.noiseDensity b)) (Set.Ioi c) =
        (DPTheory.ThresholdsVC1.noiseLaw b) (Set.Ioi c)
```

### `DPTheory.ThresholdsVC1.noiseLaw_density` (`theorem`, L6241)

```lean
theorem DPTheory.ThresholdsVC1.noiseLaw_density :
∀ {b : ℝ},
  0 < b →
    DPTheory.ThresholdsVC1.noiseLaw b =
      MeasureTheory.volume.withDensity (DPTheory.ThresholdsVC1.noiseDensity b)
```

### `DPTheory.ThresholdsVC1.noiseLaw_shift` (`theorem`, L6261)

```lean
theorem DPTheory.ThresholdsVC1.noiseLaw_shift :
∀ {b : ℝ},
  0 < b →
    ∀ (a : ℝ) (f : ℝ → ENNReal),
      Measurable f →
        ∫⁻ (x : ℝ), f (x + a) ∂DPTheory.ThresholdsVC1.noiseLaw b ≤
          ENNReal.ofReal (Real.exp (b * |a|)) * ∫⁻ (x : ℝ), f x ∂DPTheory.ThresholdsVC1.noiseLaw b
```

### `DPTheory.ThresholdsVC1.rawTable_measurable` (`theorem`, L6285)

```lean
theorem DPTheory.ThresholdsVC1.rawTable_measurable :
∀ (D n t : ℕ), Measurable fun z => DPTheory.ThresholdsVC1.rawTable D n t z.2 z.1
```

### `DPTheory.ThresholdsVC1.noiseVector_probability` (`theorem`, L6294)

```lean
theorem DPTheory.ThresholdsVC1.noiseVector_probability :
∀ (b : ℝ) (D : ℕ), MeasureTheory.IsProbabilityMeasure (DPTheory.ThresholdsVC1.noiseVector b D)
```

### `DPTheory.ThresholdsVC1.stopLaw_integral` (`theorem`, L6298)

```lean
theorem DPTheory.ThresholdsVC1.stopLaw_integral :
∀ (D n t : ℕ) (b : ℝ) (f : DPTheory.ThresholdsVC1.StopTable D n → ENNReal),
  ∫⁻ (T : DPTheory.ThresholdsVC1.StopTable D n),
      f T ∂(DPTheory.ThresholdsVC1.stopLaw D n t b).toMeasure =
    ∫⁻ (R : ℝ),
      ∫⁻ (Z : Fin D → ℝ),
        f
          (DPTheory.ThresholdsVC1.rawTable D n t R
            Z) ∂DPTheory.ThresholdsVC1.noiseVector b D ∂DPTheory.ThresholdsVC1.noiseLaw b
```

### `DPTheory.ThresholdsVC1.testMass_one` (`theorem`, L6334)

```lean
theorem DPTheory.ThresholdsVC1.testMass_one :
∀ {X : Type} [inst : Fintype X] (p : PMF X), (DPTheory.ThresholdsVC1.testMass p fun x => 1) = 1
```

### `DPTheory.ThresholdsVC1.testMass_bound` (`theorem`, L6337)

```lean
theorem DPTheory.ThresholdsVC1.testMass_bound :
∀ {X : Type} [inst : Fintype X] (p : PMF X) {f : X → ENNReal},
  (∀ (x : X), f x ≤ 1) → DPTheory.ThresholdsVC1.testMass p f ≤ 1
```

### `DPTheory.ThresholdsVC1.testMass_affine` (`theorem`, L6342)

```lean
theorem DPTheory.ThresholdsVC1.testMass_affine :
∀ {X : Type} [inst : Fintype X] (p : PMF X) {f g : X → ENNReal} {c d : ENNReal},
  (∀ (x : X), f x ≤ c * g x + d) →
    DPTheory.ThresholdsVC1.testMass p f ≤ c * DPTheory.ThresholdsVC1.testMass p g + d
```

### `DPTheory.ThresholdsVC1.testMass_bind` (`theorem`, L6349)

```lean
theorem DPTheory.ThresholdsVC1.testMass_bind :
∀ {X Y : Type} [inst : Fintype X] [inst_1 : Fintype Y] (p : PMF X) (A : X → PMF Y)
  (f : Y → ENNReal),
  DPTheory.ThresholdsVC1.testMass (p.bind A) f =
    DPTheory.ThresholdsVC1.testMass p fun x => DPTheory.ThresholdsVC1.testMass (A x) f
```

### `DPTheory.ThresholdsVC1.testMass_event` (`theorem`, L6357)

```lean
theorem DPTheory.ThresholdsVC1.testMass_event :
∀ {X : Type} [inst : Fintype X] [inst_1 : MeasurableSpace X] [MeasurableSingletonClass X]
  (p : PMF X) (E : Set X),
  DPTheory.ThresholdsVC1.testMass p (E.indicator fun x => 1) = p.toMeasure E
```

### `DPTheory.ThresholdsVC1.testMass_private` (`theorem`, L6365)

```lean
theorem DPTheory.ThresholdsVC1.testMass_private :
∀ {X : Type} [inst : Fintype X] [inst_1 : MeasurableSpace X] [MeasurableSingletonClass X]
  {p q : PMF X} {e d : ℝ},
  DPTheory.EpsDeltaClose p.toMeasure q.toMeasure e d →
    ∀ {f : X → ENNReal},
      (∀ (x : X), f x ≤ 1) →
        DPTheory.ThresholdsVC1.testMass p f ≤
          ENNReal.ofReal (Real.exp e) * DPTheory.ThresholdsVC1.testMass q f + ENNReal.ofReal d
```

### `DPTheory.ThresholdsVC1.testMass_interior` (`theorem`, L6392)

```lean
theorem DPTheory.ThresholdsVC1.testMass_interior :
∀ {X : Type} [inst : Fintype X] [inst_1 : MeasurableSpace X] [MeasurableSingletonClass X]
  {p q : PMF X} {e d : ℝ},
  DPTheory.EpsDeltaClose p.toMeasure q.toMeasure e d →
    ∀ {f g : X → ENNReal},
      (∀ (x : X), f x ≤ 1) →
        (∀ (x : X), g x ≤ 1) →
          ∀ (P : X → Prop),
            (∀ (x : X), P x → f x ≤ g x) →
              DPTheory.ThresholdsVC1.testMass p f ≤
                ENNReal.ofReal (Real.exp e) * DPTheory.ThresholdsVC1.testMass q g +
                    ENNReal.ofReal d +
                  p.toMeasure {x | ¬P x}
```

### `DPTheory.ThresholdsVC1.conditionalRun_measurable` (`theorem`, L6419)

```lean
theorem DPTheory.ThresholdsVC1.conditionalRun_measurable :
∀ {M : ℕ} (b : ℝ) (t n D : ℕ) (s : Multiset (Fin (M + 1))) (f : Fin (M + 1) → ENNReal),
  Measurable fun R => DPTheory.ThresholdsVC1.conditionalRun b t n D R s f
```

### `DPTheory.ThresholdsVC1.conditionalRun_bound` (`theorem`, L6425)

```lean
theorem DPTheory.ThresholdsVC1.conditionalRun_bound :
∀ {M : ℕ} (b : ℝ) (t n D : ℕ) (R : ℝ) (s : Multiset (Fin (M + 1))) {f : Fin (M + 1) → ENNReal},
  (∀ (x : Fin (M + 1)), f x ≤ 1) → DPTheory.ThresholdsVC1.conditionalRun b t n D R s f ≤ 1
```

### `DPTheory.ThresholdsVC1.conditionalRun_affine` (`theorem`, L6430)

```lean
theorem DPTheory.ThresholdsVC1.conditionalRun_affine :
∀ {M : ℕ} (b : ℝ) (t n D : ℕ) (R : ℝ) (s : Multiset (Fin (M + 1))) {f g : Fin (M + 1) → ENNReal}
  {c d : ENNReal},
  (∀ (x : Fin (M + 1)), f x ≤ c * g x + d) →
    DPTheory.ThresholdsVC1.conditionalRun b t n D R s f ≤
      c * DPTheory.ThresholdsVC1.conditionalRun b t n D R s g + d
```

### `DPTheory.ThresholdsVC1.recIP_integral` (`theorem`, L6442)

```lean
theorem DPTheory.ThresholdsVC1.recIP_integral :
∀ {M : ℕ} (b : ℝ) (t : ℕ) (s : Multiset (Fin (M + 1))) (E : Set (Fin (M + 1))),
  (DPTheory.ThresholdsVC1.recIP b t s).toMeasure E =
    ∫⁻ (R : ℝ),
      DPTheory.ThresholdsVC1.conditionalRun b t s.card (DPTheory.ThresholdsVC1.depth (M + 1)) R s
        (E.indicator fun x => 1) ∂DPTheory.ThresholdsVC1.noiseLaw b
```

### `DPTheory.ThresholdsVC1.vector_step` (`theorem`, L6453)

```lean
theorem DPTheory.ThresholdsVC1.vector_step :
∀ {D : ℕ} (b : ℝ) (F : (Fin (D + 1) → ℝ) → ENNReal),
  Measurable F →
    ∫⁻ (Z : Fin (D + 1) → ℝ), F Z ∂DPTheory.ThresholdsVC1.noiseVector b (D + 1) =
      ∫⁻ (z : ℝ),
        ∫⁻ (Z : Fin D → ℝ),
          F
            (Fin.cons z
              Z) ∂DPTheory.ThresholdsVC1.noiseVector b D ∂DPTheory.ThresholdsVC1.noiseLaw b
```

### `DPTheory.ThresholdsVC1.stopSet_measurable` (`theorem`, L6464)

```lean
theorem DPTheory.ThresholdsVC1.stopSet_measurable :
∀ (t G : ℕ) (R : ℝ), MeasurableSet (DPTheory.ThresholdsVC1.stopSet t G R)
```

### `DPTheory.ThresholdsVC1.mixStop_integral` (`theorem`, L6470)

```lean
theorem DPTheory.ThresholdsVC1.mixStop_integral :
∀ (b : ℝ) (t G : ℕ) (R : ℝ) (H F : ENNReal),
  ∫⁻ (z : ℝ), if 3 * ↑t / 4 + R ≤ ↑G + z then H else F ∂DPTheory.ThresholdsVC1.noiseLaw b =
    DPTheory.ThresholdsVC1.mixStop b t G R H F
```

### `DPTheory.ThresholdsVC1.tableCut_integral` (`theorem`, L6494)

```lean
theorem DPTheory.ThresholdsVC1.tableCut_integral :
∀ {M : ℕ} (b : ℝ) (t n D : ℕ) (R : ℝ) (s : Multiset (Fin (M + 1))),
  s.card ≤ n →
    ∀ (f : Fin (M + 1) → ENNReal) (c : DPTheory.ThresholdsVC1.Cuts t),
      ∫⁻ (Z : Fin (D + 1) → ℝ),
          DPTheory.ThresholdsVC1.tableCut b t n D s f c
            (DPTheory.ThresholdsVC1.rawTable (D + 1) n t R
              Z) ∂DPTheory.ThresholdsVC1.noiseVector b (D + 1) =
        DPTheory.ThresholdsVC1.atCut b t n D R s f c
```

### `DPTheory.ThresholdsVC1.runIP_cut` (`theorem`, L6520)

```lean
theorem DPTheory.ThresholdsVC1.runIP_cut :
∀ {M : ℕ} (b : ℝ) (t n D : ℕ) (T : DPTheory.ThresholdsVC1.StopTable (D + 1) n)
  (s : Multiset (Fin (M + 1))) (f : Fin (M + 1) → ENNReal),
  DPTheory.ThresholdsVC1.testMass (DPTheory.ThresholdsVC1.runIP b t n (D + 1) M T s) f =
    ∑ c, DPTheory.ThresholdsVC1.cutWeight b c * DPTheory.ThresholdsVC1.tableCut b t n D s f c T
```

### `DPTheory.ThresholdsVC1.conditionalRun_succ` (`theorem`, L6538)

```lean
theorem DPTheory.ThresholdsVC1.conditionalRun_succ :
∀ {M : ℕ} (b : ℝ) (t n D : ℕ) (R : ℝ) (s : Multiset (Fin (M + 1))),
  s.card ≤ n →
    ∀ (f : Fin (M + 1) → ENNReal),
      DPTheory.ThresholdsVC1.conditionalRun b t n (D + 1) R s f =
        ∑ c, DPTheory.ThresholdsVC1.cutWeight b c * DPTheory.ThresholdsVC1.atCut b t n D R s f c
```

### `DPTheory.ThresholdsVC1.price_mul` (`theorem`, L6562)

```lean
theorem DPTheory.ThresholdsVC1.price_mul :
∀ (b j k : ℝ),
  DPTheory.ThresholdsVC1.price b j * DPTheory.ThresholdsVC1.price b k =
    DPTheory.ThresholdsVC1.price b (j + k)
```

### `DPTheory.ThresholdsVC1.price_mono` (`theorem`, L6566)

```lean
theorem DPTheory.ThresholdsVC1.price_mono :
∀ {b : ℝ},
  0 ≤ b → ∀ {j k : ℝ}, j ≤ k → DPTheory.ThresholdsVC1.price b j ≤ DPTheory.ThresholdsVC1.price b k
```

### `DPTheory.ThresholdsVC1.price_one` (`theorem`, L6569)

```lean
theorem DPTheory.ThresholdsVC1.price_one :
∀ {b : ℝ}, 0 ≤ b → ∀ {j : ℝ}, 0 ≤ j → 1 ≤ DPTheory.ThresholdsVC1.price b j
```

### `DPTheory.ThresholdsVC1.rare_upper` (`theorem`, L6574)

```lean
theorem DPTheory.ThresholdsVC1.rare_upper :
∀ {b : ℝ},
  0 < b →
    ∀ (t : ℕ),
      (DPTheory.ThresholdsVC1.noiseLaw b) (Set.Ioi (↑t / 10)) ≤ DPTheory.ThresholdsVC1.rare b t
```

### `DPTheory.ThresholdsVC1.rare_lower` (`theorem`, L6579)

```lean
theorem DPTheory.ThresholdsVC1.rare_lower :
∀ {b : ℝ},
  0 < b →
    ∀ (t : ℕ),
      (DPTheory.ThresholdsVC1.noiseLaw b) (Set.Iic (-(↑t / 10))) ≤ DPTheory.ThresholdsVC1.rare b t
```

### `DPTheory.ThresholdsVC1.shifted_stop` (`theorem`, L6584)

```lean
theorem DPTheory.ThresholdsVC1.shifted_stop :
∀ {b : ℝ} {G G' : ℕ},
  0 < b →
    G ≤ G' + 1 →
      ∀ (t : ℕ) (R : ℝ),
        (DPTheory.ThresholdsVC1.noiseLaw b) (DPTheory.ThresholdsVC1.stopSet t G R) ≤
          DPTheory.ThresholdsVC1.price b 2 *
            (DPTheory.ThresholdsVC1.noiseLaw b) (DPTheory.ThresholdsVC1.stopSet t G' (R + 1))
```

### `DPTheory.ThresholdsVC1.shifted_continue` (`theorem`, L6603)

```lean
theorem DPTheory.ThresholdsVC1.shifted_continue :
∀ {G G' : ℕ},
  G' ≤ G + 1 →
    ∀ (t : ℕ) (R b : ℝ),
      (DPTheory.ThresholdsVC1.noiseLaw b) (DPTheory.ThresholdsVC1.stopSet t G R)ᶜ ≤
        (DPTheory.ThresholdsVC1.noiseLaw b) (DPTheory.ThresholdsVC1.stopSet t G' (R + 1))ᶜ
```

### `DPTheory.ThresholdsVC1.mixStop_bound` (`theorem`, L6612)

```lean
theorem DPTheory.ThresholdsVC1.mixStop_bound :
∀ (b : ℝ) (t G : ℕ) (R : ℝ) {H F : ENNReal},
  H ≤ 1 → F ≤ 1 → DPTheory.ThresholdsVC1.mixStop b t G R H F ≤ 1
```

### `DPTheory.ThresholdsVC1.mixStop_compare` (`theorem`, L6617)

```lean
theorem DPTheory.ThresholdsVC1.mixStop_compare :
∀ {b R : ℝ} {t G G' : ℕ},
  0 < b →
    32 ≤ t →
      |R| ≤ ↑t / 10 →
        G ≤ G' + 1 →
          G' ≤ G + 1 →
            ∀ {H F H' F' c d e : ENNReal},
              DPTheory.ThresholdsVC1.price b 4 ≤ c →
                H ≤ 1 →
                  F ≤ 1 →
                    (t ≤ 2 * G → H ≤ DPTheory.ThresholdsVC1.price b 2 * H' + d) →
                      (G + 1 < t → F ≤ c * F' + e) →
                        DPTheory.ThresholdsVC1.mixStop b t G R H F ≤
                          c * DPTheory.ThresholdsVC1.mixStop b t G' (R + 1) H' F' +
                            (d + e + 2 * DPTheory.ThresholdsVC1.rare b t)
```

### `DPTheory.ThresholdsVC1.rare_exp` (`theorem`, L6667)

```lean
theorem DPTheory.ThresholdsVC1.rare_exp :
∀ {b : ℝ},
  0 ≤ b → ∀ (t : ℕ), ENNReal.ofReal (Real.exp (-(b * ↑t))) ≤ DPTheory.ThresholdsVC1.rare b t
```

### `DPTheory.ThresholdsVC1.endpoint_weight` (`theorem`, L6673)

```lean
theorem DPTheory.ThresholdsVC1.endpoint_weight :
∀ {b : ℝ} {t : ℕ},
  0 ≤ b →
    ∀ (i : Fin (2 * t + 1)),
      ¬(0 < ↑i ∧ ↑i < 2 * t) →
        (DPTheory.ThresholdsVC1.bufferLaw b t) i ≤ DPTheory.ThresholdsVC1.rare b t
```

### `DPTheory.ThresholdsVC1.cutWeight_sum` (`theorem`, L6692)

```lean
theorem DPTheory.ThresholdsVC1.cutWeight_sum :
∀ (b : ℝ) (t : ℕ), ∑ c, DPTheory.ThresholdsVC1.cutWeight b c = 1
```

### `DPTheory.ThresholdsVC1.outside_weight` (`theorem`, L6697)

```lean
theorem DPTheory.ThresholdsVC1.outside_weight :
∀ {b : ℝ} {t : ℕ},
  0 ≤ b →
    ∀ (c : DPTheory.ThresholdsVC1.Cuts t),
      ¬DPTheory.ThresholdsVC1.insideCuts c →
        DPTheory.ThresholdsVC1.cutWeight b c ≤ DPTheory.ThresholdsVC1.rare b t
```

### `DPTheory.ThresholdsVC1.sum_coupled_cuts` (`theorem`, L6706)

```lean
theorem DPTheory.ThresholdsVC1.sum_coupled_cuts :
∀ {b : ℝ} {t : ℕ},
  0 ≤ b →
    ∀ (F G : DPTheory.ThresholdsVC1.Cuts t → ENNReal)
      (shift inv : DPTheory.ThresholdsVC1.Cuts t → DPTheory.ThresholdsVC1.Cuts t) {C d : ENNReal},
      (∀ (c : DPTheory.ThresholdsVC1.Cuts t), F c ≤ 1) →
        (∀ (c : DPTheory.ThresholdsVC1.Cuts t),
            DPTheory.ThresholdsVC1.insideCuts c →
              inv (shift c) = c ∧
                DPTheory.ThresholdsVC1.cutWeight b c * F c ≤
                  C * (DPTheory.ThresholdsVC1.cutWeight b (shift c) * G (shift c)) +
                    DPTheory.ThresholdsVC1.cutWeight b c * d) →
          ∑ c, DPTheory.ThresholdsVC1.cutWeight b c * F c ≤
            C * ∑ e, DPTheory.ThresholdsVC1.cutWeight b e * G e + d +
              DPTheory.ThresholdsVC1.cutLoss b t
```

### `DPTheory.ThresholdsVC1.pairPrice_bounds` (`theorem`, L6757)

```lean
theorem DPTheory.ThresholdsVC1.pairPrice_bounds :
∀ {M : ℕ} {b : ℝ},
  0 ≤ b →
    ∀ (s u : Multiset (Fin (M + 1))),
      DPTheory.ThresholdsVC1.price b 4 ≤ DPTheory.ThresholdsVC1.pairPrice b s u ∧
        DPTheory.ThresholdsVC1.pairPrice b s u ≤ DPTheory.ThresholdsVC1.price b 7
```

### `DPTheory.ThresholdsVC1.heavyBad_bound` (`theorem`, L6762)

```lean
theorem DPTheory.ThresholdsVC1.heavyBad_bound :
∀ {M t B : ℕ} {s : Multiset (Fin (M + 1))} {b : ℝ},
  0 ≤ b →
    s.card ≤ B →
      32 ≤ t →
        t ≤ 2 * (DPTheory.ThresholdsVC1.heavyScore s + 1) →
          ENNReal.ofReal (DPTheory.ThresholdsVC1.heavyBad b s) ≤
            ↑B ^ 2 * DPTheory.ThresholdsVC1.rare b t
```

### `DPTheory.ThresholdsVC1.heavy_test` (`theorem`, L6776)

```lean
theorem DPTheory.ThresholdsVC1.heavy_test :
∀ {M t B : ℕ} {s u : Multiset (Fin (M + 1))} {b : ℝ},
  0 ≤ b →
    32 ≤ t →
      DPTheory.AddRemoveAdj s u →
        s.card ≤ B →
          u.card ≤ B →
            t ≤ 2 * DPTheory.ThresholdsVC1.heavyScore s →
              ∀ {w : Multiset (Fin (M + 1))},
                s ≤ w →
                  ∀ {f g : Fin (M + 1) → ENNReal},
                    (∀ (x : Fin (M + 1)), f x ≤ 1) →
                      (∀ (x : Fin (M + 1)), g x ≤ 1) →
                        (∀ (x : Fin (M + 1)), DPTheory.ThresholdsVC1.BagInterior w x → f x ≤ g x) →
                          DPTheory.ThresholdsVC1.testMass (DPTheory.ThresholdsVC1.heavyDraw b s) f ≤
                            DPTheory.ThresholdsVC1.price b 2 *
                                DPTheory.ThresholdsVC1.testMass
                                  (DPTheory.ThresholdsVC1.heavyDraw b u) g +
                              DPTheory.ThresholdsVC1.heavyLoss b t B
```

### `DPTheory.ThresholdsVC1.lift_test` (`theorem`, L6796)

```lean
theorem DPTheory.ThresholdsVC1.lift_test :
∀ {M t : ℕ} {s u : Multiset (Fin (M + 1))} {b : ℝ},
  0 ≤ b →
    ∀ {c e : DPTheory.ThresholdsVC1.Cuts t},
      6 * t ≤ s.card →
        DPTheory.AddRemoveAdj (DPTheory.ThresholdsVC1.cutCore s c)
            (DPTheory.ThresholdsVC1.cutCore u e) →
          DPTheory.ThresholdsVC1.heavyScore (DPTheory.ThresholdsVC1.cutCore u e) < t →
            DPTheory.ThresholdsVC1.RankAdj (DPTheory.ThresholdsVC1.cutScores s c)
                (DPTheory.ThresholdsVC1.cutScores u e) →
              ∀ {f g : Fin (M + 1) → ENNReal},
                (∀ (x : Fin (M + 1)), f x ≤ 1) →
                  (∀ (x : Fin (M + 1)), g x ≤ 1) →
                    (∀ (x : Fin (M + 1)), DPTheory.ThresholdsVC1.BagInterior s x → f x ≤ g x) →
                      ∀ (d : Fin (DPTheory.ThresholdsVC1.treeHeight M + 1)),
                        DPTheory.ThresholdsVC1.BagInterior (DPTheory.ThresholdsVC1.nextRows s c) d →
                          DPTheory.ThresholdsVC1.returnTest b s c f d ≤
                            DPTheory.ThresholdsVC1.price b
                                  (DPTheory.ThresholdsVC1.liftCharge
                                    (DPTheory.ThresholdsVC1.cutScores s c)
                                    (DPTheory.ThresholdsVC1.cutScores u e)) *
                                DPTheory.ThresholdsVC1.returnTest b u e g d +
                              3 * DPTheory.ThresholdsVC1.rare b t
```

### `DPTheory.ThresholdsVC1.compare_base` (`theorem`, L6833)

```lean
theorem DPTheory.ThresholdsVC1.compare_base :
∀ {b : ℝ}, 0 ≤ b → ∀ (t B : ℕ) (R : ℝ), DPTheory.ThresholdsVC1.RunComparison b t B 0 R
```

### `DPTheory.ThresholdsVC1.nextRows_le` (`theorem`, L6851)

```lean
theorem DPTheory.ThresholdsVC1.nextRows_le :
∀ {M t : ℕ} (s : Multiset (Fin (M + 1))) (c : DPTheory.ThresholdsVC1.Cuts t),
  (DPTheory.ThresholdsVC1.nextRows s c).card ≤ s.card
```

### `DPTheory.ThresholdsVC1.compare_return` (`theorem`, L6856)

```lean
theorem DPTheory.ThresholdsVC1.compare_return :
∀ {n M t D B n' : ℕ} {s u : Multiset (Fin (M + 1))} {b R : ℝ} {c e : DPTheory.ThresholdsVC1.Cuts t},
  0 ≤ b →
    DPTheory.ThresholdsVC1.RunComparison b t B D R →
      DPTheory.ThresholdsVC1.shrink^[D + 1] (M + 1) ≤ 8 →
        s.card ≤ n →
          u.card ≤ n' →
            s.card ≤ B →
              u.card ≤ B →
                (8 * (D + 1) + 2) * t ≤ s.card →
                  (8 * (D + 1) + 2) * t ≤ u.card →
                    DPTheory.AddRemoveAdj (DPTheory.ThresholdsVC1.cutCore s c)
                        (DPTheory.ThresholdsVC1.cutCore u e) →
                      DPTheory.ThresholdsVC1.RankAdj (DPTheory.ThresholdsVC1.cutScores s c)
                          (DPTheory.ThresholdsVC1.cutScores u e) →
                        DPTheory.ThresholdsVC1.heavyScore (DPTheory.ThresholdsVC1.cutCore s c) + 1 <
                            t →
                          ∀ {f g : Fin (M + 1) → ENNReal},
                            (∀ (x : Fin (M + 1)), f x ≤ 1) →
                              (∀ (x : Fin (M + 1)), g x ≤ 1) →
                                (∀ (x : Fin (M + 1)),
                                    DPTheory.ThresholdsVC1.BagInterior s x → f x ≤ g x) →
                                  DPTheory.ThresholdsVC1.conditionalRun b t n D R
                                      (DPTheory.ThresholdsVC1.nextRows s c)
                                      (DPTheory.ThresholdsVC1.returnTest b s c f) ≤
                                    DPTheory.ThresholdsVC1.pairPrice b
                                            (DPTheory.ThresholdsVC1.nextRows s c)
                                            (DPTheory.ThresholdsVC1.nextRows u e) *
                                          DPTheory.ThresholdsVC1.price b
                                            (DPTheory.ThresholdsVC1.liftCharge
                                              (DPTheory.ThresholdsVC1.cutScores s c)
                                              (DPTheory.ThresholdsVC1.cutScores u e)) *
                                        DPTheory.ThresholdsVC1.conditionalRun b t n' D (R + 1)
                                          (DPTheory.ThresholdsVC1.nextRows u e)
                                          (DPTheory.ThresholdsVC1.returnTest b u e g) +
                                      (DPTheory.ThresholdsVC1.returnLoss b t +
                                        DPTheory.ThresholdsVC1.depthLoss b t B D)
```

### `DPTheory.ThresholdsVC1.compare_atCut` (`theorem`, L6893)

```lean
theorem DPTheory.ThresholdsVC1.compare_atCut :
∀ {n M t D B n' : ℕ} {s u : Multiset (Fin (M + 1))} {b R : ℝ} {c e : DPTheory.ThresholdsVC1.Cuts t},
  0 < b →
    32 ≤ t →
      |R| ≤ ↑t / 10 →
        DPTheory.ThresholdsVC1.RunComparison b t B D R →
          DPTheory.ThresholdsVC1.shrink^[D + 1] (M + 1) ≤ 8 →
            s.card ≤ n →
              u.card ≤ n' →
                s.card ≤ B →
                  u.card ≤ B →
                    (8 * (D + 1) + 2) * t ≤ s.card →
                      (8 * (D + 1) + 2) * t ≤ u.card →
                        DPTheory.AddRemoveAdj (DPTheory.ThresholdsVC1.cutCore s c)
                            (DPTheory.ThresholdsVC1.cutCore u e) →
                          DPTheory.ThresholdsVC1.RankAdj (DPTheory.ThresholdsVC1.cutScores s c)
                              (DPTheory.ThresholdsVC1.cutScores u e) →
                            ∀ {f g : Fin (M + 1) → ENNReal},
                              (∀ (x : Fin (M + 1)), f x ≤ 1) →
                                (∀ (x : Fin (M + 1)), g x ≤ 1) →
                                  (∀ (x : Fin (M + 1)),
                                      DPTheory.ThresholdsVC1.BagInterior s x → f x ≤ g x) →
                                    DPTheory.ThresholdsVC1.atCut b t n D R s f c ≤
                                      DPTheory.ThresholdsVC1.pairPrice b
                                              (DPTheory.ThresholdsVC1.nextRows s c)
                                              (DPTheory.ThresholdsVC1.nextRows u e) *
                                            DPTheory.ThresholdsVC1.price b
                                              (DPTheory.ThresholdsVC1.liftCharge
                                                (DPTheory.ThresholdsVC1.cutScores s c)
                                                (DPTheory.ThresholdsVC1.cutScores u e)) *
                                          DPTheory.ThresholdsVC1.atCut b t n' D (R + 1) u g e +
                                        (DPTheory.ThresholdsVC1.depthLoss b t B D +
                                          DPTheory.ThresholdsVC1.stepLoss b t B)
```

### `DPTheory.ThresholdsVC1.cut_price` (`theorem`, L6921)

```lean
theorem DPTheory.ThresholdsVC1.cut_price :
∀ {M t : ℕ} {s u : Multiset (Fin (M + 1))} {b : ℝ} {c : DPTheory.ThresholdsVC1.Cuts t},
  0 ≤ b →
    DPTheory.AddRemoveAdj s u →
      6 * t ≤ s.card →
        6 * t ≤ u.card →
          DPTheory.ThresholdsVC1.insideCuts c →
            have e := DPTheory.ThresholdsVC1.shiftCuts s u c;
            DPTheory.ThresholdsVC1.shiftCuts u s e = c ∧
              DPTheory.AddRemoveAdj (DPTheory.ThresholdsVC1.cutCore s c)
                  (DPTheory.ThresholdsVC1.cutCore u e) ∧
                DPTheory.ThresholdsVC1.RankAdj (DPTheory.ThresholdsVC1.cutScores s c)
                    (DPTheory.ThresholdsVC1.cutScores u e) ∧
                  DPTheory.ThresholdsVC1.cutWeight b c *
                      (DPTheory.ThresholdsVC1.pairPrice b (DPTheory.ThresholdsVC1.nextRows s c)
                          (DPTheory.ThresholdsVC1.nextRows u e) *
                        DPTheory.ThresholdsVC1.price b
                          (DPTheory.ThresholdsVC1.liftCharge (DPTheory.ThresholdsVC1.cutScores s c)
                            (DPTheory.ThresholdsVC1.cutScores u e))) ≤
                    DPTheory.ThresholdsVC1.pairPrice b s u * DPTheory.ThresholdsVC1.cutWeight b e
```

### `DPTheory.ThresholdsVC1.conditionalRun_compare` (`theorem`, L6958)

```lean
theorem DPTheory.ThresholdsVC1.conditionalRun_compare :
∀ {t : ℕ} {b R : ℝ},
  0 < b → 32 ≤ t → |R| ≤ ↑t / 10 → ∀ (B D : ℕ), DPTheory.ThresholdsVC1.RunComparison b t B D R
```

### `DPTheory.ThresholdsVC1.outside_threshold` (`theorem`, L6981)

```lean
theorem DPTheory.ThresholdsVC1.outside_threshold :
∀ {b : ℝ},
  0 < b →
    ∀ (t : ℕ),
      (DPTheory.ThresholdsVC1.noiseLaw b) {R | ¬|R| ≤ ↑t / 10} ≤ 2 * DPTheory.ThresholdsVC1.rare b t
```

### `DPTheory.ThresholdsVC1.threshold_integral` (`theorem`, L6991)

```lean
theorem DPTheory.ThresholdsVC1.threshold_integral :
∀ {t : ℕ} {b : ℝ},
  0 < b →
    ∀ {F G : ℝ → ENNReal},
      Measurable G →
        (∀ (R : ℝ), F R ≤ 1) →
          ∀ {d : ENNReal},
            (∀ (R : ℝ), |R| ≤ ↑t / 10 → F R ≤ DPTheory.ThresholdsVC1.price b 7 * G (R + 1) + d) →
              ∫⁻ (R : ℝ), F R ∂DPTheory.ThresholdsVC1.noiseLaw b ≤
                DPTheory.ThresholdsVC1.price b 8 *
                      ∫⁻ (R : ℝ), G R ∂DPTheory.ThresholdsVC1.noiseLaw b +
                    d +
                  2 * DPTheory.ThresholdsVC1.rare b t
```

### `DPTheory.ThresholdsVC1.recIP_compare` (`theorem`, L7020)

```lean
theorem DPTheory.ThresholdsVC1.recIP_compare :
∀ {M t B : ℕ} {s u : Multiset (Fin (M + 1))} {b : ℝ},
  0 < b →
    32 ≤ t →
      DPTheory.AddRemoveAdj s u →
        s.card ≤ B →
          u.card ≤ B →
            (8 * DPTheory.ThresholdsVC1.depth (M + 1) + 2) * t ≤ s.card →
              (8 * DPTheory.ThresholdsVC1.depth (M + 1) + 2) * t ≤ u.card →
                ∀ (E : Set (Fin (M + 1))),
                  (DPTheory.ThresholdsVC1.recIP b t s).toMeasure E ≤
                    DPTheory.ThresholdsVC1.price b 8 *
                        (DPTheory.ThresholdsVC1.recIP b t u).toMeasure E +
                      DPTheory.ThresholdsVC1.totalLoss b t B (DPTheory.ThresholdsVC1.depth (M + 1))
```

### `DPTheory.ThresholdsVC1.totalLoss_eq` (`theorem`, L7046)

```lean
theorem DPTheory.ThresholdsVC1.totalLoss_eq :
∀ (b : ℝ) (t B D : ℕ),
  DPTheory.ThresholdsVC1.totalLoss b t B D =
    ENNReal.ofReal (DPTheory.ThresholdsVC1.privacyLoss b t B D)
```

### `DPTheory.ThresholdsVC1.recIP_band_private` (`theorem`, L7060)

```lean
theorem DPTheory.ThresholdsVC1.recIP_band_private :
∀ {M r t : ℕ} {b : ℝ},
  0 < b →
    32 ≤ t →
      (8 * DPTheory.ThresholdsVC1.depth (M + 1) + 2) * t ≤ r →
        DPTheory.ProbApproxDP (fun s => (DPTheory.ThresholdsVC1.recIP b t s).toMeasure)
          (DPTheory.ThresholdsVC1.bandAdj r) (8 * b)
          (DPTheory.ThresholdsVC1.privacyLoss b t (r + 4) (DPTheory.ThresholdsVC1.depth (M + 1)))
```

### `DPTheory.ThresholdsVC1.scale_room` (`theorem`, L7075)

```lean
theorem DPTheory.ThresholdsVC1.scale_room :
∀ {ε δ β : ℝ} (M : ℕ),
  0 < ε →
    ε ≤ 1 →
      0 < δ →
        0 < β →
          β ≤ 1 →
            have A := DPTheory.ThresholdsVC1.confidenceScale M ε δ β;
            10 ^ 6 ≤ A ∧
              10 ^ 6 * (↑(DPTheory.ThresholdsVC1.depth M) + 1) ≤ A * ε ∧
                10 ^ 6 * (↑(DPTheory.ThresholdsVC1.depth M) + 1) ≤ A * δ
```

### `DPTheory.ThresholdsVC1.calibration_sizes` (`theorem`, L7093)

```lean
theorem DPTheory.ThresholdsVC1.calibration_sizes :
∀ {ε A : ℝ} {D t : ℕ},
  0 < ε →
    ε ≤ 1 →
      10 ^ 6 ≤ A →
        10 ^ 6 * (↑D + 1) ≤ A * ε →
          t = ⌈64 * Real.log A / (ε / 40)⌉₊ →
            32 ≤ t ∧ (8 * ↑D + 2) * ↑t + 4 ≤ A ^ 2 ∧ Real.exp (-(ε / 40 * (↑t / 10))) ≤ (A ^ 6)⁻¹
```

### `DPTheory.ThresholdsVC1.loss_polynomial` (`theorem`, L7122)

```lean
theorem DPTheory.ThresholdsVC1.loss_polynomial :
∀ {ε δ A : ℝ} {D t r : ℕ},
  ε ≤ 1 →
    10 ^ 6 ≤ A →
      10 ^ 6 * (↑D + 1) ≤ A * δ →
        ↑r + 4 ≤ A ^ 2 →
          2 * ↑t + 1 ≤ A ^ 2 →
            Real.exp (-(ε / 40 * (↑t / 10))) ≤ (A ^ 6)⁻¹ →
              DPTheory.ThresholdsVC1.privacyLoss (ε / 40) t (r + 4) D ≤ δ / 1000
```

### `DPTheory.ThresholdsVC1.scheduled_privacy_loss` (`theorem`, L7153)

```lean
theorem DPTheory.ThresholdsVC1.scheduled_privacy_loss :
∀ {ε δ β : ℝ} (M : ℕ),
  0 < ε →
    ε ≤ 1 →
      0 < δ →
        0 < β →
          β ≤ 1 →
            32 ≤ DPTheory.ThresholdsVC1.blockSize M ε δ β ∧
              DPTheory.ThresholdsVC1.privacyLoss (ε / 40) (DPTheory.ThresholdsVC1.blockSize M ε δ β)
                  (DPTheory.ThresholdsVC1.scheduledRows M ε δ β + 4)
                  (DPTheory.ThresholdsVC1.depth M) ≤
                δ / 1000
```

### `DPTheory.ThresholdsVC1.relax_privacy` (`theorem`, L7172)

```lean
theorem DPTheory.ThresholdsVC1.relax_privacy :
∀ {ε δ : ℝ} {X Y : Type} [inst : MeasurableSpace Y] {A : X → MeasureTheory.Measure Y}
  {adj : X → X → Prop} {e d : ℝ},
  DPTheory.ProbApproxDP A adj e d → e ≤ ε → d ≤ δ → DPTheory.ProbApproxDP A adj ε δ
```

### `DPTheory.ThresholdsVC1.slack_four` (`theorem`, L7177)

```lean
theorem DPTheory.ThresholdsVC1.slack_four :
∀ {e d : ℝ}, e ≤ 1 → 0 ≤ d → DPTheory.ThresholdsVC1.twiceSlack e d ≤ 4 * d
```

### `DPTheory.ThresholdsVC1.recIP_scheduled_private` (`theorem`, L7182)

```lean
theorem DPTheory.ThresholdsVC1.recIP_scheduled_private :
∀ {ε δ β : ℝ} (M : ℕ),
  0 < ε →
    ε ≤ 1 →
      0 < δ →
        0 < β →
          β ≤ 1 →
            DPTheory.ProbApproxDP
              (fun s =>
                (DPTheory.ThresholdsVC1.recIP (ε / 40)
                    (DPTheory.ThresholdsVC1.blockSize (M + 1) ε δ β) s).toMeasure)
              (DPTheory.ThresholdsVC1.bandAdj (DPTheory.ThresholdsVC1.scheduledRows (M + 1) ε δ β))
              (ε / 5) (δ / 1000)
```

### `DPTheory.ThresholdsVC1.recIP_padded_upper` (`theorem`, L7191)

```lean
theorem DPTheory.ThresholdsVC1.recIP_padded_upper :
∀ {ε δ β : ℝ} (M : ℕ),
  0 < ε →
    ε ≤ 1 →
      0 < δ →
        0 < β →
          β ≤ 1 →
            have r := DPTheory.ThresholdsVC1.scheduledRows (M + 1) ε δ β;
            have A :=
              DPTheory.ThresholdsVC1.recIP (ε / 40)
                (DPTheory.ThresholdsVC1.blockSize (M + 1) ε δ β);
            DPTheory.ProbApproxDP
                (fun s => (A (DPTheory.ThresholdsVC1.padRanks r (Fin.last M) s)).toMeasure)
                DPTheory.AddRemoveAdj ε δ ∧
              ∀ (s : Multiset (Fin (M + 1))),
                s.card = r →
                  (A (DPTheory.ThresholdsVC1.padRanks r (Fin.last M) s)).toMeasure
                      {z | ¬DPTheory.ThresholdsVC1.BagInterior s z} ≤
                    ENNReal.ofReal β
```

### `DPTheory.ThresholdsVC1.recIP_private_upper` (`theorem`, L7206)

```lean
theorem DPTheory.ThresholdsVC1.recIP_private_upper :
∀ {ε δ β : ℝ} (M : ℕ),
  0 < ε →
    ε ≤ 1 →
      0 < δ →
        0 < β →
          β ≤ 1 →
            have n := DPTheory.ThresholdsVC1.scheduledRows (M + 1) ε δ β;
            have A := fun x =>
              (DPTheory.ThresholdsVC1.recIP (ε / 40)
                  (DPTheory.ThresholdsVC1.blockSize (M + 1) ε δ β)
                  (DPTheory.ThresholdsVC1.rows x)).toMeasure;
            DPTheory.ProbApproxDP A DPTheory.SubstAdj ε δ ∧ DPTheory.ThresholdsVC1.IPAcc A β
```

### `DPTheory.ThresholdsVC1.scheduled_min` (`theorem`, L7218)

```lean
theorem DPTheory.ThresholdsVC1.scheduled_min :
∀ {ε δ β : ℝ} (M : ℕ),
  0 < ε →
    ε ≤ 1 →
      0 < δ →
        0 < β →
          β ≤ 1 →
            64 ≤ DPTheory.ThresholdsVC1.scheduledRows M ε δ β ∧
              2 * DPTheory.ThresholdsVC1.blockSize M ε δ β ≤
                DPTheory.ThresholdsVC1.scheduledRows M ε δ β
```

### `DPTheory.ThresholdsVC1.schedule_exponential` (`theorem`, L7264)

```lean
theorem DPTheory.ThresholdsVC1.schedule_exponential :
∀ {ε δ β : ℝ} (M : ℕ),
  0 < ε →
    ε ≤ 1 →
      0 < δ →
        0 < β →
          β ≤ 1 →
            have b := ε / 40;
            have t := DPTheory.ThresholdsVC1.blockSize M ε δ β;
            64 ≤ b * ↑t ∧
              2 * Real.exp (-(b * (↑t / 10))) ≤ β ∧ 2 * Real.exp (-(b * (↑t / 10))) ≤ δ / 2
```

### `DPTheory.ThresholdsVC1.sample_decay` (`theorem`, L7296)

```lean
theorem DPTheory.ThresholdsVC1.sample_decay :
∀ {α : ℝ} {r n : ℕ},
  64 * ↑r ≤ ↑n * α →
    2 * ↑r - ↑n * (1 - Real.exp (-1)) * (α / 8) ≤ -↑r ∧ ↑r - ↑n * (1 - Real.exp (-1)) * α ≤ -↑r
```

### `DPTheory.ThresholdsVC1.validation_budget` (`theorem`, L7305)

```lean
theorem DPTheory.ThresholdsVC1.validation_budget :
∀ {β α : ℝ} {J m : ℕ} {b : ℝ},
  0 < β → ↑J + Real.log (1 / β) ≤ ↑m * b * α / 4 → 2 ^ J * Real.exp (-(↑m * b * α / 4)) ≤ β
```

### `DPTheory.ThresholdsVC1.recIP_threshold_upper` (`theorem`, L7321)

```lean
theorem DPTheory.ThresholdsVC1.recIP_threshold_upper :
∀ {n : ℕ} {ε δ β α : ℝ} (N : ℕ),
  0 < ε →
    ε ≤ 1 →
      0 < δ →
        0 < β →
          β ≤ 1 →
            0 ≤ α →
              64 * ↑(DPTheory.ThresholdsVC1.scheduledRows (N + 1) ε δ β) ≤ ↑n * α →
                ∃ A,
                  DPTheory.ProbApproxDP (fun s => (A s).toMeasure) DPTheory.HammingAdj ε δ ∧
                    DPTheory.ThresholdsVC1.PAC DPTheory.ThresholdsVC1.threshold A α (2 * β)
```

### `DPTheory.ThresholdsVC1.recIP_vc_upper` (`theorem`, L7350)

```lean
theorem DPTheory.ThresholdsVC1.recIP_vc_upper :
∀ {n N : ℕ} {ε δ β α : ℝ} {X H : Type} [inst : Fintype X] [inst_1 : DecidableEq X]
  [inst_2 : Fintype H] [inst_3 : MeasurableSpace H] [DiscreteMeasurableSpace H] {f : H → X → Bool}
  {J m L : ℕ},
  DPTheory.ThresholdsVC1.VCOne f →
    DPTheory.ThresholdsVC1.LdimLE f L →
      2 ^ (L + 1) ≤ N + 1 →
        ∀ (base : H),
          0 < ε →
            ε ≤ 1 →
              0 < δ →
                0 < β →
                  β ≤ 1 →
                    0 ≤ α →
                      1 / (↑J + 1) ≤ α / 8 →
                        2 * DPTheory.ThresholdsVC1.scheduledRows (N + 1) ε δ β ≤ n →
                          64 * ↑(DPTheory.ThresholdsVC1.scheduledRows (N + 1) ε δ β) ≤ ↑n * α →
                            ↑J + Real.log (1 / β) ≤ ↑m * (ε / 40) * α / 4 →
                              ∃ A,
                                DPTheory.ProbApproxDP (fun s => (A s).toMeasure) DPTheory.HammingAdj
                                    ε δ ∧
                                  DPTheory.ThresholdsVC1.PAC f A α (4 * β)
```

### `DPTheory.ThresholdsVC1.constant_positive` (`theorem`, L7426)

```lean
theorem DPTheory.ThresholdsVC1.constant_positive :
∀ {ε γ : ℝ},
  0 < ε →
    ε ≤ 1 →
      0 < γ →
        0 < DPTheory.ThresholdsVC1.lowerConstant γ ∧ 0 < DPTheory.ThresholdsVC1.upperConstant ε γ
```

### `DPTheory.ThresholdsVC1.rateStart_spec` (`theorem`, L7436)

```lean
theorem DPTheory.ThresholdsVC1.rateStart_spec :
∀ {ε c γ : ℝ} {k : ℕ},
  DPTheory.ThresholdsVC1.rateStart ε c γ ≤ k →
    1024 ≤ k ∧
      DPTheory.ThresholdsVC1.upperConstant ε γ ≤ ↑k ∧
        1 / c ≤ ↑k ∧ Real.exp (4 * Real.log 81 / min γ 1) ≤ ↑k
```

### `DPTheory.ThresholdsVC1.lower_rate` (`theorem`, L7443)

```lean
theorem DPTheory.ThresholdsVC1.lower_rate :
∀ {n : ℕ} {ε c γ : ℝ} {k : ℕ},
  0 < γ →
    DPTheory.ThresholdsVC1.rateStart ε c γ ≤ k →
      ∀ {a : ℝ},
        1 < a →
          a ≤ 81 →
            (k / 16 + 1) * ⌊Real.log ↑(k / 16) * min γ 1 / Real.log a⌋₊ < n →
              DPTheory.ThresholdsVC1.lowerConstant γ * DPTheory.ThresholdsVC1.sampleRate k < ↑n
```

### `DPTheory.ThresholdsVC1.upper_rate` (`theorem`, L7477)

```lean
theorem DPTheory.ThresholdsVC1.upper_rate :
∀ {ε : ℝ} {M k : ℕ},
  0 < ε →
    ε ≤ 1 →
      1024 ≤ k →
        DPTheory.ThresholdsVC1.logStar M + 1 ≤ 2 * k →
          ∀ (γ : ℝ),
            512 *
                ↑(DPTheory.ThresholdsVC1.scheduledRows M ε (DPTheory.ThresholdsVC1.rateSlack ε γ M)
                    (1 / 16)) ≤
              DPTheory.ThresholdsVC1.upperConstant ε γ * DPTheory.ThresholdsVC1.sampleRate k
```

### `DPTheory.ThresholdsVC1.rate_conversion` (`theorem`, L7513)

```lean
theorem DPTheory.ThresholdsVC1.rate_conversion :
∀ {n : ℕ} {ε c γ : ℝ} {M k : ℕ},
  0 < ε →
    ε ≤ 1 →
      0 < c →
        0 < γ →
          DPTheory.ThresholdsVC1.rateStart ε c γ ≤ k →
            k ≤ DPTheory.ThresholdsVC1.logStar M + 1 →
              DPTheory.ThresholdsVC1.logStar M + 1 ≤ 2 * k →
                0 < n →
                  n ≤
                      512 *
                        DPTheory.ThresholdsVC1.scheduledRows M ε
                          (DPTheory.ThresholdsVC1.rateSlack ε γ M) (1 / 16) →
                    ↑n ≤
                        DPTheory.ThresholdsVC1.upperConstant ε γ *
                          DPTheory.ThresholdsVC1.sampleRate k ∧
                      DPTheory.ThresholdsVC1.rateSlack ε γ M ≤
                        DPTheory.ThresholdsVC1.powerSlack c γ n
```

### `DPTheory.ThresholdsVC1.logStar_mono` (`theorem`, L7556)

```lean
theorem DPTheory.ThresholdsVC1.logStar_mono :
∀ {a b : ℕ}, a ≤ b → DPTheory.ThresholdsVC1.logStar a ≤ DPTheory.ThresholdsVC1.logStar b
```

### `DPTheory.ThresholdsVC1.successor_height` (`theorem`, L7559)

```lean
theorem DPTheory.ThresholdsVC1.successor_height :
∀ (M : ℕ), DPTheory.ThresholdsVC1.logStar (M + 1) ≤ DPTheory.ThresholdsVC1.logStar M + 1
```

### `DPTheory.ThresholdsVC1.vc_height` (`theorem`, L7564)

```lean
theorem DPTheory.ThresholdsVC1.vc_height :
∀ (L : ℕ),
  DPTheory.ThresholdsVC1.logStar L ≤ DPTheory.ThresholdsVC1.logStar (2 ^ (L + 1)) ∧
    DPTheory.ThresholdsVC1.logStar (2 ^ (L + 1)) ≤ DPTheory.ThresholdsVC1.logStar L + 2
```

### `DPTheory.ThresholdsVC1.powerSlack_bound` (`theorem`, L7572)

```lean
theorem DPTheory.ThresholdsVC1.powerSlack_bound :
∀ {c : ℝ},
  c ≤ 1 / 100 →
    ∀ (γ : ℝ) (n : ℕ), DPTheory.ThresholdsVC1.powerSlack c γ n ≤ 1 / (100 * ↑n ^ (1 + γ))
```

### `DPTheory.ThresholdsVC1.rateSlack_pos` (`theorem`, L7577)

```lean
theorem DPTheory.ThresholdsVC1.rateSlack_pos :
∀ {ε : ℝ}, 0 < ε → ∀ (γ : ℝ) (M : ℕ), 0 < DPTheory.ThresholdsVC1.rateSlack ε γ M
```

### `DPTheory.ThresholdsVC1.rate_budget` (`theorem`, L7581)

```lean
theorem DPTheory.ThresholdsVC1.rate_budget :
∀ {ε : ℝ} {M k : ℕ} {c γ : ℝ},
  0 < ε →
    ε ≤ 1 →
      0 < c →
        0 < γ →
          DPTheory.ThresholdsVC1.rateStart ε c γ ≤ k →
            k ≤ DPTheory.ThresholdsVC1.logStar M →
              DPTheory.ThresholdsVC1.logStar M ≤ k + 2 →
                ∀ {a : ℕ},
                  1 ≤ a →
                    a ≤ 512 →
                      have r :=
                        DPTheory.ThresholdsVC1.scheduledRows M ε
                          (DPTheory.ThresholdsVC1.rateSlack ε γ M) (1 / 16);
                      0 < a * r ∧
                        ↑(a * r) ≤
                            DPTheory.ThresholdsVC1.upperConstant ε γ *
                              DPTheory.ThresholdsVC1.sampleRate k ∧
                          DPTheory.ThresholdsVC1.rateSlack ε γ M ≤
                            DPTheory.ThresholdsVC1.powerSlack c γ (a * r)
```

### `DPTheory.ThresholdsVC1.ip_matching` (`theorem`, L7601)

```lean
theorem DPTheory.ThresholdsVC1.ip_matching :
∀ {N : ℕ} {ε c γ : ℝ},
  0 < ε →
    ε ≤ 1 →
      0 < c →
        c ≤ 1 / 100 →
          0 < γ →
            DPTheory.ThresholdsVC1.rateStart ε c γ ≤ DPTheory.ThresholdsVC1.logStar N →
              (∃ n,
                  0 < n ∧
                    ↑n ≤
                        DPTheory.ThresholdsVC1.upperConstant ε γ *
                          DPTheory.ThresholdsVC1.sampleRate (DPTheory.ThresholdsVC1.logStar N) ∧
                      ∃ A,
                        DPTheory.ProbApproxDP A DPTheory.HammingAdj ε
                            (DPTheory.ThresholdsVC1.powerSlack c γ n) ∧
                          DPTheory.ThresholdsVC1.IPAcc A (1 / 4)) ∧
                ∀ (n : ℕ),
                  0 < n →
                    ∀ (A : (Fin n → Fin N) → MeasureTheory.Measure (Fin N)),
                      DPTheory.ProbApproxDP A DPTheory.HammingAdj ε
                          (DPTheory.ThresholdsVC1.powerSlack c γ n) →
                        DPTheory.ThresholdsVC1.IPAcc A (1 / 4) →
                          DPTheory.ThresholdsVC1.lowerConstant γ *
                              DPTheory.ThresholdsVC1.sampleRate (DPTheory.ThresholdsVC1.logStar N) <
                            ↑n
```

### `DPTheory.ThresholdsVC1.threshold_matching` (`theorem`, L7630)

```lean
theorem DPTheory.ThresholdsVC1.threshold_matching :
∀ {N : ℕ} {ε c γ : ℝ},
  0 < ε →
    ε ≤ 1 →
      0 < c →
        c ≤ 1 / 100 →
          0 < γ →
            DPTheory.ThresholdsVC1.rateStart ε c γ ≤ DPTheory.ThresholdsVC1.logStar N →
              (∃ n,
                  0 < n ∧
                    ↑n ≤
                        DPTheory.ThresholdsVC1.upperConstant ε γ *
                          DPTheory.ThresholdsVC1.sampleRate (DPTheory.ThresholdsVC1.logStar N) ∧
                      ∃ A,
                        DPTheory.ProbApproxDP (fun s => (A s).toMeasure) DPTheory.HammingAdj ε
                            (DPTheory.ThresholdsVC1.powerSlack c γ n) ∧
                          DPTheory.ThresholdsVC1.PAC DPTheory.ThresholdsVC1.threshold A (1 / 4)
                            (1 / 4)) ∧
                ∀ (n : ℕ),
                  0 < n →
                    ∀ (A : DPTheory.ThresholdsVC1.Learner n N),
                      DPTheory.ProbApproxDP (fun s => (A s).toMeasure) DPTheory.HammingAdj ε
                          (DPTheory.ThresholdsVC1.powerSlack c γ n) →
                        DPTheory.ThresholdsVC1.PAC DPTheory.ThresholdsVC1.threshold A (1 / 4)
                            (1 / 4) →
                          DPTheory.ThresholdsVC1.lowerConstant γ *
                              DPTheory.ThresholdsVC1.sampleRate (DPTheory.ThresholdsVC1.logStar N) <
                            ↑n
```

### `DPTheory.ThresholdsVC1.vc_one_matching` (`theorem`, L7652)

```lean
theorem DPTheory.ThresholdsVC1.vc_one_matching :
∀ {ε c γ : ℝ} {L : ℕ},
  0 < ε →
    ε ≤ 1 →
      0 < c →
        c ≤ 1 / 100 →
          0 < γ →
            DPTheory.ThresholdsVC1.rateStart ε c γ ≤ DPTheory.ThresholdsVC1.logStar L →
              (∃ n,
                  0 < n ∧
                    ↑n ≤
                        DPTheory.ThresholdsVC1.upperConstant ε γ *
                          DPTheory.ThresholdsVC1.sampleRate (DPTheory.ThresholdsVC1.logStar L) ∧
                      ∀ (X H : Type) [inst : Fintype X] [inst_1 : DecidableEq X]
                        [inst_2 : Fintype H] [Nonempty H] [inst_4 : MeasurableSpace H]
                        [DiscreteMeasurableSpace H] (f : H → X → Bool),
                        DPTheory.ThresholdsVC1.VCOne f →
                          DPTheory.ThresholdsVC1.LdimLE f L →
                            ∃ A,
                              DPTheory.ProbApproxDP (fun s => (A s).toMeasure) DPTheory.HammingAdj ε
                                  (DPTheory.ThresholdsVC1.powerSlack c γ n) ∧
                                DPTheory.ThresholdsVC1.PAC f A (1 / 4) (1 / 4)) ∧
                ∀ (n : ℕ),
                  0 < n →
                    ∃ f,
                      DPTheory.ThresholdsVC1.VCOne f ∧
                        DPTheory.ThresholdsVC1.LdimLE f L ∧
                          ∀ (A : DPTheory.ThresholdsVC1.Learner n L),
                            DPTheory.ProbApproxDP (fun s => (A s).toMeasure) DPTheory.HammingAdj ε
                                (DPTheory.ThresholdsVC1.powerSlack c γ n) →
                              DPTheory.ThresholdsVC1.PAC f A (1 / 4) (1 / 4) →
                                DPTheory.ThresholdsVC1.lowerConstant γ *
                                    DPTheory.ThresholdsVC1.sampleRate
                                      (DPTheory.ThresholdsVC1.logStar L) <
                                  ↑n
```

## 3. Compiled Non-Vacuity Witnesses (18)

### `DPTheory.ThresholdsVC1.pac_witness` (`theorem`, L536)

```lean
theorem DPTheory.ThresholdsVC1.pac_witness :
∀ {n : ℕ} {β α : ℝ} {X H : Type} [inst : Fintype X] [inst_1 : Fintype H] [Nonempty X]
  {f : H → X → Bool} {A : (Fin n → X × Bool) → PMF H},
  DPTheory.ThresholdsVC1.PAC f A α β →
    ∀ (t : H) (p : PMF X),
      (∀ (h : H), h ≠ t → α < DPTheory.ThresholdsVC1.risk p (f h) (f t)) →
        ∃ s, 1 - β ≤ ((A (DPTheory.ThresholdsVC1.labeled f t s)) t).toReal
```

### `DPTheory.ThresholdsVC1.ip_witness` (`theorem`, L785)

```lean
theorem DPTheory.ThresholdsVC1.ip_witness :
DPTheory.ProbApproxDP (DPTheory.ThresholdsVC1.ip 1) DPTheory.HammingAdj 1 0 ∧
  DPTheory.ThresholdsVC1.IPAcc (DPTheory.ThresholdsVC1.ip 1) (1 / 4)
```

### `DPTheory.ThresholdsVC1.threshold_witness` (`theorem`, L805)

```lean
theorem DPTheory.ThresholdsVC1.threshold_witness :
DPTheory.ThresholdsVC1.VCOne DPTheory.ThresholdsVC1.threshold ∧
  DPTheory.ProbApproxDP
      (fun s => (DPTheory.ThresholdsVC1.learn DPTheory.ThresholdsVC1.threshold 1 s).toMeasure)
      DPTheory.HammingAdj 1 0 ∧
    DPTheory.ThresholdsVC1.PAC DPTheory.ThresholdsVC1.threshold
      (DPTheory.ThresholdsVC1.learn DPTheory.ThresholdsVC1.threshold 1) (1 / 4) (1 / 4)
```

### `DPTheory.ThresholdsVC1.ip_lower_witness` (`theorem`, L812)

```lean
theorem DPTheory.ThresholdsVC1.ip_lower_witness :
∀ (M : (Fin 1 → Fin 4) → MeasureTheory.Measure (Fin 4)),
  DPTheory.ProbApproxDP M DPTheory.HammingAdj 1 (1 / 100) → ¬DPTheory.ThresholdsVC1.IPAcc M (1 / 4)
```

### `DPTheory.ThresholdsVC1.threshold_lower_witness` (`theorem`, L819)

```lean
theorem DPTheory.ThresholdsVC1.threshold_lower_witness :
∀ (A : (Fin 1 → Fin 3 × Bool) → PMF (Fin 4)),
  DPTheory.ProbApproxDP (fun s => (A s).toMeasure) DPTheory.HammingAdj 1 (1 / 100) →
    ¬DPTheory.ThresholdsVC1.PAC DPTheory.ThresholdsVC1.threshold A (1 / 4) (1 / 4)
```

### `DPTheory.ThresholdsVC1.large_ip_lower_witness` (`theorem`, L1276)

```lean
theorem DPTheory.ThresholdsVC1.large_ip_lower_witness :
∀
  (M :
    (Fin 10 → Fin (DPTheory.ThresholdsVC1.tower 144)) →
      MeasureTheory.Measure (Fin (DPTheory.ThresholdsVC1.tower 144))),
  DPTheory.ProbApproxDP M DPTheory.HammingAdj 1 (1 / (100 * 10 ^ 2)) →
    ¬DPTheory.ThresholdsVC1.IPAcc M (1 / 4)
```

### `DPTheory.ThresholdsVC1.large_threshold_lower_witness` (`theorem`, L1785)

```lean
theorem DPTheory.ThresholdsVC1.large_threshold_lower_witness :
∀ (A : DPTheory.ThresholdsVC1.Learner 82 (DPTheory.ThresholdsVC1.tower 1296)),
  DPTheory.ProbApproxDP (fun s => (A s).toMeasure) DPTheory.HammingAdj 1 (1 / (100 * 82 ^ 2)) →
    ¬DPTheory.ThresholdsVC1.PAC DPTheory.ThresholdsVC1.threshold A (1 / 4) (1 / 4)
```

### `DPTheory.ThresholdsVC1.randomBits_witness` (`theorem`, L1795)

```lean
theorem DPTheory.ThresholdsVC1.randomBits_witness :
DPTheory.ProbApproxDP (fun x => (DPTheory.ThresholdsVC1.randomBits (Fin 3)).toMeasure)
    DPTheory.HammingAdj 0 0 ∧
  (DPTheory.ThresholdsVC1.eventMass (DPTheory.ThresholdsVC1.randomBits (Fin 3)) fun g =>
      g 0 ≠ g 1) =
    1 / 2
```

### `DPTheory.ThresholdsVC1.pointwise_witness` (`theorem`, L1800)

```lean
theorem DPTheory.ThresholdsVC1.pointwise_witness :
DPTheory.ProbApproxDP (fun s => (DPTheory.ThresholdsVC1.learn id 1 s).toMeasure) DPTheory.HammingAdj
    1 0 ∧
  (DPTheory.ThresholdsVC1.eventMass (DPTheory.ThresholdsVC1.learn id 1 fun x => (0, true)) fun g =>
      g 0 ≠ true) <
    1 / 4
```

### `DPTheory.ThresholdsVC1.erased_witness` (`theorem`, L1929)

```lean
theorem DPTheory.ThresholdsVC1.erased_witness :
∀ {n N : ℕ} {δ : ℝ} {m u : ℕ} {η : ℝ} [inst : NeZero N],
  4 ≤ m →
    ∀ {A : DPTheory.ThresholdsVC1.Improper n N},
      DPTheory.ProbApproxDP (fun s => (A s).toMeasure) DPTheory.HammingAdj 1 δ →
        DPTheory.ThresholdsVC1.AgreesPAC A →
          n ≤ (m + 1) * u →
            0 ≤ η →
              60 ^ u * (η + δ) < 3 / (4 * ↑m) →
                ∀ (x : Fin (m + 1) → Fin N),
                  StrictMono x →
                    ∃ i w,
                      η ≤
                        ((A (DPTheory.ThresholdsVC1.erased x i w)).toMeasure
                            (DPTheory.ThresholdsVC1.cutEvent x i)).toReal
```

### `DPTheory.ThresholdsVC1.singleton_witness` (`theorem`, L2346)

```lean
theorem DPTheory.ThresholdsVC1.singleton_witness :
DPTheory.ThresholdsVC1.VCOne DPTheory.ThresholdsVC1.singletonClass ∧
  DPTheory.ProbApproxDP
      (fun s => (DPTheory.ThresholdsVC1.learn DPTheory.ThresholdsVC1.singletonClass 1 s).toMeasure)
      DPTheory.HammingAdj 1 0 ∧
    DPTheory.ThresholdsVC1.PAC DPTheory.ThresholdsVC1.singletonClass
      (DPTheory.ThresholdsVC1.learn DPTheory.ThresholdsVC1.singletonClass 1) (1 / 4) (1 / 4)
```

### `DPTheory.ThresholdsVC1.vc_lower_witness` (`theorem`, L2367)

```lean
theorem DPTheory.ThresholdsVC1.vc_lower_witness :
∃ f,
  DPTheory.ThresholdsVC1.VCOne f ∧
    DPTheory.ThresholdsVC1.LdimLE f (DPTheory.ThresholdsVC1.tower 1296) ∧
      ∀ (A : DPTheory.ThresholdsVC1.Learner 82 (DPTheory.ThresholdsVC1.tower 1296)),
        DPTheory.ProbApproxDP (fun s => (A s).toMeasure) DPTheory.HammingAdj 1
            (1 / (100 * 82 ^ 2)) →
          ¬DPTheory.ThresholdsVC1.PAC f A (1 / 4) (1 / 4)
```

### `DPTheory.ThresholdsVC1.output_witness` (`theorem`, L2379)

```lean
theorem DPTheory.ThresholdsVC1.output_witness :
∀ (A : DPTheory.ThresholdsVC1.Improper 61 (DPTheory.ThresholdsVC1.tower 960)),
  DPTheory.ProbApproxDP (fun s => (A s).toMeasure) DPTheory.HammingAdj 1 (1 / (100 * 61 ^ 2)) →
    DPTheory.ThresholdsVC1.AgreesPAC A →
      ∃ S t,
        (∀ (j : Fin 61), DPTheory.ThresholdsVC1.threshold t (S j).1 = (S j).2) ∧
          ∀ (F : Finset (Fin (DPTheory.ThresholdsVC1.tower 960) → Bool)),
            DPTheory.ThresholdsVC1.VCAtMost F (DPTheory.ThresholdsVC1.tower 320) →
              (A S).toMeasure.real ↑F < 1 - 1 / (8 * 60 ^ 2)
```

### `DPTheory.ThresholdsVC1.row_wrapper_witness` (`theorem`, L3136)

```lean
theorem DPTheory.ThresholdsVC1.row_wrapper_witness :
∀ {N : ℕ},
  DPTheory.ProbApproxDP
      (fun s =>
        (DPTheory.ThresholdsVC1.uniformRow
            (DPTheory.ThresholdsVC1.padRanks 32 (Fin.last N) s)).toMeasure)
      DPTheory.AddRemoveAdj 0 (1 / 32) ∧
    ∀ (s : Multiset (Fin (N + 1))),
      s.card = 32 →
        (DPTheory.ThresholdsVC1.uniformRow
                (DPTheory.ThresholdsVC1.padRanks 32 (Fin.last N) s)).toMeasure
            {z | ¬DPTheory.ThresholdsVC1.BagInterior s z} =
          0
```

### `DPTheory.ThresholdsVC1.row_vc_threshold_witness` (`theorem`, L3143)

```lean
theorem DPTheory.ThresholdsVC1.row_vc_threshold_witness :
∀ {N : ℕ},
  DPTheory.ThresholdsVC1.VCOne DPTheory.ThresholdsVC1.threshold ∧
    DPTheory.ProbApproxDP
        (fun s => (DPTheory.ThresholdsVC1.fromIP 16 DPTheory.ThresholdsVC1.uniformRow s).toMeasure)
        DPTheory.HammingAdj 0 (1 / 8) ∧
      DPTheory.ThresholdsVC1.PAC DPTheory.ThresholdsVC1.threshold
        (DPTheory.ThresholdsVC1.fromIP 16 DPTheory.ThresholdsVC1.uniformRow) (1 / 4) (1 / 4)
```

### `DPTheory.ThresholdsVC1.recIP_base_witness` (`theorem`, L3837)

```lean
theorem DPTheory.ThresholdsVC1.recIP_base_witness :
DPTheory.ProbApproxDP
    (fun x => (DPTheory.ThresholdsVC1.recIP (1 / 2) 8 (DPTheory.ThresholdsVC1.rows x)).toMeasure)
    DPTheory.SubstAdj 1 0 ∧
  DPTheory.ThresholdsVC1.IPAcc
    (fun x => (DPTheory.ThresholdsVC1.recIP (1 / 2) 8 (DPTheory.ThresholdsVC1.rows x)).toMeasure)
    (1 / 4)
```

### `DPTheory.ThresholdsVC1.recIP_accuracy_witness` (`theorem`, L5505)

```lean
theorem DPTheory.ThresholdsVC1.recIP_accuracy_witness :
∃ M,
  DPTheory.ThresholdsVC1.depth (M + 1) = 3 ∧
    100 * 10000000 < Nat.clog 2 (M + 1) ∧
      DPTheory.ThresholdsVC1.scheduledRows (M + 1) 1 (DPTheory.ThresholdsVC1.squareSlack 10000000)
            (1 / 4) ≤
          10000000 ∧
        DPTheory.ThresholdsVC1.IPAcc
            (fun x =>
              (DPTheory.ThresholdsVC1.recIP (1 / 40)
                  (DPTheory.ThresholdsVC1.blockSize (M + 1) 1
                    (DPTheory.ThresholdsVC1.squareSlack 10000000) (1 / 4))
                  (DPTheory.ThresholdsVC1.rows x)).toMeasure)
            (1 / 4) ∧
          ∀ (q : MeasureTheory.Measure (Fin (M + 1))),
            MeasureTheory.IsProbabilityMeasure q →
              ¬DPTheory.ThresholdsVC1.IPAcc (fun x => q) (1 / 4)
```

### `DPTheory.ThresholdsVC1.recIP_private_witness` (`theorem`, L7227)

```lean
theorem DPTheory.ThresholdsVC1.recIP_private_witness :
∃ M n,
  DPTheory.ThresholdsVC1.depth (M + 1) = 3 ∧
    64 ≤ n ∧
      100 * n < Nat.clog 2 (M + 1) ∧
        ∃ t,
          have A := fun x =>
            (DPTheory.ThresholdsVC1.recIP (1 / 40) t (DPTheory.ThresholdsVC1.rows x)).toMeasure;
          DPTheory.ProbApproxDP A DPTheory.HammingAdj 1 (DPTheory.ThresholdsVC1.squareSlack n) ∧
            DPTheory.ThresholdsVC1.IPAcc A (1 / 4) ∧
              ∀ (q : MeasureTheory.Measure (Fin (M + 1))),
                MeasureTheory.IsProbabilityMeasure q →
                  ¬DPTheory.ThresholdsVC1.IPAcc (fun x => q) (1 / 4)
```

## 4. Negative-Control / Anti-Gaming Theorems (6)

### `DPTheory.ThresholdsVC1.zero_rejected` (`theorem`, L735)

```lean
theorem DPTheory.ThresholdsVC1.zero_rejected :
∀ {n : ℕ} (ε δ : ℝ), ¬DPTheory.ProbApproxDP (fun x => 0) DPTheory.HammingAdj ε δ
```

### `DPTheory.ThresholdsVC1.exact_rejected` (`theorem`, L741)

```lean
theorem DPTheory.ThresholdsVC1.exact_rejected :
∀ {n : ℕ} {δ : ℝ} (ε : ℝ),
  δ < 1 →
    ∀ (f : (Fin n → Fin 4) → Fin 4),
      (∀ (s : Fin n → Fin 4), DPTheory.ThresholdsVC1.Interior s (f s)) →
        ¬DPTheory.ProbApproxDP (fun x => MeasureTheory.Measure.dirac (f x)) DPTheory.HammingAdj ε δ
```

### `DPTheory.ThresholdsVC1.independent_ip_rejected` (`theorem`, L762)

```lean
theorem DPTheory.ThresholdsVC1.independent_ip_rejected :
∀ {n : ℕ} (q : MeasureTheory.Measure (Fin 4)) [MeasureTheory.IsProbabilityMeasure q],
  ¬DPTheory.ThresholdsVC1.IPAcc (fun x => q) (1 / 4)
```

### `DPTheory.ThresholdsVC1.independent_threshold_rejected` (`theorem`, L770)

```lean
theorem DPTheory.ThresholdsVC1.independent_threshold_rejected :
∀ {n : ℕ} (q : PMF (Fin 4)),
  ¬DPTheory.ThresholdsVC1.PAC DPTheory.ThresholdsVC1.threshold (fun x => q) (1 / 4) (1 / 4)
```

### `DPTheory.ThresholdsVC1.independent_singleton_rejected` (`theorem`, L2354)

```lean
theorem DPTheory.ThresholdsVC1.independent_singleton_rejected :
∀ {n : ℕ} (q : PMF (Fin 3)),
  ¬DPTheory.ThresholdsVC1.PAC DPTheory.ThresholdsVC1.singletonClass (fun x => q) (1 / 4) (1 / 4)
```

### `DPTheory.ThresholdsVC1.pure_threshold_rejected` (`theorem`, L3161)

```lean
theorem DPTheory.ThresholdsVC1.pure_threshold_rejected :
∀ {n N : ℕ} [NeZero N],
  2 * 3 ^ n ≤ N →
    ∀ (A : (Fin n → Fin N × Bool) → PMF (Fin (N + 1))),
      ¬(DPTheory.ProbApproxDP (fun s => (A s).toMeasure) DPTheory.HammingAdj 1 0 ∧
          DPTheory.ThresholdsVC1.PAC DPTheory.ThresholdsVC1.threshold A (1 / 4) (1 / 4))
```

## 5. Index of Remaining Public Declarations (2)

| Line | Kind | Declaration |
|---:|---|---|
| L638 | `def` | `DPTheory.ThresholdsVC1.flipAt` |
| L641 | `def` | `DPTheory.ThresholdsVC1.flipEquiv` |
