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
| Headline Transitive Local Defs Included | 122 / 122 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 18 |
| Negative-Control / Anti-Gaming Theorems | 6 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (155)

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

### `DPTheory.ThresholdsVC1.flat` (`def`, L1334)

```lean
def DPTheory.ThresholdsVC1.flat :
(X : Type) → [Fintype X] → [Nonempty X] → PMF X
:=
fun X [Fintype X] [Nonempty X] => DPTheory.weightedPMF (fun x => 1) ⋯ ⋯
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

### `DPTheory.ThresholdsVC1.erased` (`def`, L1926)

```lean
def DPTheory.ThresholdsVC1.erased :
{n N m : ℕ} →
  [NeZero N] → (Fin (m + 1) → Fin N) → Fin m → (Fin n → Fin (m + 1)) → Fin n → Fin N × Bool
:=
fun {n N m} [NeZero N] x i w j =>
  if w j = i.castSucc ∨ w j = i.succ then (0, true) else DPTheory.ThresholdsVC1.training x w j
```

### `DPTheory.ThresholdsVC1.VCAtMost` (`def`, L2033)

```lean
def DPTheory.ThresholdsVC1.VCAtMost :
{N : ℕ} → Finset (Fin N → Bool) → ℕ → Prop
:=
fun {N} F v => ¬∃ x, ∀ (b : Fin (v + 1) → Bool), ∃ g ∈ F, g ∘ x = b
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

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (20)

### `DPTheory.ThresholdsVC1.randomBits_separation` (`theorem`, L675)

```lean
theorem DPTheory.ThresholdsVC1.randomBits_separation :
∀ {X : Type} [inst : Fintype X] [inst_1 : DecidableEq X] {x y : X},
  x ≠ y →
    (DPTheory.ThresholdsVC1.eventMass (DPTheory.ThresholdsVC1.randomBits X) fun g => g x ≠ g y) =
      1 / 2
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

## 5. Index of Remaining Public Declarations (367)

| Line | Kind | Declaration |
|---:|---|---|
| L171 | `theorem` | `DPTheory.ThresholdsVC1.tower_strict` |
| L174 | `theorem` | `DPTheory.ThresholdsVC1.tower_exists` |
| L178 | `theorem` | `DPTheory.ThresholdsVC1.logStar_le` |
| L182 | `theorem` | `DPTheory.ThresholdsVC1.logStar_tower` |
| L188 | `theorem` | `DPTheory.ThresholdsVC1.shrink_steps` |
| L207 | `theorem` | `DPTheory.ThresholdsVC1.depth_bound` |
| L212 | `theorem` | `DPTheory.ThresholdsVC1.size_invariant` |
| L225 | `theorem` | `DPTheory.ThresholdsVC1.count_change` |
| L245 | `theorem` | `DPTheory.ThresholdsVC1.score_change` |
| L256 | `theorem` | `DPTheory.ThresholdsVC1.median_score` |
| L287 | `theorem` | `DPTheory.ThresholdsVC1.ip_private` |
| L295 | `theorem` | `DPTheory.ThresholdsVC1.ip_tail` |
| L316 | `theorem` | `DPTheory.ThresholdsVC1.ip_packing` |
| L343 | `theorem` | `DPTheory.ThresholdsVC1.learn_private` |
| L356 | `theorem` | `DPTheory.ThresholdsVC1.mass_one` |
| L367 | `theorem` | `DPTheory.ThresholdsVC1.iid_mass` |
| L382 | `theorem` | `DPTheory.ThresholdsVC1.realizable_atom` |
| L400 | `def` | `DPTheory.ThresholdsVC1.decay` |
| L402 | `theorem` | `DPTheory.ThresholdsVC1.mean_atom` |
| L431 | `theorem` | `DPTheory.ThresholdsVC1.finite_pac` |
| L449 | `theorem` | `DPTheory.ThresholdsVC1.threshold_pac` |
| L462 | `theorem` | `DPTheory.ThresholdsVC1.threshold_vc` |
| L472 | `theorem` | `DPTheory.ThresholdsVC1.bool_other` |
| L474 | `theorem` | `DPTheory.ThresholdsVC1.laminar` |
| L493 | `theorem` | `DPTheory.ThresholdsVC1.chain_identifies` |
| L506 | `theorem` | `DPTheory.ThresholdsVC1.binary_search` |
| L573 | `theorem` | `DPTheory.ThresholdsVC1.pac_packing` |
| L592 | `theorem` | `DPTheory.ThresholdsVC1.two_points` |
| L611 | `theorem` | `DPTheory.ThresholdsVC1.threshold_packing` |
| L638 | `def` | `DPTheory.ThresholdsVC1.flipAt` |
| L641 | `def` | `DPTheory.ThresholdsVC1.flipEquiv` |
| L648 | `theorem` | `DPTheory.ThresholdsVC1.paired_mass` |
| L669 | `theorem` | `DPTheory.ThresholdsVC1.randomBits_private` |
| L685 | `theorem` | `DPTheory.ThresholdsVC1.pointwise_private` |
| L691 | `theorem` | `DPTheory.ThresholdsVC1.pointwise_error` |
| L718 | `theorem` | `DPTheory.ThresholdsVC1.ip_upper` |
| L778 | `theorem` | `DPTheory.ThresholdsVC1.exp_four` |
| L792 | `theorem` | `DPTheory.ThresholdsVC1.pac_numerics` |
| L842 | `theorem` | `DPTheory.ThresholdsVC1.append_cast` |
| L846 | `theorem` | `DPTheory.ThresholdsVC1.append_last` |
| L849 | `theorem` | `DPTheory.ThresholdsVC1.reservoir` |
| L915 | `theorem` | `DPTheory.ThresholdsVC1.finite_ramsey` |
| L965 | `def` | `DPTheory.ThresholdsVC1.gap` |
| L968 | `theorem` | `DPTheory.ThresholdsVC1.gaps_cover` |
| L985 | `theorem` | `DPTheory.ThresholdsVC1.heavy_gap` |
| L1002 | `def` | `DPTheory.ThresholdsVC1.slide` |
| L1007 | `theorem` | `DPTheory.ThresholdsVC1.slide_mono` |
| L1013 | `theorem` | `DPTheory.ThresholdsVC1.gaps_disjoint` |
| L1025 | `theorem` | `DPTheory.ThresholdsVC1.block_word` |
| L1039 | `theorem` | `DPTheory.ThresholdsVC1.erasure_packing` |
| L1082 | `theorem` | `DPTheory.ThresholdsVC1.square_le_pow` |
| L1087 | `theorem` | `DPTheory.ThresholdsVC1.tower_mul` |
| L1091 | `theorem` | `DPTheory.ThresholdsVC1.tower_pow` |
| L1099 | `theorem` | `DPTheory.ThresholdsVC1.ramsey_tower` |
| L1121 | `theorem` | `DPTheory.ThresholdsVC1.ramsey_fits` |
| L1145 | `theorem` | `DPTheory.ThresholdsVC1.group_cost` |
| L1158 | `theorem` | `DPTheory.ThresholdsVC1.block_lower` |
| L1181 | `theorem` | `DPTheory.ThresholdsVC1.ip_linear` |
| L1212 | `theorem` | `DPTheory.ThresholdsVC1.ip_log_lower` |
| L1232 | `theorem` | `DPTheory.ThresholdsVC1.ip_power_lower` |
| L1290 | `theorem` | `DPTheory.ThresholdsVC1.map_average` |
| L1306 | `theorem` | `DPTheory.ThresholdsVC1.iid_map` |
| L1337 | `theorem` | `DPTheory.ThresholdsVC1.flat_mass` |
| L1342 | `theorem` | `DPTheory.ThresholdsVC1.risk_map` |
| L1350 | `def` | `DPTheory.ThresholdsVC1.middle` |
| L1353 | `def` | `DPTheory.ThresholdsVC1.liftPoints` |
| L1355 | `theorem` | `DPTheory.ThresholdsVC1.middle_labels` |
| L1363 | `theorem` | `DPTheory.ThresholdsVC1.outside_risk` |
| L1415 | `theorem` | `DPTheory.ThresholdsVC1.law_pac` |
| L1428 | `def` | `DPTheory.ThresholdsVC1.gapProb` |
| L1432 | `theorem` | `DPTheory.ThresholdsVC1.lift_mono` |
| L1435 | `theorem` | `DPTheory.ThresholdsVC1.pac_gap` |
| L1497 | `def` | `DPTheory.ThresholdsVC1.hits` |
| L1500 | `theorem` | `DPTheory.ThresholdsVC1.moment` |
| L1539 | `theorem` | `DPTheory.ThresholdsVC1.sum_group` |
| L1573 | `theorem` | `DPTheory.ThresholdsVC1.threshold_erasure` |
| L1624 | `theorem` | `DPTheory.ThresholdsVC1.threshold_block_lower` |
| L1651 | `theorem` | `DPTheory.ThresholdsVC1.threshold_linear` |
| L1692 | `theorem` | `DPTheory.ThresholdsVC1.threshold_power_lower` |
| L1741 | `theorem` | `DPTheory.ThresholdsVC1.tree_card` |
| L1762 | `theorem` | `DPTheory.ThresholdsVC1.threshold_Ldim` |
| L1768 | `theorem` | `DPTheory.ThresholdsVC1.vc_one_lower` |
| L1828 | `theorem` | `DPTheory.ThresholdsVC1.good_cut` |
| L1855 | `theorem` | `DPTheory.ThresholdsVC1.improper_law_pac` |
| L1868 | `def` | `DPTheory.ThresholdsVC1.cutProb` |
| L1872 | `theorem` | `DPTheory.ThresholdsVC1.pac_cut` |
| L1965 | `def` | `DPTheory.ThresholdsVC1.twoSlots` |
| L1969 | `theorem` | `DPTheory.ThresholdsVC1.slots_mono` |
| L2036 | `def` | `DPTheory.ThresholdsVC1.column` |
| L2039 | `theorem` | `DPTheory.ThresholdsVC1.dual_dimension` |
| L2075 | `theorem` | `DPTheory.ThresholdsVC1.padded_subsets` |
| L2100 | `theorem` | `DPTheory.ThresholdsVC1.column_bound` |
| L2111 | `theorem` | `DPTheory.ThresholdsVC1.iid_event` |
| L2126 | `theorem` | `DPTheory.ThresholdsVC1.separating_rows` |
| L2201 | `theorem` | `DPTheory.ThresholdsVC1.tower_add` |
| L2206 | `theorem` | `DPTheory.ThresholdsVC1.obstruction_fits` |
| L2229 | `theorem` | `DPTheory.ThresholdsVC1.dimension_room` |
| L2248 | `theorem` | `DPTheory.ThresholdsVC1.sampling_room` |
| L2340 | `theorem` | `DPTheory.ThresholdsVC1.singleton_vc` |
| L2399 | `theorem` | `DPTheory.ThresholdsVC1.exponential_budget` |
| L2404 | `theorem` | `DPTheory.ThresholdsVC1.ip_sample_bound` |
| L2414 | `theorem` | `DPTheory.ThresholdsVC1.class_sample_bound` |
| L2426 | `theorem` | `DPTheory.ThresholdsVC1.pac_mono` |
| L2449 | `theorem` | `DPTheory.ThresholdsVC1.firstRanks_card` |
| L2452 | `theorem` | `DPTheory.ThresholdsVC1.firstRanks_le` |
| L2456 | `theorem` | `DPTheory.ThresholdsVC1.ranks_insert_list` |
| L2469 | `theorem` | `DPTheory.ThresholdsVC1.sort_insert` |
| L2476 | `theorem` | `DPTheory.ThresholdsVC1.ranks_insert` |
| L2483 | `theorem` | `DPTheory.ThresholdsVC1.one_more` |
| L2493 | `theorem` | `DPTheory.ThresholdsVC1.RankAdj.symm` |
| L2498 | `theorem` | `DPTheory.ThresholdsVC1.ranks_stable` |
| L2514 | `theorem` | `DPTheory.ThresholdsVC1.padRanks_card` |
| L2517 | `theorem` | `DPTheory.ThresholdsVC1.padRanks_stable` |
| L2527 | `theorem` | `DPTheory.ThresholdsVC1.padRanks_sort` |
| L2539 | `theorem` | `DPTheory.ThresholdsVC1.padRanks_exact` |
| L2553 | `theorem` | `DPTheory.ThresholdsVC1.band_substitution` |
| L2567 | `theorem` | `DPTheory.ThresholdsVC1.all_sizes_private` |
| L2576 | `theorem` | `DPTheory.ThresholdsVC1.rows_count` |
| L2587 | `theorem` | `DPTheory.ThresholdsVC1.bagScore_change` |
| L2597 | `theorem` | `DPTheory.ThresholdsVC1.bag_median` |
| L2614 | `theorem` | `DPTheory.ThresholdsVC1.bagIP_private` |
| L2622 | `theorem` | `DPTheory.ThresholdsVC1.bagIP_tail` |
| L2638 | `theorem` | `DPTheory.ThresholdsVC1.padded_ip_upper` |
| L2658 | `theorem` | `DPTheory.ThresholdsVC1.rows_change` |
| L2677 | `theorem` | `DPTheory.ThresholdsVC1.mapped_ranks` |
| L2695 | `theorem` | `DPTheory.ThresholdsVC1.RankAdj.add_right` |
| L2712 | `theorem` | `DPTheory.ThresholdsVC1.cutInput_card` |
| L2720 | `theorem` | `DPTheory.ThresholdsVC1.fromIP_private` |
| L2749 | `theorem` | `DPTheory.ThresholdsVC1.ranks_before` |
| L2768 | `theorem` | `DPTheory.ThresholdsVC1.padded_before` |
| L2772 | `theorem` | `DPTheory.ThresholdsVC1.padded_all` |
| L2783 | `theorem` | `DPTheory.ThresholdsVC1.few_left` |
| L2808 | `theorem` | `DPTheory.ThresholdsVC1.few_right` |
| L2838 | `theorem` | `DPTheory.ThresholdsVC1.errors_tail` |
| L2877 | `theorem` | `DPTheory.ThresholdsVC1.cut_witnesses` |
| L2916 | `theorem` | `DPTheory.ThresholdsVC1.pmf_event_real` |
| L2926 | `theorem` | `DPTheory.ThresholdsVC1.fromIP_pac` |
| L2981 | `theorem` | `DPTheory.ThresholdsVC1.bag_threshold_upper` |
| L3001 | `theorem` | `DPTheory.ThresholdsVC1.count_mass` |
| L3012 | `theorem` | `DPTheory.ThresholdsVC1.uniformRow_event` |
| L3040 | `theorem` | `DPTheory.ThresholdsVC1.uniformRow_exact` |
| L3048 | `theorem` | `DPTheory.ThresholdsVC1.uniformRow_close` |
| L3083 | `theorem` | `DPTheory.ThresholdsVC1.uniformRow_band` |
| L3097 | `theorem` | `DPTheory.ThresholdsVC1.uniformRow_wrapper` |
| L3116 | `theorem` | `DPTheory.ThresholdsVC1.row_threshold_upper` |
| L3181 | `theorem` | `DPTheory.ThresholdsVC1.discard_card` |
| L3184 | `theorem` | `DPTheory.ThresholdsVC1.discard_insertion` |
| L3203 | `theorem` | `DPTheory.ThresholdsVC1.inserted_prefix` |
| L3219 | `theorem` | `DPTheory.ThresholdsVC1.buffer_sync` |
| L3240 | `theorem` | `DPTheory.ThresholdsVC1.buffer_ratio` |
| L3265 | `theorem` | `DPTheory.ThresholdsVC1.laplaceQuantile_measurable` |
| L3277 | `theorem` | `DPTheory.ThresholdsVC1.stopTable_measurable` |
| L3365 | `theorem` | `DPTheory.ThresholdsVC1.core_card` |
| L3372 | `theorem` | `DPTheory.ThresholdsVC1.depthInput_card` |
| L3377 | `theorem` | `DPTheory.ThresholdsVC1.recursive_size` |
| L3404 | `theorem` | `DPTheory.ThresholdsVC1.recIP_probability` |
| L3407 | `theorem` | `DPTheory.ThresholdsVC1.recIP_base` |
| L3419 | `theorem` | `DPTheory.ThresholdsVC1.nodeMass_change` |
| L3426 | `theorem` | `DPTheory.ThresholdsVC1.heavyScore_change` |
| L3435 | `theorem` | `DPTheory.ThresholdsVC1.heavyScore_le` |
| L3439 | `theorem` | `DPTheory.ThresholdsVC1.heavy_stop_shift` |
| L3450 | `theorem` | `DPTheory.ThresholdsVC1.recIP_base_upper` |
| L3474 | `theorem` | `DPTheory.ThresholdsVC1.rankWindow_exact` |
| L3480 | `theorem` | `DPTheory.ThresholdsVC1.rankWindow_stable` |
| L3497 | `theorem` | `DPTheory.ThresholdsVC1.prefixWindow_private` |
| L3526 | `theorem` | `DPTheory.ThresholdsVC1.mem_fpRegion` |
| L3533 | `theorem` | `DPTheory.ThresholdsVC1.fpCost_mono` |
| L3540 | `theorem` | `DPTheory.ThresholdsVC1.fpCost_add` |
| L3553 | `theorem` | `DPTheory.ThresholdsVC1.laminar_split` |
| L3592 | `theorem` | `DPTheory.ThresholdsVC1.extension_step` |
| L3610 | `theorem` | `DPTheory.ThresholdsVC1.extension_exists` |
| L3654 | `theorem` | `DPTheory.ThresholdsVC1.extension_risk` |
| L3679 | `theorem` | `DPTheory.ThresholdsVC1.vc_extension` |
| L3703 | `theorem` | `DPTheory.ThresholdsVC1.validation_atom` |
| L3722 | `theorem` | `DPTheory.ThresholdsVC1.loss_mean` |
| L3752 | `theorem` | `DPTheory.ThresholdsVC1.validation_tail` |
| L3812 | `theorem` | `DPTheory.ThresholdsVC1.rows_interior` |
| L3815 | `theorem` | `DPTheory.ThresholdsVC1.band_to_replacement` |
| L3867 | `theorem` | `DPTheory.ThresholdsVC1.schedule_bound` |
| L3912 | `theorem` | `DPTheory.ThresholdsVC1.ranks_discard` |
| L3917 | `theorem` | `DPTheory.ThresholdsVC1.discard_le` |
| L3921 | `theorem` | `DPTheory.ThresholdsVC1.ranks_separate` |
| L3929 | `theorem` | `DPTheory.ThresholdsVC1.discard_count` |
| L3946 | `theorem` | `DPTheory.ThresholdsVC1.depth_counts_ext` |
| L3970 | `theorem` | `DPTheory.ThresholdsVC1.path_parent` |
| L3976 | `theorem` | `DPTheory.ThresholdsVC1.addr_parent` |
| L3980 | `theorem` | `DPTheory.ThresholdsVC1.path_prefix` |
| L3990 | `theorem` | `DPTheory.ThresholdsVC1.branchDepth_ge` |
| L4003 | `def` | `DPTheory.ThresholdsVC1.along` |
| L4006 | `theorem` | `DPTheory.ThresholdsVC1.along_count` |
| L4015 | `theorem` | `DPTheory.ThresholdsVC1.split_lt` |
| L4030 | `theorem` | `DPTheory.ThresholdsVC1.path_forced` |
| L4040 | `theorem` | `DPTheory.ThresholdsVC1.path_agree` |
| L4060 | `theorem` | `DPTheory.ThresholdsVC1.depth_path_invariant` |
| L4076 | `theorem` | `DPTheory.ThresholdsVC1.interior_path_agree` |
| L4083 | `theorem` | `DPTheory.ThresholdsVC1.depth_stability` |
| L4108 | `theorem` | `DPTheory.ThresholdsVC1.addr_bounds` |
| L4112 | `theorem` | `DPTheory.ThresholdsVC1.middle_interior` |
| L4130 | `theorem` | `DPTheory.ThresholdsVC1.depth_record` |
| L4135 | `theorem` | `DPTheory.ThresholdsVC1.split_at_branch` |
| L4152 | `theorem` | `DPTheory.ThresholdsVC1.lift_candidate` |
| L4182 | `theorem` | `DPTheory.ThresholdsVC1.scoring_lower` |
| L4212 | `theorem` | `DPTheory.ThresholdsVC1.bind_bound` |
| L4220 | `theorem` | `DPTheory.ThresholdsVC1.bind_bad` |
| L4242 | `theorem` | `DPTheory.ThresholdsVC1.core_sub` |
| L4246 | `theorem` | `DPTheory.ThresholdsVC1.scoring_sub` |
| L4252 | `theorem` | `DPTheory.ThresholdsVC1.interior_mono` |
| L4256 | `theorem` | `DPTheory.ThresholdsVC1.heavyDraw_exact` |
| L4270 | `theorem` | `DPTheory.ThresholdsVC1.liftDraw_tail` |
| L4305 | `theorem` | `DPTheory.ThresholdsVC1.runIP_tail` |
| L4360 | `theorem` | `DPTheory.ThresholdsVC1.laplace_central` |
| L4378 | `theorem` | `DPTheory.ThresholdsVC1.unit_tails` |
| L4390 | `theorem` | `DPTheory.ThresholdsVC1.stopLaw_tail` |
| L4434 | `theorem` | `DPTheory.ThresholdsVC1.recIP_tail` |
| L4455 | `theorem` | `DPTheory.ThresholdsVC1.recIP_scheduled_accuracy` |
| L4498 | `theorem` | `DPTheory.ThresholdsVC1.recIP_rows_accuracy` |
| L4510 | `theorem` | `DPTheory.ThresholdsVC1.recIP_threshold_pac` |
| L4589 | `theorem` | `DPTheory.ThresholdsVC1.shiftCuts_self` |
| L4695 | `theorem` | `DPTheory.ThresholdsVC1.shiftTrace_self` |
| L4701 | `theorem` | `DPTheory.ThresholdsVC1.traceWeight_cons` |
| L4705 | `theorem` | `DPTheory.ThresholdsVC1.traceWeight_relax` |
| L4709 | `theorem` | `DPTheory.ThresholdsVC1.buffer_trajectory` |
| L4784 | `theorem` | `DPTheory.ThresholdsVC1.shiftStop_injective` |
| L4792 | `theorem` | `DPTheory.ThresholdsVC1.aligned_stops` |
| L4829 | `theorem` | `DPTheory.ThresholdsVC1.light_of_stops` |
| L4867 | `theorem` | `DPTheory.ThresholdsVC1.bagScore_rank` |
| L4877 | `theorem` | `DPTheory.ThresholdsVC1.liftDraw_private` |
| L4898 | `theorem` | `DPTheory.ThresholdsVC1.liftDraw_stable` |
| L4912 | `theorem` | `DPTheory.ThresholdsVC1.nodeQuality_change` |
| L4919 | `theorem` | `DPTheory.ThresholdsVC1.occupied_neighbor` |
| L4928 | `theorem` | `DPTheory.ThresholdsVC1.common_ancestor` |
| L4938 | `theorem` | `DPTheory.ThresholdsVC1.straddles_depth` |
| L4948 | `theorem` | `DPTheory.ThresholdsVC1.occupied_card` |
| L4975 | `theorem` | `DPTheory.ThresholdsVC1.heavyIndex_tail` |
| L5008 | `def` | `DPTheory.ThresholdsVC1.heavyPartition` |
| L5011 | `def` | `DPTheory.ThresholdsVC1.heavyFactor` |
| L5014 | `def` | `DPTheory.ThresholdsVC1.heavyBad` |
| L5017 | `theorem` | `DPTheory.ThresholdsVC1.heavy_atom` |
| L5035 | `theorem` | `DPTheory.ThresholdsVC1.heavy_good` |
| L5055 | `theorem` | `DPTheory.ThresholdsVC1.heavy_split` |
| L5066 | `theorem` | `DPTheory.ThresholdsVC1.heavyIndex_private` |
| L5104 | `theorem` | `DPTheory.ThresholdsVC1.occupied_nonempty` |
| L5108 | `theorem` | `DPTheory.ThresholdsVC1.heavyDraw_law` |
| L5115 | `theorem` | `DPTheory.ThresholdsVC1.heavyDraw_private` |
| L5136 | `theorem` | `DPTheory.ThresholdsVC1.ancestorMargin_change` |
| L5146 | `theorem` | `DPTheory.ThresholdsVC1.ancestorMargin_unique` |
| L5163 | `theorem` | `DPTheory.ThresholdsVC1.majorityKey_eq` |
| L5175 | `theorem` | `DPTheory.ThresholdsVC1.gap_dominates` |
| L5186 | `theorem` | `DPTheory.ThresholdsVC1.gap_nonneg` |
| L5191 | `theorem` | `DPTheory.ThresholdsVC1.gap_change` |
| L5198 | `theorem` | `DPTheory.ThresholdsVC1.gap_small` |
| L5214 | `theorem` | `DPTheory.ThresholdsVC1.gap_private` |
| L5225 | `theorem` | `DPTheory.ThresholdsVC1.gap_tail` |
| L5245 | `theorem` | `DPTheory.ThresholdsVC1.ancestorHistogram_private` |
| L5270 | `theorem` | `DPTheory.ThresholdsVC1.ancestorHistogram_tail` |
| L5298 | `theorem` | `DPTheory.ThresholdsVC1.mappedHistogram_private` |
| L5324 | `theorem` | `DPTheory.ThresholdsVC1.path_mem` |
| L5328 | `theorem` | `DPTheory.ThresholdsVC1.level_strict` |
| L5336 | `theorem` | `DPTheory.ThresholdsVC1.level_order` |
| L5345 | `theorem` | `DPTheory.ThresholdsVC1.ancestor_exists` |
| L5377 | `theorem` | `DPTheory.ThresholdsVC1.ancestorKey_spec` |
| L5393 | `theorem` | `DPTheory.ThresholdsVC1.ancestorKey_unique` |
| L5401 | `theorem` | `DPTheory.ThresholdsVC1.ancestorKey_present` |
| L5423 | `theorem` | `DPTheory.ThresholdsVC1.key_missed` |
| L5443 | `theorem` | `DPTheory.ThresholdsVC1.vcAncestor_private` |
| L5451 | `theorem` | `DPTheory.ThresholdsVC1.vcAncestor_tail` |
| L5483 | `theorem` | `DPTheory.ThresholdsVC1.depth_three` |
| L5560 | `theorem` | `DPTheory.ThresholdsVC1.centered_tree` |
| L5581 | `theorem` | `DPTheory.ThresholdsVC1.vc_level_bound` |
| L5631 | `theorem` | `DPTheory.ThresholdsVC1.rank_window_counts` |
| L5652 | `theorem` | `DPTheory.ThresholdsVC1.prefixWindow_counts` |
| L5671 | `theorem` | `DPTheory.ThresholdsVC1.depthRow_reaches` |
| L5682 | `theorem` | `DPTheory.ThresholdsVC1.depthRow_beyond` |
| L5694 | `theorem` | `DPTheory.ThresholdsVC1.vc_window_counts` |
| L5724 | `theorem` | `DPTheory.ThresholdsVC1.vcPrefix_private` |
| L5757 | `theorem` | `DPTheory.ThresholdsVC1.prefixChoice_tail` |
| L5795 | `theorem` | `DPTheory.ThresholdsVC1.countRows_tail` |
| L5834 | `theorem` | `DPTheory.ThresholdsVC1.missedWindow_tail` |
| L5871 | `theorem` | `DPTheory.ThresholdsVC1.recIP_vc_prefix` |
| L5922 | `theorem` | `DPTheory.ThresholdsVC1.iid_append` |
| L5928 | `theorem` | `DPTheory.ThresholdsVC1.mass_bind` |
| L5943 | `theorem` | `DPTheory.ThresholdsVC1.failure_rows` |
| L5954 | `theorem` | `DPTheory.ThresholdsVC1.failure_le_one` |
| L5963 | `theorem` | `DPTheory.ThresholdsVC1.split_failure` |
| L5982 | `theorem` | `DPTheory.ThresholdsVC1.split_pac` |
| L6021 | `theorem` | `DPTheory.ThresholdsVC1.hamming_reindex` |
| L6033 | `theorem` | `DPTheory.ThresholdsVC1.split_private` |
| L6147 | `theorem` | `DPTheory.ThresholdsVC1.unitLaw_probability` |
| L6151 | `theorem` | `DPTheory.ThresholdsVC1.noiseLaw_probability` |
| L6156 | `theorem` | `DPTheory.ThresholdsVC1.quantile_left` |
| L6183 | `theorem` | `DPTheory.ThresholdsVC1.quantile_right` |
| L6211 | `def` | `DPTheory.ThresholdsVC1.noiseDensity` |
| L6213 | `theorem` | `DPTheory.ThresholdsVC1.density_left` |
| L6227 | `theorem` | `DPTheory.ThresholdsVC1.density_right` |
| L6241 | `theorem` | `DPTheory.ThresholdsVC1.noiseLaw_density` |
| L6261 | `theorem` | `DPTheory.ThresholdsVC1.noiseLaw_shift` |
| L6285 | `theorem` | `DPTheory.ThresholdsVC1.rawTable_measurable` |
| L6294 | `theorem` | `DPTheory.ThresholdsVC1.noiseVector_probability` |
| L6298 | `theorem` | `DPTheory.ThresholdsVC1.stopLaw_integral` |
| L6334 | `theorem` | `DPTheory.ThresholdsVC1.testMass_one` |
| L6337 | `theorem` | `DPTheory.ThresholdsVC1.testMass_bound` |
| L6342 | `theorem` | `DPTheory.ThresholdsVC1.testMass_affine` |
| L6349 | `theorem` | `DPTheory.ThresholdsVC1.testMass_bind` |
| L6357 | `theorem` | `DPTheory.ThresholdsVC1.testMass_event` |
| L6365 | `theorem` | `DPTheory.ThresholdsVC1.testMass_private` |
| L6392 | `theorem` | `DPTheory.ThresholdsVC1.testMass_interior` |
| L6419 | `theorem` | `DPTheory.ThresholdsVC1.conditionalRun_measurable` |
| L6425 | `theorem` | `DPTheory.ThresholdsVC1.conditionalRun_bound` |
| L6430 | `theorem` | `DPTheory.ThresholdsVC1.conditionalRun_affine` |
| L6442 | `theorem` | `DPTheory.ThresholdsVC1.recIP_integral` |
| L6453 | `theorem` | `DPTheory.ThresholdsVC1.vector_step` |
| L6464 | `theorem` | `DPTheory.ThresholdsVC1.stopSet_measurable` |
| L6470 | `theorem` | `DPTheory.ThresholdsVC1.mixStop_integral` |
| L6487 | `def` | `DPTheory.ThresholdsVC1.tableCut` |
| L6494 | `theorem` | `DPTheory.ThresholdsVC1.tableCut_integral` |
| L6520 | `theorem` | `DPTheory.ThresholdsVC1.runIP_cut` |
| L6538 | `theorem` | `DPTheory.ThresholdsVC1.conditionalRun_succ` |
| L6562 | `theorem` | `DPTheory.ThresholdsVC1.price_mul` |
| L6566 | `theorem` | `DPTheory.ThresholdsVC1.price_mono` |
| L6569 | `theorem` | `DPTheory.ThresholdsVC1.price_one` |
| L6574 | `theorem` | `DPTheory.ThresholdsVC1.rare_upper` |
| L6579 | `theorem` | `DPTheory.ThresholdsVC1.rare_lower` |
| L6584 | `theorem` | `DPTheory.ThresholdsVC1.shifted_stop` |
| L6603 | `theorem` | `DPTheory.ThresholdsVC1.shifted_continue` |
| L6612 | `theorem` | `DPTheory.ThresholdsVC1.mixStop_bound` |
| L6617 | `theorem` | `DPTheory.ThresholdsVC1.mixStop_compare` |
| L6667 | `theorem` | `DPTheory.ThresholdsVC1.rare_exp` |
| L6673 | `theorem` | `DPTheory.ThresholdsVC1.endpoint_weight` |
| L6692 | `theorem` | `DPTheory.ThresholdsVC1.cutWeight_sum` |
| L6697 | `theorem` | `DPTheory.ThresholdsVC1.outside_weight` |
| L6706 | `theorem` | `DPTheory.ThresholdsVC1.sum_coupled_cuts` |
| L6757 | `theorem` | `DPTheory.ThresholdsVC1.pairPrice_bounds` |
| L6762 | `theorem` | `DPTheory.ThresholdsVC1.heavyBad_bound` |
| L6833 | `theorem` | `DPTheory.ThresholdsVC1.compare_base` |
| L6851 | `theorem` | `DPTheory.ThresholdsVC1.nextRows_le` |
| L6958 | `theorem` | `DPTheory.ThresholdsVC1.conditionalRun_compare` |
| L6981 | `theorem` | `DPTheory.ThresholdsVC1.outside_threshold` |
| L6991 | `theorem` | `DPTheory.ThresholdsVC1.threshold_integral` |
| L7020 | `theorem` | `DPTheory.ThresholdsVC1.recIP_compare` |
| L7046 | `theorem` | `DPTheory.ThresholdsVC1.totalLoss_eq` |
| L7060 | `theorem` | `DPTheory.ThresholdsVC1.recIP_band_private` |
| L7075 | `theorem` | `DPTheory.ThresholdsVC1.scale_room` |
| L7093 | `theorem` | `DPTheory.ThresholdsVC1.calibration_sizes` |
| L7122 | `theorem` | `DPTheory.ThresholdsVC1.loss_polynomial` |
| L7153 | `theorem` | `DPTheory.ThresholdsVC1.scheduled_privacy_loss` |
| L7172 | `theorem` | `DPTheory.ThresholdsVC1.relax_privacy` |
| L7177 | `theorem` | `DPTheory.ThresholdsVC1.slack_four` |
| L7182 | `theorem` | `DPTheory.ThresholdsVC1.recIP_scheduled_private` |
| L7191 | `theorem` | `DPTheory.ThresholdsVC1.recIP_padded_upper` |
| L7206 | `theorem` | `DPTheory.ThresholdsVC1.recIP_private_upper` |
| L7218 | `theorem` | `DPTheory.ThresholdsVC1.scheduled_min` |
| L7264 | `theorem` | `DPTheory.ThresholdsVC1.schedule_exponential` |
| L7296 | `theorem` | `DPTheory.ThresholdsVC1.sample_decay` |
| L7305 | `theorem` | `DPTheory.ThresholdsVC1.validation_budget` |
| L7321 | `theorem` | `DPTheory.ThresholdsVC1.recIP_threshold_upper` |
| L7416 | `def` | `DPTheory.ThresholdsVC1.rateSlack` |
| L7426 | `theorem` | `DPTheory.ThresholdsVC1.constant_positive` |
| L7436 | `theorem` | `DPTheory.ThresholdsVC1.rateStart_spec` |
| L7443 | `theorem` | `DPTheory.ThresholdsVC1.lower_rate` |
| L7477 | `theorem` | `DPTheory.ThresholdsVC1.upper_rate` |
| L7513 | `theorem` | `DPTheory.ThresholdsVC1.rate_conversion` |
| L7556 | `theorem` | `DPTheory.ThresholdsVC1.logStar_mono` |
| L7559 | `theorem` | `DPTheory.ThresholdsVC1.successor_height` |
| L7564 | `theorem` | `DPTheory.ThresholdsVC1.vc_height` |
| L7572 | `theorem` | `DPTheory.ThresholdsVC1.powerSlack_bound` |
| L7577 | `theorem` | `DPTheory.ThresholdsVC1.rateSlack_pos` |
| L7581 | `theorem` | `DPTheory.ThresholdsVC1.rate_budget` |
