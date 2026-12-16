# Kernel SpecAudit Ledger: `MarginalReleaseBarriers.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/MarginalReleaseBarriers.lean` |
| Module | `DPTheory.Papers.MarginalReleaseBarriers` |
| SHA-256 | `ad813c122986a9dd8166dbda5275a1d08d087e952745e544d6cff3b1efa0181e` |
| Line Count | 2,571 |
| Total Local Kernel Declarations | 304 |
| User-Visible Declarations | 174 (174 public, 0 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 0 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 41 / 41 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 1 |
| Negative-Control / Anti-Gaming Theorems | 2 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (49)

### `DPTheory.MarginalReleaseBarriers.Scope` (`abbrev`, L62)

```lean
abbrev DPTheory.MarginalReleaseBarriers.Scope :
ℕ → Type
:=
fun d => Finset (Fin d)
```

### `DPTheory.MarginalReleaseBarriers.Family` (`abbrev`, L63)

```lean
abbrev DPTheory.MarginalReleaseBarriers.Family :
ℕ → Type
:=
fun d => Finset (DPTheory.MarginalReleaseBarriers.Scope d)
```

### `DPTheory.MarginalReleaseBarriers.boundary` (`def`, L67)

```lean
def DPTheory.MarginalReleaseBarriers.boundary :
{d : ℕ} → DPTheory.MarginalReleaseBarriers.Family d → DPTheory.MarginalReleaseBarriers.Scope d
:=
fun {d} A => Finset.fold symmDiff ∅ id A
```

### `DPTheory.MarginalReleaseBarriers.Good` (`def`, L85)

```lean
def DPTheory.MarginalReleaseBarriers.Good :
{d : ℕ} → DPTheory.MarginalReleaseBarriers.Family d → ℕ → ℕ → Prop
:=
fun {d} F L l =>
  ∀ A ⊆ F,
    Finset.card A ≤ 2 * L →
      (DPTheory.MarginalReleaseBarriers.boundary A = ∅ → A = ∅) ∧
        (Finset.card (DPTheory.MarginalReleaseBarriers.boundary A) ≤ 2 * l → Finset.card A ≤ L)
```

### `DPTheory.MarginalReleaseBarriers.Reach` (`def`, L89)

```lean
def DPTheory.MarginalReleaseBarriers.Reach :
{d : ℕ} →
  DPTheory.MarginalReleaseBarriers.Family d → ℕ → DPTheory.MarginalReleaseBarriers.Scope d → Prop
:=
fun {d} F L u => ∃ A ⊆ F, Finset.card A ≤ L ∧ DPTheory.MarginalReleaseBarriers.boundary A = u
```

### `DPTheory.MarginalReleaseBarriers.Idx` (`abbrev`, L112)

```lean
abbrev DPTheory.MarginalReleaseBarriers.Idx :
ℕ → ℕ → Type
:=
fun d l => { u // Finset.card u ≤ l }
```

### `DPTheory.MarginalReleaseBarriers.Feasible` (`def`, L114)

```lean
def DPTheory.MarginalReleaseBarriers.Feasible :
{d : ℕ} → ℕ → (DPTheory.MarginalReleaseBarriers.Scope d → ℝ) → Prop
:=
fun {d} l y =>
  y ∅ = 1 ∧
    (∀ (u : DPTheory.MarginalReleaseBarriers.Scope d), |y u| ≤ 1) ∧
      ∀ (c : DPTheory.MarginalReleaseBarriers.Idx d l → ℝ),
        0 ≤ ∑ i, ∑ j, c i * c j * y (symmDiff ↑i ↑j)
```

### `DPTheory.MarginalReleaseBarriers.clip` (`def`, L245)

```lean
def DPTheory.MarginalReleaseBarriers.clip :
ℝ → ℝ
:=
fun x => max (-1) (min 1 x)
```

### `DPTheory.MarginalReleaseBarriers.loss` (`def`, L264)

```lean
def DPTheory.MarginalReleaseBarriers.loss :
{d : ℕ} →
  DPTheory.MarginalReleaseBarriers.Family d →
    (DPTheory.MarginalReleaseBarriers.Scope d → ℝ) →
      (DPTheory.MarginalReleaseBarriers.Scope d → ℝ) →
        (DPTheory.MarginalReleaseBarriers.Scope d → ℝ) → ℝ
:=
fun {d} F w b y => ∑ e ∈ F, w e * (y e - b e) ^ 2
```

### `DPTheory.MarginalReleaseBarriers.energy` (`def`, L267)

```lean
def DPTheory.MarginalReleaseBarriers.energy :
{d : ℕ} →
  DPTheory.MarginalReleaseBarriers.Family d → (DPTheory.MarginalReleaseBarriers.Scope d → ℝ) → ℝ
:=
fun {d} Q y => ∑ e ∈ Q, y e ^ 2
```

### `DPTheory.MarginalReleaseBarriers.reachable` (`def`, L270)

```lean
def DPTheory.MarginalReleaseBarriers.reachable :
{d : ℕ} →
  DPTheory.MarginalReleaseBarriers.Family d →
    DPTheory.MarginalReleaseBarriers.Family d →
      ℕ → Finset (DPTheory.MarginalReleaseBarriers.Scope d)
:=
fun {d} Q F L => Finset.filter (DPTheory.MarginalReleaseBarriers.Reach F L) Q
```

### `DPTheory.MarginalReleaseBarriers.Completion` (`def`, L318)

```lean
def DPTheory.MarginalReleaseBarriers.Completion :
{d : ℕ} →
  ℕ →
    DPTheory.MarginalReleaseBarriers.Family d →
      DPTheory.MarginalReleaseBarriers.Family d →
        (DPTheory.MarginalReleaseBarriers.Scope d → ℝ) →
          (DPTheory.MarginalReleaseBarriers.Scope d → ℝ) →
            (DPTheory.MarginalReleaseBarriers.Scope d → ℝ) → Prop
:=
fun {d} l Q F w b y =>
  DPTheory.MarginalReleaseBarriers.Feasible l y ∧
    (((∀ (v : DPTheory.MarginalReleaseBarriers.Scope d → ℝ),
          DPTheory.MarginalReleaseBarriers.Feasible l v →
            DPTheory.MarginalReleaseBarriers.loss F w b y ≤
              DPTheory.MarginalReleaseBarriers.loss F w b v) ∧
        ∀ (v : DPTheory.MarginalReleaseBarriers.Scope d → ℝ),
          DPTheory.MarginalReleaseBarriers.Feasible l v →
            DPTheory.MarginalReleaseBarriers.loss F w b v ≤
                DPTheory.MarginalReleaseBarriers.loss F w b y →
              DPTheory.MarginalReleaseBarriers.energy Q y ≤
                DPTheory.MarginalReleaseBarriers.energy Q v) ∨
      ∃ r,
        0 < r ∧
          ∀ (v : DPTheory.MarginalReleaseBarriers.Scope d → ℝ),
            DPTheory.MarginalReleaseBarriers.Feasible l v →
              DPTheory.MarginalReleaseBarriers.loss F w b y +
                  r * DPTheory.MarginalReleaseBarriers.energy Q y ≤
                DPTheory.MarginalReleaseBarriers.loss F w b v +
                    r * DPTheory.MarginalReleaseBarriers.energy Q v +
                  r)
```

### `DPTheory.MarginalReleaseBarriers.WithinRange` (`def`, L441)

```lean
def DPTheory.MarginalReleaseBarriers.WithinRange :
{d T : ℕ} →
  (Fin T → DPTheory.MarginalReleaseBarriers.Scope d → ℝ) →
    (DPTheory.MarginalReleaseBarriers.Scope d → ℝ) → Prop
:=
fun {d T} y out =>
  ∀ (u : DPTheory.MarginalReleaseBarriers.Scope d), ∃ i j, y i u ≤ out u ∧ out u ≤ y j u
```

### `DPTheory.MarginalReleaseBarriers.count` (`def`, L593)

```lean
def DPTheory.MarginalReleaseBarriers.count :
{Ω : Type} → {m : ℕ} → (Fin m → Ω → ℝ) → Ω → ℝ
:=
fun {Ω} {m} X x => ∑ i, X i x
```

### `DPTheory.MarginalReleaseBarriers.Uncorrelated` (`def`, L595)

```lean
def DPTheory.MarginalReleaseBarriers.Uncorrelated :
{Ω : Type} → [inst : MeasurableSpace Ω] → {m : ℕ} → MeasureTheory.Measure Ω → (Fin m → Ω → ℝ) → Prop
:=
fun {Ω} [MeasurableSpace Ω] {m} P X =>
  ∀ (i j : Fin m),
    i ≠ j → ∫ (x : Ω), (X i x - ∫ (y : Ω), X i y ∂P) * (X j x - ∫ (y : Ω), X j y ∂P) ∂P = 0
```

### `DPTheory.MarginalReleaseBarriers.Row` (`abbrev`, L671)

```lean
abbrev DPTheory.MarginalReleaseBarriers.Row :
ℕ → Type
:=
fun d => Fin d → Bool
```

### `DPTheory.MarginalReleaseBarriers.chi` (`def`, L672)

```lean
def DPTheory.MarginalReleaseBarriers.chi :
{d : ℕ} → DPTheory.MarginalReleaseBarriers.Scope d → DPTheory.MarginalReleaseBarriers.Row d → ℝ
:=
fun {d} u x => ∏ i ∈ u, if x i = true then -1 else 1
```

### `DPTheory.MarginalReleaseBarriers.likelihood` (`def`, L738)

```lean
def DPTheory.MarginalReleaseBarriers.likelihood :
{d T : ℕ} →
  (Fin T → DPTheory.MarginalReleaseBarriers.Scope d) →
    (Fin T → ℝ) → Finset (Fin T) → DPTheory.MarginalReleaseBarriers.Row d → ℝ
:=
fun {d T} U ξ s x => ∏ i ∈ s, (1 + ξ i * DPTheory.MarginalReleaseBarriers.chi (U i) x)
```

### `DPTheory.MarginalReleaseBarriers.DB` (`abbrev`, L818)

```lean
abbrev DPTheory.MarginalReleaseBarriers.DB :
ℕ → ℕ → Type
:=
fun d n => Fin n → DPTheory.MarginalReleaseBarriers.Row d
```

### `DPTheory.MarginalReleaseBarriers.Rest` (`abbrev`, L819)

```lean
abbrev DPTheory.MarginalReleaseBarriers.Rest :
ℕ → (n : ℕ) → Fin n → Type
:=
fun d n i => { j // j ≠ i } → DPTheory.MarginalReleaseBarriers.Row d
```

### `DPTheory.MarginalReleaseBarriers.fill` (`def`, L821)

```lean
def DPTheory.MarginalReleaseBarriers.fill :
{d n : ℕ} →
  (i : Fin n) →
    DPTheory.MarginalReleaseBarriers.Rest d n i →
      DPTheory.MarginalReleaseBarriers.Row d → DPTheory.MarginalReleaseBarriers.DB d n
:=
fun {d n} i a x => (Equiv.piSplitAt i fun x => DPTheory.MarginalReleaseBarriers.Row d).symm (x, a)
```

### `DPTheory.MarginalReleaseBarriers.Factored` (`def`, L830)

```lean
def DPTheory.MarginalReleaseBarriers.Factored :
{d T n : ℕ} →
  (DPTheory.MarginalReleaseBarriers.DB d n → ℝ) →
    (Fin T → DPTheory.MarginalReleaseBarriers.Scope d) → (Fin T → ℝ) → Prop
:=
fun {d T n} p U g =>
  ∀ (i : Fin n) (a : DPTheory.MarginalReleaseBarriers.Rest d n i),
    ∃ c ξ,
      0 ≤ c ∧
        (∀ (t : Fin T), |ξ t| ≤ g t) ∧
          ∀ (x : DPTheory.MarginalReleaseBarriers.Row d),
            p (DPTheory.MarginalReleaseBarriers.fill i a x) =
              c * DPTheory.MarginalReleaseBarriers.likelihood U ξ Finset.univ x
```

### `DPTheory.MarginalReleaseBarriers.mass` (`def`, L917)

```lean
def DPTheory.MarginalReleaseBarriers.mass :
{Ω : Type} → PMF Ω → Ω → ℝ
:=
fun {Ω} P o => (P o).toReal
```

### `DPTheory.MarginalReleaseBarriers.SignAccurate` (`def`, L924)

```lean
def DPTheory.MarginalReleaseBarriers.SignAccurate :
{d n : ℕ} →
  {Ω : Type} →
    [Fintype Ω] →
      (DPTheory.MarginalReleaseBarriers.DB d n → PMF Ω) →
        (Ω → DPTheory.MarginalReleaseBarriers.Scope d → Bool) →
          DPTheory.MarginalReleaseBarriers.Scope d → Prop
:=
fun {d n} {Ω} [Fintype Ω] M out h =>
  ∀ (D : DPTheory.MarginalReleaseBarriers.DB d n) (b : Bool),
    (∀ (i : Fin n), DPTheory.MarginalReleaseBarriers.chi h (D i) = if b = true then 1 else -1) →
      (∑ o, if out o h = b then 0 else DPTheory.MarginalReleaseBarriers.mass (M D) o) ≤ 1 / 4
```

### `DPTheory.MarginalReleaseBarriers.SumAdj` (`def`, L1020)

```lean
def DPTheory.MarginalReleaseBarriers.SumAdj :
ℝ → ℝ → Prop
:=
fun a b => |a - b| = 2
```

### `DPTheory.MarginalReleaseBarriers.contrast` (`def`, L1022)

```lean
def DPTheory.MarginalReleaseBarriers.contrast :
ℝ → ℝ
:=
fun ε => (Real.exp ε - 1) / (Real.exp ε + 1)
```

### `DPTheory.MarginalReleaseBarriers.paritySum` (`def`, L1062)

```lean
def DPTheory.MarginalReleaseBarriers.paritySum :
{d n : ℕ} → DPTheory.MarginalReleaseBarriers.Scope d → DPTheory.MarginalReleaseBarriers.DB d n → ℝ
:=
fun {d n} u D => ∑ i, DPTheory.MarginalReleaseBarriers.chi u (D i)
```

### `DPTheory.MarginalReleaseBarriers.layer` (`def`, L1136)

```lean
def DPTheory.MarginalReleaseBarriers.layer :
(d : ℕ) → ℕ → DPTheory.MarginalReleaseBarriers.Family d
:=
fun d k => Finset.powersetCard k Finset.univ
```

### `DPTheory.MarginalReleaseBarriers.ramp` (`def`, L1340)

```lean
def DPTheory.MarginalReleaseBarriers.ramp :
ℝ → ℝ → ℝ
:=
fun a t => max 0 (min 1 ((t - a / 2) / (a / 4)))
```

### `DPTheory.MarginalReleaseBarriers.boostWeight` (`def`, L1342)

```lean
def DPTheory.MarginalReleaseBarriers.boostWeight :
{d n : ℕ} →
  ℝ → DPTheory.MarginalReleaseBarriers.DB d n → DPTheory.MarginalReleaseBarriers.Scope d → ℝ
:=
fun {d n} a D u =>
  Real.exp
    (DPTheory.MarginalReleaseBarriers.ramp a
        |DPTheory.MarginalReleaseBarriers.paritySum u D / ↑n - 1| /
      2)
```

### `DPTheory.MarginalReleaseBarriers.hit` (`def`, L1345)

```lean
def DPTheory.MarginalReleaseBarriers.hit :
{d m : ℕ} →
  DPTheory.MarginalReleaseBarriers.Family d →
    Fin m → (Fin m → DPTheory.MarginalReleaseBarriers.Scope d) → ℝ
:=
fun {d m} J i o => if o i ∈ J then 1 else 0
```

### `DPTheory.MarginalReleaseBarriers.score` (`def`, L1437)

```lean
def DPTheory.MarginalReleaseBarriers.score :
{d T : ℕ} →
  ℝ →
    (DPTheory.MarginalReleaseBarriers.Scope d → ℝ) →
      (Fin T → DPTheory.MarginalReleaseBarriers.Scope d → ℝ) →
        Fin T → DPTheory.MarginalReleaseBarriers.Scope d → ℝ
:=
fun {d T} a μ y t u => ∑ r < t, DPTheory.MarginalReleaseBarriers.ramp a |y r u - μ u|
```

### `DPTheory.MarginalReleaseBarriers.highRank` (`def`, L1441)

```lean
def DPTheory.MarginalReleaseBarriers.highRank :
{d : ℕ} →
  DPTheory.MarginalReleaseBarriers.Family d →
    (DPTheory.MarginalReleaseBarriers.Scope d → ℝ) → DPTheory.MarginalReleaseBarriers.Scope d → Prop
:=
fun {d} Q f u => Finset.card Q < 8 * {v ∈ Q | f v ≤ f u}.card
```

### `DPTheory.MarginalReleaseBarriers.coverSize` (`def`, L1542)

```lean
def DPTheory.MarginalReleaseBarriers.coverSize :
ℕ → ℕ → ℕ → ℕ → ℕ
:=
fun d k s r => min d ((k * s + r) / 2)
```

### `DPTheory.MarginalReleaseBarriers.candidates` (`def`, L1546)

```lean
def DPTheory.MarginalReleaseBarriers.candidates :
(d : ℕ) → ℕ → ℕ → ℕ → Finset (DPTheory.MarginalReleaseBarriers.Family d)
:=
fun d k s r =>
  Finset.biUnion
    (DPTheory.MarginalReleaseBarriers.layer d (DPTheory.MarginalReleaseBarriers.coverSize d k s r))
    fun V => Finset.powersetCard s (Finset.powersetCard k V)
```

### `DPTheory.MarginalReleaseBarriers.supersets` (`def`, L1570)

```lean
def DPTheory.MarginalReleaseBarriers.supersets :
{d : ℕ} →
  DPTheory.MarginalReleaseBarriers.Family d →
    DPTheory.MarginalReleaseBarriers.Family d →
      ℕ → Finset (DPTheory.MarginalReleaseBarriers.Family d)
:=
fun {d} Q A m => Finset.image (fun B => A ∪ B) (Finset.powersetCard (m - Finset.card A) (Q \ A))
```

### `DPTheory.MarginalReleaseBarriers.radius` (`def`, L1579)

```lean
def DPTheory.MarginalReleaseBarriers.radius :
ℕ → ℕ → ℕ → ℕ
:=
fun s L l => if s ≤ L then 0 else 2 * l
```

### `DPTheory.MarginalReleaseBarriers.covers` (`def`, L1581)

```lean
def DPTheory.MarginalReleaseBarriers.covers :
(d : ℕ) → ℕ → ℕ → ℕ → ℕ → ℕ → Finset (DPTheory.MarginalReleaseBarriers.Family d)
:=
fun d k m s L l =>
  (DPTheory.MarginalReleaseBarriers.candidates d k s
        (DPTheory.MarginalReleaseBarriers.radius s L l)).biUnion
    fun A =>
    DPTheory.MarginalReleaseBarriers.supersets (DPTheory.MarginalReleaseBarriers.layer d k) A m
```

### `DPTheory.MarginalReleaseBarriers.coverBound` (`def`, L1584)

```lean
def DPTheory.MarginalReleaseBarriers.coverBound :
ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
:=
fun d k m s L l =>
  have t :=
    DPTheory.MarginalReleaseBarriers.coverSize d k s
      (DPTheory.MarginalReleaseBarriers.radius s L l);
  d.choose t * (t.choose k).choose s * (d.choose k - s).choose (m - s)
```

### `DPTheory.MarginalReleaseBarriers.draws` (`def`, L1641)

```lean
def DPTheory.MarginalReleaseBarriers.draws :
{d : ℕ} →
  DPTheory.MarginalReleaseBarriers.Family d →
    (m : ℕ) → Finset (Fin m → DPTheory.MarginalReleaseBarriers.Scope d)
:=
fun {d} Q m => Fintype.piFinset fun x => Q
```

### `DPTheory.MarginalReleaseBarriers.restricted` (`def`, L1646)

```lean
def DPTheory.MarginalReleaseBarriers.restricted :
{d : ℕ} →
  DPTheory.MarginalReleaseBarriers.Family d →
    DPTheory.MarginalReleaseBarriers.Scope d → Finset (DPTheory.MarginalReleaseBarriers.Scope d)
:=
fun {d} Q V => {x ∈ Q | x ⊆ V}
```

### `DPTheory.MarginalReleaseBarriers.localCount` (`def`, L1648)

```lean
def DPTheory.MarginalReleaseBarriers.localCount :
{d : ℕ} → DPTheory.MarginalReleaseBarriers.Family d → ℕ → ℕ
:=
fun {d} Q t =>
  Finset.sup (DPTheory.MarginalReleaseBarriers.layer d t) fun V =>
    (DPTheory.MarginalReleaseBarriers.restricted Q V).card
```

### `DPTheory.MarginalReleaseBarriers.momentCount` (`def`, L1677)

```lean
def DPTheory.MarginalReleaseBarriers.momentCount :
{d : ℕ} → DPTheory.MarginalReleaseBarriers.Family d → ℕ → ℕ → ℕ → ℕ → ℕ
:=
fun {d} Q k m s r =>
  have t := DPTheory.MarginalReleaseBarriers.coverSize d k s r;
  m.choose s *
    (d.choose t * (DPTheory.MarginalReleaseBarriers.localCount Q t ^ s * Finset.card Q ^ (m - s)))
```

### `DPTheory.MarginalReleaseBarriers.roundBound` (`def`, L2043)

```lean
def DPTheory.MarginalReleaseBarriers.roundBound :
{d : ℕ} → DPTheory.MarginalReleaseBarriers.Family d → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ → ℝ
:=
fun {d} Q k m L l T C =>
  ↑(∑ s ∈ Finset.Icc 1 (2 * L),
          DPTheory.MarginalReleaseBarriers.momentCount Q k m s
            (DPTheory.MarginalReleaseBarriers.radius s L l)) /
      ↑(Finset.card Q) ^ m +
    32 * ↑T *
        (C *
          (↑(∑ s ∈ Finset.Icc 1 L, DPTheory.MarginalReleaseBarriers.momentCount Q k m s k) /
              ↑(Finset.card Q) ^ m +
            1)) /
      ↑(Finset.card Q)
```

### `DPTheory.MarginalReleaseBarriers.UniformDraws` (`def`, L2047)

```lean
def DPTheory.MarginalReleaseBarriers.UniformDraws :
{d : ℕ} →
  {Ω : Type} →
    [inst : MeasurableSpace Ω] →
      {m : ℕ} →
        MeasureTheory.Measure Ω →
          DPTheory.MarginalReleaseBarriers.Family d →
            (Ω → Fin m → DPTheory.MarginalReleaseBarriers.Scope d) → Prop
:=
fun {d} {Ω} [MeasurableSpace Ω] {m} p Q P =>
  ∀ (f : (Fin m → DPTheory.MarginalReleaseBarriers.Scope d) → ℝ),
    ∫ (x : Ω), f (P x) ∂p =
      (∑ z ∈ DPTheory.MarginalReleaseBarriers.draws Q m, f z) / ↑(Finset.card Q) ^ m
```

### `DPTheory.MarginalReleaseBarriers.leftTriple` (`def`, L2188)

```lean
def DPTheory.MarginalReleaseBarriers.leftTriple :
DPTheory.MarginalReleaseBarriers.Scope 64
:=
{0, 1, 2}
```

### `DPTheory.MarginalReleaseBarriers.rightTriple` (`def`, L2189)

```lean
def DPTheory.MarginalReleaseBarriers.rightTriple :
DPTheory.MarginalReleaseBarriers.Scope 64
:=
{3, 4, 5}
```

### `DPTheory.MarginalReleaseBarriers.pair` (`def`, L2190)

```lean
def DPTheory.MarginalReleaseBarriers.pair :
DPTheory.MarginalReleaseBarriers.Family 64
:=
{DPTheory.MarginalReleaseBarriers.leftTriple, DPTheory.MarginalReleaseBarriers.rightTriple}
```

### `DPTheory.MarginalReleaseBarriers.randomizedSign` (`def`, L2351)

```lean
def DPTheory.MarginalReleaseBarriers.randomizedSign :
ℝ → PMF Bool
:=
fun s => DPTheory.rrBoolPMF (Real.log 2) (decide (0 ≤ s))
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (20)

### `DPTheory.MarginalReleaseBarriers.projection_comparator` (`theorem`, L279)

```lean
theorem DPTheory.MarginalReleaseBarriers.projection_comparator :
∀ {d L l : ℕ} {F : DPTheory.MarginalReleaseBarriers.Family d}
  {w : DPTheory.MarginalReleaseBarriers.Scope d → ℝ},
  DPTheory.MarginalReleaseBarriers.Good F L l →
    1 ≤ L →
      (∀ u ∈ F, 0 ≤ w u) →
        ∀ (b : DPTheory.MarginalReleaseBarriers.Scope d → ℝ)
          (Q : DPTheory.MarginalReleaseBarriers.Family d),
          ∃ z,
            DPTheory.MarginalReleaseBarriers.Feasible l z ∧
              (∀ u ∈ F, z u = DPTheory.MarginalReleaseBarriers.clip (b u)) ∧
                DPTheory.MarginalReleaseBarriers.energy Q z ≤
                    ↑(DPTheory.MarginalReleaseBarriers.reachable Q F L).card ∧
                  ∀ (y : DPTheory.MarginalReleaseBarriers.Scope d → ℝ),
                    DPTheory.MarginalReleaseBarriers.Feasible l y →
                      DPTheory.MarginalReleaseBarriers.loss F w b z +
                          DPTheory.MarginalReleaseBarriers.loss F w z y ≤
                        DPTheory.MarginalReleaseBarriers.loss F w b y
```

### `DPTheory.MarginalReleaseBarriers.approximate_projection` (`theorem`, L351)

```lean
theorem DPTheory.MarginalReleaseBarriers.approximate_projection :
∀ {d L l : ℕ} {F Q : DPTheory.MarginalReleaseBarriers.Family d}
  {y w b : DPTheory.MarginalReleaseBarriers.Scope d → ℝ},
  DPTheory.MarginalReleaseBarriers.Good F L l →
    1 ≤ L →
      F ⊆ Q →
        (∀ u ∈ Q, 0 < w u) →
          DPTheory.MarginalReleaseBarriers.Feasible l y →
            (∀ (v : DPTheory.MarginalReleaseBarriers.Scope d → ℝ),
                DPTheory.MarginalReleaseBarriers.Feasible l v →
                  DPTheory.MarginalReleaseBarriers.loss Q w b y ≤
                    DPTheory.MarginalReleaseBarriers.loss Q w b v + 1 / 100) →
              (∀ (v : DPTheory.MarginalReleaseBarriers.Scope d → ℝ),
                  DPTheory.MarginalReleaseBarriers.Feasible l v →
                    DPTheory.MarginalReleaseBarriers.loss (Q \ F) w b v ≤
                      DPTheory.MarginalReleaseBarriers.loss (Q \ F) w b y + 1 / 100) →
                1 / 6 ≤ ∑ u ∈ F with b u ≤ 0, w u →
                  1 / 32 ≤ DPTheory.MarginalReleaseBarriers.loss Q w (fun x => 1) y
```

### `DPTheory.MarginalReleaseBarriers.positive_weight_risk` (`theorem`, L405)

```lean
theorem DPTheory.MarginalReleaseBarriers.positive_weight_risk :
∀ {d L l : ℕ} {F Q : DPTheory.MarginalReleaseBarriers.Family d}
  {y w b : DPTheory.MarginalReleaseBarriers.Scope d → ℝ},
  DPTheory.MarginalReleaseBarriers.Good F L l →
    1 ≤ L →
      F ⊆ Q →
        (∀ u ∈ Q, 0 < w u) →
          DPTheory.MarginalReleaseBarriers.Feasible l y →
            (∀ (v : DPTheory.MarginalReleaseBarriers.Scope d → ℝ),
                DPTheory.MarginalReleaseBarriers.Feasible l v →
                  DPTheory.MarginalReleaseBarriers.loss Q w b y ≤
                    DPTheory.MarginalReleaseBarriers.loss Q w b v + 1 / 100) →
              ∀ {γ : ℝ},
                γ ≤ 1 / 6 →
                  0 < Finset.card F →
                    (∀ u ∈ F, w u = (1 - γ) / ↑(Finset.card F)) →
                      ∑ u ∈ Q \ F, 4 * w u * (1 + |b u - 1|) ≤ 1 / 100 →
                        Finset.card F ≤ 5 * {u ∈ F | b u ≤ 0}.card →
                          1 / 32 ≤ DPTheory.MarginalReleaseBarriers.loss Q w (fun x => 1) y
```

### `DPTheory.MarginalReleaseBarriers.boosted_failure` (`theorem`, L467)

```lean
theorem DPTheory.MarginalReleaseBarriers.boosted_failure :
∀ {d L l T : ℕ} (H Q : DPTheory.MarginalReleaseBarriers.Family d),
  H ⊆ Q →
    Finset.card Q < 8 * Finset.card H →
      ∀ (F : Fin T → DPTheory.MarginalReleaseBarriers.Family d)
        (y : Fin T → DPTheory.MarginalReleaseBarriers.Scope d → ℝ)
        (out μ : DPTheory.MarginalReleaseBarriers.Scope d → ℝ),
        (∀ u ∈ H, |μ u| = 1) →
          DPTheory.MarginalReleaseBarriers.WithinRange y out →
            1 ≤ L →
              (∀ (t : Fin T), DPTheory.MarginalReleaseBarriers.Good (F t) L l) →
                (∀ (t : Fin T),
                    32 * T * ((DPTheory.MarginalReleaseBarriers.reachable Q (F t) L).card + 1) ≤
                      Finset.card Q) →
                  (∀ (t : Fin T),
                      ∃ w b,
                        (∀ u ∈ F t, 0 < w u) ∧
                          DPTheory.MarginalReleaseBarriers.Completion l Q (F t) w b (y t)) →
                    ∃ u ∈ H, 1 / 2 < |out u - μ u|
```

### `DPTheory.MarginalReleaseBarriers.positive_part` (`theorem`, L497)

```lean
theorem DPTheory.MarginalReleaseBarriers.positive_part :
∀ {Ω : Type} [inst : MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
  {P R : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
  [MeasureTheory.IsProbabilityMeasure R] {ε δ σ t D : ℝ},
  0 ≤ δ →
    0 < σ →
      0 < t →
        0 < D →
          DPTheory.EpsDeltaClose P R ε δ →
            ∀ (f : Ω → ℝ) (a b : ℝ),
              a + t ≤ D →
                b ≤ 0 →
                  ∫ (x : Ω), (f x - a) ^ 2 ∂P ≤ σ ^ 2 →
                    ∫ (x : Ω), (f x - b) ^ 2 ∂R ≤ σ ^ 2 →
                      1 ≤ Real.exp ε →
                        ∫ (x : Ω), max 0 (f x) ∂P ≤
                          ∫ (x : Ω), max 0 (f x) ∂R + (Real.exp ε - 1) * σ + δ * D + σ ^ 2 / (4 * t)
```

### `DPTheory.MarginalReleaseBarriers.private_step` (`theorem`, L537)

```lean
theorem DPTheory.MarginalReleaseBarriers.private_step :
∀ {Ω : Type} [inst : MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
  {P R : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
  [MeasureTheory.IsProbabilityMeasure R] {ε δ σ : ℝ},
  0 < ε →
    ε ≤ 1 →
      0 ≤ δ →
        δ ≤ 1 / 8 →
          0 < σ →
            DPTheory.EpsDeltaClose P R ε δ →
              DPTheory.EpsDeltaClose R P ε δ →
                ∀ (f : Ω → ℝ),
                  ∫ (x : Ω), (f x - ∫ (y : Ω), f y ∂P) ^ 2 ∂P ≤ σ ^ 2 →
                    ∫ (x : Ω), (f x - ∫ (y : Ω), f y ∂R) ^ 2 ∂R ≤ σ ^ 2 →
                      ∫ (x : Ω), f x ∂P - ∫ (x : Ω), f x ∂R ≤ 8 * σ * √(ε ^ 2 + δ)
```

### `DPTheory.MarginalReleaseBarriers.private_count_path` (`theorem`, L626)

```lean
theorem DPTheory.MarginalReleaseBarriers.private_count_path :
∀ {Ω : Type} [inst : MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω] {m : ℕ} {α : Type}
  {Adj : α → α → Prop} {M : α → MeasureTheory.Measure Ω} {ε δ : ℝ},
  DPTheory.ProbApproxDP M Adj ε δ →
    0 < ε →
      ε ≤ 1 →
        δ ≤ 1 / 8 →
          0 < m →
            ∀ (X : Fin m → Ω → ℝ),
              (∀ (i : Fin m) (x : Ω), X i x ^ 2 = X i x) →
                (∀ (a : α), DPTheory.MarginalReleaseBarriers.Uncorrelated (M a) X) →
                  ∀ (D : ℕ → α) (n : ℕ),
                    (∀ i < n, Adj (D i) (D (i + 1)) ∧ Adj (D (i + 1)) (D i)) →
                      ∀ {u v : ℝ},
                        (∀ (i : Fin m), u ≤ ∫ (x : Ω), X i x ∂M (D 0)) →
                          (∀ (i : Fin m), ∫ (x : Ω), X i x ∂M (D n) ≤ v) →
                            (u - v) * √↑m / (4 * √(ε ^ 2 + δ)) ≤ ↑n
```

### `DPTheory.MarginalReleaseBarriers.postclip_path` (`theorem`, L655)

```lean
theorem DPTheory.MarginalReleaseBarriers.postclip_path :
∀ {Ω : Type} [inst : MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω] {m : ℕ} {α : Type}
  {Adj : α → α → Prop} {M : α → MeasureTheory.Measure Ω} {ε δ : ℝ},
  DPTheory.ProbApproxDP M Adj ε δ →
    0 < ε →
      ε ≤ 1 →
        δ ≤ 1 / 8 →
          0 < m →
            ∀ (X : Fin m → Ω → ℝ),
              (∀ (i : Fin m) (x : Ω), X i x ^ 2 = X i x) →
                (∀ (a : α), DPTheory.MarginalReleaseBarriers.Uncorrelated (M a) X) →
                  ∀ (D : ℕ → α) (n : ℕ),
                    (∀ i < n, Adj (D i) (D (i + 1)) ∧ Adj (D (i + 1)) (D i)) →
                      (∀ (i : Fin m), 3 / 4 ≤ ∫ (x : Ω), X i x ∂M (D 0)) →
                        (∀ (i : Fin m), ∫ (x : Ω), X i x ∂M (D n) ≤ 1 / 4) →
                          √↑m / (8 * √(ε ^ 2 + δ)) ≤ ↑n
```

### `DPTheory.MarginalReleaseBarriers.pure_ratio` (`theorem`, L1024)

```lean
theorem DPTheory.MarginalReleaseBarriers.pure_ratio :
∀ {Ω : Type} [inst : MeasurableSpace Ω] [MeasurableSingletonClass Ω] {K : ℝ → PMF Ω} {ε : ℝ},
  DPTheory.ProbPureDP (fun x => (K x).toMeasure) DPTheory.MarginalReleaseBarriers.SumAdj ε →
    ∀ {a b : ℝ},
      DPTheory.MarginalReleaseBarriers.SumAdj a b →
        ∀ (o : Ω),
          DPTheory.MarginalReleaseBarriers.mass (K a) o ≤
            Real.exp ε * DPTheory.MarginalReleaseBarriers.mass (K b) o
```

### `DPTheory.MarginalReleaseBarriers.affine_response` (`theorem`, L1035)

```lean
theorem DPTheory.MarginalReleaseBarriers.affine_response :
∀ {Ω : Type} [inst : MeasurableSpace Ω] [MeasurableSingletonClass Ω] {K : ℝ → PMF Ω} {ε : ℝ},
  DPTheory.ProbPureDP (fun x => (K x).toMeasure) DPTheory.MarginalReleaseBarriers.SumAdj ε →
    ∀ (a : ℝ) (o : Ω),
      ∃ c ξ,
        0 ≤ c ∧
          |ξ| ≤ DPTheory.MarginalReleaseBarriers.contrast ε ∧
            ∀ (x : ℝ),
              |x| = 1 → DPTheory.MarginalReleaseBarriers.mass (K (a + x)) o = c * (1 + ξ * x)
```

### `DPTheory.MarginalReleaseBarriers.sum_factorization` (`theorem`, L1064)

```lean
theorem DPTheory.MarginalReleaseBarriers.sum_factorization :
∀ {d : ℕ} {Ω : Type} [inst : MeasurableSpace Ω] [MeasurableSingletonClass Ω] {T n : ℕ}
  (U : Fin T → DPTheory.MarginalReleaseBarriers.Scope d) (K : Fin T → ℝ → PMF Ω) (ε : Fin T → ℝ)
  (o : Fin T → Ω),
  (∀ (t : Fin T),
      DPTheory.ProbPureDP (fun a => (K t a).toMeasure) DPTheory.MarginalReleaseBarriers.SumAdj
        (ε t)) →
    DPTheory.MarginalReleaseBarriers.Factored
      (fun D =>
        ∏ t,
          DPTheory.MarginalReleaseBarriers.mass
            (K t (DPTheory.MarginalReleaseBarriers.paritySum (U t) D)) (o t))
      U fun t => DPTheory.MarginalReleaseBarriers.contrast (ε t)
```

### `DPTheory.MarginalReleaseBarriers.private_parity_queries` (`theorem`, L1084)

```lean
theorem DPTheory.MarginalReleaseBarriers.private_parity_queries :
∀ {d : ℕ} {Ω : Type} [inst : MeasurableSpace Ω] [MeasurableSingletonClass Ω] {T n : ℕ}
  [inst_2 : Fintype Ω] (M : DPTheory.MarginalReleaseBarriers.DB d n → PMF (Fin T → Ω))
  (U : (Fin T → Ω) → Fin T → DPTheory.MarginalReleaseBarriers.Scope d)
  (K : (Fin T → Ω) → Fin T → ℝ → PMF Ω) (ε : (Fin T → Ω) → Fin T → ℝ),
  (∀ (o : Fin T → Ω) (t : Fin T),
      DPTheory.ProbPureDP (fun a => (K o t a).toMeasure) DPTheory.MarginalReleaseBarriers.SumAdj
        (ε o t)) →
    (∀ (D : DPTheory.MarginalReleaseBarriers.DB d n) (o : Fin T → Ω),
        DPTheory.MarginalReleaseBarriers.mass (M D) o =
          ∏ t,
            DPTheory.MarginalReleaseBarriers.mass
              (K o t (DPTheory.MarginalReleaseBarriers.paritySum (U o t) D)) (o t)) →
      ∀ {B : ℝ},
        B ≤ 1 / 2 →
          (∀ (o : Fin T → Ω), ∑ t, DPTheory.MarginalReleaseBarriers.contrast (ε o t) ≤ B) →
            ∀ {H : DPTheory.MarginalReleaseBarriers.Family d},
              ∅ ∉ H →
                ∀ (out : (Fin T → Ω) → DPTheory.MarginalReleaseBarriers.Scope d → Bool),
                  (∀ h ∈ H, DPTheory.MarginalReleaseBarriers.SignAccurate M out h) →
                    ↑(Finset.card H) ≤ 4 * ↑n * (Real.exp B - 1)
```

### `DPTheory.MarginalReleaseBarriers.short_squared_budget` (`theorem`, L1144)

```lean
theorem DPTheory.MarginalReleaseBarriers.short_squared_budget :
∀ {d : ℕ} {Ω : Type} [inst : Fintype Ω] [inst_1 : MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {T n : ℕ} (M : DPTheory.MarginalReleaseBarriers.DB d n → PMF (Fin T → Ω))
  (U : (Fin T → Ω) → Fin T → DPTheory.MarginalReleaseBarriers.Scope d)
  (K : (Fin T → Ω) → Fin T → ℝ → PMF Ω) (ε : (Fin T → Ω) → Fin T → ℝ),
  (∀ (o : Fin T → Ω) (t : Fin T),
      DPTheory.ProbPureDP (fun a => (K o t a).toMeasure) DPTheory.MarginalReleaseBarriers.SumAdj
        (ε o t)) →
    (∀ (D : DPTheory.MarginalReleaseBarriers.DB d n) (o : Fin T → Ω),
        DPTheory.MarginalReleaseBarriers.mass (M D) o =
          ∏ t,
            DPTheory.MarginalReleaseBarriers.mass
              (K o t (DPTheory.MarginalReleaseBarriers.paritySum (U o t) D)) (o t)) →
      ∀ {b : ℝ},
        0 ≤ b →
          ↑T * b ≤ 1 / 4 →
            (∀ (o : Fin T → Ω), ∑ t, DPTheory.MarginalReleaseBarriers.contrast (ε o t) ^ 2 ≤ b) →
              ∀ {H : DPTheory.MarginalReleaseBarriers.Family d},
                ∅ ∉ H →
                  ∀ (out : (Fin T → Ω) → DPTheory.MarginalReleaseBarriers.Scope d → Bool),
                    (∀ h ∈ H, DPTheory.MarginalReleaseBarriers.SignAccurate M out h) →
                      ↑(Finset.card H) ≤ 8 * ↑n * √(↑T * b)
```

### `DPTheory.MarginalReleaseBarriers.postclip_sample` (`theorem`, L1254)

```lean
theorem DPTheory.MarginalReleaseBarriers.postclip_sample :
∀ {d : ℕ} {F : DPTheory.MarginalReleaseBarriers.Family d} {n : ℕ} {Ω : Type}
  [inst : MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω],
  0 < n →
    ∅ ∉ F →
      0 < Finset.card F →
        ∀ (M : DPTheory.MarginalReleaseBarriers.DB d n → MeasureTheory.Measure Ω) {ε δ a : ℝ},
          DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
            0 < ε →
              ε ≤ 1 →
                δ ≤ 1 / 8 →
                  0 < a →
                    a ≤ 1 / 4 →
                      ∀ (X : DPTheory.MarginalReleaseBarriers.Scope d → Ω → ℝ),
                        (∀ u ∈ F, ∀ (o : Ω), X u o ^ 2 = X u o) →
                          (∀ (D : DPTheory.MarginalReleaseBarriers.DB d n),
                              ∀ u ∈ F,
                                ∀ v ∈ F,
                                  u ≠ v →
                                    ∫ (x : Ω),
                                        (X u x - ∫ (y : Ω), X u y ∂M D) *
                                          (X v x - ∫ (y : Ω), X v y ∂M D) ∂M D =
                                      0) →
                            (∀ (D : DPTheory.MarginalReleaseBarriers.DB d n),
                                ∀ u ∈ F,
                                  a * ↑n < DPTheory.MarginalReleaseBarriers.paritySum u D →
                                    3 / 4 ≤ ∫ (o : Ω), X u o ∂M D) →
                              (∀ (D : DPTheory.MarginalReleaseBarriers.DB d n),
                                  ∀ u ∈ F,
                                    DPTheory.MarginalReleaseBarriers.paritySum u D < -(a * ↑n) →
                                      ∫ (o : Ω), X u o ∂M D ≤ 1 / 4) →
                                √(↑(Finset.card F) / 2) / (8 * √(ε ^ 2 + δ)) ≤ 2 * a * ↑n + 2
```

### `DPTheory.MarginalReleaseBarriers.conditional_batch` (`theorem`, L1368)

```lean
theorem DPTheory.MarginalReleaseBarriers.conditional_batch :
∀ {d : ℕ} {Q : DPTheory.MarginalReleaseBarriers.Family d} {n m : ℕ},
  0 < m →
    0 < n →
      9 < Finset.card Q →
        ∀
          (M :
            DPTheory.MarginalReleaseBarriers.DB d n →
              MeasureTheory.Measure (Fin m → DPTheory.MarginalReleaseBarriers.Scope d))
          {ε δ a : ℝ},
          DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
            0 < ε →
              ε ≤ 1 →
                δ ≤ 1 / 8 →
                  0 < a →
                    a ≤ 1 / 16 →
                      (∀ (D : DPTheory.MarginalReleaseBarriers.DB d n),
                          ∀ J ⊆ Q,
                            ∀ (i : Fin m),
                              ∫ (o : Fin m → DPTheory.MarginalReleaseBarriers.Scope d),
                                  DPTheory.MarginalReleaseBarriers.hit J i o ∂M D =
                                (∑ u ∈ J, DPTheory.MarginalReleaseBarriers.boostWeight a D u) /
                                  ∑ u ∈ Q, DPTheory.MarginalReleaseBarriers.boostWeight a D u) →
                        (∀ (D : DPTheory.MarginalReleaseBarriers.DB d n),
                            ∀ J ⊆ Q,
                              DPTheory.MarginalReleaseBarriers.Uncorrelated (M D)
                                (DPTheory.MarginalReleaseBarriers.hit J)) →
                          2 / 9 * (1 - Real.exp (-(1 / 2))) * √↑m / (4 * √(ε ^ 2 + δ)) ≤
                            a * ↑n / 2 + 1
```

### `DPTheory.MarginalReleaseBarriers.rejection_failure` (`theorem`, L1477)

```lean
theorem DPTheory.MarginalReleaseBarriers.rejection_failure :
∀ {d L l T m S : ℕ} (H Q : DPTheory.MarginalReleaseBarriers.Family d),
  H ⊆ Q →
    Finset.card Q < 8 * Finset.card H →
      ∀ {a η C : ℝ},
        0 < a →
          a ≤ 1 / 16 →
            1 ≤ C →
              ∀ (μ : DPTheory.MarginalReleaseBarriers.Scope d → ℝ),
                (∀ u ∈ Q, |μ u| = 1) →
                  ∀ (y : Fin T → DPTheory.MarginalReleaseBarriers.Scope d → ℝ)
                    (out : DPTheory.MarginalReleaseBarriers.Scope d → ℝ),
                    DPTheory.MarginalReleaseBarriers.WithinRange y out →
                      ∀ (P : Fin T → Fin m → DPTheory.MarginalReleaseBarriers.Scope d)
                        (coin : Fin T → Fin m → ℝ),
                        (∀ (t : Fin T) (j : Fin m), coin t j ≤ 1) →
                          ∀ (F : Fin T → DPTheory.MarginalReleaseBarriers.Family d),
                            (∀ (t : Fin T),
                                S ≤
                                    {j |
                                        coin t j ≤
                                          Real.exp
                                            (η *
                                              (DPTheory.MarginalReleaseBarriers.score a μ y t
                                                  (P t j) -
                                                ↑(Finset.Iio t).card))}.card →
                                  F t ⊆ Finset.image (P t) Finset.univ) →
                              (∀ (t : Fin T),
                                  S ≤
                                    {j |
                                        DPTheory.MarginalReleaseBarriers.highRank Q
                                          (DPTheory.MarginalReleaseBarriers.score a μ y t)
                                          (P t j)}.card) →
                                (∀ (t : Fin T),
                                    DPTheory.MarginalReleaseBarriers.Good
                                      (Finset.image (P t) Finset.univ) L l) →
                                  (∀ (t : Fin T),
                                      32 * ↑T *
                                          (C *
                                            (↑(DPTheory.MarginalReleaseBarriers.reachable Q
                                                    (Finset.image (P t) Finset.univ) L).card +
                                              1)) ≤
                                        ↑(Finset.card Q)) →
                                    (∀ (t : Fin T),
                                        DPTheory.MarginalReleaseBarriers.Good (F t) L l →
                                          DPTheory.MarginalReleaseBarriers.energy Q (y t) ≤
                                            C *
                                              (↑(DPTheory.MarginalReleaseBarriers.reachable Q (F t)
                                                      L).card +
                                                1)) →
                                      ∃ u ∈ H, 1 / 2 < |out u - μ u|
```

### `DPTheory.MarginalReleaseBarriers.boosted_probability` (`theorem`, L2094)

```lean
theorem DPTheory.MarginalReleaseBarriers.boosted_probability :
∀ {d L l : ℕ} {Ω : Type} [inst : MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
  {m T k S : ℕ} (p : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure p]
  (H Q : DPTheory.MarginalReleaseBarriers.Family d),
  H ⊆ Q →
    Finset.card Q < 8 * Finset.card H →
      ∅ ∉ Q →
        (∀ u ∈ Q, Finset.card u ≤ k) →
          0 < m →
            4 * S ≤ m →
              ∀ {a η C : ℝ},
                0 < a →
                  a ≤ 1 / 16 →
                    1 ≤ C →
                      ∀ (μ : DPTheory.MarginalReleaseBarriers.Scope d → ℝ),
                        (∀ u ∈ Q, |μ u| = 1) →
                          ∀ (y : Ω → Fin T → DPTheory.MarginalReleaseBarriers.Scope d → ℝ)
                            (out : Ω → DPTheory.MarginalReleaseBarriers.Scope d → ℝ),
                            (∀ (x : Ω),
                                DPTheory.MarginalReleaseBarriers.WithinRange (y x) (out x)) →
                              ∀ (P : Fin T → Ω → Fin m → DPTheory.MarginalReleaseBarriers.Scope d),
                                (∀ (t : Fin T),
                                    DPTheory.MarginalReleaseBarriers.UniformDraws p Q (P t)) →
                                  ∀ (X : Fin T → Fin m → Ω → ℝ),
                                    (∀ (t : Fin T) (i : Fin m) (x : Ω), X t i x ^ 2 = X t i x) →
                                      (∀ (t : Fin T),
                                          DPTheory.MarginalReleaseBarriers.Uncorrelated p (X t)) →
                                        (∀ (t : Fin T) (i : Fin m), ∫ (x : Ω), X t i x ∂p = 1 / 2) →
                                          (∀ (t : Fin T) (i : Fin m) (x : Ω),
                                              X t i x = 1 →
                                                DPTheory.MarginalReleaseBarriers.highRank Q
                                                  (DPTheory.MarginalReleaseBarriers.score a μ (y x)
                                                    t)
                                                  (P t x i)) →
                                            ∀ (coin : Ω → Fin T → Fin m → ℝ),
                                              (∀ (x : Ω) (t : Fin T) (i : Fin m), coin x t i ≤ 1) →
                                                ∀
                                                  (F :
                                                    Ω →
                                                      Fin T →
                                                        DPTheory.MarginalReleaseBarriers.Family d),
                                                  (∀ (x : Ω) (t : Fin T),
                                                      S ≤
                                                          {i |
                                                              coin x t i ≤
                                                                Real.exp
                                                                  (η *
                                                                    (DPTheory.MarginalReleaseBarriers.score
                                                                        a μ (y x) t (P t x i) -
                                                                      ↑(Finset.Iio t).card))}.card →
                                                        F x t ⊆ Finset.image (P t x) Finset.univ) →
                                                    (∀ (x : Ω) (t : Fin T),
                                                        DPTheory.MarginalReleaseBarriers.Good
                                                            (F x t) L l →
                                                          DPTheory.MarginalReleaseBarriers.energy Q
                                                              (y x t) ≤
                                                            C *
                                                              (↑(DPTheory.MarginalReleaseBarriers.reachable
                                                                      Q (F x t) L).card +
                                                                1)) →
                                                      p.real
                                                          {x | ∀ u ∈ H, |out x u - μ u| ≤ 1 / 2} ≤
                                                        ↑T *
                                                          (DPTheory.MarginalReleaseBarriers.roundBound
                                                              Q k m L l T C +
                                                            4 / ↑m)
```

### `DPTheory.MarginalReleaseBarriers.private_query_instance` (`theorem`, L2238)

```lean
theorem DPTheory.MarginalReleaseBarriers.private_query_instance :
∀ {Ω : Type} [inst : Fintype Ω] [inst_1 : MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  (M : DPTheory.MarginalReleaseBarriers.DB 64 64 → PMF (Fin 10 → Ω))
  (U : (Fin 10 → Ω) → Fin 10 → DPTheory.MarginalReleaseBarriers.Scope 64)
  (K : (Fin 10 → Ω) → Fin 10 → ℝ → PMF Ω) (ε : (Fin 10 → Ω) → Fin 10 → ℝ),
  (∀ (o : Fin 10 → Ω) (t : Fin 10),
      DPTheory.ProbPureDP (fun a => (K o t a).toMeasure) DPTheory.MarginalReleaseBarriers.SumAdj
        (ε o t)) →
    (∀ (D : DPTheory.MarginalReleaseBarriers.DB 64 64) (o : Fin 10 → Ω),
        DPTheory.MarginalReleaseBarriers.mass (M D) o =
          ∏ t,
            DPTheory.MarginalReleaseBarriers.mass
              (K o t (DPTheory.MarginalReleaseBarriers.paritySum (U o t) D)) (o t)) →
      (∀ (o : Fin 10 → Ω), ∑ t, DPTheory.MarginalReleaseBarriers.contrast (ε o t) ≤ 1 / 2) →
        ∀ (out : (Fin 10 → Ω) → DPTheory.MarginalReleaseBarriers.Scope 64 → Bool),
          ¬∀ h ∈ DPTheory.MarginalReleaseBarriers.layer 64 3,
              DPTheory.MarginalReleaseBarriers.SignAccurate M out h
```

### `DPTheory.MarginalReleaseBarriers.postclip_instance` (`theorem`, L2335)

```lean
theorem DPTheory.MarginalReleaseBarriers.postclip_instance :
∀ {Ω : Type} [inst : MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
  (M : DPTheory.MarginalReleaseBarriers.DB 64 16 → MeasureTheory.Measure Ω),
  DPTheory.ProbApproxDP M DPTheory.HammingAdj 1 0 →
    ∀ (X : DPTheory.MarginalReleaseBarriers.Scope 64 → Ω → ℝ),
      (∀ u ∈ DPTheory.MarginalReleaseBarriers.layer 64 3, ∀ (o : Ω), X u o ^ 2 = X u o) →
        (∀ (D : DPTheory.MarginalReleaseBarriers.DB 64 16),
            ∀ u ∈ DPTheory.MarginalReleaseBarriers.layer 64 3,
              ∀ v ∈ DPTheory.MarginalReleaseBarriers.layer 64 3,
                u ≠ v →
                  ∫ (x : Ω),
                      (X u x - ∫ (y : Ω), X u y ∂M D) * (X v x - ∫ (y : Ω), X v y ∂M D) ∂M D =
                    0) →
          (∀ (D : DPTheory.MarginalReleaseBarriers.DB 64 16),
              ∀ u ∈ DPTheory.MarginalReleaseBarriers.layer 64 3,
                4 < DPTheory.MarginalReleaseBarriers.paritySum u D →
                  3 / 4 ≤ ∫ (o : Ω), X u o ∂M D) →
            (∀ (D : DPTheory.MarginalReleaseBarriers.DB 64 16),
                ∀ u ∈ DPTheory.MarginalReleaseBarriers.layer 64 3,
                  DPTheory.MarginalReleaseBarriers.paritySum u D < -4 →
                    ∫ (o : Ω), X u o ∂M D ≤ 1 / 4) →
              False
```

### `DPTheory.MarginalReleaseBarriers.randomizedSign_private` (`theorem`, L2354)

```lean
theorem DPTheory.MarginalReleaseBarriers.randomizedSign_private :
DPTheory.ProbPureDP (fun s => (DPTheory.MarginalReleaseBarriers.randomizedSign s).toMeasure)
  DPTheory.MarginalReleaseBarriers.SumAdj (Real.log 2)
```

## 3. Compiled Non-Vacuity Witnesses (1)

### `DPTheory.MarginalReleaseBarriers.fitted_witness` (`theorem`, L2310)

```lean
theorem DPTheory.MarginalReleaseBarriers.fitted_witness :
∃ z,
  DPTheory.MarginalReleaseBarriers.Completion 2 (DPTheory.MarginalReleaseBarriers.layer 64 3)
      DPTheory.MarginalReleaseBarriers.pair (fun x => 1) (fun x => 1) z ∧
    (∀ u ∈ DPTheory.MarginalReleaseBarriers.pair, z u = 1) ∧
      ∃ u ∈ DPTheory.MarginalReleaseBarriers.layer 64 3, 1 / 2 < |z u - 1|
```

## 4. Negative-Control / Anti-Gaming Theorems (2)

### `DPTheory.MarginalReleaseBarriers.zero_rejected` (`theorem`, L2254)

```lean
theorem DPTheory.MarginalReleaseBarriers.zero_rejected :
∀ (ε δ : ℝ), ¬DPTheory.ProbApproxDP (fun x => 0) DPTheory.MarginalReleaseBarriers.SumAdj ε δ
```

### `DPTheory.MarginalReleaseBarriers.exact_rejected` (`theorem`, L2260)

```lean
theorem DPTheory.MarginalReleaseBarriers.exact_rejected :
∀ (ε : ℝ) {δ : ℝ},
  δ < 1 →
    ¬DPTheory.ProbApproxDP (fun x => MeasureTheory.Measure.dirac x)
        DPTheory.MarginalReleaseBarriers.SumAdj ε δ
```

## 5. Index of Remaining Public Declarations (102)

| Line | Kind | Declaration |
|---:|---|---|
| L69 | `theorem` | `DPTheory.MarginalReleaseBarriers.boundary_xor` |
| L92 | `theorem` | `DPTheory.MarginalReleaseBarriers.Good.mono` |
| L95 | `theorem` | `DPTheory.MarginalReleaseBarriers.Reach.mono` |
| L100 | `theorem` | `DPTheory.MarginalReleaseBarriers.xor_size` |
| L104 | `theorem` | `DPTheory.MarginalReleaseBarriers.Good.unique` |
| L120 | `def` | `DPTheory.MarginalReleaseBarriers.moment` |
| L124 | `theorem` | `DPTheory.MarginalReleaseBarriers.Good.eval` |
| L130 | `theorem` | `DPTheory.MarginalReleaseBarriers.Good.join` |
| L142 | `theorem` | `DPTheory.MarginalReleaseBarriers.Good.trans` |
| L149 | `theorem` | `DPTheory.MarginalReleaseBarriers.tensor_psd` |
| L191 | `theorem` | `DPTheory.MarginalReleaseBarriers.sparse_extension` |
| L247 | `theorem` | `DPTheory.MarginalReleaseBarriers.clip_box` |
| L252 | `theorem` | `DPTheory.MarginalReleaseBarriers.clip_gap` |
| L274 | `theorem` | `DPTheory.MarginalReleaseBarriers.energy_le` |
| L302 | `theorem` | `DPTheory.MarginalReleaseBarriers.loss_nonneg` |
| L305 | `theorem` | `DPTheory.MarginalReleaseBarriers.exact_projection` |
| L325 | `theorem` | `DPTheory.MarginalReleaseBarriers.rules_imply_sparse` |
| L336 | `theorem` | `DPTheory.MarginalReleaseBarriers.ridge_accuracy` |
| L387 | `theorem` | `DPTheory.MarginalReleaseBarriers.off_loss` |
| L422 | `theorem` | `DPTheory.MarginalReleaseBarriers.small_coordinate` |
| L446 | `theorem` | `DPTheory.MarginalReleaseBarriers.energy_failure` |
| L482 | `theorem` | `DPTheory.MarginalReleaseBarriers.pattern_failure` |
| L598 | `theorem` | `DPTheory.MarginalReleaseBarriers.count_variance` |
| L674 | `theorem` | `DPTheory.MarginalReleaseBarriers.chi_abs` |
| L680 | `theorem` | `DPTheory.MarginalReleaseBarriers.character_product` |
| L711 | `theorem` | `DPTheory.MarginalReleaseBarriers.chi_mul` |
| L715 | `theorem` | `DPTheory.MarginalReleaseBarriers.chi_sum` |
| L741 | `def` | `DPTheory.MarginalReleaseBarriers.walsh` |
| L744 | `def` | `DPTheory.MarginalReleaseBarriers.envelope` |
| L747 | `theorem` | `DPTheory.MarginalReleaseBarriers.envelope_mass` |
| L753 | `theorem` | `DPTheory.MarginalReleaseBarriers.envelope_nonneg` |
| L762 | `theorem` | `DPTheory.MarginalReleaseBarriers.envelope_empty` |
| L771 | `theorem` | `DPTheory.MarginalReleaseBarriers.walsh_bound` |
| L798 | `theorem` | `DPTheory.MarginalReleaseBarriers.likelihood_lower` |
| L824 | `theorem` | `DPTheory.MarginalReleaseBarriers.split_sum` |
| L837 | `def` | `DPTheory.MarginalReleaseBarriers.tilt` |
| L840 | `theorem` | `DPTheory.MarginalReleaseBarriers.tilt_nonneg` |
| L847 | `theorem` | `DPTheory.MarginalReleaseBarriers.tilt_mass` |
| L853 | `theorem` | `DPTheory.MarginalReleaseBarriers.tilt_step` |
| L896 | `theorem` | `DPTheory.MarginalReleaseBarriers.transcript_lower` |
| L919 | `theorem` | `DPTheory.MarginalReleaseBarriers.mass_sum` |
| L929 | `def` | `DPTheory.MarginalReleaseBarriers.sign` |
| L931 | `theorem` | `DPTheory.MarginalReleaseBarriers.weighted_failure` |
| L958 | `theorem` | `DPTheory.MarginalReleaseBarriers.sign_cost` |
| L974 | `theorem` | `DPTheory.MarginalReleaseBarriers.envelope_targets` |
| L987 | `theorem` | `DPTheory.MarginalReleaseBarriers.adaptive_parity` |
| L1105 | `theorem` | `DPTheory.MarginalReleaseBarriers.reachable_card` |
| L1114 | `theorem` | `DPTheory.MarginalReleaseBarriers.two_good` |
| L1138 | `theorem` | `DPTheory.MarginalReleaseBarriers.layer_card` |
| L1141 | `theorem` | `DPTheory.MarginalReleaseBarriers.layer_nonempty_scope` |
| L1174 | `def` | `DPTheory.MarginalReleaseBarriers.pattern` |
| L1178 | `theorem` | `DPTheory.MarginalReleaseBarriers.recover_parity` |
| L1190 | `theorem` | `DPTheory.MarginalReleaseBarriers.fourier_failure` |
| L1199 | `theorem` | `DPTheory.MarginalReleaseBarriers.flip_half` |
| L1218 | `def` | `DPTheory.MarginalReleaseBarriers.rows` |
| L1220 | `theorem` | `DPTheory.MarginalReleaseBarriers.rows_update` |
| L1229 | `theorem` | `DPTheory.MarginalReleaseBarriers.rows_sum` |
| L1307 | `theorem` | `DPTheory.MarginalReleaseBarriers.balanced_row` |
| L1348 | `theorem` | `DPTheory.MarginalReleaseBarriers.batch_gap` |
| L1444 | `theorem` | `DPTheory.MarginalReleaseBarriers.maximal_score` |
| L1519 | `def` | `DPTheory.MarginalReleaseBarriers.vertices` |
| L1521 | `theorem` | `DPTheory.MarginalReleaseBarriers.incidence_bound` |
| L1549 | `theorem` | `DPTheory.MarginalReleaseBarriers.candidate_count` |
| L1557 | `theorem` | `DPTheory.MarginalReleaseBarriers.candidate_mem` |
| L1573 | `theorem` | `DPTheory.MarginalReleaseBarriers.supersets_mem` |
| L1588 | `theorem` | `DPTheory.MarginalReleaseBarriers.covers_count` |
| L1601 | `theorem` | `DPTheory.MarginalReleaseBarriers.bad_support_count` |
| L1623 | `theorem` | `DPTheory.MarginalReleaseBarriers.exists_good_support` |
| L1643 | `theorem` | `DPTheory.MarginalReleaseBarriers.draws_card` |
| L1651 | `theorem` | `DPTheory.MarginalReleaseBarriers.layer_local_count` |
| L1659 | `def` | `DPTheory.MarginalReleaseBarriers.confined` |
| L1662 | `theorem` | `DPTheory.MarginalReleaseBarriers.confined_card` |
| L1674 | `def` | `DPTheory.MarginalReleaseBarriers.rare` |
| L1681 | `theorem` | `DPTheory.MarginalReleaseBarriers.choose_positions` |
| L1697 | `theorem` | `DPTheory.MarginalReleaseBarriers.rare_cover` |
| L1740 | `theorem` | `DPTheory.MarginalReleaseBarriers.ordered_moment` |
| L1764 | `theorem` | `DPTheory.MarginalReleaseBarriers.ordered_bad_count` |
| L1794 | `theorem` | `DPTheory.MarginalReleaseBarriers.ordered_reach_count` |
| L1816 | `theorem` | `DPTheory.MarginalReleaseBarriers.local_pow` |
| L1844 | `theorem` | `DPTheory.MarginalReleaseBarriers.layer_lower` |
| L1856 | `theorem` | `DPTheory.MarginalReleaseBarriers.choose_scaled` |
| L1872 | `theorem` | `DPTheory.MarginalReleaseBarriers.cover_power` |
| L1895 | `theorem` | `DPTheory.MarginalReleaseBarriers.moment_exponents` |
| L1934 | `theorem` | `DPTheory.MarginalReleaseBarriers.moment_scaled` |
| L1957 | `theorem` | `DPTheory.MarginalReleaseBarriers.geometric_moment` |
| L1976 | `theorem` | `DPTheory.MarginalReleaseBarriers.normalized_moment` |
| L1990 | `theorem` | `DPTheory.MarginalReleaseBarriers.reach_expectation` |
| L2019 | `theorem` | `DPTheory.MarginalReleaseBarriers.calibrated_sample` |
| L2039 | `def` | `DPTheory.MarginalReleaseBarriers.trouble` |
| L2053 | `theorem` | `DPTheory.MarginalReleaseBarriers.mean_trouble` |
| L2077 | `def` | `DPTheory.MarginalReleaseBarriers.penalty` |
| L2080 | `theorem` | `DPTheory.MarginalReleaseBarriers.mean_penalty` |
| L2192 | `theorem` | `DPTheory.MarginalReleaseBarriers.pair_good` |
| L2194 | `theorem` | `DPTheory.MarginalReleaseBarriers.triple_count` |
| L2196 | `theorem` | `DPTheory.MarginalReleaseBarriers.boosted_instance` |
| L2209 | `theorem` | `DPTheory.MarginalReleaseBarriers.pair_projection` |
| L2224 | `theorem` | `DPTheory.MarginalReleaseBarriers.dense_escape` |
| L2265 | `theorem` | `DPTheory.MarginalReleaseBarriers.exact_escape` |
| L2279 | `theorem` | `DPTheory.MarginalReleaseBarriers.clipping_equality_control` |
| L2282 | `theorem` | `DPTheory.MarginalReleaseBarriers.pair_only` |
| L2360 | `theorem` | `DPTheory.MarginalReleaseBarriers.randomizedSign_failure` |
| L2379 | `theorem` | `DPTheory.MarginalReleaseBarriers.triple_scale` |
