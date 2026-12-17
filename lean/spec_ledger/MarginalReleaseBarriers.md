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
| Headline Transitive Local Defs Included | 61 / 61 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 1 |
| Negative-Control / Anti-Gaming Theorems | 2 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (61)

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

### `DPTheory.MarginalReleaseBarriers.moment` (`def`, L120)

```lean
def DPTheory.MarginalReleaseBarriers.moment :
{d : ℕ} →
  DPTheory.MarginalReleaseBarriers.Family d →
    ℕ →
      (DPTheory.MarginalReleaseBarriers.Scope d → ℝ) → DPTheory.MarginalReleaseBarriers.Scope d → ℝ
:=
fun {d} F L z u =>
  if h : DPTheory.MarginalReleaseBarriers.Reach F L u then ∏ e ∈ Exists.choose h, z e else 0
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

### `DPTheory.MarginalReleaseBarriers.walsh` (`def`, L741)

```lean
def DPTheory.MarginalReleaseBarriers.walsh :
{d T : ℕ} →
  (Fin T → DPTheory.MarginalReleaseBarriers.Scope d) →
    (Fin T → ℝ) → Finset (Fin T) → DPTheory.MarginalReleaseBarriers.Scope d → ℝ
:=
fun {d T} U ξ s h =>
  ∑ x,
    DPTheory.MarginalReleaseBarriers.chi h x * DPTheory.MarginalReleaseBarriers.likelihood U ξ s x
```

### `DPTheory.MarginalReleaseBarriers.envelope` (`def`, L744)

```lean
def DPTheory.MarginalReleaseBarriers.envelope :
{d T : ℕ} →
  (Fin T → DPTheory.MarginalReleaseBarriers.Scope d) →
    (Fin T → ℝ) → Finset (Fin T) → DPTheory.MarginalReleaseBarriers.Scope d → ℝ
:=
fun {d T} U g s h => ∑ a ∈ s.powerset, if Finset.fold symmDiff ∅ U a = h then ∏ i ∈ a, g i else 0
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

### `DPTheory.MarginalReleaseBarriers.tilt` (`def`, L837)

```lean
def DPTheory.MarginalReleaseBarriers.tilt :
{d n : ℕ} →
  DPTheory.MarginalReleaseBarriers.Scope d →
    ℝ → Finset (Fin n) → DPTheory.MarginalReleaseBarriers.DB d n → ℝ
:=
fun {d n} h s A D => ∏ i ∈ A, (1 + s * DPTheory.MarginalReleaseBarriers.chi h (D i))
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

### `DPTheory.MarginalReleaseBarriers.sign` (`def`, L929)

```lean
def DPTheory.MarginalReleaseBarriers.sign :
Bool → ℝ
:=
fun b => if b = true then 1 else -1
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

### `DPTheory.MarginalReleaseBarriers.pattern` (`def`, L1174)

```lean
def DPTheory.MarginalReleaseBarriers.pattern :
{d : ℕ} →
  (DPTheory.MarginalReleaseBarriers.Scope d → ℝ) → DPTheory.MarginalReleaseBarriers.Row d → ℝ
:=
fun {d} y x =>
  (∑ u, DPTheory.MarginalReleaseBarriers.chi u x * y u) /
    ↑(Fintype.card (DPTheory.MarginalReleaseBarriers.Row d))
```

### `DPTheory.MarginalReleaseBarriers.rows` (`def`, L1218)

```lean
def DPTheory.MarginalReleaseBarriers.rows :
{d n : ℕ} → DPTheory.MarginalReleaseBarriers.Row d → ℕ → DPTheory.MarginalReleaseBarriers.DB d n
:=
fun {d n} x c i => if ↑i < c then x else fun x => false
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

### `DPTheory.MarginalReleaseBarriers.vertices` (`def`, L1519)

```lean
def DPTheory.MarginalReleaseBarriers.vertices :
{d : ℕ} → DPTheory.MarginalReleaseBarriers.Family d → Finset (Fin d)
:=
fun {d} A => Finset.biUnion A id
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

### `DPTheory.MarginalReleaseBarriers.confined` (`def`, L1659)

```lean
def DPTheory.MarginalReleaseBarriers.confined :
{d m : ℕ} →
  DPTheory.MarginalReleaseBarriers.Family d →
    Finset (Fin m) →
      DPTheory.MarginalReleaseBarriers.Scope d →
        Finset (Fin m → DPTheory.MarginalReleaseBarriers.Scope d)
:=
fun {d m} Q I V =>
  Fintype.piFinset fun i => if i ∈ I then DPTheory.MarginalReleaseBarriers.restricted Q V else Q
```

### `DPTheory.MarginalReleaseBarriers.rare` (`def`, L1674)

```lean
def DPTheory.MarginalReleaseBarriers.rare :
{d m : ℕ} →
  (Fin m → DPTheory.MarginalReleaseBarriers.Scope d) →
    ℕ → ℕ → Finset (DPTheory.MarginalReleaseBarriers.Family d)
:=
fun {d m} P s r =>
  {A ∈ Finset.powersetCard s (Finset.image P Finset.univ) |
    Finset.card (DPTheory.MarginalReleaseBarriers.boundary A) ≤ r}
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

### `DPTheory.MarginalReleaseBarriers.trouble` (`def`, L2039)

```lean
def DPTheory.MarginalReleaseBarriers.trouble :
{d m : ℕ} →
  ℕ →
    ℕ →
      DPTheory.MarginalReleaseBarriers.Family d →
        ℝ → ℕ → (Fin m → DPTheory.MarginalReleaseBarriers.Scope d) → ℝ
:=
fun {d m} L l Q C T P =>
  (if DPTheory.MarginalReleaseBarriers.Good (Finset.image P Finset.univ) L l then 0 else 1) +
    32 * ↑T *
        (C *
          (↑(DPTheory.MarginalReleaseBarriers.reachable Q (Finset.image P Finset.univ) L).card +
            1)) /
      ↑(Finset.card Q)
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

### `DPTheory.MarginalReleaseBarriers.penalty` (`def`, L2077)

```lean
def DPTheory.MarginalReleaseBarriers.penalty :
{Ω : Type} → {m : ℕ} → (Fin m → Ω → ℝ) → Ω → ℝ
:=
fun {Ω} {m} X x => 16 * (DPTheory.MarginalReleaseBarriers.count X x - ↑m / 2) ^ 2 / ↑m ^ 2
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

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (110)

### `DPTheory.MarginalReleaseBarriers.boundary_xor` (`theorem`, L69)

```lean
theorem DPTheory.MarginalReleaseBarriers.boundary_xor :
∀ {d : ℕ} (A B : DPTheory.MarginalReleaseBarriers.Family d),
  DPTheory.MarginalReleaseBarriers.boundary (symmDiff A B) =
    symmDiff (DPTheory.MarginalReleaseBarriers.boundary A)
      (DPTheory.MarginalReleaseBarriers.boundary B)
```

### `DPTheory.MarginalReleaseBarriers.Good.mono` (`theorem`, L92)

```lean
theorem DPTheory.MarginalReleaseBarriers.Good.mono :
∀ {d L l : ℕ} {F G : DPTheory.MarginalReleaseBarriers.Family d},
  DPTheory.MarginalReleaseBarriers.Good F L l → G ⊆ F → DPTheory.MarginalReleaseBarriers.Good G L l
```

### `DPTheory.MarginalReleaseBarriers.Reach.mono` (`theorem`, L95)

```lean
theorem DPTheory.MarginalReleaseBarriers.Reach.mono :
∀ {d L : ℕ} {F G : DPTheory.MarginalReleaseBarriers.Family d}
  {u : DPTheory.MarginalReleaseBarriers.Scope d},
  DPTheory.MarginalReleaseBarriers.Reach G L u →
    G ⊆ F → DPTheory.MarginalReleaseBarriers.Reach F L u
```

### `DPTheory.MarginalReleaseBarriers.xor_size` (`theorem`, L100)

```lean
theorem DPTheory.MarginalReleaseBarriers.xor_size :
∀ {α : Type} [inst : DecidableEq α] (A B : Finset α), (symmDiff A B).card ≤ A.card + B.card
```

### `DPTheory.MarginalReleaseBarriers.Good.unique` (`theorem`, L104)

```lean
theorem DPTheory.MarginalReleaseBarriers.Good.unique :
∀ {d L l : ℕ} {F : DPTheory.MarginalReleaseBarriers.Family d},
  DPTheory.MarginalReleaseBarriers.Good F L l →
    ∀ {A B : DPTheory.MarginalReleaseBarriers.Family d},
      A ⊆ F →
        B ⊆ F →
          Finset.card A ≤ L →
            Finset.card B ≤ L →
              DPTheory.MarginalReleaseBarriers.boundary A =
                  DPTheory.MarginalReleaseBarriers.boundary B →
                A = B
```

### `DPTheory.MarginalReleaseBarriers.Good.eval` (`theorem`, L124)

```lean
theorem DPTheory.MarginalReleaseBarriers.Good.eval :
∀ {d L l : ℕ} {F : DPTheory.MarginalReleaseBarriers.Family d},
  DPTheory.MarginalReleaseBarriers.Good F L l →
    ∀ (z : DPTheory.MarginalReleaseBarriers.Scope d → ℝ)
      {A : DPTheory.MarginalReleaseBarriers.Family d},
      A ⊆ F →
        Finset.card A ≤ L →
          DPTheory.MarginalReleaseBarriers.moment F L z
              (DPTheory.MarginalReleaseBarriers.boundary A) =
            ∏ e ∈ A, z e
```

### `DPTheory.MarginalReleaseBarriers.Good.join` (`theorem`, L130)

```lean
theorem DPTheory.MarginalReleaseBarriers.Good.join :
∀ {d L l : ℕ} {F : DPTheory.MarginalReleaseBarriers.Family d},
  DPTheory.MarginalReleaseBarriers.Good F L l →
    ∀ {i j k : DPTheory.MarginalReleaseBarriers.Idx d l}
      {A B : DPTheory.MarginalReleaseBarriers.Family d},
      A ⊆ F →
        Finset.card A ≤ L →
          DPTheory.MarginalReleaseBarriers.boundary A = symmDiff ↑i ↑j →
            B ⊆ F →
              Finset.card B ≤ L →
                DPTheory.MarginalReleaseBarriers.boundary B = symmDiff ↑j ↑k →
                  symmDiff A B ⊆ F ∧
                    Finset.card (symmDiff A B) ≤ L ∧
                      DPTheory.MarginalReleaseBarriers.boundary (symmDiff A B) = symmDiff ↑i ↑k
```

### `DPTheory.MarginalReleaseBarriers.Good.trans` (`theorem`, L142)

```lean
theorem DPTheory.MarginalReleaseBarriers.Good.trans :
∀ {d L l : ℕ} {F : DPTheory.MarginalReleaseBarriers.Family d},
  DPTheory.MarginalReleaseBarriers.Good F L l →
    ∀ {i j k : DPTheory.MarginalReleaseBarriers.Idx d l},
      DPTheory.MarginalReleaseBarriers.Reach F L (symmDiff ↑i ↑j) →
        DPTheory.MarginalReleaseBarriers.Reach F L (symmDiff ↑j ↑k) →
          DPTheory.MarginalReleaseBarriers.Reach F L (symmDiff ↑i ↑k)
```

### `DPTheory.MarginalReleaseBarriers.tensor_psd` (`theorem`, L149)

```lean
theorem DPTheory.MarginalReleaseBarriers.tensor_psd :
∀ {d : ℕ} {F : DPTheory.MarginalReleaseBarriers.Family d} {ι : Type} [inst : Fintype ι]
  [inst_1 : DecidableEq ι] (r : ι → ι) (A : ι → DPTheory.MarginalReleaseBarriers.Family d)
  (z : DPTheory.MarginalReleaseBarriers.Scope d → ℝ),
  (∀ e ∈ F, |z e| ≤ 1) →
    ∀ (c : ι → ℝ),
      0 ≤
        ∑ i,
          ∑ j,
            c i * c j *
              ((if r i = r j then 1 else 0) * ∏ e ∈ F, if e ∈ symmDiff (A i) (A j) then z e else 1)
```

### `DPTheory.MarginalReleaseBarriers.sparse_extension` (`theorem`, L191)

```lean
theorem DPTheory.MarginalReleaseBarriers.sparse_extension :
∀ {d L l : ℕ} {F : DPTheory.MarginalReleaseBarriers.Family d},
  DPTheory.MarginalReleaseBarriers.Good F L l →
    1 ≤ L →
      ∀ (z : DPTheory.MarginalReleaseBarriers.Scope d → ℝ),
        (∀ e ∈ F, |z e| ≤ 1) →
          DPTheory.MarginalReleaseBarriers.Feasible l
              (DPTheory.MarginalReleaseBarriers.moment F L z) ∧
            (∀ e ∈ F, DPTheory.MarginalReleaseBarriers.moment F L z e = z e) ∧
              ∀ (u : DPTheory.MarginalReleaseBarriers.Scope d),
                ¬DPTheory.MarginalReleaseBarriers.Reach F L u →
                  DPTheory.MarginalReleaseBarriers.moment F L z u = 0
```

### `DPTheory.MarginalReleaseBarriers.clip_box` (`theorem`, L247)

```lean
theorem DPTheory.MarginalReleaseBarriers.clip_box :
∀ (x : ℝ), |DPTheory.MarginalReleaseBarriers.clip x| ≤ 1
```

### `DPTheory.MarginalReleaseBarriers.clip_gap` (`theorem`, L252)

```lean
theorem DPTheory.MarginalReleaseBarriers.clip_gap :
∀ {x : ℝ},
  |x| ≤ 1 →
    ∀ (b : ℝ),
      (DPTheory.MarginalReleaseBarriers.clip b - b) ^ 2 +
          (x - DPTheory.MarginalReleaseBarriers.clip b) ^ 2 ≤
        (x - b) ^ 2
```

### `DPTheory.MarginalReleaseBarriers.energy_le` (`theorem`, L274)

```lean
theorem DPTheory.MarginalReleaseBarriers.energy_le :
∀ {d l : ℕ} {y : DPTheory.MarginalReleaseBarriers.Scope d → ℝ},
  DPTheory.MarginalReleaseBarriers.Feasible l y →
    ∀ (Q : DPTheory.MarginalReleaseBarriers.Family d),
      DPTheory.MarginalReleaseBarriers.energy Q y ≤ ↑(Finset.card Q)
```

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

### `DPTheory.MarginalReleaseBarriers.loss_nonneg` (`theorem`, L302)

```lean
theorem DPTheory.MarginalReleaseBarriers.loss_nonneg :
∀ {d : ℕ} {F : DPTheory.MarginalReleaseBarriers.Family d}
  {w : DPTheory.MarginalReleaseBarriers.Scope d → ℝ},
  (∀ u ∈ F, 0 ≤ w u) →
    ∀ (b y : DPTheory.MarginalReleaseBarriers.Scope d → ℝ),
      0 ≤ DPTheory.MarginalReleaseBarriers.loss F w b y
```

### `DPTheory.MarginalReleaseBarriers.exact_projection` (`theorem`, L305)

```lean
theorem DPTheory.MarginalReleaseBarriers.exact_projection :
∀ {d L l : ℕ} {F : DPTheory.MarginalReleaseBarriers.Family d}
  {y w b : DPTheory.MarginalReleaseBarriers.Scope d → ℝ},
  DPTheory.MarginalReleaseBarriers.Good F L l →
    1 ≤ L →
      (∀ u ∈ F, 0 < w u) →
        DPTheory.MarginalReleaseBarriers.Feasible l y →
          (∀ (v : DPTheory.MarginalReleaseBarriers.Scope d → ℝ),
              DPTheory.MarginalReleaseBarriers.Feasible l v →
                DPTheory.MarginalReleaseBarriers.loss F w b y ≤
                  DPTheory.MarginalReleaseBarriers.loss F w b v) →
            ∀ u ∈ F, y u = DPTheory.MarginalReleaseBarriers.clip (b u)
```

### `DPTheory.MarginalReleaseBarriers.rules_imply_sparse` (`theorem`, L325)

```lean
theorem DPTheory.MarginalReleaseBarriers.rules_imply_sparse :
∀ {d L l : ℕ} {F Q : DPTheory.MarginalReleaseBarriers.Family d}
  {y w b : DPTheory.MarginalReleaseBarriers.Scope d → ℝ},
  DPTheory.MarginalReleaseBarriers.Good F L l →
    1 ≤ L →
      (∀ u ∈ F, 0 ≤ w u) →
        DPTheory.MarginalReleaseBarriers.Completion l Q F w b y →
          DPTheory.MarginalReleaseBarriers.energy Q y ≤
            ↑(DPTheory.MarginalReleaseBarriers.reachable Q F L).card + 1
```

### `DPTheory.MarginalReleaseBarriers.ridge_accuracy` (`theorem`, L336)

```lean
theorem DPTheory.MarginalReleaseBarriers.ridge_accuracy :
∀ {d l : ℕ} {F Q : DPTheory.MarginalReleaseBarriers.Family d}
  {y w b : DPTheory.MarginalReleaseBarriers.Scope d → ℝ},
  1 ≤ Finset.card Q →
    ∀ (a : ℝ),
      (∀ (v : DPTheory.MarginalReleaseBarriers.Scope d → ℝ),
          DPTheory.MarginalReleaseBarriers.Feasible l v →
            DPTheory.MarginalReleaseBarriers.loss F w b y +
                a ^ 2 / (400 * ↑(Finset.card Q)) * DPTheory.MarginalReleaseBarriers.energy Q y ≤
              DPTheory.MarginalReleaseBarriers.loss F w b v +
                  a ^ 2 / (400 * ↑(Finset.card Q)) * DPTheory.MarginalReleaseBarriers.energy Q v +
                a ^ 2 / (400 * ↑(Finset.card Q))) →
        ∀ (v : DPTheory.MarginalReleaseBarriers.Scope d → ℝ),
          DPTheory.MarginalReleaseBarriers.Feasible l v →
            DPTheory.MarginalReleaseBarriers.loss F w b y -
                DPTheory.MarginalReleaseBarriers.loss F w b v ≤
              a ^ 2 / 200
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

### `DPTheory.MarginalReleaseBarriers.off_loss` (`theorem`, L387)

```lean
theorem DPTheory.MarginalReleaseBarriers.off_loss :
∀ {d l : ℕ} {y w : DPTheory.MarginalReleaseBarriers.Scope d → ℝ}
  (Q : DPTheory.MarginalReleaseBarriers.Family d),
  (∀ u ∈ Q, 0 ≤ w u) →
    DPTheory.MarginalReleaseBarriers.Feasible l y →
      ∀ {v : DPTheory.MarginalReleaseBarriers.Scope d → ℝ},
        DPTheory.MarginalReleaseBarriers.Feasible l v →
          ∀ (b : DPTheory.MarginalReleaseBarriers.Scope d → ℝ),
            DPTheory.MarginalReleaseBarriers.loss Q w b v -
                DPTheory.MarginalReleaseBarriers.loss Q w b y ≤
              ∑ u ∈ Q, 4 * w u * (1 + |b u - 1|)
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

### `DPTheory.MarginalReleaseBarriers.small_coordinate` (`theorem`, L422)

```lean
theorem DPTheory.MarginalReleaseBarriers.small_coordinate :
∀ {d T : ℕ} (H Q : DPTheory.MarginalReleaseBarriers.Family d),
  H ⊆ Q →
    ∀ (y : Fin T → DPTheory.MarginalReleaseBarriers.Scope d → ℝ),
      4 * ∑ t, DPTheory.MarginalReleaseBarriers.energy Q (y t) < ↑(Finset.card H) →
        ∃ u ∈ H, ∀ (t : Fin T), |y t u| < 1 / 2
```

### `DPTheory.MarginalReleaseBarriers.energy_failure` (`theorem`, L446)

```lean
theorem DPTheory.MarginalReleaseBarriers.energy_failure :
∀ {d T : ℕ} (H Q : DPTheory.MarginalReleaseBarriers.Family d),
  H ⊆ Q →
    Finset.card Q < 8 * Finset.card H →
      ∀ (y : Fin T → DPTheory.MarginalReleaseBarriers.Scope d → ℝ)
        (out μ : DPTheory.MarginalReleaseBarriers.Scope d → ℝ),
        (∀ u ∈ H, |μ u| = 1) →
          DPTheory.MarginalReleaseBarriers.WithinRange y out →
            (∀ (t : Fin T),
                32 * ↑T * DPTheory.MarginalReleaseBarriers.energy Q (y t) ≤ ↑(Finset.card Q)) →
              ∃ u ∈ H, 1 / 2 < |out u - μ u|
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

### `DPTheory.MarginalReleaseBarriers.pattern_failure` (`theorem`, L482)

```lean
theorem DPTheory.MarginalReleaseBarriers.pattern_failure :
∀ {k : ℕ} (p p' s : (Fin k → Bool) → ℝ),
  (∀ (b : Fin k → Bool), |s b| = 1) →
    1 / 2 < |∑ b, s b * (p b - p' b)| → ∃ b, 1 / (2 * 2 ^ k) < |p b - p' b|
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

### `DPTheory.MarginalReleaseBarriers.count_variance` (`theorem`, L598)

```lean
theorem DPTheory.MarginalReleaseBarriers.count_variance :
∀ {Ω : Type} [inst : MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω] {m : ℕ}
  (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P] (X : Fin m → Ω → ℝ),
  DPTheory.MarginalReleaseBarriers.Uncorrelated P X →
    (∀ (i : Fin m) (x : Ω), X i x ^ 2 = X i x) →
      ∫ (x : Ω),
          (DPTheory.MarginalReleaseBarriers.count X x -
              ∫ (y : Ω), DPTheory.MarginalReleaseBarriers.count X y ∂P) ^
            2 ∂P ≤
        (√↑m / 2) ^ 2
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

### `DPTheory.MarginalReleaseBarriers.chi_abs` (`theorem`, L674)

```lean
theorem DPTheory.MarginalReleaseBarriers.chi_abs :
∀ {d : ℕ} (u : DPTheory.MarginalReleaseBarriers.Scope d)
  (x : DPTheory.MarginalReleaseBarriers.Row d), |DPTheory.MarginalReleaseBarriers.chi u x| = 1
```

### `DPTheory.MarginalReleaseBarriers.character_product` (`theorem`, L680)

```lean
theorem DPTheory.MarginalReleaseBarriers.character_product :
∀ {d : ℕ} {y : Fin d → ℝ},
  (∀ (i : Fin d), y i ^ 2 = 1) →
    ∀ (I J : Finset (Fin d)), (∏ i ∈ I, y i) * ∏ j ∈ J, y j = ∏ i ∈ symmDiff I J, y i
```

### `DPTheory.MarginalReleaseBarriers.chi_mul` (`theorem`, L711)

```lean
theorem DPTheory.MarginalReleaseBarriers.chi_mul :
∀ {d : ℕ} (u v : DPTheory.MarginalReleaseBarriers.Scope d)
  (x : DPTheory.MarginalReleaseBarriers.Row d),
  DPTheory.MarginalReleaseBarriers.chi u x * DPTheory.MarginalReleaseBarriers.chi v x =
    DPTheory.MarginalReleaseBarriers.chi (symmDiff u v) x
```

### `DPTheory.MarginalReleaseBarriers.chi_sum` (`theorem`, L715)

```lean
theorem DPTheory.MarginalReleaseBarriers.chi_sum :
∀ {d : ℕ} (u : DPTheory.MarginalReleaseBarriers.Scope d),
  ∑ x, DPTheory.MarginalReleaseBarriers.chi u x =
    if u = ∅ then ↑(Fintype.card (DPTheory.MarginalReleaseBarriers.Row d)) else 0
```

### `DPTheory.MarginalReleaseBarriers.envelope_mass` (`theorem`, L747)

```lean
theorem DPTheory.MarginalReleaseBarriers.envelope_mass :
∀ {d T : ℕ} (U : Fin T → DPTheory.MarginalReleaseBarriers.Scope d) (g : Fin T → ℝ)
  (s : Finset (Fin T)), ∑ h, DPTheory.MarginalReleaseBarriers.envelope U g s h = ∏ i ∈ s, (1 + g i)
```

### `DPTheory.MarginalReleaseBarriers.envelope_nonneg` (`theorem`, L753)

```lean
theorem DPTheory.MarginalReleaseBarriers.envelope_nonneg :
∀ {d T : ℕ} {g : Fin T → ℝ},
  (∀ (i : Fin T), 0 ≤ g i) →
    ∀ (U : Fin T → DPTheory.MarginalReleaseBarriers.Scope d) (s : Finset (Fin T))
      (h : DPTheory.MarginalReleaseBarriers.Scope d),
      0 ≤ DPTheory.MarginalReleaseBarriers.envelope U g s h
```

### `DPTheory.MarginalReleaseBarriers.envelope_empty` (`theorem`, L762)

```lean
theorem DPTheory.MarginalReleaseBarriers.envelope_empty :
∀ {d T : ℕ} {g : Fin T → ℝ},
  (∀ (i : Fin T), 0 ≤ g i) →
    ∀ (U : Fin T → DPTheory.MarginalReleaseBarriers.Scope d) (s : Finset (Fin T)),
      1 ≤ DPTheory.MarginalReleaseBarriers.envelope U g s ∅
```

### `DPTheory.MarginalReleaseBarriers.walsh_bound` (`theorem`, L771)

```lean
theorem DPTheory.MarginalReleaseBarriers.walsh_bound :
∀ {d T : ℕ} (U : Fin T → DPTheory.MarginalReleaseBarriers.Scope d) {ξ g : Fin T → ℝ},
  (∀ (i : Fin T), |ξ i| ≤ g i) →
    ∀ (s : Finset (Fin T)) (h : DPTheory.MarginalReleaseBarriers.Scope d),
      |DPTheory.MarginalReleaseBarriers.walsh U ξ s h| ≤
        DPTheory.MarginalReleaseBarriers.envelope U g s h *
          ↑(Fintype.card (DPTheory.MarginalReleaseBarriers.Row d))
```

### `DPTheory.MarginalReleaseBarriers.likelihood_lower` (`theorem`, L798)

```lean
theorem DPTheory.MarginalReleaseBarriers.likelihood_lower :
∀ {d T : ℕ} (U : Fin T → DPTheory.MarginalReleaseBarriers.Scope d) {ξ g : Fin T → ℝ},
  (∀ (i : Fin T), |ξ i| ≤ g i) →
    ∀ (s : Finset (Fin T)),
      ∑ i ∈ s, g i ≤ 1 / 2 →
        ∀ (x : DPTheory.MarginalReleaseBarriers.Row d),
          1 - ∑ i ∈ s, g i ≤ DPTheory.MarginalReleaseBarriers.likelihood U ξ s x
```

### `DPTheory.MarginalReleaseBarriers.split_sum` (`theorem`, L824)

```lean
theorem DPTheory.MarginalReleaseBarriers.split_sum :
∀ {d n : ℕ} (i : Fin n) (f : DPTheory.MarginalReleaseBarriers.DB d n → ℝ),
  ∑ D, f D = ∑ a, ∑ x, f (DPTheory.MarginalReleaseBarriers.fill i a x)
```

### `DPTheory.MarginalReleaseBarriers.tilt_nonneg` (`theorem`, L840)

```lean
theorem DPTheory.MarginalReleaseBarriers.tilt_nonneg :
∀ {d n : ℕ} {s : ℝ},
  |s| = 1 →
    ∀ (h : DPTheory.MarginalReleaseBarriers.Scope d) (A : Finset (Fin n))
      (D : DPTheory.MarginalReleaseBarriers.DB d n),
      0 ≤ DPTheory.MarginalReleaseBarriers.tilt h s A D
```

### `DPTheory.MarginalReleaseBarriers.tilt_mass` (`theorem`, L847)

```lean
theorem DPTheory.MarginalReleaseBarriers.tilt_mass :
∀ {d : ℕ} {h : DPTheory.MarginalReleaseBarriers.Scope d},
  h ≠ ∅ →
    ∀ (s : ℝ) (n : ℕ),
      ∑ D, DPTheory.MarginalReleaseBarriers.tilt h s Finset.univ D =
        ↑(Fintype.card (DPTheory.MarginalReleaseBarriers.DB d n))
```

### `DPTheory.MarginalReleaseBarriers.tilt_step` (`theorem`, L853)

```lean
theorem DPTheory.MarginalReleaseBarriers.tilt_step :
∀ {d T n : ℕ} {p : DPTheory.MarginalReleaseBarriers.DB d n → ℝ}
  {U : Fin T → DPTheory.MarginalReleaseBarriers.Scope d} {g : Fin T → ℝ},
  DPTheory.MarginalReleaseBarriers.Factored p U g →
    ∑ i, g i ≤ 1 / 2 →
      (∀ (i : Fin T), 0 ≤ g i) →
        ∀ (h : DPTheory.MarginalReleaseBarriers.Scope d) {s : ℝ},
          |s| = 1 →
            ∀ {A : Finset (Fin n)} {i : Fin n},
              i ∉ A →
                (1 - 2 * DPTheory.MarginalReleaseBarriers.envelope U g Finset.univ h) *
                    ∑ D, DPTheory.MarginalReleaseBarriers.tilt h s A D * p D ≤
                  ∑ D, DPTheory.MarginalReleaseBarriers.tilt h s (insert i A) D * p D
```

### `DPTheory.MarginalReleaseBarriers.transcript_lower` (`theorem`, L896)

```lean
theorem DPTheory.MarginalReleaseBarriers.transcript_lower :
∀ {d T n : ℕ} {p : DPTheory.MarginalReleaseBarriers.DB d n → ℝ}
  {U : Fin T → DPTheory.MarginalReleaseBarriers.Scope d} {g : Fin T → ℝ},
  (∀ (D : DPTheory.MarginalReleaseBarriers.DB d n), 0 ≤ p D) →
    DPTheory.MarginalReleaseBarriers.Factored p U g →
      ∑ i, g i ≤ 1 / 2 →
        (∀ (i : Fin T), 0 ≤ g i) →
          ∀ (h : DPTheory.MarginalReleaseBarriers.Scope d) {s : ℝ},
            |s| = 1 →
              ∀ (A : Finset (Fin n)),
                (1 - 2 * ↑A.card * DPTheory.MarginalReleaseBarriers.envelope U g Finset.univ h) *
                    ∑ D, p D ≤
                  ∑ D, DPTheory.MarginalReleaseBarriers.tilt h s A D * p D
```

### `DPTheory.MarginalReleaseBarriers.mass_sum` (`theorem`, L919)

```lean
theorem DPTheory.MarginalReleaseBarriers.mass_sum :
∀ {Ω : Type} [inst : Fintype Ω] (P : PMF Ω), ∑ o, DPTheory.MarginalReleaseBarriers.mass P o = 1
```

### `DPTheory.MarginalReleaseBarriers.weighted_failure` (`theorem`, L931)

```lean
theorem DPTheory.MarginalReleaseBarriers.weighted_failure :
∀ {d n : ℕ} {Ω : Type} [inst : Fintype Ω] {M : DPTheory.MarginalReleaseBarriers.DB d n → PMF Ω}
  {out : Ω → DPTheory.MarginalReleaseBarriers.Scope d → Bool}
  {h : DPTheory.MarginalReleaseBarriers.Scope d},
  h ≠ ∅ →
    DPTheory.MarginalReleaseBarriers.SignAccurate M out h →
      ∀ (b : Bool),
        (∑ o,
            if out o h = b then 0
            else
              ∑ D,
                DPTheory.MarginalReleaseBarriers.tilt h (DPTheory.MarginalReleaseBarriers.sign b)
                    Finset.univ D *
                  DPTheory.MarginalReleaseBarriers.mass (M D) o) ≤
          ↑(Fintype.card (DPTheory.MarginalReleaseBarriers.DB d n)) / 4
```

### `DPTheory.MarginalReleaseBarriers.sign_cost` (`theorem`, L958)

```lean
theorem DPTheory.MarginalReleaseBarriers.sign_cost :
∀ {d T n : ℕ} {Ω : Type} [inst : Fintype Ω] {M : DPTheory.MarginalReleaseBarriers.DB d n → PMF Ω}
  {out : Ω → DPTheory.MarginalReleaseBarriers.Scope d → Bool}
  {U : Ω → Fin T → DPTheory.MarginalReleaseBarriers.Scope d} {g : Ω → Fin T → ℝ},
  (∀ (o : Ω),
      DPTheory.MarginalReleaseBarriers.Factored
        (fun D => DPTheory.MarginalReleaseBarriers.mass (M D) o) (U o) (g o)) →
    (∀ (o : Ω), ∑ i, g o i ≤ 1 / 2) →
      (∀ (o : Ω) (i : Fin T), 0 ≤ g o i) →
        ∀ {h : DPTheory.MarginalReleaseBarriers.Scope d},
          h ≠ ∅ →
            DPTheory.MarginalReleaseBarriers.SignAccurate M out h →
              ∑ o,
                  (1 -
                      2 * ↑n *
                        DPTheory.MarginalReleaseBarriers.envelope (U o) (g o) Finset.univ h) *
                    ∑ D, DPTheory.MarginalReleaseBarriers.mass (M D) o ≤
                ↑(Fintype.card (DPTheory.MarginalReleaseBarriers.DB d n)) / 2
```

### `DPTheory.MarginalReleaseBarriers.envelope_targets` (`theorem`, L974)

```lean
theorem DPTheory.MarginalReleaseBarriers.envelope_targets :
∀ {d T : ℕ} {H : DPTheory.MarginalReleaseBarriers.Family d},
  ∅ ∉ H →
    ∀ (U : Fin T → DPTheory.MarginalReleaseBarriers.Scope d) {g : Fin T → ℝ},
      (∀ (i : Fin T), 0 ≤ g i) →
        ∀ {B : ℝ},
          ∑ i, g i ≤ B →
            ∑ h ∈ H, DPTheory.MarginalReleaseBarriers.envelope U g Finset.univ h ≤ Real.exp B - 1
```

### `DPTheory.MarginalReleaseBarriers.adaptive_parity` (`theorem`, L987)

```lean
theorem DPTheory.MarginalReleaseBarriers.adaptive_parity :
∀ {d T n : ℕ} {Ω : Type} [inst : Fintype Ω] {M : DPTheory.MarginalReleaseBarriers.DB d n → PMF Ω}
  {out : Ω → DPTheory.MarginalReleaseBarriers.Scope d → Bool}
  {U : Ω → Fin T → DPTheory.MarginalReleaseBarriers.Scope d} {g : Ω → Fin T → ℝ} {B : ℝ},
  (∀ (o : Ω),
      DPTheory.MarginalReleaseBarriers.Factored
        (fun D => DPTheory.MarginalReleaseBarriers.mass (M D) o) (U o) (g o)) →
    (∀ (o : Ω), ∑ i, g o i ≤ B) →
      B ≤ 1 / 2 →
        (∀ (o : Ω) (i : Fin T), 0 ≤ g o i) →
          ∀ {H : DPTheory.MarginalReleaseBarriers.Family d},
            ∅ ∉ H →
              (∀ h ∈ H, DPTheory.MarginalReleaseBarriers.SignAccurate M out h) →
                ↑(Finset.card H) ≤ 4 * ↑n * (Real.exp B - 1)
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

### `DPTheory.MarginalReleaseBarriers.reachable_card` (`theorem`, L1105)

```lean
theorem DPTheory.MarginalReleaseBarriers.reachable_card :
∀ {d : ℕ} (Q F : DPTheory.MarginalReleaseBarriers.Family d) (L : ℕ),
  (DPTheory.MarginalReleaseBarriers.reachable Q F L).card ≤ 2 ^ Finset.card F
```

### `DPTheory.MarginalReleaseBarriers.two_good` (`theorem`, L1114)

```lean
theorem DPTheory.MarginalReleaseBarriers.two_good :
∀ {d : ℕ} (u v : DPTheory.MarginalReleaseBarriers.Scope d),
  u ≠ ∅ → v ≠ ∅ → ∀ (l : ℕ), DPTheory.MarginalReleaseBarriers.Good {u, v} 2 l
```

### `DPTheory.MarginalReleaseBarriers.layer_card` (`theorem`, L1138)

```lean
theorem DPTheory.MarginalReleaseBarriers.layer_card :
∀ (d k : ℕ), Finset.card (DPTheory.MarginalReleaseBarriers.layer d k) = d.choose k
```

### `DPTheory.MarginalReleaseBarriers.layer_nonempty_scope` (`theorem`, L1141)

```lean
theorem DPTheory.MarginalReleaseBarriers.layer_nonempty_scope :
∀ {d k : ℕ}, k ≠ 0 → ∅ ∉ DPTheory.MarginalReleaseBarriers.layer d k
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

### `DPTheory.MarginalReleaseBarriers.recover_parity` (`theorem`, L1178)

```lean
theorem DPTheory.MarginalReleaseBarriers.recover_parity :
∀ {d : ℕ} (y : DPTheory.MarginalReleaseBarriers.Scope d → ℝ)
  (u : DPTheory.MarginalReleaseBarriers.Scope d),
  ∑ x, DPTheory.MarginalReleaseBarriers.chi u x * DPTheory.MarginalReleaseBarriers.pattern y x = y u
```

### `DPTheory.MarginalReleaseBarriers.fourier_failure` (`theorem`, L1190)

```lean
theorem DPTheory.MarginalReleaseBarriers.fourier_failure :
∀ {d : ℕ} (y z : DPTheory.MarginalReleaseBarriers.Scope d → ℝ)
  (u : DPTheory.MarginalReleaseBarriers.Scope d),
  1 / 2 < |y u - z u| →
    ∃ x,
      1 / (2 * 2 ^ d) <
        |DPTheory.MarginalReleaseBarriers.pattern y x -
            DPTheory.MarginalReleaseBarriers.pattern z x|
```

### `DPTheory.MarginalReleaseBarriers.flip_half` (`theorem`, L1199)

```lean
theorem DPTheory.MarginalReleaseBarriers.flip_half :
∀ {d : ℕ} (F : DPTheory.MarginalReleaseBarriers.Family d),
  ∅ ∉ F →
    ∃ x,
      ∃ J ⊆ F,
        Finset.card F ≤ 2 * Finset.card J ∧ ∀ u ∈ J, DPTheory.MarginalReleaseBarriers.chi u x = -1
```

### `DPTheory.MarginalReleaseBarriers.rows_update` (`theorem`, L1220)

```lean
theorem DPTheory.MarginalReleaseBarriers.rows_update :
∀ {d n : ℕ} (x : DPTheory.MarginalReleaseBarriers.Row d) {c : ℕ} (hc : c < n),
  DPTheory.MarginalReleaseBarriers.rows x (c + 1) =
    Function.update (DPTheory.MarginalReleaseBarriers.rows x c) ⟨c, hc⟩ x
```

### `DPTheory.MarginalReleaseBarriers.rows_sum` (`theorem`, L1229)

```lean
theorem DPTheory.MarginalReleaseBarriers.rows_sum :
∀ {d n : ℕ} {x : DPTheory.MarginalReleaseBarriers.Row d}
  {u : DPTheory.MarginalReleaseBarriers.Scope d},
  DPTheory.MarginalReleaseBarriers.chi u x = -1 →
    ∀ {c : ℕ},
      c ≤ n →
        DPTheory.MarginalReleaseBarriers.paritySum u (DPTheory.MarginalReleaseBarriers.rows x c) =
          ↑n - 2 * ↑c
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

### `DPTheory.MarginalReleaseBarriers.balanced_row` (`theorem`, L1307)

```lean
theorem DPTheory.MarginalReleaseBarriers.balanced_row :
∀ {d : ℕ} (Q : DPTheory.MarginalReleaseBarriers.Family d),
  9 < Finset.card Q →
    ∃ x,
      have j := ↑{u ∈ Q | DPTheory.MarginalReleaseBarriers.chi u x = -1}.card;
      ↑(Finset.card Q) / 3 ≤ j ∧ j ≤ 2 * ↑(Finset.card Q) / 3
```

### `DPTheory.MarginalReleaseBarriers.batch_gap` (`theorem`, L1348)

```lean
theorem DPTheory.MarginalReleaseBarriers.batch_gap :
∀ {j q : ℝ},
  0 < q →
    q / 3 ≤ j →
      j ≤ 2 * q / 3 →
        2 / 9 * (1 - Real.exp (-(1 / 2))) ≤
          j * Real.exp (1 / 2) / (q - j + j * Real.exp (1 / 2)) - j / q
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

### `DPTheory.MarginalReleaseBarriers.maximal_score` (`theorem`, L1444)

```lean
theorem DPTheory.MarginalReleaseBarriers.maximal_score :
∀ {d : ℕ} {Q : DPTheory.MarginalReleaseBarriers.Family d} {T : ℕ} {a : ℝ},
  0 < a →
    a ≤ 1 / 16 →
      ∀ (μ : DPTheory.MarginalReleaseBarriers.Scope d → ℝ),
        (∀ u ∈ Q, |μ u| = 1) →
          ∀ (y : Fin T → DPTheory.MarginalReleaseBarriers.Scope d → ℝ) (t : Fin T),
            (∀ r < t,
                32 * ↑T * DPTheory.MarginalReleaseBarriers.energy Q (y r) ≤ ↑(Finset.card Q)) →
              ∀ (u : DPTheory.MarginalReleaseBarriers.Scope d),
                DPTheory.MarginalReleaseBarriers.highRank Q
                    (DPTheory.MarginalReleaseBarriers.score a μ y t) u →
                  DPTheory.MarginalReleaseBarriers.score a μ y t u = ↑(Finset.Iio t).card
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

### `DPTheory.MarginalReleaseBarriers.incidence_bound` (`theorem`, L1521)

```lean
theorem DPTheory.MarginalReleaseBarriers.incidence_bound :
∀ {d : ℕ} {F : DPTheory.MarginalReleaseBarriers.Family d} {k : ℕ},
  (∀ u ∈ F, Finset.card u ≤ k) →
    DPTheory.MarginalReleaseBarriers.boundary F ⊆ DPTheory.MarginalReleaseBarriers.vertices F ∧
      2 * (DPTheory.MarginalReleaseBarriers.vertices F).card ≤
        k * Finset.card F + Finset.card (DPTheory.MarginalReleaseBarriers.boundary F)
```

### `DPTheory.MarginalReleaseBarriers.candidate_count` (`theorem`, L1549)

```lean
theorem DPTheory.MarginalReleaseBarriers.candidate_count :
∀ (d k s r : ℕ),
  (DPTheory.MarginalReleaseBarriers.candidates d k s r).card ≤
    d.choose (DPTheory.MarginalReleaseBarriers.coverSize d k s r) *
      ((DPTheory.MarginalReleaseBarriers.coverSize d k s r).choose k).choose s
```

### `DPTheory.MarginalReleaseBarriers.candidate_mem` (`theorem`, L1557)

```lean
theorem DPTheory.MarginalReleaseBarriers.candidate_mem :
∀ {d : ℕ} {F : DPTheory.MarginalReleaseBarriers.Family d} {k s r : ℕ},
  F ⊆ DPTheory.MarginalReleaseBarriers.layer d k →
    Finset.card F = s →
      Finset.card (DPTheory.MarginalReleaseBarriers.boundary F) ≤ r →
        F ∈ DPTheory.MarginalReleaseBarriers.candidates d k s r
```

### `DPTheory.MarginalReleaseBarriers.supersets_mem` (`theorem`, L1573)

```lean
theorem DPTheory.MarginalReleaseBarriers.supersets_mem :
∀ {d : ℕ} {F Q A : DPTheory.MarginalReleaseBarriers.Family d},
  F ⊆ Q → A ⊆ F → F ∈ DPTheory.MarginalReleaseBarriers.supersets Q A (Finset.card F)
```

### `DPTheory.MarginalReleaseBarriers.covers_count` (`theorem`, L1588)

```lean
theorem DPTheory.MarginalReleaseBarriers.covers_count :
∀ (d k m s L l : ℕ),
  (DPTheory.MarginalReleaseBarriers.covers d k m s L l).card ≤
    DPTheory.MarginalReleaseBarriers.coverBound d k m s L l
```

### `DPTheory.MarginalReleaseBarriers.bad_support_count` (`theorem`, L1601)

```lean
theorem DPTheory.MarginalReleaseBarriers.bad_support_count :
∀ (d k m L l : ℕ),
  {F ∈ Finset.powersetCard m (DPTheory.MarginalReleaseBarriers.layer d k) |
        ¬DPTheory.MarginalReleaseBarriers.Good F L l}.card ≤
    ∑ s ∈ Finset.Icc 1 (2 * L), DPTheory.MarginalReleaseBarriers.coverBound d k m s L l
```

### `DPTheory.MarginalReleaseBarriers.exists_good_support` (`theorem`, L1623)

```lean
theorem DPTheory.MarginalReleaseBarriers.exists_good_support :
∀ (d k m L l : ℕ),
  ∑ s ∈ Finset.Icc 1 (2 * L), DPTheory.MarginalReleaseBarriers.coverBound d k m s L l <
      (d.choose k).choose m →
    ∃ F ⊆ DPTheory.MarginalReleaseBarriers.layer d k,
      Finset.card F = m ∧ DPTheory.MarginalReleaseBarriers.Good F L l
```

### `DPTheory.MarginalReleaseBarriers.draws_card` (`theorem`, L1643)

```lean
theorem DPTheory.MarginalReleaseBarriers.draws_card :
∀ {d : ℕ} (Q : DPTheory.MarginalReleaseBarriers.Family d) (m : ℕ),
  (DPTheory.MarginalReleaseBarriers.draws Q m).card = Finset.card Q ^ m
```

### `DPTheory.MarginalReleaseBarriers.layer_local_count` (`theorem`, L1651)

```lean
theorem DPTheory.MarginalReleaseBarriers.layer_local_count :
∀ (d k t : ℕ),
  DPTheory.MarginalReleaseBarriers.localCount (DPTheory.MarginalReleaseBarriers.layer d k) t ≤
    t.choose k
```

### `DPTheory.MarginalReleaseBarriers.confined_card` (`theorem`, L1662)

```lean
theorem DPTheory.MarginalReleaseBarriers.confined_card :
∀ {d m : ℕ} (Q : DPTheory.MarginalReleaseBarriers.Family d) (I : Finset (Fin m))
  (V : DPTheory.MarginalReleaseBarriers.Scope d),
  (DPTheory.MarginalReleaseBarriers.confined Q I V).card =
    (DPTheory.MarginalReleaseBarriers.restricted Q V).card ^ I.card * Finset.card Q ^ (m - I.card)
```

### `DPTheory.MarginalReleaseBarriers.choose_positions` (`theorem`, L1681)

```lean
theorem DPTheory.MarginalReleaseBarriers.choose_positions :
∀ {d m : ℕ} {P : Fin m → DPTheory.MarginalReleaseBarriers.Scope d}
  {A : DPTheory.MarginalReleaseBarriers.Family d},
  A ⊆ Finset.image P Finset.univ → ∃ I, I.card = Finset.card A ∧ Finset.image P I = A
```

### `DPTheory.MarginalReleaseBarriers.rare_cover` (`theorem`, L1697)

```lean
theorem DPTheory.MarginalReleaseBarriers.rare_cover :
∀ {d : ℕ} {Q : DPTheory.MarginalReleaseBarriers.Family d} {m k : ℕ},
  (∀ u ∈ Q, Finset.card u ≤ k) →
    ∀ {P : Fin m → DPTheory.MarginalReleaseBarriers.Scope d},
      P ∈ DPTheory.MarginalReleaseBarriers.draws Q m →
        ∀ (s r : ℕ),
          (DPTheory.MarginalReleaseBarriers.rare P s r).card ≤
            ∑ I ∈ Finset.powersetCard s Finset.univ,
              ∑
                V ∈
                  DPTheory.MarginalReleaseBarriers.layer d
                    (DPTheory.MarginalReleaseBarriers.coverSize d k s r),
                if P ∈ DPTheory.MarginalReleaseBarriers.confined Q I V then 1 else 0
```

### `DPTheory.MarginalReleaseBarriers.ordered_moment` (`theorem`, L1740)

```lean
theorem DPTheory.MarginalReleaseBarriers.ordered_moment :
∀ {d : ℕ} {Q : DPTheory.MarginalReleaseBarriers.Family d} {k : ℕ},
  (∀ u ∈ Q, Finset.card u ≤ k) →
    ∀ (m s r : ℕ),
      ∑ P ∈ DPTheory.MarginalReleaseBarriers.draws Q m,
          (DPTheory.MarginalReleaseBarriers.rare P s r).card ≤
        DPTheory.MarginalReleaseBarriers.momentCount Q k m s r
```

### `DPTheory.MarginalReleaseBarriers.ordered_bad_count` (`theorem`, L1764)

```lean
theorem DPTheory.MarginalReleaseBarriers.ordered_bad_count :
∀ {d : ℕ} {Q : DPTheory.MarginalReleaseBarriers.Family d} {k : ℕ},
  (∀ u ∈ Q, Finset.card u ≤ k) →
    ∀ (m L l : ℕ),
      {P ∈ DPTheory.MarginalReleaseBarriers.draws Q m |
            ¬DPTheory.MarginalReleaseBarriers.Good (Finset.image P Finset.univ) L l}.card ≤
        ∑ s ∈ Finset.Icc 1 (2 * L),
          DPTheory.MarginalReleaseBarriers.momentCount Q k m s
            (DPTheory.MarginalReleaseBarriers.radius s L l)
```

### `DPTheory.MarginalReleaseBarriers.ordered_reach_count` (`theorem`, L1794)

```lean
theorem DPTheory.MarginalReleaseBarriers.ordered_reach_count :
∀ {d : ℕ} {Q : DPTheory.MarginalReleaseBarriers.Family d} {k : ℕ},
  (∀ u ∈ Q, Finset.card u ≤ k) →
    ∅ ∉ Q →
      ∀ (m L : ℕ),
        ∑ P ∈ DPTheory.MarginalReleaseBarriers.draws Q m,
            (DPTheory.MarginalReleaseBarriers.reachable Q (Finset.image P Finset.univ) L).card ≤
          ∑ s ∈ Finset.Icc 1 L, DPTheory.MarginalReleaseBarriers.momentCount Q k m s k
```

### `DPTheory.MarginalReleaseBarriers.local_pow` (`theorem`, L1816)

```lean
theorem DPTheory.MarginalReleaseBarriers.local_pow :
∀ {d : ℕ} {Q : DPTheory.MarginalReleaseBarriers.Family d} {k : ℕ},
  (∀ u ∈ Q, Finset.card u ≤ k) →
    ∅ ∉ Q → ∀ (t : ℕ), DPTheory.MarginalReleaseBarriers.localCount Q t ≤ t ^ k
```

### `DPTheory.MarginalReleaseBarriers.layer_lower` (`theorem`, L1844)

```lean
theorem DPTheory.MarginalReleaseBarriers.layer_lower :
∀ {d k : ℕ}, k ≤ d → d ^ k ≤ d.choose k * k ^ k
```

### `DPTheory.MarginalReleaseBarriers.choose_scaled` (`theorem`, L1856)

```lean
theorem DPTheory.MarginalReleaseBarriers.choose_scaled :
∀ (s m : ℕ), m.choose s * s ^ s ≤ (3 * m) ^ s
```

### `DPTheory.MarginalReleaseBarriers.cover_power` (`theorem`, L1872)

```lean
theorem DPTheory.MarginalReleaseBarriers.cover_power :
∀ {d K t r : ℕ},
  1 ≤ d →
    t ≤ d → t ≤ K → 2 * t ≤ K + r → (d.choose t * t ^ K) ^ 2 ≤ (3 ^ K) ^ 2 * (d ^ (K + r) * K ^ K)
```

### `DPTheory.MarginalReleaseBarriers.moment_exponents` (`theorem`, L1895)

```lean
theorem DPTheory.MarginalReleaseBarriers.moment_exponents :
∀ {d : ℕ} {Q : DPTheory.MarginalReleaseBarriers.Family d} {k s m r : ℕ},
  1 ≤ d →
    k ≤ d →
      (∀ u ∈ Q, Finset.card u ≤ k) →
        ∅ ∉ Q →
          DPTheory.MarginalReleaseBarriers.layer d k ⊆ Q →
            s ≤ m →
              r ≤ k * s →
                (DPTheory.MarginalReleaseBarriers.momentCount Q k m s r * s ^ s) ^ 2 * d ^ (k * s) ≤
                  (Finset.card Q ^ m) ^ 2 * d ^ r * ((3 * m) ^ s * 3 ^ (k * s) * k ^ (k * s)) ^ 2 *
                    (k * s) ^ (k * s)
```

### `DPTheory.MarginalReleaseBarriers.moment_scaled` (`theorem`, L1934)

```lean
theorem DPTheory.MarginalReleaseBarriers.moment_scaled :
∀ {d : ℕ} {Q : DPTheory.MarginalReleaseBarriers.Family d} {k s m r : ℕ},
  1 ≤ d →
    k ≤ d →
      2 ≤ k →
        (∀ u ∈ Q, Finset.card u ≤ k) →
          ∅ ∉ Q →
            DPTheory.MarginalReleaseBarriers.layer d k ⊆ Q →
              s ≤ m →
                0 < s →
                  r ≤ k * s →
                    DPTheory.MarginalReleaseBarriers.momentCount Q k m s r ^ 2 * (d ^ k) ^ s ≤
                      (Finset.card Q ^ m) ^ 2 * d ^ r *
                        (9 * 9 ^ k * k ^ (3 * k) * m ^ 2 * s ^ (k - 2)) ^ s
```

### `DPTheory.MarginalReleaseBarriers.geometric_moment` (`theorem`, L1957)

```lean
theorem DPTheory.MarginalReleaseBarriers.geometric_moment :
∀ {d L : ℕ} {Q : DPTheory.MarginalReleaseBarriers.Family d} {k s m r : ℕ},
  1 ≤ d →
    k ≤ d →
      2 ≤ k →
        (∀ u ∈ Q, Finset.card u ≤ k) →
          ∅ ∉ Q →
            DPTheory.MarginalReleaseBarriers.layer d k ⊆ Q →
              s ≤ m →
                0 < s →
                  r ≤ k * s →
                    s ≤ 2 * L →
                      16 * (9 * 9 ^ k * k ^ (3 * k) * m ^ 2 * (2 * L) ^ (k - 2)) ≤ d ^ k →
                        (4 ^ s * DPTheory.MarginalReleaseBarriers.momentCount Q k m s r) ^ 2 ≤
                          (Finset.card Q ^ m) ^ 2 * d ^ r
```

### `DPTheory.MarginalReleaseBarriers.normalized_moment` (`theorem`, L1976)

```lean
theorem DPTheory.MarginalReleaseBarriers.normalized_moment :
∀ {d L : ℕ} {Q : DPTheory.MarginalReleaseBarriers.Family d} {k s m r : ℕ},
  1 ≤ d →
    k ≤ d →
      2 ≤ k →
        (∀ u ∈ Q, Finset.card u ≤ k) →
          ∅ ∉ Q →
            DPTheory.MarginalReleaseBarriers.layer d k ⊆ Q →
              s ≤ m →
                0 < s →
                  r ≤ k * s →
                    s ≤ 2 * L →
                      16 * (9 * 9 ^ k * k ^ (3 * k) * m ^ 2 * (2 * L) ^ (k - 2)) ≤ d ^ k →
                        ↑(DPTheory.MarginalReleaseBarriers.momentCount Q k m s r) /
                            ↑(Finset.card Q) ^ m ≤
                          √(↑d ^ r) / 4 ^ s
```

### `DPTheory.MarginalReleaseBarriers.reach_expectation` (`theorem`, L1990)

```lean
theorem DPTheory.MarginalReleaseBarriers.reach_expectation :
∀ {d L : ℕ} {Q : DPTheory.MarginalReleaseBarriers.Family d} {k m : ℕ},
  1 ≤ d →
    k ≤ d →
      2 ≤ k →
        (∀ u ∈ Q, Finset.card u ≤ k) →
          ∅ ∉ Q →
            DPTheory.MarginalReleaseBarriers.layer d k ⊆ Q →
              L ≤ m →
                16 * (9 * 9 ^ k * k ^ (3 * k) * m ^ 2 * (2 * L) ^ (k - 2)) ≤ d ^ k →
                  (∑ P ∈ DPTheory.MarginalReleaseBarriers.draws Q m,
                        ↑(DPTheory.MarginalReleaseBarriers.reachable Q (Finset.image P Finset.univ)
                              L).card) /
                      ↑(Finset.card Q) ^ m ≤
                    √(↑d ^ k) / 3
```

### `DPTheory.MarginalReleaseBarriers.calibrated_sample` (`theorem`, L2019)

```lean
theorem DPTheory.MarginalReleaseBarriers.calibrated_sample :
∀ {m S : ℕ} {n a ε t : ℝ},
  m < 4 * S → 0 < a → 0 < ε → 0 < t → 32 * √↑S * t / (ε * a) ≤ n → 16 * √↑m * t / (ε * a) < n
```

### `DPTheory.MarginalReleaseBarriers.mean_trouble` (`theorem`, L2053)

```lean
theorem DPTheory.MarginalReleaseBarriers.mean_trouble :
∀ {d : ℕ} {Q : DPTheory.MarginalReleaseBarriers.Family d} {Ω : Type} [inst : MeasurableSpace Ω]
  [MeasurableSingletonClass Ω] [Finite Ω] {m k : ℕ} (p : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure p] (P : Ω → Fin m → DPTheory.MarginalReleaseBarriers.Scope d),
  DPTheory.MarginalReleaseBarriers.UniformDraws p Q P →
    (∀ u ∈ Q, Finset.card u ≤ k) →
      ∅ ∉ Q →
        ∀ (T L l : ℕ) {C : ℝ},
          1 ≤ C →
            ∫ (x : Ω), DPTheory.MarginalReleaseBarriers.trouble L l Q C T (P x) ∂p ≤
              DPTheory.MarginalReleaseBarriers.roundBound Q k m L l T C
```

### `DPTheory.MarginalReleaseBarriers.mean_penalty` (`theorem`, L2080)

```lean
theorem DPTheory.MarginalReleaseBarriers.mean_penalty :
∀ {Ω : Type} [inst : MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω] {m : ℕ}
  (p : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure p],
  0 < m →
    ∀ (X : Fin m → Ω → ℝ),
      (∀ (i : Fin m) (x : Ω), X i x ^ 2 = X i x) →
        DPTheory.MarginalReleaseBarriers.Uncorrelated p X →
          (∀ (i : Fin m), ∫ (x : Ω), X i x ∂p = 1 / 2) →
            ∫ (x : Ω), DPTheory.MarginalReleaseBarriers.penalty X x ∂p ≤ 4 / ↑m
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

### `DPTheory.MarginalReleaseBarriers.pair_good` (`theorem`, L2192)

```lean
theorem DPTheory.MarginalReleaseBarriers.pair_good :
DPTheory.MarginalReleaseBarriers.Good DPTheory.MarginalReleaseBarriers.pair 2 2
```

### `DPTheory.MarginalReleaseBarriers.triple_count` (`theorem`, L2194)

```lean
theorem DPTheory.MarginalReleaseBarriers.triple_count :
Finset.card (DPTheory.MarginalReleaseBarriers.layer 64 3) = 41664
```

### `DPTheory.MarginalReleaseBarriers.boosted_instance` (`theorem`, L2196)

```lean
theorem DPTheory.MarginalReleaseBarriers.boosted_instance :
∀ (y : Fin 3 → DPTheory.MarginalReleaseBarriers.Scope 64 → ℝ)
  (out : DPTheory.MarginalReleaseBarriers.Scope 64 → ℝ),
  DPTheory.MarginalReleaseBarriers.WithinRange y out →
    (∀ (t : Fin 3),
        DPTheory.MarginalReleaseBarriers.Completion 2 (DPTheory.MarginalReleaseBarriers.layer 64 3)
          DPTheory.MarginalReleaseBarriers.pair (fun x => 1) (fun x => 1) (y t)) →
      ∃ u ∈ DPTheory.MarginalReleaseBarriers.layer 64 3, 1 / 2 < |out u - 1|
```

### `DPTheory.MarginalReleaseBarriers.pair_projection` (`theorem`, L2209)

```lean
theorem DPTheory.MarginalReleaseBarriers.pair_projection :
∃ y,
  DPTheory.MarginalReleaseBarriers.Feasible 2 y ∧
    (∀ (v : DPTheory.MarginalReleaseBarriers.Scope 64 → ℝ),
        DPTheory.MarginalReleaseBarriers.Feasible 2 v →
          DPTheory.MarginalReleaseBarriers.loss DPTheory.MarginalReleaseBarriers.pair (fun x => 1)
              (fun x => -2) y ≤
            DPTheory.MarginalReleaseBarriers.loss DPTheory.MarginalReleaseBarriers.pair (fun x => 1)
              (fun x => -2) v) ∧
      (∀ u ∈ DPTheory.MarginalReleaseBarriers.pair, y u = -1) ∧
        DPTheory.MarginalReleaseBarriers.loss DPTheory.MarginalReleaseBarriers.pair (fun x => 1 / 2)
            (fun x => 1) y =
          4
```

### `DPTheory.MarginalReleaseBarriers.dense_escape` (`theorem`, L2224)

```lean
theorem DPTheory.MarginalReleaseBarriers.dense_escape :
(DPTheory.MarginalReleaseBarriers.Feasible 2 fun x => 1) ∧
  (DPTheory.MarginalReleaseBarriers.loss DPTheory.MarginalReleaseBarriers.pair (fun x => 1)
        (fun x => 1) fun x => 1) =
      0 ∧
    ↑(DPTheory.MarginalReleaseBarriers.reachable (DPTheory.MarginalReleaseBarriers.layer 64 3)
              DPTheory.MarginalReleaseBarriers.pair 2).card +
        1 <
      DPTheory.MarginalReleaseBarriers.energy (DPTheory.MarginalReleaseBarriers.layer 64 3) fun x =>
        1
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

### `DPTheory.MarginalReleaseBarriers.exact_escape` (`theorem`, L2265)

```lean
theorem DPTheory.MarginalReleaseBarriers.exact_escape :
∀ (h : DPTheory.MarginalReleaseBarriers.Scope 64),
  DPTheory.MarginalReleaseBarriers.SignAccurate (fun D => PMF.pure (D 0))
    (fun x u => decide (0 < DPTheory.MarginalReleaseBarriers.chi u x)) h
```

### `DPTheory.MarginalReleaseBarriers.clipping_equality_control` (`theorem`, L2279)

```lean
theorem DPTheory.MarginalReleaseBarriers.clipping_equality_control :
DPTheory.MarginalReleaseBarriers.clip 0 ≠ 1 ∧
  (1 - 0) ^ 2 =
    (DPTheory.MarginalReleaseBarriers.clip 0 - 0) ^ 2 +
      (1 - DPTheory.MarginalReleaseBarriers.clip 0) ^ 2
```

### `DPTheory.MarginalReleaseBarriers.pair_only` (`theorem`, L2282)

```lean
theorem DPTheory.MarginalReleaseBarriers.pair_only :
∀ u ∈ DPTheory.MarginalReleaseBarriers.layer 64 3,
  DPTheory.MarginalReleaseBarriers.Reach DPTheory.MarginalReleaseBarriers.pair 2 u →
    u ∈ DPTheory.MarginalReleaseBarriers.pair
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

### `DPTheory.MarginalReleaseBarriers.randomizedSign_failure` (`theorem`, L2360)

```lean
theorem DPTheory.MarginalReleaseBarriers.randomizedSign_failure :
∀ (out : Bool → DPTheory.MarginalReleaseBarriers.Scope 64 → Bool),
  ¬∀ h ∈ DPTheory.MarginalReleaseBarriers.layer 64 3,
      DPTheory.MarginalReleaseBarriers.SignAccurate
        (fun D =>
          DPTheory.MarginalReleaseBarriers.randomizedSign
            (DPTheory.MarginalReleaseBarriers.paritySum DPTheory.MarginalReleaseBarriers.leftTriple
              D))
        out h
```

### `DPTheory.MarginalReleaseBarriers.triple_scale` (`theorem`, L2379)

```lean
theorem DPTheory.MarginalReleaseBarriers.triple_scale :
16 * (9 * 9 ^ 3 * 3 ^ (3 * 3) * (10 ^ 28) ^ 2 * (2 * 640) ^ (3 - 2)) ≤ (10 ^ 24) ^ 3 ∧
  10 ^ 24 < (10 ^ 14) ^ 2 ∧
    10 ^ 14 < 10 ^ 24 ∧
      10 ^ 28 = (10 ^ 14) ^ 2 ∧
        (10 ^ 12) ^ 2 = 10 ^ 24 ∧ (10 ^ 18) ^ 4 = (10 ^ 24) ^ 3 ∧ 10 ^ 12 < 10 ^ 14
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

## 5. Index of Remaining Public Declarations (0)

_None._
