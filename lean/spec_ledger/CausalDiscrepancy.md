# Kernel SpecAudit Ledger: `CausalDiscrepancy.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/CausalDiscrepancy.lean` |
| Module | `DPTheory.Papers.CausalDiscrepancy` |
| SHA-256 | `1d51951e4eba1960c7e11c9c7aa885dc6a2114208c166a5f24c625dbb05fcc02` |
| Line Count | 5,039 |
| Total Local Kernel Declarations | 664 |
| User-Visible Declarations | 345 (345 public, 0 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 2 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 82 / 82 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 12 |
| Negative-Control / Anti-Gaming Theorems | 3 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (117)

### `DPTheory.CausalDiscrepancy.Mat` (`abbrev`, L101)

```lean
abbrev DPTheory.CausalDiscrepancy.Mat :
ℕ → Type
:=
fun n => Fin n → Fin n → ℝ
```

### `DPTheory.CausalDiscrepancy.prefixMat` (`def`, L103)

```lean
def DPTheory.CausalDiscrepancy.prefixMat :
(n : ℕ) → DPTheory.CausalDiscrepancy.Mat n
:=
fun n i j => if j ≤ i then 1 else 0
```

### `DPTheory.CausalDiscrepancy.Triangular` (`def`, L105)

```lean
def DPTheory.CausalDiscrepancy.Triangular :
{n : ℕ} → DPTheory.CausalDiscrepancy.Mat n → Prop
:=
fun {n} B => ∀ (i j : Fin n), i < j → B i j = 0
```

### `DPTheory.CausalDiscrepancy.Correlation` (`def`, L107)

```lean
def DPTheory.CausalDiscrepancy.Correlation :
{n : ℕ} → DPTheory.CausalDiscrepancy.Mat n → Prop
:=
fun {n} Q =>
  (∀ (i : Fin n), Q i i = 1) ∧
    (∀ (i j : Fin n), Q i j = Q j i) ∧
      (∀ (i j : Fin n), |Q i j| ≤ 1) ∧ ∀ (v : Fin n → ℝ), 0 ≤ ∑ i, ∑ j, v i * v j * Q i j
```

### `DPTheory.CausalDiscrepancy.gram` (`def`, L111)

```lean
def DPTheory.CausalDiscrepancy.gram :
{n : ℕ} → DPTheory.CausalDiscrepancy.Mat n → DPTheory.CausalDiscrepancy.Mat n
:=
fun {n} E i j => ∑ k, E k i * E k j
```

### `DPTheory.CausalDiscrepancy.Budget` (`def`, L113)

```lean
def DPTheory.CausalDiscrepancy.Budget :
{n : ℕ} → DPTheory.CausalDiscrepancy.Mat n → DPTheory.CausalDiscrepancy.Mat n → ℝ → Prop
:=
fun {n} A B t =>
  0 ≤ t ∧
    (∃ d L R,
        (∀ (i j : Fin n), B i j = ∑ k, L i k * R j k) ∧
          ∑ i, ∑ k, L i k ^ 2 ≤ t ^ 2 ∧ ∀ (j : Fin n), ∑ k, R j k ^ 2 ≤ 1) ∧
      ∀ (Q : DPTheory.CausalDiscrepancy.Mat n),
        DPTheory.CausalDiscrepancy.Correlation Q →
          ∑ i, ∑ j, DPTheory.CausalDiscrepancy.gram (A - B) i j * Q i j ≤ ↑n * t ^ 2
```

### `DPTheory.CausalDiscrepancy.Online` (`def`, L262)

```lean
def DPTheory.CausalDiscrepancy.Online :
{X Y : Type} →
  {m : ℕ} →
    [inst : MeasurableSpace Y] →
      (Fin m → X → X → Prop) → (X → MeasureTheory.Measure (Fin m → Y)) → Prop
:=
fun {X Y} {m} [MeasurableSpace Y] U P =>
  ∀ (i : Fin m) (x y : X),
    U i x y →
      ∀ (S : Set (Fin m → Y)),
        MeasurableSet S →
          (∀ (a b : Fin m → Y), (∀ j ≤ i, a j = b j) → (a ∈ S ↔ b ∈ S)) → (P x) S = (P y) S
```

### `DPTheory.CausalDiscrepancy.success` (`def`, L285)

```lean
def DPTheory.CausalDiscrepancy.success :
{X : Type} → {m : ℕ} → (X → Fin m → ℝ) → ℝ → X → Set (Fin m → ℝ)
:=
fun {X} {m} f r x => {z | ∀ (i : Fin m), |z i - f x i| ≤ r}
```

### `DPTheory.CausalDiscrepancy.Feasible` (`def`, L295)

```lean
def DPTheory.CausalDiscrepancy.Feasible :
{X : Type} →
  {m : ℕ} → (Fin m → X → X → Prop) → (X → X → Prop) → (X → Fin m → ℝ) → ℝ → ℝ → ℝ → ℝ → Prop
:=
fun {X} {m} U E f ε δ β r =>
  ∃ P,
    DPTheory.CausalDiscrepancy.Online U P ∧
      DPTheory.ProbApproxDP P E ε δ ∧
        ∀ (x : X), ENNReal.ofReal (1 - β) ≤ (P x) (DPTheory.CausalDiscrepancy.success f r x)
```

### `DPTheory.CausalDiscrepancy.label` (`def`, L300)

```lean
def DPTheory.CausalDiscrepancy.label :
{X : Type} → {m : ℕ} → (X → Fin m → ℝ) → ℝ → Fin m → ℝ → X → Bool
:=
fun {X} {m} f r i z x => if |z - f x i| ≤ r then true else false
```

### `DPTheory.CausalDiscrepancy.survives` (`def`, L309)

```lean
def DPTheory.CausalDiscrepancy.survives :
{X : Type} → {m : ℕ} → (X → Fin m → ℝ) → ℝ → X → Set (Fin m → X → Bool)
:=
fun {X} {m} f r x =>
  {c | ∀ (i : Fin m), c i x = true ∧ ∃ z, DPTheory.CausalDiscrepancy.label f r i z = c i}
```

### `DPTheory.CausalDiscrepancy.Tree` (`def`, L313)

```lean
def DPTheory.CausalDiscrepancy.Tree :
{X : Type} →
  {m : ℕ} → (Fin m → X → X → Prop) → (X → X → Prop) → (X → Fin m → ℝ) → ℝ → ℝ → ℝ → ℝ → Prop
:=
fun {X} {m} U E f ε δ β r =>
  ∃ P,
    DPTheory.CausalDiscrepancy.Online U P ∧
      DPTheory.ProbApproxDP P E ε δ ∧
        ∀ (x : X), ENNReal.ofReal (1 - β) ≤ (P x) (DPTheory.CausalDiscrepancy.survives f r x)
```

### `DPTheory.CausalDiscrepancy.Sensitive` (`def`, L380)

```lean
def DPTheory.CausalDiscrepancy.Sensitive :
{n : ℕ} → (Finset (Fin n) → ℝ) → ℝ → Prop
:=
fun {n} g s => ∀ (x : Finset (Fin n)), ∀ j ∉ x, |g (insert j x) - g x| ≤ s
```

### `DPTheory.CausalDiscrepancy.Approximates` (`def`, L391)

```lean
def DPTheory.CausalDiscrepancy.Approximates :
{n : ℕ} → (Finset (Fin n) → ℝ) → ℝ → (Fin n → ℝ) → ℝ → Prop
:=
fun {n} g a A η => ∀ (x : Finset (Fin n)), |g x - a - ∑ j ∈ x, A j| ≤ η
```

### `DPTheory.CausalDiscrepancy.Factors` (`def`, L459)

```lean
def DPTheory.CausalDiscrepancy.Factors :
{I J : Type} → (I → J → ℝ) → ℝ → Prop
:=
fun {I J} A q =>
  ∃ D _inst L R l r,
    0 ≤ l ∧
      0 ≤ r ∧
        l * r ≤ q ∧
          (∀ (i : I) (j : J), A i j = ∑ d, L i d * R j d) ∧
            (∀ (i : I), ∑ d, L i d ^ 2 ≤ l) ∧ ∀ (j : J), ∑ d, R j d ^ 2 ≤ r
```

### `DPTheory.CausalDiscrepancy.overlap` (`def`, L565)

```lean
def DPTheory.CausalDiscrepancy.overlap :
ℝ → ℝ → ℝ
:=
fun ε δ => 2 * (1 - δ) / (1 + Real.exp ε)
```

### `DPTheory.CausalDiscrepancy.moment` (`def`, L625)

```lean
def DPTheory.CausalDiscrepancy.moment :
{Y : Type} → [inst : MeasurableSpace Y] → MeasureTheory.Measure Y → Set Y → (Y → ℝ) → ℝ → ℝ
:=
fun {Y} [MeasurableSpace Y] μ G z a => ∫ (y : Y) in G, (z y - a) ^ 2 ∂μ
```

### `DPTheory.CausalDiscrepancy.proj` (`def`, L657)

```lean
def DPTheory.CausalDiscrepancy.proj :
{I : Type} → [Fintype I] → (I → ℝ) → (I → ℝ) → ℝ
:=
fun {I} [Fintype I] v z => ∑ i, v i * z i
```

### `DPTheory.CausalDiscrepancy.quadratic` (`def`, L659)

```lean
def DPTheory.CausalDiscrepancy.quadratic :
{X I : Type} →
  [Fintype I] →
    (X → MeasureTheory.Measure (I → ℝ)) → (X → Set (I → ℝ)) → (X → I → ℝ) → X → (I → ℝ) → ℝ
:=
fun {X I} [Fintype I] P G f x v =>
  DPTheory.CausalDiscrepancy.moment (P x) (G x) (DPTheory.CausalDiscrepancy.proj v)
    (DPTheory.CausalDiscrepancy.proj v (f x))
```

### `DPTheory.CausalDiscrepancy.Had` (`def`, L706)

```lean
def DPTheory.CausalDiscrepancy.Had :
{I : Type} → [Fintype I] → (I → I → ℝ) → Prop
:=
fun {I} [Fintype I] H =>
  (∀ (j i : I), H j i ^ 2 = 1) ∧
    ∀ (z : I → ℝ),
      ∑ j, DPTheory.CausalDiscrepancy.proj (H j) z ^ 2 = ↑(Fintype.card I) * ∑ i, z i ^ 2
```

### `DPTheory.CausalDiscrepancy.goodBox` (`def`, L744)

```lean
def DPTheory.CausalDiscrepancy.goodBox :
{I : Type} → (I → ℝ) → ℝ → Set (I → ℝ)
:=
fun {I} a r => {z | ∀ (i : I), |z i - a i| ≤ r}
```

### `DPTheory.CausalDiscrepancy.toggle` (`def`, L797)

```lean
def DPTheory.CausalDiscrepancy.toggle :
{I : Type} → [DecidableEq I] → I → (I → Bool) → I → Bool
:=
fun {I} [DecidableEq I] j x i => if i = j then !x i else x i
```

### `DPTheory.CausalDiscrepancy.cubeEdge` (`def`, L804)

```lean
def DPTheory.CausalDiscrepancy.cubeEdge :
{I : Type} → [DecidableEq I] → (I → Bool) → (I → Bool) → Prop
:=
fun {I} [DecidableEq I] x y => ∃ j, DPTheory.CausalDiscrepancy.toggle j x = y
```

### `DPTheory.CausalDiscrepancy.hard` (`def`, L806)

```lean
def DPTheory.CausalDiscrepancy.hard :
{I : Type} → [Fintype I] → (I → I → ℝ) → (I → Bool) → I → ℝ
:=
fun {I} [Fintype I] H x i => ∑ j, if x j = true then H j i else 0
```

### `DPTheory.CausalDiscrepancy.selected` (`def`, L872)

```lean
def DPTheory.CausalDiscrepancy.selected :
{I : Type} → (I → I → ℝ) → I × Bool → I → ℝ
:=
fun {I} H x i => if x.2 = true then H x.1 i else 0
```

### `DPTheory.CausalDiscrepancy.headerEdge` (`def`, L875)

```lean
def DPTheory.CausalDiscrepancy.headerEdge :
{I : Type} → I × Bool → I × Bool → Prop
:=
fun {I} x y => x.1 = y.1 ∧ x.2 ≠ y.2
```

### `DPTheory.CausalDiscrepancy.differences` (`def`, L877)

```lean
def DPTheory.CausalDiscrepancy.differences :
{I X : Type} → (X → X → Prop) → (X → I → ℝ) → Set (I → ℝ)
:=
fun {I X} E f => {z | ∃ x y, E x y ∧ f x - f y = z}
```

### `DPTheory.CausalDiscrepancy.mid` (`def`, L903)

```lean
def DPTheory.CausalDiscrepancy.mid :
{I : Type} → (I → I → ℝ) → I × Bool → I → ℝ
:=
fun {I} H x i => H x.1 i / 2
```

### `DPTheory.CausalDiscrepancy.mask` (`def`, L925)

```lean
def DPTheory.CausalDiscrepancy.mask :
{I : Type} → (I → I → ℝ) → I → I → ℝ
:=
fun {I} H i j => (H j i + 1) / 2
```

### `DPTheory.CausalDiscrepancy.copies` (`def`, L980)

```lean
def DPTheory.CausalDiscrepancy.copies :
{I : Type} → (I → I → ℝ) → (I → Bool) → I → Bool → I → ℕ
:=
fun {I} H x i b j =>
  (if x j = true then 1 else 0) + if H j i = if b = true then 1 else -1 then 0 else 1
```

### `DPTheory.CausalDiscrepancy.distinct` (`def`, L985)

```lean
def DPTheory.CausalDiscrepancy.distinct :
{I : Type} → [Fintype I] → (I → I → ℝ) → (I → Bool) → I → Bool → ℝ
:=
fun {I} [Fintype I] H x i b => ∑ j, if 0 < DPTheory.CausalDiscrepancy.copies H x i b j then 1 else 0
```

### `DPTheory.CausalDiscrepancy.recover` (`def`, L988)

```lean
def DPTheory.CausalDiscrepancy.recover :
{I : Type} → [Fintype I] → (I → I → ℝ) → (I → Bool → ℝ) → I → ℝ
:=
fun {I} [Fintype I] H z i => z i true - z i false + ∑ j, H j i
```

### `DPTheory.CausalDiscrepancy.visible` (`def`, L1084)

```lean
def DPTheory.CausalDiscrepancy.visible :
Fin 2 → (Fin 2 → Bool) → (Fin 2 → Bool) → Prop
:=
fun i x y => ∀ j ≤ i, x j = y j
```

### `DPTheory.CausalDiscrepancy.Count` (`abbrev`, L1099)

```lean
abbrev DPTheory.CausalDiscrepancy.Count :
Type
:=
Fin 1025
```

### `DPTheory.CausalDiscrepancy.countQ` (`def`, L1100)

```lean
def DPTheory.CausalDiscrepancy.countQ :
DPTheory.CausalDiscrepancy.Count → ℤ
:=
fun x => ↑↑x
```

### `DPTheory.CausalDiscrepancy.countEdge` (`def`, L1101)

```lean
def DPTheory.CausalDiscrepancy.countEdge :
DPTheory.CausalDiscrepancy.Count → DPTheory.CausalDiscrepancy.Count → Prop
:=
fun x y => |DPTheory.CausalDiscrepancy.countQ x - DPTheory.CausalDiscrepancy.countQ y| ≤ 1
```

### `DPTheory.CausalDiscrepancy.countPrefix` (`def`, L1102)

```lean
def DPTheory.CausalDiscrepancy.countPrefix :
Fin 2 → DPTheory.CausalDiscrepancy.Count → DPTheory.CausalDiscrepancy.Count → Prop
:=
fun i x y => i = 0 ∨ x = y
```

### `DPTheory.CausalDiscrepancy.release` (`def`, L1103)

```lean
def DPTheory.CausalDiscrepancy.release :
ℤ → Fin 2 → ℝ
:=
fun k => ![0, ↑k]
```

### `DPTheory.CausalDiscrepancy.countWork` (`def`, L1104)

```lean
def DPTheory.CausalDiscrepancy.countWork :
DPTheory.CausalDiscrepancy.Count → Fin 2 → ℝ
:=
fun x => DPTheory.CausalDiscrepancy.release (DPTheory.CausalDiscrepancy.countQ x)
```

### `DPTheory.CausalDiscrepancy.noisy` (`def`, L1106)

```lean
def DPTheory.CausalDiscrepancy.noisy :
DPTheory.CausalDiscrepancy.Count → MeasureTheory.Measure (Fin 2 → ℝ)
:=
fun x =>
  MeasureTheory.Measure.map DPTheory.CausalDiscrepancy.release
    (DPTheory.discLapMech DPTheory.CausalDiscrepancy.countQ 1
        DPTheory.CausalDiscrepancy.noisy._proof_1 (Real.log 2) DPTheory.CausalDiscrepancy.logTwo
        x).toMeasure
```

### `DPTheory.CausalDiscrepancy.mass` (`def`, L1192)

```lean
def DPTheory.CausalDiscrepancy.mass :
{Y : Type} → [Fintype Y] → (Y → ℝ) → Set Y → ℝ
:=
fun {Y} [Fintype Y] p S => ∑ y ∈ S.toFinset, p y
```

### `DPTheory.CausalDiscrepancy.Leaf` (`abbrev`, L1219)

```lean
abbrev DPTheory.CausalDiscrepancy.Leaf :
Type → ℕ → Type
:=
fun X m => Fin m → X → Bool
```

### `DPTheory.CausalDiscrepancy.LeafLP` (`def`, L1221)

```lean
def DPTheory.CausalDiscrepancy.LeafLP :
{X : Type} →
  [Fintype X] →
    {m : ℕ} → (Fin m → X → X → Prop) → (X → X → Prop) → (X → Fin m → ℝ) → ℝ → ℝ → ℝ → ℝ → Prop
:=
fun {X} [Fintype X] {m} U E f ε δ β r =>
  0 ≤ ε ∧
    0 ≤ δ ∧
      ∃ p,
        (∀ (x : X) (y : DPTheory.CausalDiscrepancy.Leaf X m), 0 ≤ p x y) ∧
          (∀ (x : X), DPTheory.CausalDiscrepancy.mass (p x) Set.univ = 1) ∧
            (∀ (x : X),
                1 - β ≤
                  DPTheory.CausalDiscrepancy.mass (p x)
                    (DPTheory.CausalDiscrepancy.survives f r x)) ∧
              (∀ (x y : X),
                  E x y →
                    ∀ (S : Set (DPTheory.CausalDiscrepancy.Leaf X m)),
                      DPTheory.CausalDiscrepancy.mass (p x) S ≤
                        Real.exp ε * DPTheory.CausalDiscrepancy.mass (p y) S + δ) ∧
                ∀ (i : Fin m) (x y : X),
                  U i x y →
                    ∀ (S : Set (DPTheory.CausalDiscrepancy.Leaf X m)),
                      (∀ (a b : DPTheory.CausalDiscrepancy.Leaf X m),
                          (∀ j ≤ i, a j = b j) → (a ∈ S ↔ b ∈ S)) →
                        DPTheory.CausalDiscrepancy.mass (p x) S =
                          DPTheory.CausalDiscrepancy.mass (p y) S
```

### `DPTheory.CausalDiscrepancy.candidates` (`def`, L1312)

```lean
def DPTheory.CausalDiscrepancy.candidates :
{X : Type} → [Fintype X] → {m : ℕ} → (X → Fin m → ℝ) → Finset ℝ
:=
fun {X} [Fintype X] {m} f =>
  insert 0 (Finset.image (fun p => |f p.2.1 p.1 - f p.2.2 p.1| / 2) Finset.univ)
```

### `DPTheory.CausalDiscrepancy.minimax` (`def`, L1529)

```lean
def DPTheory.CausalDiscrepancy.minimax :
{X : Type} → {m : ℕ} → (Fin m → X → X → Prop) → (X → X → Prop) → (X → Fin m → ℝ) → ℝ → ℝ → ℝ → ℝ
:=
fun {X} {m} U E f ε δ β => sInf {r | 0 ≤ r ∧ DPTheory.CausalDiscrepancy.Feasible U E f ε δ β r}
```

### `DPTheory.CausalDiscrepancy.reconstructionRadius` (`def`, L1530)

```lean
def DPTheory.CausalDiscrepancy.reconstructionRadius :
{X : Type} →
  [Fintype X] → {m : ℕ} → (Fin m → X → X → Prop) → (X → X → Prop) → (X → Fin m → ℝ) → ℝ → ℝ → ℝ → ℝ
:=
fun {X} [Fintype X] {m} U E f ε δ β =>
  sInf {r | 0 ≤ r ∧ DPTheory.CausalDiscrepancy.LeafLP U E f ε δ β r}
```

### `DPTheory.CausalDiscrepancy.oneItem` (`def`, L1576)

```lean
def DPTheory.CausalDiscrepancy.oneItem :
{I : Type} → (I → I → ℝ) → I × Bool → I → ℝ
:=
fun {I} H x i => if x.2 = true then 1 else 1 - DPTheory.CausalDiscrepancy.mask H i x.1
```

### `DPTheory.CausalDiscrepancy.Slot` (`abbrev`, L1643)

```lean
abbrev DPTheory.CausalDiscrepancy.Slot :
Type → Type
:=
fun I => I ⊕ (I × Bool) × Bool × I
```

### `DPTheory.CausalDiscrepancy.Stream` (`abbrev`, L1646)

```lean
abbrev DPTheory.CausalDiscrepancy.Stream :
Type → Type
:=
fun I => DPTheory.CausalDiscrepancy.Slot I → Option (I × Bool)
```

### `DPTheory.CausalDiscrepancy.orderIndex` (`def`, L1655)

```lean
def DPTheory.CausalDiscrepancy.orderIndex :
{I : Type} → [inst : Fintype I] → I × Bool → Fin (Fintype.card (I × Bool))
:=
fun {I} [Fintype I] p => (Fintype.equivFin (I × Bool)) p
```

### `DPTheory.CausalDiscrepancy.itemIndex` (`def`, L1656)

```lean
def DPTheory.CausalDiscrepancy.itemIndex :
{I : Type} → [inst : Fintype I] → I → Fin (Fintype.card I)
:=
fun {I} [Fintype I] i => (Fintype.equivFin I) i
```

### `DPTheory.CausalDiscrepancy.seen` (`def`, L1658)

```lean
def DPTheory.CausalDiscrepancy.seen :
{I : Type} →
  [Fintype I] → DPTheory.CausalDiscrepancy.Slot I → DPTheory.CausalDiscrepancy.Slot I → Prop
:=
fun {I} [Fintype I] t u =>
  match t, u with
  | Sum.inl i, Sum.inl j =>
    DPTheory.CausalDiscrepancy.itemIndex j ≤ DPTheory.CausalDiscrepancy.itemIndex i
  | Sum.inl val, Sum.inr val_1 => False
  | Sum.inr val, Sum.inl val_1 => True
  | Sum.inr (p, b, i), Sum.inr (q, c, j) =>
    DPTheory.CausalDiscrepancy.orderIndex q < DPTheory.CausalDiscrepancy.orderIndex p ∨
      q = p ∧
        (c < b ∨
          c = b ∧ DPTheory.CausalDiscrepancy.itemIndex j ≤ DPTheory.CausalDiscrepancy.itemIndex i)
```

### `DPTheory.CausalDiscrepancy.delta` (`def`, L1668)

```lean
def DPTheory.CausalDiscrepancy.delta :
{I : Type} → I → Option (I × Bool) → ℤ
:=
fun {I} j x =>
  match x with
  | none => 0
  | some (k, b) => if k = j then if b = true then -1 else 1 else 0
```

### `DPTheory.CausalDiscrepancy.partialUpdate` (`def`, L1672)

```lean
def DPTheory.CausalDiscrepancy.partialUpdate :
{I : Type} →
  [Fintype I] →
    DPTheory.CausalDiscrepancy.Stream I →
      DPTheory.CausalDiscrepancy.Slot I → I → DPTheory.CausalDiscrepancy.Slot I → ℤ
:=
fun {I} [Fintype I] X t j u =>
  if DPTheory.CausalDiscrepancy.seen t u then DPTheory.CausalDiscrepancy.delta j (X u) else 0
```

### `DPTheory.CausalDiscrepancy.balance` (`def`, L1675)

```lean
def DPTheory.CausalDiscrepancy.balance :
{I : Type} →
  [Fintype I] → DPTheory.CausalDiscrepancy.Stream I → DPTheory.CausalDiscrepancy.Slot I → I → ℤ
:=
fun {I} [Fintype I] X t j => ∑ u, DPTheory.CausalDiscrepancy.partialUpdate X t j u
```

### `DPTheory.CausalDiscrepancy.Strict` (`def`, L1678)

```lean
def DPTheory.CausalDiscrepancy.Strict :
{I : Type} → [Fintype I] → DPTheory.CausalDiscrepancy.Stream I → Prop
:=
fun {I} [Fintype I] X =>
  ∀ (t : DPTheory.CausalDiscrepancy.Slot I) (j : I), 0 ≤ DPTheory.CausalDiscrepancy.balance X t j
```

### `DPTheory.CausalDiscrepancy.eventEdge` (`def`, L1680)

```lean
def DPTheory.CausalDiscrepancy.eventEdge :
{I : Type} →
  [Fintype I] → DPTheory.CausalDiscrepancy.Stream I → DPTheory.CausalDiscrepancy.Stream I → Prop
:=
fun {I} [Fintype I] X Y =>
  DPTheory.CausalDiscrepancy.Strict X ∧
    DPTheory.CausalDiscrepancy.Strict Y ∧
      ∃ u,
        (X u = none ∨ Y u = none) ∧
          X u ≠ Y u ∧ ∀ (v : DPTheory.CausalDiscrepancy.Slot I), v ≠ u → X v = Y v
```

### `DPTheory.CausalDiscrepancy.schedule` (`def`, L1684)

```lean
def DPTheory.CausalDiscrepancy.schedule :
{I : Type} → (I → I → ℝ) → (I → Bool) → DPTheory.CausalDiscrepancy.Stream I
:=
fun {I} H x x_1 =>
  match x_1 with
  | Sum.inl j => if x j = true then some (j, false) else none
  | Sum.inr ((i, b), d, j) => if H j i = if b = true then 1 else -1 then none else some (j, d)
```

### `DPTheory.CausalDiscrepancy.countDistinct` (`def`, L1770)

```lean
def DPTheory.CausalDiscrepancy.countDistinct :
{I : Type} →
  [Fintype I] → Bool → DPTheory.CausalDiscrepancy.Stream I → DPTheory.CausalDiscrepancy.Slot I → ℝ
:=
fun {I} [Fintype I] nz X t =>
  ∑ j,
    if
        if nz = true then DPTheory.CausalDiscrepancy.balance X t j ≠ 0
        else 0 < DPTheory.CausalDiscrepancy.balance X t j then
      1
    else 0
```

### `DPTheory.CausalDiscrepancy.edits` (`def`, L1773)

```lean
def DPTheory.CausalDiscrepancy.edits :
{I : Type} →
  [Fintype I] → DPTheory.CausalDiscrepancy.Stream I → DPTheory.CausalDiscrepancy.Stream I → ℕ
:=
fun {I} [Fintype I] X Y => ∑ u, if X u = Y u then 0 else if X u = none ∨ Y u = none then 1 else 2
```

### `DPTheory.CausalDiscrepancy.secants` (`def`, L1776)

```lean
def DPTheory.CausalDiscrepancy.secants :
{I : Type} →
  [inst : Fintype I] →
    Bool →
      DPTheory.CausalDiscrepancy.Stream I →
        DPTheory.CausalDiscrepancy.Slot I → { Y // DPTheory.CausalDiscrepancy.Strict Y } → ℝ
:=
fun {I} [Fintype I] nz X t Y =>
  (DPTheory.CausalDiscrepancy.countDistinct nz (↑Y) t -
      DPTheory.CausalDiscrepancy.countDistinct nz X t) /
    ↑(DPTheory.CausalDiscrepancy.edits X ↑Y)
```

### `DPTheory.CausalDiscrepancy.leftTwo` (`def`, L1894)

```lean
def DPTheory.CausalDiscrepancy.leftTwo :
Fin 2 → EuclideanSpace ℝ (Fin 2)
:=
fun i => if i = 0 then !₂[1, 0] else !₂[1, 1]
```

### `DPTheory.CausalDiscrepancy.rightTwo` (`def`, L1896)

```lean
def DPTheory.CausalDiscrepancy.rightTwo :
Fin 2 → EuclideanSpace ℝ (Fin 2)
:=
fun i => if i = 0 then !₂[1, 0] else !₂[0, 1]
```

### `DPTheory.CausalDiscrepancy.smallInput` (`def`, L1913)

```lean
def DPTheory.CausalDiscrepancy.smallInput :
Bool → DPTheory.CausalDiscrepancy.Count
:=
fun x => if x = true then 1 else 0
```

### `DPTheory.CausalDiscrepancy.smallLaw` (`def`, L1914)

```lean
def DPTheory.CausalDiscrepancy.smallLaw :
Bool → MeasureTheory.Measure (Fin 2 → ℝ)
:=
fun x => DPTheory.CausalDiscrepancy.noisy (DPTheory.CausalDiscrepancy.smallInput x)
```

### `DPTheory.CausalDiscrepancy.smallTruth` (`def`, L1915)

```lean
def DPTheory.CausalDiscrepancy.smallTruth :
Bool → Fin 2 → ℝ
:=
fun x => DPTheory.CausalDiscrepancy.countWork (DPTheory.CausalDiscrepancy.smallInput x)
```

### `DPTheory.CausalDiscrepancy.smallGood` (`def`, L1916)

```lean
def DPTheory.CausalDiscrepancy.smallGood :
Bool → Set (Fin 2 → ℝ)
:=
fun x =>
  DPTheory.CausalDiscrepancy.success DPTheory.CausalDiscrepancy.countWork 7
    (DPTheory.CausalDiscrepancy.smallInput x)
```

### `DPTheory.CausalDiscrepancy.SecantTree.unitCost` (`def`, L2226)

```lean
def DPTheory.CausalDiscrepancy.SecantTree.unitCost :
{U : Type} → DPTheory.Paper08.TurnstileEvent U → ℕ
:=
fun {U} x =>
  match x with
  | DPTheory.Paper08.TurnstileEvent.noop => 0
  | x => 1
```

### `DPTheory.CausalDiscrepancy.SecantTree.price` (`def`, L2230)

```lean
def DPTheory.CausalDiscrepancy.SecantTree.price :
{U : Type} →
  [DecidableEq U] → DPTheory.Paper08.TurnstileEvent U → DPTheory.Paper08.TurnstileEvent U → ℕ
:=
fun {U} [DecidableEq U] e f =>
  if e = f then 0
  else
    DPTheory.CausalDiscrepancy.SecantTree.unitCost e +
      DPTheory.CausalDiscrepancy.SecantTree.unitCost f
```

### `DPTheory.CausalDiscrepancy.SecantTree.score` (`def`, L2253)

```lean
def DPTheory.CausalDiscrepancy.SecantTree.score :
{U : Type} → [Fintype U] → DPTheory.Paper08.PresenceMode → (U → ℤ) → ℝ
:=
fun {U} [Fintype U] m c => ∑ u, DPTheory.Paper08.presenceInd m (c u)
```

### `DPTheory.CausalDiscrepancy.SecantTree.cost` (`def`, L2310)

```lean
def DPTheory.CausalDiscrepancy.SecantTree.cost :
{T : ℕ} →
  {U : Type} →
    [DecidableEq U] →
      DPTheory.Paper08.TurnstileStream U T → DPTheory.Paper08.TurnstileStream U T → ℕ
:=
fun {T} {U} [DecidableEq U] x y => ∑ s, DPTheory.CausalDiscrepancy.SecantTree.price (x s) (y s)
```

### `DPTheory.CausalDiscrepancy.SecantTree.secantMap` (`def`, L2357)

```lean
def DPTheory.CausalDiscrepancy.SecantTree.secantMap :
{T : ℕ} →
  {U : Type} →
    [DecidableEq U] →
      [Fintype U] →
        DPTheory.Paper08.PresenceMode →
          DPTheory.Paper08.TurnstileStream U T →
            (DPTheory.Paper08.TurnstileStream U T → ℕ) →
              Fin T → DPTheory.Paper08.TurnstileStream U T → ℝ
:=
fun {T} {U} [DecidableEq U] [Fintype U] m x k t y =>
  (DPTheory.CausalDiscrepancy.SecantTree.score m (DPTheory.Paper08.mult y (↑t + 1)) -
      DPTheory.CausalDiscrepancy.SecantTree.score m (DPTheory.Paper08.mult x (↑t + 1))) /
    ↑(k y)
```

### `DPTheory.CausalDiscrepancy.Adaptive.gaussianRealKernel` (`def`, L2528)

```lean
def DPTheory.CausalDiscrepancy.Adaptive.gaussianRealKernel :
{β : Type u_1} →
  [inst : MeasurableSpace β] →
    (q : β → ℝ) → Measurable q → (v : NNReal) → v ≠ 0 → ProbabilityTheory.Kernel β ℝ
:=
fun {β} [MeasurableSpace β] q hq v hv =>
  { toFun := fun b => ProbabilityTheory.gaussianReal (q b) v, measurable' := ⋯ }
```

### `DPTheory.CausalDiscrepancy.Adaptive.Hist` (`abbrev`, L2632)

```lean
abbrev DPTheory.CausalDiscrepancy.Adaptive.Hist :
ℕ → Type
:=
fun n => Fin n → ℝ
```

### `DPTheory.CausalDiscrepancy.Adaptive.Query` (`abbrev`, L2633)

```lean
abbrev DPTheory.CausalDiscrepancy.Adaptive.Query :
Type → Type
:=
fun X => (n : ℕ) → X → DPTheory.CausalDiscrepancy.Adaptive.Hist n → ℝ
```

### `DPTheory.CausalDiscrepancy.Adaptive.splitHist` (`def`, L2638)

```lean
def DPTheory.CausalDiscrepancy.Adaptive.splitHist :
{n : ℕ} →
  DPTheory.CausalDiscrepancy.Adaptive.Hist (n + 1) → DPTheory.CausalDiscrepancy.Adaptive.Hist n × ℝ
:=
fun {n} z => (fun j => z j.castSucc, z (Fin.last n))
```

### `DPTheory.CausalDiscrepancy.Adaptive.transcript` (`def`, L2662)

```lean
def DPTheory.CausalDiscrepancy.Adaptive.transcript :
{X : Type} →
  {v : NNReal} →
    (q : DPTheory.CausalDiscrepancy.Adaptive.Query X) →
      (∀ (i : ℕ) (x : X), Measurable (q i x)) →
        v ≠ 0 → (k : ℕ) → X → MeasureTheory.Measure (Fin k → ℝ)
:=
fun {X} {v} q hq hv =>
  DPTheory.adaptivePi fun i x =>
    DPTheory.CausalDiscrepancy.Adaptive.gaussianRealKernel (q i x) ⋯ v hv
```

### `DPTheory.CausalDiscrepancy.Adaptive.feedback` (`def`, L2873)

```lean
def DPTheory.CausalDiscrepancy.Adaptive.feedback :
DPTheory.CausalDiscrepancy.Adaptive.Query DPTheory.CausalDiscrepancy.Count
:=
fun x x_1 x_2 =>
  match x, x_1, x_2 with
  | 0, x, x_3 => 0
  | i.succ, x, z => ↑↑x + |z (Fin.last i)|
```

### `DPTheory.CausalDiscrepancy.Adaptive.feedbackLaw` (`def`, L2884)

```lean
def DPTheory.CausalDiscrepancy.Adaptive.feedbackLaw :
DPTheory.CausalDiscrepancy.Count → MeasureTheory.Measure (Fin 2 → ℝ)
:=
DPTheory.CausalDiscrepancy.Adaptive.transcript DPTheory.CausalDiscrepancy.Adaptive.feedback
  DPTheory.CausalDiscrepancy.Adaptive.feedbackMeas
  DPTheory.CausalDiscrepancy.Adaptive.feedbackLaw._proof_1 2
```

### `DPTheory.CausalDiscrepancy.Shrinking.signBit` (`def`, L2937)

```lean
def DPTheory.CausalDiscrepancy.Shrinking.signBit :
Bool → ℝ
:=
fun x => if x = true then 1 else -1
```

### `DPTheory.CausalDiscrepancy.Shrinking.centered` (`def`, L2939)

```lean
def DPTheory.CausalDiscrepancy.Shrinking.centered :
{n : ℕ} → (Fin n → Bool) → Fin n → ℝ
:=
fun {n} x j => DPTheory.CausalDiscrepancy.Shrinking.signBit (x j) / 2
```

### `DPTheory.CausalDiscrepancy.Shrinking.encode` (`def`, L2941)

```lean
def DPTheory.CausalDiscrepancy.Shrinking.encode :
{n d : ℕ} → (Fin n → Fin d → ℝ) → (Fin n → Bool) → Fin d → ℝ
:=
fun {n d} R x k => ∑ j, R j k * DPTheory.CausalDiscrepancy.Shrinking.centered x j
```

### `DPTheory.CausalDiscrepancy.Shrinking.base` (`def`, L2944)

```lean
def DPTheory.CausalDiscrepancy.Shrinking.base :
{n : ℕ} → DPTheory.CausalDiscrepancy.Mat n → Fin n → ℝ
:=
fun {n} A i => ∑ j, A i j / 2
```

### `DPTheory.CausalDiscrepancy.Shrinking.decode` (`def`, L2946)

```lean
def DPTheory.CausalDiscrepancy.Shrinking.decode :
{n d : ℕ} → DPTheory.CausalDiscrepancy.Mat n → (Fin n → Fin d → ℝ) → (Fin d → ℝ) → Fin n → ℝ
:=
fun {n d} A L z i =>
  DPTheory.CausalDiscrepancy.Shrinking.base A i + DPTheory.CausalDiscrepancy.proj (L i) z
```

### `DPTheory.CausalDiscrepancy.Shrinking.truth` (`def`, L2949)

```lean
def DPTheory.CausalDiscrepancy.Shrinking.truth :
{n : ℕ} → DPTheory.CausalDiscrepancy.Mat n → (Fin n → Bool) → Fin n → ℝ
:=
fun {n} A x i => ∑ j, if x j = true then A i j else 0
```

### `DPTheory.CausalDiscrepancy.Shrinking.mechanism` (`def`, L2951)

```lean
def DPTheory.CausalDiscrepancy.Shrinking.mechanism :
{n d : ℕ} →
  DPTheory.CausalDiscrepancy.Mat n →
    (Fin n → Fin d → ℝ) →
      (Fin n → Fin d → ℝ) → NNReal → (Fin n → Bool) → MeasureTheory.Measure (Fin n → ℝ)
:=
fun {n d} A L R v x =>
  MeasureTheory.Measure.map (DPTheory.CausalDiscrepancy.Shrinking.decode A L)
    (DPTheory.Paper08.gaussianVecMech (DPTheory.CausalDiscrepancy.Shrinking.encode R) v x)
```

### `DPTheory.CausalDiscrepancy.Shrinking.same` (`def`, L2988)

```lean
def DPTheory.CausalDiscrepancy.Shrinking.same :
{n : ℕ} → Fin n → (Fin n → Bool) → (Fin n → Bool) → Prop
:=
fun {n} i x y => ∀ j ≤ i, x j = y j
```

### `DPTheory.CausalDiscrepancy.Shrinking.totalLoss` (`def`, L3060)

```lean
def DPTheory.CausalDiscrepancy.Shrinking.totalLoss :
{n : ℕ} →
  DPTheory.CausalDiscrepancy.Mat n →
    ((Fin n → Bool) → MeasureTheory.Measure (Fin n → ℝ)) → (Fin n → Bool) → ℝ
:=
fun {n} A M x =>
  ∑ i, ∫ (y : Fin n → ℝ), (y i - DPTheory.CausalDiscrepancy.Shrinking.truth A x i) ^ 2 ∂M x
```

### `DPTheory.CausalDiscrepancy.Shrinking.WeightedBudget` (`def`, L3141)

```lean
def DPTheory.CausalDiscrepancy.Shrinking.WeightedBudget :
{n : ℕ} →
  DPTheory.CausalDiscrepancy.Mat n → DPTheory.CausalDiscrepancy.Mat n → (Fin n → ℝ) → ℝ → ℝ → Prop
:=
fun {n} A B w s t =>
  (∃ d L R,
      (∀ (i j : Fin n), B i j = ∑ k, L i k * R j k) ∧
        ∑ i, w i * ∑ k, L i k ^ 2 ≤ (s * t) ^ 2 ∧ ∀ (j : Fin n), ∑ k, R j k ^ 2 ≤ 1) ∧
    ∀ (Q : DPTheory.CausalDiscrepancy.Mat n),
      DPTheory.CausalDiscrepancy.Correlation Q →
        ∑ i, w i * ∑ j, ∑ k, (A - B) i j * (A - B) i k * Q j k ≤ t ^ 2
```

### `DPTheory.CausalDiscrepancy.Shrinking.lastCount` (`def`, L3176)

```lean
def DPTheory.CausalDiscrepancy.Shrinking.lastCount :
ℝ → DPTheory.CausalDiscrepancy.Mat 64
:=
fun c i x => if i = Fin.last 63 then c else 0
```

### `DPTheory.CausalDiscrepancy.Shrinking.countL` (`def`, L3177)

```lean
def DPTheory.CausalDiscrepancy.Shrinking.countL :
Fin 64 → Fin 1 → ℝ
:=
fun i x => if i = Fin.last 63 then 1 / 2 else 0
```

### `DPTheory.CausalDiscrepancy.Shrinking.countR` (`def`, L3178)

```lean
def DPTheory.CausalDiscrepancy.Shrinking.countR :
Fin 64 → Fin 1 → ℝ
:=
fun x x_1 => 1
```

### `DPTheory.CausalDiscrepancy.Peeling.Move` (`abbrev`, L3721)

```lean
abbrev DPTheory.CausalDiscrepancy.Peeling.Move :
(I : Type) → [Fintype I] → Type
:=
fun I [Fintype I] => I × Fin (Fintype.card I + 1)
```

### `DPTheory.CausalDiscrepancy.Peeling.level` (`def`, L3723)

```lean
def DPTheory.CausalDiscrepancy.Peeling.level :
{I : Type} → [inst : Fintype I] → Fin (Fintype.card I + 1) → ℝ
:=
fun {I} [Fintype I] u => ↑↑u - ↑(Fintype.card I) / 2
```

### `DPTheory.CausalDiscrepancy.Peeling.answer` (`def`, L3725)

```lean
def DPTheory.CausalDiscrepancy.Peeling.answer :
{I : Type} → [Fintype I] → (I → I → ℝ) → (I → Bool) → I → ℝ
:=
fun {I} [Fintype I] H x i =>
  DPTheory.CausalDiscrepancy.proj (H i) fun j => if x j = true then 1 / 2 else -1 / 2
```

### `DPTheory.CausalDiscrepancy.Peeling.residual` (`def`, L3746)

```lean
def DPTheory.CausalDiscrepancy.Peeling.residual :
{I : Type} → (I → ℝ) → (I → ℝ) → I → ℝ
:=
fun {I} z a i => |z i - a i|
```

### `DPTheory.CausalDiscrepancy.Peeling.gain` (`def`, L3748)

```lean
def DPTheory.CausalDiscrepancy.Peeling.gain :
{I : Type} →
  [inst : Fintype I] →
    (I → I → ℝ) → (I → ℝ) → (I → Bool) → DPTheory.CausalDiscrepancy.Peeling.Move I → ℝ
:=
fun {I} [Fintype I] H a x p =>
  DPTheory.CausalDiscrepancy.Peeling.residual (DPTheory.CausalDiscrepancy.Peeling.answer H x) a
      p.1 -
    |DPTheory.CausalDiscrepancy.Peeling.answer H x p.1 -
        DPTheory.CausalDiscrepancy.Peeling.level p.2|
```

### `DPTheory.CausalDiscrepancy.Peeling.revise` (`def`, L3771)

```lean
def DPTheory.CausalDiscrepancy.Peeling.revise :
{I : Type} →
  [inst : Fintype I] → [DecidableEq I] → (I → ℝ) → DPTheory.CausalDiscrepancy.Peeling.Move I → I → ℝ
:=
fun {I} [Fintype I] [DecidableEq I] a p i =>
  if i = p.1 then DPTheory.CausalDiscrepancy.Peeling.level p.2 else a i
```

### `DPTheory.CausalDiscrepancy.Peeling.state` (`def`, L3774)

```lean
def DPTheory.CausalDiscrepancy.Peeling.state :
{I : Type} →
  [inst : Fintype I] →
    [DecidableEq I] → {k : ℕ} → (Fin k → DPTheory.CausalDiscrepancy.Peeling.Move I) → I → ℝ
:=
fun {I} [Fintype I] [DecidableEq I] x x_1 =>
  Nat.brecOn (motive := fun x => (Fin x → DPTheory.CausalDiscrepancy.Peeling.Move I) → I → ℝ) x
    DPTheory.CausalDiscrepancy.Peeling.state._f x_1
```

### `DPTheory.CausalDiscrepancy.Peeling.energy` (`def`, L3778)

```lean
def DPTheory.CausalDiscrepancy.Peeling.energy :
{I : Type} → [Fintype I] → (I → ℝ) → (I → ℝ) → ℝ
:=
fun {I} [Fintype I] z a => ∑ i, DPTheory.CausalDiscrepancy.Peeling.residual z a i ^ 2
```

### `DPTheory.CausalDiscrepancy.Peeling.Safe` (`def`, L3780)

```lean
def DPTheory.CausalDiscrepancy.Peeling.Safe :
{I : Type} → [Fintype I] → (I → ℝ) → (I → ℝ) → ℝ → ℝ → ℕ → Prop
:=
fun {I} [Fintype I] z a r t k =>
  (∀ (i : I), DPTheory.CausalDiscrepancy.Peeling.residual z a i ≤ r + t) ∨
    DPTheory.CausalDiscrepancy.Peeling.energy z a + ↑k * r ^ 2 ≤ ↑(Fintype.card I) ^ 2 / 4
```

### `DPTheory.CausalDiscrepancy.Peeling.draw` (`def`, L3835)

```lean
def DPTheory.CausalDiscrepancy.Peeling.draw :
{I : Type} →
  [inst : Fintype I] →
    [DecidableEq I] →
      [Nonempty I] →
        [inst_3 : MeasurableSpace I] →
          [MeasurableSingletonClass I] →
            (I → I → ℝ) →
              ℝ →
                (k : ℕ) →
                  (I → Bool) →
                    ProbabilityTheory.Kernel (Fin k → DPTheory.CausalDiscrepancy.Peeling.Move I)
                      (DPTheory.CausalDiscrepancy.Peeling.Move I)
:=
fun {I} [Fintype I] [DecidableEq I] [Nonempty I] [MeasurableSpace I] [MeasurableSingletonClass I] H
    η k x =>
  {
    toFun := fun h =>
      (DPTheory.expMechPMF
          (DPTheory.CausalDiscrepancy.Peeling.gain H (DPTheory.CausalDiscrepancy.Peeling.state h)) 2
          η x).toMeasure,
    measurable' := ⋯ }
```

### `DPTheory.CausalDiscrepancy.Peeling.tail` (`def`, L3859)

```lean
def DPTheory.CausalDiscrepancy.Peeling.tail :
(I : Type) → [Fintype I] → ℝ → ℝ → ENNReal
:=
fun I [Fintype I] η t =>
  ENNReal.ofReal
    (↑(Fintype.card (DPTheory.CausalDiscrepancy.Peeling.Move I)) * Real.exp (-(η * t / (2 * 2))))
```

### `DPTheory.CausalDiscrepancy.Peeling.estimates` (`def`, L3906)

```lean
def DPTheory.CausalDiscrepancy.Peeling.estimates :
{I : Type} →
  [inst : Fintype I] →
    [DecidableEq I] →
      (I → I → ℝ) → {k : ℕ} → (Fin k → DPTheory.CausalDiscrepancy.Peeling.Move I) → I → ℝ
:=
fun {I} [Fintype I] [DecidableEq I] H {k} h i =>
  ∑ j, H i j / 2 + DPTheory.CausalDiscrepancy.Peeling.state h i
```

### `DPTheory.CausalDiscrepancy.Peeling.workload` (`def`, L3909)

```lean
def DPTheory.CausalDiscrepancy.Peeling.workload :
{I : Type} → [Fintype I] → (I → I → ℝ) → (I → Bool) → I → ℝ
:=
fun {I} [Fintype I] H x i => ∑ j, if x j = true then H i j else 0
```

### `DPTheory.CausalDiscrepancy.Peeling.peel` (`def`, L3911)

```lean
def DPTheory.CausalDiscrepancy.Peeling.peel :
{I : Type} →
  [Fintype I] →
    [DecidableEq I] →
      [Nonempty I] →
        [inst : MeasurableSpace I] →
          [MeasurableSingletonClass I] →
            (I → I → ℝ) → ℝ → ℕ → (I → Bool) → MeasureTheory.Measure (I → ℝ)
:=
fun {I} [Fintype I] [DecidableEq I] [Nonempty I] [MeasurableSpace I] [MeasurableSingletonClass I] H
    η k x =>
  MeasureTheory.Measure.map (DPTheory.CausalDiscrepancy.Peeling.estimates H)
    (DPTheory.adaptivePi (DPTheory.CausalDiscrepancy.Peeling.draw H η) k x)
```

### `DPTheory.CausalDiscrepancy.Decision.bounded` (`def`, L4053)

```lean
def DPTheory.CausalDiscrepancy.Decision.bounded :
Nat.Partrec.Code → ℕ → Bool
:=
fun c n => (Nat.Partrec.Code.evaln n c 0).isSome
```

### `DPTheory.CausalDiscrepancy.Decision.exactPrivate` (`def`, L4057)

```lean
def DPTheory.CausalDiscrepancy.Decision.exactPrivate :
ℝ → ℝ → Nat.Partrec.Code → Prop
:=
fun ε δ c =>
  DPTheory.ProbApproxDP
    (fun n => MeasureTheory.Measure.dirac (DPTheory.CausalDiscrepancy.Decision.bounded c n))
    (fun x x_1 => True) ε δ
```

### `DPTheory.CausalDiscrepancy.Correlated.act` (`def`, L4163)

```lean
def DPTheory.CausalDiscrepancy.Correlated.act :
{n : ℕ} →
  DPTheory.CausalDiscrepancy.Mat n →
    DPTheory.CausalDiscrepancy.Adaptive.Hist n → DPTheory.CausalDiscrepancy.Adaptive.Hist n
:=
fun {n} A z i => DPTheory.CausalDiscrepancy.proj (A i) z
```

### `DPTheory.CausalDiscrepancy.Correlated.Predictable` (`def`, L4177)

```lean
def DPTheory.CausalDiscrepancy.Correlated.Predictable :
{n : ℕ} →
  {X : Type} →
    (X → DPTheory.CausalDiscrepancy.Adaptive.Hist n → DPTheory.CausalDiscrepancy.Adaptive.Hist n) →
      Prop
:=
fun {n} {X} w =>
  ∀ (x : X) (z z' : DPTheory.CausalDiscrepancy.Adaptive.Hist n) (i : Fin n),
    (∀ j < i, z j = z' j) → w x z i = w x z' i
```

### `DPTheory.CausalDiscrepancy.Correlated.whiten` (`def`, L4180)

```lean
def DPTheory.CausalDiscrepancy.Correlated.whiten :
{n : ℕ} →
  {X : Type} →
    DPTheory.CausalDiscrepancy.Mat n →
      DPTheory.CausalDiscrepancy.Mat n →
        (X →
            DPTheory.CausalDiscrepancy.Adaptive.Hist n →
              DPTheory.CausalDiscrepancy.Adaptive.Hist n) →
          X →
            DPTheory.CausalDiscrepancy.Adaptive.Hist n → DPTheory.CausalDiscrepancy.Adaptive.Hist n
:=
fun {n} {X} L W w x z =>
  DPTheory.CausalDiscrepancy.Correlated.act W (w x (DPTheory.CausalDiscrepancy.Correlated.act L z))
```

### `DPTheory.CausalDiscrepancy.Correlated.pad` (`def`, L4193)

```lean
def DPTheory.CausalDiscrepancy.Correlated.pad :
{n k : ℕ} → DPTheory.CausalDiscrepancy.Adaptive.Hist k → Fin n → ℝ
:=
fun {n k} a i => if h : ↑i < k then a ⟨↑i, h⟩ else 0
```

### `DPTheory.CausalDiscrepancy.Correlated.serial` (`def`, L4195)

```lean
def DPTheory.CausalDiscrepancy.Correlated.serial :
{n : ℕ} →
  {X : Type} →
    (X → DPTheory.CausalDiscrepancy.Adaptive.Hist n → DPTheory.CausalDiscrepancy.Adaptive.Hist n) →
      DPTheory.CausalDiscrepancy.Adaptive.Query X
:=
fun {n} {X} q k x h =>
  if hk : k < n then q x (DPTheory.CausalDiscrepancy.Correlated.pad h) ⟨k, hk⟩ else 0
```

### `DPTheory.CausalDiscrepancy.Correlated.queries` (`def`, L4237)

```lean
def DPTheory.CausalDiscrepancy.Correlated.queries :
{n : ℕ} →
  {X : Type} →
    DPTheory.CausalDiscrepancy.Mat n →
      DPTheory.CausalDiscrepancy.Mat n →
        (X →
            DPTheory.CausalDiscrepancy.Adaptive.Hist n →
              DPTheory.CausalDiscrepancy.Adaptive.Hist n) →
          DPTheory.CausalDiscrepancy.Adaptive.Query X
:=
fun {n} {X} L W w =>
  DPTheory.CausalDiscrepancy.Correlated.serial (DPTheory.CausalDiscrepancy.Correlated.whiten L W w)
```

### `DPTheory.CausalDiscrepancy.Correlated.release` (`def`, L4245)

```lean
def DPTheory.CausalDiscrepancy.Correlated.release :
{n : ℕ} →
  {X : Type} →
    {v : NNReal} →
      DPTheory.CausalDiscrepancy.Mat n →
        DPTheory.CausalDiscrepancy.Mat n →
          {w :
              X →
                DPTheory.CausalDiscrepancy.Adaptive.Hist n →
                  DPTheory.CausalDiscrepancy.Adaptive.Hist n} →
            (∀ (x : X), Measurable (w x)) →
              v ≠ 0 → X → MeasureTheory.Measure (DPTheory.CausalDiscrepancy.Adaptive.Hist n)
:=
fun {n} {X} {v} L W {w} hm hv x =>
  MeasureTheory.Measure.map (DPTheory.CausalDiscrepancy.Correlated.act L)
    (DPTheory.CausalDiscrepancy.Adaptive.transcript
      (DPTheory.CausalDiscrepancy.Correlated.queries L W w) ⋯ hv n x)
```

### `DPTheory.CausalDiscrepancy.MeanGap.test` (`def`, L4360)

```lean
def DPTheory.CausalDiscrepancy.MeanGap.test :
{Y : Type} → (Y → ℝ) → ℝ → Y → ℝ
:=
fun {Y} f a z => min 1 (max 0 (a * f z))
```

### `DPTheory.CausalDiscrepancy.Amplify.groupDelta` (`def`, L4655)

```lean
def DPTheory.CausalDiscrepancy.Amplify.groupDelta :
ℕ → ℝ → ℝ → ℝ
:=
fun k ε δ => (∑ j ∈ Finset.range k, Real.exp (↑j * ε)) * δ
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (20)

### `DPTheory.CausalDiscrepancy.affineBarrier` (`theorem`, L465)

```lean
theorem DPTheory.CausalDiscrepancy.affineBarrier :
∀ {n : ℕ} {s η : ℝ} {I : Type} {K : ℕ} (block : I → Fin K) (anchor : Fin K → I)
  (g : I → Finset (Fin n) → ℝ) (a : I → ℝ) (A : I → Fin n → ℝ) {D : ℝ},
  0 < K →
    0 < s →
      0 ≤ η →
        0 ≤ D →
          (∀ (i : I), DPTheory.CausalDiscrepancy.Sensitive (g i) s) →
            (∀ (i : I), DPTheory.CausalDiscrepancy.Approximates (g i) (a i) (A i) η) →
              (∀ (i : I) (x : Finset (Fin n)), |g i x - g (anchor (block i)) x| ≤ D) →
                DPTheory.CausalDiscrepancy.Factors A
                  ((↑K * s ^ 2 + (32 * η ^ 2 + 8 * s * (2 * D + 4 * η))) * 2)
```

### `DPTheory.CausalDiscrepancy.timeBarrier` (`theorem`, L522)

```lean
theorem DPTheory.CausalDiscrepancy.timeBarrier :
∀ {n : ℕ} {s η : ℝ} {T K L : ℕ},
  0 < T →
    0 < L →
      T ≤ K * L →
        ∀ (g : Fin T → Finset (Fin n) → ℝ) (a : Fin T → ℝ) (A : Fin T → Fin n → ℝ) {v : ℝ},
          0 < s →
            0 ≤ η →
              0 ≤ v →
                (∀ (i : Fin T), DPTheory.CausalDiscrepancy.Sensitive (g i) s) →
                  (∀ (i : Fin T), DPTheory.CausalDiscrepancy.Approximates (g i) (a i) (A i) η) →
                    (∀ (i j : Fin T), ↑i + 1 = ↑j → ∀ (x : Finset (Fin n)), |g j x - g i x| ≤ v) →
                      DPTheory.CausalDiscrepancy.Factors A
                        ((↑K * s ^ 2 + (32 * η ^ 2 + 8 * s * (2 * (↑L * v) + 4 * η))) * 2)
```

### `DPTheory.CausalDiscrepancy.pairPSD` (`theorem`, L628)

```lean
theorem DPTheory.CausalDiscrepancy.pairPSD :
∀ {Y : Type} [inst : MeasurableSpace Y] {μ ν : MeasureTheory.Measure Y} {ε δ β : ℝ}
  [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν],
  0 ≤ δ →
    DPTheory.EpsDeltaClose μ ν ε δ →
      DPTheory.EpsDeltaClose ν μ ε δ →
        ∀ {G H : Set Y},
          MeasurableSet G →
            MeasurableSet H →
              μ.real Gᶜ ≤ β →
                ν.real Hᶜ ≤ β →
                  ∀ (z : Y → ℝ) (a b : ℝ),
                    MeasureTheory.IntegrableOn (fun y => (z y - a) ^ 2) G μ →
                      MeasureTheory.IntegrableOn (fun y => (z y - b) ^ 2) H ν →
                        max (DPTheory.CausalDiscrepancy.overlap ε δ - 2 * β) 0 * (a - b) ^ 2 ≤
                          2 *
                            (DPTheory.CausalDiscrepancy.moment μ G z a +
                              DPTheory.CausalDiscrepancy.moment ν H z b)
```

### `DPTheory.CausalDiscrepancy.commonCovariance` (`theorem`, L663)

```lean
theorem DPTheory.CausalDiscrepancy.commonCovariance :
∀ {X J I : Type} [inst : Fintype I] [inst_1 : Fintype X] {ε δ β : ℝ} {E : X → X → Prop}
  {P : X → MeasureTheory.Measure (I → ℝ)},
  DPTheory.ProbApproxDP P E ε δ →
    (∀ (x y : X), E x y → E y x) →
      ∀ (f : X → I → ℝ) (G : X → Set (I → ℝ)),
        (∀ (x : X), MeasurableSet (G x)) →
          (∀ (x : X), (P x).real (G x)ᶜ ≤ β) →
            ∀ (π : X → ℝ) (p : J → X → X → ℝ) (B : J → I → ℝ),
              (∀ (j : J) (x y : X), 0 ≤ p j x y) →
                (∀ (j : J), ∑ x, ∑ y, p j x y = 1) →
                  (∀ (j : J) (w : X → ℝ), ∑ x, ∑ y, p j x y * (w x + w y) = 2 * ∑ x, π x * w x) →
                    (∀ (j : J) (x y : X), 0 < p j x y → E x y ∧ f x - f y = B j) →
                      ∀ (v : I → ℝ),
                        (∀ (x : X),
                            MeasureTheory.IntegrableOn
                              (fun z =>
                                (DPTheory.CausalDiscrepancy.proj v z -
                                    DPTheory.CausalDiscrepancy.proj v (f x)) ^
                                  2)
                              (G x) (P x)) →
                          ∀ (j : J),
                            max (DPTheory.CausalDiscrepancy.overlap ε δ - 2 * β) 0 *
                                DPTheory.CausalDiscrepancy.proj v (B j) ^ 2 ≤
                              4 * ∑ x, π x * DPTheory.CausalDiscrepancy.quadratic P G f x v
```

### `DPTheory.CausalDiscrepancy.separation1024` (`theorem`, L1043)

```lean
theorem DPTheory.CausalDiscrepancy.separation1024 :
∃ I _inst _dec H,
  Fintype.card I = 1024 ∧
    DPTheory.CausalDiscrepancy.Had H ∧
      DPTheory.CausalDiscrepancy.differences DPTheory.CausalDiscrepancy.cubeEdge
            (DPTheory.CausalDiscrepancy.hard H) =
          DPTheory.CausalDiscrepancy.differences DPTheory.CausalDiscrepancy.headerEdge
            (DPTheory.CausalDiscrepancy.selected H) ∧
        DPTheory.ProbPureDP
            (fun x => MeasureTheory.Measure.dirac (DPTheory.CausalDiscrepancy.mid H x))
            DPTheory.CausalDiscrepancy.headerEdge 0 ∧
          (∀ (x : I × Bool),
              (MeasureTheory.Measure.dirac (DPTheory.CausalDiscrepancy.mid H x)).real
                  (DPTheory.CausalDiscrepancy.goodBox (DPTheory.CausalDiscrepancy.selected H x)
                      (1 / 2))ᶜ =
                0) ∧
            (∀ (P : (I → Bool) → MeasureTheory.Measure (I → ℝ)),
                DPTheory.ProbApproxDP P DPTheory.CausalDiscrepancy.cubeEdge (Real.log 3) 0 →
                  ¬∀ (x : I → Bool),
                      (P x).real
                          (DPTheory.CausalDiscrepancy.goodBox (DPTheory.CausalDiscrepancy.hard H x)
                              10)ᶜ ≤
                        1 / 100) ∧
              (∀ (q : ℝ),
                  DPTheory.CausalDiscrepancy.Factors (DPTheory.CausalDiscrepancy.mask H) q →
                    127 < q) ∧
                ∀ (P : (I → Bool) → MeasureTheory.Measure (I → Bool → ℝ)),
                  DPTheory.ProbApproxDP P DPTheory.CausalDiscrepancy.cubeEdge (Real.log 3) 0 →
                    ¬∀ (x : I → Bool),
                        (P x).real
                            {z |
                                ∀ (i : I) (b : Bool),
                                  |z i b - DPTheory.CausalDiscrepancy.distinct H x i b| ≤ 5}ᶜ ≤
                          1 / 100
```

### `DPTheory.CausalDiscrepancy.exactMinimax` (`theorem`, L1532)

```lean
theorem DPTheory.CausalDiscrepancy.exactMinimax :
∀ {X : Type} [inst : Fintype X] {m : ℕ} (U : Fin m → X → X → Prop) (E : X → X → Prop)
  (f : X → Fin m → ℝ) (ε δ β : ℝ),
  0 ≤ ε →
    0 ≤ δ →
      0 ≤ β →
        DPTheory.CausalDiscrepancy.minimax U E f ε δ β =
            DPTheory.CausalDiscrepancy.reconstructionRadius U E f ε δ β ∧
          DPTheory.CausalDiscrepancy.minimax U E f ε δ β ∈ DPTheory.CausalDiscrepancy.candidates f ∧
            IsLeast {r | 0 ≤ r ∧ DPTheory.CausalDiscrepancy.Feasible U E f ε δ β r}
              (DPTheory.CausalDiscrepancy.minimax U E f ε δ β)
```

### `DPTheory.CausalDiscrepancy.commonMoments` (`theorem`, L1581)

```lean
theorem DPTheory.CausalDiscrepancy.commonMoments :
∀ {I : Type} [inst : Fintype I] [Nonempty I] {ε δ : ℝ} {H : I → I → ℝ},
  DPTheory.CausalDiscrepancy.Had H →
    ∀ {P : I × Bool → MeasureTheory.Measure (I → ℝ)},
      DPTheory.ProbApproxDP P DPTheory.CausalDiscrepancy.headerEdge ε δ →
        (∀ (x : I × Bool) (v : I → ℝ),
            MeasureTheory.Integrable
              (fun z =>
                (DPTheory.CausalDiscrepancy.proj v z -
                    DPTheory.CausalDiscrepancy.proj v (DPTheory.CausalDiscrepancy.oneItem H x)) ^
                  2)
              (P x)) →
          (∀ (x y : I × Bool) (v : I → ℝ),
              DPTheory.CausalDiscrepancy.quadratic P (fun x => Set.univ)
                  (DPTheory.CausalDiscrepancy.oneItem H) x v =
                DPTheory.CausalDiscrepancy.quadratic P (fun x => Set.univ)
                  (DPTheory.CausalDiscrepancy.oneItem H) y v) →
            ∀ (x : I × Bool),
              max (DPTheory.CausalDiscrepancy.overlap ε δ) 0 * (↑(Fintype.card I) - 2) *
                  ↑(Fintype.card I) ≤
                32 * ∫ (z : I → ℝ), ∑ i, (z i - DPTheory.CausalDiscrepancy.oneItem H x i) ^ 2 ∂P x
```

### `DPTheory.CausalDiscrepancy.turnstileLower` (`theorem`, L1829)

```lean
theorem DPTheory.CausalDiscrepancy.turnstileLower :
∀ {I : Type} [inst : Fintype I] [Nonempty I] {H : I → I → ℝ},
  DPTheory.CausalDiscrepancy.Had H →
    ∀ (nz : Bool)
      {P :
        DPTheory.CausalDiscrepancy.Stream I →
          MeasureTheory.Measure (DPTheory.CausalDiscrepancy.Slot I → ℝ)}
      {ε δ β r : ℝ},
      DPTheory.ProbApproxDP P DPTheory.CausalDiscrepancy.eventEdge ε δ →
        (∀ (X : DPTheory.CausalDiscrepancy.Stream I),
            DPTheory.CausalDiscrepancy.Strict X →
              (P X).real
                  (DPTheory.CausalDiscrepancy.goodBox
                      (DPTheory.CausalDiscrepancy.countDistinct nz X) r)ᶜ ≤
                β) →
          max (DPTheory.CausalDiscrepancy.overlap ε δ - 2 * β) 0 * ↑(Fintype.card I) ≤ 16 * r ^ 2
```

### `DPTheory.CausalDiscrepancy.Shrinking.shrinkingPrivacy` (`theorem`, L2970)

```lean
theorem DPTheory.CausalDiscrepancy.Shrinking.shrinkingPrivacy :
∀ {n d : ℕ} {v : NNReal} (A : DPTheory.CausalDiscrepancy.Mat n) (L R : Fin n → Fin d → ℝ),
  (∀ (j : Fin n), ∑ k, R j k ^ 2 ≤ 1) →
    v ≠ 0 →
      ∀ {ε δ : ℝ},
        0 < ε →
          ε ≤ 1 →
            0 < δ →
              δ < 1 / 2 →
                8 * Real.log (1 / δ) / ε ^ 2 ≤ ↑v →
                  DPTheory.ProbZCDP
                      (DPTheory.Paper08.gaussianVecMech
                        (DPTheory.CausalDiscrepancy.Shrinking.encode R) v)
                      DPTheory.CausalDiscrepancy.cubeEdge (1 / (2 * ↑v)) ∧
                    DPTheory.ProbApproxDP (DPTheory.CausalDiscrepancy.Shrinking.mechanism A L R v)
                      DPTheory.CausalDiscrepancy.cubeEdge ε δ
```

### `DPTheory.CausalDiscrepancy.Shrinking.shrinkingUpper` (`theorem`, L3125)

```lean
theorem DPTheory.CausalDiscrepancy.Shrinking.shrinkingUpper :
∀ {n : ℕ} {v : NNReal} {A B : DPTheory.CausalDiscrepancy.Mat n} {t ε δ : ℝ},
  DPTheory.CausalDiscrepancy.Budget A B t →
    v ≠ 0 →
      0 < ε →
        ε ≤ 1 →
          0 < δ →
            δ < 1 / 2 →
              8 * Real.log (1 / δ) / ε ^ 2 ≤ ↑v →
                ∃ d L R,
                  DPTheory.ProbZCDP
                      (DPTheory.Paper08.gaussianVecMech
                        (DPTheory.CausalDiscrepancy.Shrinking.encode R) v)
                      DPTheory.CausalDiscrepancy.cubeEdge (1 / (2 * ↑v)) ∧
                    DPTheory.ProbApproxDP (DPTheory.CausalDiscrepancy.Shrinking.mechanism A L R v)
                        DPTheory.CausalDiscrepancy.cubeEdge ε δ ∧
                      (DPTheory.CausalDiscrepancy.Triangular B →
                          DPTheory.CausalDiscrepancy.Online
                            DPTheory.CausalDiscrepancy.Shrinking.same
                            (DPTheory.CausalDiscrepancy.Shrinking.mechanism A L R v)) ∧
                        ∀ (x : Fin n → Bool),
                          DPTheory.CausalDiscrepancy.Shrinking.totalLoss A
                              (DPTheory.CausalDiscrepancy.Shrinking.mechanism A L R v) x ≤
                            t ^ 2 * ↑v + ↑n * t ^ 2 / 4
```

### `DPTheory.CausalDiscrepancy.Shrinking.weightedUpper` (`theorem`, L3148)

```lean
theorem DPTheory.CausalDiscrepancy.Shrinking.weightedUpper :
∀ {n : ℕ} {v : NNReal} {A B : DPTheory.CausalDiscrepancy.Mat n} {w : Fin n → ℝ} {t ε δ : ℝ},
  DPTheory.CausalDiscrepancy.Shrinking.WeightedBudget A B w ε t →
    v ≠ 0 →
      0 < ε →
        ε ≤ 1 →
          0 < δ →
            δ < 1 / 2 →
              8 * Real.log (1 / δ) / ε ^ 2 ≤ ↑v →
                ∃ d L R,
                  DPTheory.ProbApproxDP (DPTheory.CausalDiscrepancy.Shrinking.mechanism A L R v)
                      DPTheory.CausalDiscrepancy.cubeEdge ε δ ∧
                    (DPTheory.CausalDiscrepancy.Triangular B →
                        DPTheory.CausalDiscrepancy.Online DPTheory.CausalDiscrepancy.Shrinking.same
                          (DPTheory.CausalDiscrepancy.Shrinking.mechanism A L R v)) ∧
                      ∀ (x : Fin n → Bool),
                        ∑ i,
                            w i *
                              ∫ (y : Fin n → ℝ),
                                (y i - DPTheory.CausalDiscrepancy.Shrinking.truth A x i) ^
                                  2 ∂DPTheory.CausalDiscrepancy.Shrinking.mechanism A L R v x ≤
                          (ε * t) ^ 2 * ↑v + t ^ 2 / 4
```

### `DPTheory.CausalDiscrepancy.Peeling.pureDP_to_zcdp_pmf` (`theorem`, L3226)

```lean
theorem DPTheory.CausalDiscrepancy.Peeling.pureDP_to_zcdp_pmf :
∀ {α : Type u_1} {Ω : Type u_2} [Fintype Ω] [inst : MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
  {P : α → PMF Ω} {Adj : α → α → Prop} {ε₀ : ℝ},
  (∀ (x y : α), Adj x y → Adj y x) →
    0 ≤ ε₀ →
      DPTheory.PureDP (fun x => (P x).toMeasure) Adj ε₀ →
        DPTheory.ZCDP (fun x => (P x).toMeasure) Adj (ε₀ ^ 2 / 2)
```

### `DPTheory.CausalDiscrepancy.Peeling.nonlinearPeeling` (`theorem`, L3914)

```lean
theorem DPTheory.CausalDiscrepancy.Peeling.nonlinearPeeling :
∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Nonempty I]
  [inst_3 : MeasurableSpace I] [inst_4 : MeasurableSingletonClass I] {H : I → I → ℝ},
  DPTheory.CausalDiscrepancy.Had H →
    ∀ {η r ε δ : ℝ},
      0 ≤ η →
        0 ≤ r →
          ∀ (t : ℝ) (k : ℕ),
            ↑(Fintype.card I) ^ 2 / 4 < ↑k * r ^ 2 →
              0 < ε →
                ε ≤ 1 →
                  0 < δ →
                    δ < 1 / 2 →
                      ↑k * (η ^ 2 / 2) ≤ ε ^ 2 / (16 * Real.log (1 / δ)) →
                        DPTheory.ProbApproxDP (DPTheory.CausalDiscrepancy.Peeling.peel H η k)
                            DPTheory.CausalDiscrepancy.cubeEdge ε δ ∧
                          ∀ (x : I → Bool),
                            (DPTheory.CausalDiscrepancy.Peeling.peel H η k x)
                                (DPTheory.CausalDiscrepancy.goodBox
                                    (DPTheory.CausalDiscrepancy.Peeling.workload H x) (r + t))ᶜ ≤
                              ↑k * DPTheory.CausalDiscrepancy.Peeling.tail I η t
```

### `DPTheory.CausalDiscrepancy.Correlated.correlatedGaussian` (`theorem`, L4267)

```lean
theorem DPTheory.CausalDiscrepancy.Correlated.correlatedGaussian :
∀ {n : ℕ} {X : Type} {v : NNReal} {L W : DPTheory.CausalDiscrepancy.Mat n},
  DPTheory.CausalDiscrepancy.Triangular L →
    DPTheory.CausalDiscrepancy.Triangular W →
      (∀ (z : DPTheory.CausalDiscrepancy.Adaptive.Hist n),
          DPTheory.CausalDiscrepancy.Correlated.act L
              (DPTheory.CausalDiscrepancy.Correlated.act W z) =
            z) →
        ∀
          {w :
            X →
              DPTheory.CausalDiscrepancy.Adaptive.Hist n →
                DPTheory.CausalDiscrepancy.Adaptive.Hist n},
          DPTheory.CausalDiscrepancy.Correlated.Predictable w →
            ∀ (hm : ∀ (x : X), Measurable (w x)) (hv : v ≠ 0) {E : X → X → Prop},
              (∀ (x y : X),
                  E x y →
                    ∀ (z : DPTheory.CausalDiscrepancy.Adaptive.Hist n),
                      ∑ i,
                          (DPTheory.CausalDiscrepancy.Correlated.act W (w x z) i -
                              DPTheory.CausalDiscrepancy.Correlated.act W (w y z) i) ^
                            2 ≤
                        1) →
                ∀ {ε δ : ℝ},
                  0 ≤ ε →
                    ε ≤ 1 →
                      0 < δ →
                        δ < 1 / 2 →
                          1 ≤ ↑v * δ ^ 2 ∨ 0 < ε ∧ 8 * Real.log (1 / δ) / ε ^ 2 ≤ ↑v →
                            DPTheory.ProbApproxDP
                                (DPTheory.CausalDiscrepancy.Correlated.release L W hm hv) E ε δ ∧
                              ∀ (x : X) (z : DPTheory.CausalDiscrepancy.Adaptive.Hist n),
                                DPTheory.CausalDiscrepancy.Correlated.act L z -
                                    w x (DPTheory.CausalDiscrepancy.Correlated.act L z) =
                                  DPTheory.CausalDiscrepancy.Correlated.act L
                                    (z - DPTheory.CausalDiscrepancy.Correlated.whiten L W w x z)
```

### `DPTheory.CausalDiscrepancy.MeanGap.clipped` (`theorem`, L4367)

```lean
theorem DPTheory.CausalDiscrepancy.MeanGap.clipped :
∀ {Y : Type} [inst : MeasurableSpace Y] {μ ν : MeasureTheory.Measure Y}
  [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν] {ε δ : ℝ},
  0 ≤ ε →
    ε ≤ 1 →
      0 ≤ δ →
        DPTheory.EpsDeltaClose μ ν ε δ →
          ∀ {f : Y → ℝ},
            Measurable f →
              MeasureTheory.Integrable f μ →
                MeasureTheory.Integrable (fun z => f z ^ 2) μ →
                  ∀ (a : ℝ),
                    a * ∫ (z : Y), f z ∂μ ≤
                      Real.exp ε * ∫ (z : Y), DPTheory.CausalDiscrepancy.MeanGap.test f a z ∂ν -
                              Real.exp ε *
                                ∫ (z : Y), DPTheory.CausalDiscrepancy.MeanGap.test f (-a) z ∂μ +
                            a ^ 2 * ∫ (z : Y), f z ^ 2 ∂μ +
                          ε ^ 2 +
                        δ
```

### `DPTheory.CausalDiscrepancy.MeanGap.varianceGap` (`theorem`, L4426)

```lean
theorem DPTheory.CausalDiscrepancy.MeanGap.varianceGap :
∀ {Y : Type} [inst : MeasurableSpace Y] {μ ν : MeasureTheory.Measure Y}
  [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν] {ε δ : ℝ},
  0 ≤ ε →
    ε ≤ 1 →
      0 ≤ δ →
        δ ≤ 1 / 10 →
          DPTheory.EpsDeltaClose μ ν ε δ →
            DPTheory.EpsDeltaClose ν μ ε δ →
              ∀ {f : Y → ℝ},
                Measurable f →
                  MeasureTheory.MemLp f 2 μ →
                    MeasureTheory.MemLp f 2 ν →
                      (∫ (z : Y), f z ∂μ - ∫ (z : Y), f z ∂ν) ^ 2 ≤
                        48 * (ε ^ 2 + δ) *
                          (ProbabilityTheory.variance f μ + ProbabilityTheory.variance f ν)
```

### `DPTheory.CausalDiscrepancy.AffineMean.affineLower` (`theorem`, L4530)

```lean
theorem DPTheory.CausalDiscrepancy.AffineMean.affineLower :
∀ {I : Type} [inst : Fintype I] {H B : I → I → ℝ} {a : I → ℝ} {R : ℝ} [inst_1 : DecidableEq I]
  [Nonempty I],
  DPTheory.CausalDiscrepancy.Had H →
    ∀ {P : (I → Bool) → MeasureTheory.Measure (I → ℝ)} {ε δ : ℝ},
      DPTheory.ProbApproxDP P DPTheory.CausalDiscrepancy.cubeEdge ε δ →
        ε ≤ 1 →
          δ ≤ 1 / 10 →
            (∀ (x : I → Bool) (i : I), MeasureTheory.MemLp (fun z => z i) 2 (P x)) →
              (∀ (x : I → Bool) (i : I),
                  ∫ (z : I → ℝ), z i ∂P x = a i + DPTheory.CausalDiscrepancy.hard B x i) →
                0 ≤ R →
                  (∀ (x : I → Bool) (i : I),
                      ∫ (z : I → ℝ), (z i - DPTheory.CausalDiscrepancy.hard H x i) ^ 2 ∂P x ≤
                        R ^ 2) →
                    ↑(Fintype.card I) ≤ (2 + √(96 * ↑(Fintype.card I) * (ε ^ 2 + δ))) * R
```

### `DPTheory.CausalDiscrepancy.Amplify.repeatedLower` (`theorem`, L4658)

```lean
theorem DPTheory.CausalDiscrepancy.Amplify.repeatedLower :
∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J] [inst_2 : DecidableEq I]
  [inst_3 : DecidableEq J] [Nonempty I] {H : I → I → ℝ},
  DPTheory.CausalDiscrepancy.Had H →
    ∀ (G : J → J → ℝ) (enc : (I → Bool) → J → Bool) (out : I → J) {k : ℕ},
      (∀ (x y : I → Bool),
          DPTheory.CausalDiscrepancy.cubeEdge x y →
            DPTheory.AdjChain DPTheory.CausalDiscrepancy.cubeEdge k (enc x) (enc y)) →
        (∀ (x : I → Bool) (i : I),
            DPTheory.CausalDiscrepancy.hard G (enc x) (out i) =
              ↑k * DPTheory.CausalDiscrepancy.hard H x i) →
          ∀ {P : (J → Bool) → MeasureTheory.Measure (J → ℝ)} {ε δ R : ℝ},
            DPTheory.ProbApproxDP P DPTheory.CausalDiscrepancy.cubeEdge ε δ →
              (∀ (x : J → Bool) (i : J), MeasureTheory.MemLp (fun z => z i) 2 (P x)) →
                (∀ (x : J → Bool) (i : J),
                    ∫ (z : J → ℝ), (z i - DPTheory.CausalDiscrepancy.hard G x i) ^ 2 ∂P x ≤ R ^ 2) →
                  max
                          (DPTheory.CausalDiscrepancy.overlap (↑k * ε)
                            (DPTheory.CausalDiscrepancy.Amplify.groupDelta k ε δ))
                          0 *
                        ↑(Fintype.card I) *
                      ↑k ^ 2 ≤
                    4 * R ^ 2
```

### `DPTheory.CausalDiscrepancy.Amplify.sylvesterRisk` (`theorem`, L4726)

```lean
theorem DPTheory.CausalDiscrepancy.Amplify.sylvesterRisk :
∀ (p q : ℕ),
  ∃ K x x_1 G,
    DPTheory.CausalDiscrepancy.Had G ∧
      Fintype.card K = 2 ^ (p + q) ∧
        ∀ (P : (K → Bool) → MeasureTheory.Measure (K → ℝ)) (ε δ R : ℝ),
          DPTheory.ProbApproxDP P DPTheory.CausalDiscrepancy.cubeEdge ε δ →
            (∀ (x : K → Bool) (i : K), MeasureTheory.MemLp (fun z => z i) 2 (P x)) →
              (∀ (x_2 : K → Bool) (i : K),
                  ∫ (z : K → ℝ), (z i - DPTheory.CausalDiscrepancy.hard G x_2 i) ^ 2 ∂P x_2 ≤
                    R ^ 2) →
                max
                        (DPTheory.CausalDiscrepancy.overlap (2 ^ q * ε)
                          (DPTheory.CausalDiscrepancy.Amplify.groupDelta (2 ^ q) ε δ))
                        0 *
                      ↑(Fintype.card K) *
                    2 ^ q ≤
                  4 * R ^ 2
```

### `DPTheory.CausalDiscrepancy.FiniteRisk.representativeRounding` (`theorem`, L4833)

```lean
theorem DPTheory.CausalDiscrepancy.FiniteRisk.representativeRounding :
∀ {X : Type} [Fintype X] {m : ℕ} [Nonempty X] {U : Fin m → X → X → Prop} {E : X → X → Prop}
  (f : X → Fin m → ℝ) {ε δ : ℝ} {P : X → MeasureTheory.Measure (Fin m → ℝ)},
  DPTheory.ProbApproxDP P E ε δ →
    DPTheory.CausalDiscrepancy.Online U P →
      ∃ g,
        Measurable g ∧
          (DPTheory.CausalDiscrepancy.Online U fun x => MeasureTheory.Measure.map g (P x)) ∧
            DPTheory.ProbApproxDP (fun x => MeasureTheory.Measure.map g (P x)) E ε δ ∧
              (∀ (y : Fin m → ℝ) (i : Fin m), ∃ x, g y i = f x i) ∧
                (∀ (x : X) (y : Fin m → ℝ) (i : Fin m), |g y i - f x i| ≤ 2 * |y i - f x i|) ∧
                  ∀ (x : X),
                    ∫⁻ (y : Fin m → ℝ),
                        ENNReal.ofReal (‖y - f x‖ ^ 2) ∂MeasureTheory.Measure.map g (P x) ≤
                      4 * ∫⁻ (y : Fin m → ℝ), ENNReal.ofReal (‖y - f x‖ ^ 2) ∂P x
```

## 3. Compiled Non-Vacuity Witnesses (12)

### `DPTheory.CausalDiscrepancy.sublinearWitness` (`theorem`, L1108)

```lean
theorem DPTheory.CausalDiscrepancy.sublinearWitness :
DPTheory.CausalDiscrepancy.Online DPTheory.CausalDiscrepancy.countPrefix
    DPTheory.CausalDiscrepancy.noisy ∧
  DPTheory.ProbPureDP DPTheory.CausalDiscrepancy.noisy DPTheory.CausalDiscrepancy.countEdge
      (Real.log 2) ∧
    ∀ (x : DPTheory.CausalDiscrepancy.Count),
      ENNReal.ofReal (1 - 1 / 100) ≤
        (DPTheory.CausalDiscrepancy.noisy x)
          (DPTheory.CausalDiscrepancy.success DPTheory.CausalDiscrepancy.countWork 7 x)
```

### `DPTheory.CausalDiscrepancy.treeWitness` (`theorem`, L1182)

```lean
theorem DPTheory.CausalDiscrepancy.treeWitness :
DPTheory.CausalDiscrepancy.Tree DPTheory.CausalDiscrepancy.countPrefix
  DPTheory.CausalDiscrepancy.countEdge DPTheory.CausalDiscrepancy.countWork (Real.log 2) 0 (1 / 100)
  7
```

### `DPTheory.CausalDiscrepancy.affineWitness` (`theorem`, L1335)

```lean
theorem DPTheory.CausalDiscrepancy.affineWitness :
DPTheory.CausalDiscrepancy.Factors (fun x x_1 => 1) (34 * 16)
```

### `DPTheory.CausalDiscrepancy.overlapWitness` (`theorem`, L1346)

```lean
theorem DPTheory.CausalDiscrepancy.overlapWitness :
DPTheory.CausalDiscrepancy.overlap (Real.log 2) 0 ≤
    (DPTheory.CausalDiscrepancy.noisy 0 ⊓ DPTheory.CausalDiscrepancy.noisy 1).real Set.univ ∧
  DPTheory.CausalDiscrepancy.overlap (Real.log 2) 0 = 2 / 3
```

### `DPTheory.CausalDiscrepancy.turnstileWitness` (`theorem`, L1865)

```lean
theorem DPTheory.CausalDiscrepancy.turnstileWitness :
∃ I _inst,
  ∃ (_ : Nonempty I),
    ∃ H,
      DPTheory.CausalDiscrepancy.Had H ∧
        Fintype.card I = 1024 ∧
          Fintype.card (DPTheory.CausalDiscrepancy.Slot I) = 4195328 ∧
            DPTheory.CausalDiscrepancy.Strict
                (DPTheory.CausalDiscrepancy.schedule H fun x => false) ∧
              ∀ (nz : Bool),
                (∀ (q : ℝ),
                    DPTheory.CausalDiscrepancy.Factors
                        (DPTheory.CausalDiscrepancy.secants nz
                          (DPTheory.CausalDiscrepancy.schedule H fun x => false))
                        q →
                      127 < q) ∧
                  ∀
                    (P :
                      DPTheory.CausalDiscrepancy.Stream I →
                        MeasureTheory.Measure (DPTheory.CausalDiscrepancy.Slot I → ℝ)),
                    DPTheory.ProbApproxDP P DPTheory.CausalDiscrepancy.eventEdge (Real.log 3) 0 →
                      ¬∀ (X : DPTheory.CausalDiscrepancy.Stream I),
                          DPTheory.CausalDiscrepancy.Strict X →
                            (P X).real
                                (DPTheory.CausalDiscrepancy.goodBox
                                    (DPTheory.CausalDiscrepancy.countDistinct nz X) 5)ᶜ ≤
                              1 / 100
```

### `DPTheory.CausalDiscrepancy.minimumWitness` (`theorem`, L1886)

```lean
theorem DPTheory.CausalDiscrepancy.minimumWitness :
0 ≤
    DPTheory.CausalDiscrepancy.minimax DPTheory.CausalDiscrepancy.countPrefix
      DPTheory.CausalDiscrepancy.countEdge DPTheory.CausalDiscrepancy.countWork (Real.log 2) 0
      (1 / 100) ∧
  DPTheory.CausalDiscrepancy.minimax DPTheory.CausalDiscrepancy.countPrefix
      DPTheory.CausalDiscrepancy.countEdge DPTheory.CausalDiscrepancy.countWork (Real.log 2) 0
      (1 / 100) ≤
    7
```

### `DPTheory.CausalDiscrepancy.dualWitness` (`theorem`, L1899)

```lean
theorem DPTheory.CausalDiscrepancy.dualWitness :
∃ D _inst born A B,
  (∀ (i j : Fin 2), DPTheory.CausalDiscrepancy.prefixMat 2 i j = ∑ d, A i d * B j d) ∧
    (∀ (i : Fin 2), ∑ d, A i d ^ 2 = ‖DPTheory.CausalDiscrepancy.leftTwo i‖ ^ 2) ∧
      (∀ (j : Fin 2), ∑ d, B j d ^ 2 ≤ ‖DPTheory.CausalDiscrepancy.rightTwo j‖ ^ 2) ∧
        (∀ (i : Fin 2) (d : D), i < born d → A i d = 0) ∧
          ∀ (j : Fin 2) (d : D), born d < j → B j d = 0
```

### `DPTheory.CausalDiscrepancy.covarianceWitness` (`theorem`, L1918)

```lean
theorem DPTheory.CausalDiscrepancy.covarianceWitness :
2 / 3 - 2 * (1 / 100) ≤
  4 *
    ∑ x,
      1 / 2 *
        DPTheory.CausalDiscrepancy.quadratic DPTheory.CausalDiscrepancy.smallLaw
          DPTheory.CausalDiscrepancy.smallGood DPTheory.CausalDiscrepancy.smallTruth x ![0, 1]
```

### `DPTheory.CausalDiscrepancy.SecantTree.secantUpperWitness` (`theorem`, L2455)

```lean
theorem DPTheory.CausalDiscrepancy.SecantTree.secantUpperWitness :
∀ (x : DPTheory.Paper08.TurnstileStream (Fin 65536) 4294967296) (m : DPTheory.Paper08.PresenceMode),
  ∃ q,
    DPTheory.CausalDiscrepancy.Factors
        (DPTheory.CausalDiscrepancy.SecantTree.secantMap m x
          (DPTheory.CausalDiscrepancy.SecantTree.cost x))
        q ∧
      q < 4294967296
```

### `DPTheory.CausalDiscrepancy.Adaptive.adaptiveWitness` (`theorem`, L2886)

```lean
theorem DPTheory.CausalDiscrepancy.Adaptive.adaptiveWitness :
DPTheory.CausalDiscrepancy.Online DPTheory.CausalDiscrepancy.countPrefix
    DPTheory.CausalDiscrepancy.Adaptive.feedbackLaw ∧
  DPTheory.ProbZCDP DPTheory.CausalDiscrepancy.Adaptive.feedbackLaw
      DPTheory.CausalDiscrepancy.countEdge (1 / 256) ∧
    DPTheory.ProbApproxDP DPTheory.CausalDiscrepancy.Adaptive.feedbackLaw
        DPTheory.CausalDiscrepancy.countEdge (1 / 2) (1 / 16) ∧
      ∀ (x : DPTheory.CausalDiscrepancy.Count),
        ∫ (z : Fin 2 → ℝ),
            ((DPTheory.CausalDiscrepancy.Adaptive.splitHist z).2 -
                DPTheory.CausalDiscrepancy.Adaptive.feedback 1 x
                  (DPTheory.CausalDiscrepancy.Adaptive.splitHist z).1) ^
              2 ∂DPTheory.CausalDiscrepancy.Adaptive.feedbackLaw x <
          512 ^ 2
```

### `DPTheory.CausalDiscrepancy.Shrinking.shrinkingWitness` (`theorem`, L3180)

```lean
theorem DPTheory.CausalDiscrepancy.Shrinking.shrinkingWitness :
DPTheory.ProbApproxDP
    (DPTheory.CausalDiscrepancy.Shrinking.mechanism
      (DPTheory.CausalDiscrepancy.Shrinking.lastCount 1) DPTheory.CausalDiscrepancy.Shrinking.countL
      DPTheory.CausalDiscrepancy.Shrinking.countR 128)
    DPTheory.CausalDiscrepancy.cubeEdge (1 / 2) (1 / 16) ∧
  DPTheory.CausalDiscrepancy.Online DPTheory.CausalDiscrepancy.Shrinking.same
      (DPTheory.CausalDiscrepancy.Shrinking.mechanism
        (DPTheory.CausalDiscrepancy.Shrinking.lastCount 1)
        DPTheory.CausalDiscrepancy.Shrinking.countL DPTheory.CausalDiscrepancy.Shrinking.countR
        128) ∧
    ∀ (x : Fin 64 → Bool),
      DPTheory.CausalDiscrepancy.Shrinking.totalLoss
          (DPTheory.CausalDiscrepancy.Shrinking.lastCount 1)
          (DPTheory.CausalDiscrepancy.Shrinking.mechanism
            (DPTheory.CausalDiscrepancy.Shrinking.lastCount 1)
            DPTheory.CausalDiscrepancy.Shrinking.countL DPTheory.CausalDiscrepancy.Shrinking.countR
            128)
          x <
        32 ^ 2
```

### `DPTheory.CausalDiscrepancy.Peeling.peelingWitness` (`theorem`, L4010)

```lean
theorem DPTheory.CausalDiscrepancy.Peeling.peelingWitness :
∃ J x x_1,
  ∃ (x_2 : Nonempty J),
    ∃ x_3,
      ∃ (x_4 : MeasurableSingletonClass J),
        ∃ H,
          Fintype.card J = 1048576 ∧
            DPTheory.CausalDiscrepancy.Had H ∧
              DPTheory.ProbApproxDP (DPTheory.CausalDiscrepancy.Peeling.peel H (1 / 128) 16)
                  DPTheory.CausalDiscrepancy.cubeEdge (1 / 2) (1 / 16) ∧
                327680 < ↑(Fintype.card J) / 2 ∧
                  ∀ (x_5 : J → Bool),
                    (DPTheory.CausalDiscrepancy.Peeling.peel H (1 / 128) 16 x_5)
                        (DPTheory.CausalDiscrepancy.goodBox
                            (DPTheory.CausalDiscrepancy.Peeling.workload H x_5) 327680)ᶜ ≤
                      ENNReal.ofReal (1 / 100)
```

## 4. Negative-Control / Anti-Gaming Theorems (3)

### `DPTheory.CausalDiscrepancy.zeroFails` (`theorem`, L1072)

```lean
theorem DPTheory.CausalDiscrepancy.zeroFails :
¬DPTheory.ProbApproxDP (fun x => 0) (fun x x_1 => True) 1 0
```

### `DPTheory.CausalDiscrepancy.identityFails` (`theorem`, L1078)

```lean
theorem DPTheory.CausalDiscrepancy.identityFails :
∀ (ε δ : ℝ),
  δ < 1 → ¬DPTheory.ProbApproxDP (fun b => MeasureTheory.Measure.dirac b) (fun x x_1 => True) ε δ
```

### `DPTheory.CausalDiscrepancy.futureFails` (`theorem`, L1086)

```lean
theorem DPTheory.CausalDiscrepancy.futureFails :
¬DPTheory.CausalDiscrepancy.Online DPTheory.CausalDiscrepancy.visible fun x =>
    MeasureTheory.Measure.dirac fun x_1 => x 1
```

## 5. Index of Remaining Public Declarations (193)

| Line | Kind | Declaration |
|---:|---|---|
| L120 | `theorem` | `DPTheory.CausalDiscrepancy.rankOne_budget` |
| L136 | `def` | `DPTheory.CausalDiscrepancy.u4` |
| L137 | `def` | `DPTheory.CausalDiscrepancy.v4` |
| L140 | `theorem` | `DPTheory.CausalDiscrepancy.P4_certificate` |
| L157 | `theorem` | `DPTheory.CausalDiscrepancy.P2_certificate` |
| L163 | `def` | `DPTheory.CausalDiscrepancy.total` |
| L165 | `theorem` | `DPTheory.CausalDiscrepancy.dualTest` |
| L192 | `theorem` | `DPTheory.CausalDiscrepancy.onesTest` |
| L214 | `def` | `DPTheory.CausalDiscrepancy.M4` |
| L215 | `def` | `DPTheory.CausalDiscrepancy.M2` |
| L217 | `theorem` | `DPTheory.CausalDiscrepancy.triangularPair` |
| L224 | `theorem` | `DPTheory.CausalDiscrepancy.P4_causal` |
| L243 | `theorem` | `DPTheory.CausalDiscrepancy.P2_causal` |
| L269 | `theorem` | `DPTheory.CausalDiscrepancy.Online.transform` |
| L278 | `theorem` | `DPTheory.CausalDiscrepancy.privateMap` |
| L288 | `theorem` | `DPTheory.CausalDiscrepancy.success_measurable` |
| L303 | `theorem` | `DPTheory.CausalDiscrepancy.label_measurable` |
| L318 | `theorem` | `DPTheory.CausalDiscrepancy.reconstruction` |
| L354 | `def` | `DPTheory.CausalDiscrepancy.clip` |
| L356 | `theorem` | `DPTheory.CausalDiscrepancy.clip_bound` |
| L360 | `theorem` | `DPTheory.CausalDiscrepancy.clip_dist` |
| L368 | `theorem` | `DPTheory.CausalDiscrepancy.subset_norm` |
| L383 | `theorem` | `DPTheory.CausalDiscrepancy.from_empty` |
| L394 | `theorem` | `DPTheory.CausalDiscrepancy.clipped_error` |
| L417 | `theorem` | `DPTheory.CausalDiscrepancy.row_distance` |
| L433 | `theorem` | `DPTheory.CausalDiscrepancy.residual` |
| L503 | `theorem` | `DPTheory.CausalDiscrepancy.temporalDrift` |
| L549 | `theorem` | `DPTheory.CausalDiscrepancy.fourthRoot` |
| L567 | `theorem` | `DPTheory.CausalDiscrepancy.realPrivacy` |
| L575 | `theorem` | `DPTheory.CausalDiscrepancy.overlapMass` |
| L604 | `theorem` | `DPTheory.CausalDiscrepancy.goodMass` |
| L711 | `def` | `DPTheory.CausalDiscrepancy.doubleH` |
| L714 | `theorem` | `DPTheory.CausalDiscrepancy.Had.double` |
| L735 | `theorem` | `DPTheory.CausalDiscrepancy.sylvester` |
| L746 | `theorem` | `DPTheory.CausalDiscrepancy.box_measurable` |
| L753 | `theorem` | `DPTheory.CausalDiscrepancy.hadMoments` |
| L800 | `theorem` | `DPTheory.CausalDiscrepancy.toggle_twice` |
| L808 | `theorem` | `DPTheory.CausalDiscrepancy.hard_diff` |
| L817 | `theorem` | `DPTheory.CausalDiscrepancy.projected_flip` |
| L825 | `theorem` | `DPTheory.CausalDiscrepancy.cubeLower` |
| L881 | `theorem` | `DPTheory.CausalDiscrepancy.selected_diff` |
| L885 | `theorem` | `DPTheory.CausalDiscrepancy.sameDirections` |
| L906 | `theorem` | `DPTheory.CausalDiscrepancy.headerUpper` |
| L928 | `theorem` | `DPTheory.CausalDiscrepancy.checkpointLower` |
| L992 | `theorem` | `DPTheory.CausalDiscrepancy.recover_exact` |
| L1002 | `theorem` | `DPTheory.CausalDiscrepancy.checkpointPrivacy` |
| L1032 | `theorem` | `DPTheory.CausalDiscrepancy.strictGaps` |
| L1105 | `theorem` | `DPTheory.CausalDiscrepancy.logTwo` |
| L1165 | `theorem` | `DPTheory.CausalDiscrepancy.noConstant` |
| L1194 | `theorem` | `DPTheory.CausalDiscrepancy.realMass` |
| L1203 | `theorem` | `DPTheory.CausalDiscrepancy.realizeMass` |
| L1233 | `theorem` | `DPTheory.CausalDiscrepancy.finiteCriterion` |
| L1268 | `theorem` | `DPTheory.CausalDiscrepancy.concreteLP` |
| L1278 | `theorem` | `DPTheory.CausalDiscrepancy.shrink` |
| L1315 | `theorem` | `DPTheory.CausalDiscrepancy.candidateRadius` |
| L1362 | `theorem` | `DPTheory.CausalDiscrepancy.expansion` |
| L1376 | `theorem` | `DPTheory.CausalDiscrepancy.dualCausal` |
| L1434 | `theorem` | `DPTheory.CausalDiscrepancy.ellipsoid` |
| L1476 | `def` | `DPTheory.CausalDiscrepancy.objective` |
| L1479 | `theorem` | `DPTheory.CausalDiscrepancy.causalFeasible` |
| L1496 | `theorem` | `DPTheory.CausalDiscrepancy.programGap` |
| L1503 | `theorem` | `DPTheory.CausalDiscrepancy.P4_strict` |
| L1512 | `theorem` | `DPTheory.CausalDiscrepancy.P2_strict` |
| L1650 | `theorem` | `DPTheory.CausalDiscrepancy.horizon` |
| L1688 | `def` | `DPTheory.CausalDiscrepancy.blockChange` |
| L1692 | `theorem` | `DPTheory.CausalDiscrepancy.balance_eq` |
| L1702 | `theorem` | `DPTheory.CausalDiscrepancy.seen_before` |
| L1708 | `theorem` | `DPTheory.CausalDiscrepancy.strictSchedule` |
| L1732 | `def` | `DPTheory.CausalDiscrepancy.lastItem` |
| L1735 | `theorem` | `DPTheory.CausalDiscrepancy.last_le` |
| L1739 | `def` | `DPTheory.CausalDiscrepancy.readAt` |
| L1741 | `theorem` | `DPTheory.CausalDiscrepancy.checkpointBalance` |
| L1779 | `theorem` | `DPTheory.CausalDiscrepancy.edgeCost` |
| L1788 | `theorem` | `DPTheory.CausalDiscrepancy.singleEdit` |
| L1799 | `theorem` | `DPTheory.CausalDiscrepancy.actualRead` |
| L1807 | `theorem` | `DPTheory.CausalDiscrepancy.secantLower` |
| L1977 | `def` | `DPTheory.CausalDiscrepancy.SecantTree.diff` |
| L1979 | `theorem` | `DPTheory.CausalDiscrepancy.SecantTree.telescope` |
| L1988 | `def` | `DPTheory.CausalDiscrepancy.SecantTree.path` |
| L1990 | `theorem` | `DPTheory.CausalDiscrepancy.SecantTree.pathSq` |
| L1994 | `theorem` | `DPTheory.CausalDiscrepancy.SecantTree.readTree` |
| L1999 | `theorem` | `DPTheory.CausalDiscrepancy.SecantTree.energy` |
| L2018 | `def` | `DPTheory.CausalDiscrepancy.SecantTree.pulse` |
| L2020 | `def` | `DPTheory.CausalDiscrepancy.SecantTree.light` |
| L2024 | `theorem` | `DPTheory.CausalDiscrepancy.SecantTree.lightSupport` |
| L2069 | `abbrev` | `DPTheory.CausalDiscrepancy.SecantTree.Level` |
| L2070 | `abbrev` | `DPTheory.CausalDiscrepancy.SecantTree.Axis` |
| L2072 | `def` | `DPTheory.CausalDiscrepancy.SecantTree.row` |
| L2077 | `def` | `DPTheory.CausalDiscrepancy.SecantTree.atom` |
| L2082 | `theorem` | `DPTheory.CausalDiscrepancy.SecantTree.oneLevel` |
| L2091 | `theorem` | `DPTheory.CausalDiscrepancy.SecantTree.levelBound` |
| L2100 | `theorem` | `DPTheory.CausalDiscrepancy.SecantTree.byLevel` |
| L2109 | `theorem` | `DPTheory.CausalDiscrepancy.SecantTree.rowBound` |
| L2141 | `theorem` | `DPTheory.CausalDiscrepancy.SecantTree.atomBound` |
| L2172 | `theorem` | `DPTheory.CausalDiscrepancy.SecantTree.readAtom` |
| L2201 | `def` | `DPTheory.CausalDiscrepancy.SecantTree.rise` |
| L2208 | `def` | `DPTheory.CausalDiscrepancy.SecantTree.evalRow` |
| L2211 | `theorem` | `DPTheory.CausalDiscrepancy.SecantTree.evalSub` |
| L2215 | `theorem` | `DPTheory.CausalDiscrepancy.SecantTree.readRise` |
| L2232 | `def` | `DPTheory.CausalDiscrepancy.SecantTree.changeVec` |
| L2238 | `theorem` | `DPTheory.CausalDiscrepancy.SecantTree.changeBound` |
| L2255 | `theorem` | `DPTheory.CausalDiscrepancy.SecantTree.readChange` |
| L2285 | `def` | `DPTheory.CausalDiscrepancy.SecantTree.shift` |
| L2287 | `def` | `DPTheory.CausalDiscrepancy.SecantTree.stepVec` |
| L2291 | `def` | `DPTheory.CausalDiscrepancy.SecantTree.hybrid` |
| L2294 | `theorem` | `DPTheory.CausalDiscrepancy.SecantTree.readStep` |
| L2312 | `def` | `DPTheory.CausalDiscrepancy.SecantTree.totalVec` |
| L2315 | `theorem` | `DPTheory.CausalDiscrepancy.SecantTree.totalBound` |
| L2327 | `theorem` | `DPTheory.CausalDiscrepancy.SecantTree.readTotal` |
| L2342 | `theorem` | `DPTheory.CausalDiscrepancy.SecantTree.prefixRows` |
| L2361 | `theorem` | `DPTheory.CausalDiscrepancy.SecantTree.explicitFactors` |
| L2398 | `theorem` | `DPTheory.CausalDiscrepancy.SecantTree.allSecantUpper` |
| L2407 | `theorem` | `DPTheory.CausalDiscrepancy.SecantTree.fourthRootUpper` |
| L2413 | `def` | `DPTheory.CausalDiscrepancy.SecantTree.covariance` |
| L2417 | `theorem` | `DPTheory.CausalDiscrepancy.SecantTree.prefixCovariance` |
| L2424 | `theorem` | `DPTheory.CausalDiscrepancy.SecantTree.secantPSD` |
| L2470 | `theorem` | `DPTheory.CausalDiscrepancy.Adaptive.renyiDiv_le_of_moment` |
| L2493 | `theorem` | `DPTheory.CausalDiscrepancy.Adaptive.measurable_gaussianPDF_comp` |
| L2502 | `theorem` | `DPTheory.CausalDiscrepancy.Adaptive.measurable_gaussianPDF_uncurry` |
| L2508 | `theorem` | `DPTheory.CausalDiscrepancy.Adaptive.measurable_gaussianReal_comp` |
| L2534 | `theorem` | `DPTheory.CausalDiscrepancy.Adaptive.instIsMarkovKernelGaussianReal` |
| L2539 | `theorem` | `DPTheory.CausalDiscrepancy.Adaptive.lintegral_gaussianPDF_ratio_rpow` |
| L2588 | `theorem` | `DPTheory.CausalDiscrepancy.Adaptive.gaussianReal_eq_withDensity_ratio` |
| L2602 | `theorem` | `DPTheory.CausalDiscrepancy.Adaptive.jointDensity` |
| L2637 | `def` | `DPTheory.CausalDiscrepancy.Adaptive.append` |
| L2640 | `theorem` | `DPTheory.CausalDiscrepancy.Adaptive.split_append` |
| L2643 | `theorem` | `DPTheory.CausalDiscrepancy.Adaptive.splitMeas` |
| L2648 | `theorem` | `DPTheory.CausalDiscrepancy.Adaptive.pushDensity` |
| L2665 | `theorem` | `DPTheory.CausalDiscrepancy.Adaptive.probTranscript` |
| L2670 | `def` | `DPTheory.CausalDiscrepancy.Adaptive.spent` |
| L2675 | `theorem` | `DPTheory.CausalDiscrepancy.Adaptive.spentMeas` |
| L2683 | `def` | `DPTheory.CausalDiscrepancy.Adaptive.ef` |
| L2685 | `theorem` | `DPTheory.CausalDiscrepancy.Adaptive.efAdd` |
| L2690 | `theorem` | `DPTheory.CausalDiscrepancy.Adaptive.likelihood` |
| L2740 | `theorem` | `DPTheory.CausalDiscrepancy.Adaptive.adaptiveGaussian` |
| L2782 | `theorem` | `DPTheory.CausalDiscrepancy.Adaptive.adaptiveApprox` |
| L2790 | `theorem` | `DPTheory.CausalDiscrepancy.Adaptive.transcriptEq` |
| L2805 | `theorem` | `DPTheory.CausalDiscrepancy.Adaptive.adaptiveOnline` |
| L2848 | `theorem` | `DPTheory.CausalDiscrepancy.Adaptive.innovationLaw` |
| L2877 | `theorem` | `DPTheory.CausalDiscrepancy.Adaptive.feedbackMeas` |
| L2954 | `theorem` | `DPTheory.CausalDiscrepancy.Shrinking.decMeas` |
| L2958 | `theorem` | `DPTheory.CausalDiscrepancy.Shrinking.sensitive` |
| L2982 | `theorem` | `DPTheory.CausalDiscrepancy.Shrinking.dotEncode` |
| L2990 | `theorem` | `DPTheory.CausalDiscrepancy.Shrinking.translate` |
| L2998 | `theorem` | `DPTheory.CausalDiscrepancy.Shrinking.shrinkingOnline` |
| L3024 | `theorem` | `DPTheory.CausalDiscrepancy.Shrinking.rowMoment` |
| L3063 | `theorem` | `DPTheory.CausalDiscrepancy.Shrinking.exactRowLoss` |
| L3085 | `theorem` | `DPTheory.CausalDiscrepancy.Shrinking.exactLoss` |
| L3094 | `theorem` | `DPTheory.CausalDiscrepancy.Shrinking.signCorrelation` |
| L3109 | `theorem` | `DPTheory.CausalDiscrepancy.Shrinking.biasBound` |
| L3467 | `theorem` | `DPTheory.CausalDiscrepancy.Peeling.renyiDiv_le_iff_moment_le` |
| L3532 | `theorem` | `DPTheory.CausalDiscrepancy.Peeling.renyiDiv_map_measurableEquiv` |
| L3577 | `theorem` | `DPTheory.CausalDiscrepancy.Peeling.zcdp_postprocess_measurableEquiv` |
| L3587 | `theorem` | `DPTheory.CausalDiscrepancy.Peeling.rdp_adaptive_compProd` |
| L3662 | `theorem` | `DPTheory.CausalDiscrepancy.Peeling.zcdp_adaptive_compProd` |
| L3682 | `def` | `DPTheory.CausalDiscrepancy.Peeling.measurableEquivFinSnoc` |
| L3697 | `theorem` | `DPTheory.CausalDiscrepancy.Peeling.zcdp_adaptive_pi` |
| L3728 | `theorem` | `DPTheory.CausalDiscrepancy.Peeling.onGrid` |
| L3753 | `theorem` | `DPTheory.CausalDiscrepancy.Peeling.sensitivity` |
| L3785 | `theorem` | `DPTheory.CausalDiscrepancy.Peeling.start` |
| L3796 | `theorem` | `DPTheory.CausalDiscrepancy.Peeling.descent` |
| L3840 | `theorem` | `DPTheory.CausalDiscrepancy.Peeling.drawMarkov` |
| L3844 | `theorem` | `DPTheory.CausalDiscrepancy.Peeling.peelZCDP` |
| L3856 | `def` | `DPTheory.CausalDiscrepancy.Peeling.failure` |
| L3862 | `theorem` | `DPTheory.CausalDiscrepancy.Peeling.peelTail` |
| L3945 | `theorem` | `DPTheory.CausalDiscrepancy.Peeling.stateRange` |
| L3959 | `theorem` | `DPTheory.CausalDiscrepancy.Peeling.peelingRisk` |
| L4060 | `theorem` | `DPTheory.CausalDiscrepancy.Decision.exactIff` |
| L4082 | `theorem` | `DPTheory.CausalDiscrepancy.Decision.undecidable` |
| L4094 | `theorem` | `DPTheory.CausalDiscrepancy.Calibration.secondMoment` |
| L4117 | `theorem` | `DPTheory.CausalDiscrepancy.Calibration.zeroEpsilon` |
| L4148 | `theorem` | `DPTheory.CausalDiscrepancy.Calibration.adaptiveTV` |
| L4165 | `theorem` | `DPTheory.CausalDiscrepancy.Correlated.measurableAct` |
| L4169 | `theorem` | `DPTheory.CausalDiscrepancy.Correlated.causalAct` |
| L4183 | `theorem` | `DPTheory.CausalDiscrepancy.Correlated.predictableWhiten` |
| L4198 | `theorem` | `DPTheory.CausalDiscrepancy.Correlated.serialMeas` |
| L4213 | `def` | `DPTheory.CausalDiscrepancy.Correlated.takeHist` |
| L4216 | `theorem` | `DPTheory.CausalDiscrepancy.Correlated.displacement` |
| L4239 | `theorem` | `DPTheory.CausalDiscrepancy.Correlated.queriesMeas` |
| L4249 | `theorem` | `DPTheory.CausalDiscrepancy.Correlated.correlatedOnline` |
| L4309 | `theorem` | `DPTheory.CausalDiscrepancy.Controls.feedbackBudgetTight` |
| L4315 | `theorem` | `DPTheory.CausalDiscrepancy.Controls.secantNonzero` |
| L4329 | `theorem` | `DPTheory.CausalDiscrepancy.Controls.noPublicPeeling` |
| L4363 | `theorem` | `DPTheory.CausalDiscrepancy.MeanGap.bounds` |
| L4408 | `theorem` | `DPTheory.CausalDiscrepancy.MeanGap.secondMomentGap` |
| L4469 | `theorem` | `DPTheory.CausalDiscrepancy.AffineMean.mse` |
| L4478 | `theorem` | `DPTheory.CausalDiscrepancy.AffineMean.traceBound` |
| L4509 | `theorem` | `DPTheory.CausalDiscrepancy.AffineMean.biasTrace` |
| L4609 | `theorem` | `DPTheory.CausalDiscrepancy.Amplify.dupChain` |
| L4630 | `theorem` | `DPTheory.CausalDiscrepancy.Amplify.amplify` |
| L4755 | `theorem` | `DPTheory.CausalDiscrepancy.FiniteRisk.budgetIff` |
| L4779 | `theorem` | `DPTheory.CausalDiscrepancy.FiniteRisk.budgetCriterion` |
| L4803 | `theorem` | `DPTheory.CausalDiscrepancy.FiniteRisk.nearest` |
