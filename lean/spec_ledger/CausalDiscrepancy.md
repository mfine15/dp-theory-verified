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
| Headline Transitive Local Defs Included | 134 / 134 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 12 |
| Negative-Control / Anti-Gaming Theorems | 3 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (146)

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

### `DPTheory.CausalDiscrepancy.u4` (`def`, L136)

```lean
def DPTheory.CausalDiscrepancy.u4 :
Fin 4 → ℝ
:=
![0.2, 0.5, 0.6, 0.7]
```

### `DPTheory.CausalDiscrepancy.v4` (`def`, L137)

```lean
def DPTheory.CausalDiscrepancy.v4 :
Fin 4 → ℝ
:=
![1, 1, 1, 0.4]
```

### `DPTheory.CausalDiscrepancy.total` (`def`, L163)

```lean
def DPTheory.CausalDiscrepancy.total :
{n : ℕ} → DPTheory.CausalDiscrepancy.Mat n → ℝ
:=
fun {n} B => ∑ i, ∑ j, B i j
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

### `DPTheory.CausalDiscrepancy.clip` (`def`, L354)

```lean
def DPTheory.CausalDiscrepancy.clip :
ℝ → ℝ → ℝ
:=
fun s a => max (-s) (min s a)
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

### `DPTheory.CausalDiscrepancy.doubleH` (`def`, L711)

```lean
def DPTheory.CausalDiscrepancy.doubleH :
{I : Type} → (I → I → ℝ) → I ⊕ I → I ⊕ I → ℝ
:=
fun {I} H => Sum.elim (fun j => Sum.elim (H j) (H j)) fun j => Sum.elim (H j) (-H j)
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

### `DPTheory.CausalDiscrepancy.objective` (`def`, L1476)

```lean
def DPTheory.CausalDiscrepancy.objective :
{n : ℕ} → DPTheory.CausalDiscrepancy.Mat n → (DPTheory.CausalDiscrepancy.Mat n → Prop) → ℝ
:=
fun {n} A allowed => sInf {t | ∃ B, allowed B ∧ DPTheory.CausalDiscrepancy.Budget A B t}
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

### `DPTheory.CausalDiscrepancy.blockChange` (`def`, L1688)

```lean
def DPTheory.CausalDiscrepancy.blockChange :
{I : Type} →
  [Fintype I] → (I → I → ℝ) → (I → Bool) → DPTheory.CausalDiscrepancy.Slot I → I → I × Bool → ℤ
:=
fun {I} [Fintype I] H x t j p =>
  ∑ k,
    (DPTheory.CausalDiscrepancy.partialUpdate (DPTheory.CausalDiscrepancy.schedule H x) t j
        (Sum.inr (p, true, k)) +
      DPTheory.CausalDiscrepancy.partialUpdate (DPTheory.CausalDiscrepancy.schedule H x) t j
        (Sum.inr (p, false, k)))
```

### `DPTheory.CausalDiscrepancy.lastItem` (`def`, L1732)

```lean
def DPTheory.CausalDiscrepancy.lastItem :
(I : Type) → [Fintype I] → [Nonempty I] → I
:=
fun I [Fintype I] [Nonempty I] => (Fintype.equivFin I).symm (Finset.univ.max' ⋯)
```

### `DPTheory.CausalDiscrepancy.readAt` (`def`, L1739)

```lean
def DPTheory.CausalDiscrepancy.readAt :
{I : Type} → [Fintype I] → [Nonempty I] → I × Bool → DPTheory.CausalDiscrepancy.Slot I
:=
fun {I} [Fintype I] [Nonempty I] p => Sum.inr (p, false, DPTheory.CausalDiscrepancy.lastItem I)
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

### `DPTheory.CausalDiscrepancy.SecantTree.diff` (`def`, L1977)

```lean
def DPTheory.CausalDiscrepancy.SecantTree.diff :
(T : ℕ) → (ℕ → ℝ) → Fin T → ℝ
:=
fun T g i => g (↑i + 1) - g ↑i
```

### `DPTheory.CausalDiscrepancy.SecantTree.path` (`def`, L1988)

```lean
def DPTheory.CausalDiscrepancy.SecantTree.path :
(L : ℕ) → ℕ → DPTheory.Paper08.DyadicNode L → ℝ
:=
fun L t d => if d ∈ DPTheory.Paper08.dyadicPrefixNodes L t then 1 else 0
```

### `DPTheory.CausalDiscrepancy.SecantTree.pulse` (`def`, L2018)

```lean
def DPTheory.CausalDiscrepancy.SecantTree.pulse :
{T : ℕ} → Fin T → ℕ → ℝ
:=
fun {T} s t => if ↑s < t then 1 else 0
```

### `DPTheory.CausalDiscrepancy.SecantTree.light` (`def`, L2020)

```lean
def DPTheory.CausalDiscrepancy.SecantTree.light :
{T : ℕ} →
  {U : Type} → [DecidableEq U] → DPTheory.Paper08.TurnstileStream U T → ℕ → U → ℤ → Fin T → ℕ → ℝ
:=
fun {T} {U} [DecidableEq U] x w u c s t =>
  if DPTheory.Paper08.activity x t u < w ∧ DPTheory.Paper08.mult x t u = c then
    DPTheory.CausalDiscrepancy.SecantTree.pulse s t
  else 0
```

### `DPTheory.CausalDiscrepancy.SecantTree.Level` (`abbrev`, L2069)

```lean
abbrev DPTheory.CausalDiscrepancy.SecantTree.Level :
ℕ → Type
:=
fun T => ↥(Finset.Icc (-↑T) ↑T)
```

### `DPTheory.CausalDiscrepancy.SecantTree.Axis` (`abbrev`, L2070)

```lean
abbrev DPTheory.CausalDiscrepancy.SecantTree.Axis :
Type → ℕ → ℕ → Type
:=
fun U T L =>
  DPTheory.Paper08.DyadicNode L ⊕
    (U × DPTheory.CausalDiscrepancy.SecantTree.Level T) × DPTheory.Paper08.DyadicNode L
```

### `DPTheory.CausalDiscrepancy.SecantTree.row` (`def`, L2072)

```lean
def DPTheory.CausalDiscrepancy.SecantTree.row :
{T : ℕ} →
  {U : Type} →
    [DecidableEq U] →
      DPTheory.Paper08.TurnstileStream U T →
        ℕ → (L : ℕ) → ℝ → Fin T → DPTheory.CausalDiscrepancy.SecantTree.Axis U T L → ℝ
:=
fun {T} {U} [DecidableEq U] x w L b t =>
  Sum.elim (fun d => b * DPTheory.CausalDiscrepancy.SecantTree.path L (↑t + 1) d) fun p =>
    if
        w ≤ DPTheory.Paper08.activity x (↑t + 1) p.1.1 ∧
          DPTheory.Paper08.mult x (↑t + 1) p.1.1 = ↑p.1.2 then
      DPTheory.CausalDiscrepancy.SecantTree.path L (↑t + 1) p.2
    else 0
```

### `DPTheory.CausalDiscrepancy.SecantTree.atom` (`def`, L2077)

```lean
def DPTheory.CausalDiscrepancy.SecantTree.atom :
{T : ℕ} →
  {U : Type} →
    [DecidableEq U] →
      DPTheory.Paper08.TurnstileStream U T →
        ℕ → (L : ℕ) → ℝ → U → ℤ → Fin T → DPTheory.CausalDiscrepancy.SecantTree.Axis U T L → ℝ
:=
fun {T} {U} [DecidableEq U] x w L b u c s =>
  Sum.elim
    (fun d =>
      DPTheory.Paper08.dyadicNodeSum L
          (DPTheory.CausalDiscrepancy.SecantTree.diff T
            (DPTheory.CausalDiscrepancy.SecantTree.light x w u c s))
          d /
        b)
    fun p =>
    if p.1.1 = u ∧ ↑p.1.2 = c then
      DPTheory.Paper08.dyadicNodeSum L
        (DPTheory.CausalDiscrepancy.SecantTree.diff T
          (DPTheory.CausalDiscrepancy.SecantTree.pulse s))
        p.2
    else 0
```

### `DPTheory.CausalDiscrepancy.SecantTree.rise` (`def`, L2201)

```lean
def DPTheory.CausalDiscrepancy.SecantTree.rise :
{T : ℕ} →
  {U : Type} →
    [DecidableEq U] →
      DPTheory.Paper08.TurnstileStream U T →
        ℕ →
          (L : ℕ) →
            ℝ →
              DPTheory.Paper08.PresenceMode →
                Fin T → U → ℤ → EuclideanSpace ℝ (DPTheory.CausalDiscrepancy.SecantTree.Axis U T L)
:=
fun {T} {U} [DecidableEq U] x w L b m s u a =>
  WithLp.toLp 2 (DPTheory.CausalDiscrepancy.SecantTree.atom x w L b u (-a) s) -
    match m with
    | DPTheory.Paper08.PresenceMode.threshold => 0
    | DPTheory.Paper08.PresenceMode.nonzero =>
      WithLp.toLp 2 (DPTheory.CausalDiscrepancy.SecantTree.atom x w L b u (-a - 1) s)
```

### `DPTheory.CausalDiscrepancy.SecantTree.evalRow` (`def`, L2208)

```lean
def DPTheory.CausalDiscrepancy.SecantTree.evalRow :
{D : Type} → [Fintype D] → (D → ℝ) → EuclideanSpace ℝ D → ℝ
:=
fun {D} [Fintype D] p r => ∑ d, p d * r.ofLp d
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

### `DPTheory.CausalDiscrepancy.SecantTree.changeVec` (`def`, L2232)

```lean
def DPTheory.CausalDiscrepancy.SecantTree.changeVec :
{T : ℕ} →
  {U : Type} →
    [DecidableEq U] →
      DPTheory.Paper08.TurnstileStream U T →
        ℕ →
          (L : ℕ) →
            ℝ →
              DPTheory.Paper08.PresenceMode →
                Fin T →
                  (U → ℤ) →
                    DPTheory.Paper08.TurnstileEvent U →
                      EuclideanSpace ℝ (DPTheory.CausalDiscrepancy.SecantTree.Axis U T L)
:=
fun {T} {U} [DecidableEq U] x w L b m s a x_1 =>
  match x_1 with
  | DPTheory.Paper08.TurnstileEvent.noop => 0
  | DPTheory.Paper08.TurnstileEvent.insert u =>
    DPTheory.CausalDiscrepancy.SecantTree.rise x w L b m s u (a u)
  | DPTheory.Paper08.TurnstileEvent.delete u =>
    -DPTheory.CausalDiscrepancy.SecantTree.rise x w L b m s u (a u - 1)
```

### `DPTheory.CausalDiscrepancy.SecantTree.score` (`def`, L2253)

```lean
def DPTheory.CausalDiscrepancy.SecantTree.score :
{U : Type} → [Fintype U] → DPTheory.Paper08.PresenceMode → (U → ℤ) → ℝ
:=
fun {U} [Fintype U] m c => ∑ u, DPTheory.Paper08.presenceInd m (c u)
```

### `DPTheory.CausalDiscrepancy.SecantTree.shift` (`def`, L2285)

```lean
def DPTheory.CausalDiscrepancy.SecantTree.shift :
{T : ℕ} →
  {U : Type} →
    [DecidableEq U] →
      DPTheory.Paper08.TurnstileStream U T → DPTheory.Paper08.TurnstileStream U T → ℕ → U → ℤ
:=
fun {T} {U} [DecidableEq U] x y j u => DPTheory.Paper08.mult y j u - DPTheory.Paper08.mult x j u
```

### `DPTheory.CausalDiscrepancy.SecantTree.stepVec` (`def`, L2287)

```lean
def DPTheory.CausalDiscrepancy.SecantTree.stepVec :
{T : ℕ} →
  {U : Type} →
    [DecidableEq U] →
      DPTheory.Paper08.TurnstileStream U T →
        DPTheory.Paper08.TurnstileStream U T →
          ℕ →
            (L : ℕ) →
              ℝ →
                DPTheory.Paper08.PresenceMode →
                  Fin T → EuclideanSpace ℝ (DPTheory.CausalDiscrepancy.SecantTree.Axis U T L)
:=
fun {T} {U} [DecidableEq U] x y w L b m s =>
  have v :=
    DPTheory.CausalDiscrepancy.SecantTree.changeVec x w L b m s fun u =>
      DPTheory.CausalDiscrepancy.SecantTree.shift x y (↑s) u - DPTheory.Paper08.deltaEvent u (x s);
  v (y s) - v (x s)
```

### `DPTheory.CausalDiscrepancy.SecantTree.hybrid` (`def`, L2291)

```lean
def DPTheory.CausalDiscrepancy.SecantTree.hybrid :
{T : ℕ} →
  {U : Type} →
    [DecidableEq U] →
      [Fintype U] →
        DPTheory.Paper08.TurnstileStream U T →
          DPTheory.Paper08.TurnstileStream U T → DPTheory.Paper08.PresenceMode → Fin T → ℕ → ℝ
:=
fun {T} {U} [DecidableEq U] [Fintype U] x y m t j =>
  DPTheory.CausalDiscrepancy.SecantTree.score m fun u =>
    DPTheory.Paper08.mult x (↑t + 1) u +
      DPTheory.CausalDiscrepancy.SecantTree.shift x y (min j (↑t + 1)) u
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

### `DPTheory.CausalDiscrepancy.SecantTree.totalVec` (`def`, L2312)

```lean
def DPTheory.CausalDiscrepancy.SecantTree.totalVec :
{T : ℕ} →
  {U : Type} →
    [DecidableEq U] →
      DPTheory.Paper08.TurnstileStream U T →
        DPTheory.Paper08.TurnstileStream U T →
          ℕ →
            (L : ℕ) →
              ℝ →
                DPTheory.Paper08.PresenceMode →
                  EuclideanSpace ℝ (DPTheory.CausalDiscrepancy.SecantTree.Axis U T L)
:=
fun {T} {U} [DecidableEq U] x y w L b m =>
  ∑ s, DPTheory.CausalDiscrepancy.SecantTree.stepVec x y w L b m s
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

### `DPTheory.CausalDiscrepancy.SecantTree.covariance` (`def`, L2413)

```lean
def DPTheory.CausalDiscrepancy.SecantTree.covariance :
{T : ℕ} →
  {U : Type} →
    [DecidableEq U] → [Fintype U] → ℕ → ℕ → DPTheory.Paper08.TurnstileStream U T → Fin T → Fin T → ℝ
:=
fun {T} {U} [DecidableEq U] [Fintype U] w L x i j =>
  have A := DPTheory.CausalDiscrepancy.SecantTree.row x w L √(↑w + 1);
  8 * (↑L + 1) * ∑ d, A i d * A j d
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

### `DPTheory.CausalDiscrepancy.Adaptive.append` (`def`, L2637)

```lean
def DPTheory.CausalDiscrepancy.Adaptive.append :
{n : ℕ} →
  DPTheory.CausalDiscrepancy.Adaptive.Hist n × ℝ → DPTheory.CausalDiscrepancy.Adaptive.Hist (n + 1)
:=
fun {n} p => Fin.snoc p.1 p.2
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

### `DPTheory.CausalDiscrepancy.Adaptive.spent` (`def`, L2670)

```lean
def DPTheory.CausalDiscrepancy.Adaptive.spent :
{X : Type} →
  DPTheory.CausalDiscrepancy.Adaptive.Query X →
    X → X → (n : ℕ) → DPTheory.CausalDiscrepancy.Adaptive.Hist n → ℝ
:=
fun {X} q x y x_1 x_2 =>
  Nat.brecOn (motive := fun x => DPTheory.CausalDiscrepancy.Adaptive.Hist x → ℝ) x_1
    (DPTheory.CausalDiscrepancy.Adaptive.spent._f q x y) x_2
```

### `DPTheory.CausalDiscrepancy.Adaptive.ef` (`def`, L2683)

```lean
def DPTheory.CausalDiscrepancy.Adaptive.ef :
ℝ → ENNReal
:=
fun a => ENNReal.ofReal (Real.exp a)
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

### `DPTheory.CausalDiscrepancy.Peeling.failure` (`def`, L3856)

```lean
def DPTheory.CausalDiscrepancy.Peeling.failure :
{I : Type} →
  [inst : Fintype I] →
    [DecidableEq I] →
      (I → I → ℝ) →
        (I → Bool) → ℝ → ℝ → (k : ℕ) → Set (Fin k → DPTheory.CausalDiscrepancy.Peeling.Move I)
:=
fun {I} [Fintype I] [DecidableEq I] H x r t k =>
  {h |
    ¬DPTheory.CausalDiscrepancy.Peeling.Safe (DPTheory.CausalDiscrepancy.Peeling.answer H x)
        (DPTheory.CausalDiscrepancy.Peeling.state h) r t k}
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

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (180)

### `DPTheory.CausalDiscrepancy.rankOne_budget` (`theorem`, L120)

```lean
theorem DPTheory.CausalDiscrepancy.rankOne_budget :
∀ {n : ℕ} (u v : Fin n → ℝ) (q : ℝ),
  ∑ i, u i ^ 2 = q →
    (∀ (i : Fin n), v i ^ 2 ≤ 1) →
      ∑ i,
            ∑ j,
              |DPTheory.CausalDiscrepancy.gram
                  (DPTheory.CausalDiscrepancy.prefixMat n - fun a b => u a * v b) i j| ≤
          ↑n * q →
        DPTheory.CausalDiscrepancy.Budget (DPTheory.CausalDiscrepancy.prefixMat n)
          (fun a b => u a * v b) √q
```

### `DPTheory.CausalDiscrepancy.P4_certificate` (`theorem`, L140)

```lean
theorem DPTheory.CausalDiscrepancy.P4_certificate :
∑ i, DPTheory.CausalDiscrepancy.u4 i ^ 2 = 1.14 ∧
  ∑ i,
        ∑ j,
          |DPTheory.CausalDiscrepancy.gram
              (DPTheory.CausalDiscrepancy.prefixMat 4 - fun a b =>
                DPTheory.CausalDiscrepancy.u4 a * DPTheory.CausalDiscrepancy.v4 b)
              i j| =
      4 * 1.1386 ∧
    1.14 < 25 / (2 + √6) ^ 2 ∧
      DPTheory.CausalDiscrepancy.Budget (DPTheory.CausalDiscrepancy.prefixMat 4)
        (fun a b => DPTheory.CausalDiscrepancy.u4 a * DPTheory.CausalDiscrepancy.v4 b) √1.14
```

### `DPTheory.CausalDiscrepancy.P2_certificate` (`theorem`, L157)

```lean
theorem DPTheory.CausalDiscrepancy.P2_certificate :
DPTheory.CausalDiscrepancy.Budget (DPTheory.CausalDiscrepancy.prefixMat 2) (fun x x_1 => 1 / 2)
  √(1 / 2)
```

### `DPTheory.CausalDiscrepancy.dualTest` (`theorem`, L165)

```lean
theorem DPTheory.CausalDiscrepancy.dualTest :
∀ {n : ℕ} {A B : DPTheory.CausalDiscrepancy.Mat n} {t d : ℝ},
  DPTheory.CausalDiscrepancy.Budget A B t →
    ∀ (M : DPTheory.CausalDiscrepancy.Mat n),
      0 ≤ d →
        (∀ (v : Fin n → ℝ), ∑ i, (∑ j, M i j * v j) ^ 2 ≤ d * ∑ j, v j ^ 2) →
          ∑ i, ∑ j, M i j * B i j = DPTheory.CausalDiscrepancy.total B →
            DPTheory.CausalDiscrepancy.total B ^ 2 ≤ t ^ 2 * (d * ↑n)
```

### `DPTheory.CausalDiscrepancy.onesTest` (`theorem`, L192)

```lean
theorem DPTheory.CausalDiscrepancy.onesTest :
∀ {n : ℕ} {A B : DPTheory.CausalDiscrepancy.Mat n} {t : ℝ},
  DPTheory.CausalDiscrepancy.Budget A B t →
    (DPTheory.CausalDiscrepancy.total A - DPTheory.CausalDiscrepancy.total B) ^ 2 ≤ (↑n * t) ^ 2
```

### `DPTheory.CausalDiscrepancy.triangularPair` (`theorem`, L217)

```lean
theorem DPTheory.CausalDiscrepancy.triangularPair :
∀ {n : ℕ} {B : DPTheory.CausalDiscrepancy.Mat n},
  DPTheory.CausalDiscrepancy.Triangular B →
    ∀ (M : DPTheory.CausalDiscrepancy.Mat n),
      (∀ (i j : Fin n), j ≤ i → M i j = 1) →
        ∑ i, ∑ j, M i j * B i j = DPTheory.CausalDiscrepancy.total B
```

### `DPTheory.CausalDiscrepancy.P4_causal` (`theorem`, L224)

```lean
theorem DPTheory.CausalDiscrepancy.P4_causal :
∀ {B : DPTheory.CausalDiscrepancy.Mat 4} {t : ℝ},
  DPTheory.CausalDiscrepancy.Triangular B →
    DPTheory.CausalDiscrepancy.Budget (DPTheory.CausalDiscrepancy.prefixMat 4) B t →
      5 / (2 + √6) ≤ t
```

### `DPTheory.CausalDiscrepancy.P2_causal` (`theorem`, L243)

```lean
theorem DPTheory.CausalDiscrepancy.P2_causal :
∀ {B : DPTheory.CausalDiscrepancy.Mat 2} {t : ℝ},
  DPTheory.CausalDiscrepancy.Triangular B →
    DPTheory.CausalDiscrepancy.Budget (DPTheory.CausalDiscrepancy.prefixMat 2) B t → 3 / 4 ≤ t
```

### `DPTheory.CausalDiscrepancy.Online.transform` (`theorem`, L269)

```lean
theorem DPTheory.CausalDiscrepancy.Online.transform :
∀ {X Y Z : Type} {m : ℕ} [inst : MeasurableSpace Y] [inst_1 : MeasurableSpace Z]
  {U : Fin m → X → X → Prop} {P : X → MeasureTheory.Measure (Fin m → Y)},
  DPTheory.CausalDiscrepancy.Online U P →
    ∀ (g : Fin m → Y → Z),
      (∀ (i : Fin m), Measurable (g i)) →
        DPTheory.CausalDiscrepancy.Online U fun x =>
          MeasureTheory.Measure.map (fun a i => g i (a i)) (P x)
```

### `DPTheory.CausalDiscrepancy.privateMap` (`theorem`, L278)

```lean
theorem DPTheory.CausalDiscrepancy.privateMap :
∀ {X Y Z : Type} [inst : MeasurableSpace Y] [inst_1 : MeasurableSpace Z] {E : X → X → Prop}
  {ε δ : ℝ} {P : X → MeasureTheory.Measure Y},
  DPTheory.ProbApproxDP P E ε δ →
    ∀ {g : Y → Z},
      Measurable g → DPTheory.ProbApproxDP (fun x => MeasureTheory.Measure.map g (P x)) E ε δ
```

### `DPTheory.CausalDiscrepancy.success_measurable` (`theorem`, L288)

```lean
theorem DPTheory.CausalDiscrepancy.success_measurable :
∀ {X : Type} {m : ℕ} (f : X → Fin m → ℝ) (r : ℝ) (x : X),
  MeasurableSet (DPTheory.CausalDiscrepancy.success f r x)
```

### `DPTheory.CausalDiscrepancy.label_measurable` (`theorem`, L303)

```lean
theorem DPTheory.CausalDiscrepancy.label_measurable :
∀ {X : Type} {m : ℕ} (f : X → Fin m → ℝ) (r : ℝ) (i : Fin m),
  Measurable (DPTheory.CausalDiscrepancy.label f r i)
```

### `DPTheory.CausalDiscrepancy.reconstruction` (`theorem`, L318)

```lean
theorem DPTheory.CausalDiscrepancy.reconstruction :
∀ {X : Type} {m : ℕ} {U : Fin m → X → X → Prop} {E : X → X → Prop} {ε δ β r : ℝ} [Fintype X]
  (f : X → Fin m → ℝ),
  DPTheory.CausalDiscrepancy.Feasible U E f ε δ β r ↔ DPTheory.CausalDiscrepancy.Tree U E f ε δ β r
```

### `DPTheory.CausalDiscrepancy.clip_bound` (`theorem`, L356)

```lean
theorem DPTheory.CausalDiscrepancy.clip_bound :
∀ {s : ℝ}, 0 ≤ s → ∀ (a : ℝ), |DPTheory.CausalDiscrepancy.clip s a| ≤ s
```

### `DPTheory.CausalDiscrepancy.clip_dist` (`theorem`, L360)

```lean
theorem DPTheory.CausalDiscrepancy.clip_dist :
∀ (a b s : ℝ), |DPTheory.CausalDiscrepancy.clip s a - DPTheory.CausalDiscrepancy.clip s b| ≤ |a - b|
```

### `DPTheory.CausalDiscrepancy.subset_norm` (`theorem`, L368)

```lean
theorem DPTheory.CausalDiscrepancy.subset_norm :
∀ {n : ℕ} (w : Fin n → ℝ) (b : ℝ), (∀ (x : Finset (Fin n)), |∑ j ∈ x, w j| ≤ b) → ∑ j, |w j| ≤ 2 * b
```

### `DPTheory.CausalDiscrepancy.from_empty` (`theorem`, L383)

```lean
theorem DPTheory.CausalDiscrepancy.from_empty :
∀ {n : ℕ} {s : ℝ} {g : Finset (Fin n) → ℝ},
  DPTheory.CausalDiscrepancy.Sensitive g s → ∀ (x : Finset (Fin n)), |g x - g ∅| ≤ ↑x.card * s
```

### `DPTheory.CausalDiscrepancy.clipped_error` (`theorem`, L394)

```lean
theorem DPTheory.CausalDiscrepancy.clipped_error :
∀ {n : ℕ} {s η : ℝ} {g : Finset (Fin n) → ℝ} {a : ℝ} {A : Fin n → ℝ},
  0 ≤ s →
    DPTheory.CausalDiscrepancy.Sensitive g s →
      DPTheory.CausalDiscrepancy.Approximates g a A η →
        ∑ j, |A j - DPTheory.CausalDiscrepancy.clip s (A j)| ≤ 4 * η
```

### `DPTheory.CausalDiscrepancy.row_distance` (`theorem`, L417)

```lean
theorem DPTheory.CausalDiscrepancy.row_distance :
∀ {n : ℕ} {η : ℝ} {g h : Finset (Fin n) → ℝ} {a b D : ℝ} {A B : Fin n → ℝ},
  DPTheory.CausalDiscrepancy.Approximates g a A η →
    DPTheory.CausalDiscrepancy.Approximates h b B η →
      (∀ (x : Finset (Fin n)), |g x - h x| ≤ D) → ∑ j, |A j - B j| ≤ 2 * (2 * D + 4 * η)
```

### `DPTheory.CausalDiscrepancy.residual` (`theorem`, L433)

```lean
theorem DPTheory.CausalDiscrepancy.residual :
∀ {n : ℕ} {s η : ℝ} {g h : Finset (Fin n) → ℝ} {a b D : ℝ} {A B : Fin n → ℝ},
  0 ≤ s →
    DPTheory.CausalDiscrepancy.Sensitive g s →
      DPTheory.CausalDiscrepancy.Approximates g a A η →
        DPTheory.CausalDiscrepancy.Approximates h b B η →
          (∀ (x : Finset (Fin n)), |g x - h x| ≤ D) →
            ∑ j, (A j - DPTheory.CausalDiscrepancy.clip s (B j)) ^ 2 ≤
              32 * η ^ 2 + 8 * s * (2 * D + 4 * η)
```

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

### `DPTheory.CausalDiscrepancy.temporalDrift` (`theorem`, L503)

```lean
theorem DPTheory.CausalDiscrepancy.temporalDrift :
∀ {T : ℕ} (g : Fin T → ℝ) {v : ℝ},
  (∀ (i j : Fin T), ↑i + 1 = ↑j → |g j - g i| ≤ v) →
    ∀ (i j : Fin T), i ≤ j → |g j - g i| ≤ ↑(↑j - ↑i) * v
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

### `DPTheory.CausalDiscrepancy.fourthRoot` (`theorem`, L549)

```lean
theorem DPTheory.CausalDiscrepancy.fourthRoot :
∀ {n k : ℕ},
  0 < k →
    ∀ (g : Fin (k * k) → Finset (Fin n) → ℝ) (a : Fin (k * k) → ℝ) (A : Fin (k * k) → Fin n → ℝ),
      (∀ (i : Fin (k * k)), DPTheory.CausalDiscrepancy.Sensitive (g i) 1) →
        (∀ (i : Fin (k * k)), DPTheory.CausalDiscrepancy.Approximates (g i) (a i) (A i) 0) →
          (∀ (i j : Fin (k * k)), ↑i + 1 = ↑j → ∀ (x : Finset (Fin n)), |g j x - g i x| ≤ 1) →
            DPTheory.CausalDiscrepancy.Factors A (34 * ↑k)
```

### `DPTheory.CausalDiscrepancy.realPrivacy` (`theorem`, L567)

```lean
theorem DPTheory.CausalDiscrepancy.realPrivacy :
∀ {Y : Type} [inst : MeasurableSpace Y] {μ ν : MeasureTheory.Measure Y} {ε δ : ℝ}
  [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν],
  0 ≤ δ →
    DPTheory.EpsDeltaClose μ ν ε δ →
      ∀ {S : Set Y}, MeasurableSet S → μ.real S ≤ Real.exp ε * ν.real S + δ
```

### `DPTheory.CausalDiscrepancy.overlapMass` (`theorem`, L575)

```lean
theorem DPTheory.CausalDiscrepancy.overlapMass :
∀ {Y : Type} [inst : MeasurableSpace Y] {μ ν : MeasureTheory.Measure Y} {ε δ : ℝ}
  [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν],
  0 ≤ δ →
    DPTheory.EpsDeltaClose μ ν ε δ →
      DPTheory.EpsDeltaClose ν μ ε δ →
        DPTheory.CausalDiscrepancy.overlap ε δ ≤ (μ ⊓ ν).real Set.univ
```

### `DPTheory.CausalDiscrepancy.goodMass` (`theorem`, L604)

```lean
theorem DPTheory.CausalDiscrepancy.goodMass :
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
                  max (DPTheory.CausalDiscrepancy.overlap ε δ - 2 * β) 0 ≤ (μ ⊓ ν).real (G ∩ H)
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

### `DPTheory.CausalDiscrepancy.Had.double` (`theorem`, L714)

```lean
theorem DPTheory.CausalDiscrepancy.Had.double :
∀ {I : Type} [inst : Fintype I] {H : I → I → ℝ},
  DPTheory.CausalDiscrepancy.Had H →
    DPTheory.CausalDiscrepancy.Had (DPTheory.CausalDiscrepancy.doubleH H)
```

### `DPTheory.CausalDiscrepancy.sylvester` (`theorem`, L735)

```lean
theorem DPTheory.CausalDiscrepancy.sylvester :
∀ (q : ℕ), ∃ I _inst H, Fintype.card I = 2 ^ q ∧ DPTheory.CausalDiscrepancy.Had H
```

### `DPTheory.CausalDiscrepancy.box_measurable` (`theorem`, L746)

```lean
theorem DPTheory.CausalDiscrepancy.box_measurable :
∀ {I : Type} [Fintype I] (a : I → ℝ) (r : ℝ), MeasurableSet (DPTheory.CausalDiscrepancy.goodBox a r)
```

### `DPTheory.CausalDiscrepancy.hadMoments` (`theorem`, L753)

```lean
theorem DPTheory.CausalDiscrepancy.hadMoments :
∀ {I : Type} [inst : Fintype I] {H : I → I → ℝ},
  DPTheory.CausalDiscrepancy.Had H →
    ∀ (μ : MeasureTheory.Measure (I → ℝ)) [MeasureTheory.IsProbabilityMeasure μ] (a : I → ℝ)
      (r : ℝ),
      (∀ (j : I),
          MeasureTheory.IntegrableOn
            (fun z =>
              (DPTheory.CausalDiscrepancy.proj (H j) z - DPTheory.CausalDiscrepancy.proj (H j) a) ^
                2)
            (DPTheory.CausalDiscrepancy.goodBox a r) μ) ∧
        ∑ j,
            DPTheory.CausalDiscrepancy.moment μ (DPTheory.CausalDiscrepancy.goodBox a r)
              (DPTheory.CausalDiscrepancy.proj (H j)) (DPTheory.CausalDiscrepancy.proj (H j) a) ≤
          ↑(Fintype.card I) ^ 2 * r ^ 2
```

### `DPTheory.CausalDiscrepancy.toggle_twice` (`theorem`, L800)

```lean
theorem DPTheory.CausalDiscrepancy.toggle_twice :
∀ {I : Type} [inst : DecidableEq I] (j : I) (x : I → Bool),
  DPTheory.CausalDiscrepancy.toggle j (DPTheory.CausalDiscrepancy.toggle j x) = x
```

### `DPTheory.CausalDiscrepancy.hard_diff` (`theorem`, L808)

```lean
theorem DPTheory.CausalDiscrepancy.hard_diff :
∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] (H : I → I → ℝ) (x : I → Bool) (j i : I),
  DPTheory.CausalDiscrepancy.hard H x i -
      DPTheory.CausalDiscrepancy.hard H (DPTheory.CausalDiscrepancy.toggle j x) i =
    (if x j = true then 1 else -1) * H j i
```

### `DPTheory.CausalDiscrepancy.projected_flip` (`theorem`, L817)

```lean
theorem DPTheory.CausalDiscrepancy.projected_flip :
∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] {H : I → I → ℝ},
  DPTheory.CausalDiscrepancy.Had H →
    ∀ (x : I → Bool) (j : I),
      (DPTheory.CausalDiscrepancy.proj (H j) (DPTheory.CausalDiscrepancy.hard H x) -
            DPTheory.CausalDiscrepancy.proj (H j)
              (DPTheory.CausalDiscrepancy.hard H (DPTheory.CausalDiscrepancy.toggle j x))) ^
          2 =
        ↑(Fintype.card I) ^ 2
```

### `DPTheory.CausalDiscrepancy.cubeLower` (`theorem`, L825)

```lean
theorem DPTheory.CausalDiscrepancy.cubeLower :
∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] [Nonempty I] {H : I → I → ℝ},
  DPTheory.CausalDiscrepancy.Had H →
    ∀ {P : (I → Bool) → MeasureTheory.Measure (I → ℝ)} {ε δ β r : ℝ},
      DPTheory.ProbApproxDP P DPTheory.CausalDiscrepancy.cubeEdge ε δ →
        (∀ (x : I → Bool),
            (P x).real
                (DPTheory.CausalDiscrepancy.goodBox (DPTheory.CausalDiscrepancy.hard H x) r)ᶜ ≤
              β) →
          max (DPTheory.CausalDiscrepancy.overlap ε δ - 2 * β) 0 * ↑(Fintype.card I) ≤ 4 * r ^ 2
```

### `DPTheory.CausalDiscrepancy.selected_diff` (`theorem`, L881)

```lean
theorem DPTheory.CausalDiscrepancy.selected_diff :
∀ {I : Type} (H : I → I → ℝ) (j : I) (b : Bool) (i : I),
  DPTheory.CausalDiscrepancy.selected H (j, b) i - DPTheory.CausalDiscrepancy.selected H (j, !b) i =
    (if b = true then 1 else -1) * H j i
```

### `DPTheory.CausalDiscrepancy.sameDirections` (`theorem`, L885)

```lean
theorem DPTheory.CausalDiscrepancy.sameDirections :
∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] (H : I → I → ℝ),
  DPTheory.CausalDiscrepancy.differences DPTheory.CausalDiscrepancy.cubeEdge
      (DPTheory.CausalDiscrepancy.hard H) =
    DPTheory.CausalDiscrepancy.differences DPTheory.CausalDiscrepancy.headerEdge
      (DPTheory.CausalDiscrepancy.selected H)
```

### `DPTheory.CausalDiscrepancy.headerUpper` (`theorem`, L906)

```lean
theorem DPTheory.CausalDiscrepancy.headerUpper :
∀ {I : Type} [inst : Fintype I] {H : I → I → ℝ},
  DPTheory.CausalDiscrepancy.Had H →
    DPTheory.ProbPureDP (fun x => MeasureTheory.Measure.dirac (DPTheory.CausalDiscrepancy.mid H x))
        DPTheory.CausalDiscrepancy.headerEdge 0 ∧
      ∀ (x : I × Bool),
        (MeasureTheory.Measure.dirac (DPTheory.CausalDiscrepancy.mid H x)).real
            (DPTheory.CausalDiscrepancy.goodBox (DPTheory.CausalDiscrepancy.selected H x)
                (1 / 2))ᶜ =
          0
```

### `DPTheory.CausalDiscrepancy.checkpointLower` (`theorem`, L928)

```lean
theorem DPTheory.CausalDiscrepancy.checkpointLower :
∀ {I : Type} [inst : Fintype I] [Nonempty I] {H : I → I → ℝ},
  DPTheory.CausalDiscrepancy.Had H →
    ∀ {q : ℝ},
      DPTheory.CausalDiscrepancy.Factors (DPTheory.CausalDiscrepancy.mask H) q →
        ↑(Fintype.card I) - 2 ≤ 8 * q
```

### `DPTheory.CausalDiscrepancy.recover_exact` (`theorem`, L992)

```lean
theorem DPTheory.CausalDiscrepancy.recover_exact :
∀ {I : Type} [inst : Fintype I] {H : I → I → ℝ},
  DPTheory.CausalDiscrepancy.Had H →
    ∀ (x : I → Bool),
      DPTheory.CausalDiscrepancy.recover H (DPTheory.CausalDiscrepancy.distinct H x) =
        DPTheory.CausalDiscrepancy.hard H x
```

### `DPTheory.CausalDiscrepancy.checkpointPrivacy` (`theorem`, L1002)

```lean
theorem DPTheory.CausalDiscrepancy.checkpointPrivacy :
∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] [Nonempty I] {H : I → I → ℝ},
  DPTheory.CausalDiscrepancy.Had H →
    ∀ {P : (I → Bool) → MeasureTheory.Measure (I → Bool → ℝ)} {ε δ β r : ℝ},
      DPTheory.ProbApproxDP P DPTheory.CausalDiscrepancy.cubeEdge ε δ →
        (∀ (x : I → Bool),
            (P x).real
                {z |
                    ∀ (i : I) (b : Bool),
                      |z i b - DPTheory.CausalDiscrepancy.distinct H x i b| ≤ r}ᶜ ≤
              β) →
          max (DPTheory.CausalDiscrepancy.overlap ε δ - 2 * β) 0 * ↑(Fintype.card I) ≤ 16 * r ^ 2
```

### `DPTheory.CausalDiscrepancy.strictGaps` (`theorem`, L1032)

```lean
theorem DPTheory.CausalDiscrepancy.strictGaps :
(∃ B,
    DPTheory.CausalDiscrepancy.Budget (DPTheory.CausalDiscrepancy.prefixMat 4) B √1.14 ∧
      ¬DPTheory.CausalDiscrepancy.Triangular B) ∧
  ∃ B,
    DPTheory.CausalDiscrepancy.Budget (DPTheory.CausalDiscrepancy.prefixMat 2) B √(1 / 2) ∧
      ¬DPTheory.CausalDiscrepancy.Triangular B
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

### `DPTheory.CausalDiscrepancy.logTwo` (`theorem`, L1105)

```lean
theorem DPTheory.CausalDiscrepancy.logTwo :
0 < Real.log 2
```

### `DPTheory.CausalDiscrepancy.noConstant` (`theorem`, L1165)

```lean
theorem DPTheory.CausalDiscrepancy.noConstant :
∀ (μ : MeasureTheory.Measure (Fin 2 → ℝ)) [MeasureTheory.IsProbabilityMeasure μ],
  ¬∀ (x : DPTheory.CausalDiscrepancy.Count),
      ENNReal.ofReal (1 - 1 / 100) ≤
        μ (DPTheory.CausalDiscrepancy.success DPTheory.CausalDiscrepancy.countWork 7 x)
```

### `DPTheory.CausalDiscrepancy.realMass` (`theorem`, L1194)

```lean
theorem DPTheory.CausalDiscrepancy.realMass :
∀ {Y : Type} [inst : Fintype Y] [inst_1 : MeasurableSpace Y] [MeasurableSingletonClass Y]
  (μ : MeasureTheory.Measure Y) [MeasureTheory.IsProbabilityMeasure μ] (S : Set Y),
  DPTheory.CausalDiscrepancy.mass (fun y => μ.real {y}) S = μ.real S
```

### `DPTheory.CausalDiscrepancy.realizeMass` (`theorem`, L1203)

```lean
theorem DPTheory.CausalDiscrepancy.realizeMass :
∀ {Y : Type} [inst : Fintype Y] [inst_1 : MeasurableSpace Y] [MeasurableSingletonClass Y]
  (p : Y → ℝ),
  (∀ (y : Y), 0 ≤ p y) →
    DPTheory.CausalDiscrepancy.mass p Set.univ = 1 →
      ∃ μ,
        MeasureTheory.IsProbabilityMeasure μ ∧
          ∀ (S : Set Y), μ.real S = DPTheory.CausalDiscrepancy.mass p S
```

### `DPTheory.CausalDiscrepancy.finiteCriterion` (`theorem`, L1233)

```lean
theorem DPTheory.CausalDiscrepancy.finiteCriterion :
∀ {X : Type} [inst : Fintype X] {m : ℕ} {U : Fin m → X → X → Prop} {E : X → X → Prop}
  {f : X → Fin m → ℝ} {ε δ β r : ℝ},
  DPTheory.CausalDiscrepancy.Feasible U E f ε δ β r ↔
    DPTheory.CausalDiscrepancy.LeafLP U E f ε δ β r
```

### `DPTheory.CausalDiscrepancy.concreteLP` (`theorem`, L1268)

```lean
theorem DPTheory.CausalDiscrepancy.concreteLP :
DPTheory.CausalDiscrepancy.LeafLP DPTheory.CausalDiscrepancy.countPrefix
  DPTheory.CausalDiscrepancy.countEdge DPTheory.CausalDiscrepancy.countWork (Real.log 2) 0 (1 / 100)
  7
```

### `DPTheory.CausalDiscrepancy.shrink` (`theorem`, L1278)

```lean
theorem DPTheory.CausalDiscrepancy.shrink :
∀ {X : Type} [Fintype X] {m : ℕ} {U : Fin m → X → X → Prop} {E : X → X → Prop} {f : X → Fin m → ℝ}
  {ε δ β r s : ℝ},
  DPTheory.CausalDiscrepancy.Feasible U E f ε δ β r →
    0 ≤ s →
      (∀ (i : Fin m) (x y : X), |f x i - f y i| ≤ 2 * r → |f x i - f y i| ≤ 2 * s) →
        DPTheory.CausalDiscrepancy.Feasible U E f ε δ β s
```

### `DPTheory.CausalDiscrepancy.candidateRadius` (`theorem`, L1315)

```lean
theorem DPTheory.CausalDiscrepancy.candidateRadius :
∀ {X : Type} [inst : Fintype X] {m : ℕ} {U : Fin m → X → X → Prop} {E : X → X → Prop}
  {f : X → Fin m → ℝ} {ε δ β r : ℝ},
  0 ≤ r →
    DPTheory.CausalDiscrepancy.Feasible U E f ε δ β r →
      ∃ s ∈ DPTheory.CausalDiscrepancy.candidates f,
        0 ≤ s ∧ s ≤ r ∧ DPTheory.CausalDiscrepancy.LeafLP U E f ε δ β s
```

### `DPTheory.CausalDiscrepancy.expansion` (`theorem`, L1362)

```lean
theorem DPTheory.CausalDiscrepancy.expansion :
∀ {V : Type} [inst : NormedAddCommGroup V] [inst_1 : InnerProductSpace ℝ V] {D : Type}
  [inst_2 : Fintype D] {e : D → V},
  Orthonormal ℝ e →
    ∀ x ∈ Submodule.span ℝ (Set.range e),
      ∀ (y : V), inner ℝ x y = ∑ d, inner ℝ (e d) x * inner ℝ (e d) y
```

### `DPTheory.CausalDiscrepancy.dualCausal` (`theorem`, L1376)

```lean
theorem DPTheory.CausalDiscrepancy.dualCausal :
∀ {V : Type} [inst : NormedAddCommGroup V] [inst_1 : InnerProductSpace ℝ V] {m : ℕ} {J : Type}
  (L : Fin m → V) (R : J → V) (date : J → Fin m),
  (∀ (i : Fin m) (j : J), i < date j → inner ℝ (L i) (R j) = 0) →
    ∃ D _inst born A B,
      (∀ (i : Fin m) (j : J), inner ℝ (L i) (R j) = ∑ d, A i d * B j d) ∧
        (∀ (i : Fin m), ∑ d, A i d ^ 2 = ‖L i‖ ^ 2) ∧
          (∀ (j : J), ∑ d, B j d ^ 2 ≤ ‖R j‖ ^ 2) ∧
            (∀ (i : Fin m) (d : D), i < born d → A i d = 0) ∧
              ∀ (j : J) (d : D), born d < date j → B j d = 0
```

### `DPTheory.CausalDiscrepancy.ellipsoid` (`theorem`, L1434)

```lean
theorem DPTheory.CausalDiscrepancy.ellipsoid :
∀ {V W : Type} [inst : NormedAddCommGroup V] [inst_1 : InnerProductSpace ℝ V]
  [inst_2 : NormedAddCommGroup W] [inst_3 : InnerProductSpace ℝ W] [inst_4 : FiniteDimensional ℝ V]
  [inst_5 : FiniteDimensional ℝ W] (L : V →L[ℝ] W) (b : W),
  (∀ (v : W), inner ℝ v b ^ 2 ≤ ‖(ContinuousLinearMap.adjoint L) v‖ ^ 2) ↔ ∃ r, ‖r‖ ≤ 1 ∧ L r = b
```

### `DPTheory.CausalDiscrepancy.causalFeasible` (`theorem`, L1479)

```lean
theorem DPTheory.CausalDiscrepancy.causalFeasible :
∀ (n : ℕ),
  ∃ t B,
    DPTheory.CausalDiscrepancy.Triangular B ∧
      DPTheory.CausalDiscrepancy.Budget (DPTheory.CausalDiscrepancy.prefixMat n) B t
```

### `DPTheory.CausalDiscrepancy.programGap` (`theorem`, L1496)

```lean
theorem DPTheory.CausalDiscrepancy.programGap :
∀ {n : ℕ} {a b : ℝ} {B : DPTheory.CausalDiscrepancy.Mat n},
  DPTheory.CausalDiscrepancy.Budget (DPTheory.CausalDiscrepancy.prefixMat n) B a →
    (∀ {C : DPTheory.CausalDiscrepancy.Mat n} {t : ℝ},
        DPTheory.CausalDiscrepancy.Triangular C →
          DPTheory.CausalDiscrepancy.Budget (DPTheory.CausalDiscrepancy.prefixMat n) C t → b ≤ t) →
      a < b →
        (DPTheory.CausalDiscrepancy.objective (DPTheory.CausalDiscrepancy.prefixMat n) fun x =>
            True) <
          DPTheory.CausalDiscrepancy.objective (DPTheory.CausalDiscrepancy.prefixMat n)
            DPTheory.CausalDiscrepancy.Triangular
```

### `DPTheory.CausalDiscrepancy.P4_strict` (`theorem`, L1503)

```lean
theorem DPTheory.CausalDiscrepancy.P4_strict :
(DPTheory.CausalDiscrepancy.objective (DPTheory.CausalDiscrepancy.prefixMat 4) fun x => True) <
  DPTheory.CausalDiscrepancy.objective (DPTheory.CausalDiscrepancy.prefixMat 4)
    DPTheory.CausalDiscrepancy.Triangular
```

### `DPTheory.CausalDiscrepancy.P2_strict` (`theorem`, L1512)

```lean
theorem DPTheory.CausalDiscrepancy.P2_strict :
(DPTheory.CausalDiscrepancy.objective (DPTheory.CausalDiscrepancy.prefixMat 2) fun x => True) <
  DPTheory.CausalDiscrepancy.objective (DPTheory.CausalDiscrepancy.prefixMat 2)
    DPTheory.CausalDiscrepancy.Triangular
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

### `DPTheory.CausalDiscrepancy.horizon` (`theorem`, L1650)

```lean
theorem DPTheory.CausalDiscrepancy.horizon :
∀ (I : Type) [inst : Fintype I],
  Fintype.card (DPTheory.CausalDiscrepancy.Slot I) = Fintype.card I + 4 * Fintype.card I ^ 2
```

### `DPTheory.CausalDiscrepancy.balance_eq` (`theorem`, L1692)

```lean
theorem DPTheory.CausalDiscrepancy.balance_eq :
∀ {I : Type} [inst : Fintype I] (H : I → I → ℝ) (x : I → Bool)
  (t : DPTheory.CausalDiscrepancy.Slot I) (j : I),
  DPTheory.CausalDiscrepancy.balance (DPTheory.CausalDiscrepancy.schedule H x) t j =
    ∑ k,
        DPTheory.CausalDiscrepancy.partialUpdate (DPTheory.CausalDiscrepancy.schedule H x) t j
          (Sum.inl k) +
      ∑ p, DPTheory.CausalDiscrepancy.blockChange H x t j p
```

### `DPTheory.CausalDiscrepancy.seen_before` (`theorem`, L1702)

```lean
theorem DPTheory.CausalDiscrepancy.seen_before :
∀ {I : Type} [inst : Fintype I] (t : DPTheory.CausalDiscrepancy.Slot I) (p : I × Bool) (k : I),
  DPTheory.CausalDiscrepancy.seen t (Sum.inr (p, true, k)) →
    DPTheory.CausalDiscrepancy.seen t (Sum.inr (p, false, k))
```

### `DPTheory.CausalDiscrepancy.strictSchedule` (`theorem`, L1708)

```lean
theorem DPTheory.CausalDiscrepancy.strictSchedule :
∀ {I : Type} [inst : Fintype I] (H : I → I → ℝ) (x : I → Bool),
  DPTheory.CausalDiscrepancy.Strict (DPTheory.CausalDiscrepancy.schedule H x)
```

### `DPTheory.CausalDiscrepancy.last_le` (`theorem`, L1735)

```lean
theorem DPTheory.CausalDiscrepancy.last_le :
∀ {I : Type} [inst : Fintype I] [inst_1 : Nonempty I] (k : I),
  DPTheory.CausalDiscrepancy.itemIndex k ≤
    DPTheory.CausalDiscrepancy.itemIndex (DPTheory.CausalDiscrepancy.lastItem I)
```

### `DPTheory.CausalDiscrepancy.checkpointBalance` (`theorem`, L1741)

```lean
theorem DPTheory.CausalDiscrepancy.checkpointBalance :
∀ {I : Type} [inst : Fintype I] [inst_1 : Nonempty I] (H : I → I → ℝ) (x : I → Bool) (i : I)
  (b : Bool) (j : I),
  DPTheory.CausalDiscrepancy.balance (DPTheory.CausalDiscrepancy.schedule H x)
      (DPTheory.CausalDiscrepancy.readAt (i, b)) j =
    ↑(DPTheory.CausalDiscrepancy.copies H x i b j)
```

### `DPTheory.CausalDiscrepancy.edgeCost` (`theorem`, L1779)

```lean
theorem DPTheory.CausalDiscrepancy.edgeCost :
∀ {I : Type} [inst : Fintype I] {X Y : DPTheory.CausalDiscrepancy.Stream I},
  DPTheory.CausalDiscrepancy.eventEdge X Y → DPTheory.CausalDiscrepancy.edits X Y = 1
```

### `DPTheory.CausalDiscrepancy.singleEdit` (`theorem`, L1788)

```lean
theorem DPTheory.CausalDiscrepancy.singleEdit :
∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] (H : I → I → ℝ) (x : I → Bool) (j : I),
  DPTheory.CausalDiscrepancy.eventEdge (DPTheory.CausalDiscrepancy.schedule H x)
    (DPTheory.CausalDiscrepancy.schedule H (DPTheory.CausalDiscrepancy.toggle j x))
```

### `DPTheory.CausalDiscrepancy.actualRead` (`theorem`, L1799)

```lean
theorem DPTheory.CausalDiscrepancy.actualRead :
∀ {I : Type} [inst : Fintype I] [inst_1 : Nonempty I] (H : I → I → ℝ) (x : I → Bool) (nz : Bool)
  (i : I) (b : Bool),
  DPTheory.CausalDiscrepancy.countDistinct nz (DPTheory.CausalDiscrepancy.schedule H x)
      (DPTheory.CausalDiscrepancy.readAt (i, b)) =
    DPTheory.CausalDiscrepancy.distinct H x i b
```

### `DPTheory.CausalDiscrepancy.secantLower` (`theorem`, L1807)

```lean
theorem DPTheory.CausalDiscrepancy.secantLower :
∀ {I : Type} [inst : Fintype I] [Nonempty I] {H : I → I → ℝ},
  DPTheory.CausalDiscrepancy.Had H →
    ∀ (nz : Bool) {q : ℝ},
      DPTheory.CausalDiscrepancy.Factors
          (DPTheory.CausalDiscrepancy.secants nz
            (DPTheory.CausalDiscrepancy.schedule H fun x => false))
          q →
        ↑(Fintype.card I) - 2 ≤ 8 * q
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

### `DPTheory.CausalDiscrepancy.SecantTree.telescope` (`theorem`, L1979)

```lean
theorem DPTheory.CausalDiscrepancy.SecantTree.telescope :
∀ {T : ℕ} (g : ℕ → ℝ) (k : ℕ),
  (∑ i, if ↑i < k then DPTheory.CausalDiscrepancy.SecantTree.diff T g i else 0) = g (min k T) - g 0
```

### `DPTheory.CausalDiscrepancy.SecantTree.pathSq` (`theorem`, L1990)

```lean
theorem DPTheory.CausalDiscrepancy.SecantTree.pathSq :
∀ (L t : ℕ), ∑ d, DPTheory.CausalDiscrepancy.SecantTree.path L t d ^ 2 ≤ ↑L + 1
```

### `DPTheory.CausalDiscrepancy.SecantTree.readTree` (`theorem`, L1994)

```lean
theorem DPTheory.CausalDiscrepancy.SecantTree.readTree :
∀ {T L : ℕ},
  T ≤ 2 ^ L →
    ∀ (g : ℕ → ℝ),
      g 0 = 0 →
        ∀ (t : Fin T),
          ∑ d,
              DPTheory.CausalDiscrepancy.SecantTree.path L (↑t + 1) d *
                DPTheory.Paper08.dyadicNodeSum L (DPTheory.CausalDiscrepancy.SecantTree.diff T g)
                  d =
            g (↑t + 1)
```

### `DPTheory.CausalDiscrepancy.SecantTree.energy` (`theorem`, L1999)

```lean
theorem DPTheory.CausalDiscrepancy.SecantTree.energy :
∀ {T w L : ℕ} (g : ℕ → ℝ),
  (∀ (t : ℕ), g t = 0 ∨ g t = 1) →
    {i | DPTheory.CausalDiscrepancy.SecantTree.diff T g i ≠ 0}.card ≤ w →
      ∑ d, DPTheory.Paper08.dyadicNodeSum L (DPTheory.CausalDiscrepancy.SecantTree.diff T g) d ^ 2 ≤
        ↑w * (↑L + 1)
```

### `DPTheory.CausalDiscrepancy.SecantTree.lightSupport` (`theorem`, L2024)

```lean
theorem DPTheory.CausalDiscrepancy.SecantTree.lightSupport :
∀ {T w : ℕ} {U : Type} [inst : DecidableEq U] (x : DPTheory.Paper08.TurnstileStream U T) (u : U)
  (c : ℤ) (s : Fin T),
  {i |
        DPTheory.CausalDiscrepancy.SecantTree.diff T
            (DPTheory.CausalDiscrepancy.SecantTree.light x w u c s) i ≠
          0}.card ≤
    w + 1
```

### `DPTheory.CausalDiscrepancy.SecantTree.oneLevel` (`theorem`, L2082)

```lean
theorem DPTheory.CausalDiscrepancy.SecantTree.oneLevel :
∀ {T : ℕ} (c : ℤ) (f : DPTheory.CausalDiscrepancy.SecantTree.Level T → ℝ) (a : ℝ),
  0 ≤ a →
    (∀ (k : DPTheory.CausalDiscrepancy.SecantTree.Level T), f k ≤ a) →
      (∑ k, if ↑k = c then f k else 0) ≤ a
```

### `DPTheory.CausalDiscrepancy.SecantTree.levelBound` (`theorem`, L2091)

```lean
theorem DPTheory.CausalDiscrepancy.SecantTree.levelBound :
∀ {T : ℕ} {U : Type} [inst : DecidableEq U] (x : DPTheory.Paper08.TurnstileStream U T) (t : ℕ)
  (u : U), DPTheory.Paper08.mult x t u ∈ Finset.Icc (-↑T) ↑T
```

### `DPTheory.CausalDiscrepancy.SecantTree.byLevel` (`theorem`, L2100)

```lean
theorem DPTheory.CausalDiscrepancy.SecantTree.byLevel :
∀ {T : ℕ} {U : Type} [inst : DecidableEq U] (x : DPTheory.Paper08.TurnstileStream U T) (t : ℕ)
  (u : U) (f : ℤ → ℝ),
  (∑ k, if DPTheory.Paper08.mult x t u = ↑k then f ↑k else 0) = f (DPTheory.Paper08.mult x t u)
```

### `DPTheory.CausalDiscrepancy.SecantTree.rowBound` (`theorem`, L2109)

```lean
theorem DPTheory.CausalDiscrepancy.SecantTree.rowBound :
∀ {T w L : ℕ} {U : Type} [inst : DecidableEq U] [inst_1 : Fintype U]
  (x : DPTheory.Paper08.TurnstileStream U T) (t : Fin T) {b : ℝ},
  0 < w →
    ↑T ≤ ↑w * b ^ 2 →
      ∑ d, DPTheory.CausalDiscrepancy.SecantTree.row x w L b t d ^ 2 ≤ 2 * b ^ 2 * (↑L + 1)
```

### `DPTheory.CausalDiscrepancy.SecantTree.atomBound` (`theorem`, L2141)

```lean
theorem DPTheory.CausalDiscrepancy.SecantTree.atomBound :
∀ {T w L : ℕ} {U : Type} [inst : DecidableEq U] [inst_1 : Fintype U]
  (x : DPTheory.Paper08.TurnstileStream U T) (u : U) (c : ℤ) (s : Fin T) {b : ℝ},
  0 < b →
    ↑w + 1 ≤ b ^ 2 →
      ∑ d, DPTheory.CausalDiscrepancy.SecantTree.atom x w L b u c s d ^ 2 ≤ 2 * (↑L + 1)
```

### `DPTheory.CausalDiscrepancy.SecantTree.readAtom` (`theorem`, L2172)

```lean
theorem DPTheory.CausalDiscrepancy.SecantTree.readAtom :
∀ {T w L : ℕ} {U : Type} [inst : DecidableEq U] [inst_1 : Fintype U]
  (x : DPTheory.Paper08.TurnstileStream U T) (u : U) (c : ℤ) (s t : Fin T) {b : ℝ},
  0 < b →
    T ≤ 2 ^ L →
      ∑ d,
          DPTheory.CausalDiscrepancy.SecantTree.row x w L b t d *
            DPTheory.CausalDiscrepancy.SecantTree.atom x w L b u c s d =
        if s ≤ t ∧ DPTheory.Paper08.mult x (↑t + 1) u = c then 1 else 0
```

### `DPTheory.CausalDiscrepancy.SecantTree.evalSub` (`theorem`, L2211)

```lean
theorem DPTheory.CausalDiscrepancy.SecantTree.evalSub :
∀ {D : Type} [inst : Fintype D] (p : D → ℝ) (r q : EuclideanSpace ℝ D),
  DPTheory.CausalDiscrepancy.SecantTree.evalRow p (r - q) =
    DPTheory.CausalDiscrepancy.SecantTree.evalRow p r -
      DPTheory.CausalDiscrepancy.SecantTree.evalRow p q
```

### `DPTheory.CausalDiscrepancy.SecantTree.readRise` (`theorem`, L2215)

```lean
theorem DPTheory.CausalDiscrepancy.SecantTree.readRise :
∀ {T w L : ℕ} {U : Type} [inst : DecidableEq U] [inst_1 : Fintype U] {b : ℝ}
  (x : DPTheory.Paper08.TurnstileStream U T) (m : DPTheory.Paper08.PresenceMode) (s t : Fin T)
  (u : U) (a : ℤ),
  0 < b →
    T ≤ 2 ^ L →
      DPTheory.CausalDiscrepancy.SecantTree.evalRow
          (DPTheory.CausalDiscrepancy.SecantTree.row x w L b t)
          (DPTheory.CausalDiscrepancy.SecantTree.rise x w L b m s u a) =
        if s ≤ t then
          DPTheory.Paper08.presenceInd m (DPTheory.Paper08.mult x (↑t + 1) u + a + 1) -
            DPTheory.Paper08.presenceInd m (DPTheory.Paper08.mult x (↑t + 1) u + a)
        else 0
```

### `DPTheory.CausalDiscrepancy.SecantTree.changeBound` (`theorem`, L2238)

```lean
theorem DPTheory.CausalDiscrepancy.SecantTree.changeBound :
∀ {T w L : ℕ} {U : Type} [inst : DecidableEq U] [inst_1 : Fintype U] {b : ℝ}
  (x : DPTheory.Paper08.TurnstileStream U T) (m : DPTheory.Paper08.PresenceMode) (s : Fin T)
  (a : U → ℤ) (e : DPTheory.Paper08.TurnstileEvent U),
  0 < b →
    ↑w + 1 ≤ b ^ 2 →
      ‖DPTheory.CausalDiscrepancy.SecantTree.changeVec x w L b m s a e‖ ≤
        ↑(DPTheory.CausalDiscrepancy.SecantTree.unitCost e) * (2 * √(2 * (↑L + 1)))
```

### `DPTheory.CausalDiscrepancy.SecantTree.readChange` (`theorem`, L2255)

```lean
theorem DPTheory.CausalDiscrepancy.SecantTree.readChange :
∀ {T w L : ℕ} {U : Type} [inst : DecidableEq U] [inst_1 : Fintype U] {b : ℝ}
  (x : DPTheory.Paper08.TurnstileStream U T) (m : DPTheory.Paper08.PresenceMode) (s t : Fin T)
  (a : U → ℤ) (e : DPTheory.Paper08.TurnstileEvent U),
  0 < b →
    T ≤ 2 ^ L →
      DPTheory.CausalDiscrepancy.SecantTree.evalRow
          (DPTheory.CausalDiscrepancy.SecantTree.row x w L b t)
          (DPTheory.CausalDiscrepancy.SecantTree.changeVec x w L b m s a e) =
        if s ≤ t then
          (DPTheory.CausalDiscrepancy.SecantTree.score m fun u =>
              DPTheory.Paper08.mult x (↑t + 1) u + a u + DPTheory.Paper08.deltaEvent u e) -
            DPTheory.CausalDiscrepancy.SecantTree.score m fun u =>
              DPTheory.Paper08.mult x (↑t + 1) u + a u
        else 0
```

### `DPTheory.CausalDiscrepancy.SecantTree.readStep` (`theorem`, L2294)

```lean
theorem DPTheory.CausalDiscrepancy.SecantTree.readStep :
∀ {T w L : ℕ} {U : Type} [inst : DecidableEq U] [inst_1 : Fintype U] {b : ℝ}
  (x y : DPTheory.Paper08.TurnstileStream U T) (m : DPTheory.Paper08.PresenceMode) (s t : Fin T),
  0 < b →
    T ≤ 2 ^ L →
      DPTheory.CausalDiscrepancy.SecantTree.evalRow
          (DPTheory.CausalDiscrepancy.SecantTree.row x w L b t)
          (DPTheory.CausalDiscrepancy.SecantTree.stepVec x y w L b m s) =
        DPTheory.CausalDiscrepancy.SecantTree.hybrid x y m t (↑s + 1) -
          DPTheory.CausalDiscrepancy.SecantTree.hybrid x y m t ↑s
```

### `DPTheory.CausalDiscrepancy.SecantTree.totalBound` (`theorem`, L2315)

```lean
theorem DPTheory.CausalDiscrepancy.SecantTree.totalBound :
∀ {T w L : ℕ} {U : Type} [inst : DecidableEq U] [inst_1 : Fintype U] {b : ℝ}
  (x y : DPTheory.Paper08.TurnstileStream U T) (m : DPTheory.Paper08.PresenceMode),
  0 < b →
    ↑w + 1 ≤ b ^ 2 →
      ‖DPTheory.CausalDiscrepancy.SecantTree.totalVec x y w L b m‖ ≤
        ↑(DPTheory.CausalDiscrepancy.SecantTree.cost x y) * (2 * √(2 * (↑L + 1)))
```

### `DPTheory.CausalDiscrepancy.SecantTree.readTotal` (`theorem`, L2327)

```lean
theorem DPTheory.CausalDiscrepancy.SecantTree.readTotal :
∀ {T w L : ℕ} {U : Type} [inst : DecidableEq U] [inst_1 : Fintype U] {b : ℝ}
  (x y : DPTheory.Paper08.TurnstileStream U T) (m : DPTheory.Paper08.PresenceMode) (t : Fin T),
  0 < b →
    T ≤ 2 ^ L →
      DPTheory.CausalDiscrepancy.SecantTree.evalRow
          (DPTheory.CausalDiscrepancy.SecantTree.row x w L b t)
          (DPTheory.CausalDiscrepancy.SecantTree.totalVec x y w L b m) =
        DPTheory.CausalDiscrepancy.SecantTree.score m (DPTheory.Paper08.mult y (↑t + 1)) -
          DPTheory.CausalDiscrepancy.SecantTree.score m (DPTheory.Paper08.mult x (↑t + 1))
```

### `DPTheory.CausalDiscrepancy.SecantTree.prefixRows` (`theorem`, L2342)

```lean
theorem DPTheory.CausalDiscrepancy.SecantTree.prefixRows :
∀ {T w L : ℕ} {U : Type} [inst : DecidableEq U] {b : ℝ} {x y : DPTheory.Paper08.TurnstileStream U T}
  (t : Fin T),
  (∀ i ≤ t, x i = y i) →
    DPTheory.CausalDiscrepancy.SecantTree.row x w L b t =
      DPTheory.CausalDiscrepancy.SecantTree.row y w L b t
```

### `DPTheory.CausalDiscrepancy.SecantTree.explicitFactors` (`theorem`, L2361)

```lean
theorem DPTheory.CausalDiscrepancy.SecantTree.explicitFactors :
∀ {T w L : ℕ} {U : Type} [inst : DecidableEq U] [inst_1 : Fintype U]
  (x : DPTheory.Paper08.TurnstileStream U T) (m : DPTheory.Paper08.PresenceMode)
  (k : DPTheory.Paper08.TurnstileStream U T → ℕ),
  (∀ (y : DPTheory.Paper08.TurnstileStream U T),
      DPTheory.CausalDiscrepancy.SecantTree.cost x y ≤ k y) →
    0 < w →
      T ≤ w * w →
        T ≤ 2 ^ L →
          ∃ R,
            (∀ (t : Fin T) (y : DPTheory.Paper08.TurnstileStream U T),
                DPTheory.CausalDiscrepancy.SecantTree.secantMap m x k t y =
                  ∑ d, DPTheory.CausalDiscrepancy.SecantTree.row x w L (√(↑w + 1)) t d * R y d) ∧
              (∀ (t : Fin T),
                  ∑ d, DPTheory.CausalDiscrepancy.SecantTree.row x w L (√(↑w + 1)) t d ^ 2 ≤
                    2 * (↑w + 1) * (↑L + 1)) ∧
                ∀ (y : DPTheory.Paper08.TurnstileStream U T), ∑ d, R y d ^ 2 ≤ 8 * (↑L + 1)
```

### `DPTheory.CausalDiscrepancy.SecantTree.allSecantUpper` (`theorem`, L2398)

```lean
theorem DPTheory.CausalDiscrepancy.SecantTree.allSecantUpper :
∀ {T w L : ℕ} {U : Type} [inst : DecidableEq U] [inst_1 : Fintype U]
  (x : DPTheory.Paper08.TurnstileStream U T) (m : DPTheory.Paper08.PresenceMode)
  (k : DPTheory.Paper08.TurnstileStream U T → ℕ),
  (∀ (y : DPTheory.Paper08.TurnstileStream U T),
      DPTheory.CausalDiscrepancy.SecantTree.cost x y ≤ k y) →
    0 < w →
      T ≤ w * w →
        T ≤ 2 ^ L →
          DPTheory.CausalDiscrepancy.Factors (DPTheory.CausalDiscrepancy.SecantTree.secantMap m x k)
            (16 * (↑w + 1) * (↑L + 1) ^ 2)
```

### `DPTheory.CausalDiscrepancy.SecantTree.fourthRootUpper` (`theorem`, L2407)

```lean
theorem DPTheory.CausalDiscrepancy.SecantTree.fourthRootUpper :
∀ {T : ℕ} {U : Type} [inst : DecidableEq U] [inst_1 : Fintype U]
  (x : DPTheory.Paper08.TurnstileStream U T) (m : DPTheory.Paper08.PresenceMode),
  DPTheory.CausalDiscrepancy.Factors
    (DPTheory.CausalDiscrepancy.SecantTree.secantMap m x
      (DPTheory.CausalDiscrepancy.SecantTree.cost x))
    (16 * (↑T.sqrt + 2) * (↑(Nat.clog 2 T) + 1) ^ 2)
```

### `DPTheory.CausalDiscrepancy.SecantTree.prefixCovariance` (`theorem`, L2417)

```lean
theorem DPTheory.CausalDiscrepancy.SecantTree.prefixCovariance :
∀ {T w L : ℕ} {U : Type} [inst : DecidableEq U] [inst_1 : Fintype U]
  {x y : DPTheory.Paper08.TurnstileStream U T} (t : Fin T),
  (∀ i ≤ t, x i = y i) →
    ∀ (i j : Fin T),
      i ≤ t →
        j ≤ t →
          DPTheory.CausalDiscrepancy.SecantTree.covariance w L x i j =
            DPTheory.CausalDiscrepancy.SecantTree.covariance w L y i j
```

### `DPTheory.CausalDiscrepancy.SecantTree.secantPSD` (`theorem`, L2424)

```lean
theorem DPTheory.CausalDiscrepancy.SecantTree.secantPSD :
∀ {T w L : ℕ} {U : Type} [inst : DecidableEq U] [inst_1 : Fintype U]
  (x : DPTheory.Paper08.TurnstileStream U T) (m : DPTheory.Paper08.PresenceMode)
  (k : DPTheory.Paper08.TurnstileStream U T → ℕ),
  (∀ (y : DPTheory.Paper08.TurnstileStream U T),
      DPTheory.CausalDiscrepancy.SecantTree.cost x y ≤ k y) →
    0 < w →
      T ≤ w * w →
        T ≤ 2 ^ L →
          (∀ (i : Fin T),
              DPTheory.CausalDiscrepancy.SecantTree.covariance w L x i i ≤
                16 * (↑w + 1) * (↑L + 1) ^ 2) ∧
            ∀ (y : DPTheory.Paper08.TurnstileStream U T) (v : Fin T → ℝ),
              (∑ i, v i * DPTheory.CausalDiscrepancy.SecantTree.secantMap m x k i y) ^ 2 ≤
                ∑ i, ∑ j, v i * v j * DPTheory.CausalDiscrepancy.SecantTree.covariance w L x i j
```

### `DPTheory.CausalDiscrepancy.Adaptive.renyiDiv_le_of_moment` (`theorem`, L2470)

```lean
theorem DPTheory.CausalDiscrepancy.Adaptive.renyiDiv_le_of_moment :
∀ {β : Type u_1} [inst : MeasurableSpace β] {r : ℝ},
  1 < r →
    ∀ (P Q : MeasureTheory.Measure β) {a : ℝ},
      0 ≤ a →
        P.AbsolutelyContinuous Q →
          ∫⁻ (x : β), P.rnDeriv Q x ^ r ∂Q ≤ ENNReal.ofReal (Real.exp ((r - 1) * a)) →
            DPTheory.renyiDiv r P Q ≤ ENNReal.ofReal a
```

### `DPTheory.CausalDiscrepancy.Adaptive.measurable_gaussianPDF_comp` (`theorem`, L2493)

```lean
theorem DPTheory.CausalDiscrepancy.Adaptive.measurable_gaussianPDF_comp :
∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] {q x : Ω → ℝ},
  Measurable q →
    Measurable x → ∀ (v : NNReal), Measurable fun ω => ProbabilityTheory.gaussianPDF (q ω) v (x ω)
```

### `DPTheory.CausalDiscrepancy.Adaptive.measurable_gaussianPDF_uncurry` (`theorem`, L2502)

```lean
theorem DPTheory.CausalDiscrepancy.Adaptive.measurable_gaussianPDF_uncurry :
∀ {β : Type u_1} [inst : MeasurableSpace β] {q : β → ℝ},
  Measurable q → ∀ (v : NNReal), Measurable fun p => ProbabilityTheory.gaussianPDF (q p.1) v p.2
```

### `DPTheory.CausalDiscrepancy.Adaptive.measurable_gaussianReal_comp` (`theorem`, L2508)

```lean
theorem DPTheory.CausalDiscrepancy.Adaptive.measurable_gaussianReal_comp :
∀ {β : Type u_1} [inst : MeasurableSpace β] {q : β → ℝ},
  Measurable q → ∀ {v : NNReal}, v ≠ 0 → Measurable fun b => ProbabilityTheory.gaussianReal (q b) v
```

### `DPTheory.CausalDiscrepancy.Adaptive.instIsMarkovKernelGaussianReal` (`theorem`, L2534)

```lean
theorem DPTheory.CausalDiscrepancy.Adaptive.instIsMarkovKernelGaussianReal :
∀ {β : Type u_1} [inst : MeasurableSpace β] (q : β → ℝ) (hq : Measurable q) (v : NNReal)
  (hv : v ≠ 0),
  ProbabilityTheory.IsMarkovKernel
    (DPTheory.CausalDiscrepancy.Adaptive.gaussianRealKernel q hq v hv)
```

### `DPTheory.CausalDiscrepancy.Adaptive.lintegral_gaussianPDF_ratio_rpow` (`theorem`, L2539)

```lean
theorem DPTheory.CausalDiscrepancy.Adaptive.lintegral_gaussianPDF_ratio_rpow :
∀ {r : ℝ},
  1 < r →
    ∀ (μ₁ μ₂ : ℝ) {v : NNReal},
      v ≠ 0 →
        ∫⁻ (x : ℝ),
            (ProbabilityTheory.gaussianPDF μ₁ v x / ProbabilityTheory.gaussianPDF μ₂ v x) ^
              r ∂ProbabilityTheory.gaussianReal μ₂ v =
          ENNReal.ofReal (Real.exp (r * (r - 1) * (μ₁ - μ₂) ^ 2 / (2 * ↑v)))
```

### `DPTheory.CausalDiscrepancy.Adaptive.gaussianReal_eq_withDensity_ratio` (`theorem`, L2588)

```lean
theorem DPTheory.CausalDiscrepancy.Adaptive.gaussianReal_eq_withDensity_ratio :
∀ (μ₁ μ₂ : ℝ) {v : NNReal},
  v ≠ 0 →
    ProbabilityTheory.gaussianReal μ₁ v =
      (ProbabilityTheory.gaussianReal μ₂ v).withDensity fun x =>
        ProbabilityTheory.gaussianPDF μ₁ v x / ProbabilityTheory.gaussianPDF μ₂ v x
```

### `DPTheory.CausalDiscrepancy.Adaptive.jointDensity` (`theorem`, L2602)

```lean
theorem DPTheory.CausalDiscrepancy.Adaptive.jointDensity :
∀ {B : Type} [inst : MeasurableSpace B] (P₁ Q₁ : MeasureTheory.Measure B)
  [MeasureTheory.IsProbabilityMeasure P₁] [MeasureTheory.IsProbabilityMeasure Q₁]
  (κ₁ κ₂ : ProbabilityTheory.Kernel B ℝ) [ProbabilityTheory.IsMarkovKernel κ₁]
  [ProbabilityTheory.IsMarkovKernel κ₂] (f₁ : B → ENNReal),
  Measurable f₁ →
    P₁ = Q₁.withDensity f₁ →
      ∀ (g : B × ℝ → ENNReal),
        Measurable g →
          (∀ (b : B), κ₁ b = (κ₂ b).withDensity fun c => g (b, c)) →
            P₁.compProd κ₁ = (Q₁.compProd κ₂).withDensity fun p => f₁ p.1 * g p
```

### `DPTheory.CausalDiscrepancy.Adaptive.split_append` (`theorem`, L2640)

```lean
theorem DPTheory.CausalDiscrepancy.Adaptive.split_append :
∀ {n : ℕ} (p : DPTheory.CausalDiscrepancy.Adaptive.Hist n × ℝ),
  DPTheory.CausalDiscrepancy.Adaptive.splitHist (DPTheory.CausalDiscrepancy.Adaptive.append p) = p
```

### `DPTheory.CausalDiscrepancy.Adaptive.splitMeas` (`theorem`, L2643)

```lean
theorem DPTheory.CausalDiscrepancy.Adaptive.splitMeas :
∀ {n : ℕ}, Measurable DPTheory.CausalDiscrepancy.Adaptive.splitHist
```

### `DPTheory.CausalDiscrepancy.Adaptive.pushDensity` (`theorem`, L2648)

```lean
theorem DPTheory.CausalDiscrepancy.Adaptive.pushDensity :
∀ {n : ℕ} (P Q : MeasureTheory.Measure (DPTheory.CausalDiscrepancy.Adaptive.Hist n × ℝ))
  (f : DPTheory.CausalDiscrepancy.Adaptive.Hist n × ℝ → ENNReal),
  Measurable f →
    P = Q.withDensity f →
      MeasureTheory.Measure.map DPTheory.CausalDiscrepancy.Adaptive.append P =
        (MeasureTheory.Measure.map DPTheory.CausalDiscrepancy.Adaptive.append Q).withDensity
          (f ∘ DPTheory.CausalDiscrepancy.Adaptive.splitHist)
```

### `DPTheory.CausalDiscrepancy.Adaptive.probTranscript` (`theorem`, L2665)

```lean
theorem DPTheory.CausalDiscrepancy.Adaptive.probTranscript :
∀ {X : Type} {v : NNReal} {n : ℕ} (q : DPTheory.CausalDiscrepancy.Adaptive.Query X)
  (hq : ∀ (i : ℕ) (x : X), Measurable (q i x)) (hv : v ≠ 0) (x : X),
  MeasureTheory.IsProbabilityMeasure (DPTheory.CausalDiscrepancy.Adaptive.transcript q hq hv n x)
```

### `DPTheory.CausalDiscrepancy.Adaptive.spentMeas` (`theorem`, L2675)

```lean
theorem DPTheory.CausalDiscrepancy.Adaptive.spentMeas :
∀ {X : Type} (q : DPTheory.CausalDiscrepancy.Adaptive.Query X),
  (∀ (i : ℕ) (x : X), Measurable (q i x)) →
    ∀ (x y : X) (n : ℕ), Measurable (DPTheory.CausalDiscrepancy.Adaptive.spent q x y n)
```

### `DPTheory.CausalDiscrepancy.Adaptive.efAdd` (`theorem`, L2685)

```lean
theorem DPTheory.CausalDiscrepancy.Adaptive.efAdd :
∀ (a b : ℝ),
  DPTheory.CausalDiscrepancy.Adaptive.ef (a + b) =
    DPTheory.CausalDiscrepancy.Adaptive.ef a * DPTheory.CausalDiscrepancy.Adaptive.ef b
```

### `DPTheory.CausalDiscrepancy.Adaptive.likelihood` (`theorem`, L2690)

```lean
theorem DPTheory.CausalDiscrepancy.Adaptive.likelihood :
∀ {X : Type} {v : NNReal} (q : DPTheory.CausalDiscrepancy.Adaptive.Query X)
  (hq : ∀ (i : ℕ) (x : X), Measurable (q i x)) (hv : v ≠ 0) (x y : X) {r : ℝ},
  1 < r →
    ∀ (n : ℕ),
      ∃ f,
        Measurable f ∧
          DPTheory.CausalDiscrepancy.Adaptive.transcript q hq hv n x =
              (DPTheory.CausalDiscrepancy.Adaptive.transcript q hq hv n y).withDensity f ∧
            ∫⁻ (z : Fin n → ℝ),
                f z ^ r *
                  DPTheory.CausalDiscrepancy.Adaptive.ef
                    (-(r * (r - 1) * DPTheory.CausalDiscrepancy.Adaptive.spent q x y n z /
                        (2 * ↑v))) ∂DPTheory.CausalDiscrepancy.Adaptive.transcript q hq hv n y =
              1
```

### `DPTheory.CausalDiscrepancy.Adaptive.adaptiveGaussian` (`theorem`, L2740)

```lean
theorem DPTheory.CausalDiscrepancy.Adaptive.adaptiveGaussian :
∀ {X : Type} {v : NNReal} {n : ℕ} (q : DPTheory.CausalDiscrepancy.Adaptive.Query X)
  (hq : ∀ (i : ℕ) (x : X), Measurable (q i x)) (hv : v ≠ 0) {E : X → X → Prop} {ρ : ℝ},
  0 ≤ ρ →
    (∀ (x y : X),
        E x y →
          ∀ (z : DPTheory.CausalDiscrepancy.Adaptive.Hist n),
            DPTheory.CausalDiscrepancy.Adaptive.spent q x y n z ≤ 2 * ↑v * ρ) →
      DPTheory.ProbZCDP (DPTheory.CausalDiscrepancy.Adaptive.transcript q hq hv n) E ρ
```

### `DPTheory.CausalDiscrepancy.Adaptive.adaptiveApprox` (`theorem`, L2782)

```lean
theorem DPTheory.CausalDiscrepancy.Adaptive.adaptiveApprox :
∀ {X : Type} {v : NNReal} {n : ℕ} (q : DPTheory.CausalDiscrepancy.Adaptive.Query X)
  (hq : ∀ (i : ℕ) (x : X), Measurable (q i x)) (hv : v ≠ 0) {E : X → X → Prop} {ε δ : ℝ},
  0 < ε →
    ε ≤ 1 →
      0 < δ →
        δ < 1 / 2 →
          (∀ (x y : X),
              E x y →
                ∀ (z : DPTheory.CausalDiscrepancy.Adaptive.Hist n),
                  DPTheory.CausalDiscrepancy.Adaptive.spent q x y n z ≤
                    2 * ↑v * (ε ^ 2 / (16 * Real.log (1 / δ)))) →
            DPTheory.ProbApproxDP (DPTheory.CausalDiscrepancy.Adaptive.transcript q hq hv n) E ε δ
```

### `DPTheory.CausalDiscrepancy.Adaptive.transcriptEq` (`theorem`, L2790)

```lean
theorem DPTheory.CausalDiscrepancy.Adaptive.transcriptEq :
∀ {X : Type} {v : NNReal} {n : ℕ} (q : DPTheory.CausalDiscrepancy.Adaptive.Query X)
  (hq : ∀ (i : ℕ) (x : X), Measurable (q i x)) (hv : v ≠ 0) (x y : X),
  (∀ j < n, q j x = q j y) →
    DPTheory.CausalDiscrepancy.Adaptive.transcript q hq hv n x =
      DPTheory.CausalDiscrepancy.Adaptive.transcript q hq hv n y
```

### `DPTheory.CausalDiscrepancy.Adaptive.adaptiveOnline` (`theorem`, L2805)

```lean
theorem DPTheory.CausalDiscrepancy.Adaptive.adaptiveOnline :
∀ {X : Type} {v : NNReal} {n : ℕ} (q : DPTheory.CausalDiscrepancy.Adaptive.Query X)
  (hq : ∀ (i : ℕ) (x : X), Measurable (q i x)) (hv : v ≠ 0) {U : Fin n → X → X → Prop},
  (∀ (i : Fin n) (x y : X), U i x y → ∀ j ≤ ↑i, q j x = q j y) →
    DPTheory.CausalDiscrepancy.Online U (DPTheory.CausalDiscrepancy.Adaptive.transcript q hq hv n)
```

### `DPTheory.CausalDiscrepancy.Adaptive.innovationLaw` (`theorem`, L2848)

```lean
theorem DPTheory.CausalDiscrepancy.Adaptive.innovationLaw :
∀ {X : Type} {v : NNReal} (q : DPTheory.CausalDiscrepancy.Adaptive.Query X)
  (hq : ∀ (i : ℕ) (x : X), Measurable (q i x)) (hv : v ≠ 0) (x : X) (i : ℕ),
  MeasureTheory.Measure.map
      (fun z =>
        (DPTheory.CausalDiscrepancy.Adaptive.splitHist z).2 -
          q i x (DPTheory.CausalDiscrepancy.Adaptive.splitHist z).1)
      (DPTheory.CausalDiscrepancy.Adaptive.transcript q hq hv (i + 1) x) =
    ProbabilityTheory.gaussianReal 0 v
```

### `DPTheory.CausalDiscrepancy.Adaptive.feedbackMeas` (`theorem`, L2877)

```lean
theorem DPTheory.CausalDiscrepancy.Adaptive.feedbackMeas :
∀ (i : ℕ) (x : DPTheory.CausalDiscrepancy.Count),
  Measurable (DPTheory.CausalDiscrepancy.Adaptive.feedback i x)
```

### `DPTheory.CausalDiscrepancy.Shrinking.decMeas` (`theorem`, L2954)

```lean
theorem DPTheory.CausalDiscrepancy.Shrinking.decMeas :
∀ {n d : ℕ} (A : DPTheory.CausalDiscrepancy.Mat n) (L : Fin n → Fin d → ℝ),
  Measurable (DPTheory.CausalDiscrepancy.Shrinking.decode A L)
```

### `DPTheory.CausalDiscrepancy.Shrinking.sensitive` (`theorem`, L2958)

```lean
theorem DPTheory.CausalDiscrepancy.Shrinking.sensitive :
∀ {n d : ℕ} (R : Fin n → Fin d → ℝ),
  (∀ (j : Fin n), ∑ k, R j k ^ 2 ≤ 1) →
    ∀ (x y : Fin n → Bool),
      DPTheory.CausalDiscrepancy.cubeEdge x y →
        ∑ k,
            (DPTheory.CausalDiscrepancy.Shrinking.encode R x k -
                DPTheory.CausalDiscrepancy.Shrinking.encode R y k) ^
              2 ≤
          1 ^ 2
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

### `DPTheory.CausalDiscrepancy.Shrinking.dotEncode` (`theorem`, L2982)

```lean
theorem DPTheory.CausalDiscrepancy.Shrinking.dotEncode :
∀ {n d : ℕ} {B : DPTheory.CausalDiscrepancy.Mat n} {L R : Fin n → Fin d → ℝ},
  (∀ (i j : Fin n), B i j = ∑ k, L i k * R j k) →
    ∀ (x : Fin n → Bool) (i : Fin n),
      DPTheory.CausalDiscrepancy.proj (L i) (DPTheory.CausalDiscrepancy.Shrinking.encode R x) =
        DPTheory.CausalDiscrepancy.proj (B i) (DPTheory.CausalDiscrepancy.Shrinking.centered x)
```

### `DPTheory.CausalDiscrepancy.Shrinking.translate` (`theorem`, L2990)

```lean
theorem DPTheory.CausalDiscrepancy.Shrinking.translate :
∀ {d : ℕ} (z : Fin d → ℝ) (v : NNReal),
  MeasureTheory.Measure.map (fun a j => a j + z j)
      (MeasureTheory.Measure.pi fun x => ProbabilityTheory.gaussianReal 0 v) =
    MeasureTheory.Measure.pi fun j => ProbabilityTheory.gaussianReal (z j) v
```

### `DPTheory.CausalDiscrepancy.Shrinking.shrinkingOnline` (`theorem`, L2998)

```lean
theorem DPTheory.CausalDiscrepancy.Shrinking.shrinkingOnline :
∀ {n d : ℕ} (A : DPTheory.CausalDiscrepancy.Mat n) {B : DPTheory.CausalDiscrepancy.Mat n}
  {L R : Fin n → Fin d → ℝ},
  (∀ (i j : Fin n), B i j = ∑ k, L i k * R j k) →
    DPTheory.CausalDiscrepancy.Triangular B →
      ∀ (v : NNReal),
        DPTheory.CausalDiscrepancy.Online DPTheory.CausalDiscrepancy.Shrinking.same
          (DPTheory.CausalDiscrepancy.Shrinking.mechanism A L R v)
```

### `DPTheory.CausalDiscrepancy.Shrinking.rowMoment` (`theorem`, L3024)

```lean
theorem DPTheory.CausalDiscrepancy.Shrinking.rowMoment :
∀ {d : ℕ} (l z : Fin d → ℝ) (v : NNReal) (a : ℝ),
  (∫ (y : Fin d → ℝ),
      (DPTheory.CausalDiscrepancy.proj l y + a) ^
        2 ∂MeasureTheory.Measure.pi fun j => ProbabilityTheory.gaussianReal (z j) v) =
    (∑ j, l j ^ 2) * ↑v + (DPTheory.CausalDiscrepancy.proj l z + a) ^ 2
```

### `DPTheory.CausalDiscrepancy.Shrinking.exactRowLoss` (`theorem`, L3063)

```lean
theorem DPTheory.CausalDiscrepancy.Shrinking.exactRowLoss :
∀ {n d : ℕ} (A : DPTheory.CausalDiscrepancy.Mat n) {B : DPTheory.CausalDiscrepancy.Mat n}
  {L R : Fin n → Fin d → ℝ},
  (∀ (i j : Fin n), B i j = ∑ k, L i k * R j k) →
    ∀ (v : NNReal) (x : Fin n → Bool) (i : Fin n),
      ∫ (y : Fin n → ℝ),
          (y i - DPTheory.CausalDiscrepancy.Shrinking.truth A x i) ^
            2 ∂DPTheory.CausalDiscrepancy.Shrinking.mechanism A L R v x =
        (∑ k, L i k ^ 2) * ↑v +
          DPTheory.CausalDiscrepancy.proj ((A - B) i)
              (DPTheory.CausalDiscrepancy.Shrinking.centered x) ^
            2
```

### `DPTheory.CausalDiscrepancy.Shrinking.exactLoss` (`theorem`, L3085)

```lean
theorem DPTheory.CausalDiscrepancy.Shrinking.exactLoss :
∀ {n d : ℕ} (A : DPTheory.CausalDiscrepancy.Mat n) {B : DPTheory.CausalDiscrepancy.Mat n}
  {L R : Fin n → Fin d → ℝ},
  (∀ (i j : Fin n), B i j = ∑ k, L i k * R j k) →
    ∀ (v : NNReal) (x : Fin n → Bool),
      DPTheory.CausalDiscrepancy.Shrinking.totalLoss A
          (DPTheory.CausalDiscrepancy.Shrinking.mechanism A L R v) x =
        (∑ i, ∑ k, L i k ^ 2) * ↑v +
          ∑ i,
            DPTheory.CausalDiscrepancy.proj ((A - B) i)
                (DPTheory.CausalDiscrepancy.Shrinking.centered x) ^
              2
```

### `DPTheory.CausalDiscrepancy.Shrinking.signCorrelation` (`theorem`, L3094)

```lean
theorem DPTheory.CausalDiscrepancy.Shrinking.signCorrelation :
∀ {n : ℕ} (x : Fin n → Bool),
  DPTheory.CausalDiscrepancy.Correlation fun i j =>
    DPTheory.CausalDiscrepancy.Shrinking.signBit (x i) *
      DPTheory.CausalDiscrepancy.Shrinking.signBit (x j)
```

### `DPTheory.CausalDiscrepancy.Shrinking.biasBound` (`theorem`, L3109)

```lean
theorem DPTheory.CausalDiscrepancy.Shrinking.biasBound :
∀ {n : ℕ} {A B : DPTheory.CausalDiscrepancy.Mat n} {t : ℝ},
  DPTheory.CausalDiscrepancy.Budget A B t →
    ∀ (x : Fin n → Bool),
      ∑ i,
          DPTheory.CausalDiscrepancy.proj ((A - B) i)
              (DPTheory.CausalDiscrepancy.Shrinking.centered x) ^
            2 ≤
        ↑n * t ^ 2 / 4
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

### `DPTheory.CausalDiscrepancy.Peeling.renyiDiv_le_iff_moment_le` (`theorem`, L3467)

```lean
theorem DPTheory.CausalDiscrepancy.Peeling.renyiDiv_le_iff_moment_le :
∀ {β : Type u_1} [inst : MeasurableSpace β] {μ ν : MeasureTheory.Measure β}
  [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν] {r ε : ℝ},
  1 < r →
    0 ≤ ε →
      (DPTheory.renyiDiv r μ ν ≤ ENNReal.ofReal ε ↔
        μ.AbsolutelyContinuous ν ∧
          ∫⁻ (x : β), μ.rnDeriv ν x ^ r ∂ν ≤ ENNReal.ofReal (Real.exp ((r - 1) * ε)))
```

### `DPTheory.CausalDiscrepancy.Peeling.renyiDiv_map_measurableEquiv` (`theorem`, L3532)

```lean
theorem DPTheory.CausalDiscrepancy.Peeling.renyiDiv_map_measurableEquiv :
∀ {β : Type u_1} {γ : Type u_2} [inst : MeasurableSpace β] [inst_1 : MeasurableSpace γ] (e : β ≃ᵐ γ)
  (r : ℝ) (μ ν : MeasureTheory.Measure β) [MeasureTheory.IsProbabilityMeasure μ]
  [MeasureTheory.IsProbabilityMeasure ν],
  DPTheory.renyiDiv r (MeasureTheory.Measure.map (⇑e) μ) (MeasureTheory.Measure.map (⇑e) ν) =
    DPTheory.renyiDiv r μ ν
```

### `DPTheory.CausalDiscrepancy.Peeling.zcdp_postprocess_measurableEquiv` (`theorem`, L3577)

```lean
theorem DPTheory.CausalDiscrepancy.Peeling.zcdp_postprocess_measurableEquiv :
∀ {α : Type u_1} {β : Type u_2} {γ : Type u_3} [inst : MeasurableSpace β]
  [inst_1 : MeasurableSpace γ] {M : α → MeasureTheory.Measure β}
  [∀ (x : α), MeasureTheory.IsProbabilityMeasure (M x)] {Adj : α → α → Prop} {ρ : ℝ} (e : β ≃ᵐ γ),
  DPTheory.ZCDP M Adj ρ → DPTheory.ZCDP (fun x => MeasureTheory.Measure.map (⇑e) (M x)) Adj ρ
```

### `DPTheory.CausalDiscrepancy.Peeling.rdp_adaptive_compProd` (`theorem`, L3587)

```lean
theorem DPTheory.CausalDiscrepancy.Peeling.rdp_adaptive_compProd :
∀ {α : Type u_1} {β : Type u_2} {γ : Type u_3} [inst : MeasurableSpace β]
  [inst_1 : MeasurableSpace γ] [MeasurableSpace.CountableOrCountablyGenerated β γ]
  {Adj : α → α → Prop} {M₁ : α → MeasureTheory.Measure β}
  [∀ (x : α), MeasureTheory.IsProbabilityMeasure (M₁ x)] {κ₂ : α → ProbabilityTheory.Kernel β γ}
  [∀ (x : α), ProbabilityTheory.IsMarkovKernel (κ₂ x)] {r ε₁ ε₂ : ℝ},
  0 ≤ ε₁ →
    0 ≤ ε₂ →
      DPTheory.RDP M₁ Adj r ε₁ →
        (∀ (b : β), DPTheory.RDP (fun x => (κ₂ x) b) Adj r ε₂) →
          DPTheory.RDP (fun x => (M₁ x).compProd (κ₂ x)) Adj r (ε₁ + ε₂)
```

### `DPTheory.CausalDiscrepancy.Peeling.zcdp_adaptive_compProd` (`theorem`, L3662)

```lean
theorem DPTheory.CausalDiscrepancy.Peeling.zcdp_adaptive_compProd :
∀ {α : Type u_1} {β : Type u_2} {γ : Type u_3} [inst : MeasurableSpace β]
  [inst_1 : MeasurableSpace γ] [MeasurableSpace.CountableOrCountablyGenerated β γ]
  {Adj : α → α → Prop} {M₁ : α → MeasureTheory.Measure β}
  [∀ (x : α), MeasureTheory.IsProbabilityMeasure (M₁ x)] {κ₂ : α → ProbabilityTheory.Kernel β γ}
  [∀ (x : α), ProbabilityTheory.IsMarkovKernel (κ₂ x)] {ρ₁ ρ₂ : ℝ},
  0 ≤ ρ₁ →
    0 ≤ ρ₂ →
      DPTheory.ZCDP M₁ Adj ρ₁ →
        (∀ (b : β), DPTheory.ZCDP (fun x => (κ₂ x) b) Adj ρ₂) →
          DPTheory.ZCDP (fun x => (M₁ x).compProd (κ₂ x)) Adj (ρ₁ + ρ₂)
```

### `DPTheory.CausalDiscrepancy.Peeling.zcdp_adaptive_pi` (`theorem`, L3697)

```lean
theorem DPTheory.CausalDiscrepancy.Peeling.zcdp_adaptive_pi :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] [MeasurableSpace.CountablyGenerated β]
  {Adj : α → α → Prop} {κ : (j : ℕ) → α → ProbabilityTheory.Kernel (Fin j → β) β}
  [∀ (j : ℕ) (x : α), ProbabilityTheory.IsMarkovKernel (κ j x)] {ρ : ℕ → ℝ},
  (∀ (j : ℕ), 0 ≤ ρ j) →
    (∀ (j : ℕ) (h : Fin j → β), DPTheory.ZCDP (fun x => (κ j x) h) Adj (ρ j)) →
      ∀ (T : ℕ), DPTheory.ZCDP (DPTheory.adaptivePi κ T) Adj (∑ j, ρ ↑j)
```

### `DPTheory.CausalDiscrepancy.Peeling.onGrid` (`theorem`, L3728)

```lean
theorem DPTheory.CausalDiscrepancy.Peeling.onGrid :
∀ {I : Type} [inst : Fintype I] {H : I → I → ℝ},
  DPTheory.CausalDiscrepancy.Had H →
    ∀ (x : I → Bool) (i : I),
      ∃ k,
        DPTheory.CausalDiscrepancy.Peeling.level k = DPTheory.CausalDiscrepancy.Peeling.answer H x i
```

### `DPTheory.CausalDiscrepancy.Peeling.sensitivity` (`theorem`, L3753)

```lean
theorem DPTheory.CausalDiscrepancy.Peeling.sensitivity :
∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] {H : I → I → ℝ},
  DPTheory.CausalDiscrepancy.Had H →
    ∀ (a : I → ℝ) (x y : I → Bool),
      DPTheory.CausalDiscrepancy.cubeEdge x y →
        ∀ (p : DPTheory.CausalDiscrepancy.Peeling.Move I),
          |DPTheory.CausalDiscrepancy.Peeling.gain H a x p -
                DPTheory.CausalDiscrepancy.Peeling.gain H a y p| ≤
            2
```

### `DPTheory.CausalDiscrepancy.Peeling.start` (`theorem`, L3785)

```lean
theorem DPTheory.CausalDiscrepancy.Peeling.start :
∀ {I : Type} [inst : Fintype I] {H : I → I → ℝ},
  DPTheory.CausalDiscrepancy.Had H →
    ∀ (x : I → Bool) (r t : ℝ),
      DPTheory.CausalDiscrepancy.Peeling.Safe (DPTheory.CausalDiscrepancy.Peeling.answer H x) 0 r t
        0
```

### `DPTheory.CausalDiscrepancy.Peeling.descent` (`theorem`, L3796)

```lean
theorem DPTheory.CausalDiscrepancy.Peeling.descent :
∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Nonempty I] {H : I → I → ℝ},
  DPTheory.CausalDiscrepancy.Had H →
    ∀ (x : I → Bool) (a : I → ℝ) {r t : ℝ},
      0 ≤ r →
        ∀ {k : ℕ},
          DPTheory.CausalDiscrepancy.Peeling.Safe (DPTheory.CausalDiscrepancy.Peeling.answer H x) a
              r t k →
            ∀ (p : DPTheory.CausalDiscrepancy.Peeling.Move I),
              DPTheory.optScore (DPTheory.CausalDiscrepancy.Peeling.gain H a) x - t <
                  DPTheory.CausalDiscrepancy.Peeling.gain H a x p →
                DPTheory.CausalDiscrepancy.Peeling.Safe
                  (DPTheory.CausalDiscrepancy.Peeling.answer H x)
                  (DPTheory.CausalDiscrepancy.Peeling.revise a p) r t (k + 1)
```

### `DPTheory.CausalDiscrepancy.Peeling.drawMarkov` (`theorem`, L3840)

```lean
theorem DPTheory.CausalDiscrepancy.Peeling.drawMarkov :
∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Nonempty I]
  [inst_3 : MeasurableSpace I] [inst_4 : MeasurableSingletonClass I] (H : I → I → ℝ) (η : ℝ) (k : ℕ)
  (x : I → Bool), ProbabilityTheory.IsMarkovKernel (DPTheory.CausalDiscrepancy.Peeling.draw H η k x)
```

### `DPTheory.CausalDiscrepancy.Peeling.peelZCDP` (`theorem`, L3844)

```lean
theorem DPTheory.CausalDiscrepancy.Peeling.peelZCDP :
∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Nonempty I]
  [inst_3 : MeasurableSpace I] [inst_4 : MeasurableSingletonClass I] {H : I → I → ℝ},
  DPTheory.CausalDiscrepancy.Had H →
    ∀ {η : ℝ},
      0 ≤ η →
        ∀ (k : ℕ),
          DPTheory.ProbZCDP (DPTheory.adaptivePi (DPTheory.CausalDiscrepancy.Peeling.draw H η) k)
            DPTheory.CausalDiscrepancy.cubeEdge (↑k * (η ^ 2 / 2))
```

### `DPTheory.CausalDiscrepancy.Peeling.peelTail` (`theorem`, L3862)

```lean
theorem DPTheory.CausalDiscrepancy.Peeling.peelTail :
∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Nonempty I]
  [inst_3 : MeasurableSpace I] [inst_4 : MeasurableSingletonClass I] {H : I → I → ℝ},
  DPTheory.CausalDiscrepancy.Had H →
    ∀ {η r : ℝ},
      0 ≤ η →
        0 ≤ r →
          ∀ (t : ℝ) (x : I → Bool) (k : ℕ),
            (DPTheory.adaptivePi (DPTheory.CausalDiscrepancy.Peeling.draw H η) k x)
                (DPTheory.CausalDiscrepancy.Peeling.failure H x r t k) ≤
              ↑k * DPTheory.CausalDiscrepancy.Peeling.tail I η t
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

### `DPTheory.CausalDiscrepancy.Peeling.stateRange` (`theorem`, L3945)

```lean
theorem DPTheory.CausalDiscrepancy.Peeling.stateRange :
∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] {k : ℕ}
  (h : Fin k → DPTheory.CausalDiscrepancy.Peeling.Move I) (i : I),
  |DPTheory.CausalDiscrepancy.Peeling.state h i| ≤ ↑(Fintype.card I) / 2
```

### `DPTheory.CausalDiscrepancy.Peeling.peelingRisk` (`theorem`, L3959)

```lean
theorem DPTheory.CausalDiscrepancy.Peeling.peelingRisk :
∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Nonempty I]
  [inst_3 : MeasurableSpace I] [inst_4 : MeasurableSingletonClass I] {H : I → I → ℝ},
  DPTheory.CausalDiscrepancy.Had H →
    ∀ {η r t ε δ : ℝ},
      0 ≤ η →
        0 ≤ r →
          0 ≤ t →
            ∀ (k : ℕ),
              ↑(Fintype.card I) ^ 2 / 4 < ↑k * r ^ 2 →
                0 < ε →
                  ε ≤ 1 →
                    0 < δ →
                      δ < 1 / 2 →
                        ↑k * (η ^ 2 / 2) ≤ ε ^ 2 / (16 * Real.log (1 / δ)) →
                          ∀ (x : I → Bool),
                            ∫ (y : I → ℝ),
                                ‖y - DPTheory.CausalDiscrepancy.Peeling.workload H x‖ ^
                                  2 ∂DPTheory.CausalDiscrepancy.Peeling.peel H η k x ≤
                              (r + t) ^ 2 +
                                (↑k * DPTheory.CausalDiscrepancy.Peeling.tail I η t).toReal *
                                  ↑(Fintype.card I) ^ 2
```

### `DPTheory.CausalDiscrepancy.Decision.exactIff` (`theorem`, L4060)

```lean
theorem DPTheory.CausalDiscrepancy.Decision.exactIff :
∀ {ε δ : ℝ},
  0 ≤ ε →
    0 ≤ δ →
      δ < 1 →
        ∀ (c : Nat.Partrec.Code),
          DPTheory.CausalDiscrepancy.Decision.exactPrivate ε δ c ↔ ¬(c.eval 0).Dom
```

### `DPTheory.CausalDiscrepancy.Decision.undecidable` (`theorem`, L4082)

```lean
theorem DPTheory.CausalDiscrepancy.Decision.undecidable :
∀ {ε δ : ℝ},
  0 ≤ ε → 0 ≤ δ → δ < 1 → ¬ComputablePred (DPTheory.CausalDiscrepancy.Decision.exactPrivate ε δ)
```

### `DPTheory.CausalDiscrepancy.Calibration.secondMoment` (`theorem`, L4094)

```lean
theorem DPTheory.CausalDiscrepancy.Calibration.secondMoment :
∀ {Y : Type} [inst : MeasurableSpace Y] (P Q : MeasureTheory.Measure Y)
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q],
  P.AbsolutelyContinuous Q → DPTheory.chiSqDiv P Q + 2 = ∫⁻ (y : Y), P.rnDeriv Q y ^ 2 ∂Q + 1
```

### `DPTheory.CausalDiscrepancy.Calibration.zeroEpsilon` (`theorem`, L4117)

```lean
theorem DPTheory.CausalDiscrepancy.Calibration.zeroEpsilon :
∀ {X Y : Type} [inst : MeasurableSpace Y] {M : X → MeasureTheory.Measure Y} {E : X → X → Prop}
  {δ : ℝ}, 0 ≤ δ → δ ≤ 1 / 2 → DPTheory.ProbZCDP M E (δ ^ 2 / 2) → DPTheory.ProbApproxDP M E 0 δ
```

### `DPTheory.CausalDiscrepancy.Calibration.adaptiveTV` (`theorem`, L4148)

```lean
theorem DPTheory.CausalDiscrepancy.Calibration.adaptiveTV :
∀ {X : Type} {v : NNReal} {n : ℕ} (q : DPTheory.CausalDiscrepancy.Adaptive.Query X)
  (hq : ∀ (i : ℕ) (x : X), Measurable (q i x)) (hv : v ≠ 0) {E : X → X → Prop} {δ : ℝ},
  0 ≤ δ →
    δ ≤ 1 / 2 →
      (∀ (x y : X),
          E x y →
            ∀ (z : DPTheory.CausalDiscrepancy.Adaptive.Hist n),
              DPTheory.CausalDiscrepancy.Adaptive.spent q x y n z ≤ ↑v * δ ^ 2) →
        DPTheory.ProbApproxDP (DPTheory.CausalDiscrepancy.Adaptive.transcript q hq hv n) E 0 δ
```

### `DPTheory.CausalDiscrepancy.Correlated.measurableAct` (`theorem`, L4165)

```lean
theorem DPTheory.CausalDiscrepancy.Correlated.measurableAct :
∀ {n : ℕ} (A : DPTheory.CausalDiscrepancy.Mat n),
  Measurable (DPTheory.CausalDiscrepancy.Correlated.act A)
```

### `DPTheory.CausalDiscrepancy.Correlated.causalAct` (`theorem`, L4169)

```lean
theorem DPTheory.CausalDiscrepancy.Correlated.causalAct :
∀ {n : ℕ} {A : DPTheory.CausalDiscrepancy.Mat n},
  DPTheory.CausalDiscrepancy.Triangular A →
    ∀ (z z' : DPTheory.CausalDiscrepancy.Adaptive.Hist n) (i : Fin n),
      (∀ j ≤ i, z j = z' j) →
        DPTheory.CausalDiscrepancy.Correlated.act A z i =
          DPTheory.CausalDiscrepancy.Correlated.act A z' i
```

### `DPTheory.CausalDiscrepancy.Correlated.predictableWhiten` (`theorem`, L4183)

```lean
theorem DPTheory.CausalDiscrepancy.Correlated.predictableWhiten :
∀ {n : ℕ} {X : Type} {L W : DPTheory.CausalDiscrepancy.Mat n},
  DPTheory.CausalDiscrepancy.Triangular L →
    DPTheory.CausalDiscrepancy.Triangular W →
      ∀
        {w :
          X →
            DPTheory.CausalDiscrepancy.Adaptive.Hist n →
              DPTheory.CausalDiscrepancy.Adaptive.Hist n},
        DPTheory.CausalDiscrepancy.Correlated.Predictable w →
          DPTheory.CausalDiscrepancy.Correlated.Predictable
            (DPTheory.CausalDiscrepancy.Correlated.whiten L W w)
```

### `DPTheory.CausalDiscrepancy.Correlated.serialMeas` (`theorem`, L4198)

```lean
theorem DPTheory.CausalDiscrepancy.Correlated.serialMeas :
∀ {n : ℕ} {X : Type}
  (q : X → DPTheory.CausalDiscrepancy.Adaptive.Hist n → DPTheory.CausalDiscrepancy.Adaptive.Hist n),
  (∀ (x : X), Measurable (q x)) →
    ∀ (k : ℕ) (x : X), Measurable (DPTheory.CausalDiscrepancy.Correlated.serial q k x)
```

### `DPTheory.CausalDiscrepancy.Correlated.displacement` (`theorem`, L4216)

```lean
theorem DPTheory.CausalDiscrepancy.Correlated.displacement :
∀ {n : ℕ} {X : Type}
  {q : X → DPTheory.CausalDiscrepancy.Adaptive.Hist n → DPTheory.CausalDiscrepancy.Adaptive.Hist n},
  DPTheory.CausalDiscrepancy.Correlated.Predictable q →
    ∀ (x y : X) (z : DPTheory.CausalDiscrepancy.Adaptive.Hist n),
      DPTheory.CausalDiscrepancy.Adaptive.spent (DPTheory.CausalDiscrepancy.Correlated.serial q) x y
          n z =
        ∑ i, (q x z i - q y z i) ^ 2
```

### `DPTheory.CausalDiscrepancy.Correlated.queriesMeas` (`theorem`, L4239)

```lean
theorem DPTheory.CausalDiscrepancy.Correlated.queriesMeas :
∀ {n : ℕ} {X : Type} (L W : DPTheory.CausalDiscrepancy.Mat n)
  {w : X → DPTheory.CausalDiscrepancy.Adaptive.Hist n → DPTheory.CausalDiscrepancy.Adaptive.Hist n},
  (∀ (x : X), Measurable (w x)) →
    ∀ (k : ℕ) (x : X), Measurable (DPTheory.CausalDiscrepancy.Correlated.queries L W w k x)
```

### `DPTheory.CausalDiscrepancy.Correlated.correlatedOnline` (`theorem`, L4249)

```lean
theorem DPTheory.CausalDiscrepancy.Correlated.correlatedOnline :
∀ {n : ℕ} {X : Type} {v : NNReal} {L W : DPTheory.CausalDiscrepancy.Mat n},
  DPTheory.CausalDiscrepancy.Triangular L →
    DPTheory.CausalDiscrepancy.Triangular W →
      ∀
        {w :
          X →
            DPTheory.CausalDiscrepancy.Adaptive.Hist n → DPTheory.CausalDiscrepancy.Adaptive.Hist n}
        (hm : ∀ (x : X), Measurable (w x)) (hv : v ≠ 0) {U : Fin n → X → X → Prop},
        (∀ (i : Fin n) (x y : X),
            U i x y →
              ∀ (z : DPTheory.CausalDiscrepancy.Adaptive.Hist n), ∀ j ≤ i, w x z j = w y z j) →
          DPTheory.CausalDiscrepancy.Online U
            (DPTheory.CausalDiscrepancy.Correlated.release L W hm hv)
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

### `DPTheory.CausalDiscrepancy.Controls.feedbackBudgetTight` (`theorem`, L4309)

```lean
theorem DPTheory.CausalDiscrepancy.Controls.feedbackBudgetTight :
¬∀ (x y : DPTheory.CausalDiscrepancy.Count),
    DPTheory.CausalDiscrepancy.countEdge x y →
      ∀ (z : DPTheory.CausalDiscrepancy.Adaptive.Hist 2),
        DPTheory.CausalDiscrepancy.Adaptive.spent DPTheory.CausalDiscrepancy.Adaptive.feedback x y 2
            z ≤
          1 / 2
```

### `DPTheory.CausalDiscrepancy.Controls.secantNonzero` (`theorem`, L4315)

```lean
theorem DPTheory.CausalDiscrepancy.Controls.secantNonzero :
∀ (m : DPTheory.Paper08.PresenceMode),
  have x := fun x => DPTheory.Paper08.TurnstileEvent.noop;
  ¬DPTheory.CausalDiscrepancy.Factors
      (DPTheory.CausalDiscrepancy.SecantTree.secantMap m x
        (DPTheory.CausalDiscrepancy.SecantTree.cost x))
      0
```

### `DPTheory.CausalDiscrepancy.Controls.noPublicPeeling` (`theorem`, L4329)

```lean
theorem DPTheory.CausalDiscrepancy.Controls.noPublicPeeling :
∀ {I : Type} [inst : Fintype I] [Nonempty I] {H : I → I → ℝ},
  DPTheory.CausalDiscrepancy.Had H →
    ∀ {r : ℝ},
      2 * r < ↑(Fintype.card I) →
        ∀ (P : MeasureTheory.Measure (I → ℝ)) [MeasureTheory.IsProbabilityMeasure P],
          ¬∀ (x : I → Bool),
              P.real
                  (DPTheory.CausalDiscrepancy.goodBox
                    (DPTheory.CausalDiscrepancy.Peeling.workload H x) r) >
                1 / 2
```

### `DPTheory.CausalDiscrepancy.MeanGap.bounds` (`theorem`, L4363)

```lean
theorem DPTheory.CausalDiscrepancy.MeanGap.bounds :
∀ {Y : Type} (f : Y → ℝ) (a : ℝ) (z : Y),
  0 ≤ DPTheory.CausalDiscrepancy.MeanGap.test f a z ∧
    DPTheory.CausalDiscrepancy.MeanGap.test f a z ≤ 1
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

### `DPTheory.CausalDiscrepancy.MeanGap.secondMomentGap` (`theorem`, L4408)

```lean
theorem DPTheory.CausalDiscrepancy.MeanGap.secondMomentGap :
∀ {Y : Type} [inst : MeasurableSpace Y] {μ ν : MeasureTheory.Measure Y}
  [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν] {ε δ : ℝ},
  0 ≤ ε →
    ε ≤ 1 →
      0 ≤ δ →
        DPTheory.EpsDeltaClose μ ν ε δ →
          DPTheory.EpsDeltaClose ν μ ε δ →
            ∀ {f : Y → ℝ},
              Measurable f →
                MeasureTheory.MemLp f 2 μ →
                  MeasureTheory.MemLp f 2 ν →
                    (∫ (z : Y), f z ∂μ - ∫ (z : Y), f z ∂ν) ^ 2 ≤
                      8 * (ε ^ 2 + δ) * (∫ (z : Y), f z ^ 2 ∂μ + ∫ (z : Y), f z ^ 2 ∂ν)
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

### `DPTheory.CausalDiscrepancy.AffineMean.mse` (`theorem`, L4469)

```lean
theorem DPTheory.CausalDiscrepancy.AffineMean.mse :
∀ {I : Type} (P : MeasureTheory.Measure (I → ℝ)) [MeasureTheory.IsProbabilityMeasure P]
  (f : (I → ℝ) → ℝ),
  MeasureTheory.MemLp f 2 P →
    ∀ (c : ℝ),
      ∫ (z : I → ℝ), (f z - c) ^ 2 ∂P =
        ProbabilityTheory.variance f P + (∫ (z : I → ℝ), f z ∂P - c) ^ 2
```

### `DPTheory.CausalDiscrepancy.AffineMean.traceBound` (`theorem`, L4478)

```lean
theorem DPTheory.CausalDiscrepancy.AffineMean.traceBound :
∀ {I : Type} [inst : Fintype I] {H : I → I → ℝ} {R : ℝ},
  DPTheory.CausalDiscrepancy.Had H →
    ∀ (P : MeasureTheory.Measure (I → ℝ)) [MeasureTheory.IsProbabilityMeasure P] (c : I → ℝ),
      (∀ (i : I), MeasureTheory.MemLp (fun z => z i) 2 P) →
        (∀ (i : I), ∫ (z : I → ℝ), (z i - c i) ^ 2 ∂P ≤ R ^ 2) →
          ∑ j, ProbabilityTheory.variance (DPTheory.CausalDiscrepancy.proj (H j)) P ≤
            ↑(Fintype.card I) ^ 2 * R ^ 2
```

### `DPTheory.CausalDiscrepancy.AffineMean.biasTrace` (`theorem`, L4509)

```lean
theorem DPTheory.CausalDiscrepancy.AffineMean.biasTrace :
∀ {I : Type} [inst : Fintype I] {H B : I → I → ℝ} {a : I → ℝ} {R : ℝ},
  DPTheory.CausalDiscrepancy.Had H →
    (∀ (x : I → Bool) (i : I),
        |a i + DPTheory.CausalDiscrepancy.hard B x i - DPTheory.CausalDiscrepancy.hard H x i| ≤ R) →
      ↑(Fintype.card I) ^ 2 - 2 * ↑(Fintype.card I) * R ≤
        ∑ j, DPTheory.CausalDiscrepancy.proj (H j) (B j)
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

### `DPTheory.CausalDiscrepancy.Amplify.dupChain` (`theorem`, L4609)

```lean
theorem DPTheory.CausalDiscrepancy.Amplify.dupChain :
∀ {J : Type} [inst : DecidableEq J] {k : ℕ} {x y : J → Bool},
  DPTheory.AdjChain DPTheory.CausalDiscrepancy.cubeEdge k x y →
    DPTheory.AdjChain DPTheory.CausalDiscrepancy.cubeEdge (k + k) (Sum.elim x x) (Sum.elim y y)
```

### `DPTheory.CausalDiscrepancy.Amplify.amplify` (`theorem`, L4630)

```lean
theorem DPTheory.CausalDiscrepancy.Amplify.amplify :
∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] {H : I → I → ℝ},
  DPTheory.CausalDiscrepancy.Had H →
    ∀ (q : ℕ),
      ∃ K x x_1 G enc out,
        DPTheory.CausalDiscrepancy.Had G ∧
          Fintype.card K = Fintype.card I * 2 ^ q ∧
            (∀ (x y : I → Bool),
                DPTheory.CausalDiscrepancy.cubeEdge x y →
                  DPTheory.AdjChain DPTheory.CausalDiscrepancy.cubeEdge (2 ^ q) (enc x) (enc y)) ∧
              ∀ (x_2 : I → Bool) (i : I),
                DPTheory.CausalDiscrepancy.hard G (enc x_2) (out i) =
                  2 ^ q * DPTheory.CausalDiscrepancy.hard H x_2 i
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

### `DPTheory.CausalDiscrepancy.FiniteRisk.budgetIff` (`theorem`, L4755)

```lean
theorem DPTheory.CausalDiscrepancy.FiniteRisk.budgetIff :
∀ {Y : Type} [inst : Fintype Y] (p q : Y → ℝ) (a δ : ℝ),
  (∀ (S : Set Y),
      DPTheory.CausalDiscrepancy.mass p S ≤ a * DPTheory.CausalDiscrepancy.mass q S + δ) ↔
    ∑ y, max (p y - a * q y) 0 ≤ δ
```

### `DPTheory.CausalDiscrepancy.FiniteRisk.budgetCriterion` (`theorem`, L4779)

```lean
theorem DPTheory.CausalDiscrepancy.FiniteRisk.budgetCriterion :
∀ {X : Type} [inst : Fintype X] {m : ℕ} {U : Fin m → X → X → Prop} {E : X → X → Prop}
  {f : X → Fin m → ℝ} {ε δ β r : ℝ},
  DPTheory.CausalDiscrepancy.Feasible U E f ε δ β r ↔
    0 ≤ ε ∧
      0 ≤ δ ∧
        ∃ p b,
          (∀ (x : X) (y : DPTheory.CausalDiscrepancy.Leaf X m), 0 ≤ p x y) ∧
            (∀ (x : X), DPTheory.CausalDiscrepancy.mass (p x) Set.univ = 1) ∧
              (∀ (x : X),
                  1 - β ≤
                    DPTheory.CausalDiscrepancy.mass (p x)
                      (DPTheory.CausalDiscrepancy.survives f r x)) ∧
                (∀ (x y : X),
                    E x y →
                      (∀ (l : DPTheory.CausalDiscrepancy.Leaf X m),
                          0 ≤ b x y l ∧ p x l - Real.exp ε * p y l ≤ b x y l) ∧
                        ∑ l, b x y l ≤ δ) ∧
                  ∀ (i : Fin m) (x y : X),
                    U i x y →
                      ∀ (S : Set (DPTheory.CausalDiscrepancy.Leaf X m)),
                        (∀ (a b : DPTheory.CausalDiscrepancy.Leaf X m),
                            (∀ j ≤ i, a j = b j) → (a ∈ S ↔ b ∈ S)) →
                          DPTheory.CausalDiscrepancy.mass (p x) S =
                            DPTheory.CausalDiscrepancy.mass (p y) S
```

### `DPTheory.CausalDiscrepancy.FiniteRisk.nearest` (`theorem`, L4803)

```lean
theorem DPTheory.CausalDiscrepancy.FiniteRisk.nearest :
∀ {X : Type} (f : X → ℝ) (s : Finset X),
  s.Nonempty →
    ∃ g, Measurable g ∧ (∀ (y : ℝ), ∃ i ∈ s, g y = f i) ∧ ∀ (y : ℝ), ∀ i ∈ s, |y - g y| ≤ |y - f i|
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

## 5. Index of Remaining Public Declarations (4)

| Line | Kind | Declaration |
|---:|---|---|
| L214 | `def` | `DPTheory.CausalDiscrepancy.M4` |
| L215 | `def` | `DPTheory.CausalDiscrepancy.M2` |
| L3682 | `def` | `DPTheory.CausalDiscrepancy.Peeling.measurableEquivFinSnoc` |
| L4213 | `def` | `DPTheory.CausalDiscrepancy.Correlated.takeHist` |
