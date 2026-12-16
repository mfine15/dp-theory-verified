# Kernel SpecAudit Ledger: `PublicAssistedShiftDP.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/PublicAssistedShiftDP.lean` |
| Module | `DPTheory.Papers.PublicAssistedShiftDP` |
| SHA-256 | `e17eac226ee67283acd90f298df893ff96a041e9310a009aeaecaec2bac203ad` |
| Line Count | 3,478 |
| Total Local Kernel Declarations | 472 |
| User-Visible Declarations | 240 (240 public, 0 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 0 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 74 / 74 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 3 |
| Negative-Control / Anti-Gaming Theorems | 5 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (85)

### `DPTheory.PublicAssistedShift.Law` (`structure`, L100)

```lean
structure DPTheory.PublicAssistedShift.Law : (X : Type) → [Fintype X] → Type where
  .w : {X : Type} → [inst : Fintype X] → DPTheory.PublicAssistedShift.Law X → X → ℝ
  .pos : ∀ {X : Type} [inst : Fintype X] (self : DPTheory.PublicAssistedShift.Law X) (x : X), 0 ≤ self.w x
  .total : ∀ {X : Type} [inst : Fintype X] (self : DPTheory.PublicAssistedShift.Law X), ∑ x, self.w x = 1
```

### `DPTheory.PublicAssistedShift.avg` (`def`, L105)

```lean
def DPTheory.PublicAssistedShift.avg :
{X : Type} → [inst : Fintype X] → DPTheory.PublicAssistedShift.Law X → (X → ℝ) → ℝ
:=
fun {X} [Fintype X] P f => ∑ x, P.w x * f x
```

### `DPTheory.PublicAssistedShift.iid` (`def`, L128)

```lean
def DPTheory.PublicAssistedShift.iid :
{X : Type} →
  [inst : Fintype X] →
    DPTheory.PublicAssistedShift.Law X → (n : ℕ) → DPTheory.PublicAssistedShift.Law (Fin n → X)
:=
fun {X} [Fintype X] P n => { w := fun s => ∏ j, P.w (s j), pos := ⋯, total := ⋯ }
```

### `DPTheory.PublicAssistedShift.ind` (`def`, L142)

```lean
def DPTheory.PublicAssistedShift.ind :
Prop → ℝ
:=
fun p => if p then 1 else 0
```

### `DPTheory.PublicAssistedShift.TV` (`def`, L156)

```lean
def DPTheory.PublicAssistedShift.TV :
{X : Type} →
  [inst : Fintype X] →
    DPTheory.PublicAssistedShift.Law X → DPTheory.PublicAssistedShift.Law X → ℝ → Prop
:=
fun {X} [Fintype X] P Q η =>
  ∀ (E : X → Prop),
    |(DPTheory.PublicAssistedShift.avg P fun x => DPTheory.PublicAssistedShift.ind (E x)) -
          DPTheory.PublicAssistedShift.avg Q fun x => DPTheory.PublicAssistedShift.ind (E x)| ≤
      η
```

### `DPTheory.PublicAssistedShift.Ratio` (`def`, L159)

```lean
def DPTheory.PublicAssistedShift.Ratio :
{X : Type} →
  [inst : Fintype X] →
    DPTheory.PublicAssistedShift.Law X → DPTheory.PublicAssistedShift.Law X → ℝ → Prop
:=
fun {X} [Fintype X] P Q M => ∀ (x : X), P.w x ≤ M * Q.w x
```

### `DPTheory.PublicAssistedShift.Chi` (`def`, L161)

```lean
def DPTheory.PublicAssistedShift.Chi :
{X : Type} →
  [inst : Fintype X] →
    DPTheory.PublicAssistedShift.Law X → DPTheory.PublicAssistedShift.Law X → ℝ → Prop
:=
fun {X} [Fintype X] P Q κ =>
  ∃ r,
    (∀ (x : X), P.w x = Q.w x * r x) ∧
      (DPTheory.PublicAssistedShift.avg Q fun x => (r x - 1) ^ 2) ≤ κ
```

### `DPTheory.PublicAssistedShift.law` (`def`, L216)

```lean
def DPTheory.PublicAssistedShift.law :
{I : Type} → [inst : Fintype I] → PMF I → DPTheory.PublicAssistedShift.Law I
:=
fun {I} [Fintype I] p => { w := fun i => (p i).toReal, pos := ⋯, total := ⋯ }
```

### `DPTheory.PublicAssistedShift.score` (`def`, L230)

```lean
def DPTheory.PublicAssistedShift.score :
{X I : Type} → {n : ℕ} → (I → X → Prop) → (Fin n → X) → I → ℝ
:=
fun {X I} {n} L s i => -∑ j, DPTheory.PublicAssistedShift.ind (L i (s j))
```

### `DPTheory.PublicAssistedShift.chooseEM` (`def`, L234)

```lean
def DPTheory.PublicAssistedShift.chooseEM :
{X I : Type} → [Fintype I] → {n : ℕ} → [Nonempty I] → (I → X → Prop) → ℝ → (Fin n → X) → PMF I
:=
fun {X I} [Fintype I] {n} [Nonempty I] L ε s =>
  DPTheory.expMechPMF (DPTheory.PublicAssistedShift.score L) 1 ε s
```

### `DPTheory.PublicAssistedShift.risk` (`def`, L281)

```lean
def DPTheory.PublicAssistedShift.risk :
{X : Type} → [inst : Fintype X] → DPTheory.PublicAssistedShift.Law X → (X → Prop) → ℝ
:=
fun {X} [Fintype X] P l =>
  DPTheory.PublicAssistedShift.avg P fun x => DPTheory.PublicAssistedShift.ind (l x)
```

### `DPTheory.PublicAssistedShift.marginal` (`def`, L369)

```lean
def DPTheory.PublicAssistedShift.marginal :
{X : Type} →
  [inst : Fintype X] →
    DPTheory.PublicAssistedShift.Law (X × Bool) → DPTheory.PublicAssistedShift.Law X
:=
fun {X} [Fintype X] D => { w := fun x => ∑ b, D.w (x, b), pos := ⋯, total := ⋯ }
```

### `DPTheory.PublicAssistedShift.err` (`def`, L378)

```lean
def DPTheory.PublicAssistedShift.err :
{X : Type} → (X → Bool) → X × Bool → Prop
:=
fun {X} c z => c z.1 ≠ z.2
```

### `DPTheory.PublicAssistedShift.Traces` (`abbrev`, L390)

```lean
abbrev DPTheory.PublicAssistedShift.Traces :
{X I : Type} → {m : ℕ} → (I → X → Bool) → (Fin m → X) → Set (Fin m → Bool)
:=
fun {X I} {m} C u => Set.range fun i j => C i (u j)
```

### `DPTheory.PublicAssistedShift.rep` (`def`, L393)

```lean
def DPTheory.PublicAssistedShift.rep :
{X I : Type} →
  {m : ℕ} → (C : I → X → Bool) → (u : Fin m → X) → ↑(DPTheory.PublicAssistedShift.Traces C u) → I
:=
fun {X I} {m} C u a => Exists.choose ⋯
```

### `DPTheory.PublicAssistedShift.coverLoss` (`def`, L395)

```lean
def DPTheory.PublicAssistedShift.coverLoss :
{X I : Type} →
  {m : ℕ} →
    (C : I → X → Bool) →
      (u : Fin m → X) → ↑(DPTheory.PublicAssistedShift.Traces C u) → X × Bool → Prop
:=
fun {X I} {m} C u a => DPTheory.PublicAssistedShift.err (C (DPTheory.PublicAssistedShift.rep C u a))
```

### `DPTheory.PublicAssistedShift.Transfer` (`def`, L404)

```lean
def DPTheory.PublicAssistedShift.Transfer :
{X : Type} →
  [inst : Fintype X] →
    DPTheory.PublicAssistedShift.Law X → DPTheory.PublicAssistedShift.Law X → ℝ → ℝ → Prop
:=
fun {X} [Fintype X] P Q τ a =>
  ∀ (E : X → Prop),
    DPTheory.PublicAssistedShift.risk Q E ≤ τ → DPTheory.PublicAssistedShift.risk P E ≤ a
```

### `DPTheory.PublicAssistedShift.joint` (`def`, L461)

```lean
def DPTheory.PublicAssistedShift.joint :
{I : Type} → PMF I → (I → PMF Bool) → PMF (I × Bool)
:=
fun {I} p q => p.bind fun i => PMF.map (fun b => (i, b)) (q i)
```

### `DPTheory.PublicAssistedShift.leftBlock` (`def`, L472)

```lean
def DPTheory.PublicAssistedShift.leftBlock :
{X : Type} → {n : ℕ} → (m : ℕ) → (Fin (n + m) → X) → Fin n → X
:=
fun {X} {n} m s j => s (Fin.castAdd m j)
```

### `DPTheory.PublicAssistedShift.rightBlock` (`def`, L473)

```lean
def DPTheory.PublicAssistedShift.rightBlock :
{X : Type} → {m : ℕ} → (n : ℕ) → (Fin (n + m) → X) → Fin m → X
:=
fun {X} {m} n s j => s (Fin.natAdd n j)
```

### `DPTheory.PublicAssistedShift.outside` (`def`, L495)

```lean
def DPTheory.PublicAssistedShift.outside :
{X I : Type} → (I → Bool → X → Bool) → I → X × Bool → Prop
:=
fun {X I} B i z => B i false z.1 = B i true z.1 ∧ DPTheory.PublicAssistedShift.err (B i false) z
```

### `DPTheory.PublicAssistedShift.inside` (`def`, L498)

```lean
def DPTheory.PublicAssistedShift.inside :
{X I : Type} → (I → Bool → X → Bool) → I → Bool → X × Bool → Prop
:=
fun {X I} B i b z => B i false z.1 ≠ B i true z.1 ∧ DPTheory.PublicAssistedShift.err (B i b) z
```

### `DPTheory.PublicAssistedShift.twoStage` (`def`, L501)

```lean
def DPTheory.PublicAssistedShift.twoStage :
{X I : Type} →
  [Fintype I] →
    [Nonempty I] → (I → Bool → X → Bool) → ℝ → (n m : ℕ) → (Fin (n + m) → X × Bool) → PMF (I × Bool)
:=
fun {X I} [Fintype I] [Nonempty I] B ε n m s =>
  DPTheory.PublicAssistedShift.joint
    (DPTheory.PublicAssistedShift.chooseEM (DPTheory.PublicAssistedShift.outside B) ε
      (DPTheory.PublicAssistedShift.leftBlock m s))
    fun i =>
    DPTheory.PublicAssistedShift.chooseEM (DPTheory.PublicAssistedShift.inside B i) ε
      (DPTheory.PublicAssistedShift.rightBlock n s)
```

### `DPTheory.PublicAssistedShift.twoFailure` (`def`, L564)

```lean
def DPTheory.PublicAssistedShift.twoFailure :
{X I : Type} →
  [inst : Fintype X] →
    [Fintype I] →
      [Nonempty I] →
        DPTheory.PublicAssistedShift.Law (X × Bool) → (I → Bool → X → Bool) → ℝ → ℕ → ℕ → ℝ → ℝ
:=
fun {X I} [Fintype X] [Fintype I] [Nonempty I] D B ε n m a =>
  DPTheory.PublicAssistedShift.avg (DPTheory.PublicAssistedShift.iid D n) fun s =>
    DPTheory.PublicAssistedShift.avg (DPTheory.PublicAssistedShift.iid D m) fun u =>
      DPTheory.PublicAssistedShift.risk
        (DPTheory.PublicAssistedShift.law
          (DPTheory.PublicAssistedShift.twoStage B ε n m (Fin.append s u)))
        fun ib =>
        a < DPTheory.PublicAssistedShift.risk D (DPTheory.PublicAssistedShift.err (B ib.1 ib.2))
```

### `DPTheory.PublicAssistedShift.empirical` (`def`, L658)

```lean
def DPTheory.PublicAssistedShift.empirical :
{X : Type} → {n : ℕ} → (Fin n → X) → (X → Prop) → ℝ
:=
fun {X} {n} s E => (∑ j, DPTheory.PublicAssistedShift.ind (E (s j))) / ↑n
```

### `DPTheory.PublicAssistedShift.coin` (`def`, L732)

```lean
def DPTheory.PublicAssistedShift.coin :
(p : ℝ) → p ∈ Set.Icc 0 1 → DPTheory.PublicAssistedShift.Law Bool
:=
fun p hp => { w := fun b => if b = true then p else 1 - p, pos := ⋯, total := ⋯ }
```

### `DPTheory.PublicAssistedShift.fair` (`def`, L737)

```lean
def DPTheory.PublicAssistedShift.fair :
DPTheory.PublicAssistedShift.Law Bool
:=
DPTheory.PublicAssistedShift.coin (1 / 2) DPTheory.PublicAssistedShift.fair._proof_1
```

### `DPTheory.PublicAssistedShift.Path` (`abbrev`, L739)

```lean
abbrev DPTheory.PublicAssistedShift.Path :
ℕ → Type
:=
fun d => Fin d → Bool
```

### `DPTheory.PublicAssistedShift.Predictable` (`def`, L741)

```lean
def DPTheory.PublicAssistedShift.Predictable :
{X : Type} → {d : ℕ} → (DPTheory.PublicAssistedShift.Path d → Fin d → X) → Prop
:=
fun {X} {d} node =>
  ∀ (s t : DPTheory.PublicAssistedShift.Path d) (j : Fin d),
    (∀ i < j, s i = t i) → node s j = node t j
```

### `DPTheory.PublicAssistedShift.mistakes` (`def`, L745)

```lean
def DPTheory.PublicAssistedShift.mistakes :
{X : Type} →
  {d : ℕ} →
    (DPTheory.PublicAssistedShift.Path d → Fin d → X) →
      (X → Bool) → DPTheory.PublicAssistedShift.Path d → DPTheory.PublicAssistedShift.Path d
:=
fun {X} {d} node h s i => decide (h (node s i) ≠ s i)
```

### `DPTheory.PublicAssistedShift.pathError` (`def`, L767)

```lean
def DPTheory.PublicAssistedShift.pathError :
{X : Type} →
  {d : ℕ} →
    ℝ →
      (DPTheory.PublicAssistedShift.Path d → Fin d → X) →
        (X → Bool) → DPTheory.PublicAssistedShift.Path d → ℝ
:=
fun {X} {d} p node h s =>
  p *
    DPTheory.PublicAssistedShift.empirical (DPTheory.PublicAssistedShift.mistakes node h s) fun x =>
      x = true
```

### `DPTheory.PublicAssistedShift.slack` (`def`, L805)

```lean
def DPTheory.PublicAssistedShift.slack :
ℕ → ℝ → ℝ → ℝ
:=
fun n ε δ => (∑ j ∈ Finset.range n, Real.exp (↑j * ε)) * δ
```

### `DPTheory.PublicAssistedShift.mix` (`def`, L827)

```lean
def DPTheory.PublicAssistedShift.mix :
{X : Type} →
  [inst : Fintype X] →
    DPTheory.PublicAssistedShift.Law X →
      X → (p : ℝ) → p ∈ Set.Icc 0 1 → DPTheory.PublicAssistedShift.Law X
:=
fun {X} [Fintype X] R x₀ p hp =>
  { w := fun x => p * R.w x + (1 - p) * DPTheory.PublicAssistedShift.ind (x = x₀), pos := ⋯,
    total := ⋯ }
```

### `DPTheory.PublicAssistedShift.pathLaw` (`def`, L890)

```lean
def DPTheory.PublicAssistedShift.pathLaw :
{X : Type} → [inst : Fintype X] → {d : ℕ} → 0 < d → (Fin d → X) → DPTheory.PublicAssistedShift.Law X
:=
fun {X} [Fintype X] {d} hd v =>
  { w := fun x => (∑ j, DPTheory.PublicAssistedShift.ind (v j = x)) / ↑d, pos := ⋯, total := ⋯ }
```

### `DPTheory.PublicAssistedShift.accuracy` (`def`, L903)

```lean
def DPTheory.PublicAssistedShift.accuracy :
{X I : Type} →
  [inst : Fintype X] →
    [Fintype I] →
      {n m : ℕ} →
        ((Fin m → X × Bool) → (Fin n → X × Bool) → PMF I) →
          (I → X → Bool) →
            (X → Bool) →
              DPTheory.PublicAssistedShift.Law X → DPTheory.PublicAssistedShift.Law X → ℝ → ℝ
:=
fun {X I} [Fintype X] [Fintype I] {n m} A decode C P Q α =>
  DPTheory.PublicAssistedShift.avg (DPTheory.PublicAssistedShift.iid Q m) fun u =>
    DPTheory.PublicAssistedShift.avg (DPTheory.PublicAssistedShift.iid P n) fun s =>
      DPTheory.PublicAssistedShift.risk
        (DPTheory.PublicAssistedShift.law (A (fun j => (u j, C (u j))) fun j => (s j, C (s j))))
        fun i => (DPTheory.PublicAssistedShift.risk P fun x => decode i x ≠ C x) ≤ α
```

### `DPTheory.PublicAssistedShift.Point` (`abbrev`, L1000)

```lean
abbrev DPTheory.PublicAssistedShift.Point :
ℕ → Type
:=
fun d => Option (DPTheory.PublicAssistedShift.Path d)
```

### `DPTheory.PublicAssistedShift.threshold` (`def`, L1002)

```lean
def DPTheory.PublicAssistedShift.threshold :
{d : ℕ} → DPTheory.PublicAssistedShift.Path d → DPTheory.PublicAssistedShift.Point d → Bool
:=
fun {d} s x =>
  match x with
  | none => false
  | some v => decide (∀ (j : Fin d), (∀ i < j, v i = s i) → v j = true → s j = true)
```

### `DPTheory.PublicAssistedShift.splitPoint` (`def`, L1007)

```lean
def DPTheory.PublicAssistedShift.splitPoint :
{d : ℕ} → DPTheory.PublicAssistedShift.Path d → Fin d → DPTheory.PublicAssistedShift.Point d
:=
fun {d} s j => some fun i => if i < j then s i else decide (i = j)
```

### `DPTheory.PublicAssistedShift.Learner` (`abbrev`, L1041)

```lean
abbrev DPTheory.PublicAssistedShift.Learner :
ℕ → ℕ → ℕ → Type → Type
:=
fun d m n I =>
  (Fin m → DPTheory.PublicAssistedShift.Point d × Bool) →
    (Fin n → DPTheory.PublicAssistedShift.Point d × Bool) → PMF I
```

### `DPTheory.PublicAssistedShift.Learns` (`def`, L1044)

```lean
def DPTheory.PublicAssistedShift.Learns :
{I : Type} →
  [Fintype I] →
    {n m d : ℕ} →
      DPTheory.PublicAssistedShift.Learner d m n I →
        (I → DPTheory.PublicAssistedShift.Point d → Bool) →
          ℝ →
            (DPTheory.PublicAssistedShift.Law (DPTheory.PublicAssistedShift.Point d) →
                DPTheory.PublicAssistedShift.Law (DPTheory.PublicAssistedShift.Point d) → Prop) →
              Prop
:=
fun {I} [Fintype I] {n m d} A decode α shift =>
  ∀ (s : DPTheory.PublicAssistedShift.Path d)
    (P Q : DPTheory.PublicAssistedShift.Law (DPTheory.PublicAssistedShift.Point d)),
    shift P Q →
      15 / 16 ≤
        DPTheory.PublicAssistedShift.accuracy A decode (DPTheory.PublicAssistedShift.threshold s) P
          Q α
```

### `DPTheory.PublicAssistedShift.anchored` (`def`, L1146)

```lean
def DPTheory.PublicAssistedShift.anchored :
{d : ℕ} → Unit → Bool → DPTheory.PublicAssistedShift.Point d → Bool
:=
fun {d} x b x_1 => Option.isSome x_1 && b
```

### `DPTheory.PublicAssistedShift.atom` (`def`, L1148)

```lean
def DPTheory.PublicAssistedShift.atom :
{X : Type} → [inst : Fintype X] → X → DPTheory.PublicAssistedShift.Law X
:=
fun {X} [Fintype X] x₀ =>
  { w := fun x => DPTheory.PublicAssistedShift.ind (x = x₀), pos := ⋯, total := ⋯ }
```

### `DPTheory.PublicAssistedShift.labeled` (`def`, L1153)

```lean
def DPTheory.PublicAssistedShift.labeled :
{X : Type} →
  [inst : Fintype X] →
    DPTheory.PublicAssistedShift.Law X → (X → Bool) → DPTheory.PublicAssistedShift.Law (X × Bool)
:=
fun {X} [Fintype X] P c =>
  { w := fun z => if z.2 = c z.1 then P.w z.1 else 0, pos := ⋯, total := ⋯ }
```

### `DPTheory.PublicAssistedShift.exactERM` (`def`, L1220)

```lean
def DPTheory.PublicAssistedShift.exactERM :
(Fin 1 → Unit × Bool) → Bool
:=
fun z => (z 0).2
```

### `DPTheory.PublicAssistedShift.readLabel` (`def`, L1266)

```lean
def DPTheory.PublicAssistedShift.readLabel :
(Fin 1 → Unit × Bool) → (Fin 0 → Unit × Bool) → PMF Bool
:=
fun u x => PMF.pure (u 0).2
```

### `DPTheory.PublicAssistedShift.unseen` (`def`, L1289)

```lean
def DPTheory.PublicAssistedShift.unseen :
{X : Type} → {l : ℕ} → (Fin l → X) → X → Prop
:=
fun {X} {l} u x => ∀ (j : Fin l), x ≠ u j
```

### `DPTheory.PublicAssistedShift.entropy` (`def`, L1411)

```lean
def DPTheory.PublicAssistedShift.entropy :
{X : Type} →
  [inst : Fintype X] → DPTheory.PublicAssistedShift.Law X → DPTheory.PublicAssistedShift.Law X → ℝ
:=
fun {X} [Fintype X] R W =>
  DPTheory.PublicAssistedShift.avg R fun x => Real.log (R.w x) - Real.log (W.w x)
```

### `DPTheory.PublicAssistedShift.normalizer` (`def`, L1427)

```lean
def DPTheory.PublicAssistedShift.normalizer :
{X : Type} → [inst : Fintype X] → DPTheory.PublicAssistedShift.Law X → (X → ℝ) → ℝ → ℝ
:=
fun {X} [Fintype X] W f t => DPTheory.PublicAssistedShift.avg W fun x => Real.exp (t * f x)
```

### `DPTheory.PublicAssistedShift.update` (`def`, L1441)

```lean
def DPTheory.PublicAssistedShift.update :
{X : Type} →
  [inst : Fintype X] →
    DPTheory.PublicAssistedShift.Law X → (X → ℝ) → ℝ → DPTheory.PublicAssistedShift.Law X
:=
fun {X} [Fintype X] W f t =>
  { w := fun x => W.w x * Real.exp (t * f x) / DPTheory.PublicAssistedShift.normalizer W f t,
    pos := ⋯, total := ⋯ }
```

### `DPTheory.PublicAssistedShift.uniform` (`def`, L1617)

```lean
def DPTheory.PublicAssistedShift.uniform :
{n : ℕ} → 0 < n → DPTheory.PublicAssistedShift.Law (Fin n)
:=
fun {n} hn => { w := fun x => 1 / ↑n, pos := ⋯, total := ⋯ }
```

### `DPTheory.PublicAssistedShift.Reference` (`def`, L1652)

```lean
def DPTheory.PublicAssistedShift.Reference :
{X I : Type} →
  [inst : Fintype X] →
    {n : ℕ} →
      DPTheory.PublicAssistedShift.Law X → (I → X → Prop) → 0 < n → ℝ → ℝ → (Fin n → X) → Prop
:=
fun {X I} [Fintype X] {n} P E hn a K u =>
  ∃ R,
    DPTheory.PublicAssistedShift.entropy R (DPTheory.PublicAssistedShift.uniform hn) ≤ K ∧
      ∀ (i : I),
        |(DPTheory.PublicAssistedShift.risk R fun j => E i (u j)) -
              DPTheory.PublicAssistedShift.risk P (E i)| ≤
          a
```

### `DPTheory.PublicAssistedShift.Copies` (`abbrev`, L1763)

```lean
abbrev DPTheory.PublicAssistedShift.Copies :
ℕ → ℕ → Type
:=
fun d l => Option (Fin d × DPTheory.PublicAssistedShift.Path l)
```

### `DPTheory.PublicAssistedShift.cuts` (`def`, L1767)

```lean
def DPTheory.PublicAssistedShift.cuts :
{d l : ℕ} →
  (Fin d → DPTheory.PublicAssistedShift.Path l) → DPTheory.PublicAssistedShift.Copies d l → Bool
:=
fun {d l} s x =>
  match x with
  | none => false
  | some (j, x) => DPTheory.PublicAssistedShift.threshold (s j) (some x)
```

### `DPTheory.PublicAssistedShift.branch` (`def`, L1771)

```lean
def DPTheory.PublicAssistedShift.branch :
{d l : ℕ} →
  Fin d → DPTheory.PublicAssistedShift.Path l → Fin l → DPTheory.PublicAssistedShift.Copies d l
:=
fun {d l} j s i => some (j, fun k => if k < i then s k else decide (k = i))
```

### `DPTheory.PublicAssistedShift.forest` (`def`, L1817)

```lean
def DPTheory.PublicAssistedShift.forest :
{d l : ℕ} →
  0 < d →
    0 < l →
      (Fin d → DPTheory.PublicAssistedShift.Path l) →
        DPTheory.PublicAssistedShift.Law (DPTheory.PublicAssistedShift.Copies d l)
:=
fun {d l} hd hl s =>
  {
    w := fun x =>
      (∑ j,
          (DPTheory.PublicAssistedShift.pathLaw hl (DPTheory.PublicAssistedShift.branch j (s j))).w
            x) /
        ↑d,
    pos := ⋯, total := ⋯ }
```

### `DPTheory.PublicAssistedShift.CopyAlg` (`abbrev`, L1852)

```lean
abbrev DPTheory.PublicAssistedShift.CopyAlg :
ℕ → ℕ → ℕ → ℕ → Type → Type
:=
fun d l m n I =>
  (Fin m → DPTheory.PublicAssistedShift.Copies d l × Bool) →
    (Fin n → DPTheory.PublicAssistedShift.Copies d l × Bool) → PMF I
```

### `DPTheory.PublicAssistedShift.CopyPAC` (`def`, L1855)

```lean
def DPTheory.PublicAssistedShift.CopyPAC :
{I : Type} →
  [Fintype I] →
    {n m d l : ℕ} →
      DPTheory.PublicAssistedShift.CopyAlg d l m n I →
        (I → DPTheory.PublicAssistedShift.Copies d l → Bool) →
          ℝ →
            (DPTheory.PublicAssistedShift.Law (DPTheory.PublicAssistedShift.Copies d l) →
                DPTheory.PublicAssistedShift.Law (DPTheory.PublicAssistedShift.Copies d l) → Prop) →
              Prop
:=
fun {I} [Fintype I] {n m d l} A dec α shift =>
  ∀ (s : Fin d → DPTheory.PublicAssistedShift.Path l)
    (P Q : DPTheory.PublicAssistedShift.Law (DPTheory.PublicAssistedShift.Copies d l)),
    shift P Q →
      15 / 16 ≤
        DPTheory.PublicAssistedShift.accuracy A dec (DPTheory.PublicAssistedShift.cuts s) P Q α
```

### `DPTheory.PublicAssistedShift.experiment` (`def`, L1859)

```lean
def DPTheory.PublicAssistedShift.experiment :
{I : Type} →
  [Fintype I] →
    {n m d l : ℕ} →
      DPTheory.PublicAssistedShift.CopyAlg d l m n I →
        (Fin d → DPTheory.PublicAssistedShift.Path l) →
          DPTheory.PublicAssistedShift.Law (DPTheory.PublicAssistedShift.Copies d l) →
            DPTheory.PublicAssistedShift.Law (DPTheory.PublicAssistedShift.Copies d l) →
              (I → Prop) → ℝ
:=
fun {I} [Fintype I] {n m d l} A s P Q E =>
  DPTheory.PublicAssistedShift.avg (DPTheory.PublicAssistedShift.iid Q m) fun u =>
    DPTheory.PublicAssistedShift.avg (DPTheory.PublicAssistedShift.iid P n) fun v =>
      DPTheory.PublicAssistedShift.risk
        (DPTheory.PublicAssistedShift.law
          (A (fun k => (u k, DPTheory.PublicAssistedShift.cuts s (u k))) fun k =>
            (v k, DPTheory.PublicAssistedShift.cuts s (v k))))
        E
```

### `DPTheory.PublicAssistedShift.onCopy` (`def`, L1864)

```lean
def DPTheory.PublicAssistedShift.onCopy :
{d l : ℕ} → Fin d → DPTheory.PublicAssistedShift.Copies d l → Prop
:=
fun {d l} j x => ∃ y, x = some (j, y)
```

### `DPTheory.PublicAssistedShift.tailCost` (`def`, L1968)

```lean
def DPTheory.PublicAssistedShift.tailCost :
ℕ → ℕ → ℝ → ℝ → ℝ → ℝ
:=
fun n l ε δ r =>
  Real.exp (↑n * ε) * (2 * Real.exp (-(↑l * (1 / 2 - r / 1) ^ 2 / 4))) +
    DPTheory.PublicAssistedShift.slack n ε δ
```

### `DPTheory.PublicAssistedShift.gap` (`def`, L2190)

```lean
def DPTheory.PublicAssistedShift.gap :
{X T : Type} → (T → X → Prop) → T → T → X → Prop
:=
fun {X T} A a b x => A b x ∧ ¬A a x
```

### `DPTheory.PublicAssistedShift.countCut` (`def`, L2265)

```lean
def DPTheory.PublicAssistedShift.countCut :
{X : Type} → {l : ℕ} → {T : Type} → (T → X → Prop) → (Fin l → X) → T → Fin (l + 1)
:=
fun {X} {l} {T} A u a => ⟨{i | A a (u i)}.card, ⋯⟩
```

### `DPTheory.PublicAssistedShift.code` (`def`, L2268)

```lean
def DPTheory.PublicAssistedShift.code :
{X : Type} →
  {d l : ℕ} → {T : Type} → (Fin d → T → X → Prop) → (Fin l → X) → (Fin d → T) → Fin d → Fin (l + 1)
:=
fun {X} {d l} {T} A u s j => DPTheory.PublicAssistedShift.countCut (A j) u (s j)
```

### `DPTheory.PublicAssistedShift.Codes` (`abbrev`, L2271)

```lean
abbrev DPTheory.PublicAssistedShift.Codes :
{X : Type} →
  {d l : ℕ} → {T : Type} → (Fin d → T → X → Prop) → (Fin l → X) → Set (Fin d → Fin (l + 1))
:=
fun {X} {d l} {T} A u => Set.range (DPTheory.PublicAssistedShift.code A u)
```

### `DPTheory.PublicAssistedShift.fiberCut` (`def`, L2273)

```lean
def DPTheory.PublicAssistedShift.fiberCut :
{X : Type} →
  {d l : ℕ} →
    {T : Type} →
      [Fintype T] →
        (A : Fin d → T → X → Prop) →
          (u : Fin l → X) → ↑(DPTheory.PublicAssistedShift.Codes A u) → Fin d → Finset T
:=
fun {X} {d l} {T} [Fintype T] A u c j =>
  {a | DPTheory.PublicAssistedShift.countCut (A j) u a = ↑c j}
```

### `DPTheory.PublicAssistedShift.ambiguous` (`def`, L2281)

```lean
def DPTheory.PublicAssistedShift.ambiguous :
{X : Type} →
  {d l : ℕ} →
    {T : Type} →
      [Fintype T] →
        [LinearOrder T] →
          (A : Fin d → T → X → Prop) →
            (u : Fin l → X) → ↑(DPTheory.PublicAssistedShift.Codes A u) → Fin d → X → Prop
:=
fun {X} {d l} {T} [Fintype T] [LinearOrder T] A u c j =>
  DPTheory.PublicAssistedShift.gap (A j) ((DPTheory.PublicAssistedShift.fiberCut A u c j).min' ⋯)
    ((DPTheory.PublicAssistedShift.fiberCut A u c j).max' ⋯)
```

### `DPTheory.PublicAssistedShift.model` (`def`, L2285)

```lean
def DPTheory.PublicAssistedShift.model :
{X : Type} →
  {d : ℕ} →
    {T : Type} →
      (Fin d → T → X → Prop) →
        (X → DPTheory.PublicAssistedShift.Path d → Bool) → (Fin d → T) → X → Bool
:=
fun {X} {d} {T} A f s x => f x fun j => decide (A j (s j) x)
```

### `DPTheory.PublicAssistedShift.envelope` (`def`, L2288)

```lean
def DPTheory.PublicAssistedShift.envelope :
{X : Type} →
  {d l : ℕ} →
    {T : Type} →
      [Fintype T] →
        [LinearOrder T] →
          (A : Fin d → T → X → Prop) →
            (X → DPTheory.PublicAssistedShift.Path d → Bool) →
              (u : Fin l → X) → ↑(DPTheory.PublicAssistedShift.Codes A u) → Bool → X → Bool
:=
fun {X} {d l} {T} [Fintype T] [LinearOrder T] A f u c b x =>
  if ∃ j, DPTheory.PublicAssistedShift.ambiguous A u c j x then b
  else DPTheory.PublicAssistedShift.model A f (Exists.choose ⋯) x
```

### `DPTheory.PublicAssistedShift.OrderedCuts` (`def`, L2294)

```lean
def DPTheory.PublicAssistedShift.OrderedCuts :
{X : Type} → {d : ℕ} → {T : Type} → [LinearOrder T] → (Fin d → T → X → Prop) → Prop
:=
fun {X} {d} {T} [LinearOrder T] A => ∀ (j : Fin d) (a b : T), a ≤ b → ∀ (x : X), A j a x → A j b x
```

### `DPTheory.PublicAssistedShift.Script` (`abbrev`, L2524)

```lean
abbrev DPTheory.PublicAssistedShift.Script :
Type → ℕ → Type
:=
fun I T => Fin T → Option (I × Bool)
```

### `DPTheory.PublicAssistedShift.direction` (`def`, L2527)

```lean
def DPTheory.PublicAssistedShift.direction :
{X I : Type} → {m : ℕ} → (I → X → Prop) → (Fin m → X) → Option (I × Bool) → Fin m → ℝ
:=
fun {X I} {m} E u b j =>
  match b with
  | none => 0
  | some (i, true) => DPTheory.PublicAssistedShift.ind (E i (u j))
  | some (i, false) => -DPTheory.PublicAssistedShift.ind (E i (u j))
```

### `DPTheory.PublicAssistedShift.iterateMW` (`def`, L2533)

```lean
def DPTheory.PublicAssistedShift.iterateMW :
{X I : Type} →
  {m : ℕ} →
    (I → X → Prop) →
      0 < m →
        (Fin m → X) → ℝ → (ℕ → Option (I × Bool)) → ℕ → DPTheory.PublicAssistedShift.Law (Fin m)
:=
fun {X I} {m} E hm u t b t_1 =>
  Nat.rec (DPTheory.PublicAssistedShift.uniform hm)
    (fun k W =>
      DPTheory.PublicAssistedShift.update W (DPTheory.PublicAssistedShift.direction E u (b k)) t)
    t_1
```

### `DPTheory.PublicAssistedShift.synth` (`def`, L2537)

```lean
def DPTheory.PublicAssistedShift.synth :
{X I : Type} →
  {m T : ℕ} →
    (I → X → Prop) →
      0 < m →
        (Fin m → X) →
          ℝ → DPTheory.PublicAssistedShift.Script I T → DPTheory.PublicAssistedShift.Law (Fin m)
:=
fun {X I} {m T} E hm u t b =>
  DPTheory.PublicAssistedShift.iterateMW E hm u t (fun i => if h : i < T then b ⟨i, h⟩ else none) T
```

### `DPTheory.PublicAssistedShift.ans` (`def`, L2541)

```lean
def DPTheory.PublicAssistedShift.ans :
{X I : Type} →
  {m : ℕ} → (I → X → Prop) → (Fin m → X) → DPTheory.PublicAssistedShift.Law (Fin m) → I → ℝ
:=
fun {X I} {m} E u W i => DPTheory.PublicAssistedShift.risk W fun j => E i (u j)
```

### `DPTheory.PublicAssistedShift.deviation` (`def`, L2595)

```lean
def DPTheory.PublicAssistedShift.deviation :
{X I : Type} →
  [Fintype I] →
    {n m : ℕ} →
      [Nonempty I] →
        (I → X → Prop) → (Fin m → X) → (Fin n → X) → DPTheory.PublicAssistedShift.Law (Fin m) → ℝ
:=
fun {X I} [Fintype I] {n m} [Nonempty I] E u s W =>
  Finset.univ.sup' ⋯ fun i =>
    |DPTheory.PublicAssistedShift.ans E u W i - DPTheory.PublicAssistedShift.empirical s (E i)|
```

### `DPTheory.PublicAssistedShift.utility` (`def`, L2598)

```lean
def DPTheory.PublicAssistedShift.utility :
{X I : Type} →
  [Fintype I] →
    {n m : ℕ} →
      [Nonempty I] →
        {T : ℕ} →
          (I → X → Prop) →
            0 < m → (Fin m → X) → ℝ → (Fin n → X) → DPTheory.PublicAssistedShift.Script I T → ℝ
:=
fun {X I} [Fintype I] {n m} [Nonempty I] {T} E hm u t s b =>
  -↑n * DPTheory.PublicAssistedShift.deviation E u s (DPTheory.PublicAssistedShift.synth E hm u t b)
```

### `DPTheory.PublicAssistedShift.pmw` (`def`, L2602)

```lean
def DPTheory.PublicAssistedShift.pmw :
{X I : Type} →
  [Fintype I] →
    {n m : ℕ} →
      [Nonempty I] →
        (I → X → Prop) →
          0 < m →
            (Fin m → X) →
              (T : ℕ) → ℝ → ℝ → (Fin n → X) → PMF (DPTheory.PublicAssistedShift.Script I T)
:=
fun {X I} [Fintype I] {n m} [Nonempty I] E hm u T t ε s =>
  DPTheory.expMechPMF (DPTheory.PublicAssistedShift.utility E hm u t) 1 ε s
```

### `DPTheory.PublicAssistedShift.scriptSpace` (`def`, L2631)

```lean
def DPTheory.PublicAssistedShift.scriptSpace :
{I : Type} → {T : ℕ} → MeasurableSpace (DPTheory.PublicAssistedShift.Script I T)
:=
fun {I} {T} => ⊤
```

### `DPTheory.PublicAssistedShift.releaseFailure` (`def`, L2702)

```lean
def DPTheory.PublicAssistedShift.releaseFailure :
{X I : Type} →
  [inst : Fintype X] →
    [Fintype I] →
      {m : ℕ} →
        [Nonempty I] →
          DPTheory.PublicAssistedShift.Law X →
            DPTheory.PublicAssistedShift.Law X → (I → X → Prop) → 0 < m → ℕ → ℕ → ℝ → ℝ → ℝ → ℝ
:=
fun {X I} [Fintype X] [Fintype I] {m} [Nonempty I] P Q E hm n T t ε α =>
  DPTheory.PublicAssistedShift.avg (DPTheory.PublicAssistedShift.iid Q m) fun u =>
    DPTheory.PublicAssistedShift.avg (DPTheory.PublicAssistedShift.iid P n) fun s =>
      DPTheory.PublicAssistedShift.risk
        (DPTheory.PublicAssistedShift.law (DPTheory.PublicAssistedShift.pmw E hm u T t ε s))
        fun b =>
        ∃ i,
          α <
              |DPTheory.PublicAssistedShift.ans E u (DPTheory.PublicAssistedShift.synth E hm u t b)
                    i -
                  DPTheory.PublicAssistedShift.risk P (E i)| ∨
            α <
              |DPTheory.PublicAssistedShift.ans E u (DPTheory.PublicAssistedShift.synth E hm u t b)
                    i -
                  DPTheory.PublicAssistedShift.empirical s (E i)|
```

### `DPTheory.PublicAssistedShift.cells` (`def`, L2796)

```lean
def DPTheory.PublicAssistedShift.cells :
Bool → Bool → Prop
:=
fun i x => x = i
```

### `DPTheory.PublicAssistedShift.copyCuts` (`def`, L2836)

```lean
def DPTheory.PublicAssistedShift.copyCuts :
(d l : ℕ) →
  Fin d → Lex (DPTheory.PublicAssistedShift.Path l) → DPTheory.PublicAssistedShift.Copies d l → Prop
:=
fun d l j a x => ∃ v, x = some (j, v) ∧ toLex v ≤ a
```

### `DPTheory.PublicAssistedShift.readCopy` (`def`, L2839)

```lean
def DPTheory.PublicAssistedShift.readCopy :
{d l : ℕ} → DPTheory.PublicAssistedShift.Copies d l → DPTheory.PublicAssistedShift.Path d → Bool
:=
fun {d l} x x_1 =>
  match x, x_1 with
  | none, x => false
  | some (j, snd), b => b j
```

### `DPTheory.PublicAssistedShift.boxCuts` (`def`, L2869)

```lean
def DPTheory.PublicAssistedShift.boxCuts :
(d N : ℕ) → Fin (d + d) → Fin N → (Fin d → Fin N) → Prop
:=
fun d N j a x => Fin.addCases (fun i => x i ≤ a) (fun i => a.rev ≤ x i) j
```

### `DPTheory.PublicAssistedShift.unlabeledAccuracy` (`def`, L3143)

```lean
def DPTheory.PublicAssistedShift.unlabeledAccuracy :
{X I : Type} →
  [inst : Fintype X] →
    [Fintype I] →
      {n m : ℕ} →
        ((Fin m → X) → (Fin n → X × Bool) → PMF I) →
          (I → X → Bool) →
            (X → Bool) →
              DPTheory.PublicAssistedShift.Law X → DPTheory.PublicAssistedShift.Law X → ℝ → ℝ
:=
fun {X I} [Fintype X] [Fintype I] {n m} A dec c P Q α =>
  DPTheory.PublicAssistedShift.avg (DPTheory.PublicAssistedShift.iid Q m) fun u =>
    DPTheory.PublicAssistedShift.avg (DPTheory.PublicAssistedShift.iid P n) fun s =>
      DPTheory.PublicAssistedShift.risk
        (DPTheory.PublicAssistedShift.law (A u fun i => (s i, c (s i)))) fun i =>
        (DPTheory.PublicAssistedShift.risk P fun x => dec i x ≠ c x) ≤ α
```

### `DPTheory.PublicAssistedShift.ShiftBudget` (`def`, L3226)

```lean
def DPTheory.PublicAssistedShift.ShiftBudget :
{X : Type} →
  [inst : Fintype X] →
    DPTheory.PublicAssistedShift.Law X → DPTheory.PublicAssistedShift.Law X → ℝ → ℝ → Prop
:=
fun {X} [Fintype X] P Q w a =>
  (∃ M, DPTheory.PublicAssistedShift.Ratio P Q M ∧ 1 ≤ M ∧ M * w ≤ a) ∨
    (∃ κ, DPTheory.PublicAssistedShift.Chi P Q κ ∧ 0 ≤ κ ∧ w + √(κ * w) ≤ a) ∨
      ∃ η, DPTheory.PublicAssistedShift.TV P Q η ∧ w + η ≤ a
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (20)

### `DPTheory.PublicAssistedShift.no_signal` (`theorem`, L912)

```lean
theorem DPTheory.PublicAssistedShift.no_signal :
∀ {X I : Type} [inst : Fintype X] [inst_1 : Fintype I] {n m : ℕ} {α ε δ q : ℝ}
  [inst_2 : MeasurableSpace I] [DiscreteMeasurableSpace I] [inst_4 : DecidableEq X]
  (A : (Fin m → X × Bool) → (Fin n → X × Bool) → PMF I),
  (∀ (u : Fin m → X × Bool),
      DPTheory.ProbApproxDP (fun s => (A u s).toMeasure) DPTheory.HammingAdj ε δ) →
    ∀ (decode : I → X → Bool) (C : X → Bool) (P R : DPTheory.PublicAssistedShift.Law X) (x₀ : X),
      C x₀ = false →
        ∀ (hq : q ∈ Set.Icc 0 1) (E : I → Prop),
          (∀ (i : I), (DPTheory.PublicAssistedShift.risk P fun x => decode i x ≠ C x) ≤ α → E i) →
            DPTheory.PublicAssistedShift.accuracy A decode C P
                (DPTheory.PublicAssistedShift.mix R x₀ q hq) α ≤
              1 - (1 - q) ^ m +
                (Real.exp (↑n * ε) *
                    DPTheory.PublicAssistedShift.risk
                      (DPTheory.PublicAssistedShift.law
                        (A (fun x => (x₀, false)) fun x => (x₀, false)))
                      E +
                  DPTheory.PublicAssistedShift.slack n ε δ)
```

### `DPTheory.PublicAssistedShift.tree_lower` (`theorem`, L964)

```lean
theorem DPTheory.PublicAssistedShift.tree_lower :
∀ {X I : Type} [inst : Fintype X] [inst_1 : Fintype I] {n m : ℕ} {α ε : ℝ} {d : ℕ} {δ p q : ℝ}
  [inst_2 : MeasurableSpace I] [DiscreteMeasurableSpace I] [inst_4 : DecidableEq X]
  (A : (Fin m → X × Bool) → (Fin n → X × Bool) → PMF I),
  (∀ (u : Fin m → X × Bool),
      DPTheory.ProbApproxDP (fun s => (A u s).toMeasure) DPTheory.HammingAdj ε δ) →
    ∀ (decode : I → X → Bool) (x₀ : X) (C : DPTheory.PublicAssistedShift.Path d → X → Bool)
      (node : DPTheory.PublicAssistedShift.Path d → Fin d → X),
      DPTheory.PublicAssistedShift.Predictable node →
        (∀ (s : DPTheory.PublicAssistedShift.Path d), C s x₀ = false) →
          (∀ (s : DPTheory.PublicAssistedShift.Path d) (j : Fin d), C s (node s j) = s j) →
            ∀ (hd : 0 < d) (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1),
              0 ≤ α →
                2 * α < p →
                  (DPTheory.PublicAssistedShift.avg
                      (DPTheory.PublicAssistedShift.iid DPTheory.PublicAssistedShift.fair d)
                      fun s =>
                      DPTheory.PublicAssistedShift.accuracy A decode (C s)
                        (DPTheory.PublicAssistedShift.mix
                          (DPTheory.PublicAssistedShift.pathLaw hd (node s)) x₀ p hp)
                        (DPTheory.PublicAssistedShift.mix
                          (DPTheory.PublicAssistedShift.pathLaw hd (node s)) x₀ q hq)
                        α) ≤
                    1 - (1 - q) ^ m +
                      (Real.exp (↑n * ε) * (2 * Real.exp (-(↑d * (1 / 2 - α / p) ^ 2 / 4))) +
                        DPTheory.PublicAssistedShift.slack n ε δ)
```

### `DPTheory.PublicAssistedShift.sample_barrier` (`theorem`, L1049)

```lean
theorem DPTheory.PublicAssistedShift.sample_barrier :
∀ {I : Type} [inst : Fintype I] {n m : ℕ} {α ε : ℝ} {d : ℕ} {δ p q : ℝ} [inst_1 : MeasurableSpace I]
  [DiscreteMeasurableSpace I] (A : DPTheory.PublicAssistedShift.Learner d m n I),
  (∀ (u : Fin m → DPTheory.PublicAssistedShift.Point d × Bool),
      DPTheory.ProbApproxDP (fun s => (A u s).toMeasure) DPTheory.HammingAdj ε δ) →
    ∀ (decode : I → DPTheory.PublicAssistedShift.Point d → Bool)
      (shift :
        DPTheory.PublicAssistedShift.Law (DPTheory.PublicAssistedShift.Point d) →
          DPTheory.PublicAssistedShift.Law (DPTheory.PublicAssistedShift.Point d) → Prop),
      DPTheory.PublicAssistedShift.Learns A decode α shift →
        0 < d →
          ∀ (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1),
            0 ≤ α →
              2 * α < p →
                Real.exp (↑n * ε) * (2 * Real.exp (-(↑d * (1 / 2 - α / p) ^ 2 / 4))) +
                      DPTheory.PublicAssistedShift.slack n ε δ ≤
                    7 / 16 →
                  (∀ (R : DPTheory.PublicAssistedShift.Law (DPTheory.PublicAssistedShift.Point d)),
                      R.w none = 0 →
                        shift (DPTheory.PublicAssistedShift.mix R none p hp)
                          (DPTheory.PublicAssistedShift.mix R none q hq)) →
                    1 / 2 ≤ ↑m * q
```

### `DPTheory.PublicAssistedShift.chi_lower` (`theorem`, L1086)

```lean
theorem DPTheory.PublicAssistedShift.chi_lower :
∀ {I : Type} [inst : Fintype I] {n m : ℕ} {κ α ε : ℝ} {d : ℕ} {δ : ℝ} [inst_1 : MeasurableSpace I]
  [DiscreteMeasurableSpace I] (A : DPTheory.PublicAssistedShift.Learner d m n I),
  (∀ (u : Fin m → DPTheory.PublicAssistedShift.Point d × Bool),
      DPTheory.ProbApproxDP (fun s => (A u s).toMeasure) DPTheory.HammingAdj ε δ) →
    ∀ (decode : I → DPTheory.PublicAssistedShift.Point d → Bool),
      0 ≤ κ →
        (DPTheory.PublicAssistedShift.Learns A decode α fun P Q =>
            DPTheory.PublicAssistedShift.Chi P Q κ) →
          0 < d →
            0 < α →
              4 * α ≤ 1 / 2 →
                Real.exp (↑n * ε) * (2 * Real.exp (-(↑d * (1 / 2 - α / (4 * α)) ^ 2 / 4))) +
                      DPTheory.PublicAssistedShift.slack n ε δ ≤
                    7 / 16 →
                  (4 * α + κ / 2) / (2 * (4 * α) ^ 2) ≤ ↑m
```

### `DPTheory.PublicAssistedShift.tv_lower` (`theorem`, L1107)

```lean
theorem DPTheory.PublicAssistedShift.tv_lower :
∀ {I : Type} [inst : Fintype I] {n m : ℕ} {η α ε : ℝ} {d : ℕ} {δ : ℝ} [inst_1 : MeasurableSpace I]
  [DiscreteMeasurableSpace I] (A : DPTheory.PublicAssistedShift.Learner d m n I),
  (∀ (u : Fin m → DPTheory.PublicAssistedShift.Point d × Bool),
      DPTheory.ProbApproxDP (fun s => (A u s).toMeasure) DPTheory.HammingAdj ε δ) →
    ∀ (decode : I → DPTheory.PublicAssistedShift.Point d → Bool),
      (DPTheory.PublicAssistedShift.Learns A decode α fun P Q =>
          DPTheory.PublicAssistedShift.TV P Q η) →
        0 < d →
          0 ≤ α →
            4 * α ≤ 1 →
              0 ≤ η →
                η < 2 * α →
                  Real.exp (↑n * ε) * (2 * Real.exp (-(↑d * (1 / 2 - α / (4 * α - η)) ^ 2 / 4))) +
                        DPTheory.PublicAssistedShift.slack n ε δ ≤
                      7 / 16 →
                    1 / (4 * (2 * α - η)) ≤ ↑m
```

### `DPTheory.PublicAssistedShift.shattered_barrier` (`theorem`, L1797)

```lean
theorem DPTheory.PublicAssistedShift.shattered_barrier :
∀ {X I : Type} [inst : Fintype X] [inst_1 : Fintype I] {n m : ℕ} {α ε : ℝ} {d : ℕ} {δ p q : ℝ}
  [inst_2 : MeasurableSpace I] [DiscreteMeasurableSpace I] [inst_4 : DecidableEq X]
  (A : (Fin m → X × Bool) → (Fin n → X × Bool) → PMF I),
  (∀ (u : Fin m → X × Bool),
      DPTheory.ProbApproxDP (fun s => (A u s).toMeasure) DPTheory.HammingAdj ε δ) →
    ∀ (decode : I → X → Bool) (x₀ : X) (v : Fin d → X),
      (∀ (i : Fin d), v i ≠ x₀) →
        ∀ (C : DPTheory.PublicAssistedShift.Path d → X → Bool),
          (∀ (s : DPTheory.PublicAssistedShift.Path d), C s x₀ = false) →
            (∀ (s : DPTheory.PublicAssistedShift.Path d) (i : Fin d), C s (v i) = s i) →
              0 < d →
                ∀ (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1),
                  0 ≤ α →
                    2 * α < p →
                      ∀
                        (shift :
                          DPTheory.PublicAssistedShift.Law X →
                            DPTheory.PublicAssistedShift.Law X → Prop),
                        (∀ (R : DPTheory.PublicAssistedShift.Law X),
                            R.w x₀ = 0 →
                              shift (DPTheory.PublicAssistedShift.mix R x₀ p hp)
                                (DPTheory.PublicAssistedShift.mix R x₀ q hq)) →
                          (∀ (s : DPTheory.PublicAssistedShift.Path d)
                              (P Q : DPTheory.PublicAssistedShift.Law X),
                              shift P Q →
                                15 / 16 ≤
                                  DPTheory.PublicAssistedShift.accuracy A decode (C s) P Q α) →
                            15 / 16 ≤
                              ↑m * q +
                                (Real.exp (↑n * ε) *
                                    (2 * Real.exp (-(↑d * (1 / 2 - α / p) ^ 2 / 4))) +
                                  DPTheory.PublicAssistedShift.slack n ε δ)
```

### `DPTheory.PublicAssistedShift.copy_signal` (`theorem`, L1870)

```lean
theorem DPTheory.PublicAssistedShift.copy_signal :
∀ {I : Type} [inst : Fintype I] {n m : ℕ} {α ε : ℝ} {d : ℕ} {δ p q : ℝ} [inst_1 : MeasurableSpace I]
  [DiscreteMeasurableSpace I] {l : ℕ} (A : DPTheory.PublicAssistedShift.CopyAlg d l m n I),
  (∀ (u : Fin m → DPTheory.PublicAssistedShift.Copies d l × Bool),
      DPTheory.ProbApproxDP (fun z => (A u z).toMeasure) DPTheory.HammingAdj ε δ) →
    ∀ (dec : I → DPTheory.PublicAssistedShift.Copies d l → Bool) (j : Fin d),
      0 < l →
        ∀
          (P Q :
            (Fin d → DPTheory.PublicAssistedShift.Path l) →
              DPTheory.PublicAssistedShift.Law (DPTheory.PublicAssistedShift.Copies d l)),
          (∀ (s : Fin d → DPTheory.PublicAssistedShift.Path l),
              DPTheory.PublicAssistedShift.risk (Q s) (DPTheory.PublicAssistedShift.onCopy j) ≤ q) →
            (∀ (s : Fin d → DPTheory.PublicAssistedShift.Path l)
                (t : DPTheory.PublicAssistedShift.Path l)
                (x : DPTheory.PublicAssistedShift.Copies d l),
                ¬DPTheory.PublicAssistedShift.onCopy j x →
                  (Q (Function.update s j t)).w x = (Q s).w x) →
              0 ≤ α →
                2 * α < p →
                  (DPTheory.PublicAssistedShift.avg
                      (DPTheory.PublicAssistedShift.iid
                        (DPTheory.PublicAssistedShift.iid DPTheory.PublicAssistedShift.fair l) d)
                      fun s =>
                      DPTheory.PublicAssistedShift.experiment A s (P s) (Q s) fun i =>
                        DPTheory.PublicAssistedShift.pathError p
                            (DPTheory.PublicAssistedShift.branch j) (dec i) (s j) ≤
                          α) ≤
                    ↑m * q +
                      (Real.exp (↑n * ε) * (2 * Real.exp (-(↑l * (1 / 2 - α / p) ^ 2 / 4))) +
                        DPTheory.PublicAssistedShift.slack n ε δ)
```

### `DPTheory.PublicAssistedShift.product_barrier` (`theorem`, L1975)

```lean
theorem DPTheory.PublicAssistedShift.product_barrier :
∀ {I : Type} [inst : Fintype I] {n m : ℕ} {α ε : ℝ} {d : ℕ} {δ q : ℝ} [inst_1 : MeasurableSpace I]
  [DiscreteMeasurableSpace I] {l : ℕ} (A : DPTheory.PublicAssistedShift.CopyAlg d l m n I),
  (∀ (u : Fin m → DPTheory.PublicAssistedShift.Copies d l × Bool),
      DPTheory.ProbApproxDP (fun z => (A u z).toMeasure) DPTheory.HammingAdj ε δ) →
    ∀ (dec : I → DPTheory.PublicAssistedShift.Copies d l → Bool) (hd : 0 < d) (hl : 0 < l)
      (hq : q ∈ Set.Icc 0 1)
      (P :
        (Fin d → DPTheory.PublicAssistedShift.Path l) →
          DPTheory.PublicAssistedShift.Law (DPTheory.PublicAssistedShift.Copies d l)),
      (∀ (s : Fin d → DPTheory.PublicAssistedShift.Path l),
          15 / 16 ≤
            DPTheory.PublicAssistedShift.accuracy A dec (DPTheory.PublicAssistedShift.cuts s) (P s)
              (DPTheory.PublicAssistedShift.mix (DPTheory.PublicAssistedShift.forest hd hl s) none q
                hq)
              α) →
        ∀ {r : ℝ},
          0 ≤ r →
            2 * r < 1 →
              DPTheory.PublicAssistedShift.tailCost n l ε δ r ≤ 1 / 16 →
                (∀ (s : Fin d → DPTheory.PublicAssistedShift.Path l) (i : I),
                    (DPTheory.PublicAssistedShift.risk (P s) fun x =>
                          dec i x ≠ DPTheory.PublicAssistedShift.cuts s x) ≤
                        α →
                      DPTheory.PublicAssistedShift.pathError 1
                            (DPTheory.PublicAssistedShift.branch ⟨0, hd⟩) (dec i) (s ⟨0, hd⟩) >
                          r →
                        ∑ j,
                            DPTheory.PublicAssistedShift.pathError 1
                              (DPTheory.PublicAssistedShift.branch j) (dec i) (s j) ≤
                          ↑d * (r / 2)) →
                  ↑d / 8 ≤ ↑m * q
```

### `DPTheory.PublicAssistedShift.copies_barrier` (`theorem`, L2050)

```lean
theorem DPTheory.PublicAssistedShift.copies_barrier :
∀ {I : Type} [inst : Fintype I] {n m : ℕ} {α ε : ℝ} {d : ℕ} {δ q : ℝ} [inst_1 : MeasurableSpace I]
  [DiscreteMeasurableSpace I] {l : ℕ} (A : DPTheory.PublicAssistedShift.CopyAlg d l m n I),
  (∀ (u : Fin m → DPTheory.PublicAssistedShift.Copies d l × Bool),
      DPTheory.ProbApproxDP (fun z => (A u z).toMeasure) DPTheory.HammingAdj ε δ) →
    ∀ (dec : I → DPTheory.PublicAssistedShift.Copies d l → Bool),
      0 < d →
        0 < l →
          ∀ (hp : 8 * α ∈ Set.Icc 0 1),
            0 < α →
              ∀ (hq : q ∈ Set.Icc 0 1),
                DPTheory.PublicAssistedShift.tailCost n l ε δ (1 / 4) ≤ 1 / 16 →
                  ∀
                    (shift :
                      DPTheory.PublicAssistedShift.Law (DPTheory.PublicAssistedShift.Copies d l) →
                        DPTheory.PublicAssistedShift.Law (DPTheory.PublicAssistedShift.Copies d l) →
                          Prop),
                    DPTheory.PublicAssistedShift.CopyPAC A dec α shift →
                      (∀
                          (R :
                            DPTheory.PublicAssistedShift.Law
                              (Option (Fin d × DPTheory.PublicAssistedShift.Path l))),
                          R.w none = 0 →
                            shift (DPTheory.PublicAssistedShift.mix R none (8 * α) hp)
                              (DPTheory.PublicAssistedShift.mix R none q hq)) →
                        ↑d / 8 ≤ ↑m * q
```

### `DPTheory.PublicAssistedShift.private_synthetic` (`theorem`, L2709)

```lean
theorem DPTheory.PublicAssistedShift.private_synthetic :
∀ {X I : Type} [inst : Fintype X] [inst_1 : Fintype I] {n m : ℕ} {α ε : ℝ} [inst_2 : Nonempty I]
  {δ : ℝ} {T : ℕ} {t a r g K : ℝ} [inst_3 : DecidableEq X]
  (P Q : DPTheory.PublicAssistedShift.Law X) (E : I → X → Prop) (hm : 0 < m),
  0 < n →
    0 < T →
      0 ≤ ε →
        0 ≤ δ →
          0 < t →
            t ≤ 1 →
              0 < r →
                r ≤ 2 →
                  K ≤ ↑T * t ^ 2 →
                    2 * t + a + 2 * r + g ≤ α →
                      (∀ (u : Fin m → X),
                          DPTheory.ProbApproxDP
                            (fun s => (DPTheory.PublicAssistedShift.pmw E hm u T t ε s).toMeasure)
                            DPTheory.HammingAdj ε δ) ∧
                        DPTheory.PublicAssistedShift.releaseFailure P Q E hm n T t ε α ≤
                          (DPTheory.PublicAssistedShift.risk (DPTheory.PublicAssistedShift.iid Q m)
                              fun u => ¬DPTheory.PublicAssistedShift.Reference P E hm a K u) +
                            (↑(Fintype.card I) * (2 * Real.exp (-(↑n * r ^ 2 / 4))) +
                              (2 * ↑(Fintype.card I) + 1) ^ T * Real.exp (-(↑n * ε * g / 2)))
```

### `DPTheory.PublicAssistedShift.ratio_pmw` (`theorem`, L2767)

```lean
theorem DPTheory.PublicAssistedShift.ratio_pmw :
∀ {X I : Type} [inst : Fintype X] [inst_1 : Fintype I] {n m : ℕ}
  {P Q : DPTheory.PublicAssistedShift.Law X} {M α ε : ℝ} [inst_2 : Nonempty I] {δ : ℝ} {T : ℕ}
  {t r g : ℝ} [inst_3 : DecidableEq X] (E : I → X → Prop),
  DPTheory.PublicAssistedShift.Ratio P Q M →
    1 ≤ M →
      ∀ (hm : 0 < m),
        0 < n →
          0 < T →
            0 ≤ ε →
              0 ≤ δ →
                0 < t →
                  t ≤ 1 →
                    0 < r →
                      r ≤ 2 →
                        0 < α →
                          α ≤ 1 →
                            Real.log (2 * M) ≤ ↑T * t ^ 2 →
                              2 * t + α / 8 + 2 * r + g ≤ α →
                                (∀ (u : Fin m → X),
                                    DPTheory.ProbApproxDP
                                      (fun s =>
                                        (DPTheory.PublicAssistedShift.pmw E hm u T t ε s).toMeasure)
                                      DPTheory.HammingAdj ε δ) ∧
                                  DPTheory.PublicAssistedShift.releaseFailure P Q E hm n T t ε α ≤
                                    (↑(Fintype.card I) + 1) *
                                        (2 * Real.exp (-(↑m * (α / 48) ^ 2 / (4 * M)))) +
                                      (↑(Fintype.card I) * (2 * Real.exp (-(↑n * r ^ 2 / 4))) +
                                        (2 * ↑(Fintype.card I) + 1) ^ T *
                                          Real.exp (-(↑n * ε * g / 2)))
```

### `DPTheory.PublicAssistedShift.chi_pmw` (`theorem`, L2782)

```lean
theorem DPTheory.PublicAssistedShift.chi_pmw :
∀ {X I : Type} [inst : Fintype X] [inst_1 : Fintype I] {n m : ℕ}
  {P Q : DPTheory.PublicAssistedShift.Law X} {κ α ε : ℝ} [inst_2 : Nonempty I] {δ : ℝ} {T : ℕ}
  {t r g : ℝ} [inst_3 : DecidableEq X] (E : I → X → Prop),
  DPTheory.PublicAssistedShift.Chi P Q κ →
    0 ≤ κ →
      ∀ (hm : 0 < m),
        0 < n →
          0 < T →
            0 ≤ ε →
              0 ≤ δ →
                0 < t →
                  t ≤ 1 →
                    0 < r →
                      r ≤ 2 →
                        0 < α →
                          α ≤ 1 →
                            Real.log (96 * (1 + κ) / α) ≤ ↑T * t ^ 2 →
                              2 * t + α / 8 + 2 * r + g ≤ α →
                                (∀ (u : Fin m → X),
                                    DPTheory.ProbApproxDP
                                      (fun s =>
                                        (DPTheory.PublicAssistedShift.pmw E hm u T t ε s).toMeasure)
                                      DPTheory.HammingAdj ε δ) ∧
                                  DPTheory.PublicAssistedShift.releaseFailure P Q E hm n T t ε α ≤
                                    (↑(Fintype.card I) + 1) *
                                        (2 * Real.exp (-(↑m * (α / 48) ^ 2 / (4 * (1 + κ))))) +
                                      (↑(Fintype.card I) * (2 * Real.exp (-(↑n * r ^ 2 / 4))) +
                                        (2 * ↑(Fintype.card I) + 1) ^ T *
                                          Real.exp (-(↑n * ε * g / 2)))
```

### `DPTheory.PublicAssistedShift.two_copy_upper` (`theorem`, L2915)

```lean
theorem DPTheory.PublicAssistedShift.two_copy_upper :
∀ {n m l u : ℕ},
  8192 ≤ u →
    u ≤ 16384 →
      ∀ (s : Fin 2 → DPTheory.PublicAssistedShift.Path l)
        (P Q : DPTheory.PublicAssistedShift.Law (DPTheory.PublicAssistedShift.Copies 2 l)),
        DPTheory.PublicAssistedShift.TV P Q (3 / 16) →
          65536 ≤ n →
            524288 ≤ m →
              (∀ (u_1 : Fin u → DPTheory.PublicAssistedShift.Copies 2 l),
                  DPTheory.ProbPureDP
                    (fun z =>
                      (DPTheory.PublicAssistedShift.twoStage
                          (DPTheory.PublicAssistedShift.envelope
                            (DPTheory.PublicAssistedShift.copyCuts 2 l)
                            DPTheory.PublicAssistedShift.readCopy u_1)
                          1 n m z).toMeasure)
                    DPTheory.HammingAdj 1) ∧
                (DPTheory.PublicAssistedShift.avg (DPTheory.PublicAssistedShift.iid Q u) fun u_1 =>
                    DPTheory.PublicAssistedShift.twoFailure
                      (DPTheory.PublicAssistedShift.labeled P (DPTheory.PublicAssistedShift.cuts s))
                      (DPTheory.PublicAssistedShift.envelope
                        (DPTheory.PublicAssistedShift.copyCuts 2 l)
                        DPTheory.PublicAssistedShift.readCopy u_1)
                      1 n m (1 / 8)) ≤
                  1 / 16
```

### `DPTheory.PublicAssistedShift.private_anchor` (`theorem`, L3003)

```lean
theorem DPTheory.PublicAssistedShift.private_anchor :
∀ {X I : Type} [inst : Fintype X] [inst_1 : Fintype I] {n m : ℕ} {α ε δ p : ℝ}
  [inst_2 : MeasurableSpace I] [DiscreteMeasurableSpace I] [inst_4 : DecidableEq X]
  (A : (Fin m → X × Bool) → (Fin n → X × Bool) → PMF I),
  (∀ (u : Fin m → X × Bool),
      DPTheory.ProbApproxDP (fun s => (A u s).toMeasure) DPTheory.HammingAdj ε δ) →
    ∀ (decode : I → X → Bool) (x₀ : X) (C : X → Bool),
      C x₀ = false →
        ∀ (R : DPTheory.PublicAssistedShift.Law X) (hp : p ∈ Set.Icc 0 1) (E : I → Prop),
          (∀ (i : I),
              (DPTheory.PublicAssistedShift.risk (DPTheory.PublicAssistedShift.mix R x₀ p hp)
                    fun x => decode i x ≠ C x) ≤
                  α →
                E i) →
            DPTheory.PublicAssistedShift.accuracy A decode C
                (DPTheory.PublicAssistedShift.mix R x₀ p hp) (DPTheory.PublicAssistedShift.atom x₀)
                α ≤
              Real.exp (↑n * (p * (Real.exp ε - 1))) *
                  DPTheory.PublicAssistedShift.risk
                    (DPTheory.PublicAssistedShift.law
                      (A (fun x => (x₀, false)) fun x => (x₀, false)))
                    E +
                DPTheory.PublicAssistedShift.slack n ε δ
```

### `DPTheory.PublicAssistedShift.off_support_private` (`theorem`, L3051)

```lean
theorem DPTheory.PublicAssistedShift.off_support_private :
∀ {X I : Type} [inst : Fintype X] [inst_1 : Fintype I] {n m : ℕ} {η α ε : ℝ} {d : ℕ} {δ : ℝ}
  [inst_2 : MeasurableSpace I] [DiscreteMeasurableSpace I] [inst_4 : DecidableEq X]
  (A : (Fin m → X × Bool) → (Fin n → X × Bool) → PMF I),
  (∀ (u : Fin m → X × Bool),
      DPTheory.ProbApproxDP (fun s => (A u s).toMeasure) DPTheory.HammingAdj ε δ) →
    ∀ (decode : I → X → Bool) (x₀ : X) (v : Fin d → X)
      (C : DPTheory.PublicAssistedShift.Path d → X → Bool),
      (∀ (s : DPTheory.PublicAssistedShift.Path d), C s x₀ = false) →
        (∀ (s : DPTheory.PublicAssistedShift.Path d) (i : Fin d), C s (v i) = s i) →
          0 < d →
            η ∈ Set.Icc 0 1 →
              0 ≤ α →
                2 * α < η →
                  (∀ (s : DPTheory.PublicAssistedShift.Path d)
                      (P Q : DPTheory.PublicAssistedShift.Law X),
                      DPTheory.PublicAssistedShift.TV P Q η →
                        15 / 16 ≤ DPTheory.PublicAssistedShift.accuracy A decode (C s) P Q α) →
                    15 / 16 ≤
                      Real.exp (↑n * (η * (Real.exp ε - 1))) *
                          (2 * Real.exp (-(↑d * (1 / 2 - α / η) ^ 2 / 4))) +
                        DPTheory.PublicAssistedShift.slack n ε δ
```

### `DPTheory.PublicAssistedShift.vc_private_lower` (`theorem`, L3083)

```lean
theorem DPTheory.PublicAssistedShift.vc_private_lower :
∀ {X I : Type} [inst : Fintype X] [inst_1 : Fintype I] {n m : ℕ} {η α ε : ℝ} {d : ℕ} {δ : ℝ}
  [inst_2 : MeasurableSpace I] [DiscreteMeasurableSpace I] [inst_4 : DecidableEq X] {J : Type}
  (C : J → X → Bool) (v : Fin (d + 1) → X),
  (∀ (s : DPTheory.PublicAssistedShift.Path (d + 1)), ∃ j, ∀ (i : Fin (d + 1)), C j (v i) = s i) →
    ∀ (A : (Fin m → X × Bool) → (Fin n → X × Bool) → PMF I),
      (∀ (u : Fin m → X × Bool),
          DPTheory.ProbApproxDP (fun s => (A u s).toMeasure) DPTheory.HammingAdj ε δ) →
        ∀ (decode : I → X → Bool),
          0 < d →
            η ∈ Set.Icc 0 1 →
              0 ≤ α →
                2 * α < η →
                  (∀ (j : J) (P Q : DPTheory.PublicAssistedShift.Law X),
                      DPTheory.PublicAssistedShift.TV P Q η →
                        15 / 16 ≤ DPTheory.PublicAssistedShift.accuracy A decode (C j) P Q α) →
                    15 / 16 ≤
                      Real.exp (↑n * (η * (Real.exp ε - 1))) *
                          (2 * Real.exp (-(↑d * (1 / 2 - α / η) ^ 2 / 4))) +
                        DPTheory.PublicAssistedShift.slack n ε δ
```

### `DPTheory.PublicAssistedShift.two_point_lower` (`theorem`, L3097)

```lean
theorem DPTheory.PublicAssistedShift.two_point_lower :
∀ {X I : Type} [inst : Fintype X] [inst_1 : Fintype I] {n m : ℕ} {η α ε δ : ℝ}
  [inst_2 : MeasurableSpace I] [DiscreteMeasurableSpace I] [inst_4 : DecidableEq X] {J : Type}
  (C : J → X → Bool) (x y : X),
  (∀ (b : Bool), ∃ j, C j x = false ∧ C j y = b) →
    ∀ (A : (Fin m → X × Bool) → (Fin n → X × Bool) → PMF I),
      (∀ (u : Fin m → X × Bool),
          DPTheory.ProbApproxDP (fun s => (A u s).toMeasure) DPTheory.HammingAdj ε δ) →
        ∀ (decode : I → X → Bool),
          η ∈ Set.Icc 0 1 →
            α < η →
              (∀ (j : J) (P Q : DPTheory.PublicAssistedShift.Law X),
                  DPTheory.PublicAssistedShift.TV P Q η →
                    15 / 16 ≤ DPTheory.PublicAssistedShift.accuracy A decode (C j) P Q α) →
                15 / 16 ≤
                  Real.exp (↑n * (η * (Real.exp ε - 1))) / 2 +
                    DPTheory.PublicAssistedShift.slack n ε δ
```

### `DPTheory.PublicAssistedShift.unlabeled_vc_lower` (`theorem`, L3155)

```lean
theorem DPTheory.PublicAssistedShift.unlabeled_vc_lower :
∀ {X I : Type} [inst : Fintype X] [inst_1 : Fintype I] {n m : ℕ} {α ε : ℝ} {d : ℕ} {δ : ℝ}
  [inst_2 : MeasurableSpace I] [DiscreteMeasurableSpace I] [inst_4 : DecidableEq X] {J : Type}
  (C : J → X → Bool) (v : Fin (d + 1) → X),
  (∀ (s : DPTheory.PublicAssistedShift.Path (d + 1)), ∃ j, ∀ (i : Fin (d + 1)), C j (v i) = s i) →
    ∀ (A : (Fin m → X) → (Fin n → X × Bool) → PMF I),
      (∀ (u : Fin m → X),
          DPTheory.ProbApproxDP (fun s => (A u s).toMeasure) DPTheory.HammingAdj ε δ) →
        ∀ (dec : I → X → Bool),
          0 < d →
            0 < α →
              4 * α ≤ 1 →
                (∀ (j : J) (P : DPTheory.PublicAssistedShift.Law X),
                    15 / 16 ≤ DPTheory.PublicAssistedShift.unlabeledAccuracy A dec (C j) P P α) →
                  15 / 16 ≤
                    Real.exp (↑n * (4 * α * (Real.exp ε - 1))) *
                        (2 * Real.exp (-(↑d * (1 / 2 - α / (4 * α)) ^ 2 / 4))) +
                      DPTheory.PublicAssistedShift.slack n ε δ
```

### `DPTheory.PublicAssistedShift.unified_shift_pac` (`theorem`, L3245)

```lean
theorem DPTheory.PublicAssistedShift.unified_shift_pac :
∀ {X : Type} [inst : Fintype X] {n m : ℕ} {Q : DPTheory.PublicAssistedShift.Law X} {τ α ε : ℝ}
  {d l k : ℕ} {g t v β : ℝ} {T : Type} [inst_1 : Fintype T] [inst_2 : Nonempty T]
  [inst_3 : LinearOrder T] [inst_4 : DecidableEq X] (A : Fin d → T → X → Prop),
  DPTheory.PublicAssistedShift.OrderedCuts A →
    ∀ (f : X → DPTheory.PublicAssistedShift.Path d → Bool) (s : Fin d → T)
      (D : DPTheory.PublicAssistedShift.Law (X × Bool)),
      0 < d →
        0 < τ →
          τ ≤ 1 →
            1 < ↑k * τ →
              0 < β →
                DPTheory.PublicAssistedShift.ShiftBudget (DPTheory.PublicAssistedShift.marginal D) Q
                    (↑d * (2 * τ)) (2 * α - 4 * g) →
                  0 < g →
                    0 < t →
                      t ≤ 1 / 4 →
                        t ≤ ε / 2 →
                          0 < v →
                            v ≤ 1 / 4 →
                              v ≤ ε / 2 →
                                8 * t *
                                      DPTheory.PublicAssistedShift.risk D
                                        (DPTheory.PublicAssistedShift.err
                                          (DPTheory.PublicAssistedShift.model A f s)) ≤
                                    g →
                                  4 * v * (2 * α - 4 * g) ≤ g →
                                    Real.log (3 * (↑d * ↑k) / β) ≤ ↑l * τ →
                                      Real.log (3 * (↑l + 1) ^ d / β) ≤ ↑n * (t * g / 2) →
                                        Real.log (3 * 2 / β) ≤ ↑m * (v * g / 2) →
                                          (∀ (u : Fin l → X),
                                              DPTheory.ProbPureDP
                                                (fun z =>
                                                  (DPTheory.PublicAssistedShift.twoStage
                                                      (DPTheory.PublicAssistedShift.envelope A f u)
                                                      ε n m z).toMeasure)
                                                DPTheory.HammingAdj ε) ∧
                                            (DPTheory.PublicAssistedShift.avg
                                                (DPTheory.PublicAssistedShift.iid Q l) fun u =>
                                                DPTheory.PublicAssistedShift.twoFailure D
                                                  (DPTheory.PublicAssistedShift.envelope A f u) ε n
                                                  m
                                                  (DPTheory.PublicAssistedShift.risk D
                                                      (DPTheory.PublicAssistedShift.err
                                                        (DPTheory.PublicAssistedShift.model A f
                                                          s)) +
                                                    α)) ≤
                                              β
```

### `DPTheory.PublicAssistedShift.finite_bracket_pac` (`theorem`, L3284)

```lean
theorem DPTheory.PublicAssistedShift.finite_bracket_pac :
∀ {X I : Type} [inst : Fintype X] [inst_1 : Fintype I] {n m : ℕ}
  {Q : DPTheory.PublicAssistedShift.Law X} {τ α ε : ℝ} [inst_2 : Nonempty I]
  [inst_3 : MeasurableSpace I] [DiscreteMeasurableSpace I] {l : ℕ} {g t v : ℝ}
  [inst_5 : DecidableEq X] (D : DPTheory.PublicAssistedShift.Law (X × Bool)) (c : X → Bool)
  (B : (Fin l → X) → I → Bool → X → Bool),
  DPTheory.PublicAssistedShift.ShiftBudget (DPTheory.PublicAssistedShift.marginal D) Q τ
      (2 * α - 4 * g) →
    0 < g →
      0 < t →
        t ≤ 1 / 4 →
          t ≤ ε / 2 →
            0 < v →
              v ≤ 1 / 4 →
                v ≤ ε / 2 →
                  8 * t * DPTheory.PublicAssistedShift.risk D (DPTheory.PublicAssistedShift.err c) ≤
                      g →
                    4 * v * (2 * α - 4 * g) ≤ g →
                      (∀ (u : Fin l → X),
                          DPTheory.ProbPureDP
                            (fun z =>
                              (DPTheory.PublicAssistedShift.twoStage (B u) ε n m z).toMeasure)
                            DPTheory.HammingAdj ε) ∧
                        (DPTheory.PublicAssistedShift.avg (DPTheory.PublicAssistedShift.iid Q l)
                            fun u =>
                            DPTheory.PublicAssistedShift.twoFailure D (B u) ε n m
                              (DPTheory.PublicAssistedShift.risk D
                                  (DPTheory.PublicAssistedShift.err c) +
                                α)) ≤
                          (DPTheory.PublicAssistedShift.risk (DPTheory.PublicAssistedShift.iid Q l)
                              fun u =>
                              ¬((∃ k,
                                    ∀ (x : X), B u k false x = B u k true x → c x = B u k false x) ∧
                                  ∀ (i : I),
                                    (DPTheory.PublicAssistedShift.risk Q fun x =>
                                        B u i false x ≠ B u i true x) ≤
                                      τ)) +
                            (↑(Fintype.card I) * Real.exp (-(↑n * (t * g / 2))) +
                              2 * Real.exp (-(↑m * (v * g / 2))))
```

## 3. Compiled Non-Vacuity Witnesses (3)

### `DPTheory.PublicAssistedShift.upper_witness` (`theorem`, L1176)

```lean
theorem DPTheory.PublicAssistedShift.upper_witness :
∀ {n d : ℕ} (s : DPTheory.PublicAssistedShift.Path d)
  (P : DPTheory.PublicAssistedShift.Law (DPTheory.PublicAssistedShift.Point d)),
  DPTheory.PublicAssistedShift.TV P (DPTheory.PublicAssistedShift.atom none) (3 / 16) →
    1048576 ≤ n →
      DPTheory.ProbPureDP
          (fun z =>
            (DPTheory.PublicAssistedShift.twoStage DPTheory.PublicAssistedShift.anchored 1 n n
                z).toMeasure)
          DPTheory.HammingAdj 1 ∧
        DPTheory.PublicAssistedShift.twoFailure
            (DPTheory.PublicAssistedShift.labeled P (DPTheory.PublicAssistedShift.threshold s))
            DPTheory.PublicAssistedShift.anchored 1 n n (1 / 8) ≤
          1 / 16
```

### `DPTheory.PublicAssistedShift.lower_witness` (`theorem`, L1201)

```lean
theorem DPTheory.PublicAssistedShift.lower_witness :
∀ {I : Type} [inst : Fintype I] {n m d : ℕ} [inst_1 : MeasurableSpace I] [DiscreteMeasurableSpace I]
  (A : DPTheory.PublicAssistedShift.Learner d m n I),
  (∀ (u : Fin m → DPTheory.PublicAssistedShift.Point d × Bool),
      DPTheory.ProbPureDP (fun s => (A u s).toMeasure) DPTheory.HammingAdj 1) →
    ∀ (decode : I → DPTheory.PublicAssistedShift.Point d → Bool),
      64 * (n + 8) ≤ d →
        ¬DPTheory.PublicAssistedShift.Learns A decode (1 / 8) fun P Q =>
            DPTheory.PublicAssistedShift.TV P Q (1 / 2)
```

### `DPTheory.PublicAssistedShift.pmw_witness` (`theorem`, L2798)

```lean
theorem DPTheory.PublicAssistedShift.pmw_witness :
∀ {n m T : ℕ} (b : Bool),
  1024 ≤ T →
    512 * T ≤ n →
      ∀ (hm : 0 < m),
        4194304 ≤ m →
          262144 ≤ n →
            (∀ (u : Fin m → Bool),
                DPTheory.ProbApproxDP
                  (fun s =>
                    (DPTheory.PublicAssistedShift.pmw DPTheory.PublicAssistedShift.cells hm u T
                        (1 / 16) 1 s).toMeasure)
                  DPTheory.HammingAdj 1 0) ∧
              DPTheory.PublicAssistedShift.releaseFailure (DPTheory.PublicAssistedShift.atom b)
                    DPTheory.PublicAssistedShift.fair DPTheory.PublicAssistedShift.cells hm n T
                    (1 / 16) 1 (1 / 4) ≤
                  1 / 16 ∧
                1 / 4 <
                  |DPTheory.PublicAssistedShift.risk DPTheory.PublicAssistedShift.fair
                        (DPTheory.PublicAssistedShift.cells true) -
                      DPTheory.PublicAssistedShift.risk (DPTheory.PublicAssistedShift.atom b)
                        (DPTheory.PublicAssistedShift.cells true)|
```

## 4. Negative-Control / Anti-Gaming Theorems (5)

### `DPTheory.PublicAssistedShift.zero_rejected` (`theorem`, L1214)

```lean
theorem DPTheory.PublicAssistedShift.zero_rejected :
∀ (ε δ : ℝ), ¬DPTheory.ProbApproxDP (fun x => 0) DPTheory.HammingAdj ε δ
```

### `DPTheory.PublicAssistedShift.erm_rejected` (`theorem`, L1222)

```lean
theorem DPTheory.PublicAssistedShift.erm_rejected :
∀ {δ : ℝ} (ε : ℝ),
  δ < 1 →
    ¬DPTheory.ProbApproxDP
        (fun z => MeasureTheory.Measure.dirac (DPTheory.PublicAssistedShift.exactERM z))
        DPTheory.HammingAdj ε δ
```

### `DPTheory.PublicAssistedShift.independent_rejected` (`theorem`, L1228)

```lean
theorem DPTheory.PublicAssistedShift.independent_rejected :
∀ (p : PMF Bool),
  ¬∀ (b : Bool),
      15 / 16 ≤
        DPTheory.PublicAssistedShift.risk (DPTheory.PublicAssistedShift.law p) fun x => x = b
```

### `DPTheory.PublicAssistedShift.labeled_counterexample` (`theorem`, L1240)

```lean
theorem DPTheory.PublicAssistedShift.labeled_counterexample :
∀ (P Q : DPTheory.PublicAssistedShift.Law Unit) (b : Bool),
  (∀ (y : Bool), ∃ c, (fun x => c) () = y) ∧
    (∀ (u : Fin 1 → Unit × Bool),
        DPTheory.ProbPureDP (fun x => MeasureTheory.Measure.dirac (u 0).2) DPTheory.HammingAdj 0) ∧
      (DPTheory.PublicAssistedShift.avg (DPTheory.PublicAssistedShift.iid Q 1) fun u =>
          DPTheory.PublicAssistedShift.risk P fun x => ((fun j => (u j, b)) 0).2 ≠ b) =
        0
```

### `DPTheory.PublicAssistedShift.two_copy_public_only_fails` (`theorem`, L3272)

```lean
theorem DPTheory.PublicAssistedShift.two_copy_public_only_fails :
∀ {I : Type} [inst : Fintype I] {n m : ℕ} [inst_1 : MeasurableSpace I] [DiscreteMeasurableSpace I]
  {l : ℕ},
  0 < l →
    ∀ (A : DPTheory.PublicAssistedShift.CopyAlg 2 l m n I),
      (∀ (u : Fin m → DPTheory.PublicAssistedShift.Copies 2 l × Bool),
          DPTheory.ProbPureDP (fun z => (A u z).toMeasure) DPTheory.HammingAdj 0) →
        ∀ (dec : I → DPTheory.PublicAssistedShift.Copies 2 l → Bool),
          ¬DPTheory.PublicAssistedShift.CopyPAC A dec (1 / 8) fun P Q =>
              DPTheory.PublicAssistedShift.TV P Q (3 / 16)
```

## 5. Index of Remaining Public Declarations (127)

| Line | Kind | Declaration |
|---:|---|---|
| L107 | `theorem` | `DPTheory.PublicAssistedShift.mono` |
| L111 | `theorem` | `DPTheory.PublicAssistedShift.const` |
| L114 | `theorem` | `DPTheory.PublicAssistedShift.add` |
| L118 | `theorem` | `DPTheory.PublicAssistedShift.scale` |
| L122 | `theorem` | `DPTheory.PublicAssistedShift.bound` |
| L125 | `theorem` | `DPTheory.PublicAssistedShift.nonneg` |
| L135 | `theorem` | `DPTheory.PublicAssistedShift.tensor` |
| L144 | `theorem` | `DPTheory.PublicAssistedShift.yes` |
| L145 | `theorem` | `DPTheory.PublicAssistedShift.no` |
| L147 | `theorem` | `DPTheory.PublicAssistedShift.markov` |
| L166 | `theorem` | `DPTheory.PublicAssistedShift.ratio_transfer` |
| L175 | `theorem` | `DPTheory.PublicAssistedShift.tv_transfer` |
| L179 | `theorem` | `DPTheory.PublicAssistedShift.chi_transfer` |
| L225 | `theorem` | `DPTheory.PublicAssistedShift.swap` |
| L238 | `theorem` | `DPTheory.PublicAssistedShift.privateEM` |
| L258 | `theorem` | `DPTheory.PublicAssistedShift.em_weight` |
| L283 | `theorem` | `DPTheory.PublicAssistedShift.mgf` |
| L297 | `def` | `DPTheory.PublicAssistedShift.failure` |
| L300 | `theorem` | `DPTheory.PublicAssistedShift.em_pac` |
| L322 | `theorem` | `DPTheory.PublicAssistedShift.risk_bounds` |
| L326 | `theorem` | `DPTheory.PublicAssistedShift.agnostic` |
| L337 | `theorem` | `DPTheory.PublicAssistedShift.miss` |
| L355 | `theorem` | `DPTheory.PublicAssistedShift.union_bound` |
| L374 | `theorem` | `DPTheory.PublicAssistedShift.proj` |
| L380 | `theorem` | `DPTheory.PublicAssistedShift.compare_error` |
| L399 | `theorem` | `DPTheory.PublicAssistedShift.cover_private` |
| L408 | `theorem` | `DPTheory.PublicAssistedShift.ratio_modulus` |
| L411 | `theorem` | `DPTheory.PublicAssistedShift.chi_modulus` |
| L415 | `theorem` | `DPTheory.PublicAssistedShift.tv_modulus` |
| L418 | `theorem` | `DPTheory.PublicAssistedShift.cover_pac` |
| L465 | `theorem` | `DPTheory.PublicAssistedShift.joint_atom` |
| L476 | `theorem` | `DPTheory.PublicAssistedShift.restrict_adj` |
| L484 | `theorem` | `DPTheory.PublicAssistedShift.split_adj` |
| L506 | `theorem` | `DPTheory.PublicAssistedShift.twoStage_private` |
| L524 | `theorem` | `DPTheory.PublicAssistedShift.endpoint_error` |
| L535 | `theorem` | `DPTheory.PublicAssistedShift.best_bit` |
| L553 | `theorem` | `DPTheory.PublicAssistedShift.joint_risk` |
| L558 | `theorem` | `DPTheory.PublicAssistedShift.exchange` |
| L569 | `theorem` | `DPTheory.PublicAssistedShift.twoStage_pac` |
| L621 | `theorem` | `DPTheory.PublicAssistedShift.upper_tail` |
| L660 | `theorem` | `DPTheory.PublicAssistedShift.concentration` |
| L692 | `theorem` | `DPTheory.PublicAssistedShift.public_synthetic` |
| L710 | `theorem` | `DPTheory.PublicAssistedShift.public_private` |
| L716 | `theorem` | `DPTheory.PublicAssistedShift.flag_markov` |
| L749 | `theorem` | `DPTheory.PublicAssistedShift.mistakes_injective` |
| L759 | `theorem` | `DPTheory.PublicAssistedShift.fair_invariant` |
| L771 | `theorem` | `DPTheory.PublicAssistedShift.hidden_tail` |
| L795 | `theorem` | `DPTheory.PublicAssistedShift.event_real` |
| L808 | `theorem` | `DPTheory.PublicAssistedShift.group_event` |
| L835 | `theorem` | `DPTheory.PublicAssistedShift.mix_avg` |
| L839 | `theorem` | `DPTheory.PublicAssistedShift.mix_tv` |
| L849 | `theorem` | `DPTheory.PublicAssistedShift.mix_ratio` |
| L856 | `theorem` | `DPTheory.PublicAssistedShift.mix_chi` |
| L877 | `theorem` | `DPTheory.PublicAssistedShift.chi_rate` |
| L897 | `theorem` | `DPTheory.PublicAssistedShift.path_avg` |
| L1010 | `theorem` | `DPTheory.PublicAssistedShift.split_predictable` |
| L1019 | `theorem` | `DPTheory.PublicAssistedShift.split_realized` |
| L1035 | `theorem` | `DPTheory.PublicAssistedShift.anchor_zero` |
| L1068 | `theorem` | `DPTheory.PublicAssistedShift.ratio_lower` |
| L1124 | `theorem` | `DPTheory.PublicAssistedShift.breakdown` |
| L1138 | `theorem` | `DPTheory.PublicAssistedShift.exp_eight` |
| L1158 | `theorem` | `DPTheory.PublicAssistedShift.marginal_labeled` |
| L1162 | `theorem` | `DPTheory.PublicAssistedShift.realizable` |
| L1168 | `theorem` | `DPTheory.PublicAssistedShift.nontrivial_thresholds` |
| L1251 | `theorem` | `DPTheory.PublicAssistedShift.off_support` |
| L1268 | `theorem` | `DPTheory.PublicAssistedShift.readLabel_exact` |
| L1291 | `def` | `DPTheory.PublicAssistedShift.brackets` |
| L1295 | `theorem` | `DPTheory.PublicAssistedShift.brackets_private` |
| L1299 | `theorem` | `DPTheory.PublicAssistedShift.unseen_tail` |
| L1323 | `theorem` | `DPTheory.PublicAssistedShift.brackets_pac` |
| L1369 | `theorem` | `DPTheory.PublicAssistedShift.truncation_bias` |
| L1414 | `theorem` | `DPTheory.PublicAssistedShift.entropy_nonneg` |
| L1430 | `theorem` | `DPTheory.PublicAssistedShift.normalizer_pos` |
| L1446 | `theorem` | `DPTheory.PublicAssistedShift.mw_progress` |
| L1477 | `theorem` | `DPTheory.PublicAssistedShift.mw_termination` |
| L1495 | `theorem` | `DPTheory.PublicAssistedShift.empirical_synthetic` |
| L1537 | `theorem` | `DPTheory.PublicAssistedShift.realizable_em` |
| L1552 | `theorem` | `DPTheory.PublicAssistedShift.variance_tail` |
| L1596 | `def` | `DPTheory.PublicAssistedShift.est` |
| L1598 | `theorem` | `DPTheory.PublicAssistedShift.variance_two_sided` |
| L1622 | `def` | `DPTheory.PublicAssistedShift.weights` |
| L1627 | `theorem` | `DPTheory.PublicAssistedShift.weights_entropy` |
| L1657 | `theorem` | `DPTheory.PublicAssistedShift.reweight` |
| L1715 | `theorem` | `DPTheory.PublicAssistedShift.chi_reference` |
| L1728 | `theorem` | `DPTheory.PublicAssistedShift.ratio_reference` |
| L1774 | `theorem` | `DPTheory.PublicAssistedShift.copies_shatter` |
| L1786 | `theorem` | `DPTheory.PublicAssistedShift.branch_predictable` |
| L1824 | `theorem` | `DPTheory.PublicAssistedShift.forest_avg` |
| L1831 | `theorem` | `DPTheory.PublicAssistedShift.resample` |
| L1938 | `theorem` | `DPTheory.PublicAssistedShift.forest_mass` |
| L1953 | `theorem` | `DPTheory.PublicAssistedShift.forest_same` |
| L2042 | `theorem` | `DPTheory.PublicAssistedShift.branch_error` |
| L2072 | `theorem` | `DPTheory.PublicAssistedShift.copies_ratio_lower` |
| L2090 | `theorem` | `DPTheory.PublicAssistedShift.copies_chi_lower` |
| L2109 | `def` | `DPTheory.PublicAssistedShift.boostedLaw` |
| L2116 | `theorem` | `DPTheory.PublicAssistedShift.boosted_avg` |
| L2122 | `theorem` | `DPTheory.PublicAssistedShift.copies_tv_lower` |
| L2166 | `theorem` | `DPTheory.PublicAssistedShift.copies_breakdown` |
| L2193 | `theorem` | `DPTheory.PublicAssistedShift.gap_mass` |
| L2208 | `theorem` | `DPTheory.PublicAssistedShift.chain_net` |
| L2277 | `theorem` | `DPTheory.PublicAssistedShift.fiber_nonempty` |
| L2298 | `theorem` | `DPTheory.PublicAssistedShift.envelopes_cover` |
| L2318 | `theorem` | `DPTheory.PublicAssistedShift.envelopes_width` |
| L2362 | `theorem` | `DPTheory.PublicAssistedShift.local_em` |
| L2374 | `theorem` | `DPTheory.PublicAssistedShift.fast_stages` |
| L2432 | `theorem` | `DPTheory.PublicAssistedShift.ordered_private` |
| L2440 | `theorem` | `DPTheory.PublicAssistedShift.code_size` |
| L2447 | `theorem` | `DPTheory.PublicAssistedShift.ordered_stages` |
| L2477 | `theorem` | `DPTheory.PublicAssistedShift.ordered_cover` |
| L2545 | `theorem` | `DPTheory.PublicAssistedShift.script_exists` |
| L2609 | `theorem` | `DPTheory.PublicAssistedShift.dev_change` |
| L2632 | `theorem` | `DPTheory.PublicAssistedShift.scriptSingleton` |
| L2635 | `theorem` | `DPTheory.PublicAssistedShift.pmw_private` |
| L2651 | `theorem` | `DPTheory.PublicAssistedShift.pmw_selection` |
| L2683 | `theorem` | `DPTheory.PublicAssistedShift.query_markov` |
| L2843 | `theorem` | `DPTheory.PublicAssistedShift.ordered_copies` |
| L2847 | `theorem` | `DPTheory.PublicAssistedShift.copies_model` |
| L2872 | `theorem` | `DPTheory.PublicAssistedShift.ordered_boxes` |
| L2878 | `theorem` | `DPTheory.PublicAssistedShift.box_model` |
| L2891 | `theorem` | `DPTheory.PublicAssistedShift.copies_vc_upper` |
| L2952 | `theorem` | `DPTheory.PublicAssistedShift.two_copy_lower` |
| L2970 | `theorem` | `DPTheory.PublicAssistedShift.distance_event` |
| L2990 | `theorem` | `DPTheory.PublicAssistedShift.atom_iid` |
| L3148 | `theorem` | `DPTheory.PublicAssistedShift.no_shift` |
| L3203 | `theorem` | `DPTheory.PublicAssistedShift.pure_depth_breakdown` |
| L3231 | `theorem` | `DPTheory.PublicAssistedShift.shift_budget` |
| L3238 | `theorem` | `DPTheory.PublicAssistedShift.log_tail` |
