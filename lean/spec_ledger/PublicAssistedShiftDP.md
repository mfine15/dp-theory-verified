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
| Headline Transitive Local Defs Included | 87 / 87 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 3 |
| Negative-Control / Anti-Gaming Theorems | 5 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (90)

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

### `DPTheory.PublicAssistedShift.failure` (`def`, L297)

```lean
def DPTheory.PublicAssistedShift.failure :
{X I : Type} →
  [inst : Fintype X] →
    [Fintype I] →
      [Nonempty I] → DPTheory.PublicAssistedShift.Law X → (I → X → Prop) → ℕ → ℝ → (I → Prop) → ℝ
:=
fun {X I} [Fintype X] [Fintype I] [Nonempty I] P L n ε bad =>
  DPTheory.PublicAssistedShift.avg (DPTheory.PublicAssistedShift.iid P n) fun s =>
    DPTheory.PublicAssistedShift.risk
      (DPTheory.PublicAssistedShift.law (DPTheory.PublicAssistedShift.chooseEM L ε s)) bad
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

### `DPTheory.PublicAssistedShift.brackets` (`def`, L1291)

```lean
def DPTheory.PublicAssistedShift.brackets :
{X I : Type} →
  {l : ℕ} →
    (C : I → X → Bool) →
      (u : Fin l → X) → ↑(DPTheory.PublicAssistedShift.Traces C u) → Bool → X → Bool
:=
fun {X I} {l} C u a b x =>
  if DPTheory.PublicAssistedShift.unseen u x then b
  else C (DPTheory.PublicAssistedShift.rep C u a) x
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

### `DPTheory.PublicAssistedShift.est` (`def`, L1596)

```lean
def DPTheory.PublicAssistedShift.est :
{X : Type} → {n : ℕ} → (Fin n → X) → (X → ℝ) → ℝ
:=
fun {X} {n} u f => (∑ j, f (u j)) / ↑n
```

### `DPTheory.PublicAssistedShift.uniform` (`def`, L1617)

```lean
def DPTheory.PublicAssistedShift.uniform :
{n : ℕ} → 0 < n → DPTheory.PublicAssistedShift.Law (Fin n)
:=
fun {n} hn => { w := fun x => 1 / ↑n, pos := ⋯, total := ⋯ }
```

### `DPTheory.PublicAssistedShift.weights` (`def`, L1622)

```lean
def DPTheory.PublicAssistedShift.weights :
{n : ℕ} →
  (w : Fin n → ℝ) →
    (∀ (j : Fin n), 0 ≤ w j) → 0 < ∑ j, w j → DPTheory.PublicAssistedShift.Law (Fin n)
:=
fun {n} w hw hs => { w := fun j => w j / ∑ k, w k, pos := ⋯, total := ⋯ }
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

### `DPTheory.PublicAssistedShift.boostedLaw` (`def`, L2109)

```lean
def DPTheory.PublicAssistedShift.boostedLaw :
{X : Type} →
  [inst : Fintype X] →
    {η q : ℝ} →
      DPTheory.PublicAssistedShift.Law X →
        DPTheory.PublicAssistedShift.Law X →
          X → 0 ≤ q → 0 ≤ η → q + η ≤ 1 → DPTheory.PublicAssistedShift.Law X
:=
fun {X} [Fintype X] {η q} F G x hq he h =>
  { w := fun y => q * F.w y + η * G.w y + (1 - (q + η)) * DPTheory.PublicAssistedShift.ind (y = x),
    pos := ⋯, total := ⋯ }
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

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (142)

### `DPTheory.PublicAssistedShift.mono` (`theorem`, L107)

```lean
theorem DPTheory.PublicAssistedShift.mono :
∀ {X : Type} [inst : Fintype X] (P : DPTheory.PublicAssistedShift.Law X) {f g : X → ℝ},
  (∀ (x : X), f x ≤ g x) →
    DPTheory.PublicAssistedShift.avg P f ≤ DPTheory.PublicAssistedShift.avg P g
```

### `DPTheory.PublicAssistedShift.const` (`theorem`, L111)

```lean
theorem DPTheory.PublicAssistedShift.const :
∀ {X : Type} [inst : Fintype X] (P : DPTheory.PublicAssistedShift.Law X) (a : ℝ),
  (DPTheory.PublicAssistedShift.avg P fun x => a) = a
```

### `DPTheory.PublicAssistedShift.add` (`theorem`, L114)

```lean
theorem DPTheory.PublicAssistedShift.add :
∀ {X : Type} [inst : Fintype X] (P : DPTheory.PublicAssistedShift.Law X) (f g : X → ℝ),
  (DPTheory.PublicAssistedShift.avg P fun x => f x + g x) =
    DPTheory.PublicAssistedShift.avg P f + DPTheory.PublicAssistedShift.avg P g
```

### `DPTheory.PublicAssistedShift.scale` (`theorem`, L118)

```lean
theorem DPTheory.PublicAssistedShift.scale :
∀ {X : Type} [inst : Fintype X] (P : DPTheory.PublicAssistedShift.Law X) (a : ℝ) (f : X → ℝ),
  (DPTheory.PublicAssistedShift.avg P fun x => a * f x) = a * DPTheory.PublicAssistedShift.avg P f
```

### `DPTheory.PublicAssistedShift.bound` (`theorem`, L122)

```lean
theorem DPTheory.PublicAssistedShift.bound :
∀ {X : Type} [inst : Fintype X] (P : DPTheory.PublicAssistedShift.Law X) {f : X → ℝ} {a : ℝ},
  (∀ (x : X), f x ≤ a) → DPTheory.PublicAssistedShift.avg P f ≤ a
```

### `DPTheory.PublicAssistedShift.nonneg` (`theorem`, L125)

```lean
theorem DPTheory.PublicAssistedShift.nonneg :
∀ {X : Type} [inst : Fintype X] (P : DPTheory.PublicAssistedShift.Law X) {f : X → ℝ},
  (∀ (x : X), 0 ≤ f x) → 0 ≤ DPTheory.PublicAssistedShift.avg P f
```

### `DPTheory.PublicAssistedShift.tensor` (`theorem`, L135)

```lean
theorem DPTheory.PublicAssistedShift.tensor :
∀ {X : Type} [inst : Fintype X] {n : ℕ} (P : DPTheory.PublicAssistedShift.Law X) (f : X → ℝ),
  (DPTheory.PublicAssistedShift.avg (DPTheory.PublicAssistedShift.iid P n) fun s => ∏ j, f (s j)) =
    DPTheory.PublicAssistedShift.avg P f ^ n
```

### `DPTheory.PublicAssistedShift.yes` (`theorem`, L144)

```lean
theorem DPTheory.PublicAssistedShift.yes :
∀ {p : Prop}, p → DPTheory.PublicAssistedShift.ind p = 1
```

### `DPTheory.PublicAssistedShift.no` (`theorem`, L145)

```lean
theorem DPTheory.PublicAssistedShift.no :
∀ {p : Prop}, ¬p → DPTheory.PublicAssistedShift.ind p = 0
```

### `DPTheory.PublicAssistedShift.markov` (`theorem`, L147)

```lean
theorem DPTheory.PublicAssistedShift.markov :
∀ {X : Type} [inst : Fintype X] (P : DPTheory.PublicAssistedShift.Law X) (f : X → ℝ),
  (∀ (x : X), 0 ≤ f x) →
    ∀ {t : ℝ},
      0 < t →
        (DPTheory.PublicAssistedShift.avg P fun x => DPTheory.PublicAssistedShift.ind (t ≤ f x)) ≤
          DPTheory.PublicAssistedShift.avg P f / t
```

### `DPTheory.PublicAssistedShift.ratio_transfer` (`theorem`, L166)

```lean
theorem DPTheory.PublicAssistedShift.ratio_transfer :
∀ {X : Type} [inst : Fintype X] {P Q : DPTheory.PublicAssistedShift.Law X} {M : ℝ},
  DPTheory.PublicAssistedShift.Ratio P Q M →
    ∀ (E : X → Prop),
      (DPTheory.PublicAssistedShift.avg P fun x => DPTheory.PublicAssistedShift.ind (E x)) ≤
        M * DPTheory.PublicAssistedShift.avg Q fun x => DPTheory.PublicAssistedShift.ind (E x)
```

### `DPTheory.PublicAssistedShift.tv_transfer` (`theorem`, L175)

```lean
theorem DPTheory.PublicAssistedShift.tv_transfer :
∀ {X : Type} [inst : Fintype X] {P Q : DPTheory.PublicAssistedShift.Law X} {η : ℝ},
  DPTheory.PublicAssistedShift.TV P Q η →
    ∀ (E : X → Prop),
      (DPTheory.PublicAssistedShift.avg P fun x => DPTheory.PublicAssistedShift.ind (E x)) ≤
        (DPTheory.PublicAssistedShift.avg Q fun x => DPTheory.PublicAssistedShift.ind (E x)) + η
```

### `DPTheory.PublicAssistedShift.chi_transfer` (`theorem`, L179)

```lean
theorem DPTheory.PublicAssistedShift.chi_transfer :
∀ {X : Type} [inst : Fintype X] {P Q : DPTheory.PublicAssistedShift.Law X} {κ : ℝ},
  DPTheory.PublicAssistedShift.Chi P Q κ →
    ∀ (E : X → Prop),
      (DPTheory.PublicAssistedShift.avg P fun x => DPTheory.PublicAssistedShift.ind (E x)) ≤
        (DPTheory.PublicAssistedShift.avg Q fun x => DPTheory.PublicAssistedShift.ind (E x)) +
          √(κ * DPTheory.PublicAssistedShift.avg Q fun x => DPTheory.PublicAssistedShift.ind (E x))
```

### `DPTheory.PublicAssistedShift.swap` (`theorem`, L225)

```lean
theorem DPTheory.PublicAssistedShift.swap :
∀ {X I : Type} [inst : Fintype X] [inst_1 : Fintype I] (P : DPTheory.PublicAssistedShift.Law X)
  (f : X → I → ℝ),
  (DPTheory.PublicAssistedShift.avg P fun x => ∑ i, f x i) =
    ∑ i, DPTheory.PublicAssistedShift.avg P fun x => f x i
```

### `DPTheory.PublicAssistedShift.privateEM` (`theorem`, L238)

```lean
theorem DPTheory.PublicAssistedShift.privateEM :
∀ {X I : Type} [inst : Fintype I] {n : ℕ} {ε : ℝ} [inst_1 : Nonempty I] [inst_2 : DecidableEq X]
  [inst_3 : MeasurableSpace I] [MeasurableSingletonClass I] (L : I → X → Prop),
  0 ≤ ε →
    DPTheory.ProbPureDP (fun s => (DPTheory.PublicAssistedShift.chooseEM L ε s).toMeasure)
      DPTheory.HammingAdj ε
```

### `DPTheory.PublicAssistedShift.em_weight` (`theorem`, L258)

```lean
theorem DPTheory.PublicAssistedShift.em_weight :
∀ {X I : Type} [inst : Fintype I] {n : ℕ} {ε : ℝ} [inst_1 : Nonempty I] (L : I → X → Prop)
  (s : Fin n → X) (i k : I) {t : ℝ},
  0 ≤ t →
    t ≤ ε / 2 →
      (DPTheory.PublicAssistedShift.law (DPTheory.PublicAssistedShift.chooseEM L ε s)).w i ≤
        ∏ j,
          Real.exp
            (t *
              (DPTheory.PublicAssistedShift.ind (L k (s j)) -
                DPTheory.PublicAssistedShift.ind (L i (s j))))
```

### `DPTheory.PublicAssistedShift.mgf` (`theorem`, L283)

```lean
theorem DPTheory.PublicAssistedShift.mgf :
∀ {X : Type} [inst : Fintype X] (P : DPTheory.PublicAssistedShift.Law X) (l k : X → Prop) {t : ℝ},
  0 ≤ t →
    t ≤ 1 →
      (DPTheory.PublicAssistedShift.avg P fun x =>
          Real.exp
            (t *
              (DPTheory.PublicAssistedShift.ind (k x) - DPTheory.PublicAssistedShift.ind (l x)))) ≤
        Real.exp
          ((t + t ^ 2) * DPTheory.PublicAssistedShift.risk P k +
            (t ^ 2 - t) * DPTheory.PublicAssistedShift.risk P l)
```

### `DPTheory.PublicAssistedShift.em_pac` (`theorem`, L300)

```lean
theorem DPTheory.PublicAssistedShift.em_pac :
∀ {X I : Type} [inst : Fintype X] [inst_1 : Fintype I] {n : ℕ} {ε : ℝ} [inst_2 : Nonempty I]
  (P : DPTheory.PublicAssistedShift.Law X) (L : I → X → Prop) (k : I) (bad : I → Prop) {t r : ℝ},
  0 ≤ t →
    t ≤ 1 →
      t ≤ ε / 2 →
        (∀ (i : I),
            bad i →
              (t + t ^ 2) * DPTheory.PublicAssistedShift.risk P (L k) +
                  (t ^ 2 - t) * DPTheory.PublicAssistedShift.risk P (L i) ≤
                -r) →
          DPTheory.PublicAssistedShift.failure P L n ε bad ≤
            ↑(Fintype.card I) * Real.exp (-(↑n * r))
```

### `DPTheory.PublicAssistedShift.risk_bounds` (`theorem`, L322)

```lean
theorem DPTheory.PublicAssistedShift.risk_bounds :
∀ {X : Type} [inst : Fintype X] (P : DPTheory.PublicAssistedShift.Law X) (l : X → Prop),
  0 ≤ DPTheory.PublicAssistedShift.risk P l ∧ DPTheory.PublicAssistedShift.risk P l ≤ 1
```

### `DPTheory.PublicAssistedShift.agnostic` (`theorem`, L326)

```lean
theorem DPTheory.PublicAssistedShift.agnostic :
∀ {X I : Type} [inst : Fintype X] [inst_1 : Fintype I] {n : ℕ} {ε : ℝ} [inst_2 : Nonempty I]
  (P : DPTheory.PublicAssistedShift.Law X) (L : I → X → Prop) (k : I) (bad : I → Prop) {t g : ℝ},
  0 ≤ t →
    t ≤ 1 →
      t ≤ ε / 2 →
        4 * t ≤ g →
          (∀ (i : I),
              bad i →
                DPTheory.PublicAssistedShift.risk P (L k) + g ≤
                  DPTheory.PublicAssistedShift.risk P (L i)) →
            DPTheory.PublicAssistedShift.failure P L n ε bad ≤
              ↑(Fintype.card I) * Real.exp (-(↑n * (t * g / 2)))
```

### `DPTheory.PublicAssistedShift.miss` (`theorem`, L337)

```lean
theorem DPTheory.PublicAssistedShift.miss :
∀ {X : Type} [inst : Fintype X] {m : ℕ} (Q : DPTheory.PublicAssistedShift.Law X) (E : X → Prop),
  (DPTheory.PublicAssistedShift.risk (DPTheory.PublicAssistedShift.iid Q m) fun u =>
      ∀ (j : Fin m), ¬E (u j)) =
    (1 - DPTheory.PublicAssistedShift.risk Q E) ^ m
```

### `DPTheory.PublicAssistedShift.union_bound` (`theorem`, L355)

```lean
theorem DPTheory.PublicAssistedShift.union_bound :
∀ {X I : Type} [inst : Fintype X] [inst_1 : Fintype I] (P : DPTheory.PublicAssistedShift.Law X)
  (E : I → X → Prop),
  (DPTheory.PublicAssistedShift.risk P fun x => ∃ i, E i x) ≤
    ∑ i, DPTheory.PublicAssistedShift.risk P (E i)
```

### `DPTheory.PublicAssistedShift.proj` (`theorem`, L374)

```lean
theorem DPTheory.PublicAssistedShift.proj :
∀ {X : Type} [inst : Fintype X] (D : DPTheory.PublicAssistedShift.Law (X × Bool)) (E : X → Prop),
  (DPTheory.PublicAssistedShift.risk D fun z => E z.1) =
    DPTheory.PublicAssistedShift.risk (DPTheory.PublicAssistedShift.marginal D) E
```

### `DPTheory.PublicAssistedShift.compare_error` (`theorem`, L380)

```lean
theorem DPTheory.PublicAssistedShift.compare_error :
∀ {X : Type} [inst : Fintype X] (D : DPTheory.PublicAssistedShift.Law (X × Bool)) (h c : X → Bool),
  DPTheory.PublicAssistedShift.risk D (DPTheory.PublicAssistedShift.err h) ≤
    DPTheory.PublicAssistedShift.risk D (DPTheory.PublicAssistedShift.err c) +
      DPTheory.PublicAssistedShift.risk (DPTheory.PublicAssistedShift.marginal D) fun x => h x ≠ c x
```

### `DPTheory.PublicAssistedShift.cover_private` (`theorem`, L399)

```lean
theorem DPTheory.PublicAssistedShift.cover_private :
∀ {X I : Type} [inst : Fintype I] {n m : ℕ} {ε : ℝ} [inst_1 : Nonempty I] [inst_2 : DecidableEq X]
  (C : I → X → Bool) (u : Fin m → X),
  0 ≤ ε →
    DPTheory.ProbPureDP
      (fun s =>
        (DPTheory.PublicAssistedShift.chooseEM (DPTheory.PublicAssistedShift.coverLoss C u) ε
            s).toMeasure)
      DPTheory.HammingAdj ε
```

### `DPTheory.PublicAssistedShift.ratio_modulus` (`theorem`, L408)

```lean
theorem DPTheory.PublicAssistedShift.ratio_modulus :
∀ {X : Type} [inst : Fintype X] {P Q : DPTheory.PublicAssistedShift.Law X} {M τ : ℝ},
  DPTheory.PublicAssistedShift.Ratio P Q M →
    0 ≤ M → DPTheory.PublicAssistedShift.Transfer P Q τ (M * τ)
```

### `DPTheory.PublicAssistedShift.chi_modulus` (`theorem`, L411)

```lean
theorem DPTheory.PublicAssistedShift.chi_modulus :
∀ {X : Type} [inst : Fintype X] {P Q : DPTheory.PublicAssistedShift.Law X} {κ τ : ℝ},
  DPTheory.PublicAssistedShift.Chi P Q κ →
    0 ≤ κ → DPTheory.PublicAssistedShift.Transfer P Q τ (τ + √(κ * τ))
```

### `DPTheory.PublicAssistedShift.tv_modulus` (`theorem`, L415)

```lean
theorem DPTheory.PublicAssistedShift.tv_modulus :
∀ {X : Type} [inst : Fintype X] {P Q : DPTheory.PublicAssistedShift.Law X} {η τ : ℝ},
  DPTheory.PublicAssistedShift.TV P Q η → DPTheory.PublicAssistedShift.Transfer P Q τ (τ + η)
```

### `DPTheory.PublicAssistedShift.cover_pac` (`theorem`, L418)

```lean
theorem DPTheory.PublicAssistedShift.cover_pac :
∀ {X I : Type} [inst : Fintype X] [inst_1 : Fintype I] {n m : ℕ}
  {Q : DPTheory.PublicAssistedShift.Law X} {τ ε : ℝ} [inst_2 : Nonempty I] (C : I → X → Bool)
  (c : I) (D : DPTheory.PublicAssistedShift.Law (X × Bool)) {a t g : ℝ},
  DPTheory.PublicAssistedShift.Transfer (DPTheory.PublicAssistedShift.marginal D) Q τ a →
    0 ≤ t →
      t ≤ 1 →
        t ≤ ε / 2 →
          4 * t ≤ g →
            τ ≤ 1 →
              (DPTheory.PublicAssistedShift.avg (DPTheory.PublicAssistedShift.iid Q m) fun u =>
                  DPTheory.PublicAssistedShift.failure D
                    (DPTheory.PublicAssistedShift.coverLoss C u) n ε fun i =>
                    DPTheory.PublicAssistedShift.risk D (DPTheory.PublicAssistedShift.err (C c)) +
                          a +
                        g <
                      DPTheory.PublicAssistedShift.risk D
                        (DPTheory.PublicAssistedShift.coverLoss C u i)) ≤
                ↑(Fintype.card I) * (1 - τ) ^ m + ↑(Fintype.card I) * Real.exp (-(↑n * (t * g / 2)))
```

### `DPTheory.PublicAssistedShift.joint_atom` (`theorem`, L465)

```lean
theorem DPTheory.PublicAssistedShift.joint_atom :
∀ {I : Type} (p : PMF I) (q : I → PMF Bool) (i : I) (b : Bool),
  (DPTheory.PublicAssistedShift.joint p q) (i, b) = p i * (q i) b
```

### `DPTheory.PublicAssistedShift.restrict_adj` (`theorem`, L476)

```lean
theorem DPTheory.PublicAssistedShift.restrict_adj :
∀ {X : Type} {n m : ℕ} [inst : DecidableEq X] {s t : Fin n → X},
  DPTheory.HammingAdj s t →
    ∀ {f : Fin m → Fin n},
      Function.Injective f → DPTheory.HammingAdj (fun i => s (f i)) fun i => t (f i)
```

### `DPTheory.PublicAssistedShift.split_adj` (`theorem`, L484)

```lean
theorem DPTheory.PublicAssistedShift.split_adj :
∀ {X : Type} {n m : ℕ} [inst : DecidableEq X] {s t : Fin (n + m) → X},
  DPTheory.HammingAdj s t →
    DPTheory.PublicAssistedShift.leftBlock m s = DPTheory.PublicAssistedShift.leftBlock m t ∨
      DPTheory.PublicAssistedShift.rightBlock n s = DPTheory.PublicAssistedShift.rightBlock n t
```

### `DPTheory.PublicAssistedShift.twoStage_private` (`theorem`, L506)

```lean
theorem DPTheory.PublicAssistedShift.twoStage_private :
∀ {X I : Type} [inst : Fintype I] {n m : ℕ} {ε : ℝ} [inst_1 : Nonempty I] [inst_2 : DecidableEq X]
  [inst_3 : MeasurableSpace I] [DiscreteMeasurableSpace I] (B : I → Bool → X → Bool),
  0 ≤ ε →
    DPTheory.ProbPureDP (fun s => (DPTheory.PublicAssistedShift.twoStage B ε n m s).toMeasure)
      DPTheory.HammingAdj ε
```

### `DPTheory.PublicAssistedShift.endpoint_error` (`theorem`, L524)

```lean
theorem DPTheory.PublicAssistedShift.endpoint_error :
∀ {X I : Type} [inst : Fintype X] (D : DPTheory.PublicAssistedShift.Law (X × Bool))
  (B : I → Bool → X → Bool) (i : I) (b : Bool),
  DPTheory.PublicAssistedShift.risk D (DPTheory.PublicAssistedShift.err (B i b)) =
    DPTheory.PublicAssistedShift.risk D (DPTheory.PublicAssistedShift.outside B i) +
      DPTheory.PublicAssistedShift.risk D (DPTheory.PublicAssistedShift.inside B i b)
```

### `DPTheory.PublicAssistedShift.best_bit` (`theorem`, L535)

```lean
theorem DPTheory.PublicAssistedShift.best_bit :
∀ {X I : Type} [inst : Fintype X] {Q : DPTheory.PublicAssistedShift.Law X} {η τ : ℝ}
  (D : DPTheory.PublicAssistedShift.Law (X × Bool)) (B : I → Bool → X → Bool) (i : I),
  DPTheory.PublicAssistedShift.TV (DPTheory.PublicAssistedShift.marginal D) Q η →
    (DPTheory.PublicAssistedShift.risk Q fun x => B i false x ≠ B i true x) ≤ τ →
      ∃ b,
        DPTheory.PublicAssistedShift.risk D (DPTheory.PublicAssistedShift.inside B i b) ≤
          (τ + η) / 2
```

### `DPTheory.PublicAssistedShift.joint_risk` (`theorem`, L553)

```lean
theorem DPTheory.PublicAssistedShift.joint_risk :
∀ {I : Type} [inst : Fintype I] (p : PMF I) (q : I → PMF Bool) (bad : I × Bool → Prop),
  DPTheory.PublicAssistedShift.risk
      (DPTheory.PublicAssistedShift.law (DPTheory.PublicAssistedShift.joint p q)) bad =
    DPTheory.PublicAssistedShift.avg (DPTheory.PublicAssistedShift.law p) fun i =>
      DPTheory.PublicAssistedShift.risk (DPTheory.PublicAssistedShift.law (q i)) fun b => bad (i, b)
```

### `DPTheory.PublicAssistedShift.exchange` (`theorem`, L558)

```lean
theorem DPTheory.PublicAssistedShift.exchange :
∀ {X Y : Type} [inst : Fintype X] [inst_1 : Fintype Y] (P : DPTheory.PublicAssistedShift.Law X)
  (Q : DPTheory.PublicAssistedShift.Law Y) (f : X → Y → ℝ),
  (DPTheory.PublicAssistedShift.avg P fun x => DPTheory.PublicAssistedShift.avg Q (f x)) =
    DPTheory.PublicAssistedShift.avg Q fun y => DPTheory.PublicAssistedShift.avg P fun x => f x y
```

### `DPTheory.PublicAssistedShift.twoStage_pac` (`theorem`, L569)

```lean
theorem DPTheory.PublicAssistedShift.twoStage_pac :
∀ {X I : Type} [inst : Fintype X] [inst_1 : Fintype I] {n m : ℕ}
  {Q : DPTheory.PublicAssistedShift.Law X} {η α ε : ℝ} [inst_2 : Nonempty I]
  (D : DPTheory.PublicAssistedShift.Law (X × Bool)) (B : I → Bool → X → Bool) (c : X → Bool)
  (k : I),
  (∀ (x : X), B k false x = B k true x → c x = B k false x) →
    DPTheory.PublicAssistedShift.TV (DPTheory.PublicAssistedShift.marginal D) Q η →
      η < 2 * α →
        (∀ (i : I),
            (DPTheory.PublicAssistedShift.risk Q fun x => B i false x ≠ B i true x) ≤
              (2 * α - η) / 4) →
          ∀ {t : ℝ},
            0 < t →
              t ≤ 1 →
                t ≤ ε / 2 →
                  4 * t ≤ (2 * α - η) / 8 →
                    DPTheory.PublicAssistedShift.twoFailure D B ε n m
                        (DPTheory.PublicAssistedShift.risk D (DPTheory.PublicAssistedShift.err c) +
                          α) ≤
                      ↑(Fintype.card I) * Real.exp (-(↑n * (t * ((2 * α - η) / 8) / 2))) +
                        2 * Real.exp (-(↑m * (t * ((2 * α - η) / 8) / 2)))
```

### `DPTheory.PublicAssistedShift.upper_tail` (`theorem`, L621)

```lean
theorem DPTheory.PublicAssistedShift.upper_tail :
∀ {X : Type} [inst : Fintype X] {n : ℕ} (P : DPTheory.PublicAssistedShift.Law X) (f : X → ℝ),
  DPTheory.PublicAssistedShift.avg P f = 0 →
    (∀ (x : X), |f x| ≤ 1) →
      ∀ {r : ℝ},
        0 < r →
          r ≤ 2 →
            (DPTheory.PublicAssistedShift.risk (DPTheory.PublicAssistedShift.iid P n) fun s =>
                ↑n * r ≤ ∑ j, f (s j)) ≤
              Real.exp (-(↑n * r ^ 2 / 4))
```

### `DPTheory.PublicAssistedShift.concentration` (`theorem`, L660)

```lean
theorem DPTheory.PublicAssistedShift.concentration :
∀ {X : Type} [inst : Fintype X] {n : ℕ} (P : DPTheory.PublicAssistedShift.Law X) (E : X → Prop)
  {r : ℝ},
  0 < n →
    0 < r →
      r ≤ 2 →
        (DPTheory.PublicAssistedShift.risk (DPTheory.PublicAssistedShift.iid P n) fun s =>
            r ≤
              |DPTheory.PublicAssistedShift.empirical s E -
                  DPTheory.PublicAssistedShift.risk P E|) ≤
          2 * Real.exp (-(↑n * r ^ 2 / 4))
```

### `DPTheory.PublicAssistedShift.public_synthetic` (`theorem`, L692)

```lean
theorem DPTheory.PublicAssistedShift.public_synthetic :
∀ {X I : Type} [inst : Fintype X] [inst_1 : Fintype I] {m : ℕ}
  {P Q : DPTheory.PublicAssistedShift.Law X} {η α : ℝ} (E : I → X → Prop),
  DPTheory.PublicAssistedShift.TV P Q η →
    0 < m →
      η < α →
        α - η ≤ 2 →
          (DPTheory.PublicAssistedShift.risk (DPTheory.PublicAssistedShift.iid Q m) fun u =>
              ∃ i,
                α <
                  |DPTheory.PublicAssistedShift.empirical u (E i) -
                      DPTheory.PublicAssistedShift.risk P (E i)|) ≤
            ↑(Fintype.card I) * (2 * Real.exp (-(↑m * (α - η) ^ 2 / 4)))
```

### `DPTheory.PublicAssistedShift.public_private` (`theorem`, L710)

```lean
theorem DPTheory.PublicAssistedShift.public_private :
∀ {X Y : Type} {n : ℕ} [inst : DecidableEq X] [inst_1 : MeasurableSpace Y] (y : Y),
  DPTheory.ProbPureDP (fun x => MeasureTheory.Measure.dirac y) DPTheory.HammingAdj 0
```

### `DPTheory.PublicAssistedShift.flag_markov` (`theorem`, L716)

```lean
theorem DPTheory.PublicAssistedShift.flag_markov :
∀ {X I : Type} [inst : Fintype X] [inst_1 : Fintype I] {α : ℝ} [Nonempty I]
  (P : DPTheory.PublicAssistedShift.Law X) (wrong : I → X → Prop),
  (∀ (i : I), DPTheory.PublicAssistedShift.risk P (wrong i) ≤ α) →
    (DPTheory.PublicAssistedShift.risk P fun x =>
        ↑(Fintype.card I) / 4 ≤ ∑ i, DPTheory.PublicAssistedShift.ind (wrong i x)) ≤
      4 * α
```

### `DPTheory.PublicAssistedShift.mistakes_injective` (`theorem`, L749)

```lean
theorem DPTheory.PublicAssistedShift.mistakes_injective :
∀ {X : Type} {d : ℕ} {node : DPTheory.PublicAssistedShift.Path d → Fin d → X},
  DPTheory.PublicAssistedShift.Predictable node →
    ∀ (h : X → Bool), Function.Injective (DPTheory.PublicAssistedShift.mistakes node h)
```

### `DPTheory.PublicAssistedShift.fair_invariant` (`theorem`, L759)

```lean
theorem DPTheory.PublicAssistedShift.fair_invariant :
∀ {d : ℕ} (f : DPTheory.PublicAssistedShift.Path d → DPTheory.PublicAssistedShift.Path d),
  Function.Injective f →
    ∀ (E : DPTheory.PublicAssistedShift.Path d → Prop),
      (DPTheory.PublicAssistedShift.risk
          (DPTheory.PublicAssistedShift.iid DPTheory.PublicAssistedShift.fair d) fun s => E (f s)) =
        DPTheory.PublicAssistedShift.risk
          (DPTheory.PublicAssistedShift.iid DPTheory.PublicAssistedShift.fair d) E
```

### `DPTheory.PublicAssistedShift.hidden_tail` (`theorem`, L771)

```lean
theorem DPTheory.PublicAssistedShift.hidden_tail :
∀ {X : Type} {η α : ℝ} {d : ℕ} {node : DPTheory.PublicAssistedShift.Path d → Fin d → X},
  DPTheory.PublicAssistedShift.Predictable node →
    ∀ (h : X → Bool),
      0 < d →
        0 ≤ α →
          2 * α < η →
            (DPTheory.PublicAssistedShift.risk
                (DPTheory.PublicAssistedShift.iid DPTheory.PublicAssistedShift.fair d) fun s =>
                DPTheory.PublicAssistedShift.pathError η node h s ≤ α) ≤
              2 * Real.exp (-(↑d * (1 / 2 - α / η) ^ 2 / 4))
```

### `DPTheory.PublicAssistedShift.event_real` (`theorem`, L795)

```lean
theorem DPTheory.PublicAssistedShift.event_real :
∀ {I : Type} [inst : Fintype I] [inst_1 : MeasurableSpace I] [DiscreteMeasurableSpace I] (p : PMF I)
  (E : I → Prop),
  (p.toMeasure {i | E i}).toReal =
    DPTheory.PublicAssistedShift.risk (DPTheory.PublicAssistedShift.law p) E
```

### `DPTheory.PublicAssistedShift.group_event` (`theorem`, L808)

```lean
theorem DPTheory.PublicAssistedShift.group_event :
∀ {X I : Type} [inst : Fintype I] {n : ℕ} {ε δ : ℝ} [inst_1 : MeasurableSpace I]
  [DiscreteMeasurableSpace I] [inst_3 : DecidableEq X] (A : (Fin n → X) → PMF I),
  DPTheory.ProbApproxDP (fun s => (A s).toMeasure) DPTheory.HammingAdj ε δ →
    ∀ (s t : Fin n → X) (E : I → Prop),
      DPTheory.PublicAssistedShift.risk (DPTheory.PublicAssistedShift.law (A s)) E ≤
        Real.exp (↑n * ε) *
            DPTheory.PublicAssistedShift.risk (DPTheory.PublicAssistedShift.law (A t)) E +
          DPTheory.PublicAssistedShift.slack n ε δ
```

### `DPTheory.PublicAssistedShift.mix_avg` (`theorem`, L835)

```lean
theorem DPTheory.PublicAssistedShift.mix_avg :
∀ {X : Type} [inst : Fintype X] {p : ℝ} (R : DPTheory.PublicAssistedShift.Law X) (x₀ : X)
  (hp : p ∈ Set.Icc 0 1) (f : X → ℝ),
  DPTheory.PublicAssistedShift.avg (DPTheory.PublicAssistedShift.mix R x₀ p hp) f =
    p * DPTheory.PublicAssistedShift.avg R f + (1 - p) * f x₀
```

### `DPTheory.PublicAssistedShift.mix_tv` (`theorem`, L839)

```lean
theorem DPTheory.PublicAssistedShift.mix_tv :
∀ {X : Type} [inst : Fintype X] {p q : ℝ} (R : DPTheory.PublicAssistedShift.Law X) (x₀ : X)
  (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1),
  q ≤ p →
    DPTheory.PublicAssistedShift.TV (DPTheory.PublicAssistedShift.mix R x₀ p hp)
      (DPTheory.PublicAssistedShift.mix R x₀ q hq) (p - q)
```

### `DPTheory.PublicAssistedShift.mix_ratio` (`theorem`, L849)

```lean
theorem DPTheory.PublicAssistedShift.mix_ratio :
∀ {X : Type} [inst : Fintype X] {M p q : ℝ} (R : DPTheory.PublicAssistedShift.Law X) (x₀ : X)
  (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1),
  1 ≤ M →
    p = M * q →
      DPTheory.PublicAssistedShift.Ratio (DPTheory.PublicAssistedShift.mix R x₀ p hp)
        (DPTheory.PublicAssistedShift.mix R x₀ q hq) M
```

### `DPTheory.PublicAssistedShift.mix_chi` (`theorem`, L856)

```lean
theorem DPTheory.PublicAssistedShift.mix_chi :
∀ {X : Type} [inst : Fintype X] {p q : ℝ} (R : DPTheory.PublicAssistedShift.Law X) (x₀ : X),
  R.w x₀ = 0 →
    ∀ (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1),
      0 < q →
        q < 1 →
          DPTheory.PublicAssistedShift.Chi (DPTheory.PublicAssistedShift.mix R x₀ p hp)
            (DPTheory.PublicAssistedShift.mix R x₀ q hq) ((p - q) ^ 2 / (q * (1 - q)))
```

### `DPTheory.PublicAssistedShift.chi_rate` (`theorem`, L877)

```lean
theorem DPTheory.PublicAssistedShift.chi_rate :
∀ {κ p q : ℝ},
  0 < p →
    p ≤ 1 / 2 → 0 ≤ κ → q = p ^ 2 / (p + κ / 2) → 0 < q ∧ q ≤ p ∧ (p - q) ^ 2 / (q * (1 - q)) ≤ κ
```

### `DPTheory.PublicAssistedShift.path_avg` (`theorem`, L897)

```lean
theorem DPTheory.PublicAssistedShift.path_avg :
∀ {X : Type} [inst : Fintype X] {d : ℕ} (hd : 0 < d) (v : Fin d → X) (f : X → ℝ),
  DPTheory.PublicAssistedShift.avg (DPTheory.PublicAssistedShift.pathLaw hd v) f =
    (∑ j, f (v j)) / ↑d
```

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

### `DPTheory.PublicAssistedShift.split_predictable` (`theorem`, L1010)

```lean
theorem DPTheory.PublicAssistedShift.split_predictable :
∀ {d : ℕ}, DPTheory.PublicAssistedShift.Predictable DPTheory.PublicAssistedShift.splitPoint
```

### `DPTheory.PublicAssistedShift.split_realized` (`theorem`, L1019)

```lean
theorem DPTheory.PublicAssistedShift.split_realized :
∀ {d : ℕ} (s : DPTheory.PublicAssistedShift.Path d) (j : Fin d),
  DPTheory.PublicAssistedShift.threshold s (DPTheory.PublicAssistedShift.splitPoint s j) = s j
```

### `DPTheory.PublicAssistedShift.anchor_zero` (`theorem`, L1035)

```lean
theorem DPTheory.PublicAssistedShift.anchor_zero :
∀ {d : ℕ} (hd : 0 < d) (s : DPTheory.PublicAssistedShift.Path d),
  (DPTheory.PublicAssistedShift.pathLaw hd (DPTheory.PublicAssistedShift.splitPoint s)).w none = 0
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

### `DPTheory.PublicAssistedShift.ratio_lower` (`theorem`, L1068)

```lean
theorem DPTheory.PublicAssistedShift.ratio_lower :
∀ {I : Type} [inst : Fintype I] {n m : ℕ} {M α ε : ℝ} {d : ℕ} {δ : ℝ} [inst_1 : MeasurableSpace I]
  [DiscreteMeasurableSpace I] (A : DPTheory.PublicAssistedShift.Learner d m n I),
  (∀ (u : Fin m → DPTheory.PublicAssistedShift.Point d × Bool),
      DPTheory.ProbApproxDP (fun s => (A u s).toMeasure) DPTheory.HammingAdj ε δ) →
    ∀ (decode : I → DPTheory.PublicAssistedShift.Point d → Bool),
      1 ≤ M →
        (DPTheory.PublicAssistedShift.Learns A decode α fun P Q =>
            DPTheory.PublicAssistedShift.Ratio P Q M) →
          0 < d →
            0 < α →
              4 * α ≤ 1 →
                Real.exp (↑n * ε) * (2 * Real.exp (-(↑d * (1 / 2 - α / (4 * α)) ^ 2 / 4))) +
                      DPTheory.PublicAssistedShift.slack n ε δ ≤
                    7 / 16 →
                  M / (8 * α) ≤ ↑m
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

### `DPTheory.PublicAssistedShift.breakdown` (`theorem`, L1124)

```lean
theorem DPTheory.PublicAssistedShift.breakdown :
∀ {I : Type} [inst : Fintype I] {n m : ℕ} {η α ε : ℝ} {d : ℕ} {δ : ℝ} [inst_1 : MeasurableSpace I]
  [DiscreteMeasurableSpace I] (A : DPTheory.PublicAssistedShift.Learner d m n I),
  (∀ (u : Fin m → DPTheory.PublicAssistedShift.Point d × Bool),
      DPTheory.ProbApproxDP (fun s => (A u s).toMeasure) DPTheory.HammingAdj ε δ) →
    ∀ (decode : I → DPTheory.PublicAssistedShift.Point d → Bool),
      0 < d →
        η ∈ Set.Icc 0 1 →
          0 ≤ α →
            2 * α < η →
              Real.exp (↑n * ε) * (2 * Real.exp (-(↑d * (1 / 2 - α / η) ^ 2 / 4))) +
                    DPTheory.PublicAssistedShift.slack n ε δ ≤
                  7 / 16 →
                ¬DPTheory.PublicAssistedShift.Learns A decode α fun P Q =>
                    DPTheory.PublicAssistedShift.TV P Q η
```

### `DPTheory.PublicAssistedShift.exp_eight` (`theorem`, L1138)

```lean
theorem DPTheory.PublicAssistedShift.exp_eight :
∀ {x : ℝ}, 8 ≤ x → Real.exp (-x) ≤ 1 / 256
```

### `DPTheory.PublicAssistedShift.marginal_labeled` (`theorem`, L1158)

```lean
theorem DPTheory.PublicAssistedShift.marginal_labeled :
∀ {X : Type} [inst : Fintype X] (P : DPTheory.PublicAssistedShift.Law X) (c : X → Bool),
  DPTheory.PublicAssistedShift.marginal (DPTheory.PublicAssistedShift.labeled P c) = P
```

### `DPTheory.PublicAssistedShift.realizable` (`theorem`, L1162)

```lean
theorem DPTheory.PublicAssistedShift.realizable :
∀ {X : Type} [inst : Fintype X] (P : DPTheory.PublicAssistedShift.Law X) (c : X → Bool),
  DPTheory.PublicAssistedShift.risk (DPTheory.PublicAssistedShift.labeled P c)
      (DPTheory.PublicAssistedShift.err c) =
    0
```

### `DPTheory.PublicAssistedShift.nontrivial_thresholds` (`theorem`, L1168)

```lean
theorem DPTheory.PublicAssistedShift.nontrivial_thresholds :
∀ {d : ℕ},
  0 < d →
    (DPTheory.PublicAssistedShift.threshold fun x => false) ≠
      DPTheory.PublicAssistedShift.threshold fun x => true
```

### `DPTheory.PublicAssistedShift.off_support` (`theorem`, L1251)

```lean
theorem DPTheory.PublicAssistedShift.off_support :
∀ (d : ℕ),
  ∃ P,
    DPTheory.PublicAssistedShift.TV P (DPTheory.PublicAssistedShift.atom none) (3 / 16) ∧
      (DPTheory.PublicAssistedShift.risk P fun x => x ≠ none) = 3 / 16 ∧
        (DPTheory.PublicAssistedShift.risk (DPTheory.PublicAssistedShift.atom none) fun x =>
            x ≠ none) =
          0
```

### `DPTheory.PublicAssistedShift.readLabel_exact` (`theorem`, L1268)

```lean
theorem DPTheory.PublicAssistedShift.readLabel_exact :
∀ {α : ℝ} (P Q : DPTheory.PublicAssistedShift.Law Unit) (b : Bool),
  0 ≤ α →
    (∀ (u : Fin 1 → Unit × Bool),
        DPTheory.ProbApproxDP (fun s => (DPTheory.PublicAssistedShift.readLabel u s).toMeasure)
          DPTheory.HammingAdj 1 0) ∧
      DPTheory.PublicAssistedShift.accuracy DPTheory.PublicAssistedShift.readLabel (fun i x => i)
          (fun x => b) P Q α =
        1
```

### `DPTheory.PublicAssistedShift.brackets_private` (`theorem`, L1295)

```lean
theorem DPTheory.PublicAssistedShift.brackets_private :
∀ {X I : Type} [inst : Fintype I] {n m : ℕ} {ε : ℝ} [inst_1 : Nonempty I] {l : ℕ}
  [inst_2 : DecidableEq X] (C : I → X → Bool) (u : Fin l → X),
  0 ≤ ε →
    DPTheory.ProbPureDP
      (fun s =>
        (DPTheory.PublicAssistedShift.twoStage (DPTheory.PublicAssistedShift.brackets C u) ε n m
            s).toMeasure)
      DPTheory.HammingAdj ε
```

### `DPTheory.PublicAssistedShift.unseen_tail` (`theorem`, L1299)

```lean
theorem DPTheory.PublicAssistedShift.unseen_tail :
∀ {X : Type} [inst : Fintype X] {τ : ℝ} {l : ℕ} (Q : DPTheory.PublicAssistedShift.Law X),
  τ ≤ 1 →
    (DPTheory.PublicAssistedShift.risk (DPTheory.PublicAssistedShift.iid Q l) fun u =>
        τ < DPTheory.PublicAssistedShift.risk Q (DPTheory.PublicAssistedShift.unseen u)) ≤
      2 ^ Fintype.card X * (1 - τ) ^ l
```

### `DPTheory.PublicAssistedShift.brackets_pac` (`theorem`, L1323)

```lean
theorem DPTheory.PublicAssistedShift.brackets_pac :
∀ {X I : Type} [inst : Fintype X] [inst_1 : Fintype I] {n m : ℕ}
  {Q : DPTheory.PublicAssistedShift.Law X} {η α ε : ℝ} [inst_2 : Nonempty I] {l : ℕ}
  (C : I → X → Bool) (c : I) (D : DPTheory.PublicAssistedShift.Law (X × Bool)),
  DPTheory.PublicAssistedShift.TV (DPTheory.PublicAssistedShift.marginal D) Q η →
    η < 2 * α →
      (2 * α - η) / 4 ≤ 1 →
        ∀ {t : ℝ},
          0 < t →
            t ≤ 1 →
              t ≤ ε / 2 →
                4 * t ≤ (2 * α - η) / 8 →
                  (DPTheory.PublicAssistedShift.avg (DPTheory.PublicAssistedShift.iid Q l) fun u =>
                      DPTheory.PublicAssistedShift.twoFailure D
                        (DPTheory.PublicAssistedShift.brackets C u) ε n m
                        (DPTheory.PublicAssistedShift.risk D
                            (DPTheory.PublicAssistedShift.err (C c)) +
                          α)) ≤
                    2 ^ Fintype.card X * (1 - (2 * α - η) / 4) ^ l +
                      (↑(Fintype.card I) * Real.exp (-(↑n * (t * ((2 * α - η) / 8) / 2))) +
                        2 * Real.exp (-(↑m * (t * ((2 * α - η) / 8) / 2))))
```

### `DPTheory.PublicAssistedShift.truncation_bias` (`theorem`, L1369)

```lean
theorem DPTheory.PublicAssistedShift.truncation_bias :
∀ {X : Type} [inst : Fintype X] {P Q : DPTheory.PublicAssistedShift.Law X} {κ : ℝ},
  DPTheory.PublicAssistedShift.Chi P Q κ →
    ∀ {B : ℝ},
      0 < B →
        ∃ r,
          (∀ (x : X), 0 ≤ r x ∧ r x ≤ B) ∧
            (DPTheory.PublicAssistedShift.avg Q fun x => r x ^ 2) ≤ 1 + κ ∧
              ∀ (E : X → Prop),
                (DPTheory.PublicAssistedShift.risk P E -
                    DPTheory.PublicAssistedShift.avg Q fun x =>
                      r x * DPTheory.PublicAssistedShift.ind (E x)) ∈
                  Set.Icc 0 ((1 + κ) / B)
```

### `DPTheory.PublicAssistedShift.entropy_nonneg` (`theorem`, L1414)

```lean
theorem DPTheory.PublicAssistedShift.entropy_nonneg :
∀ {X : Type} [inst : Fintype X] (R W : DPTheory.PublicAssistedShift.Law X),
  (∀ (x : X), 0 < W.w x) → 0 ≤ DPTheory.PublicAssistedShift.entropy R W
```

### `DPTheory.PublicAssistedShift.normalizer_pos` (`theorem`, L1430)

```lean
theorem DPTheory.PublicAssistedShift.normalizer_pos :
∀ {X : Type} [inst : Fintype X] (W : DPTheory.PublicAssistedShift.Law X) (f : X → ℝ) (t : ℝ),
  0 < DPTheory.PublicAssistedShift.normalizer W f t
```

### `DPTheory.PublicAssistedShift.mw_progress` (`theorem`, L1446)

```lean
theorem DPTheory.PublicAssistedShift.mw_progress :
∀ {X : Type} [inst : Fintype X] (R W : DPTheory.PublicAssistedShift.Law X),
  (∀ (x : X), 0 < W.w x) →
    ∀ (f : X → ℝ),
      (∀ (x : X), |f x| ≤ 1) →
        ∀ {t : ℝ},
          0 ≤ t →
            t ≤ 1 →
              2 * t < DPTheory.PublicAssistedShift.avg R f - DPTheory.PublicAssistedShift.avg W f →
                0 < t →
                  t ^ 2 <
                    DPTheory.PublicAssistedShift.entropy R W -
                      DPTheory.PublicAssistedShift.entropy R
                        (DPTheory.PublicAssistedShift.update W f t)
```

### `DPTheory.PublicAssistedShift.mw_termination` (`theorem`, L1477)

```lean
theorem DPTheory.PublicAssistedShift.mw_termination :
∀ {X : Type} [inst : Fintype X] {n : ℕ} (R : DPTheory.PublicAssistedShift.Law X)
  (W : ℕ → DPTheory.PublicAssistedShift.Law X) (f : ℕ → X → ℝ),
  (∀ (i : ℕ) (x : X), 0 < (W i).w x) →
    (∀ (i : ℕ) (x : X), |f i x| ≤ 1) →
      ∀ {t : ℝ},
        0 < t →
          t ≤ 1 →
            0 < n →
              DPTheory.PublicAssistedShift.entropy R (W 0) ≤ ↑n * t ^ 2 →
                (∀ i < n, W (i + 1) = DPTheory.PublicAssistedShift.update (W i) (f i) t) →
                  ∃ i < n,
                    DPTheory.PublicAssistedShift.avg R (f i) -
                        DPTheory.PublicAssistedShift.avg (W i) (f i) ≤
                      2 * t
```

### `DPTheory.PublicAssistedShift.empirical_synthetic` (`theorem`, L1495)

```lean
theorem DPTheory.PublicAssistedShift.empirical_synthetic :
∀ {X I : Type} [inst : Fintype X] [inst_1 : Fintype I] {n m : ℕ}
  {P Q : DPTheory.PublicAssistedShift.Law X} {η α : ℝ} (E : I → X → Prop),
  DPTheory.PublicAssistedShift.TV P Q η →
    0 < m →
      0 < n →
        η < α →
          α - η ≤ 2 →
            (DPTheory.PublicAssistedShift.avg (DPTheory.PublicAssistedShift.iid Q m) fun u =>
                DPTheory.PublicAssistedShift.risk (DPTheory.PublicAssistedShift.iid P n) fun s =>
                  ∃ i,
                    α <
                      |DPTheory.PublicAssistedShift.empirical u (E i) -
                          DPTheory.PublicAssistedShift.empirical s (E i)|) ≤
              ↑(Fintype.card I) * (2 * Real.exp (-(↑m * ((α - η) / 2) ^ 2 / 4))) +
                ↑(Fintype.card I) * (2 * Real.exp (-(↑n * ((α - η) / 2) ^ 2 / 4)))
```

### `DPTheory.PublicAssistedShift.realizable_em` (`theorem`, L1537)

```lean
theorem DPTheory.PublicAssistedShift.realizable_em :
∀ {X I : Type} [inst : Fintype X] [inst_1 : Fintype I] {n : ℕ} {α ε : ℝ} [inst_2 : Nonempty I]
  (P : DPTheory.PublicAssistedShift.Law X) (L : I → X → Prop) (k : I),
  DPTheory.PublicAssistedShift.risk P (L k) ≤ α / 4 →
    ∀ {t : ℝ},
      0 ≤ t →
        t ≤ 1 / 4 →
          t ≤ ε / 2 →
            (DPTheory.PublicAssistedShift.failure P L n ε fun i =>
                α < DPTheory.PublicAssistedShift.risk P (L i)) ≤
              ↑(Fintype.card I) * Real.exp (-(↑n * (t * α / 4)))
```

### `DPTheory.PublicAssistedShift.variance_tail` (`theorem`, L1552)

```lean
theorem DPTheory.PublicAssistedShift.variance_tail :
∀ {X : Type} [inst : Fintype X] {n : ℕ} {V B r : ℝ} (Q : DPTheory.PublicAssistedShift.Law X)
  (f : X → ℝ),
  (∀ (x : X), |f x| ≤ B) →
    (DPTheory.PublicAssistedShift.avg Q fun x => f x ^ 2) ≤ V →
      0 < V →
        0 < r →
          r * B ≤ 2 * V →
            (DPTheory.PublicAssistedShift.risk (DPTheory.PublicAssistedShift.iid Q n) fun u =>
                ↑n * (DPTheory.PublicAssistedShift.avg Q f + r) ≤ ∑ j, f (u j)) ≤
              Real.exp (-(↑n * r ^ 2 / (4 * V)))
```

### `DPTheory.PublicAssistedShift.variance_two_sided` (`theorem`, L1598)

```lean
theorem DPTheory.PublicAssistedShift.variance_two_sided :
∀ {X : Type} [inst : Fintype X] {n : ℕ} {V B r : ℝ} (Q : DPTheory.PublicAssistedShift.Law X)
  (f : X → ℝ),
  (∀ (x : X), |f x| ≤ B) →
    (DPTheory.PublicAssistedShift.avg Q fun x => f x ^ 2) ≤ V →
      0 < V →
        0 < r →
          r * B ≤ 2 * V →
            0 < n →
              (DPTheory.PublicAssistedShift.risk (DPTheory.PublicAssistedShift.iid Q n) fun u =>
                  r ≤
                    |DPTheory.PublicAssistedShift.est u f - DPTheory.PublicAssistedShift.avg Q f|) ≤
                2 * Real.exp (-(↑n * r ^ 2 / (4 * V)))
```

### `DPTheory.PublicAssistedShift.weights_entropy` (`theorem`, L1627)

```lean
theorem DPTheory.PublicAssistedShift.weights_entropy :
∀ {n : ℕ} {B : ℝ} (hn : 0 < n) (w : Fin n → ℝ) (hw : ∀ (j : Fin n), 0 ≤ w j),
  (∀ (j : Fin n), w j ≤ B) →
    ∀ (hs : 0 < ∑ j, w j),
      ↑n / 2 ≤ ∑ j, w j →
        DPTheory.PublicAssistedShift.entropy (DPTheory.PublicAssistedShift.weights w hw hs)
            (DPTheory.PublicAssistedShift.uniform hn) ≤
          Real.log (2 * B)
```

### `DPTheory.PublicAssistedShift.reweight` (`theorem`, L1657)

```lean
theorem DPTheory.PublicAssistedShift.reweight :
∀ {X I : Type} [inst : Fintype X] [inst_1 : Fintype I] {n : ℕ}
  {P Q : DPTheory.PublicAssistedShift.Law X} {V B r : ℝ} (E : I → X → Prop) (hn : 0 < n)
  (w : X → ℝ),
  (∀ (x : X), 0 ≤ w x ∧ w x ≤ B) →
    (DPTheory.PublicAssistedShift.avg Q fun x => w x ^ 2) ≤ V →
      (∀ (F : X → Prop),
          (DPTheory.PublicAssistedShift.risk P F -
              DPTheory.PublicAssistedShift.avg Q fun x =>
                w x * DPTheory.PublicAssistedShift.ind (F x)) ∈
            Set.Icc 0 r) →
        0 < V →
          0 < r →
            r ≤ 1 / 8 →
              r * B ≤ 2 * V →
                (DPTheory.PublicAssistedShift.risk (DPTheory.PublicAssistedShift.iid Q n) fun u =>
                    ¬DPTheory.PublicAssistedShift.Reference P E hn (6 * r) (Real.log (2 * B)) u) ≤
                  (↑(Fintype.card I) + 1) * (2 * Real.exp (-(↑n * r ^ 2 / (4 * V))))
```

### `DPTheory.PublicAssistedShift.chi_reference` (`theorem`, L1715)

```lean
theorem DPTheory.PublicAssistedShift.chi_reference :
∀ {X I : Type} [inst : Fintype X] [inst_1 : Fintype I] {n : ℕ}
  {P Q : DPTheory.PublicAssistedShift.Law X} {κ α : ℝ},
  DPTheory.PublicAssistedShift.Chi P Q κ →
    0 ≤ κ →
      ∀ (E : I → X → Prop) (hn : 0 < n),
        0 < α →
          α ≤ 1 →
            (DPTheory.PublicAssistedShift.risk (DPTheory.PublicAssistedShift.iid Q n) fun u =>
                ¬DPTheory.PublicAssistedShift.Reference P E hn (α / 8) (Real.log (96 * (1 + κ) / α))
                    u) ≤
              (↑(Fintype.card I) + 1) * (2 * Real.exp (-(↑n * (α / 48) ^ 2 / (4 * (1 + κ)))))
```

### `DPTheory.PublicAssistedShift.ratio_reference` (`theorem`, L1728)

```lean
theorem DPTheory.PublicAssistedShift.ratio_reference :
∀ {X I : Type} [inst : Fintype X] [inst_1 : Fintype I] {n : ℕ}
  {P Q : DPTheory.PublicAssistedShift.Law X} {M α : ℝ},
  DPTheory.PublicAssistedShift.Ratio P Q M →
    1 ≤ M →
      ∀ (E : I → X → Prop) (hn : 0 < n),
        0 < α →
          α ≤ 1 →
            (DPTheory.PublicAssistedShift.risk (DPTheory.PublicAssistedShift.iid Q n) fun u =>
                ¬DPTheory.PublicAssistedShift.Reference P E hn (α / 8) (Real.log (2 * M)) u) ≤
              (↑(Fintype.card I) + 1) * (2 * Real.exp (-(↑n * (α / 48) ^ 2 / (4 * M))))
```

### `DPTheory.PublicAssistedShift.copies_shatter` (`theorem`, L1774)

```lean
theorem DPTheory.PublicAssistedShift.copies_shatter :
∀ {d l : ℕ},
  0 < l →
    ∃ x,
      Function.Injective x ∧
        (∀ (j : Fin d), x j ≠ none) ∧
          ∀ (b : DPTheory.PublicAssistedShift.Path d),
            ∃ s, ∀ (j : Fin d), DPTheory.PublicAssistedShift.cuts s (x j) = b j
```

### `DPTheory.PublicAssistedShift.branch_predictable` (`theorem`, L1786)

```lean
theorem DPTheory.PublicAssistedShift.branch_predictable :
∀ {d l : ℕ} (j : Fin d),
  DPTheory.PublicAssistedShift.Predictable (DPTheory.PublicAssistedShift.branch j)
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

### `DPTheory.PublicAssistedShift.forest_avg` (`theorem`, L1824)

```lean
theorem DPTheory.PublicAssistedShift.forest_avg :
∀ {d l : ℕ} (hd : 0 < d) (hl : 0 < l) (s : Fin d → DPTheory.PublicAssistedShift.Path l)
  (f : DPTheory.PublicAssistedShift.Copies d l → ℝ),
  DPTheory.PublicAssistedShift.avg (DPTheory.PublicAssistedShift.forest hd hl s) f =
    (∑ j,
        DPTheory.PublicAssistedShift.avg
          (DPTheory.PublicAssistedShift.pathLaw hl (DPTheory.PublicAssistedShift.branch j (s j)))
          f) /
      ↑d
```

### `DPTheory.PublicAssistedShift.resample` (`theorem`, L1831)

```lean
theorem DPTheory.PublicAssistedShift.resample :
∀ {X : Type} [inst : Fintype X] {d : ℕ} (R : DPTheory.PublicAssistedShift.Law X) (j : Fin d)
  (F : (Fin d → X) → ℝ),
  DPTheory.PublicAssistedShift.avg (DPTheory.PublicAssistedShift.iid R d) F =
    DPTheory.PublicAssistedShift.avg (DPTheory.PublicAssistedShift.iid R d) fun s =>
      DPTheory.PublicAssistedShift.avg R fun t => F (Function.update s j t)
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

### `DPTheory.PublicAssistedShift.forest_mass` (`theorem`, L1938)

```lean
theorem DPTheory.PublicAssistedShift.forest_mass :
∀ {d : ℕ} {q : ℝ} {l : ℕ} (hd : 0 < d) (hl : 0 < l)
  (s : Fin d → DPTheory.PublicAssistedShift.Path l) (j : Fin d) (hq : q ∈ Set.Icc 0 1),
  DPTheory.PublicAssistedShift.risk
      (DPTheory.PublicAssistedShift.mix (DPTheory.PublicAssistedShift.forest hd hl s) none q hq)
      (DPTheory.PublicAssistedShift.onCopy j) ≤
    q / ↑d
```

### `DPTheory.PublicAssistedShift.forest_same` (`theorem`, L1953)

```lean
theorem DPTheory.PublicAssistedShift.forest_same :
∀ {d : ℕ} {q : ℝ} {l : ℕ} (hd : 0 < d) (hl : 0 < l) (j : Fin d) (hq : q ∈ Set.Icc 0 1)
  (s : Fin d → DPTheory.PublicAssistedShift.Path l) (t : DPTheory.PublicAssistedShift.Path l)
  (x : DPTheory.PublicAssistedShift.Copies d l),
  ¬DPTheory.PublicAssistedShift.onCopy j x →
    (DPTheory.PublicAssistedShift.mix
            (DPTheory.PublicAssistedShift.forest hd hl (Function.update s j t)) none q hq).w
        x =
      (DPTheory.PublicAssistedShift.mix (DPTheory.PublicAssistedShift.forest hd hl s) none q hq).w x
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

### `DPTheory.PublicAssistedShift.branch_error` (`theorem`, L2042)

```lean
theorem DPTheory.PublicAssistedShift.branch_error :
∀ {d l : ℕ} (hl : 0 < l) (s : Fin d → DPTheory.PublicAssistedShift.Path l) (j : Fin d)
  (h : DPTheory.PublicAssistedShift.Copies d l → Bool),
  (DPTheory.PublicAssistedShift.avg
      (DPTheory.PublicAssistedShift.pathLaw hl (DPTheory.PublicAssistedShift.branch j (s j)))
      fun x => DPTheory.PublicAssistedShift.ind (h x ≠ DPTheory.PublicAssistedShift.cuts s x)) =
    DPTheory.PublicAssistedShift.pathError 1 (DPTheory.PublicAssistedShift.branch j) h (s j)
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

### `DPTheory.PublicAssistedShift.copies_ratio_lower` (`theorem`, L2072)

```lean
theorem DPTheory.PublicAssistedShift.copies_ratio_lower :
∀ {I : Type} [inst : Fintype I] {n m : ℕ} {M α ε : ℝ} {d : ℕ} {δ : ℝ} [inst_1 : MeasurableSpace I]
  [DiscreteMeasurableSpace I] {l : ℕ} (A : DPTheory.PublicAssistedShift.CopyAlg d l m n I),
  (∀ (u : Fin m → DPTheory.PublicAssistedShift.Copies d l × Bool),
      DPTheory.ProbApproxDP (fun z => (A u z).toMeasure) DPTheory.HammingAdj ε δ) →
    ∀ (dec : I → DPTheory.PublicAssistedShift.Copies d l → Bool),
      0 < d →
        0 < l →
          0 < α →
            8 * α ≤ 1 / 2 →
              1 ≤ M →
                DPTheory.PublicAssistedShift.tailCost n l ε δ (1 / 4) ≤ 1 / 16 →
                  (DPTheory.PublicAssistedShift.CopyPAC A dec α fun P Q =>
                      DPTheory.PublicAssistedShift.Ratio P Q M) →
                    ↑d * M / (64 * α) ≤ ↑m
```

### `DPTheory.PublicAssistedShift.copies_chi_lower` (`theorem`, L2090)

```lean
theorem DPTheory.PublicAssistedShift.copies_chi_lower :
∀ {I : Type} [inst : Fintype I] {n m : ℕ} {κ α ε : ℝ} {d : ℕ} {δ : ℝ} [inst_1 : MeasurableSpace I]
  [DiscreteMeasurableSpace I] {l : ℕ} (A : DPTheory.PublicAssistedShift.CopyAlg d l m n I),
  (∀ (u : Fin m → DPTheory.PublicAssistedShift.Copies d l × Bool),
      DPTheory.ProbApproxDP (fun z => (A u z).toMeasure) DPTheory.HammingAdj ε δ) →
    ∀ (dec : I → DPTheory.PublicAssistedShift.Copies d l → Bool),
      0 < d →
        0 < l →
          0 < α →
            8 * α ≤ 1 / 2 →
              0 ≤ κ →
                DPTheory.PublicAssistedShift.tailCost n l ε δ (1 / 4) ≤ 1 / 16 →
                  (DPTheory.PublicAssistedShift.CopyPAC A dec α fun P Q =>
                      DPTheory.PublicAssistedShift.Chi P Q κ) →
                    ↑d * (8 * α + κ / 2) / (8 * (8 * α) ^ 2) ≤ ↑m
```

### `DPTheory.PublicAssistedShift.boosted_avg` (`theorem`, L2116)

```lean
theorem DPTheory.PublicAssistedShift.boosted_avg :
∀ {X : Type} [inst : Fintype X] {η q : ℝ} (F G : DPTheory.PublicAssistedShift.Law X) (x : X)
  (hq : 0 ≤ q) (he : 0 ≤ η) (h : q + η ≤ 1) (f : X → ℝ),
  DPTheory.PublicAssistedShift.avg (DPTheory.PublicAssistedShift.boostedLaw F G x hq he h) f =
    q * DPTheory.PublicAssistedShift.avg F f + η * DPTheory.PublicAssistedShift.avg G f +
      (1 - (q + η)) * f x
```

### `DPTheory.PublicAssistedShift.copies_tv_lower` (`theorem`, L2122)

```lean
theorem DPTheory.PublicAssistedShift.copies_tv_lower :
∀ {I : Type} [inst : Fintype I] {n m : ℕ} {η α ε : ℝ} {d : ℕ} {δ : ℝ} [inst_1 : MeasurableSpace I]
  [DiscreteMeasurableSpace I] {l : ℕ} (A : DPTheory.PublicAssistedShift.CopyAlg d l m n I),
  (∀ (u : Fin m → DPTheory.PublicAssistedShift.Copies d l × Bool),
      DPTheory.ProbApproxDP (fun z => (A u z).toMeasure) DPTheory.HammingAdj ε δ) →
    ∀ (dec : I → DPTheory.PublicAssistedShift.Copies d l → Bool),
      0 < d →
        0 < l →
          8 * α ≤ 1 →
            0 ≤ η →
              η < 2 * α →
                DPTheory.PublicAssistedShift.tailCost n l ε δ (α / (4 * α - η)) ≤ 1 / 16 →
                  (DPTheory.PublicAssistedShift.CopyPAC A dec α fun P Q =>
                      DPTheory.PublicAssistedShift.TV P Q η) →
                    ↑d / (32 * (2 * α - η)) ≤ ↑m
```

### `DPTheory.PublicAssistedShift.copies_breakdown` (`theorem`, L2166)

```lean
theorem DPTheory.PublicAssistedShift.copies_breakdown :
∀ {I : Type} [inst : Fintype I] {n m : ℕ} {η α ε : ℝ} {d : ℕ} {δ : ℝ} [inst_1 : MeasurableSpace I]
  [DiscreteMeasurableSpace I] {l : ℕ} (A : DPTheory.PublicAssistedShift.CopyAlg d l m n I),
  (∀ (u : Fin m → DPTheory.PublicAssistedShift.Copies d l × Bool),
      DPTheory.ProbApproxDP (fun z => (A u z).toMeasure) DPTheory.HammingAdj ε δ) →
    ∀ (dec : I → DPTheory.PublicAssistedShift.Copies d l → Bool),
      0 < d →
        0 < l →
          η ∈ Set.Icc 0 1 →
            0 ≤ α →
              2 * α < η →
                Real.exp (↑n * ε) * (2 * Real.exp (-(↑l * (1 / 2 - α / η) ^ 2 / 4))) +
                      DPTheory.PublicAssistedShift.slack n ε δ ≤
                    7 / 16 →
                  ¬DPTheory.PublicAssistedShift.CopyPAC A dec α fun P Q =>
                      DPTheory.PublicAssistedShift.TV P Q η
```

### `DPTheory.PublicAssistedShift.gap_mass` (`theorem`, L2193)

```lean
theorem DPTheory.PublicAssistedShift.gap_mass :
∀ {X : Type} [inst : Fintype X] {T : Type} [inst_1 : LinearOrder T] (A : T → X → Prop),
  (∀ (a b : T), a ≤ b → ∀ (x : X), A a x → A b x) →
    ∀ (Q : DPTheory.PublicAssistedShift.Law X) {a b : T},
      a ≤ b →
        DPTheory.PublicAssistedShift.risk Q (DPTheory.PublicAssistedShift.gap A a b) +
            DPTheory.PublicAssistedShift.risk Q (A a) =
          DPTheory.PublicAssistedShift.risk Q (A b)
```

### `DPTheory.PublicAssistedShift.chain_net` (`theorem`, L2208)

```lean
theorem DPTheory.PublicAssistedShift.chain_net :
∀ {X : Type} [inst : Fintype X] {τ : ℝ} {l k : ℕ} {T : Type} [Fintype T] [inst_2 : LinearOrder T]
  (A : T → X → Prop),
  (∀ (a b : T), a ≤ b → ∀ (x : X), A a x → A b x) →
    ∀ (Q : DPTheory.PublicAssistedShift.Law X),
      0 < τ →
        τ ≤ 1 →
          1 < ↑k * τ →
            (DPTheory.PublicAssistedShift.risk (DPTheory.PublicAssistedShift.iid Q l) fun u =>
                ∃ a b,
                  a ≤ b ∧
                    2 * τ <
                        DPTheory.PublicAssistedShift.risk Q
                          (DPTheory.PublicAssistedShift.gap A a b) ∧
                      ∀ (j : Fin l), ¬DPTheory.PublicAssistedShift.gap A a b (u j)) ≤
              ↑k * (1 - τ) ^ l
```

### `DPTheory.PublicAssistedShift.fiber_nonempty` (`theorem`, L2277)

```lean
theorem DPTheory.PublicAssistedShift.fiber_nonempty :
∀ {X : Type} {d l : ℕ} {T : Type} [inst : Fintype T] (A : Fin d → T → X → Prop) (u : Fin l → X)
  (c : ↑(DPTheory.PublicAssistedShift.Codes A u)) (j : Fin d),
  (DPTheory.PublicAssistedShift.fiberCut A u c j).Nonempty
```

### `DPTheory.PublicAssistedShift.envelopes_cover` (`theorem`, L2298)

```lean
theorem DPTheory.PublicAssistedShift.envelopes_cover :
∀ {X : Type} {d l : ℕ} {T : Type} [inst : Fintype T] [inst_1 : LinearOrder T]
  (A : Fin d → T → X → Prop),
  DPTheory.PublicAssistedShift.OrderedCuts A →
    ∀ (f : X → DPTheory.PublicAssistedShift.Path d → Bool) (u : Fin l → X) (s : Fin d → T) (x : X),
      have c := ⟨DPTheory.PublicAssistedShift.code A u s, ⋯⟩;
      DPTheory.PublicAssistedShift.envelope A f u c false x =
          DPTheory.PublicAssistedShift.envelope A f u c true x →
        DPTheory.PublicAssistedShift.model A f s x =
          DPTheory.PublicAssistedShift.envelope A f u c false x
```

### `DPTheory.PublicAssistedShift.envelopes_width` (`theorem`, L2318)

```lean
theorem DPTheory.PublicAssistedShift.envelopes_width :
∀ {X : Type} [inst : Fintype X] {τ : ℝ} {d l k : ℕ} {T : Type} [inst_1 : Fintype T]
  [inst_2 : LinearOrder T] (A : Fin d → T → X → Prop),
  DPTheory.PublicAssistedShift.OrderedCuts A →
    ∀ (f : X → DPTheory.PublicAssistedShift.Path d → Bool) (Q : DPTheory.PublicAssistedShift.Law X),
      0 < τ →
        τ ≤ 1 →
          1 < ↑k * τ →
            (DPTheory.PublicAssistedShift.risk (DPTheory.PublicAssistedShift.iid Q l) fun u =>
                ∃ c,
                  ↑d * (2 * τ) <
                    DPTheory.PublicAssistedShift.risk Q fun x =>
                      DPTheory.PublicAssistedShift.envelope A f u c false x ≠
                        DPTheory.PublicAssistedShift.envelope A f u c true x) ≤
              ↑d * (↑k * (1 - τ) ^ l)
```

### `DPTheory.PublicAssistedShift.local_em` (`theorem`, L2362)

```lean
theorem DPTheory.PublicAssistedShift.local_em :
∀ {X I : Type} [inst : Fintype X] [inst_1 : Fintype I] {n : ℕ} {ε : ℝ} [inst_2 : Nonempty I]
  {g t : ℝ} (P : DPTheory.PublicAssistedShift.Law X) (L : I → X → Prop) (k : I) (bad : I → Prop),
  0 ≤ t →
    t ≤ 1 / 4 →
      t ≤ ε / 2 →
        0 ≤ g →
          8 * t * DPTheory.PublicAssistedShift.risk P (L k) ≤ g →
            (∀ (i : I),
                bad i →
                  DPTheory.PublicAssistedShift.risk P (L k) + g ≤
                    DPTheory.PublicAssistedShift.risk P (L i)) →
              DPTheory.PublicAssistedShift.failure P L n ε bad ≤
                ↑(Fintype.card I) * Real.exp (-(↑n * (t * g / 2)))
```

### `DPTheory.PublicAssistedShift.fast_stages` (`theorem`, L2374)

```lean
theorem DPTheory.PublicAssistedShift.fast_stages :
∀ {X I : Type} [inst : Fintype X] [inst_1 : Fintype I] {n m : ℕ} {α ε : ℝ} [inst_2 : Nonempty I]
  {g t v a : ℝ} (D : DPTheory.PublicAssistedShift.Law (X × Bool)) (B : I → Bool → X → Bool)
  (c : X → Bool) (k : I),
  (∀ (x : X), B k false x = B k true x → c x = B k false x) →
    (∀ (i : I),
        (DPTheory.PublicAssistedShift.risk (DPTheory.PublicAssistedShift.marginal D) fun x =>
            B i false x ≠ B i true x) ≤
          a) →
      0 ≤ g →
        2 * g + a / 2 ≤ α →
          0 ≤ t →
            t ≤ 1 / 4 →
              t ≤ ε / 2 →
                0 ≤ v →
                  v ≤ 1 / 4 →
                    v ≤ ε / 2 →
                      8 * t *
                            DPTheory.PublicAssistedShift.risk D
                              (DPTheory.PublicAssistedShift.err c) ≤
                          g →
                        4 * v * a ≤ g →
                          DPTheory.PublicAssistedShift.twoFailure D B ε n m
                              (DPTheory.PublicAssistedShift.risk D
                                  (DPTheory.PublicAssistedShift.err c) +
                                α) ≤
                            ↑(Fintype.card I) * Real.exp (-(↑n * (t * g / 2))) +
                              2 * Real.exp (-(↑m * (v * g / 2)))
```

### `DPTheory.PublicAssistedShift.ordered_private` (`theorem`, L2432)

```lean
theorem DPTheory.PublicAssistedShift.ordered_private :
∀ {X : Type} {n m : ℕ} {ε : ℝ} {d l : ℕ} {T : Type} [inst : Fintype T] [inst_1 : LinearOrder T]
  [inst_2 : Nonempty T] [inst_3 : DecidableEq X] (A : Fin d → T → X → Prop)
  (f : X → DPTheory.PublicAssistedShift.Path d → Bool) (u : Fin l → X),
  0 ≤ ε →
    DPTheory.ProbPureDP
        (fun z =>
          (DPTheory.PublicAssistedShift.twoStage (DPTheory.PublicAssistedShift.envelope A f u) ε n m
              z).toMeasure)
        DPTheory.HammingAdj ε ∧
      DPTheory.ProbPureDP
        (fun z =>
          (DPTheory.PublicAssistedShift.chooseEM
              (fun c =>
                DPTheory.PublicAssistedShift.err
                  (DPTheory.PublicAssistedShift.model A f (Exists.choose ⋯)))
              ε z).toMeasure)
        DPTheory.HammingAdj ε
```

### `DPTheory.PublicAssistedShift.code_size` (`theorem`, L2440)

```lean
theorem DPTheory.PublicAssistedShift.code_size :
∀ {X : Type} {d l : ℕ} {T : Type} [inst : Fintype T] (A : Fin d → T → X → Prop) (u : Fin l → X),
  ↑(Fintype.card ↑(DPTheory.PublicAssistedShift.Codes A u)) ≤ (↑l + 1) ^ d
```

### `DPTheory.PublicAssistedShift.ordered_stages` (`theorem`, L2447)

```lean
theorem DPTheory.PublicAssistedShift.ordered_stages :
∀ {X : Type} [inst : Fintype X] {n m : ℕ} {Q : DPTheory.PublicAssistedShift.Law X} {τ α ε : ℝ}
  {d l k : ℕ} {T : Type} [inst_1 : Fintype T] [inst_2 : LinearOrder T] [inst_3 : Nonempty T]
  {g t v a : ℝ} (A : Fin d → T → X → Prop),
  DPTheory.PublicAssistedShift.OrderedCuts A →
    ∀ (f : X → DPTheory.PublicAssistedShift.Path d → Bool) (s : Fin d → T)
      (D : DPTheory.PublicAssistedShift.Law (X × Bool)),
      0 < τ →
        τ ≤ 1 →
          1 < ↑k * τ →
            DPTheory.PublicAssistedShift.Transfer (DPTheory.PublicAssistedShift.marginal D) Q
                (↑d * (2 * τ)) a →
              0 ≤ g →
                2 * g + a / 2 ≤ α →
                  0 ≤ t →
                    t ≤ 1 / 4 →
                      t ≤ ε / 2 →
                        0 ≤ v →
                          v ≤ 1 / 4 →
                            v ≤ ε / 2 →
                              8 * t *
                                    DPTheory.PublicAssistedShift.risk D
                                      (DPTheory.PublicAssistedShift.err
                                        (DPTheory.PublicAssistedShift.model A f s)) ≤
                                  g →
                                4 * v * a ≤ g →
                                  (DPTheory.PublicAssistedShift.avg
                                      (DPTheory.PublicAssistedShift.iid Q l) fun u =>
                                      DPTheory.PublicAssistedShift.twoFailure D
                                        (DPTheory.PublicAssistedShift.envelope A f u) ε n m
                                        (DPTheory.PublicAssistedShift.risk D
                                            (DPTheory.PublicAssistedShift.err
                                              (DPTheory.PublicAssistedShift.model A f s)) +
                                          α)) ≤
                                    ↑d * (↑k * (1 - τ) ^ l) +
                                      ((↑l + 1) ^ d * Real.exp (-(↑n * (t * g / 2))) +
                                        2 * Real.exp (-(↑m * (v * g / 2))))
```

### `DPTheory.PublicAssistedShift.ordered_cover` (`theorem`, L2477)

```lean
theorem DPTheory.PublicAssistedShift.ordered_cover :
∀ {X : Type} [inst : Fintype X] {n : ℕ} {Q : DPTheory.PublicAssistedShift.Law X} {τ α ε : ℝ}
  {d l k : ℕ} {T : Type} [inst_1 : Fintype T] [inst_2 : LinearOrder T] [inst_3 : Nonempty T]
  {g t a : ℝ} (A : Fin d → T → X → Prop),
  DPTheory.PublicAssistedShift.OrderedCuts A →
    ∀ (f : X → DPTheory.PublicAssistedShift.Path d → Bool) (s : Fin d → T)
      (D : DPTheory.PublicAssistedShift.Law (X × Bool)),
      0 < τ →
        τ ≤ 1 →
          1 < ↑k * τ →
            DPTheory.PublicAssistedShift.Transfer (DPTheory.PublicAssistedShift.marginal D) Q
                (↑d * (2 * τ)) a →
              0 ≤ g →
                g + a ≤ α →
                  0 ≤ t →
                    t ≤ 1 / 4 →
                      t ≤ ε / 2 →
                        8 * t *
                              (DPTheory.PublicAssistedShift.risk D
                                  (DPTheory.PublicAssistedShift.err
                                    (DPTheory.PublicAssistedShift.model A f s)) +
                                a) ≤
                            g →
                          (DPTheory.PublicAssistedShift.avg (DPTheory.PublicAssistedShift.iid Q l)
                              fun u =>
                              DPTheory.PublicAssistedShift.failure D
                                (fun c =>
                                  DPTheory.PublicAssistedShift.err
                                    (DPTheory.PublicAssistedShift.model A f (Exists.choose ⋯)))
                                n ε fun c =>
                                DPTheory.PublicAssistedShift.risk D
                                      (DPTheory.PublicAssistedShift.err
                                        (DPTheory.PublicAssistedShift.model A f s)) +
                                    α <
                                  DPTheory.PublicAssistedShift.risk D
                                    (DPTheory.PublicAssistedShift.err
                                      (DPTheory.PublicAssistedShift.model A f (Exists.choose ⋯)))) ≤
                            ↑d * (↑k * (1 - τ) ^ l) + (↑l + 1) ^ d * Real.exp (-(↑n * (t * g / 2)))
```

### `DPTheory.PublicAssistedShift.script_exists` (`theorem`, L2545)

```lean
theorem DPTheory.PublicAssistedShift.script_exists :
∀ {X I : Type} {m T : ℕ} {t : ℝ} (E : I → X → Prop) (hm : 0 < m) (u : Fin m → X)
  (R : DPTheory.PublicAssistedShift.Law (Fin m)),
  0 < t →
    t ≤ 1 →
      0 < T →
        DPTheory.PublicAssistedShift.entropy R (DPTheory.PublicAssistedShift.uniform hm) ≤
            ↑T * t ^ 2 →
          ∃ b,
            ∀ (i : I),
              |DPTheory.PublicAssistedShift.ans E u R i -
                    DPTheory.PublicAssistedShift.ans E u
                      (DPTheory.PublicAssistedShift.synth E hm u t b) i| ≤
                2 * t
```

### `DPTheory.PublicAssistedShift.dev_change` (`theorem`, L2609)

```lean
theorem DPTheory.PublicAssistedShift.dev_change :
∀ {X I : Type} [inst : Fintype I] {n m : ℕ} [inst_1 : Nonempty I] [inst_2 : DecidableEq X]
  (E : I → X → Prop) (u : Fin m → X) (s v : Fin n → X)
  (W : DPTheory.PublicAssistedShift.Law (Fin m)),
  0 < n →
    DPTheory.HammingAdj s v →
      DPTheory.PublicAssistedShift.deviation E u s W ≤
        DPTheory.PublicAssistedShift.deviation E u v W + 1 / ↑n
```

### `DPTheory.PublicAssistedShift.scriptSingleton` (`theorem`, L2632)

```lean
theorem DPTheory.PublicAssistedShift.scriptSingleton :
∀ {I : Type} {T : ℕ}, MeasurableSingletonClass (DPTheory.PublicAssistedShift.Script I T)
```

### `DPTheory.PublicAssistedShift.pmw_private` (`theorem`, L2635)

```lean
theorem DPTheory.PublicAssistedShift.pmw_private :
∀ {X I : Type} [inst : Fintype I] {n m : ℕ} {ε : ℝ} [inst_1 : Nonempty I] {δ : ℝ}
  [inst_2 : DecidableEq X] (E : I → X → Prop) (hm : 0 < m) (u : Fin m → X) (T : ℕ) (t : ℝ),
  0 < n →
    0 ≤ ε →
      0 ≤ δ →
        DPTheory.ProbApproxDP (fun s => (DPTheory.PublicAssistedShift.pmw E hm u T t ε s).toMeasure)
          DPTheory.HammingAdj ε δ
```

### `DPTheory.PublicAssistedShift.pmw_selection` (`theorem`, L2651)

```lean
theorem DPTheory.PublicAssistedShift.pmw_selection :
∀ {X I : Type} [inst : Fintype I] {n m : ℕ} {ε : ℝ} [inst_1 : Nonempty I] {T : ℕ} {t a g : ℝ}
  (E : I → X → Prop) (hm : 0 < m) (u : Fin m → X) (s : Fin n → X)
  (b : DPTheory.PublicAssistedShift.Script I T),
  0 ≤ ε →
    DPTheory.PublicAssistedShift.deviation E u s (DPTheory.PublicAssistedShift.synth E hm u t b) ≤
        a →
      (DPTheory.PublicAssistedShift.risk
          (DPTheory.PublicAssistedShift.law (DPTheory.PublicAssistedShift.pmw E hm u T t ε s))
          fun c =>
          a + g <
            DPTheory.PublicAssistedShift.deviation E u s
              (DPTheory.PublicAssistedShift.synth E hm u t c)) ≤
        (2 * ↑(Fintype.card I) + 1) ^ T * Real.exp (-(↑n * ε * g / 2))
```

### `DPTheory.PublicAssistedShift.query_markov` (`theorem`, L2683)

```lean
theorem DPTheory.PublicAssistedShift.query_markov :
∀ {X I : Type} [inst : Fintype X] [inst_1 : Fintype I] {n : ℕ} {r : ℝ}
  (P : DPTheory.PublicAssistedShift.Law X) (E : I → X → Prop),
  0 < n →
    0 < r →
      r ≤ 2 →
        (DPTheory.PublicAssistedShift.risk (DPTheory.PublicAssistedShift.iid P n) fun s =>
            ∃ i,
              r ≤
                |DPTheory.PublicAssistedShift.empirical s (E i) -
                    DPTheory.PublicAssistedShift.risk P (E i)|) ≤
          ↑(Fintype.card I) * (2 * Real.exp (-(↑n * r ^ 2 / 4)))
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

### `DPTheory.PublicAssistedShift.ordered_copies` (`theorem`, L2843)

```lean
theorem DPTheory.PublicAssistedShift.ordered_copies :
∀ {d l : ℕ}, DPTheory.PublicAssistedShift.OrderedCuts (DPTheory.PublicAssistedShift.copyCuts d l)
```

### `DPTheory.PublicAssistedShift.copies_model` (`theorem`, L2847)

```lean
theorem DPTheory.PublicAssistedShift.copies_model :
∀ {d l : ℕ} (s : Fin d → DPTheory.PublicAssistedShift.Path l),
  (DPTheory.PublicAssistedShift.model (DPTheory.PublicAssistedShift.copyCuts d l)
      DPTheory.PublicAssistedShift.readCopy fun j => toLex (s j)) =
    DPTheory.PublicAssistedShift.cuts s
```

### `DPTheory.PublicAssistedShift.ordered_boxes` (`theorem`, L2872)

```lean
theorem DPTheory.PublicAssistedShift.ordered_boxes :
∀ {d N : ℕ}, DPTheory.PublicAssistedShift.OrderedCuts (DPTheory.PublicAssistedShift.boxCuts d N)
```

### `DPTheory.PublicAssistedShift.box_model` (`theorem`, L2878)

```lean
theorem DPTheory.PublicAssistedShift.box_model :
∀ {d N : ℕ} (lo hi x : Fin d → Fin N),
  DPTheory.PublicAssistedShift.model (DPTheory.PublicAssistedShift.boxCuts d N)
        (fun x b => decide (∀ (i : Fin (d + d)), b i = true)) (Fin.append hi fun j => (lo j).rev)
        x =
      true ↔
    ∀ (i : Fin d), lo i ≤ x i ∧ x i ≤ hi i
```

### `DPTheory.PublicAssistedShift.copies_vc_upper` (`theorem`, L2891)

```lean
theorem DPTheory.PublicAssistedShift.copies_vc_upper :
∀ {d l k : ℕ} (x : Fin k → DPTheory.PublicAssistedShift.Copies d l),
  (∀ (b : DPTheory.PublicAssistedShift.Path k),
      ∃ s, ∀ (i : Fin k), DPTheory.PublicAssistedShift.cuts s (x i) = b i) →
    k ≤ d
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

### `DPTheory.PublicAssistedShift.two_copy_lower` (`theorem`, L2952)

```lean
theorem DPTheory.PublicAssistedShift.two_copy_lower :
∀ {I : Type} [inst : Fintype I] {n m : ℕ} [inst_1 : MeasurableSpace I] [DiscreteMeasurableSpace I]
  {l : ℕ} (A : DPTheory.PublicAssistedShift.CopyAlg 2 l m n I),
  (∀ (u : Fin m → DPTheory.PublicAssistedShift.Copies 2 l × Bool),
      DPTheory.ProbPureDP (fun z => (A u z).toMeasure) DPTheory.HammingAdj 1) →
    ∀ (dec : I → DPTheory.PublicAssistedShift.Copies 2 l → Bool),
      64 * (n + 8) ≤ l →
        ¬DPTheory.PublicAssistedShift.CopyPAC A dec (1 / 8) fun P Q =>
            DPTheory.PublicAssistedShift.TV P Q (1 / 2)
```

### `DPTheory.PublicAssistedShift.distance_event` (`theorem`, L2970)

```lean
theorem DPTheory.PublicAssistedShift.distance_event :
∀ {X I : Type} [inst : Fintype I] {n : ℕ} {ε δ : ℝ} [inst_1 : MeasurableSpace I]
  [DiscreteMeasurableSpace I] [inst_3 : DecidableEq X] (A : (Fin n → X) → PMF I),
  DPTheory.ProbApproxDP (fun s => (A s).toMeasure) DPTheory.HammingAdj ε δ →
    ∀ (s t : Fin n → X) (E : I → Prop),
      DPTheory.PublicAssistedShift.risk (DPTheory.PublicAssistedShift.law (A s)) E ≤
        Real.exp (↑(DPTheory.HammingDist s t) * ε) *
            DPTheory.PublicAssistedShift.risk (DPTheory.PublicAssistedShift.law (A t)) E +
          DPTheory.PublicAssistedShift.slack n ε δ
```

### `DPTheory.PublicAssistedShift.atom_iid` (`theorem`, L2990)

```lean
theorem DPTheory.PublicAssistedShift.atom_iid :
∀ {X : Type} [inst : Fintype X] {m : ℕ} (x : X) (f : (Fin m → X) → ℝ),
  DPTheory.PublicAssistedShift.avg
      (DPTheory.PublicAssistedShift.iid (DPTheory.PublicAssistedShift.atom x) m) f =
    f fun x_1 => x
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

### `DPTheory.PublicAssistedShift.no_shift` (`theorem`, L3148)

```lean
theorem DPTheory.PublicAssistedShift.no_shift :
∀ {X : Type} [inst : Fintype X] {M κ η : ℝ} (P : DPTheory.PublicAssistedShift.Law X),
  1 ≤ M →
    0 ≤ κ →
      0 ≤ η →
        DPTheory.PublicAssistedShift.Ratio P P M ∧
          DPTheory.PublicAssistedShift.Chi P P κ ∧ DPTheory.PublicAssistedShift.TV P P η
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

### `DPTheory.PublicAssistedShift.pure_depth_breakdown` (`theorem`, L3203)

```lean
theorem DPTheory.PublicAssistedShift.pure_depth_breakdown :
∀ {I : Type} [inst : Fintype I] {η α : ℝ} {d : ℕ} [inst_1 : MeasurableSpace I]
  [DiscreteMeasurableSpace I],
  0 < d →
    η ∈ Set.Icc 0 1 →
      0 ≤ α →
        2 * α < η →
          ∀ (n : ℕ) (ε : ℝ),
            ∃ L,
              ∀ l ≥ L,
                ∀ (m : ℕ) (A : DPTheory.PublicAssistedShift.CopyAlg d l m n I),
                  (∀ (u : Fin m → DPTheory.PublicAssistedShift.Copies d l × Bool),
                      DPTheory.ProbPureDP (fun z => (A u z).toMeasure) DPTheory.HammingAdj ε) →
                    ∀ (dec : I → DPTheory.PublicAssistedShift.Copies d l → Bool),
                      ¬DPTheory.PublicAssistedShift.CopyPAC A dec α fun P Q =>
                          DPTheory.PublicAssistedShift.TV P Q η
```

### `DPTheory.PublicAssistedShift.shift_budget` (`theorem`, L3231)

```lean
theorem DPTheory.PublicAssistedShift.shift_budget :
∀ {X : Type} [inst : Fintype X] {P Q : DPTheory.PublicAssistedShift.Law X} {w a : ℝ},
  DPTheory.PublicAssistedShift.ShiftBudget P Q w a → DPTheory.PublicAssistedShift.Transfer P Q w a
```

### `DPTheory.PublicAssistedShift.log_tail` (`theorem`, L3238)

```lean
theorem DPTheory.PublicAssistedShift.log_tail :
∀ {β b r : ℝ}, 0 < b → 0 < β → Real.log (3 * b / β) ≤ r → b * Real.exp (-r) ≤ β / 3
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

## 5. Index of Remaining Public Declarations (0)

_None._
