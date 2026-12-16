# Kernel SpecAudit Ledger: `PrivateOnlineLearning.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/PrivateOnlineLearning.lean` |
| Module | `DPTheory.Papers.PrivateOnlineLearning` |
| SHA-256 | `1c3f4be2925ea9e8c089c10b264597e5d5f4c520d58d194b82076dacc5710868` |
| Line Count | 4,736 |
| Total Local Kernel Declarations | 668 |
| User-Visible Declarations | 381 (377 public, 4 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 2 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 88 / 88 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 6 |
| Negative-Control / Anti-Gaming Theorems | 4 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (121)

### `DPTheory.PrivateOnlineLearning.Causal` (`def`, L95)

```lean
def DPTheory.PrivateOnlineLearning.Causal :
{T : ℕ} →
  {X A : Type} →
    [inst : MeasurableSpace A] → ((Fin T → X) → MeasureTheory.Measure (Fin T → A)) → Prop
:=
fun {T} {X A} [MeasurableSpace A] M =>
  ∀ (t : Fin T) (x y : Fin T → X),
    (∀ i < t, x i = y i) →
      MeasureTheory.Measure.map (fun a i => a ↑i) (M x) =
        MeasureTheory.Measure.map (fun a i => a ↑i) (M y)
```

### `DPTheory.PrivateOnlineLearning.Word` (`abbrev`, L104)

```lean
abbrev DPTheory.PrivateOnlineLearning.Word :
ℕ → ℕ → Type
:=
fun B n => Fin B → Fin n
```

### `DPTheory.PrivateOnlineLearning.Play` (`abbrev`, L105)

```lean
abbrev DPTheory.PrivateOnlineLearning.Play :
ℕ → ℕ → ℕ → Type
:=
fun B K n => Fin B → Fin K → DPTheory.PrivateOnlineLearning.Word B n
```

### `DPTheory.PrivateOnlineLearning.Game` (`abbrev`, L106)

```lean
abbrev DPTheory.PrivateOnlineLearning.Game :
ℕ → ℕ → ℕ → Type
:=
fun B K n =>
  Fin B →
    Fin K →
      DPTheory.PrivateOnlineLearning.Play B K n → DPTheory.PrivateOnlineLearning.Word B n → Bool
```

### `DPTheory.PrivateOnlineLearning.Legal` (`def`, L108)

```lean
def DPTheory.PrivateOnlineLearning.Legal :
{B K n : ℕ} → DPTheory.PrivateOnlineLearning.Game B K n → Prop
:=
fun {B K n} g =>
  ∀ (b : Fin B) (t : Fin K) (a a' : DPTheory.PrivateOnlineLearning.Play B K n),
    (∀ (j : Fin B) (i : Fin K), j < b ∨ j = b ∧ i < t → a j i = a' j i) → g b t a = g b t a'
```

### `DPTheory.PrivateOnlineLearning.Neighbors` (`def`, L113)

```lean
def DPTheory.PrivateOnlineLearning.Neighbors :
{B K n : ℕ} →
  DPTheory.PrivateOnlineLearning.Game B K n → DPTheory.PrivateOnlineLearning.Game B K n → Prop
:=
fun {B K n} g h =>
  DPTheory.PrivateOnlineLearning.Legal g ∧
    DPTheory.PrivateOnlineLearning.Legal h ∧
      ∃ b t, ∀ (j : Fin B) (i : Fin K), (j, i) ≠ (b, t) → g j i = h j i
```

### `DPTheory.PrivateOnlineLearning.OnlineGame` (`def`, L116)

```lean
def DPTheory.PrivateOnlineLearning.OnlineGame :
{B K n : ℕ} →
  (DPTheory.PrivateOnlineLearning.Game B K n →
      MeasureTheory.Measure (DPTheory.PrivateOnlineLearning.Play B K n)) →
    Prop
:=
fun {B K n} M =>
  ∀ (b : Fin B) (t : Fin K) (g h : DPTheory.PrivateOnlineLearning.Game B K n),
    DPTheory.PrivateOnlineLearning.Legal g →
      DPTheory.PrivateOnlineLearning.Legal h →
        (∀ (j : Fin B) (i : Fin K), j < b ∨ j = b ∧ i < t → g j i = h j i) →
          MeasureTheory.Measure.map (fun a p => a (↑p).1 (↑p).2) (M g) =
            MeasureTheory.Measure.map (fun a p => a (↑p).1 (↑p).2) (M h)
```

### `DPTheory.PrivateOnlineLearning.shift` (`def`, L124)

```lean
def DPTheory.PrivateOnlineLearning.shift :
{B K n : ℕ} → [NeZero n] → Fin B → DPTheory.PrivateOnlineLearning.Play B K n → Fin n
:=
fun {B K n} [NeZero n] b a => ∑ j, if j < b then ∑ i, a j i b else 0
```

### `DPTheory.PrivateOnlineLearning.challenge` (`def`, L128)

```lean
def DPTheory.PrivateOnlineLearning.challenge :
{B K n : ℕ} →
  [NeZero n] → DPTheory.PrivateOnlineLearning.Word B n → DPTheory.PrivateOnlineLearning.Game B K n
:=
fun {B K n} [NeZero n] x b x_1 a w => decide (w b ≠ x b + DPTheory.PrivateOnlineLearning.shift b a)
```

### `DPTheory.PrivateOnlineLearning.hit` (`def`, L176)

```lean
def DPTheory.PrivateOnlineLearning.hit :
{B K n : ℕ} → [NeZero n] → Fin B → Fin K → Fin n → DPTheory.PrivateOnlineLearning.Play B K n → ℝ
:=
fun {B K n} [NeZero n] b t v a =>
  if a b t b - DPTheory.PrivateOnlineLearning.shift b a = v then 1 else 0
```

### `DPTheory.PrivateOnlineLearning.score` (`def`, L179)

```lean
def DPTheory.PrivateOnlineLearning.score :
{B K n : ℕ} →
  [NeZero n] →
    (DPTheory.PrivateOnlineLearning.Game B K n →
        MeasureTheory.Measure (DPTheory.PrivateOnlineLearning.Play B K n)) →
      DPTheory.PrivateOnlineLearning.Word B n → Fin B → Fin K → ℝ
:=
fun {B K n} [NeZero n] M x b t =>
  ∫ (a : DPTheory.PrivateOnlineLearning.Play B K n),
    DPTheory.PrivateOnlineLearning.hit b t (x b) a ∂M (DPTheory.PrivateOnlineLearning.challenge x)
```

### `DPTheory.PrivateOnlineLearning.mistakes` (`def`, L182)

```lean
def DPTheory.PrivateOnlineLearning.mistakes :
{B K n : ℕ} →
  [NeZero n] →
    (DPTheory.PrivateOnlineLearning.Game B K n →
        MeasureTheory.Measure (DPTheory.PrivateOnlineLearning.Play B K n)) →
      DPTheory.PrivateOnlineLearning.Word B n → ℝ
:=
fun {B K n} [NeZero n] M x => ∑ b, ∑ t, (1 - DPTheory.PrivateOnlineLearning.score M x b t)
```

### `DPTheory.PrivateOnlineLearning.slack` (`def`, L199)

```lean
def DPTheory.PrivateOnlineLearning.slack :
ℕ → ℝ → ℝ → ℝ
:=
fun K ε δ => (∑ j ∈ Finset.range K, Real.exp (↑j * ε)) * δ
```

### `DPTheory.PrivateOnlineLearning.projection` (`def`, L252)

```lean
def DPTheory.PrivateOnlineLearning.projection :
{B n : ℕ} →
  DPTheory.PrivateOnlineLearning.Word B n → (DPTheory.PrivateOnlineLearning.Word B n → Bool) → Bool
:=
fun {B n} w z => z w
```

### `DPTheory.PrivateOnlineLearning.properLoss` (`def`, L256)

```lean
def DPTheory.PrivateOnlineLearning.properLoss :
{B K n : ℕ} →
  DPTheory.PrivateOnlineLearning.Game B K n →
    DPTheory.PrivateOnlineLearning.Play B K n → Fin B → Fin K → ℝ
:=
fun {B K n} g a b t =>
  if DPTheory.PrivateOnlineLearning.projection (a b t) (g b t a) ≠ false then 1 else 0
```

### `DPTheory.PrivateOnlineLearning.Shatters` (`def`, L259)

```lean
def DPTheory.PrivateOnlineLearning.Shatters :
ℕ → ℕ → ℕ → Prop
:=
fun B n d =>
  ∃ tree,
    (∀ (i : Fin d) (x y : Fin d → Bool), (∀ j < i, x j = y j) → tree i x = tree i y) ∧
      ∀ (x : Fin d → Bool),
        ∃ w, ∀ (i : Fin d), DPTheory.PrivateOnlineLearning.projection w (tree i x) = x i
```

### `DPTheory.PrivateOnlineLearning.Simplex` (`abbrev`, L420)

```lean
abbrev DPTheory.PrivateOnlineLearning.Simplex :
ℕ → Type
:=
fun N => { p // (∀ (i : Fin N), 0 ≤ p i) ∧ ∑ i, p i = 1 }
```

### `DPTheory.PrivateOnlineLearning.usage` (`def`, L422)

```lean
def DPTheory.PrivateOnlineLearning.usage :
{T N : ℕ} → (Fin T → DPTheory.PrivateOnlineLearning.Simplex N) → ℕ → Fin N → ℝ
:=
fun {T N} p t i => ∑ j, if ↑j < t then ↑(p j) i else 0
```

### `DPTheory.PrivateOnlineLearning.burn` (`def`, L425)

```lean
def DPTheory.PrivateOnlineLearning.burn :
{T N : ℕ} →
  (Fin T → Fin N → Bool) → (Fin T → DPTheory.PrivateOnlineLearning.Simplex N) → Fin T → Fin N → Bool
:=
fun {T N} X p t i => if DPTheory.PrivateOnlineLearning.usage p (↑t) i < 1 then X t i else true
```

### `DPTheory.PrivateOnlineLearning.capped` (`def`, L428)

```lean
def DPTheory.PrivateOnlineLearning.capped :
{T N : ℕ} → (Fin T → DPTheory.PrivateOnlineLearning.Simplex N) → Fin N → ℝ
:=
fun {T N} p i => ∑ t, if DPTheory.PrivateOnlineLearning.usage p (↑t) i < 1 then ↑(p t) i else 0
```

### `DPTheory.PrivateOnlineLearning.signBit` (`def`, L503)

```lean
def DPTheory.PrivateOnlineLearning.signBit :
Bool → ℝ
:=
fun b => if b = true then 1 else -1
```

### `DPTheory.PrivateOnlineLearning.coin` (`def`, L504)

```lean
def DPTheory.PrivateOnlineLearning.coin :
ℝ → ℝ → Bool → ℝ
:=
fun s u b => (1 + s * u * DPTheory.PrivateOnlineLearning.signBit b) / 2
```

### `DPTheory.PrivateOnlineLearning.wt` (`def`, L505)

```lean
def DPTheory.PrivateOnlineLearning.wt :
{T : ℕ} → ℝ → ℝ → (Fin T → Bool) → ℝ
:=
fun {T} s u x => ∏ i, DPTheory.PrivateOnlineLearning.coin s u (x i)
```

### `DPTheory.PrivateOnlineLearning.iid` (`def`, L506)

```lean
def DPTheory.PrivateOnlineLearning.iid :
{T : ℕ} → ℝ → ((Fin T → Bool) → ℝ) → ℝ → ℝ
:=
fun {T} s f u => ∑ x, DPTheory.PrivateOnlineLearning.wt s u x * f x
```

### `DPTheory.PrivateOnlineLearning.beta` (`def`, L566)

```lean
def DPTheory.PrivateOnlineLearning.beta :
ℝ → ℝ
:=
fun u => 3 / 4 * (1 - u ^ 2)
```

### `DPTheory.PrivateOnlineLearning.kernel` (`def`, L567)

```lean
def DPTheory.PrivateOnlineLearning.kernel :
ℝ → ℝ
:=
fun u => 3 / 16 * (1 - u ^ 2) ^ 2
```

### `DPTheory.PrivateOnlineLearning.Action` (`abbrev`, L631)

```lean
abbrev DPTheory.PrivateOnlineLearning.Action :
Set ℝ
:=
Set.Icc (-1) 1
```

### `DPTheory.PrivateOnlineLearning.Learner` (`abbrev`, L632)

```lean
abbrev DPTheory.PrivateOnlineLearning.Learner :
ℕ → Type
:=
fun T => (Fin T → Bool) → MeasureTheory.Measure (Fin T → ↑DPTheory.PrivateOnlineLearning.Action)
```

### `DPTheory.PrivateOnlineLearning.pred` (`def`, L633)

```lean
def DPTheory.PrivateOnlineLearning.pred :
{T : ℕ} → DPTheory.PrivateOnlineLearning.Learner T → Fin T → (Fin T → Bool) → ℝ
:=
fun {T} M t x =>
  2 * ∫ (a : Fin T → ↑DPTheory.PrivateOnlineLearning.Action), (↑(a t) + 1) / 2 ∂M x - 1
```

### `DPTheory.PrivateOnlineLearning.bayesRegret` (`def`, L694)

```lean
def DPTheory.PrivateOnlineLearning.bayesRegret :
{T : ℕ} → DPTheory.PrivateOnlineLearning.Learner T → ℝ → ℝ
:=
fun {T} M s =>
  ∑ t,
    ∫ (u : ℝ) in -1..1,
      DPTheory.PrivateOnlineLearning.beta u *
        (s * |u| -
          DPTheory.PrivateOnlineLearning.iid s
            (fun x =>
              DPTheory.PrivateOnlineLearning.signBit (x t) *
                DPTheory.PrivateOnlineLearning.pred M t x)
            u)
```

### `DPTheory.PrivateOnlineLearning.gaussianVecMech` (`def`, L1125)

```lean
def DPTheory.PrivateOnlineLearning.gaussianVecMech :
{α : Type u_1} →
  {ι : Type u_2} → [Fintype ι] → (α → ι → ℝ) → NNReal → α → MeasureTheory.Measure (ι → ℝ)
:=
fun {α} {ι} [Fintype ι] q v x =>
  MeasureTheory.Measure.pi fun i => DPTheory.gaussianMech (fun a => q a i) v x
```

### `DPTheory.PrivateOnlineLearning.DyadicNode` (`abbrev`, L1312)

```lean
abbrev DPTheory.PrivateOnlineLearning.DyadicNode :
ℕ → Type
:=
fun L => (lvl : Fin (L + 1)) × Fin (2 ^ ↑lvl)
```

### `DPTheory.PrivateOnlineLearning.dyadicLeft` (`def`, L1316)

```lean
def DPTheory.PrivateOnlineLearning.dyadicLeft :
(L : ℕ) → DPTheory.PrivateOnlineLearning.DyadicNode L → ℕ
:=
fun L node => ↑node.snd * 2 ^ (L - ↑node.fst)
```

### `DPTheory.PrivateOnlineLearning.dyadicRight` (`def`, L1320)

```lean
def DPTheory.PrivateOnlineLearning.dyadicRight :
(L : ℕ) → DPTheory.PrivateOnlineLearning.DyadicNode L → ℕ
:=
fun L node => (↑node.snd + 1) * 2 ^ (L - ↑node.fst)
```

### `DPTheory.PrivateOnlineLearning.dyadicNodeSum` (`def`, L1324)

```lean
def DPTheory.PrivateOnlineLearning.dyadicNodeSum :
{N : ℕ} → (L : ℕ) → (Fin N → ℝ) → DPTheory.PrivateOnlineLearning.DyadicNode L → ℝ
:=
fun {N} L Δ node =>
  ∑ i,
    if
        DPTheory.PrivateOnlineLearning.dyadicLeft L node ≤ ↑i ∧
          ↑i < DPTheory.PrivateOnlineLearning.dyadicRight L node then
      Δ i
    else 0
```

### `DPTheory.PrivateOnlineLearning.dyadicPrefixNodesAux` (`def`, L1343)

```lean
def DPTheory.PrivateOnlineLearning.dyadicPrefixNodesAux :
(L k : ℕ) → k ≤ L → ℕ → Finset (DPTheory.PrivateOnlineLearning.DyadicNode L)
:=
fun L x x_1 x_2 =>
  Nat.brecOn (motive := fun x => x ≤ L → ℕ → Finset (DPTheory.PrivateOnlineLearning.DyadicNode L)) x
    (DPTheory.PrivateOnlineLearning.dyadicPrefixNodesAux._f L) x_1 x_2
```

### `DPTheory.PrivateOnlineLearning.dyadicPrefixNodes` (`def`, L1356)

```lean
def DPTheory.PrivateOnlineLearning.dyadicPrefixNodes :
(L : ℕ) → ℕ → Finset (DPTheory.PrivateOnlineLearning.DyadicNode L)
:=
fun L t => DPTheory.PrivateOnlineLearning.dyadicPrefixNodesAux L L ⋯ t
```

### `DPTheory.PrivateOnlineLearning.clip` (`def`, L1603)

```lean
def DPTheory.PrivateOnlineLearning.clip :
ℝ → ℝ → ℝ
:=
fun r y => max (-1) (min 1 (-y / r))
```

### `DPTheory.PrivateOnlineLearning.Node` (`abbrev`, L1686)

```lean
abbrev DPTheory.PrivateOnlineLearning.Node :
ℕ → ℕ → Type
:=
fun T L => DPTheory.PrivateOnlineLearning.DyadicNode L ⊕ Fin T × Fin (L + 1)
```

### `DPTheory.PrivateOnlineLearning.query` (`def`, L1687)

```lean
def DPTheory.PrivateOnlineLearning.query :
{T : ℕ} →
  (L : ℕ) →
    (Fin T → ↑DPTheory.PrivateOnlineLearning.Action) → DPTheory.PrivateOnlineLearning.Node T L → ℝ
:=
fun {T} L g => Sum.elim (DPTheory.PrivateOnlineLearning.dyadicNodeSum L fun i => ↑(g i)) fun x => 0
```

### `DPTheory.PrivateOnlineLearning.cells` (`def`, L1690)

```lean
def DPTheory.PrivateOnlineLearning.cells :
{T : ℕ} → (L : ℕ) → Fin T → Finset (DPTheory.PrivateOnlineLearning.Node T L)
:=
fun {T} L t =>
  let S := DPTheory.PrivateOnlineLearning.dyadicPrefixNodes L ↑t;
  S.disjSum (Finset.map { toFun := fun i => (t, Fin.castLE ⋯ i), inj' := ⋯ } Finset.univ)
```

### `DPTheory.PrivateOnlineLearning.noise` (`def`, L1736)

```lean
def DPTheory.PrivateOnlineLearning.noise :
(T L : ℕ) → NNReal → MeasureTheory.Measure (DPTheory.PrivateOnlineLearning.Node T L → ℝ)
:=
fun T L v => MeasureTheory.Measure.pi fun x => ProbabilityTheory.gaussianReal 0 v
```

### `DPTheory.PrivateOnlineLearning.decode` (`def`, L1764)

```lean
def DPTheory.PrivateOnlineLearning.decode :
(T L : ℕ) → ℝ → (DPTheory.PrivateOnlineLearning.Node T L → ℝ) → Fin T → ℝ
:=
fun T L r z t =>
  DPTheory.PrivateOnlineLearning.clip r (∑ i ∈ DPTheory.PrivateOnlineLearning.cells L t, z i)
```

### `DPTheory.PrivateOnlineLearning.padded` (`def`, L1770)

```lean
def DPTheory.PrivateOnlineLearning.padded :
{T : ℕ} →
  ℕ →
    ℝ →
      NNReal → (Fin T → ↑DPTheory.PrivateOnlineLearning.Action) → MeasureTheory.Measure (Fin T → ℝ)
:=
fun {T} L r v g =>
  MeasureTheory.Measure.map (DPTheory.PrivateOnlineLearning.decode T L r)
    (DPTheory.PrivateOnlineLearning.gaussianVecMech (DPTheory.PrivateOnlineLearning.query L) v g)
```

### `DPTheory.PrivateOnlineLearning.regret` (`def`, L1826)

```lean
def DPTheory.PrivateOnlineLearning.regret :
{T : ℕ} →
  ℕ →
    ℝ →
      NNReal →
        (Fin T → ↑DPTheory.PrivateOnlineLearning.Action) →
          ↑DPTheory.PrivateOnlineLearning.Action → ℝ
:=
fun {T} L r v g u =>
  ∑ t, ∫ (a : Fin T → ℝ), ↑(g t) * (a t - ↑u) ∂DPTheory.PrivateOnlineLearning.padded L r v g
```

### `DPTheory.PrivateOnlineLearning.VectorTree.E` (`abbrev`, L1908)

```lean
abbrev DPTheory.PrivateOnlineLearning.VectorTree.E :
ℕ → Type
:=
fun d => EuclideanSpace ℝ (Fin d)
```

### `DPTheory.PrivateOnlineLearning.VectorTree.Ball` (`abbrev`, L1909)

```lean
abbrev DPTheory.PrivateOnlineLearning.VectorTree.Ball :
ℕ → Type
:=
fun d => { x // ‖x‖ ≤ 1 }
```

### `DPTheory.PrivateOnlineLearning.VectorTree.play` (`def`, L1911)

```lean
def DPTheory.PrivateOnlineLearning.VectorTree.play :
{d : ℕ} →
  ℝ → DPTheory.PrivateOnlineLearning.VectorTree.E d → DPTheory.PrivateOnlineLearning.VectorTree.E d
:=
fun {d} r y => -(max r ‖y‖)⁻¹ • y
```

### `DPTheory.PrivateOnlineLearning.VectorTree.tree` (`def`, L2015)

```lean
def DPTheory.PrivateOnlineLearning.VectorTree.tree :
{d T : ℕ} →
  (L : ℕ) →
    (Fin T → DPTheory.PrivateOnlineLearning.VectorTree.Ball d) →
      Fin d × DPTheory.PrivateOnlineLearning.Node T L → ℝ
:=
fun {d T} L g i =>
  Sum.elim (DPTheory.PrivateOnlineLearning.dyadicNodeSum L fun t => (↑(g t)).ofLp i.1) (fun x => 0)
    i.2
```

### `DPTheory.PrivateOnlineLearning.VectorTree.total` (`def`, L2061)

```lean
def DPTheory.PrivateOnlineLearning.VectorTree.total :
{d T L : ℕ} →
  Fin T →
    (Fin d × DPTheory.PrivateOnlineLearning.Node T L → ℝ) →
      DPTheory.PrivateOnlineLearning.VectorTree.E d
:=
fun {d T L} t z => WithLp.toLp 2 fun j => ∑ i ∈ DPTheory.PrivateOnlineLearning.cells L t, z (j, i)
```

### `DPTheory.PrivateOnlineLearning.VectorTree.draw` (`def`, L2077)

```lean
def DPTheory.PrivateOnlineLearning.VectorTree.draw :
(d T L : ℕ) → NNReal → MeasureTheory.Measure (Fin d × DPTheory.PrivateOnlineLearning.Node T L → ℝ)
:=
fun d T L v => MeasureTheory.Measure.pi fun x => ProbabilityTheory.gaussianReal 0 v
```

### `DPTheory.PrivateOnlineLearning.VectorTree.normal` (`def`, L2080)

```lean
def DPTheory.PrivateOnlineLearning.VectorTree.normal :
(d : ℕ) → NNReal → MeasureTheory.Measure (Fin d → ℝ)
:=
fun d v => MeasureTheory.Measure.pi fun x => ProbabilityTheory.gaussianReal 0 v
```

### `DPTheory.PrivateOnlineLearning.VectorTree.act` (`def`, L2102)

```lean
def DPTheory.PrivateOnlineLearning.VectorTree.act :
{d : ℕ} →
  {r : ℝ} →
    0 < r →
      DPTheory.PrivateOnlineLearning.VectorTree.E d →
        DPTheory.PrivateOnlineLearning.VectorTree.Ball d
:=
fun {d} {r} hr y => ⟨DPTheory.PrivateOnlineLearning.VectorTree.play r y, ⋯⟩
```

### `DPTheory.PrivateOnlineLearning.VectorTree.release` (`def`, L2108)

```lean
def DPTheory.PrivateOnlineLearning.VectorTree.release :
{d T L : ℕ} →
  {r : ℝ} →
    0 < r →
      (Fin d × DPTheory.PrivateOnlineLearning.Node T L → ℝ) →
        Fin T → DPTheory.PrivateOnlineLearning.VectorTree.Ball d
:=
fun {d T L} {r} hr z t =>
  DPTheory.PrivateOnlineLearning.VectorTree.act hr
    (DPTheory.PrivateOnlineLearning.VectorTree.total t z)
```

### `DPTheory.PrivateOnlineLearning.VectorTree.algorithm` (`def`, L2114)

```lean
def DPTheory.PrivateOnlineLearning.VectorTree.algorithm :
{d T : ℕ} →
  ℕ →
    {r : ℝ} →
      0 < r →
        NNReal →
          (Fin T → DPTheory.PrivateOnlineLearning.VectorTree.Ball d) →
            MeasureTheory.Measure (Fin T → DPTheory.PrivateOnlineLearning.VectorTree.Ball d)
:=
fun {d T} L {r} hr v g =>
  MeasureTheory.Measure.map (DPTheory.PrivateOnlineLearning.VectorTree.release hr)
    (DPTheory.PrivateOnlineLearning.gaussianVecMech
      (DPTheory.PrivateOnlineLearning.VectorTree.tree L) v g)
```

### `DPTheory.PrivateOnlineLearning.VectorTree.Policy` (`abbrev`, L2176)

```lean
abbrev DPTheory.PrivateOnlineLearning.VectorTree.Policy :
ℕ → ℕ → Type
:=
fun T d =>
  (Fin T → DPTheory.PrivateOnlineLearning.VectorTree.Ball d) →
    MeasureTheory.Measure (Fin T → DPTheory.PrivateOnlineLearning.VectorTree.Ball d)
```

### `DPTheory.PrivateOnlineLearning.VectorTree.risk` (`def`, L2178)

```lean
def DPTheory.PrivateOnlineLearning.VectorTree.risk :
{d T : ℕ} →
  DPTheory.PrivateOnlineLearning.VectorTree.Policy T d →
    (Fin T → DPTheory.PrivateOnlineLearning.VectorTree.Ball d) →
      DPTheory.PrivateOnlineLearning.VectorTree.Ball d → ℝ
:=
fun {d T} M g u =>
  ∑ t,
    ∫ (a : Fin T → DPTheory.PrivateOnlineLearning.VectorTree.Ball d),
      inner ℝ (↑(g t)) (↑(a t) - ↑u) ∂M g
```

### `DPTheory.PrivateOnlineLearning.VectorTree.Col` (`abbrev`, L2291)

```lean
abbrev DPTheory.PrivateOnlineLearning.VectorTree.Col :
ℕ → Type
:=
fun T => Fin T → Bool
```

### `DPTheory.PrivateOnlineLearning.VectorTree.Data` (`abbrev`, L2292)

```lean
abbrev DPTheory.PrivateOnlineLearning.VectorTree.Data :
ℕ → ℕ → Type
:=
fun T d => Fin d → DPTheory.PrivateOnlineLearning.VectorTree.Col T
```

### `DPTheory.PrivateOnlineLearning.VectorTree.prob` (`def`, L2294)

```lean
def DPTheory.PrivateOnlineLearning.VectorTree.prob :
{T : ℕ} → ℝ → DPTheory.PrivateOnlineLearning.VectorTree.Col T → ℝ
:=
fun {T} s x =>
  ∫ (u : ℝ) in -1..1,
    DPTheory.PrivateOnlineLearning.beta u * DPTheory.PrivateOnlineLearning.wt s u x
```

### `DPTheory.PrivateOnlineLearning.VectorTree.density` (`def`, L2296)

```lean
def DPTheory.PrivateOnlineLearning.VectorTree.density :
{T : ℕ} → ℝ → Fin T → DPTheory.PrivateOnlineLearning.VectorTree.Col T → ℝ → ℝ
:=
fun {T} s t x u =>
  DPTheory.PrivateOnlineLearning.kernel u * (s / 2 * DPTheory.PrivateOnlineLearning.signBit (x t)) *
    ∏ i ∈ Finset.univ.erase t, DPTheory.PrivateOnlineLearning.coin s u (x i)
```

### `DPTheory.PrivateOnlineLearning.VectorTree.coeff` (`def`, L2299)

```lean
def DPTheory.PrivateOnlineLearning.VectorTree.coeff :
{T : ℕ} → ℝ → Fin T → DPTheory.PrivateOnlineLearning.VectorTree.Col T → ℝ
:=
fun {T} s t x => ∫ (u : ℝ) in -1..1, DPTheory.PrivateOnlineLearning.VectorTree.density s t x u
```

### `DPTheory.PrivateOnlineLearning.VectorTree.score` (`def`, L2302)

```lean
def DPTheory.PrivateOnlineLearning.VectorTree.score :
{T : ℕ} → ℝ → Fin T → DPTheory.PrivateOnlineLearning.VectorTree.Col T → ℝ
:=
fun {T} s t x =>
  DPTheory.PrivateOnlineLearning.VectorTree.coeff s t x /
    DPTheory.PrivateOnlineLearning.VectorTree.prob s x
```

### `DPTheory.PrivateOnlineLearning.VectorTree.Blind` (`def`, L2378)

```lean
def DPTheory.PrivateOnlineLearning.VectorTree.Blind :
{T : ℕ} → Fin T → (DPTheory.PrivateOnlineLearning.VectorTree.Col T → ℝ) → Prop
:=
fun {T} t f => ∀ (x : Fin T → Bool) (b : Bool), f (Function.update x t b) = f x
```

### `DPTheory.PrivateOnlineLearning.VectorTree.best` (`def`, L2403)

```lean
def DPTheory.PrivateOnlineLearning.VectorTree.best :
{T : ℕ} → DPTheory.PrivateOnlineLearning.VectorTree.Col T → ℝ
:=
fun {T} x => if 0 ≤ ∑ t, DPTheory.PrivateOnlineLearning.signBit (x t) then 1 else -1
```

### `DPTheory.PrivateOnlineLearning.VectorTree.weight` (`def`, L2437)

```lean
def DPTheory.PrivateOnlineLearning.VectorTree.weight :
{d T : ℕ} → ℝ → DPTheory.PrivateOnlineLearning.VectorTree.Data T d → ℝ
:=
fun {d T} s x => ∏ j, DPTheory.PrivateOnlineLearning.VectorTree.prob s (x j)
```

### `DPTheory.PrivateOnlineLearning.VectorTree.coord` (`def`, L2494)

```lean
def DPTheory.PrivateOnlineLearning.VectorTree.coord :
{d T : ℕ} →
  Fin T → (j : Fin d) → (Fin T → DPTheory.PrivateOnlineLearning.VectorTree.Ball d) → (fun x => ℝ) j
:=
fun {d T} t j a => (↑(a t)).ofLp j
```

### `DPTheory.PrivateOnlineLearning.VectorTree.traceRow` (`def`, L2515)

```lean
def DPTheory.PrivateOnlineLearning.VectorTree.traceRow :
{d T : ℕ} →
  ℝ →
    Fin T →
      Fin T →
        DPTheory.PrivateOnlineLearning.VectorTree.Data T d →
          (Fin T → DPTheory.PrivateOnlineLearning.VectorTree.Ball d) → ℝ
:=
fun {d T} s i t x a =>
  ∑ j,
    DPTheory.PrivateOnlineLearning.VectorTree.score s i (x j) *
      DPTheory.PrivateOnlineLearning.VectorTree.coord t j a
```

### `DPTheory.PrivateOnlineLearning.VectorTree.pack` (`def`, L2634)

```lean
def DPTheory.PrivateOnlineLearning.VectorTree.pack :
{d : ℕ} →
  (z : Fin d → ℝ) → (∀ (j : Fin d), |z j| = 1) → DPTheory.PrivateOnlineLearning.VectorTree.Ball d
:=
fun {d} z hz => ⟨WithLp.toLp 2 fun j => z j / √↑d, ⋯⟩
```

### `DPTheory.PrivateOnlineLearning.VectorTree.gradients` (`def`, L2645)

```lean
def DPTheory.PrivateOnlineLearning.VectorTree.gradients :
{d T : ℕ} →
  DPTheory.PrivateOnlineLearning.VectorTree.Data T d →
    Fin T → DPTheory.PrivateOnlineLearning.VectorTree.Ball d
:=
fun {d T} x t =>
  DPTheory.PrivateOnlineLearning.VectorTree.pack
    (fun j => -DPTheory.PrivateOnlineLearning.signBit (x j t)) ⋯
```

### `DPTheory.PrivateOnlineLearning.VectorTree.benchmark` (`def`, L2648)

```lean
def DPTheory.PrivateOnlineLearning.VectorTree.benchmark :
{d T : ℕ} →
  DPTheory.PrivateOnlineLearning.VectorTree.Data T d →
    DPTheory.PrivateOnlineLearning.VectorTree.Ball d
:=
fun {d T} x =>
  DPTheory.PrivateOnlineLearning.VectorTree.pack
    (fun j => DPTheory.PrivateOnlineLearning.VectorTree.best (x j)) ⋯
```

### `DPTheory.PrivateOnlineLearning.VectorTree.mean` (`def`, L2690)

```lean
def DPTheory.PrivateOnlineLearning.VectorTree.mean :
{d T : ℕ} →
  DPTheory.PrivateOnlineLearning.VectorTree.Policy T d →
    Fin T → (j : Fin d) → DPTheory.PrivateOnlineLearning.VectorTree.Data T d → (fun x => ℝ) j
:=
fun {d T} M t j x =>
  ∫ (a : Fin T → DPTheory.PrivateOnlineLearning.VectorTree.Ball d),
    DPTheory.PrivateOnlineLearning.VectorTree.coord t j
      a ∂M (DPTheory.PrivateOnlineLearning.VectorTree.gradients x)
```

### `DPTheory.PrivateOnlineLearning.VectorTree.reward` (`def`, L2711)

```lean
def DPTheory.PrivateOnlineLearning.VectorTree.reward :
{d T : ℕ} →
  DPTheory.PrivateOnlineLearning.VectorTree.Policy T d →
    Fin T → DPTheory.PrivateOnlineLearning.VectorTree.Data T d → ℝ
:=
fun {d T} M t x =>
  ∑ j,
    DPTheory.PrivateOnlineLearning.signBit (x j t) *
      DPTheory.PrivateOnlineLearning.VectorTree.mean M t j x
```

### `DPTheory.PrivateOnlineLearning.Adaptive.Z` (`def`, L2948)

```lean
def DPTheory.PrivateOnlineLearning.Adaptive.Z :
ℕ → ℝ
:=
fun m => ∫ (u : ℝ) in -1..1, (1 - u ^ 2) ^ m
```

### `DPTheory.PrivateOnlineLearning.Adaptive.prior` (`def`, L2949)

```lean
def DPTheory.PrivateOnlineLearning.Adaptive.prior :
ℕ → ℝ → ℝ
:=
fun m u => (1 - u ^ 2) ^ m / DPTheory.PrivateOnlineLearning.Adaptive.Z m
```

### `DPTheory.PrivateOnlineLearning.Adaptive.steinK` (`def`, L2950)

```lean
def DPTheory.PrivateOnlineLearning.Adaptive.steinK :
ℕ → ℝ → ℝ
:=
fun m u => (1 - u ^ 2) ^ (m + 1) / (DPTheory.PrivateOnlineLearning.Adaptive.Z m * (2 * (↑m + 1)))
```

### `DPTheory.PrivateOnlineLearning.Adaptive.scale` (`def`, L2951)

```lean
def DPTheory.PrivateOnlineLearning.Adaptive.scale :
ℕ → ℝ → ℝ
:=
fun m s => 3 * s / (4 * (↑m + 1))
```

### `DPTheory.PrivateOnlineLearning.Adaptive.prob` (`def`, L2999)

```lean
def DPTheory.PrivateOnlineLearning.Adaptive.prob :
{T : ℕ} → ℕ → ℝ → DPTheory.PrivateOnlineLearning.VectorTree.Col T → ℝ
:=
fun {T} m s x =>
  ∫ (u : ℝ) in -1..1,
    DPTheory.PrivateOnlineLearning.Adaptive.prior m u * DPTheory.PrivateOnlineLearning.wt s u x
```

### `DPTheory.PrivateOnlineLearning.Adaptive.density` (`def`, L3001)

```lean
def DPTheory.PrivateOnlineLearning.Adaptive.density :
{T : ℕ} → ℕ → ℝ → Fin T → DPTheory.PrivateOnlineLearning.VectorTree.Col T → ℝ → ℝ
:=
fun {T} m s t x u =>
  DPTheory.PrivateOnlineLearning.Adaptive.steinK m u *
      (s / 2 * DPTheory.PrivateOnlineLearning.signBit (x t)) *
    ∏ i ∈ Finset.univ.erase t, DPTheory.PrivateOnlineLearning.coin s u (x i)
```

### `DPTheory.PrivateOnlineLearning.Adaptive.coeff` (`def`, L3004)

```lean
def DPTheory.PrivateOnlineLearning.Adaptive.coeff :
{T : ℕ} → ℕ → ℝ → Fin T → DPTheory.PrivateOnlineLearning.VectorTree.Col T → ℝ
:=
fun {T} m s t x => ∫ (u : ℝ) in -1..1, DPTheory.PrivateOnlineLearning.Adaptive.density m s t x u
```

### `DPTheory.PrivateOnlineLearning.Adaptive.score` (`def`, L3007)

```lean
def DPTheory.PrivateOnlineLearning.Adaptive.score :
{T : ℕ} → ℕ → ℝ → Fin T → DPTheory.PrivateOnlineLearning.VectorTree.Col T → ℝ
:=
fun {T} m s t x =>
  DPTheory.PrivateOnlineLearning.Adaptive.coeff m s t x /
    DPTheory.PrivateOnlineLearning.Adaptive.prob m s x
```

### `DPTheory.PrivateOnlineLearning.Adaptive.Blind` (`def`, L3084)

```lean
def DPTheory.PrivateOnlineLearning.Adaptive.Blind :
{T : ℕ} → Fin T → (DPTheory.PrivateOnlineLearning.VectorTree.Col T → ℝ) → Prop
:=
fun {T} t f => ∀ (x : Fin T → Bool) (b : Bool), f (Function.update x t b) = f x
```

### `DPTheory.PrivateOnlineLearning.Adaptive.weight` (`def`, L3109)

```lean
def DPTheory.PrivateOnlineLearning.Adaptive.weight :
{T d : ℕ} → ℕ → ℝ → DPTheory.PrivateOnlineLearning.VectorTree.Data T d → ℝ
:=
fun {T d} m s x => ∏ j, DPTheory.PrivateOnlineLearning.Adaptive.prob m s (x j)
```

### `DPTheory.PrivateOnlineLearning.Adaptive.mark` (`def`, L3165)

```lean
def DPTheory.PrivateOnlineLearning.Adaptive.mark :
{T : ℕ} → ℝ → DPTheory.PrivateOnlineLearning.VectorTree.Col T → ℝ
:=
fun {T} s x => if ↑T * s / 4 ≤ ∑ t, DPTheory.PrivateOnlineLearning.signBit (x t) then 1 else 0
```

### `DPTheory.PrivateOnlineLearning.Adaptive.Law` (`abbrev`, L3240)

```lean
abbrev DPTheory.PrivateOnlineLearning.Adaptive.Law :
ℕ → ℕ → Type
:=
fun T d => MeasureTheory.Measure (Fin T → DPTheory.PrivateOnlineLearning.Simplex d)
```

### `DPTheory.PrivateOnlineLearning.Adaptive.coord` (`def`, L3241)

```lean
def DPTheory.PrivateOnlineLearning.Adaptive.coord :
{T d : ℕ} → Fin d → (Fin T → DPTheory.PrivateOnlineLearning.Simplex d) → ℝ
:=
fun {T d} j a => DPTheory.PrivateOnlineLearning.capped a j
```

### `DPTheory.PrivateOnlineLearning.Adaptive.active` (`def`, L3243)

```lean
def DPTheory.PrivateOnlineLearning.Adaptive.active :
{T d : ℕ} → Fin T → Fin d → (Fin T → DPTheory.PrivateOnlineLearning.Simplex d) → ℝ
:=
fun {T d} t j a => if DPTheory.PrivateOnlineLearning.usage a (↑t) j < 1 then ↑(a t) j else 0
```

### `DPTheory.PrivateOnlineLearning.Adaptive.traceRow` (`def`, L3275)

```lean
def DPTheory.PrivateOnlineLearning.Adaptive.traceRow :
{T d : ℕ} →
  ℕ →
    ℝ →
      Fin T →
        DPTheory.PrivateOnlineLearning.VectorTree.Data T d →
          (Fin T → DPTheory.PrivateOnlineLearning.Simplex d) → ℝ
:=
fun {T d} m s i x a =>
  ∑ j,
    DPTheory.PrivateOnlineLearning.Adaptive.score m s i (x j) *
      DPTheory.PrivateOnlineLearning.Adaptive.coord j a
```

### `DPTheory.PrivateOnlineLearning.Adaptive.Plays` (`abbrev`, L3393)

```lean
abbrev DPTheory.PrivateOnlineLearning.Adaptive.Plays :
ℕ → ℕ → Type
:=
fun T d => Fin T → DPTheory.PrivateOnlineLearning.Simplex d
```

### `DPTheory.PrivateOnlineLearning.Adaptive.Strategy` (`abbrev`, L3394)

```lean
abbrev DPTheory.PrivateOnlineLearning.Adaptive.Strategy :
ℕ → ℕ → Type
:=
fun T d => Fin T → DPTheory.PrivateOnlineLearning.Adaptive.Plays T d → Fin d → Bool
```

### `DPTheory.PrivateOnlineLearning.Adaptive.Player` (`abbrev`, L3395)

```lean
abbrev DPTheory.PrivateOnlineLearning.Adaptive.Player :
ℕ → ℕ → Type
:=
fun T d =>
  DPTheory.PrivateOnlineLearning.Adaptive.Strategy T d →
    DPTheory.PrivateOnlineLearning.Adaptive.Law T d
```

### `DPTheory.PrivateOnlineLearning.Adaptive.legal` (`def`, L3397)

```lean
def DPTheory.PrivateOnlineLearning.Adaptive.legal :
{T d : ℕ} → DPTheory.PrivateOnlineLearning.Adaptive.Strategy T d → Prop
:=
fun {T d} B =>
  ∀ (t : Fin T) (a b : DPTheory.PrivateOnlineLearning.Adaptive.Plays T d),
    (∀ i < t, a i = b i) → B t a = B t b
```

### `DPTheory.PrivateOnlineLearning.Adaptive.adjacent` (`def`, L3400)

```lean
def DPTheory.PrivateOnlineLearning.Adaptive.adjacent :
{T d : ℕ} →
  DPTheory.PrivateOnlineLearning.Adaptive.Strategy T d →
    DPTheory.PrivateOnlineLearning.Adaptive.Strategy T d → Prop
:=
fun {T d} B C =>
  DPTheory.PrivateOnlineLearning.Adaptive.legal B ∧
    DPTheory.PrivateOnlineLearning.Adaptive.legal C ∧ ∃ i, ∀ (t : Fin T), t ≠ i → B t = C t
```

### `DPTheory.PrivateOnlineLearning.Adaptive.attack` (`def`, L3403)

```lean
def DPTheory.PrivateOnlineLearning.Adaptive.attack :
{T d : ℕ} →
  DPTheory.PrivateOnlineLearning.VectorTree.Data T d →
    DPTheory.PrivateOnlineLearning.Adaptive.Strategy T d
:=
fun {T d} x t a => DPTheory.PrivateOnlineLearning.burn (fun i j => !x j i) a t
```

### `DPTheory.PrivateOnlineLearning.Adaptive.playMean` (`def`, L3454)

```lean
def DPTheory.PrivateOnlineLearning.Adaptive.playMean :
{T d : ℕ} →
  DPTheory.PrivateOnlineLearning.Adaptive.Player T d →
    Fin T → Fin d → DPTheory.PrivateOnlineLearning.VectorTree.Data T d → ℝ
:=
fun {T d} P t j x =>
  ∫ (a : Fin T → DPTheory.PrivateOnlineLearning.Simplex d),
    DPTheory.PrivateOnlineLearning.Adaptive.active t j
      a ∂P (DPTheory.PrivateOnlineLearning.Adaptive.attack x)
```

### `DPTheory.PrivateOnlineLearning.Adaptive.advantage` (`def`, L3489)

```lean
def DPTheory.PrivateOnlineLearning.Adaptive.advantage :
{T d : ℕ} →
  DPTheory.PrivateOnlineLearning.Adaptive.Player T d →
    DPTheory.PrivateOnlineLearning.VectorTree.Data T d → ℝ
:=
fun {T d} P x =>
  ∑ j,
    ∑ t,
      DPTheory.PrivateOnlineLearning.signBit (x j t) *
        DPTheory.PrivateOnlineLearning.Adaptive.playMean P t j x
```

### `DPTheory.PrivateOnlineLearning.Adaptive.countGood` (`def`, L3524)

```lean
def DPTheory.PrivateOnlineLearning.Adaptive.countGood :
{T d : ℕ} → ℝ → DPTheory.PrivateOnlineLearning.VectorTree.Data T d → ℝ
:=
fun {T d} s x => ∑ j, DPTheory.PrivateOnlineLearning.Adaptive.mark s (x j)
```

### `DPTheory.PrivateOnlineLearning.Adaptive.net` (`def`, L3562)

```lean
def DPTheory.PrivateOnlineLearning.Adaptive.net :
{T d : ℕ} →
  DPTheory.PrivateOnlineLearning.Adaptive.Strategy T d →
    Fin T → Fin d → DPTheory.PrivateOnlineLearning.Adaptive.Plays T d → ℝ
:=
fun {T d} B t j a => if B t a j = true then -1 else 1
```

### `DPTheory.PrivateOnlineLearning.Adaptive.champion` (`def`, L3566)

```lean
def DPTheory.PrivateOnlineLearning.Adaptive.champion :
{T d : ℕ} →
  [NeZero d] →
    DPTheory.PrivateOnlineLearning.Adaptive.Strategy T d →
      DPTheory.PrivateOnlineLearning.Adaptive.Plays T d → ℝ
:=
fun {T d} [NeZero d] B =>
  Finset.univ.sup' ⋯ fun j a => ∑ t, DPTheory.PrivateOnlineLearning.Adaptive.net B t j a
```

### `DPTheory.PrivateOnlineLearning.Adaptive.earned` (`def`, L3569)

```lean
def DPTheory.PrivateOnlineLearning.Adaptive.earned :
{T d : ℕ} →
  DPTheory.PrivateOnlineLearning.Adaptive.Strategy T d →
    DPTheory.PrivateOnlineLearning.Adaptive.Plays T d → ℝ
:=
fun {T d} B a => ∑ j, ∑ t, DPTheory.PrivateOnlineLearning.Adaptive.net B t j a * ↑(a t) j
```

### `DPTheory.PrivateOnlineLearning.Adaptive.regret` (`def`, L3572)

```lean
def DPTheory.PrivateOnlineLearning.Adaptive.regret :
{T d : ℕ} →
  [NeZero d] →
    DPTheory.PrivateOnlineLearning.Adaptive.Player T d →
      DPTheory.PrivateOnlineLearning.Adaptive.Strategy T d → ℝ
:=
fun {T d} [NeZero d] P B =>
  ∫ (a : Fin T → DPTheory.PrivateOnlineLearning.Simplex d),
    (DPTheory.PrivateOnlineLearning.Adaptive.champion B a -
        DPTheory.PrivateOnlineLearning.Adaptive.earned B a) /
      2 ∂P B
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.std` (`abbrev`, L3908)

```lean
abbrev DPTheory.PrivateOnlineLearning.DyadicAttack.std :
MeasureTheory.Measure ℝ
:=
ProbabilityTheory.gaussianReal 0 1
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.direction` (`def`, L3960)

```lean
def DPTheory.PrivateOnlineLearning.DyadicAttack.direction :
ℝ → ℝ
:=
fun x => if x ≤ 0 then 1 else -1
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.responseMean` (`def`, L4012)

```lean
def DPTheory.PrivateOnlineLearning.DyadicAttack.responseMean :
(ℝ → ℝ) → ℝ → ℝ → ℝ
:=
fun f v s => ∫ (z : ℝ), f (s + v * z) ∂DPTheory.PrivateOnlineLearning.DyadicAttack.std
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.payoff` (`def`, L4074)

```lean
def DPTheory.PrivateOnlineLearning.DyadicAttack.payoff :
ℝ → ℝ → ℝ → ℝ → ℝ
:=
fun r v w s =>
  DPTheory.PrivateOnlineLearning.DyadicAttack.responseMean
      DPTheory.PrivateOnlineLearning.DyadicAttack.direction v s *
    DPTheory.PrivateOnlineLearning.DyadicAttack.responseMean (DPTheory.PrivateOnlineLearning.clip r)
      w s
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.block` (`def`, L4111)

```lean
def DPTheory.PrivateOnlineLearning.DyadicAttack.block :
ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
:=
fun r σ v w y =>
  ∫ (z : ℝ),
    DPTheory.PrivateOnlineLearning.DyadicAttack.payoff r v w
      (y + σ * z) ∂DPTheory.PrivateOnlineLearning.DyadicAttack.std
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.State` (`abbrev`, L4136)

```lean
abbrev DPTheory.PrivateOnlineLearning.DyadicAttack.State :
ℕ → Type
:=
fun L => (DPTheory.PrivateOnlineLearning.DyadicNode L → ℝ) × ℝ
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.drift` (`def`, L4140)

```lean
def DPTheory.PrivateOnlineLearning.DyadicAttack.drift :
{L : ℕ} → ℝ → ℕ → DPTheory.PrivateOnlineLearning.DyadicAttack.State L → ℝ
:=
fun {L} σ i q => q.2 + σ * ∑ j ∈ DPTheory.PrivateOnlineLearning.dyadicPrefixNodes L i, q.1 j
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.residual` (`def`, L4146)

```lean
def DPTheory.PrivateOnlineLearning.DyadicAttack.residual :
Bool → ℕ → ℕ → ℝ → ℝ
:=
fun pad L i σ =>
  if pad = true then √↑(L + 2 - (DPTheory.PrivateOnlineLearning.dyadicPrefixNodes L i).card) * σ
  else 0
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.lastNoise` (`def`, L4151)

```lean
def DPTheory.PrivateOnlineLearning.DyadicAttack.lastNoise :
Bool → ℕ → ℕ → ℝ → ℝ
:=
fun pad L i σ =>
  if pad = true then DPTheory.PrivateOnlineLearning.DyadicAttack.residual pad L i σ else σ
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.advance` (`def`, L4171)

```lean
def DPTheory.PrivateOnlineLearning.DyadicAttack.advance :
{L : ℕ} →
  Bool →
    ℝ →
      ℕ →
        DPTheory.PrivateOnlineLearning.DyadicAttack.State L × ℝ × ℝ →
          DPTheory.PrivateOnlineLearning.DyadicAttack.State L
:=
fun {L} pad σ i p =>
  (p.1.1,
    p.1.2 +
      DPTheory.PrivateOnlineLearning.DyadicAttack.direction
        (DPTheory.PrivateOnlineLearning.DyadicAttack.drift σ i p.1 + σ * p.2.1 +
          DPTheory.PrivateOnlineLearning.DyadicAttack.residual pad L i σ * p.2.2))
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.states` (`def`, L4183)

```lean
def DPTheory.PrivateOnlineLearning.DyadicAttack.states :
Bool → (L : ℕ) → ℝ → ℕ → MeasureTheory.Measure (DPTheory.PrivateOnlineLearning.DyadicAttack.State L)
:=
fun pad L σ x => Nat.brecOn x (DPTheory.PrivateOnlineLearning.DyadicAttack.states._f pad L σ)
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.dyadicLoss` (`def`, L4197)

```lean
def DPTheory.PrivateOnlineLearning.DyadicAttack.dyadicLoss :
Bool → ℕ → ℕ → ℝ → ℝ → ℝ
:=
fun pad T L r σ =>
  ∑ i ∈ Finset.range (T / 4),
    ∫ (q : DPTheory.PrivateOnlineLearning.DyadicAttack.State L),
      DPTheory.PrivateOnlineLearning.DyadicAttack.block r σ
        (DPTheory.PrivateOnlineLearning.DyadicAttack.residual pad L i σ)
        (DPTheory.PrivateOnlineLearning.DyadicAttack.lastNoise pad L i σ)
        (DPTheory.PrivateOnlineLearning.DyadicAttack.drift σ i
          q) ∂DPTheory.PrivateOnlineLearning.DyadicAttack.states pad L σ i
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.totalScale` (`def`, L4229)

```lean
def DPTheory.PrivateOnlineLearning.DyadicAttack.totalScale :
Bool → ℕ → ℕ → ℝ → ℝ
:=
fun pad L i σ =>
  if pad = true then √(↑L + 3) * σ
  else √↑(DPTheory.PrivateOnlineLearning.dyadicPrefixNodes (L + 2) i).card * σ
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.constantLoss` (`def`, L4233)

```lean
def DPTheory.PrivateOnlineLearning.DyadicAttack.constantLoss :
Bool → ℕ → ℕ → ℝ → ℝ → ℝ
:=
fun pad T L r σ =>
  ∑ t ∈ Finset.range T,
    ∫ (z : ℝ),
      1 +
        DPTheory.PrivateOnlineLearning.clip r
          (↑t +
            DPTheory.PrivateOnlineLearning.DyadicAttack.totalScale pad L t σ *
              z) ∂DPTheory.PrivateOnlineLearning.DyadicAttack.std
```

### `DPTheory.PrivateOnlineLearning.response` (`def`, L4514)

```lean
def DPTheory.PrivateOnlineLearning.response :
{X Y : Type} →
  [inst : MeasurableSpace Y] → ℝ → (X → Bool) → (Bool → Y) → X → MeasureTheory.Measure Y
:=
fun {X Y} [MeasurableSpace Y] ε read out x =>
  MeasureTheory.Measure.map out (DPTheory.rrBoolPMF ε (read x)).toMeasure
```

### `DPTheory.PrivateOnlineLearning.gameRead` (`def`, L4540)

```lean
def DPTheory.PrivateOnlineLearning.gameRead :
DPTheory.PrivateOnlineLearning.Game 8 8 16 → Bool
:=
fun g => g 0 0 (fun x x_1 x_2 => 0) fun x => 0
```

### `DPTheory.PrivateOnlineLearning.gameOut` (`def`, L4541)

```lean
def DPTheory.PrivateOnlineLearning.gameOut :
Bool → DPTheory.PrivateOnlineLearning.Play 8 8 16
:=
fun v b x x_1 => if b = 0 then 0 else if v = true then 1 else 0
```

### `DPTheory.PrivateOnlineLearning.demoGame` (`def`, L4542)

```lean
def DPTheory.PrivateOnlineLearning.demoGame :
DPTheory.PrivateOnlineLearning.Game 8 8 16 →
  MeasureTheory.Measure (DPTheory.PrivateOnlineLearning.Play 8 8 16)
:=
DPTheory.PrivateOnlineLearning.response (1 / 8) DPTheory.PrivateOnlineLearning.gameRead
  DPTheory.PrivateOnlineLearning.gameOut
```

### `DPTheory.PrivateOnlineLearning.oloOut` (`def`, L4573)

```lean
def DPTheory.PrivateOnlineLearning.oloOut :
Bool → Fin 64 → ↑DPTheory.PrivateOnlineLearning.Action
:=
fun v t =>
  if t = 0 then ⟨0, DPTheory.PrivateOnlineLearning.oloOut._proof_1⟩
  else
    if v = true then ⟨1, DPTheory.PrivateOnlineLearning.oloOut._proof_2⟩
    else ⟨-1, DPTheory.PrivateOnlineLearning.oloOut._proof_3⟩
```

### `DPTheory.PrivateOnlineLearning.demoOLO` (`def`, L4575)

```lean
def DPTheory.PrivateOnlineLearning.demoOLO :
DPTheory.PrivateOnlineLearning.Learner 64
:=
DPTheory.PrivateOnlineLearning.response (1 / 64) (fun x => x 0)
  DPTheory.PrivateOnlineLearning.oloOut
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (20)

### `DPTheory.PrivateOnlineLearning.adaptiveExperts` (`theorem`, L201)

```lean
theorem DPTheory.PrivateOnlineLearning.adaptiveExperts :
∀ {B K n : ℕ} [inst : NeZero n]
  {M :
    DPTheory.PrivateOnlineLearning.Game B K n →
      MeasureTheory.Measure (DPTheory.PrivateOnlineLearning.Play B K n)}
  {ε δ : ℝ},
  DPTheory.ProbApproxDP M DPTheory.PrivateOnlineLearning.Neighbors ε δ →
    ∃ x,
      DPTheory.PrivateOnlineLearning.Legal (DPTheory.PrivateOnlineLearning.challenge x) ∧
        (∀ (a : DPTheory.PrivateOnlineLearning.Play B K n),
            ∃ w,
              ∀ (b : Fin B) (t : Fin K),
                DPTheory.PrivateOnlineLearning.challenge x b t a w = false) ∧
          ↑B * ↑K * (1 - (Real.exp (↑K * ε) / ↑n + DPTheory.PrivateOnlineLearning.slack K ε δ)) ≤
            DPTheory.PrivateOnlineLearning.mistakes M x
```

### `DPTheory.PrivateOnlineLearning.properClassification` (`theorem`, L286)

```lean
theorem DPTheory.PrivateOnlineLearning.properClassification :
∀ {B K n : ℕ} [NeZero n]
  {M :
    DPTheory.PrivateOnlineLearning.Game B K n →
      MeasureTheory.Measure (DPTheory.PrivateOnlineLearning.Play B K n)}
  {ε δ : ℝ},
  DPTheory.ProbApproxDP M DPTheory.PrivateOnlineLearning.Neighbors ε δ →
    ∃ g,
      DPTheory.PrivateOnlineLearning.Legal g ∧
        (∀ (a : DPTheory.PrivateOnlineLearning.Play B K n),
            ∃ w,
              ∀ (b : Fin B) (t : Fin K),
                DPTheory.PrivateOnlineLearning.projection w (g b t a) = false) ∧
          ↑B * ↑K * (1 - (Real.exp (↑K * ε) / ↑n + DPTheory.PrivateOnlineLearning.slack K ε δ)) ≤
            ∑ b,
              ∑ t,
                ∫ (a : DPTheory.PrivateOnlineLearning.Play B K n),
                  DPTheory.PrivateOnlineLearning.properLoss g a b t ∂M g
```

### `DPTheory.PrivateOnlineLearning.realizableLogLower` (`theorem`, L333)

```lean
theorem DPTheory.PrivateOnlineLearning.realizableLogLower :
∀ {B K n : ℕ} [NeZero n]
  {M :
    DPTheory.PrivateOnlineLearning.Game B K n →
      MeasureTheory.Measure (DPTheory.PrivateOnlineLearning.Play B K n)}
  {ε δ : ℝ},
  DPTheory.ProbApproxDP M DPTheory.PrivateOnlineLearning.Neighbors ε δ →
    0 < δ →
      0 < K →
        ↑K * ε ≤ min (Real.log (↑n / 4)) (Real.log (1 / (4 * ↑K * δ))) →
          ∃ g,
            DPTheory.PrivateOnlineLearning.Legal g ∧
              (∀ (a : DPTheory.PrivateOnlineLearning.Play B K n),
                  ∃ w, ∀ (b : Fin B) (t : Fin K), g b t a w = false) ∧
                ↑B * ↑K / 2 ≤
                  ∫ (a : DPTheory.PrivateOnlineLearning.Play B K n),
                    ∑ b, ∑ t, DPTheory.PrivateOnlineLearning.properLoss g a b t ∂M g
```

### `DPTheory.PrivateOnlineLearning.expectationTransfer` (`theorem`, L409)

```lean
theorem DPTheory.PrivateOnlineLearning.expectationTransfer :
∀ {Ω : Type} [inst : MeasurableSpace Ω] {μ ν : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν] {ε δ M : ℝ},
  DPTheory.EpsDeltaClose μ ν ε δ →
    DPTheory.EpsDeltaClose ν μ ε δ →
      0 ≤ ε →
        ε ≤ 1 →
          0 ≤ δ →
            0 < M →
              ∀ {f : Ω → ℝ},
                Measurable f →
                  (∀ (x : Ω), |f x| ≤ M) →
                    ∫ (x : Ω), f x ∂ν = 0 →
                      ∫ (x : Ω), f x ∂μ ≤ 2 * ε * √(∫ (x : Ω), f x ^ 2 ∂ν) + 2 * δ * M
```

### `DPTheory.PrivateOnlineLearning.zcdp_to_approxDP` (`theorem`, L972)

```lean
theorem DPTheory.PrivateOnlineLearning.zcdp_to_approxDP :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {M : α → MeasureTheory.Measure β}
  [∀ (x : α), MeasureTheory.IsProbabilityMeasure (M x)] {Adj : α → α → Prop} {ρ δ : ℝ},
  0 < ρ →
    0 < δ →
      δ < 1 → DPTheory.ZCDP M Adj ρ → DPTheory.ApproxDP M Adj (ρ + 2 * √(ρ * Real.log (1 / δ))) δ
```

### `DPTheory.PrivateOnlineLearning.zcdp_to_approxDP_calibrated` (`theorem`, L1015)

```lean
theorem DPTheory.PrivateOnlineLearning.zcdp_to_approxDP_calibrated :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {M : α → MeasureTheory.Measure β}
  [∀ (x : α), MeasureTheory.IsProbabilityMeasure (M x)] {Adj : α → α → Prop} {ε δ : ℝ},
  0 < ε →
    ε ≤ 1 →
      0 < δ →
        δ < 1 / 2 →
          DPTheory.ZCDP M Adj (ε ^ 2 / (16 * Real.log (1 / δ))) → DPTheory.ApproxDP M Adj ε δ
```

### `DPTheory.PrivateOnlineLearning.gaussianVecMech_probApproxDP` (`theorem`, L1288)

```lean
theorem DPTheory.PrivateOnlineLearning.gaussianVecMech_probApproxDP :
∀ {α : Type u_1} {ι : Type u_2} [inst : Fintype ι] {Adj : α → α → Prop} {q : α → ι → ℝ} {Δ ε δ : ℝ},
  0 ≤ Δ →
    0 < ε →
      ε ≤ 1 →
        0 < δ →
          δ < 1 / 2 →
            (∀ (x y : α), Adj x y → ∑ i, (q x i - q y i) ^ 2 ≤ Δ ^ 2) →
              ∀ {v : NNReal},
                v ≠ 0 →
                  8 * Δ ^ 2 * Real.log (1 / δ) / ε ^ 2 ≤ ↑v →
                    DPTheory.ProbApproxDP (DPTheory.PrivateOnlineLearning.gaussianVecMech q v) Adj ε
                      δ
```

### `DPTheory.PrivateOnlineLearning.paddedFTRL` (`theorem`, L1887)

```lean
theorem DPTheory.PrivateOnlineLearning.paddedFTRL :
∀ {T L : ℕ} {ε δ : ℝ} {v : NNReal},
  0 < T →
    T ≤ 2 ^ L →
      0 < ε →
        ε ≤ 1 →
          0 < δ →
            δ < 1 / 2 →
              v ≠ 0 →
                32 * (↑L + 1) * Real.log (1 / δ) / ε ^ 2 ≤ ↑v →
                  DPTheory.ProbApproxDP (DPTheory.PrivateOnlineLearning.padded L (√↑T) v)
                      DPTheory.HammingAdj ε δ ∧
                    DPTheory.PrivateOnlineLearning.Causal
                        (DPTheory.PrivateOnlineLearning.padded L (√↑T) v) ∧
                      ∀ (g : Fin T → ↑DPTheory.PrivateOnlineLearning.Action)
                        (u : ↑DPTheory.PrivateOnlineLearning.Action),
                        DPTheory.PrivateOnlineLearning.regret L (√↑T) v g u ≤
                          √↑T + 2 * √((↑L + 1) * ↑v)
```

### `DPTheory.PrivateOnlineLearning.VectorTree.paddedFTRL` (`theorem`, L2257)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.paddedFTRL :
∀ {d T L : ℕ} {ε δ : ℝ} {v : NNReal},
  0 < d →
    ∀ (ht : 0 < T),
      T ≤ 2 ^ L →
        0 < ε →
          ε ≤ 1 →
            0 < δ →
              δ < 1 / 2 →
                v ≠ 0 →
                  32 * (↑L + 1) * Real.log (1 / δ) / ε ^ 2 ≤ ↑v →
                    have hr := ⋯;
                    DPTheory.ProbApproxDP
                        (DPTheory.PrivateOnlineLearning.VectorTree.algorithm L hr v)
                        DPTheory.HammingAdj ε δ ∧
                      DPTheory.PrivateOnlineLearning.Causal
                          (DPTheory.PrivateOnlineLearning.VectorTree.algorithm L hr v) ∧
                        ∀ (g : Fin T → DPTheory.PrivateOnlineLearning.VectorTree.Ball d)
                          (u : DPTheory.PrivateOnlineLearning.VectorTree.Ball d),
                          DPTheory.PrivateOnlineLearning.VectorTree.risk
                              (DPTheory.PrivateOnlineLearning.VectorTree.algorithm L hr v) g u ≤
                            √↑T + 2 * √(↑d * ((↑L + 1) * ↑v))
```

### `DPTheory.PrivateOnlineLearning.VectorTree.treeExample` (`theorem`, L2272)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.treeExample :
have hr := DPTheory.PrivateOnlineLearning.VectorTree.treeExample._proof_1;
DPTheory.ProbZCDP
    (DPTheory.PrivateOnlineLearning.gaussianVecMech
      (DPTheory.PrivateOnlineLearning.VectorTree.tree 10) 1600)
    DPTheory.HammingAdj (1 / 64) ∧
  DPTheory.ProbApproxDP (DPTheory.PrivateOnlineLearning.VectorTree.algorithm 10 hr 1600)
      DPTheory.HammingAdj 1 (1 / 4) ∧
    DPTheory.PrivateOnlineLearning.Causal
        (DPTheory.PrivateOnlineLearning.VectorTree.algorithm 10 hr 1600) ∧
      ∀ (g : Fin 1024 → DPTheory.PrivateOnlineLearning.VectorTree.Ball 2)
        (u : DPTheory.PrivateOnlineLearning.VectorTree.Ball 2),
        DPTheory.PrivateOnlineLearning.VectorTree.risk
            (DPTheory.PrivateOnlineLearning.VectorTree.algorithm 10 hr 1600) g u ≤
          408
```

### `DPTheory.PrivateOnlineLearning.VectorTree.privateTrace` (`theorem`, L2665)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.privateTrace :
∀ {d T : ℕ} {s : ℝ} {M : DPTheory.PrivateOnlineLearning.VectorTree.Policy T d} {ε δ : ℝ},
  0 < s →
    s ≤ 1 / 3 →
      0 < d →
        DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
          ε ≤ 1 →
            ∀ (i t : Fin T),
              ∑ x,
                  DPTheory.PrivateOnlineLearning.VectorTree.weight s x *
                    ∫ (a : Fin T → DPTheory.PrivateOnlineLearning.VectorTree.Ball d),
                      DPTheory.PrivateOnlineLearning.VectorTree.traceRow s i t x
                        a ∂M (DPTheory.PrivateOnlineLearning.VectorTree.gradients x) ≤
                2 * ε * (3 * s / 8) + 2 * δ * (√↑d * (3 * s / 8))
```

### `DPTheory.PrivateOnlineLearning.VectorTree.rewardBound` (`theorem`, L2714)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.rewardBound :
∀ {d T : ℕ} {s : ℝ} {M : DPTheory.PrivateOnlineLearning.VectorTree.Policy T d} {ε δ : ℝ},
  0 < s →
    s ≤ 1 / 3 →
      0 < d →
        DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
          ε ≤ 1 →
            DPTheory.PrivateOnlineLearning.Causal M →
              ∀ (t : Fin T),
                ∑ x,
                    DPTheory.PrivateOnlineLearning.VectorTree.weight s x *
                      DPTheory.PrivateOnlineLearning.VectorTree.reward M t x ≤
                  s * (↑T * (2 * ε * (3 * s / 8) + 2 * δ * (√↑d * (3 * s / 8))))
```

### `DPTheory.PrivateOnlineLearning.VectorTree.obliviousStein` (`theorem`, L2777)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.obliviousStein :
∀ {d T : ℕ} {s : ℝ} {M : DPTheory.PrivateOnlineLearning.VectorTree.Policy T d} {ε δ : ℝ},
  0 < s →
    s ≤ 1 / 3 →
      0 < d →
        DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
          ε ≤ 1 →
            DPTheory.PrivateOnlineLearning.Causal M →
              ↑T * (s * (3 / 8)) -
                  ↑T * (s * (↑T * (2 * ε * (3 * s / 8) + 2 * δ * (√↑d * (3 * s / 8))))) / √↑d ≤
                ∑ x,
                  DPTheory.PrivateOnlineLearning.VectorTree.weight s x *
                    DPTheory.PrivateOnlineLearning.VectorTree.risk M
                      (DPTheory.PrivateOnlineLearning.VectorTree.gradients x)
                      (DPTheory.PrivateOnlineLearning.VectorTree.benchmark x)
```

### `DPTheory.PrivateOnlineLearning.Adaptive.privateTrace` (`theorem`, L3416)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.privateTrace :
∀ {T d : ℕ} (m : ℕ) {s : ℝ} {P : DPTheory.PrivateOnlineLearning.Adaptive.Player T d} {ε δ : ℝ},
  0 < s →
    s ≤ 1 / 3 →
      0 < T →
        DPTheory.ProbApproxDP P DPTheory.PrivateOnlineLearning.Adaptive.adjacent ε δ →
          ε ≤ 1 →
            ∀ (i : Fin T),
              ∑ x,
                  DPTheory.PrivateOnlineLearning.Adaptive.weight m s x *
                    ∫ (a : Fin T → DPTheory.PrivateOnlineLearning.Simplex d),
                      DPTheory.PrivateOnlineLearning.Adaptive.traceRow m s i x
                        a ∂P (DPTheory.PrivateOnlineLearning.Adaptive.attack x) ≤
                2 * ε * (DPTheory.PrivateOnlineLearning.Adaptive.scale m s * √(2 * ↑T)) +
                  2 * δ * (DPTheory.PrivateOnlineLearning.Adaptive.scale m s * ↑T)
```

### `DPTheory.PrivateOnlineLearning.Adaptive.aggregate` (`theorem`, L3492)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.aggregate :
∀ {T d : ℕ} (m : ℕ) {s : ℝ} {P : DPTheory.PrivateOnlineLearning.Adaptive.Player T d} {ε δ : ℝ},
  0 < s →
    s ≤ 1 / 3 →
      0 < T →
        DPTheory.ProbApproxDP P DPTheory.PrivateOnlineLearning.Adaptive.adjacent ε δ →
          ε ≤ 1 →
            DPTheory.PrivateOnlineLearning.Causal P →
              ∑ x,
                  DPTheory.PrivateOnlineLearning.Adaptive.weight m s x *
                    DPTheory.PrivateOnlineLearning.Adaptive.advantage P x ≤
                s *
                  (↑T *
                    (2 * ε * (DPTheory.PrivateOnlineLearning.Adaptive.scale m s * √(2 * ↑T)) +
                      2 * δ * (DPTheory.PrivateOnlineLearning.Adaptive.scale m s * ↑T)))
```

### `DPTheory.PrivateOnlineLearning.Adaptive.burnLower` (`theorem`, L3674)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.burnLower :
∀ {T d : ℕ} (m : ℕ) {s : ℝ} {P : DPTheory.PrivateOnlineLearning.Adaptive.Player T d} {ε δ : ℝ}
  [inst : NeZero d],
  0 < s →
    s ≤ 1 / 3 →
      0 < T →
        DPTheory.ProbApproxDP P DPTheory.PrivateOnlineLearning.Adaptive.adjacent ε δ →
          ε ≤ 1 →
            DPTheory.PrivateOnlineLearning.Causal P →
              64 * ↑T * 4 ^ m ≤ ↑d * s →
                2 * ε * (DPTheory.PrivateOnlineLearning.Adaptive.scale m s * √(2 * ↑T)) +
                      2 * δ * (DPTheory.PrivateOnlineLearning.Adaptive.scale m s * ↑T) ≤
                    1 / 8 →
                  ∃ x,
                    DPTheory.PrivateOnlineLearning.Adaptive.legal
                        (DPTheory.PrivateOnlineLearning.Adaptive.attack x) ∧
                      ↑T * s / 16 - 2 ≤
                        DPTheory.PrivateOnlineLearning.Adaptive.regret P
                          (DPTheory.PrivateOnlineLearning.Adaptive.attack x)
```

### `DPTheory.PrivateOnlineLearning.Adaptive.example4096` (`theorem`, L3732)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.example4096 :
∀ (M : DPTheory.PrivateOnlineLearning.Adaptive.Player 4096 68719476736),
  DPTheory.PrivateOnlineLearning.Causal M →
    DPTheory.ProbApproxDP M DPTheory.PrivateOnlineLearning.Adaptive.adjacent (1 / 256) (1 / 65536) →
      ∃ x,
        DPTheory.PrivateOnlineLearning.Adaptive.legal
            (DPTheory.PrivateOnlineLearning.Adaptive.attack x) ∧
          80 ≤
            DPTheory.PrivateOnlineLearning.Adaptive.regret M
              (DPTheory.PrivateOnlineLearning.Adaptive.attack x)
```

### `DPTheory.PrivateOnlineLearning.Adaptive.sharp` (`theorem`, L3776)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.sharp :
∀ {T d : ℕ} {P : DPTheory.PrivateOnlineLearning.Adaptive.Player T d} {ε δ : ℝ} [inst : NeZero d],
  DPTheory.ProbApproxDP P DPTheory.PrivateOnlineLearning.Adaptive.adjacent ε δ →
    DPTheory.PrivateOnlineLearning.Causal P →
      64 ≤ T →
        (64 * T) ^ 2 ≤ d →
          0 < ε →
            ε ≤ 1 →
              δ ≤ ε / (4 * √↑T) →
                ∃ x,
                  DPTheory.PrivateOnlineLearning.Adaptive.legal
                      (DPTheory.PrivateOnlineLearning.Adaptive.attack x) ∧
                    min (↑T) (√(↑T * Real.log ↑d) + √↑T * Real.log ↑d / ε) / 18432 - 2 ≤
                      DPTheory.PrivateOnlineLearning.Adaptive.regret P
                        (DPTheory.PrivateOnlineLearning.Adaptive.attack x)
```

### `DPTheory.PrivateOnlineLearning.Adaptive.sharpRate` (`theorem`, L3867)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.sharpRate :
∀ {T d : ℕ} {P : DPTheory.PrivateOnlineLearning.Adaptive.Player T d} {ε δ : ℝ} [inst : NeZero d],
  DPTheory.ProbApproxDP P DPTheory.PrivateOnlineLearning.Adaptive.adjacent ε δ →
    DPTheory.PrivateOnlineLearning.Causal P →
      64 ≤ T →
        (64 * T) ^ 2 ≤ d →
          0 < ε →
            ε ≤ 1 →
              δ ≤ ε / (4 * √↑T) →
                ∃ B,
                  DPTheory.PrivateOnlineLearning.Adaptive.legal B ∧
                    min (↑T) (√(↑T * Real.log ↑d) + √↑T * Real.log ↑d / ε) / 92160 ≤
                      DPTheory.PrivateOnlineLearning.Adaptive.regret P B
```

### `DPTheory.PrivateOnlineLearning.Adaptive.sharpPure` (`theorem`, L3898)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.sharpPure :
∀ {T d : ℕ} {P : DPTheory.PrivateOnlineLearning.Adaptive.Player T d} {ε : ℝ} [inst : NeZero d],
  DPTheory.ProbPureDP P DPTheory.PrivateOnlineLearning.Adaptive.adjacent ε →
    DPTheory.PrivateOnlineLearning.Causal P →
      64 ≤ T →
        (64 * T) ^ 2 ≤ d →
          0 < ε →
            ε ≤ 1 →
              ∃ B,
                DPTheory.PrivateOnlineLearning.Adaptive.legal B ∧
                  min (↑T) (√(↑T * Real.log ↑d) + √↑T * Real.log ↑d / ε) / 92160 ≤
                    DPTheory.PrivateOnlineLearning.Adaptive.regret P B
```

## 3. Compiled Non-Vacuity Witnesses (6)

### `DPTheory.PrivateOnlineLearning.expertWitness` (`theorem`, L4428)

```lean
theorem DPTheory.PrivateOnlineLearning.expertWitness :
∀
  (M :
    DPTheory.PrivateOnlineLearning.Game 8 8 16 →
      MeasureTheory.Measure (DPTheory.PrivateOnlineLearning.Play 8 8 16)),
  DPTheory.ProbApproxDP M DPTheory.PrivateOnlineLearning.Neighbors (1 / 8) (1 / 4096) →
    ∃ x,
      DPTheory.PrivateOnlineLearning.Legal (DPTheory.PrivateOnlineLearning.challenge x) ∧
        (∀ (a : DPTheory.PrivateOnlineLearning.Play 8 8 16),
            ∃ w, ∀ (b t : Fin 8), DPTheory.PrivateOnlineLearning.challenge x b t a w = false) ∧
          32 ≤ DPTheory.PrivateOnlineLearning.mistakes M x
```

### `DPTheory.PrivateOnlineLearning.properWitness` (`theorem`, L4442)

```lean
theorem DPTheory.PrivateOnlineLearning.properWitness :
∀
  (M :
    DPTheory.PrivateOnlineLearning.Game 8 8 16 →
      MeasureTheory.Measure (DPTheory.PrivateOnlineLearning.Play 8 8 16)),
  DPTheory.ProbApproxDP M DPTheory.PrivateOnlineLearning.Neighbors (1 / 8) (1 / 4096) →
    DPTheory.PrivateOnlineLearning.Shatters 8 16 32 ∧
      (∀ (k : ℕ), DPTheory.PrivateOnlineLearning.Shatters 8 16 k → k ≤ 32) ∧
        ∃ g,
          DPTheory.PrivateOnlineLearning.Legal g ∧
            (∀ (a : DPTheory.PrivateOnlineLearning.Play 8 8 16),
                ∃ w,
                  ∀ (b t : Fin 8), DPTheory.PrivateOnlineLearning.projection w (g b t a) = false) ∧
              32 ≤
                ∑ b,
                  ∑ t,
                    ∫ (a : DPTheory.PrivateOnlineLearning.Play 8 8 16),
                      DPTheory.PrivateOnlineLearning.properLoss g a b t ∂M g
```

### `DPTheory.PrivateOnlineLearning.steinWitness` (`theorem`, L4457)

```lean
theorem DPTheory.PrivateOnlineLearning.steinWitness :
∀ (M : DPTheory.PrivateOnlineLearning.Learner 64),
  DPTheory.PrivateOnlineLearning.Causal M →
    DPTheory.ProbApproxDP M DPTheory.HammingAdj (1 / 64) (1 / 512) →
      5 ≤ DPTheory.PrivateOnlineLearning.bayesRegret M (1 / 2)
```

### `DPTheory.PrivateOnlineLearning.treeWitness` (`theorem`, L4465)

```lean
theorem DPTheory.PrivateOnlineLearning.treeWitness :
DPTheory.ProbZCDP
    (DPTheory.PrivateOnlineLearning.gaussianVecMech (DPTheory.PrivateOnlineLearning.query 10) 1600)
    DPTheory.HammingAdj (1 / 64) ∧
  DPTheory.ProbApproxDP (DPTheory.PrivateOnlineLearning.padded 10 32 1600) DPTheory.HammingAdj 1
      (1 / 4) ∧
    DPTheory.PrivateOnlineLearning.Causal (DPTheory.PrivateOnlineLearning.padded 10 32 1600) ∧
      ∀ (g : Fin 1024 → ↑DPTheory.PrivateOnlineLearning.Action)
        (u : ↑DPTheory.PrivateOnlineLearning.Action),
        DPTheory.PrivateOnlineLearning.regret 10 32 1600 g u ≤ 300
```

### `DPTheory.PrivateOnlineLearning.gameNonvacuous` (`theorem`, L4544)

```lean
theorem DPTheory.PrivateOnlineLearning.gameNonvacuous :
DPTheory.ProbPureDP DPTheory.PrivateOnlineLearning.demoGame DPTheory.PrivateOnlineLearning.Neighbors
    (1 / 8) ∧
  DPTheory.PrivateOnlineLearning.OnlineGame DPTheory.PrivateOnlineLearning.demoGame ∧
    ((DPTheory.PrivateOnlineLearning.demoGame fun x x_1 x_2 x_3 => true) ≠
        DPTheory.PrivateOnlineLearning.demoGame fun x x_1 x_2 x_3 => false) ∧
      ∃ x, 32 ≤ DPTheory.PrivateOnlineLearning.mistakes DPTheory.PrivateOnlineLearning.demoGame x
```

### `DPTheory.PrivateOnlineLearning.oloNonvacuous` (`theorem`, L4577)

```lean
theorem DPTheory.PrivateOnlineLearning.oloNonvacuous :
DPTheory.ProbPureDP DPTheory.PrivateOnlineLearning.demoOLO DPTheory.HammingAdj (1 / 64) ∧
  DPTheory.PrivateOnlineLearning.Causal DPTheory.PrivateOnlineLearning.demoOLO ∧
    ((DPTheory.PrivateOnlineLearning.demoOLO fun x => true) ≠
        DPTheory.PrivateOnlineLearning.demoOLO fun x => false) ∧
      5 ≤ DPTheory.PrivateOnlineLearning.bayesRegret DPTheory.PrivateOnlineLearning.demoOLO (1 / 2)
```

## 4. Negative-Control / Anti-Gaming Theorems (4)

### `DPTheory.PrivateOnlineLearning.zeroRejected` (`theorem`, L4480)

```lean
theorem DPTheory.PrivateOnlineLearning.zeroRejected :
∀ (ε δ : ℝ), ¬DPTheory.ProbApproxDP (fun x => 0) (fun x x_1 => True) ε δ
```

### `DPTheory.PrivateOnlineLearning.identityRejected` (`theorem`, L4487)

```lean
theorem DPTheory.PrivateOnlineLearning.identityRejected :
∀ (ε : ℝ) {δ : ℝ},
  δ < 1 → ¬DPTheory.ProbApproxDP (fun x => MeasureTheory.Measure.dirac x) (fun x x_1 => True) ε δ
```

### `DPTheory.PrivateOnlineLearning.futureRejected` (`theorem`, L4492)

```lean
theorem DPTheory.PrivateOnlineLearning.futureRejected :
¬DPTheory.PrivateOnlineLearning.Causal fun x => MeasureTheory.Measure.dirac fun x_1 => x 1
```

### `DPTheory.PrivateOnlineLearning.independentRejected` (`theorem`, L4503)

```lean
theorem DPTheory.PrivateOnlineLearning.independentRejected :
∀ {T : ℕ} (μ : MeasureTheory.Measure (Fin T → ↑DPTheory.PrivateOnlineLearning.Action)),
  ∃ b,
    ↑T ≤
      ∑ t,
        (1 -
          DPTheory.PrivateOnlineLearning.signBit b *
            DPTheory.PrivateOnlineLearning.pred (fun x => μ) t fun x => b)
```

## 5. Index of Remaining Public Declarations (226)

| Line | Kind | Declaration |
|---:|---|---|
| L131 | `theorem` | `DPTheory.PrivateOnlineLearning.shift_eq` |
| L139 | `theorem` | `DPTheory.PrivateOnlineLearning.challenge_legal` |
| L144 | `theorem` | `DPTheory.PrivateOnlineLearning.realizable` |
| L148 | `theorem` | `DPTheory.PrivateOnlineLearning.blockChain` |
| L185 | `theorem` | `DPTheory.PrivateOnlineLearning.loss_eq` |
| L191 | `theorem` | `DPTheory.PrivateOnlineLearning.avg_update` |
| L265 | `theorem` | `DPTheory.PrivateOnlineLearning.littlestone` |
| L305 | `theorem` | `DPTheory.PrivateOnlineLearning.logBudget` |
| L318 | `theorem` | `DPTheory.PrivateOnlineLearning.expectedMistakes` |
| L354 | `theorem` | `DPTheory.PrivateOnlineLearning.scaledTransfer` |
| L363 | `theorem` | `DPTheory.PrivateOnlineLearning.transferDifference` |
| L431 | `theorem` | `DPTheory.PrivateOnlineLearning.burn_legal` |
| L441 | `theorem` | `DPTheory.PrivateOnlineLearning.usage_mass` |
| L446 | `theorem` | `DPTheory.PrivateOnlineLearning.burn_comparator` |
| L468 | `theorem` | `DPTheory.PrivateOnlineLearning.capped_bounds` |
| L493 | `theorem` | `DPTheory.PrivateOnlineLearning.burn_energy` |
| L508 | `theorem` | `DPTheory.PrivateOnlineLearning.mass` |
| L512 | `theorem` | `DPTheory.PrivateOnlineLearning.wt_pos` |
| L519 | `theorem` | `DPTheory.PrivateOnlineLearning.eraseSum` |
| L542 | `def` | `DPTheory.PrivateOnlineLearning.slope` |
| L546 | `theorem` | `DPTheory.PrivateOnlineLearning.iid_deriv` |
| L569 | `theorem` | `DPTheory.PrivateOnlineLearning.slope_cont` |
| L573 | `theorem` | `DPTheory.PrivateOnlineLearning.betaStein` |
| L596 | `theorem` | `DPTheory.PrivateOnlineLearning.beta_abs` |
| L621 | `theorem` | `DPTheory.PrivateOnlineLearning.kernel_mass` |
| L636 | `theorem` | `DPTheory.PrivateOnlineLearning.pred_change` |
| L652 | `theorem` | `DPTheory.PrivateOnlineLearning.slope_bound` |
| L667 | `theorem` | `DPTheory.PrivateOnlineLearning.conditionBit` |
| L678 | `theorem` | `DPTheory.PrivateOnlineLearning.causal_reward` |
| L698 | `theorem` | `DPTheory.PrivateOnlineLearning.obliviousStein` |
| L723 | `theorem` | `DPTheory.PrivateOnlineLearning.beta_mass` |
| L733 | `def` | `DPTheory.PrivateOnlineLearning.linearRegret` |
| L736 | `theorem` | `DPTheory.PrivateOnlineLearning.bayes_le` |
| L785 | `theorem` | `DPTheory.PrivateOnlineLearning.scalarOLO` |
| L811 | `theorem` | `DPTheory.PrivateOnlineLearning.action_integrable` |
| L818 | `theorem` | `DPTheory.PrivateOnlineLearning.mean_action` |
| L825 | `theorem` | `DPTheory.PrivateOnlineLearning.scalarExpectedRegret` |
| L848 | `theorem` | `DPTheory.PrivateOnlineLearning.epsDeltaClose_of_renyiDiv_le` |
| L1131 | `theorem` | `DPTheory.PrivateOnlineLearning.instIsProbabilityMeasureGaussianVecMech` |
| L1186 | `theorem` | `DPTheory.PrivateOnlineLearning.renyiDiv_pi_gaussianReal` |
| L1267 | `theorem` | `DPTheory.PrivateOnlineLearning.gaussianVecMech_zcdp` |
| L1328 | `theorem` | `DPTheory.PrivateOnlineLearning.dyadicNode_unique_at_level` |
| L1360 | `theorem` | `DPTheory.PrivateOnlineLearning.dyadicPrefixNodesAux_card_le` |
| L1372 | `theorem` | `DPTheory.PrivateOnlineLearning.dyadicPrefixNodes_card_le` |
| L1377 | `theorem` | `DPTheory.PrivateOnlineLearning.dyadicPrefixNodesAux_indicator_sum` |
| L1507 | `theorem` | `DPTheory.PrivateOnlineLearning.sum_dyadicPrefixNodes_eq_prefixSum` |
| L1524 | `theorem` | `DPTheory.PrivateOnlineLearning.dyadicTree_l2_sq_le` |
| L1604 | `theorem` | `DPTheory.PrivateOnlineLearning.clip_mem` |
| L1607 | `def` | `DPTheory.PrivateOnlineLearning.potential` |
| L1609 | `theorem` | `DPTheory.PrivateOnlineLearning.strong` |
| L1625 | `theorem` | `DPTheory.PrivateOnlineLearning.oneStep` |
| L1637 | `def` | `DPTheory.PrivateOnlineLearning.past` |
| L1639 | `theorem` | `DPTheory.PrivateOnlineLearning.past_step` |
| L1649 | `theorem` | `DPTheory.PrivateOnlineLearning.fixedNoise` |
| L1696 | `theorem` | `DPTheory.PrivateOnlineLearning.cells_card` |
| L1699 | `theorem` | `DPTheory.PrivateOnlineLearning.cells_sum` |
| L1706 | `theorem` | `DPTheory.PrivateOnlineLearning.treeSensitivity` |
| L1738 | `theorem` | `DPTheory.PrivateOnlineLearning.instIsProbabilityMeasureForallNodeRealNoise` |
| L1741 | `theorem` | `DPTheory.PrivateOnlineLearning.noise_sum` |
| L1766 | `theorem` | `DPTheory.PrivateOnlineLearning.decode_meas` |
| L1773 | `theorem` | `DPTheory.PrivateOnlineLearning.paddedPrivacy` |
| L1782 | `theorem` | `DPTheory.PrivateOnlineLearning.rawZCDP` |
| L1788 | `def` | `DPTheory.PrivateOnlineLearning.simulate` |
| L1790 | `theorem` | `DPTheory.PrivateOnlineLearning.sim_meas` |
| L1794 | `theorem` | `DPTheory.PrivateOnlineLearning.simulation` |
| L1813 | `theorem` | `DPTheory.PrivateOnlineLearning.paddedCausal` |
| L1829 | `theorem` | `DPTheory.PrivateOnlineLearning.commonLaw` |
| L1847 | `theorem` | `DPTheory.PrivateOnlineLearning.paddedRegret` |
| L1879 | `theorem` | `DPTheory.PrivateOnlineLearning.paddedSupport` |
| L1913 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.feasible` |
| L1919 | `def` | `DPTheory.PrivateOnlineLearning.VectorTree.value` |
| L1921 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.optimal` |
| L1942 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.step` |
| L1955 | `def` | `DPTheory.PrivateOnlineLearning.VectorTree.history` |
| L1958 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.fixed` |
| L2001 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.flatLaw` |
| L2018 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.sensitivity` |
| L2064 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.total_meas` |
| L2068 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.total_tree` |
| L2083 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.instIsProbabilityMeasureForallFinRealNormal` |
| L2085 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.marginal` |
| L2104 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.act_meas` |
| L2111 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.release_meas` |
| L2117 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.jointZCDP` |
| L2123 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.privacy` |
| L2132 | `def` | `DPTheory.PrivateOnlineLearning.VectorTree.runTree` |
| L2135 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.run_meas` |
| L2139 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.coupling` |
| L2161 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.causal` |
| L2181 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.loss_bound` |
| L2186 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.sameRisk` |
| L2209 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.moment` |
| L2230 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.upper` |
| L2306 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.prob_avg` |
| L2313 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.prob_sum` |
| L2316 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.prob_nn` |
| L2321 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.coeff_le` |
| L2350 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.score_spec` |
| L2360 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.score_avg` |
| L2381 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.cancel` |
| L2386 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.columnStein` |
| L2405 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.gain` |
| L2439 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.weights` |
| L2443 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.integrateColumn` |
| L2466 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.centered` |
| L2477 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.productStein` |
| L2493 | `abbrev` | `DPTheory.PrivateOnlineLearning.VectorTree.Law` |
| L2496 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.coord_meas` |
| L2500 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.coord_bd` |
| L2503 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.coord_int` |
| L2508 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.pair_int` |
| L2518 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.row_meas` |
| L2521 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.energy` |
| L2525 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.row_bound` |
| L2536 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.row_mean` |
| L2542 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.row_sq` |
| L2560 | `def` | `DPTheory.PrivateOnlineLearning.VectorTree.omitRow` |
| L2562 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.omit_update` |
| L2569 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.weight_nn` |
| L2572 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.decoupled` |
| L2620 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.weightedRoot` |
| L2651 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.rowAdjacent` |
| L2693 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.pastOnly` |
| L2733 | `def` | `DPTheory.PrivateOnlineLearning.VectorTree.winnings` |
| L2735 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.winningsBound` |
| L2749 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.risk_eq` |
| L2792 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.expectedRegret` |
| L2821 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.lowerExample` |
| L2830 | `def` | `DPTheory.PrivateOnlineLearning.VectorTree.envelope` |
| L2834 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.walk` |
| L2854 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.walk_gain` |
| L2894 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.nonprivate` |
| L2931 | `theorem` | `DPTheory.PrivateOnlineLearning.VectorTree.lower` |
| L2953 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.Zpos` |
| L2960 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.prior_nn` |
| L2963 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.prior_mass` |
| L2968 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.stein_eq` |
| L2972 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.generalStein` |
| L3011 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.prob_avg` |
| L3018 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.prob_sum` |
| L3021 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.prob_nn` |
| L3026 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.coeff_le` |
| L3056 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.score_spec` |
| L3066 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.score_avg` |
| L3087 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.cancel` |
| L3092 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.columnStein` |
| L3111 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.weights` |
| L3115 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.integrateColumn` |
| L3138 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.centered` |
| L3149 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.productStein` |
| L3168 | `def` | `DPTheory.PrivateOnlineLearning.Adaptive.chance` |
| L3170 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.mark_nn` |
| L3172 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.sign_mean` |
| L3185 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.hit_tail` |
| L3205 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.tail` |
| L3246 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.active_meas` |
| L3255 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.coord_meas` |
| L3258 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.coord_bd` |
| L3263 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.coord_int` |
| L3268 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.pair_int` |
| L3278 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.row_meas` |
| L3281 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.row_bound` |
| L3292 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.row_mean` |
| L3298 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.row_sq` |
| L3316 | `def` | `DPTheory.PrivateOnlineLearning.Adaptive.omitRow` |
| L3318 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.omit_update` |
| L3325 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.weight_nn` |
| L3328 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.decoupled` |
| L3376 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.weightedRoot` |
| L3406 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.attackLegal` |
| L3409 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.attackAdjacent` |
| L3443 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.active_int` |
| L3457 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.blindPlay` |
| L3526 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.varianceBound` |
| L3577 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.net_meas` |
| L3593 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.champ_int` |
| L3608 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.earned_int` |
| L3621 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.advantage_le` |
| L3641 | `def` | `DPTheory.PrivateOnlineLearning.Adaptive.penalty` |
| L3644 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.champ_lower` |
| L3709 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.budget_ok` |
| L3745 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.tableSize` |
| L3823 | `def` | `DPTheory.PrivateOnlineLearning.Adaptive.opening` |
| L3827 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.openingRegret` |
| L3858 | `theorem` | `DPTheory.PrivateOnlineLearning.Adaptive.firstIntegrable` |
| L3910 | `theorem` | `DPTheory.PrivateOnlineLearning.DyadicAttack.mass_lower` |
| L3932 | `theorem` | `DPTheory.PrivateOnlineLearning.DyadicAttack.paired` |
| L3943 | `theorem` | `DPTheory.PrivateOnlineLearning.DyadicAttack.window` |
| L3963 | `theorem` | `DPTheory.PrivateOnlineLearning.DyadicAttack.observed` |
| L3973 | `theorem` | `DPTheory.PrivateOnlineLearning.DyadicAttack.dir_pair` |
| L3978 | `theorem` | `DPTheory.PrivateOnlineLearning.DyadicAttack.clip_pair` |
| L3995 | `theorem` | `DPTheory.PrivateOnlineLearning.DyadicAttack.aligned` |
| L4014 | `theorem` | `DPTheory.PrivateOnlineLearning.DyadicAttack.unitInt` |
| L4019 | `theorem` | `DPTheory.PrivateOnlineLearning.DyadicAttack.dir_meas` |
| L4022 | `theorem` | `DPTheory.PrivateOnlineLearning.DyadicAttack.dir_abs` |
| L4024 | `theorem` | `DPTheory.PrivateOnlineLearning.DyadicAttack.clip_abs` |
| L4026 | `theorem` | `DPTheory.PrivateOnlineLearning.DyadicAttack.mean_lower` |
| L4052 | `theorem` | `DPTheory.PrivateOnlineLearning.DyadicAttack.mean_nn` |
| L4065 | `theorem` | `DPTheory.PrivateOnlineLearning.DyadicAttack.mean_meas` |
| L4068 | `theorem` | `DPTheory.PrivateOnlineLearning.DyadicAttack.mean_abs` |
| L4077 | `theorem` | `DPTheory.PrivateOnlineLearning.DyadicAttack.clip_meas` |
| L4079 | `theorem` | `DPTheory.PrivateOnlineLearning.DyadicAttack.payoff_meas` |
| L4082 | `theorem` | `DPTheory.PrivateOnlineLearning.DyadicAttack.payoff_abs` |
| L4087 | `theorem` | `DPTheory.PrivateOnlineLearning.DyadicAttack.payoff_eq` |
| L4094 | `theorem` | `DPTheory.PrivateOnlineLearning.DyadicAttack.payoff_nn` |
| L4099 | `theorem` | `DPTheory.PrivateOnlineLearning.DyadicAttack.payoff_lower` |
| L4115 | `theorem` | `DPTheory.PrivateOnlineLearning.DyadicAttack.block_lower` |
| L4143 | `theorem` | `DPTheory.PrivateOnlineLearning.DyadicAttack.drift_meas` |
| L4154 | `def` | `DPTheory.PrivateOnlineLearning.DyadicAttack.depthFactor` |
| L4156 | `theorem` | `DPTheory.PrivateOnlineLearning.DyadicAttack.factor_ge` |
| L4161 | `theorem` | `DPTheory.PrivateOnlineLearning.DyadicAttack.widths` |
| L4174 | `theorem` | `DPTheory.PrivateOnlineLearning.DyadicAttack.advance_meas` |
| L4187 | `theorem` | `DPTheory.PrivateOnlineLearning.DyadicAttack.statesProb` |
| L4204 | `theorem` | `DPTheory.PrivateOnlineLearning.DyadicAttack.block_actions` |
| L4211 | `theorem` | `DPTheory.PrivateOnlineLearning.DyadicAttack.persistence` |
| L4238 | `theorem` | `DPTheory.PrivateOnlineLearning.DyadicAttack.early` |
| L4260 | `theorem` | `DPTheory.PrivateOnlineLearning.DyadicAttack.constant_lower` |
| L4279 | `theorem` | `DPTheory.PrivateOnlineLearning.DyadicAttack.allRates` |
| L4314 | `def` | `DPTheory.PrivateOnlineLearning.DyadicAttack.coarse` |
| L4319 | `theorem` | `DPTheory.PrivateOnlineLearning.DyadicAttack.coarse_injective` |
| L4327 | `theorem` | `DPTheory.PrivateOnlineLearning.DyadicAttack.coarsePrefix` |
| L4345 | `theorem` | `DPTheory.PrivateOnlineLearning.DyadicAttack.sharedNode` |
| L4405 | `theorem` | `DPTheory.PrivateOnlineLearning.DyadicAttack.paddingCounts` |
| L4415 | `theorem` | `DPTheory.PrivateOnlineLearning.DyadicAttack.transition` |
| L4519 | `theorem` | `DPTheory.PrivateOnlineLearning.responsePrivate` |
| L4527 | `theorem` | `DPTheory.PrivateOnlineLearning.responseDifferent` |
