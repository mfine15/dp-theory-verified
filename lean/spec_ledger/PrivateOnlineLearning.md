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
| Headline Transitive Local Defs Included | 133 / 133 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 6 |
| Negative-Control / Anti-Gaming Theorems | 4 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (139)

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

### `DPTheory.PrivateOnlineLearning.slope` (`def`, L542)

```lean
def DPTheory.PrivateOnlineLearning.slope :
{T : ℕ} → ℝ → ((Fin T → Bool) → ℝ) → ℝ → ℝ
:=
fun {T} s f u =>
  ∑ i,
    ∑ x,
      DPTheory.PrivateOnlineLearning.wt s u x *
        (s / 2 * (f (Function.update x i true) - f (Function.update x i false)))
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

### `DPTheory.PrivateOnlineLearning.linearRegret` (`def`, L733)

```lean
def DPTheory.PrivateOnlineLearning.linearRegret :
{T : ℕ} →
  DPTheory.PrivateOnlineLearning.Learner T →
    (Fin T → Bool) → ↑DPTheory.PrivateOnlineLearning.Action → ℝ
:=
fun {T} M x a =>
  ∑ t,
    DPTheory.PrivateOnlineLearning.signBit (x t) * (↑a - DPTheory.PrivateOnlineLearning.pred M t x)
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

### `DPTheory.PrivateOnlineLearning.potential` (`def`, L1607)

```lean
def DPTheory.PrivateOnlineLearning.potential :
ℝ → ℝ → ℝ
:=
fun r y =>
  y * DPTheory.PrivateOnlineLearning.clip r y + r / 2 * DPTheory.PrivateOnlineLearning.clip r y ^ 2
```

### `DPTheory.PrivateOnlineLearning.past` (`def`, L1637)

```lean
def DPTheory.PrivateOnlineLearning.past :
{T : ℕ} → (Fin T → ↑DPTheory.PrivateOnlineLearning.Action) → ℕ → ℝ
:=
fun {T} g t => ∑ i, if ↑i < t then ↑(g i) else 0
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

### `DPTheory.PrivateOnlineLearning.simulate` (`def`, L1788)

```lean
def DPTheory.PrivateOnlineLearning.simulate :
{T : ℕ} →
  (L : ℕ) →
    ℝ →
      (Fin T → ↑DPTheory.PrivateOnlineLearning.Action) →
        (DPTheory.PrivateOnlineLearning.Node T L → ℝ) → Fin T → ℝ
:=
fun {T} L r g z t =>
  DPTheory.PrivateOnlineLearning.clip r
    (∑ i ∈ DPTheory.PrivateOnlineLearning.cells L t, z i + DPTheory.PrivateOnlineLearning.past g ↑t)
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

### `DPTheory.PrivateOnlineLearning.VectorTree.value` (`def`, L1919)

```lean
def DPTheory.PrivateOnlineLearning.VectorTree.value :
{d : ℕ} → ℝ → DPTheory.PrivateOnlineLearning.VectorTree.E d → ℝ
:=
fun {d} r y =>
  inner ℝ y (DPTheory.PrivateOnlineLearning.VectorTree.play r y) +
    r / 2 * ‖DPTheory.PrivateOnlineLearning.VectorTree.play r y‖ ^ 2
```

### `DPTheory.PrivateOnlineLearning.VectorTree.history` (`def`, L1955)

```lean
def DPTheory.PrivateOnlineLearning.VectorTree.history :
{d T : ℕ} →
  (Fin T → DPTheory.PrivateOnlineLearning.VectorTree.Ball d) →
    ℕ → DPTheory.PrivateOnlineLearning.VectorTree.E d
:=
fun {d T} g t => ∑ i, if ↑i < t then ↑(g i) else 0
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

### `DPTheory.PrivateOnlineLearning.VectorTree.runTree` (`def`, L2132)

```lean
def DPTheory.PrivateOnlineLearning.VectorTree.runTree :
{d T L : ℕ} →
  {r : ℝ} →
    0 < r →
      (Fin T → DPTheory.PrivateOnlineLearning.VectorTree.Ball d) →
        (Fin d × DPTheory.PrivateOnlineLearning.Node T L → ℝ) →
          Fin T → DPTheory.PrivateOnlineLearning.VectorTree.Ball d
:=
fun {d T L} {r} hr g z t =>
  DPTheory.PrivateOnlineLearning.VectorTree.act hr
    (DPTheory.PrivateOnlineLearning.VectorTree.total t z +
      DPTheory.PrivateOnlineLearning.VectorTree.history g ↑t)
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

### `DPTheory.PrivateOnlineLearning.VectorTree.Law` (`abbrev`, L2493)

```lean
abbrev DPTheory.PrivateOnlineLearning.VectorTree.Law :
ℕ → ℕ → Type
:=
fun T d => MeasureTheory.Measure (Fin T → DPTheory.PrivateOnlineLearning.VectorTree.Ball d)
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

### `DPTheory.PrivateOnlineLearning.VectorTree.omitRow` (`def`, L2560)

```lean
def DPTheory.PrivateOnlineLearning.VectorTree.omitRow :
{d T : ℕ} →
  Fin T →
    DPTheory.PrivateOnlineLearning.VectorTree.Data T d →
      DPTheory.PrivateOnlineLearning.VectorTree.Data T d
:=
fun {d T} i x j => Function.update (x j) i false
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

### `DPTheory.PrivateOnlineLearning.VectorTree.winnings` (`def`, L2733)

```lean
def DPTheory.PrivateOnlineLearning.VectorTree.winnings :
{d T : ℕ} → DPTheory.PrivateOnlineLearning.VectorTree.Data T d → ℝ
:=
fun {d T} x =>
  ∑ j,
    ∑ t,
      DPTheory.PrivateOnlineLearning.signBit (x j t) *
        DPTheory.PrivateOnlineLearning.VectorTree.best (x j)
```

### `DPTheory.PrivateOnlineLearning.VectorTree.envelope` (`def`, L2830)

```lean
def DPTheory.PrivateOnlineLearning.VectorTree.envelope :
ℕ → ℝ → ℝ → ℝ
:=
fun T k y => 12 * ↑T * (y ^ 2 + k) - (y ^ 4 + 6 * k * y ^ 2 + 3 * k ^ 2 - 2 * k)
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

### `DPTheory.PrivateOnlineLearning.Adaptive.chance` (`def`, L3168)

```lean
def DPTheory.PrivateOnlineLearning.Adaptive.chance :
ℕ → ℕ → ℝ → ℝ
:=
fun m T s =>
  ∑ x,
    DPTheory.PrivateOnlineLearning.Adaptive.prob m s x *
      DPTheory.PrivateOnlineLearning.Adaptive.mark s x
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

### `DPTheory.PrivateOnlineLearning.Adaptive.omitRow` (`def`, L3316)

```lean
def DPTheory.PrivateOnlineLearning.Adaptive.omitRow :
{T d : ℕ} →
  Fin T →
    DPTheory.PrivateOnlineLearning.VectorTree.Data T d →
      DPTheory.PrivateOnlineLearning.VectorTree.Data T d
:=
fun {T d} i x j => Function.update (x j) i false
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

### `DPTheory.PrivateOnlineLearning.Adaptive.penalty` (`def`, L3641)

```lean
def DPTheory.PrivateOnlineLearning.Adaptive.penalty :
{T d : ℕ} → ℕ → ℝ → DPTheory.PrivateOnlineLearning.VectorTree.Data T d → ℝ
:=
fun {T d} m s x =>
  2 *
      (DPTheory.PrivateOnlineLearning.Adaptive.countGood s x -
          ↑d * DPTheory.PrivateOnlineLearning.Adaptive.chance m T s) ^
        2 /
    (↑d * DPTheory.PrivateOnlineLearning.Adaptive.chance m T s)
```

### `DPTheory.PrivateOnlineLearning.Adaptive.opening` (`def`, L3823)

```lean
def DPTheory.PrivateOnlineLearning.Adaptive.opening :
{T d : ℕ} → [NeZero T] → Fin d → Bool → DPTheory.PrivateOnlineLearning.Adaptive.Strategy T d
:=
fun {T d} [NeZero T] j b t x k => if t = 0 then if k = j then b else !b else false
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

### `DPTheory.PrivateOnlineLearning.DyadicAttack.depthFactor` (`def`, L4154)

```lean
def DPTheory.PrivateOnlineLearning.DyadicAttack.depthFactor :
Bool → ℕ → ℝ
:=
fun pad L => if pad = true then √(↑L + 2) else 1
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

### `DPTheory.PrivateOnlineLearning.DyadicAttack.coarse` (`def`, L4314)

```lean
def DPTheory.PrivateOnlineLearning.DyadicAttack.coarse :
{L : ℕ} →
  DPTheory.PrivateOnlineLearning.DyadicNode L → DPTheory.PrivateOnlineLearning.DyadicNode (L + 2)
:=
fun {L} n => ⟨⟨↑n.fst, ⋯⟩, n.snd⟩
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

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (228)

### `DPTheory.PrivateOnlineLearning.shift_eq` (`theorem`, L131)

```lean
theorem DPTheory.PrivateOnlineLearning.shift_eq :
∀ {B K n : ℕ} [inst : NeZero n] {b : Fin B} {a a' : DPTheory.PrivateOnlineLearning.Play B K n},
  (∀ (j : Fin B) (i : Fin K), j < b → a j i = a' j i) →
    DPTheory.PrivateOnlineLearning.shift b a = DPTheory.PrivateOnlineLearning.shift b a'
```

### `DPTheory.PrivateOnlineLearning.challenge_legal` (`theorem`, L139)

```lean
theorem DPTheory.PrivateOnlineLearning.challenge_legal :
∀ {B K n : ℕ} [inst : NeZero n] (x : DPTheory.PrivateOnlineLearning.Word B n),
  DPTheory.PrivateOnlineLearning.Legal (DPTheory.PrivateOnlineLearning.challenge x)
```

### `DPTheory.PrivateOnlineLearning.realizable` (`theorem`, L144)

```lean
theorem DPTheory.PrivateOnlineLearning.realizable :
∀ {B K n : ℕ} [inst : NeZero n] (x : DPTheory.PrivateOnlineLearning.Word B n)
  (a : DPTheory.PrivateOnlineLearning.Play B K n),
  ∃ w, ∀ (b : Fin B) (t : Fin K), DPTheory.PrivateOnlineLearning.challenge x b t a w = false
```

### `DPTheory.PrivateOnlineLearning.blockChain` (`theorem`, L148)

```lean
theorem DPTheory.PrivateOnlineLearning.blockChain :
∀ {B K n : ℕ} [inst : NeZero n] (x : DPTheory.PrivateOnlineLearning.Word B n) (b : Fin B)
  (v : Fin n),
  DPTheory.AdjChain DPTheory.PrivateOnlineLearning.Neighbors K
    (DPTheory.PrivateOnlineLearning.challenge (Function.update x b v))
    (DPTheory.PrivateOnlineLearning.challenge x)
```

### `DPTheory.PrivateOnlineLearning.loss_eq` (`theorem`, L185)

```lean
theorem DPTheory.PrivateOnlineLearning.loss_eq :
∀ {B K n : ℕ} [inst : NeZero n] (x : DPTheory.PrivateOnlineLearning.Word B n) (b : Fin B)
  (t : Fin K) (a : DPTheory.PrivateOnlineLearning.Play B K n),
  1 - DPTheory.PrivateOnlineLearning.hit b t (x b) a =
    if DPTheory.PrivateOnlineLearning.challenge x b t a (a b t) = true then 1 else 0
```

### `DPTheory.PrivateOnlineLearning.avg_update` (`theorem`, L191)

```lean
theorem DPTheory.PrivateOnlineLearning.avg_update :
∀ {B n : ℕ} (b : Fin B) (f : DPTheory.PrivateOnlineLearning.Word B n → ℝ),
  ∑ x, ∑ v, f (Function.update x b v) = ∑ x, ↑n * f x
```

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

### `DPTheory.PrivateOnlineLearning.littlestone` (`theorem`, L265)

```lean
theorem DPTheory.PrivateOnlineLearning.littlestone :
∀ {B n d : ℕ},
  n ^ B = 2 ^ d →
    DPTheory.PrivateOnlineLearning.Shatters B n d ∧
      ∀ (k : ℕ), DPTheory.PrivateOnlineLearning.Shatters B n k → k ≤ d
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

### `DPTheory.PrivateOnlineLearning.logBudget` (`theorem`, L305)

```lean
theorem DPTheory.PrivateOnlineLearning.logBudget :
∀ {K n : ℕ} {ε δ : ℝ},
  0 ≤ ε →
    0 < δ →
      0 < K →
        0 < n →
          ↑K * ε ≤ min (Real.log (↑n / 4)) (Real.log (1 / (4 * ↑K * δ))) →
            Real.exp (↑K * ε) / ↑n + DPTheory.PrivateOnlineLearning.slack K ε δ ≤ 1 / 2
```

### `DPTheory.PrivateOnlineLearning.expectedMistakes` (`theorem`, L318)

```lean
theorem DPTheory.PrivateOnlineLearning.expectedMistakes :
∀ {B K n : ℕ} [inst : NeZero n]
  {M :
    DPTheory.PrivateOnlineLearning.Game B K n →
      MeasureTheory.Measure (DPTheory.PrivateOnlineLearning.Play B K n)}
  (x : DPTheory.PrivateOnlineLearning.Word B n)
  [MeasureTheory.IsProbabilityMeasure (M (DPTheory.PrivateOnlineLearning.challenge x))],
  DPTheory.PrivateOnlineLearning.mistakes M x =
    ∫ (a : DPTheory.PrivateOnlineLearning.Play B K n),
      ∑ b,
        ∑ t,
          DPTheory.PrivateOnlineLearning.properLoss (DPTheory.PrivateOnlineLearning.challenge x) a b
            t ∂M (DPTheory.PrivateOnlineLearning.challenge x)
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

### `DPTheory.PrivateOnlineLearning.scaledTransfer` (`theorem`, L354)

```lean
theorem DPTheory.PrivateOnlineLearning.scaledTransfer :
∀ {Ω : Type} [inst : MeasurableSpace Ω] {μ ν : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν] {ε δ M : ℝ},
  DPTheory.EpsDeltaClose μ ν ε δ →
    0 ≤ δ →
      0 < M →
        ∀ {f : Ω → ℝ},
          Measurable f →
            (∀ (x : Ω), 0 ≤ f x) →
              (∀ (x : Ω), f x ≤ M) → ∫ (x : Ω), f x ∂μ ≤ Real.exp ε * ∫ (x : Ω), f x ∂ν + δ * M
```

### `DPTheory.PrivateOnlineLearning.transferDifference` (`theorem`, L363)

```lean
theorem DPTheory.PrivateOnlineLearning.transferDifference :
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
                    ∫ (x : Ω), f x ∂μ - ∫ (x : Ω), f x ∂ν ≤
                      2 * ε * √(∫ (x : Ω), f x ^ 2 ∂ν) + 2 * δ * M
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

### `DPTheory.PrivateOnlineLearning.burn_legal` (`theorem`, L431)

```lean
theorem DPTheory.PrivateOnlineLearning.burn_legal :
∀ {T N : ℕ} (X : Fin T → Fin N → Bool) (p q : Fin T → DPTheory.PrivateOnlineLearning.Simplex N)
  (t : Fin T),
  (∀ j < t, p j = q j) →
    DPTheory.PrivateOnlineLearning.burn X p t = DPTheory.PrivateOnlineLearning.burn X q t
```

### `DPTheory.PrivateOnlineLearning.usage_mass` (`theorem`, L441)

```lean
theorem DPTheory.PrivateOnlineLearning.usage_mass :
∀ {T N : ℕ} (p : Fin T → DPTheory.PrivateOnlineLearning.Simplex N),
  ∑ i, DPTheory.PrivateOnlineLearning.usage p T i = ↑T
```

### `DPTheory.PrivateOnlineLearning.burn_comparator` (`theorem`, L446)

```lean
theorem DPTheory.PrivateOnlineLearning.burn_comparator :
∀ {T N : ℕ} (p : Fin T → DPTheory.PrivateOnlineLearning.Simplex N) (X : Fin T → Fin N → Bool)
  (good : Finset (Fin N)),
  T < good.card → ∃ i ∈ good, ∀ (t : Fin T), DPTheory.PrivateOnlineLearning.burn X p t i = X t i
```

### `DPTheory.PrivateOnlineLearning.capped_bounds` (`theorem`, L468)

```lean
theorem DPTheory.PrivateOnlineLearning.capped_bounds :
∀ {T N : ℕ} (p : Fin T → DPTheory.PrivateOnlineLearning.Simplex N) (i : Fin N),
  0 ≤ DPTheory.PrivateOnlineLearning.capped p i ∧
    DPTheory.PrivateOnlineLearning.capped p i < 2 ∧
      DPTheory.PrivateOnlineLearning.capped p i ≤ DPTheory.PrivateOnlineLearning.usage p T i
```

### `DPTheory.PrivateOnlineLearning.burn_energy` (`theorem`, L493)

```lean
theorem DPTheory.PrivateOnlineLearning.burn_energy :
∀ {T N : ℕ} (p : Fin T → DPTheory.PrivateOnlineLearning.Simplex N),
  ∑ i, DPTheory.PrivateOnlineLearning.capped p i ^ 2 ≤ 2 * ↑T
```

### `DPTheory.PrivateOnlineLearning.mass` (`theorem`, L508)

```lean
theorem DPTheory.PrivateOnlineLearning.mass :
∀ {T : ℕ} (s u : ℝ), ∑ x, DPTheory.PrivateOnlineLearning.wt s u x = 1
```

### `DPTheory.PrivateOnlineLearning.wt_pos` (`theorem`, L512)

```lean
theorem DPTheory.PrivateOnlineLearning.wt_pos :
∀ {T : ℕ} {s u : ℝ},
  0 ≤ s →
    s ≤ 1 → u ∈ Set.Icc (-1) 1 → ∀ (x : Fin T → Bool), 0 ≤ DPTheory.PrivateOnlineLearning.wt s u x
```

### `DPTheory.PrivateOnlineLearning.eraseSum` (`theorem`, L519)

```lean
theorem DPTheory.PrivateOnlineLearning.eraseSum :
∀ {T : ℕ} (s u : ℝ) (f : (Fin T → Bool) → ℝ) (i : Fin T),
  ∑ x, (∏ j ∈ Finset.univ.erase i, DPTheory.PrivateOnlineLearning.coin s u (x j)) * f x =
    ∑ x,
      DPTheory.PrivateOnlineLearning.wt s u x *
        (f (Function.update x i true) + f (Function.update x i false))
```

### `DPTheory.PrivateOnlineLearning.iid_deriv` (`theorem`, L546)

```lean
theorem DPTheory.PrivateOnlineLearning.iid_deriv :
∀ {T : ℕ} (s : ℝ) (f : (Fin T → Bool) → ℝ) (u : ℝ),
  HasDerivAt (DPTheory.PrivateOnlineLearning.iid s f) (DPTheory.PrivateOnlineLearning.slope s f u) u
```

### `DPTheory.PrivateOnlineLearning.slope_cont` (`theorem`, L569)

```lean
theorem DPTheory.PrivateOnlineLearning.slope_cont :
∀ {T : ℕ} (s : ℝ) (f : (Fin T → Bool) → ℝ), Continuous (DPTheory.PrivateOnlineLearning.slope s f)
```

### `DPTheory.PrivateOnlineLearning.betaStein` (`theorem`, L573)

```lean
theorem DPTheory.PrivateOnlineLearning.betaStein :
∀ {T : ℕ} (s : ℝ) (f : (Fin T → Bool) → ℝ),
  ∫ (u : ℝ) in -1..1,
      DPTheory.PrivateOnlineLearning.beta u * u * DPTheory.PrivateOnlineLearning.iid s f u =
    ∫ (u : ℝ) in -1..1,
      DPTheory.PrivateOnlineLearning.kernel u * DPTheory.PrivateOnlineLearning.slope s f u
```

### `DPTheory.PrivateOnlineLearning.beta_abs` (`theorem`, L596)

```lean
theorem DPTheory.PrivateOnlineLearning.beta_abs :
∫ (u : ℝ) in -1..1, DPTheory.PrivateOnlineLearning.beta u * |u| = 3 / 8
```

### `DPTheory.PrivateOnlineLearning.kernel_mass` (`theorem`, L621)

```lean
theorem DPTheory.PrivateOnlineLearning.kernel_mass :
∫ (u : ℝ) in -1..1, DPTheory.PrivateOnlineLearning.kernel u = 1 / 5
```

### `DPTheory.PrivateOnlineLearning.pred_change` (`theorem`, L636)

```lean
theorem DPTheory.PrivateOnlineLearning.pred_change :
∀ {T : ℕ} {M : DPTheory.PrivateOnlineLearning.Learner T} {ε δ : ℝ},
  DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
    ∀ (t : Fin T) {x y : Fin T → Bool},
      DPTheory.HammingAdj x y →
        DPTheory.PrivateOnlineLearning.pred M t x - DPTheory.PrivateOnlineLearning.pred M t y ≤
          2 * (Real.exp ε - 1 + δ)
```

### `DPTheory.PrivateOnlineLearning.slope_bound` (`theorem`, L652)

```lean
theorem DPTheory.PrivateOnlineLearning.slope_bound :
∀ {T : ℕ} {M : DPTheory.PrivateOnlineLearning.Learner T} {ε δ s u : ℝ},
  DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
    0 ≤ s →
      s ≤ 1 →
        u ∈ Set.Icc (-1) 1 →
          ∀ (t : Fin T),
            DPTheory.PrivateOnlineLearning.slope s (DPTheory.PrivateOnlineLearning.pred M t) u ≤
              ↑T * (s * (Real.exp ε - 1 + δ))
```

### `DPTheory.PrivateOnlineLearning.conditionBit` (`theorem`, L667)

```lean
theorem DPTheory.PrivateOnlineLearning.conditionBit :
∀ {T : ℕ} (s u : ℝ) (t : Fin T) (f : (Fin T → Bool) → ℝ),
  DPTheory.PrivateOnlineLearning.iid s f u =
    ∑ x,
      DPTheory.PrivateOnlineLearning.wt s u x *
        (DPTheory.PrivateOnlineLearning.coin s u true * f (Function.update x t true) +
          DPTheory.PrivateOnlineLearning.coin s u false * f (Function.update x t false))
```

### `DPTheory.PrivateOnlineLearning.causal_reward` (`theorem`, L678)

```lean
theorem DPTheory.PrivateOnlineLearning.causal_reward :
∀ {T : ℕ} {M : DPTheory.PrivateOnlineLearning.Learner T},
  DPTheory.PrivateOnlineLearning.Causal M →
    ∀ (s u : ℝ) (t : Fin T),
      DPTheory.PrivateOnlineLearning.iid s
          (fun x =>
            DPTheory.PrivateOnlineLearning.signBit (x t) *
              DPTheory.PrivateOnlineLearning.pred M t x)
          u =
        s * u * DPTheory.PrivateOnlineLearning.iid s (DPTheory.PrivateOnlineLearning.pred M t) u
```

### `DPTheory.PrivateOnlineLearning.obliviousStein` (`theorem`, L698)

```lean
theorem DPTheory.PrivateOnlineLearning.obliviousStein :
∀ {T : ℕ} {M : DPTheory.PrivateOnlineLearning.Learner T} {ε δ s : ℝ},
  DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
    DPTheory.PrivateOnlineLearning.Causal M →
      0 ≤ s →
        s ≤ 1 →
          ↑T * (s * (3 / 8 - ↑T * (s * (Real.exp ε - 1 + δ)) / 5)) ≤
            DPTheory.PrivateOnlineLearning.bayesRegret M s
```

### `DPTheory.PrivateOnlineLearning.beta_mass` (`theorem`, L723)

```lean
theorem DPTheory.PrivateOnlineLearning.beta_mass :
∫ (u : ℝ) in -1..1, DPTheory.PrivateOnlineLearning.beta u = 1
```

### `DPTheory.PrivateOnlineLearning.bayes_le` (`theorem`, L736)

```lean
theorem DPTheory.PrivateOnlineLearning.bayes_le :
∀ {T : ℕ} {s c : ℝ} (M : DPTheory.PrivateOnlineLearning.Learner T),
  0 ≤ s →
    s ≤ 1 →
      (∀ (x : Fin T → Bool) (a : ↑DPTheory.PrivateOnlineLearning.Action),
          DPTheory.PrivateOnlineLearning.linearRegret M x a ≤ c) →
        DPTheory.PrivateOnlineLearning.bayesRegret M s ≤ c
```

### `DPTheory.PrivateOnlineLearning.scalarOLO` (`theorem`, L785)

```lean
theorem DPTheory.PrivateOnlineLearning.scalarOLO :
∀ {T : ℕ} {M : DPTheory.PrivateOnlineLearning.Learner T} {ε δ : ℝ},
  DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
    DPTheory.PrivateOnlineLearning.Causal M →
      0 < T →
        0 < ε →
          ε ≤ 1 →
            δ ≤ 1 / (8 * ↑T) →
              ∃ x a, 1 / 32 * min (↑T) (1 / ε) ≤ DPTheory.PrivateOnlineLearning.linearRegret M x a
```

### `DPTheory.PrivateOnlineLearning.action_integrable` (`theorem`, L811)

```lean
theorem DPTheory.PrivateOnlineLearning.action_integrable :
∀ {T : ℕ} (μ : MeasureTheory.Measure (Fin T → ↑DPTheory.PrivateOnlineLearning.Action))
  [MeasureTheory.IsProbabilityMeasure μ] (t : Fin T), MeasureTheory.Integrable (fun a => ↑(a t)) μ
```

### `DPTheory.PrivateOnlineLearning.mean_action` (`theorem`, L818)

```lean
theorem DPTheory.PrivateOnlineLearning.mean_action :
∀ {T : ℕ} (M : DPTheory.PrivateOnlineLearning.Learner T) (x : Fin T → Bool)
  [MeasureTheory.IsProbabilityMeasure (M x)] (t : Fin T),
  DPTheory.PrivateOnlineLearning.pred M t x =
    ∫ (a : Fin T → ↑DPTheory.PrivateOnlineLearning.Action), ↑(a t) ∂M x
```

### `DPTheory.PrivateOnlineLearning.scalarExpectedRegret` (`theorem`, L825)

```lean
theorem DPTheory.PrivateOnlineLearning.scalarExpectedRegret :
∀ {T : ℕ} {M : DPTheory.PrivateOnlineLearning.Learner T} {ε δ : ℝ},
  DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
    DPTheory.PrivateOnlineLearning.Causal M →
      0 < T →
        0 < ε →
          ε ≤ 1 →
            δ ≤ 1 / (8 * ↑T) →
              ∃ x u,
                1 / 32 * min (↑T) (1 / ε) ≤
                  ∫ (a : Fin T → ↑DPTheory.PrivateOnlineLearning.Action),
                    ∑ t, -DPTheory.PrivateOnlineLearning.signBit (x t) * (↑(a t) - ↑u) ∂M x
```

### `DPTheory.PrivateOnlineLearning.epsDeltaClose_of_renyiDiv_le` (`theorem`, L848)

```lean
theorem DPTheory.PrivateOnlineLearning.epsDeltaClose_of_renyiDiv_le :
∀ {β : Type u_1} [inst : MeasurableSpace β] {P Q : MeasureTheory.Measure β}
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q] {r γ : ℝ},
  1 < r →
    0 ≤ γ →
      DPTheory.renyiDiv r P Q ≤ ENNReal.ofReal γ →
        ∀ (ε : ℝ), DPTheory.EpsDeltaClose P Q ε (Real.exp (-(r - 1) * (ε - γ)))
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

### `DPTheory.PrivateOnlineLearning.instIsProbabilityMeasureGaussianVecMech` (`theorem`, L1131)

```lean
theorem DPTheory.PrivateOnlineLearning.instIsProbabilityMeasureGaussianVecMech :
∀ {α : Type u_1} {ι : Type u_2} [inst : Fintype ι] (q : α → ι → ℝ) (v : NNReal) (x : α),
  MeasureTheory.IsProbabilityMeasure (DPTheory.PrivateOnlineLearning.gaussianVecMech q v x)
```

### `DPTheory.PrivateOnlineLearning.renyiDiv_pi_gaussianReal` (`theorem`, L1186)

```lean
theorem DPTheory.PrivateOnlineLearning.renyiDiv_pi_gaussianReal :
∀ {ι : Type u_1} [inst : Fintype ι] {r : ℝ},
  1 < r →
    ∀ (μ₁ μ₂ : ι → ℝ) {v : NNReal},
      v ≠ 0 →
        DPTheory.renyiDiv r
            (MeasureTheory.Measure.pi fun i => ProbabilityTheory.gaussianReal (μ₁ i) v)
            (MeasureTheory.Measure.pi fun i => ProbabilityTheory.gaussianReal (μ₂ i) v) =
          ENNReal.ofReal ((r * ∑ i, (μ₁ i - μ₂ i) ^ 2) / (2 * ↑v))
```

### `DPTheory.PrivateOnlineLearning.gaussianVecMech_zcdp` (`theorem`, L1267)

```lean
theorem DPTheory.PrivateOnlineLearning.gaussianVecMech_zcdp :
∀ {α : Type u_1} {ι : Type u_2} [inst : Fintype ι] {Adj : α → α → Prop} {q : α → ι → ℝ} {Δ ρ : ℝ},
  0 ≤ Δ →
    0 < ρ →
      (∀ (x y : α), Adj x y → ∑ i, (q x i - q y i) ^ 2 ≤ Δ ^ 2) →
        ∀ {v : NNReal},
          v ≠ 0 →
            Δ ^ 2 / (2 * ρ) ≤ ↑v →
              DPTheory.ZCDP (DPTheory.PrivateOnlineLearning.gaussianVecMech q v) Adj ρ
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

### `DPTheory.PrivateOnlineLearning.dyadicNode_unique_at_level` (`theorem`, L1328)

```lean
theorem DPTheory.PrivateOnlineLearning.dyadicNode_unique_at_level :
∀ {L : ℕ} (lvl : Fin (L + 1)) (i : ℕ) (j₁ j₂ : Fin (2 ^ ↑lvl)),
  DPTheory.PrivateOnlineLearning.dyadicLeft L ⟨lvl, j₁⟩ ≤ i ∧
      i < DPTheory.PrivateOnlineLearning.dyadicRight L ⟨lvl, j₁⟩ →
    DPTheory.PrivateOnlineLearning.dyadicLeft L ⟨lvl, j₂⟩ ≤ i ∧
        i < DPTheory.PrivateOnlineLearning.dyadicRight L ⟨lvl, j₂⟩ →
      j₁ = j₂
```

### `DPTheory.PrivateOnlineLearning.dyadicPrefixNodesAux_card_le` (`theorem`, L1360)

```lean
theorem DPTheory.PrivateOnlineLearning.dyadicPrefixNodesAux_card_le :
∀ (L k : ℕ) (hk : k ≤ L) (t : ℕ),
  (DPTheory.PrivateOnlineLearning.dyadicPrefixNodesAux L k hk t).card ≤ k + 1
```

### `DPTheory.PrivateOnlineLearning.dyadicPrefixNodes_card_le` (`theorem`, L1372)

```lean
theorem DPTheory.PrivateOnlineLearning.dyadicPrefixNodes_card_le :
∀ (L t : ℕ), (DPTheory.PrivateOnlineLearning.dyadicPrefixNodes L t).card ≤ L + 1
```

### `DPTheory.PrivateOnlineLearning.dyadicPrefixNodesAux_indicator_sum` (`theorem`, L1377)

```lean
theorem DPTheory.PrivateOnlineLearning.dyadicPrefixNodesAux_indicator_sum :
∀ (L k : ℕ) (hk : k ≤ L),
  ∀ t ≤ 2 ^ L,
    ∀ (i : ℕ),
      (∑ node ∈ DPTheory.PrivateOnlineLearning.dyadicPrefixNodesAux L k hk t,
          if
              DPTheory.PrivateOnlineLearning.dyadicLeft L node ≤ i ∧
                i < DPTheory.PrivateOnlineLearning.dyadicRight L node then
            1
          else 0) =
        if i < t / 2 ^ (L - k) * 2 ^ (L - k) then 1 else 0
```

### `DPTheory.PrivateOnlineLearning.sum_dyadicPrefixNodes_eq_prefixSum` (`theorem`, L1507)

```lean
theorem DPTheory.PrivateOnlineLearning.sum_dyadicPrefixNodes_eq_prefixSum :
∀ {N L : ℕ},
  N ≤ 2 ^ L →
    ∀ (Δ : Fin N → ℝ) {t : ℕ},
      t ≤ N →
        ∑ node ∈ DPTheory.PrivateOnlineLearning.dyadicPrefixNodes L t,
            DPTheory.PrivateOnlineLearning.dyadicNodeSum L Δ node =
          ∑ i, if ↑i < t then Δ i else 0
```

### `DPTheory.PrivateOnlineLearning.dyadicTree_l2_sq_le` (`theorem`, L1524)

```lean
theorem DPTheory.PrivateOnlineLearning.dyadicTree_l2_sq_le :
∀ {N L : ℕ} (Δ₁ Δ₂ : Fin N → ℝ) {s : ℕ} {B : ℝ},
  0 ≤ B →
    {i | Δ₁ i ≠ Δ₂ i}.card ≤ s →
      (∀ (node : DPTheory.PrivateOnlineLearning.DyadicNode L),
          |DPTheory.PrivateOnlineLearning.dyadicNodeSum L Δ₁ node -
                DPTheory.PrivateOnlineLearning.dyadicNodeSum L Δ₂ node| ≤
            B) →
        ∑ node,
            (DPTheory.PrivateOnlineLearning.dyadicNodeSum L Δ₁ node -
                DPTheory.PrivateOnlineLearning.dyadicNodeSum L Δ₂ node) ^
              2 ≤
          B ^ 2 * ↑s * ↑(L + 1)
```

### `DPTheory.PrivateOnlineLearning.clip_mem` (`theorem`, L1604)

```lean
theorem DPTheory.PrivateOnlineLearning.clip_mem :
∀ (r y : ℝ), DPTheory.PrivateOnlineLearning.clip r y ∈ Set.Icc (-1) 1
```

### `DPTheory.PrivateOnlineLearning.strong` (`theorem`, L1609)

```lean
theorem DPTheory.PrivateOnlineLearning.strong :
∀ {r : ℝ},
  0 < r →
    ∀ (y : ℝ) (u : ↑DPTheory.PrivateOnlineLearning.Action),
      DPTheory.PrivateOnlineLearning.potential r y +
          r / 2 * (↑u - DPTheory.PrivateOnlineLearning.clip r y) ^ 2 ≤
        y * ↑u + r / 2 * ↑u ^ 2
```

### `DPTheory.PrivateOnlineLearning.oneStep` (`theorem`, L1625)

```lean
theorem DPTheory.PrivateOnlineLearning.oneStep :
∀ {r : ℝ},
  0 < r →
    ∀ (y : ℝ) (g : ↑DPTheory.PrivateOnlineLearning.Action),
      ↑g * DPTheory.PrivateOnlineLearning.clip r y ≤
        DPTheory.PrivateOnlineLearning.potential r (y + ↑g) -
            DPTheory.PrivateOnlineLearning.potential r y +
          1 / (2 * r)
```

### `DPTheory.PrivateOnlineLearning.past_step` (`theorem`, L1639)

```lean
theorem DPTheory.PrivateOnlineLearning.past_step :
∀ {T : ℕ} (g : Fin T → ↑DPTheory.PrivateOnlineLearning.Action) (t : Fin T),
  DPTheory.PrivateOnlineLearning.past g (↑t + 1) = DPTheory.PrivateOnlineLearning.past g ↑t + ↑(g t)
```

### `DPTheory.PrivateOnlineLearning.fixedNoise` (`theorem`, L1649)

```lean
theorem DPTheory.PrivateOnlineLearning.fixedNoise :
∀ {T : ℕ} {r R : ℝ},
  0 < r →
    0 < R →
      ∀ (z : ℝ) (g : Fin T → ↑DPTheory.PrivateOnlineLearning.Action)
        (u : ↑DPTheory.PrivateOnlineLearning.Action),
        ∑ t,
            ↑(g t) *
              (DPTheory.PrivateOnlineLearning.clip r
                  (z + DPTheory.PrivateOnlineLearning.past g ↑t) -
                ↑u) ≤
          r / 2 + ↑T * (1 / (2 * r)) + R + z ^ 2 / R
```

### `DPTheory.PrivateOnlineLearning.cells_card` (`theorem`, L1696)

```lean
theorem DPTheory.PrivateOnlineLearning.cells_card :
∀ {T : ℕ} (L : ℕ) (t : Fin T), (DPTheory.PrivateOnlineLearning.cells L t).card = L + 1
```

### `DPTheory.PrivateOnlineLearning.cells_sum` (`theorem`, L1699)

```lean
theorem DPTheory.PrivateOnlineLearning.cells_sum :
∀ {T L : ℕ},
  T ≤ 2 ^ L →
    ∀ (t : Fin T) (g : Fin T → ↑DPTheory.PrivateOnlineLearning.Action),
      ∑ i ∈ DPTheory.PrivateOnlineLearning.cells L t, DPTheory.PrivateOnlineLearning.query L g i =
        DPTheory.PrivateOnlineLearning.past g ↑t
```

### `DPTheory.PrivateOnlineLearning.treeSensitivity` (`theorem`, L1706)

```lean
theorem DPTheory.PrivateOnlineLearning.treeSensitivity :
∀ {T L : ℕ} (g h : Fin T → ↑DPTheory.PrivateOnlineLearning.Action),
  DPTheory.HammingAdj g h →
    ∑ i,
        (DPTheory.PrivateOnlineLearning.query L g i - DPTheory.PrivateOnlineLearning.query L h i) ^
          2 ≤
      √(4 * (↑L + 1)) ^ 2
```

### `DPTheory.PrivateOnlineLearning.instIsProbabilityMeasureForallNodeRealNoise` (`theorem`, L1738)

```lean
theorem DPTheory.PrivateOnlineLearning.instIsProbabilityMeasureForallNodeRealNoise :
∀ {T L : ℕ} (v : NNReal),
  MeasureTheory.IsProbabilityMeasure (DPTheory.PrivateOnlineLearning.noise T L v)
```

### `DPTheory.PrivateOnlineLearning.noise_sum` (`theorem`, L1741)

```lean
theorem DPTheory.PrivateOnlineLearning.noise_sum :
∀ {T L : ℕ} (S : Finset (DPTheory.PrivateOnlineLearning.Node T L)) (v : NNReal),
  MeasureTheory.Measure.map (fun z => ∑ i ∈ S, z i) (DPTheory.PrivateOnlineLearning.noise T L v) =
    ProbabilityTheory.gaussianReal 0 (↑S.card * v)
```

### `DPTheory.PrivateOnlineLearning.decode_meas` (`theorem`, L1766)

```lean
theorem DPTheory.PrivateOnlineLearning.decode_meas :
∀ {T L : ℕ} (r : ℝ), Measurable (DPTheory.PrivateOnlineLearning.decode T L r)
```

### `DPTheory.PrivateOnlineLearning.paddedPrivacy` (`theorem`, L1773)

```lean
theorem DPTheory.PrivateOnlineLearning.paddedPrivacy :
∀ {T L : ℕ} {ε δ r : ℝ} {v : NNReal},
  0 < ε →
    ε ≤ 1 →
      0 < δ →
        δ < 1 / 2 →
          v ≠ 0 →
            32 * (↑L + 1) * Real.log (1 / δ) / ε ^ 2 ≤ ↑v →
              DPTheory.ProbApproxDP (DPTheory.PrivateOnlineLearning.padded L r v)
                DPTheory.HammingAdj ε δ
```

### `DPTheory.PrivateOnlineLearning.rawZCDP` (`theorem`, L1782)

```lean
theorem DPTheory.PrivateOnlineLearning.rawZCDP :
∀ {T L : ℕ} {ρ : ℝ} {v : NNReal},
  0 < ρ →
    v ≠ 0 →
      4 * (↑L + 1) / (2 * ρ) ≤ ↑v →
        DPTheory.ProbZCDP
          (DPTheory.PrivateOnlineLearning.gaussianVecMech (DPTheory.PrivateOnlineLearning.query L)
            v)
          DPTheory.HammingAdj ρ
```

### `DPTheory.PrivateOnlineLearning.sim_meas` (`theorem`, L1790)

```lean
theorem DPTheory.PrivateOnlineLearning.sim_meas :
∀ {T L : ℕ} (r : ℝ) (g : Fin T → ↑DPTheory.PrivateOnlineLearning.Action),
  Measurable (DPTheory.PrivateOnlineLearning.simulate L r g)
```

### `DPTheory.PrivateOnlineLearning.simulation` (`theorem`, L1794)

```lean
theorem DPTheory.PrivateOnlineLearning.simulation :
∀ {T L : ℕ},
  T ≤ 2 ^ L →
    ∀ (r : ℝ) (v : NNReal) (g : Fin T → ↑DPTheory.PrivateOnlineLearning.Action),
      DPTheory.PrivateOnlineLearning.padded L r v g =
        MeasureTheory.Measure.map (DPTheory.PrivateOnlineLearning.simulate L r g)
          (DPTheory.PrivateOnlineLearning.noise T L v)
```

### `DPTheory.PrivateOnlineLearning.paddedCausal` (`theorem`, L1813)

```lean
theorem DPTheory.PrivateOnlineLearning.paddedCausal :
∀ {T L : ℕ},
  T ≤ 2 ^ L →
    ∀ (r : ℝ) (v : NNReal),
      DPTheory.PrivateOnlineLearning.Causal (DPTheory.PrivateOnlineLearning.padded L r v)
```

### `DPTheory.PrivateOnlineLearning.commonLaw` (`theorem`, L1829)

```lean
theorem DPTheory.PrivateOnlineLearning.commonLaw :
∀ {T L : ℕ},
  T ≤ 2 ^ L →
    ∀ (r : ℝ) (v : NNReal) (g : Fin T → ↑DPTheory.PrivateOnlineLearning.Action)
      (u : ↑DPTheory.PrivateOnlineLearning.Action),
      DPTheory.PrivateOnlineLearning.regret L r v g u =
        ∫ (z : ℝ),
          ∑ t,
            ↑(g t) *
              (DPTheory.PrivateOnlineLearning.clip r
                  (z + DPTheory.PrivateOnlineLearning.past g ↑t) -
                ↑u) ∂ProbabilityTheory.gaussianReal 0 ((↑L + 1) * v)
```

### `DPTheory.PrivateOnlineLearning.paddedRegret` (`theorem`, L1847)

```lean
theorem DPTheory.PrivateOnlineLearning.paddedRegret :
∀ {T L : ℕ},
  T ≤ 2 ^ L →
    ∀ {r : ℝ},
      0 < r →
        ∀ {v : NNReal},
          v ≠ 0 →
            ∀ (g : Fin T → ↑DPTheory.PrivateOnlineLearning.Action)
              (u : ↑DPTheory.PrivateOnlineLearning.Action),
              DPTheory.PrivateOnlineLearning.regret L r v g u ≤
                r / 2 + ↑T * (1 / (2 * r)) + 2 * √((↑L + 1) * ↑v)
```

### `DPTheory.PrivateOnlineLearning.paddedSupport` (`theorem`, L1879)

```lean
theorem DPTheory.PrivateOnlineLearning.paddedSupport :
∀ {T L : ℕ} (r : ℝ) (v : NNReal) (g : Fin T → ↑DPTheory.PrivateOnlineLearning.Action),
  ∀ᵐ (a : Fin T → ℝ) ∂DPTheory.PrivateOnlineLearning.padded L r v g,
    ∀ (t : Fin T), a t ∈ Set.Icc (-1) 1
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

### `DPTheory.PrivateOnlineLearning.VectorTree.feasible` (`theorem`, L1913)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.feasible :
∀ {d : ℕ} {r : ℝ},
  0 < r →
    ∀ (y : DPTheory.PrivateOnlineLearning.VectorTree.E d),
      ‖DPTheory.PrivateOnlineLearning.VectorTree.play r y‖ ≤ 1
```

### `DPTheory.PrivateOnlineLearning.VectorTree.optimal` (`theorem`, L1921)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.optimal :
∀ {d : ℕ} {r : ℝ},
  0 < r →
    ∀ (y u : DPTheory.PrivateOnlineLearning.VectorTree.E d),
      ‖u‖ ≤ 1 →
        DPTheory.PrivateOnlineLearning.VectorTree.value r y +
            r / 2 * ‖u - DPTheory.PrivateOnlineLearning.VectorTree.play r y‖ ^ 2 ≤
          inner ℝ y u + r / 2 * ‖u‖ ^ 2
```

### `DPTheory.PrivateOnlineLearning.VectorTree.step` (`theorem`, L1942)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.step :
∀ {d : ℕ} {r : ℝ},
  0 < r →
    ∀ (y : DPTheory.PrivateOnlineLearning.VectorTree.E d)
      (g : DPTheory.PrivateOnlineLearning.VectorTree.Ball d),
      inner ℝ (↑g) (DPTheory.PrivateOnlineLearning.VectorTree.play r y) ≤
        DPTheory.PrivateOnlineLearning.VectorTree.value r (y + ↑g) -
            DPTheory.PrivateOnlineLearning.VectorTree.value r y +
          1 / (2 * r)
```

### `DPTheory.PrivateOnlineLearning.VectorTree.fixed` (`theorem`, L1958)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.fixed :
∀ {d T : ℕ} {r R : ℝ},
  0 < r →
    0 < R →
      ∀ (z : DPTheory.PrivateOnlineLearning.VectorTree.E d)
        (g : Fin T → DPTheory.PrivateOnlineLearning.VectorTree.Ball d)
        (u : DPTheory.PrivateOnlineLearning.VectorTree.Ball d),
        ∑ t,
            inner ℝ (↑(g t))
              (DPTheory.PrivateOnlineLearning.VectorTree.play r
                  (z + DPTheory.PrivateOnlineLearning.VectorTree.history g ↑t) -
                ↑u) ≤
          r / 2 + ↑T * (1 / (2 * r)) + R + ‖z‖ ^ 2 / R
```

### `DPTheory.PrivateOnlineLearning.VectorTree.flatLaw` (`theorem`, L2001)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.flatLaw :
∀ {ι κ : Type} [inst : Fintype ι] [inst_1 : Fintype κ] (μ : MeasureTheory.Measure ℝ)
  [MeasureTheory.IsProbabilityMeasure μ],
  MeasureTheory.Measure.map (fun z i => z i.1 i.2)
      (MeasureTheory.Measure.pi fun x => MeasureTheory.Measure.pi fun x => μ) =
    MeasureTheory.Measure.pi fun x => μ
```

### `DPTheory.PrivateOnlineLearning.VectorTree.sensitivity` (`theorem`, L2018)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.sensitivity :
∀ {d T L : ℕ} (g h : Fin T → DPTheory.PrivateOnlineLearning.VectorTree.Ball d),
  DPTheory.HammingAdj g h →
    ∑ i,
        (DPTheory.PrivateOnlineLearning.VectorTree.tree L g i -
            DPTheory.PrivateOnlineLearning.VectorTree.tree L h i) ^
          2 ≤
      √(4 * (↑L + 1)) ^ 2
```

### `DPTheory.PrivateOnlineLearning.VectorTree.total_meas` (`theorem`, L2064)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.total_meas :
∀ {d T L : ℕ} (t : Fin T), Measurable (DPTheory.PrivateOnlineLearning.VectorTree.total t)
```

### `DPTheory.PrivateOnlineLearning.VectorTree.total_tree` (`theorem`, L2068)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.total_tree :
∀ {d T L : ℕ},
  T ≤ 2 ^ L →
    ∀ (t : Fin T) (g : Fin T → DPTheory.PrivateOnlineLearning.VectorTree.Ball d),
      DPTheory.PrivateOnlineLearning.VectorTree.total t
          (DPTheory.PrivateOnlineLearning.VectorTree.tree L g) =
        DPTheory.PrivateOnlineLearning.VectorTree.history g ↑t
```

### `DPTheory.PrivateOnlineLearning.VectorTree.instIsProbabilityMeasureForallFinRealNormal` (`theorem`, L2083)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.instIsProbabilityMeasureForallFinRealNormal :
∀ {d : ℕ} (v : NNReal),
  MeasureTheory.IsProbabilityMeasure (DPTheory.PrivateOnlineLearning.VectorTree.normal d v)
```

### `DPTheory.PrivateOnlineLearning.VectorTree.marginal` (`theorem`, L2085)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.marginal :
∀ {d T L : ℕ} (t : Fin T) (v : NNReal),
  MeasureTheory.Measure.map (DPTheory.PrivateOnlineLearning.VectorTree.total t)
      (DPTheory.PrivateOnlineLearning.VectorTree.draw d T L v) =
    MeasureTheory.Measure.map (WithLp.toLp 2)
      (DPTheory.PrivateOnlineLearning.VectorTree.normal d ((↑L + 1) * v))
```

### `DPTheory.PrivateOnlineLearning.VectorTree.act_meas` (`theorem`, L2104)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.act_meas :
∀ {d : ℕ} {r : ℝ} (hr : 0 < r), Measurable (DPTheory.PrivateOnlineLearning.VectorTree.act hr)
```

### `DPTheory.PrivateOnlineLearning.VectorTree.release_meas` (`theorem`, L2111)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.release_meas :
∀ {d T L : ℕ} {r : ℝ} (hr : 0 < r),
  Measurable (DPTheory.PrivateOnlineLearning.VectorTree.release hr)
```

### `DPTheory.PrivateOnlineLearning.VectorTree.jointZCDP` (`theorem`, L2117)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.jointZCDP :
∀ {d T L : ℕ} {ρ : ℝ} {v : NNReal},
  0 < ρ →
    v ≠ 0 →
      4 * (↑L + 1) / (2 * ρ) ≤ ↑v →
        DPTheory.ProbZCDP
          (DPTheory.PrivateOnlineLearning.gaussianVecMech
            (DPTheory.PrivateOnlineLearning.VectorTree.tree L) v)
          DPTheory.HammingAdj ρ
```

### `DPTheory.PrivateOnlineLearning.VectorTree.privacy` (`theorem`, L2123)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.privacy :
∀ {d T L : ℕ} {ε δ r : ℝ} (hr : 0 < r) {v : NNReal},
  0 < ε →
    ε ≤ 1 →
      0 < δ →
        δ < 1 / 2 →
          v ≠ 0 →
            32 * (↑L + 1) * Real.log (1 / δ) / ε ^ 2 ≤ ↑v →
              DPTheory.ProbApproxDP (DPTheory.PrivateOnlineLearning.VectorTree.algorithm L hr v)
                DPTheory.HammingAdj ε δ
```

### `DPTheory.PrivateOnlineLearning.VectorTree.run_meas` (`theorem`, L2135)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.run_meas :
∀ {d T L : ℕ} {r : ℝ} (hr : 0 < r) (g : Fin T → DPTheory.PrivateOnlineLearning.VectorTree.Ball d),
  Measurable (DPTheory.PrivateOnlineLearning.VectorTree.runTree hr g)
```

### `DPTheory.PrivateOnlineLearning.VectorTree.coupling` (`theorem`, L2139)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.coupling :
∀ {d T L : ℕ},
  T ≤ 2 ^ L →
    ∀ {r : ℝ} (hr : 0 < r) (v : NNReal)
      (g : Fin T → DPTheory.PrivateOnlineLearning.VectorTree.Ball d),
      DPTheory.PrivateOnlineLearning.VectorTree.algorithm L hr v g =
        MeasureTheory.Measure.map (DPTheory.PrivateOnlineLearning.VectorTree.runTree hr g)
          (DPTheory.PrivateOnlineLearning.VectorTree.draw d T L v)
```

### `DPTheory.PrivateOnlineLearning.VectorTree.causal` (`theorem`, L2161)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.causal :
∀ {d T L : ℕ},
  T ≤ 2 ^ L →
    ∀ {r : ℝ} (hr : 0 < r) (v : NNReal),
      DPTheory.PrivateOnlineLearning.Causal
        (DPTheory.PrivateOnlineLearning.VectorTree.algorithm L hr v)
```

### `DPTheory.PrivateOnlineLearning.VectorTree.loss_bound` (`theorem`, L2181)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.loss_bound :
∀ {d : ℕ} (g u x : DPTheory.PrivateOnlineLearning.VectorTree.Ball d), |inner ℝ (↑g) (↑x - ↑u)| ≤ 2
```

### `DPTheory.PrivateOnlineLearning.VectorTree.sameRisk` (`theorem`, L2186)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.sameRisk :
∀ {d T L : ℕ},
  T ≤ 2 ^ L →
    ∀ {r : ℝ} (hr : 0 < r) (v : NNReal)
      (g : Fin T → DPTheory.PrivateOnlineLearning.VectorTree.Ball d)
      (u : DPTheory.PrivateOnlineLearning.VectorTree.Ball d),
      DPTheory.PrivateOnlineLearning.VectorTree.risk
          (DPTheory.PrivateOnlineLearning.VectorTree.algorithm L hr v) g u =
        ∫ (z : Fin d → ℝ),
          ∑ t,
            inner ℝ (↑(g t))
              (DPTheory.PrivateOnlineLearning.VectorTree.play r
                  (WithLp.toLp 2 z + DPTheory.PrivateOnlineLearning.VectorTree.history g ↑t) -
                ↑u) ∂DPTheory.PrivateOnlineLearning.VectorTree.normal d ((↑L + 1) * v)
```

### `DPTheory.PrivateOnlineLearning.VectorTree.moment` (`theorem`, L2209)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.moment :
∀ (d : ℕ) (v : NNReal),
  MeasureTheory.Integrable (fun z => ‖WithLp.toLp 2 z‖ ^ 2)
      (DPTheory.PrivateOnlineLearning.VectorTree.normal d v) ∧
    ∫ (z : Fin d → ℝ), ‖WithLp.toLp 2 z‖ ^ 2 ∂DPTheory.PrivateOnlineLearning.VectorTree.normal d v =
      ↑d * ↑v
```

### `DPTheory.PrivateOnlineLearning.VectorTree.upper` (`theorem`, L2230)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.upper :
∀ {d T L : ℕ},
  T ≤ 2 ^ L →
    ∀ {r : ℝ} (hr : 0 < r) {v : NNReal},
      0 < d →
        v ≠ 0 →
          ∀ (g : Fin T → DPTheory.PrivateOnlineLearning.VectorTree.Ball d)
            (u : DPTheory.PrivateOnlineLearning.VectorTree.Ball d),
            DPTheory.PrivateOnlineLearning.VectorTree.risk
                (DPTheory.PrivateOnlineLearning.VectorTree.algorithm L hr v) g u ≤
              r / 2 + ↑T * (1 / (2 * r)) + 2 * √(↑d * ((↑L + 1) * ↑v))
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

### `DPTheory.PrivateOnlineLearning.VectorTree.prob_avg` (`theorem`, L2306)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.prob_avg :
∀ {T : ℕ} (s : ℝ) (f : DPTheory.PrivateOnlineLearning.VectorTree.Col T → ℝ),
  ∑ x, DPTheory.PrivateOnlineLearning.VectorTree.prob s x * f x =
    ∫ (u : ℝ) in -1..1,
      DPTheory.PrivateOnlineLearning.beta u * DPTheory.PrivateOnlineLearning.iid s f u
```

### `DPTheory.PrivateOnlineLearning.VectorTree.prob_sum` (`theorem`, L2313)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.prob_sum :
∀ {T : ℕ} (s : ℝ), ∑ x, DPTheory.PrivateOnlineLearning.VectorTree.prob s x = 1
```

### `DPTheory.PrivateOnlineLearning.VectorTree.prob_nn` (`theorem`, L2316)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.prob_nn :
∀ {T : ℕ} {s : ℝ},
  0 ≤ s →
    s ≤ 1 / 3 →
      ∀ (x : DPTheory.PrivateOnlineLearning.VectorTree.Col T),
        0 ≤ DPTheory.PrivateOnlineLearning.VectorTree.prob s x
```

### `DPTheory.PrivateOnlineLearning.VectorTree.coeff_le` (`theorem`, L2321)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.coeff_le :
∀ {T : ℕ} {s : ℝ},
  0 ≤ s →
    s ≤ 1 / 3 →
      ∀ (t : Fin T) (x : DPTheory.PrivateOnlineLearning.VectorTree.Col T),
        |DPTheory.PrivateOnlineLearning.VectorTree.coeff s t x| ≤
          DPTheory.PrivateOnlineLearning.VectorTree.prob s x * (3 * s / 8)
```

### `DPTheory.PrivateOnlineLearning.VectorTree.score_spec` (`theorem`, L2350)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.score_spec :
∀ {T : ℕ} {s : ℝ},
  0 ≤ s →
    s ≤ 1 / 3 →
      ∀ (t : Fin T) (x : DPTheory.PrivateOnlineLearning.VectorTree.Col T),
        DPTheory.PrivateOnlineLearning.VectorTree.prob s x *
              DPTheory.PrivateOnlineLearning.VectorTree.score s t x =
            DPTheory.PrivateOnlineLearning.VectorTree.coeff s t x ∧
          |DPTheory.PrivateOnlineLearning.VectorTree.score s t x| ≤ 3 * s / 8
```

### `DPTheory.PrivateOnlineLearning.VectorTree.score_avg` (`theorem`, L2360)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.score_avg :
∀ {T : ℕ} {s : ℝ},
  0 ≤ s →
    s ≤ 1 / 3 →
      ∀ (t : Fin T) (f : DPTheory.PrivateOnlineLearning.VectorTree.Col T → ℝ),
        ∑ x,
            DPTheory.PrivateOnlineLearning.VectorTree.prob s x *
              (DPTheory.PrivateOnlineLearning.VectorTree.score s t x * f x) =
          ∫ (u : ℝ) in -1..1,
            DPTheory.PrivateOnlineLearning.kernel u *
              ∑ x,
                DPTheory.PrivateOnlineLearning.wt s u x *
                  (s / 2 * (f (Function.update x t true) - f (Function.update x t false)))
```

### `DPTheory.PrivateOnlineLearning.VectorTree.cancel` (`theorem`, L2381)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.cancel :
∀ {T : ℕ} {s : ℝ},
  0 ≤ s →
    s ≤ 1 / 3 →
      ∀ (t : Fin T) (f : DPTheory.PrivateOnlineLearning.VectorTree.Col T → ℝ),
        DPTheory.PrivateOnlineLearning.VectorTree.Blind t f →
          ∑ x,
              DPTheory.PrivateOnlineLearning.VectorTree.prob s x *
                (DPTheory.PrivateOnlineLearning.VectorTree.score s t x * f x) =
            0
```

### `DPTheory.PrivateOnlineLearning.VectorTree.columnStein` (`theorem`, L2386)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.columnStein :
∀ {T : ℕ} {s : ℝ},
  0 ≤ s →
    s ≤ 1 / 3 →
      ∀ (t : Fin T) (f : DPTheory.PrivateOnlineLearning.VectorTree.Col T → ℝ),
        DPTheory.PrivateOnlineLearning.VectorTree.Blind t f →
          ∑ x,
              DPTheory.PrivateOnlineLearning.VectorTree.prob s x *
                (DPTheory.PrivateOnlineLearning.signBit (x t) * f x) =
            s *
              ∑ i,
                ∑ x,
                  DPTheory.PrivateOnlineLearning.VectorTree.prob s x *
                    (DPTheory.PrivateOnlineLearning.VectorTree.score s i x * f x)
```

### `DPTheory.PrivateOnlineLearning.VectorTree.gain` (`theorem`, L2405)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.gain :
∀ {T : ℕ} {s : ℝ},
  0 ≤ s →
    s ≤ 1 / 3 →
      ↑T * (s * (3 / 8)) ≤
        ∑ x,
          DPTheory.PrivateOnlineLearning.VectorTree.prob s x *
            ∑ t,
              DPTheory.PrivateOnlineLearning.signBit (x t) *
                DPTheory.PrivateOnlineLearning.VectorTree.best x
```

### `DPTheory.PrivateOnlineLearning.VectorTree.weights` (`theorem`, L2439)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.weights :
∀ {d T : ℕ} (s : ℝ), ∑ x, DPTheory.PrivateOnlineLearning.VectorTree.weight s x = 1
```

### `DPTheory.PrivateOnlineLearning.VectorTree.integrateColumn` (`theorem`, L2443)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.integrateColumn :
∀ {d T : ℕ} (s : ℝ) (j : Fin d) (f : DPTheory.PrivateOnlineLearning.VectorTree.Data T d → ℝ),
  ∑ x, DPTheory.PrivateOnlineLearning.VectorTree.weight s x * f x =
    ∑ x,
      DPTheory.PrivateOnlineLearning.VectorTree.weight s x *
        ∑ y, DPTheory.PrivateOnlineLearning.VectorTree.prob s y * f (Function.update x j y)
```

### `DPTheory.PrivateOnlineLearning.VectorTree.centered` (`theorem`, L2466)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.centered :
∀ {d T : ℕ} {s : ℝ},
  0 ≤ s →
    s ≤ 1 / 3 →
      ∀ (i : Fin T) (j : Fin d) (f : DPTheory.PrivateOnlineLearning.VectorTree.Data T d → ℝ),
        (∀ (x : Fin d → DPTheory.PrivateOnlineLearning.VectorTree.Col T) (b : Bool),
            f (Function.update x j (Function.update (x j) i b)) = f x) →
          ∑ x,
              DPTheory.PrivateOnlineLearning.VectorTree.weight s x *
                (DPTheory.PrivateOnlineLearning.VectorTree.score s i (x j) * f x) =
            0
```

### `DPTheory.PrivateOnlineLearning.VectorTree.productStein` (`theorem`, L2477)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.productStein :
∀ {d T : ℕ} {s : ℝ},
  0 ≤ s →
    s ≤ 1 / 3 →
      ∀ (t : Fin T) (j : Fin d) (f : DPTheory.PrivateOnlineLearning.VectorTree.Data T d → ℝ),
        (∀ (x : Fin d → DPTheory.PrivateOnlineLearning.VectorTree.Col T) (b : Bool),
            f (Function.update x j (Function.update (x j) t b)) = f x) →
          ∑ x,
              DPTheory.PrivateOnlineLearning.VectorTree.weight s x *
                (DPTheory.PrivateOnlineLearning.signBit (x j t) * f x) =
            s *
              ∑ i,
                ∑ x,
                  DPTheory.PrivateOnlineLearning.VectorTree.weight s x *
                    (DPTheory.PrivateOnlineLearning.VectorTree.score s i (x j) * f x)
```

### `DPTheory.PrivateOnlineLearning.VectorTree.coord_meas` (`theorem`, L2496)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.coord_meas :
∀ {d T : ℕ} (t : Fin T) (j : Fin d),
  Measurable (DPTheory.PrivateOnlineLearning.VectorTree.coord t j)
```

### `DPTheory.PrivateOnlineLearning.VectorTree.coord_bd` (`theorem`, L2500)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.coord_bd :
∀ {d T : ℕ} (t : Fin T) (j : Fin d) (a : Fin T → DPTheory.PrivateOnlineLearning.VectorTree.Ball d),
  |DPTheory.PrivateOnlineLearning.VectorTree.coord t j a| ≤ 1
```

### `DPTheory.PrivateOnlineLearning.VectorTree.coord_int` (`theorem`, L2503)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.coord_int :
∀ {d T : ℕ} (t : Fin T) (j : Fin d) (μ : DPTheory.PrivateOnlineLearning.VectorTree.Law T d)
  [MeasureTheory.IsProbabilityMeasure μ],
  MeasureTheory.Integrable (DPTheory.PrivateOnlineLearning.VectorTree.coord t j) μ
```

### `DPTheory.PrivateOnlineLearning.VectorTree.pair_int` (`theorem`, L2508)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.pair_int :
∀ {d T : ℕ} (t : Fin T) (j k : Fin d) (μ : DPTheory.PrivateOnlineLearning.VectorTree.Law T d)
  [MeasureTheory.IsProbabilityMeasure μ],
  MeasureTheory.Integrable
    (fun a =>
      DPTheory.PrivateOnlineLearning.VectorTree.coord t j a *
        DPTheory.PrivateOnlineLearning.VectorTree.coord t k a)
    μ
```

### `DPTheory.PrivateOnlineLearning.VectorTree.row_meas` (`theorem`, L2518)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.row_meas :
∀ {d T : ℕ} (s : ℝ) (i t : Fin T) (x : DPTheory.PrivateOnlineLearning.VectorTree.Data T d),
  Measurable (DPTheory.PrivateOnlineLearning.VectorTree.traceRow s i t x)
```

### `DPTheory.PrivateOnlineLearning.VectorTree.energy` (`theorem`, L2521)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.energy :
∀ {d T : ℕ} (t : Fin T) (a : Fin T → DPTheory.PrivateOnlineLearning.VectorTree.Ball d),
  ∑ j, DPTheory.PrivateOnlineLearning.VectorTree.coord t j a ^ 2 ≤ 1
```

### `DPTheory.PrivateOnlineLearning.VectorTree.row_bound` (`theorem`, L2525)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.row_bound :
∀ {d T : ℕ} {s : ℝ},
  0 ≤ s →
    s ≤ 1 / 3 →
      ∀ (i t : Fin T) (x : DPTheory.PrivateOnlineLearning.VectorTree.Data T d)
        (a : Fin T → DPTheory.PrivateOnlineLearning.VectorTree.Ball d),
        |DPTheory.PrivateOnlineLearning.VectorTree.traceRow s i t x a| ≤ √↑d * (3 * s / 8)
```

### `DPTheory.PrivateOnlineLearning.VectorTree.row_mean` (`theorem`, L2536)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.row_mean :
∀ {d T : ℕ} (s : ℝ) (i t : Fin T) (x : DPTheory.PrivateOnlineLearning.VectorTree.Data T d)
  (μ : DPTheory.PrivateOnlineLearning.VectorTree.Law T d) [MeasureTheory.IsProbabilityMeasure μ],
  ∫ (a : Fin T → DPTheory.PrivateOnlineLearning.VectorTree.Ball d),
      DPTheory.PrivateOnlineLearning.VectorTree.traceRow s i t x a ∂μ =
    ∑ j,
      DPTheory.PrivateOnlineLearning.VectorTree.score s i (x j) *
        ∫ (a : Fin T → DPTheory.PrivateOnlineLearning.VectorTree.Ball d),
          DPTheory.PrivateOnlineLearning.VectorTree.coord t j a ∂μ
```

### `DPTheory.PrivateOnlineLearning.VectorTree.row_sq` (`theorem`, L2542)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.row_sq :
∀ {d T : ℕ} (s : ℝ) (i t : Fin T) (x : DPTheory.PrivateOnlineLearning.VectorTree.Data T d)
  (μ : DPTheory.PrivateOnlineLearning.VectorTree.Law T d) [MeasureTheory.IsProbabilityMeasure μ],
  ∫ (a : Fin T → DPTheory.PrivateOnlineLearning.VectorTree.Ball d),
      DPTheory.PrivateOnlineLearning.VectorTree.traceRow s i t x a ^ 2 ∂μ =
    ∑ j,
      ∑ k,
        DPTheory.PrivateOnlineLearning.VectorTree.score s i (x j) *
          (DPTheory.PrivateOnlineLearning.VectorTree.score s i (x k) *
            ∫ (a : Fin T → DPTheory.PrivateOnlineLearning.VectorTree.Ball d),
              DPTheory.PrivateOnlineLearning.VectorTree.coord t j a *
                DPTheory.PrivateOnlineLearning.VectorTree.coord t k a ∂μ)
```

### `DPTheory.PrivateOnlineLearning.VectorTree.omit_update` (`theorem`, L2562)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.omit_update :
∀ {d T : ℕ} (i : Fin T) (x : DPTheory.PrivateOnlineLearning.VectorTree.Data T d) (j : Fin d)
  (b : Bool),
  DPTheory.PrivateOnlineLearning.VectorTree.omitRow i
      (Function.update x j (Function.update (x j) i b)) =
    DPTheory.PrivateOnlineLearning.VectorTree.omitRow i x
```

### `DPTheory.PrivateOnlineLearning.VectorTree.weight_nn` (`theorem`, L2569)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.weight_nn :
∀ {d T : ℕ} {s : ℝ},
  0 ≤ s →
    s ≤ 1 / 3 →
      ∀ (x : DPTheory.PrivateOnlineLearning.VectorTree.Data T d),
        0 ≤ DPTheory.PrivateOnlineLearning.VectorTree.weight s x
```

### `DPTheory.PrivateOnlineLearning.VectorTree.decoupled` (`theorem`, L2572)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.decoupled :
∀ {d T : ℕ} {s : ℝ},
  0 ≤ s →
    s ≤ 1 / 3 →
      ∀ (i t : Fin T)
        (P :
          DPTheory.PrivateOnlineLearning.VectorTree.Data T d →
            DPTheory.PrivateOnlineLearning.VectorTree.Law T d)
        [∀ (x : DPTheory.PrivateOnlineLearning.VectorTree.Data T d),
            MeasureTheory.IsProbabilityMeasure (P x)],
        ∑ x,
              DPTheory.PrivateOnlineLearning.VectorTree.weight s x *
                ∫ (a : Fin T → DPTheory.PrivateOnlineLearning.VectorTree.Ball d),
                  DPTheory.PrivateOnlineLearning.VectorTree.traceRow s i t x
                    a ∂P (DPTheory.PrivateOnlineLearning.VectorTree.omitRow i x) =
            0 ∧
          ∑ x,
              DPTheory.PrivateOnlineLearning.VectorTree.weight s x *
                ∫ (a : Fin T → DPTheory.PrivateOnlineLearning.VectorTree.Ball d),
                  DPTheory.PrivateOnlineLearning.VectorTree.traceRow s i t x a ^
                    2 ∂P (DPTheory.PrivateOnlineLearning.VectorTree.omitRow i x) ≤
            (3 * s / 8) ^ 2
```

### `DPTheory.PrivateOnlineLearning.VectorTree.weightedRoot` (`theorem`, L2620)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.weightedRoot :
∀ {d T : ℕ} {s : ℝ},
  0 ≤ s →
    s ≤ 1 / 3 →
      ∀ (f : DPTheory.PrivateOnlineLearning.VectorTree.Data T d → ℝ),
        ∑ x, DPTheory.PrivateOnlineLearning.VectorTree.weight s x * f x ≤ (3 * s / 8) ^ 2 →
          (∀ (x : DPTheory.PrivateOnlineLearning.VectorTree.Data T d), 0 ≤ f x) →
            ∑ x, DPTheory.PrivateOnlineLearning.VectorTree.weight s x * √(f x) ≤ 3 * s / 8
```

### `DPTheory.PrivateOnlineLearning.VectorTree.rowAdjacent` (`theorem`, L2651)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.rowAdjacent :
∀ {d T : ℕ} (x : DPTheory.PrivateOnlineLearning.VectorTree.Data T d) (i : Fin T),
  DPTheory.HammingAdj (DPTheory.PrivateOnlineLearning.VectorTree.gradients x)
    (DPTheory.PrivateOnlineLearning.VectorTree.gradients
      (DPTheory.PrivateOnlineLearning.VectorTree.omitRow i x))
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

### `DPTheory.PrivateOnlineLearning.VectorTree.pastOnly` (`theorem`, L2693)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.pastOnly :
∀ {d T : ℕ} {M : DPTheory.PrivateOnlineLearning.VectorTree.Policy T d},
  DPTheory.PrivateOnlineLearning.Causal M →
    ∀ (t : Fin T) (j : Fin d) (x : DPTheory.PrivateOnlineLearning.VectorTree.Data T d) (b : Bool),
      DPTheory.PrivateOnlineLearning.VectorTree.mean M t j
          (Function.update x j (Function.update (x j) t b)) =
        DPTheory.PrivateOnlineLearning.VectorTree.mean M t j x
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

### `DPTheory.PrivateOnlineLearning.VectorTree.winningsBound` (`theorem`, L2735)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.winningsBound :
∀ {d T : ℕ} {s : ℝ},
  0 ≤ s →
    s ≤ 1 / 3 →
      ↑d * (↑T * (s * (3 / 8))) ≤
        ∑ x,
          DPTheory.PrivateOnlineLearning.VectorTree.weight s x *
            DPTheory.PrivateOnlineLearning.VectorTree.winnings x
```

### `DPTheory.PrivateOnlineLearning.VectorTree.risk_eq` (`theorem`, L2749)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.risk_eq :
∀ {d T : ℕ},
  0 < d →
    ∀ (M : DPTheory.PrivateOnlineLearning.VectorTree.Policy T d)
      (x : DPTheory.PrivateOnlineLearning.VectorTree.Data T d)
      [MeasureTheory.IsProbabilityMeasure
          (M (DPTheory.PrivateOnlineLearning.VectorTree.gradients x))],
      DPTheory.PrivateOnlineLearning.VectorTree.risk M
          (DPTheory.PrivateOnlineLearning.VectorTree.gradients x)
          (DPTheory.PrivateOnlineLearning.VectorTree.benchmark x) =
        DPTheory.PrivateOnlineLearning.VectorTree.winnings x / ↑d -
          (∑ t, DPTheory.PrivateOnlineLearning.VectorTree.reward M t x) / √↑d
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

### `DPTheory.PrivateOnlineLearning.VectorTree.expectedRegret` (`theorem`, L2792)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.expectedRegret :
∀ {d T : ℕ} {M : DPTheory.PrivateOnlineLearning.VectorTree.Policy T d} {ε δ : ℝ},
  DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
    DPTheory.PrivateOnlineLearning.Causal M →
      0 < d →
        0 < T →
          0 < ε →
            ε ≤ 1 →
              δ ≤ 1 / (8 * ↑T) →
                ∃ g u,
                  1 / 32 * min (↑T) (√↑d / ε) ≤ DPTheory.PrivateOnlineLearning.VectorTree.risk M g u
```

### `DPTheory.PrivateOnlineLearning.VectorTree.lowerExample` (`theorem`, L2821)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.lowerExample :
∀ (P : DPTheory.PrivateOnlineLearning.VectorTree.Policy 1024 4),
  DPTheory.PrivateOnlineLearning.Causal P →
    DPTheory.ProbApproxDP P DPTheory.HammingAdj (1 / 256) (1 / 8192) →
      ∃ g u, 16 ≤ DPTheory.PrivateOnlineLearning.VectorTree.risk P g u
```

### `DPTheory.PrivateOnlineLearning.VectorTree.walk` (`theorem`, L2834)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.walk :
∀ {T : ℕ} (S : Finset (Fin T)),
  DPTheory.PrivateOnlineLearning.iid 0
      (fun x =>
        DPTheory.PrivateOnlineLearning.VectorTree.envelope T (↑T - ↑S.card)
          (∑ i ∈ S, DPTheory.PrivateOnlineLearning.signBit (x i)))
      0 =
    DPTheory.PrivateOnlineLearning.VectorTree.envelope T (↑T) 0
```

### `DPTheory.PrivateOnlineLearning.VectorTree.walk_gain` (`theorem`, L2854)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.walk_gain :
∀ {T : ℕ},
  0 < T →
    √↑T / 2 ≤
      ∑ x,
        DPTheory.PrivateOnlineLearning.VectorTree.prob 0 x *
          ∑ t,
            DPTheory.PrivateOnlineLearning.signBit (x t) *
              DPTheory.PrivateOnlineLearning.VectorTree.best x
```

### `DPTheory.PrivateOnlineLearning.VectorTree.nonprivate` (`theorem`, L2894)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.nonprivate :
∀ {d T : ℕ} {M : DPTheory.PrivateOnlineLearning.VectorTree.Policy T d},
  DPTheory.PrivateOnlineLearning.Causal M →
    (∀ (g : Fin T → DPTheory.PrivateOnlineLearning.VectorTree.Ball d),
        MeasureTheory.IsProbabilityMeasure (M g)) →
      0 < d → 0 < T → ∃ g u, √↑T / 2 ≤ DPTheory.PrivateOnlineLearning.VectorTree.risk M g u
```

### `DPTheory.PrivateOnlineLearning.VectorTree.lower` (`theorem`, L2931)

```lean
theorem DPTheory.PrivateOnlineLearning.VectorTree.lower :
∀ {d T : ℕ} {M : DPTheory.PrivateOnlineLearning.VectorTree.Policy T d} {ε δ : ℝ},
  DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
    DPTheory.PrivateOnlineLearning.Causal M →
      0 < d →
        0 < T →
          0 < ε →
            ε ≤ 1 →
              δ ≤ 1 / (8 * ↑T) →
                ∃ g u,
                  (√↑T + min (↑T) (√↑d / ε)) / 34 ≤
                    DPTheory.PrivateOnlineLearning.VectorTree.risk M g u
```

### `DPTheory.PrivateOnlineLearning.Adaptive.Zpos` (`theorem`, L2953)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.Zpos :
∀ (m : ℕ), 0 < DPTheory.PrivateOnlineLearning.Adaptive.Z m
```

### `DPTheory.PrivateOnlineLearning.Adaptive.prior_nn` (`theorem`, L2960)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.prior_nn :
∀ (m : ℕ) {u : ℝ}, u ∈ Set.Icc (-1) 1 → 0 ≤ DPTheory.PrivateOnlineLearning.Adaptive.prior m u
```

### `DPTheory.PrivateOnlineLearning.Adaptive.prior_mass` (`theorem`, L2963)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.prior_mass :
∀ (m : ℕ), ∫ (u : ℝ) in -1..1, DPTheory.PrivateOnlineLearning.Adaptive.prior m u = 1
```

### `DPTheory.PrivateOnlineLearning.Adaptive.stein_eq` (`theorem`, L2968)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.stein_eq :
∀ (m : ℕ) (u : ℝ),
  DPTheory.PrivateOnlineLearning.Adaptive.steinK m u =
    DPTheory.PrivateOnlineLearning.Adaptive.prior m u * (1 - u ^ 2) / (2 * (↑m + 1))
```

### `DPTheory.PrivateOnlineLearning.Adaptive.generalStein` (`theorem`, L2972)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.generalStein :
∀ {T : ℕ} (m : ℕ) (s : ℝ) (f : DPTheory.PrivateOnlineLearning.VectorTree.Col T → ℝ),
  ∫ (u : ℝ) in -1..1,
      DPTheory.PrivateOnlineLearning.Adaptive.prior m u * u *
        DPTheory.PrivateOnlineLearning.iid s f u =
    ∫ (u : ℝ) in -1..1,
      DPTheory.PrivateOnlineLearning.Adaptive.steinK m u *
        DPTheory.PrivateOnlineLearning.slope s f u
```

### `DPTheory.PrivateOnlineLearning.Adaptive.prob_avg` (`theorem`, L3011)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.prob_avg :
∀ {T : ℕ} (m : ℕ) (s : ℝ) (f : DPTheory.PrivateOnlineLearning.VectorTree.Col T → ℝ),
  ∑ x, DPTheory.PrivateOnlineLearning.Adaptive.prob m s x * f x =
    ∫ (u : ℝ) in -1..1,
      DPTheory.PrivateOnlineLearning.Adaptive.prior m u * DPTheory.PrivateOnlineLearning.iid s f u
```

### `DPTheory.PrivateOnlineLearning.Adaptive.prob_sum` (`theorem`, L3018)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.prob_sum :
∀ {T : ℕ} (m : ℕ) (s : ℝ), ∑ x, DPTheory.PrivateOnlineLearning.Adaptive.prob m s x = 1
```

### `DPTheory.PrivateOnlineLearning.Adaptive.prob_nn` (`theorem`, L3021)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.prob_nn :
∀ {T : ℕ} (m : ℕ) {s : ℝ},
  0 ≤ s →
    s ≤ 1 / 3 →
      ∀ (x : DPTheory.PrivateOnlineLearning.VectorTree.Col T),
        0 ≤ DPTheory.PrivateOnlineLearning.Adaptive.prob m s x
```

### `DPTheory.PrivateOnlineLearning.Adaptive.coeff_le` (`theorem`, L3026)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.coeff_le :
∀ {T : ℕ} (m : ℕ) {s : ℝ},
  0 ≤ s →
    s ≤ 1 / 3 →
      ∀ (t : Fin T) (x : DPTheory.PrivateOnlineLearning.VectorTree.Col T),
        |DPTheory.PrivateOnlineLearning.Adaptive.coeff m s t x| ≤
          DPTheory.PrivateOnlineLearning.Adaptive.prob m s x *
            DPTheory.PrivateOnlineLearning.Adaptive.scale m s
```

### `DPTheory.PrivateOnlineLearning.Adaptive.score_spec` (`theorem`, L3056)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.score_spec :
∀ {T : ℕ} (m : ℕ) {s : ℝ},
  0 ≤ s →
    s ≤ 1 / 3 →
      ∀ (t : Fin T) (x : DPTheory.PrivateOnlineLearning.VectorTree.Col T),
        DPTheory.PrivateOnlineLearning.Adaptive.prob m s x *
              DPTheory.PrivateOnlineLearning.Adaptive.score m s t x =
            DPTheory.PrivateOnlineLearning.Adaptive.coeff m s t x ∧
          |DPTheory.PrivateOnlineLearning.Adaptive.score m s t x| ≤
            DPTheory.PrivateOnlineLearning.Adaptive.scale m s
```

### `DPTheory.PrivateOnlineLearning.Adaptive.score_avg` (`theorem`, L3066)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.score_avg :
∀ {T : ℕ} (m : ℕ) {s : ℝ},
  0 ≤ s →
    s ≤ 1 / 3 →
      ∀ (t : Fin T) (f : DPTheory.PrivateOnlineLearning.VectorTree.Col T → ℝ),
        ∑ x,
            DPTheory.PrivateOnlineLearning.Adaptive.prob m s x *
              (DPTheory.PrivateOnlineLearning.Adaptive.score m s t x * f x) =
          ∫ (u : ℝ) in -1..1,
            DPTheory.PrivateOnlineLearning.Adaptive.steinK m u *
              ∑ x,
                DPTheory.PrivateOnlineLearning.wt s u x *
                  (s / 2 * (f (Function.update x t true) - f (Function.update x t false)))
```

### `DPTheory.PrivateOnlineLearning.Adaptive.cancel` (`theorem`, L3087)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.cancel :
∀ {T : ℕ} (m : ℕ) {s : ℝ},
  0 ≤ s →
    s ≤ 1 / 3 →
      ∀ (t : Fin T) (f : DPTheory.PrivateOnlineLearning.VectorTree.Col T → ℝ),
        DPTheory.PrivateOnlineLearning.Adaptive.Blind t f →
          ∑ x,
              DPTheory.PrivateOnlineLearning.Adaptive.prob m s x *
                (DPTheory.PrivateOnlineLearning.Adaptive.score m s t x * f x) =
            0
```

### `DPTheory.PrivateOnlineLearning.Adaptive.columnStein` (`theorem`, L3092)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.columnStein :
∀ {T : ℕ} (m : ℕ) {s : ℝ},
  0 ≤ s →
    s ≤ 1 / 3 →
      ∀ (t : Fin T) (f : DPTheory.PrivateOnlineLearning.VectorTree.Col T → ℝ),
        DPTheory.PrivateOnlineLearning.Adaptive.Blind t f →
          ∑ x,
              DPTheory.PrivateOnlineLearning.Adaptive.prob m s x *
                (DPTheory.PrivateOnlineLearning.signBit (x t) * f x) =
            s *
              ∑ i,
                ∑ x,
                  DPTheory.PrivateOnlineLearning.Adaptive.prob m s x *
                    (DPTheory.PrivateOnlineLearning.Adaptive.score m s i x * f x)
```

### `DPTheory.PrivateOnlineLearning.Adaptive.weights` (`theorem`, L3111)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.weights :
∀ {T d : ℕ} (m : ℕ) (s : ℝ), ∑ x, DPTheory.PrivateOnlineLearning.Adaptive.weight m s x = 1
```

### `DPTheory.PrivateOnlineLearning.Adaptive.integrateColumn` (`theorem`, L3115)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.integrateColumn :
∀ {T d : ℕ} (m : ℕ) (s : ℝ) (j : Fin d)
  (f : DPTheory.PrivateOnlineLearning.VectorTree.Data T d → ℝ),
  ∑ x, DPTheory.PrivateOnlineLearning.Adaptive.weight m s x * f x =
    ∑ x,
      DPTheory.PrivateOnlineLearning.Adaptive.weight m s x *
        ∑ y, DPTheory.PrivateOnlineLearning.Adaptive.prob m s y * f (Function.update x j y)
```

### `DPTheory.PrivateOnlineLearning.Adaptive.centered` (`theorem`, L3138)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.centered :
∀ {T d : ℕ} (m : ℕ) {s : ℝ},
  0 ≤ s →
    s ≤ 1 / 3 →
      ∀ (i : Fin T) (j : Fin d) (f : DPTheory.PrivateOnlineLearning.VectorTree.Data T d → ℝ),
        (∀ (x : Fin d → DPTheory.PrivateOnlineLearning.VectorTree.Col T) (b : Bool),
            f (Function.update x j (Function.update (x j) i b)) = f x) →
          ∑ x,
              DPTheory.PrivateOnlineLearning.Adaptive.weight m s x *
                (DPTheory.PrivateOnlineLearning.Adaptive.score m s i (x j) * f x) =
            0
```

### `DPTheory.PrivateOnlineLearning.Adaptive.productStein` (`theorem`, L3149)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.productStein :
∀ {T d : ℕ} (m : ℕ) {s : ℝ},
  0 ≤ s →
    s ≤ 1 / 3 →
      ∀ (t : Fin T) (j : Fin d) (f : DPTheory.PrivateOnlineLearning.VectorTree.Data T d → ℝ),
        (∀ (x : Fin d → DPTheory.PrivateOnlineLearning.VectorTree.Col T) (b : Bool),
            f (Function.update x j (Function.update (x j) t b)) = f x) →
          ∑ x,
              DPTheory.PrivateOnlineLearning.Adaptive.weight m s x *
                (DPTheory.PrivateOnlineLearning.signBit (x j t) * f x) =
            s *
              ∑ i,
                ∑ x,
                  DPTheory.PrivateOnlineLearning.Adaptive.weight m s x *
                    (DPTheory.PrivateOnlineLearning.Adaptive.score m s i (x j) * f x)
```

### `DPTheory.PrivateOnlineLearning.Adaptive.mark_nn` (`theorem`, L3170)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.mark_nn :
∀ {T : ℕ} (s : ℝ) (x : DPTheory.PrivateOnlineLearning.VectorTree.Col T),
  0 ≤ DPTheory.PrivateOnlineLearning.Adaptive.mark s x
```

### `DPTheory.PrivateOnlineLearning.Adaptive.sign_mean` (`theorem`, L3172)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.sign_mean :
∀ {T : ℕ} (s u : ℝ),
  DPTheory.PrivateOnlineLearning.iid s (fun x => ∑ t, DPTheory.PrivateOnlineLearning.signBit (x t))
      u =
    ↑T * (s * u)
```

### `DPTheory.PrivateOnlineLearning.Adaptive.hit_tail` (`theorem`, L3185)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.hit_tail :
∀ {T : ℕ} {s : ℝ},
  0 ≤ s →
    s ≤ 1 / 3 →
      0 < T →
        ∀ {u : ℝ},
          u ∈ Set.Icc (1 / 2) (3 / 4) →
            s / 4 ≤
              DPTheory.PrivateOnlineLearning.iid s (DPTheory.PrivateOnlineLearning.Adaptive.mark s)
                u
```

### `DPTheory.PrivateOnlineLearning.Adaptive.tail` (`theorem`, L3205)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.tail :
∀ {T : ℕ} (m : ℕ) {s : ℝ},
  0 ≤ s →
    s ≤ 1 / 3 → 0 < T → s / (32 * 4 ^ m) ≤ DPTheory.PrivateOnlineLearning.Adaptive.chance m T s
```

### `DPTheory.PrivateOnlineLearning.Adaptive.active_meas` (`theorem`, L3246)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.active_meas :
∀ {T d : ℕ} (t : Fin T) (j : Fin d), Measurable (DPTheory.PrivateOnlineLearning.Adaptive.active t j)
```

### `DPTheory.PrivateOnlineLearning.Adaptive.coord_meas` (`theorem`, L3255)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.coord_meas :
∀ {T d : ℕ} (j : Fin d), Measurable (DPTheory.PrivateOnlineLearning.Adaptive.coord j)
```

### `DPTheory.PrivateOnlineLearning.Adaptive.coord_bd` (`theorem`, L3258)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.coord_bd :
∀ {T d : ℕ} (j : Fin d) (a : Fin T → DPTheory.PrivateOnlineLearning.Simplex d),
  |DPTheory.PrivateOnlineLearning.Adaptive.coord j a| ≤ 2
```

### `DPTheory.PrivateOnlineLearning.Adaptive.coord_int` (`theorem`, L3263)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.coord_int :
∀ {T d : ℕ} (j : Fin d) (μ : DPTheory.PrivateOnlineLearning.Adaptive.Law T d)
  [MeasureTheory.IsProbabilityMeasure μ],
  MeasureTheory.Integrable (DPTheory.PrivateOnlineLearning.Adaptive.coord j) μ
```

### `DPTheory.PrivateOnlineLearning.Adaptive.pair_int` (`theorem`, L3268)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.pair_int :
∀ {T d : ℕ} (j k : Fin d) (μ : DPTheory.PrivateOnlineLearning.Adaptive.Law T d)
  [MeasureTheory.IsProbabilityMeasure μ],
  MeasureTheory.Integrable
    (fun a =>
      DPTheory.PrivateOnlineLearning.Adaptive.coord j a *
        DPTheory.PrivateOnlineLearning.Adaptive.coord k a)
    μ
```

### `DPTheory.PrivateOnlineLearning.Adaptive.row_meas` (`theorem`, L3278)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.row_meas :
∀ {T d : ℕ} (m : ℕ) (s : ℝ) (i : Fin T) (x : DPTheory.PrivateOnlineLearning.VectorTree.Data T d),
  Measurable (DPTheory.PrivateOnlineLearning.Adaptive.traceRow m s i x)
```

### `DPTheory.PrivateOnlineLearning.Adaptive.row_bound` (`theorem`, L3281)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.row_bound :
∀ {T d : ℕ} (m : ℕ) {s : ℝ},
  0 ≤ s →
    s ≤ 1 / 3 →
      ∀ (i : Fin T) (x : DPTheory.PrivateOnlineLearning.VectorTree.Data T d)
        (a : Fin T → DPTheory.PrivateOnlineLearning.Simplex d),
        |DPTheory.PrivateOnlineLearning.Adaptive.traceRow m s i x a| ≤
          DPTheory.PrivateOnlineLearning.Adaptive.scale m s * ↑T
```

### `DPTheory.PrivateOnlineLearning.Adaptive.row_mean` (`theorem`, L3292)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.row_mean :
∀ {T d : ℕ} (m : ℕ) (s : ℝ) (i : Fin T) (x : DPTheory.PrivateOnlineLearning.VectorTree.Data T d)
  (μ : DPTheory.PrivateOnlineLearning.Adaptive.Law T d) [MeasureTheory.IsProbabilityMeasure μ],
  ∫ (a : Fin T → DPTheory.PrivateOnlineLearning.Simplex d),
      DPTheory.PrivateOnlineLearning.Adaptive.traceRow m s i x a ∂μ =
    ∑ j,
      DPTheory.PrivateOnlineLearning.Adaptive.score m s i (x j) *
        ∫ (a : Fin T → DPTheory.PrivateOnlineLearning.Simplex d),
          DPTheory.PrivateOnlineLearning.Adaptive.coord j a ∂μ
```

### `DPTheory.PrivateOnlineLearning.Adaptive.row_sq` (`theorem`, L3298)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.row_sq :
∀ {T d : ℕ} (m : ℕ) (s : ℝ) (i : Fin T) (x : DPTheory.PrivateOnlineLearning.VectorTree.Data T d)
  (μ : DPTheory.PrivateOnlineLearning.Adaptive.Law T d) [MeasureTheory.IsProbabilityMeasure μ],
  ∫ (a : Fin T → DPTheory.PrivateOnlineLearning.Simplex d),
      DPTheory.PrivateOnlineLearning.Adaptive.traceRow m s i x a ^ 2 ∂μ =
    ∑ j,
      ∑ k,
        DPTheory.PrivateOnlineLearning.Adaptive.score m s i (x j) *
          (DPTheory.PrivateOnlineLearning.Adaptive.score m s i (x k) *
            ∫ (a : Fin T → DPTheory.PrivateOnlineLearning.Simplex d),
              DPTheory.PrivateOnlineLearning.Adaptive.coord j a *
                DPTheory.PrivateOnlineLearning.Adaptive.coord k a ∂μ)
```

### `DPTheory.PrivateOnlineLearning.Adaptive.omit_update` (`theorem`, L3318)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.omit_update :
∀ {T d : ℕ} (i : Fin T) (x : DPTheory.PrivateOnlineLearning.VectorTree.Data T d) (j : Fin d)
  (b : Bool),
  DPTheory.PrivateOnlineLearning.Adaptive.omitRow i
      (Function.update x j (Function.update (x j) i b)) =
    DPTheory.PrivateOnlineLearning.Adaptive.omitRow i x
```

### `DPTheory.PrivateOnlineLearning.Adaptive.weight_nn` (`theorem`, L3325)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.weight_nn :
∀ {T d : ℕ} (m : ℕ) {s : ℝ},
  0 ≤ s →
    s ≤ 1 / 3 →
      ∀ (x : DPTheory.PrivateOnlineLearning.VectorTree.Data T d),
        0 ≤ DPTheory.PrivateOnlineLearning.Adaptive.weight m s x
```

### `DPTheory.PrivateOnlineLearning.Adaptive.decoupled` (`theorem`, L3328)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.decoupled :
∀ {T d : ℕ} (m : ℕ) {s : ℝ},
  0 ≤ s →
    s ≤ 1 / 3 →
      ∀ (i : Fin T)
        (P :
          DPTheory.PrivateOnlineLearning.VectorTree.Data T d →
            DPTheory.PrivateOnlineLearning.Adaptive.Law T d)
        [∀ (x : DPTheory.PrivateOnlineLearning.VectorTree.Data T d),
            MeasureTheory.IsProbabilityMeasure (P x)],
        ∑ x,
              DPTheory.PrivateOnlineLearning.Adaptive.weight m s x *
                ∫ (a : Fin T → DPTheory.PrivateOnlineLearning.Simplex d),
                  DPTheory.PrivateOnlineLearning.Adaptive.traceRow m s i x
                    a ∂P (DPTheory.PrivateOnlineLearning.Adaptive.omitRow i x) =
            0 ∧
          ∑ x,
              DPTheory.PrivateOnlineLearning.Adaptive.weight m s x *
                ∫ (a : Fin T → DPTheory.PrivateOnlineLearning.Simplex d),
                  DPTheory.PrivateOnlineLearning.Adaptive.traceRow m s i x a ^
                    2 ∂P (DPTheory.PrivateOnlineLearning.Adaptive.omitRow i x) ≤
            DPTheory.PrivateOnlineLearning.Adaptive.scale m s ^ 2 * (2 * ↑T)
```

### `DPTheory.PrivateOnlineLearning.Adaptive.weightedRoot` (`theorem`, L3376)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.weightedRoot :
∀ {T d : ℕ} (m : ℕ) {s : ℝ},
  0 ≤ s →
    s ≤ 1 / 3 →
      ∀ (f : DPTheory.PrivateOnlineLearning.VectorTree.Data T d → ℝ),
        ∑ x, DPTheory.PrivateOnlineLearning.Adaptive.weight m s x * f x ≤
            DPTheory.PrivateOnlineLearning.Adaptive.scale m s ^ 2 * (2 * ↑T) →
          (∀ (x : DPTheory.PrivateOnlineLearning.VectorTree.Data T d), 0 ≤ f x) →
            ∑ x, DPTheory.PrivateOnlineLearning.Adaptive.weight m s x * √(f x) ≤
              DPTheory.PrivateOnlineLearning.Adaptive.scale m s * √(2 * ↑T)
```

### `DPTheory.PrivateOnlineLearning.Adaptive.attackLegal` (`theorem`, L3406)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.attackLegal :
∀ {T d : ℕ} (x : DPTheory.PrivateOnlineLearning.VectorTree.Data T d),
  DPTheory.PrivateOnlineLearning.Adaptive.legal (DPTheory.PrivateOnlineLearning.Adaptive.attack x)
```

### `DPTheory.PrivateOnlineLearning.Adaptive.attackAdjacent` (`theorem`, L3409)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.attackAdjacent :
∀ {T d : ℕ} (x : DPTheory.PrivateOnlineLearning.VectorTree.Data T d) (i : Fin T),
  DPTheory.PrivateOnlineLearning.Adaptive.adjacent
    (DPTheory.PrivateOnlineLearning.Adaptive.attack x)
    (DPTheory.PrivateOnlineLearning.Adaptive.attack
      (DPTheory.PrivateOnlineLearning.Adaptive.omitRow i x))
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

### `DPTheory.PrivateOnlineLearning.Adaptive.active_int` (`theorem`, L3443)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.active_int :
∀ {T d : ℕ} (t : Fin T) (j : Fin d) (μ : DPTheory.PrivateOnlineLearning.Adaptive.Law T d)
  [MeasureTheory.IsProbabilityMeasure μ],
  MeasureTheory.Integrable (DPTheory.PrivateOnlineLearning.Adaptive.active t j) μ
```

### `DPTheory.PrivateOnlineLearning.Adaptive.blindPlay` (`theorem`, L3457)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.blindPlay :
∀ {T d : ℕ} {P : DPTheory.PrivateOnlineLearning.Adaptive.Player T d},
  DPTheory.PrivateOnlineLearning.Causal P →
    ∀ (t : Fin T) (j : Fin d) (x : DPTheory.PrivateOnlineLearning.VectorTree.Data T d) (b : Bool),
      DPTheory.PrivateOnlineLearning.Adaptive.playMean P t j
          (Function.update x j (Function.update (x j) t b)) =
        DPTheory.PrivateOnlineLearning.Adaptive.playMean P t j x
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

### `DPTheory.PrivateOnlineLearning.Adaptive.varianceBound` (`theorem`, L3526)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.varianceBound :
∀ {T d : ℕ} (m : ℕ) (s : ℝ),
  ∑ x,
      DPTheory.PrivateOnlineLearning.Adaptive.weight m s x *
        (DPTheory.PrivateOnlineLearning.Adaptive.countGood s x -
            ↑d * DPTheory.PrivateOnlineLearning.Adaptive.chance m T s) ^
          2 ≤
    ↑d * DPTheory.PrivateOnlineLearning.Adaptive.chance m T s
```

### `DPTheory.PrivateOnlineLearning.Adaptive.net_meas` (`theorem`, L3577)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.net_meas :
∀ {T d : ℕ} (x : DPTheory.PrivateOnlineLearning.VectorTree.Data T d) (t : Fin T) (j : Fin d),
  Measurable
    (DPTheory.PrivateOnlineLearning.Adaptive.net (DPTheory.PrivateOnlineLearning.Adaptive.attack x)
      t j)
```

### `DPTheory.PrivateOnlineLearning.Adaptive.champ_int` (`theorem`, L3593)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.champ_int :
∀ {T d : ℕ} [inst : NeZero d] (x : DPTheory.PrivateOnlineLearning.VectorTree.Data T d)
  (μ : DPTheory.PrivateOnlineLearning.Adaptive.Law T d) [MeasureTheory.IsProbabilityMeasure μ],
  MeasureTheory.Integrable
    (DPTheory.PrivateOnlineLearning.Adaptive.champion
      (DPTheory.PrivateOnlineLearning.Adaptive.attack x))
    μ
```

### `DPTheory.PrivateOnlineLearning.Adaptive.earned_int` (`theorem`, L3608)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.earned_int :
∀ {T d : ℕ} (x : DPTheory.PrivateOnlineLearning.VectorTree.Data T d)
  (μ : DPTheory.PrivateOnlineLearning.Adaptive.Law T d) [MeasureTheory.IsProbabilityMeasure μ],
  MeasureTheory.Integrable
    (DPTheory.PrivateOnlineLearning.Adaptive.earned
      (DPTheory.PrivateOnlineLearning.Adaptive.attack x))
    μ
```

### `DPTheory.PrivateOnlineLearning.Adaptive.advantage_le` (`theorem`, L3621)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.advantage_le :
∀ {T d : ℕ} {P : DPTheory.PrivateOnlineLearning.Adaptive.Player T d}
  (x : DPTheory.PrivateOnlineLearning.VectorTree.Data T d)
  [MeasureTheory.IsProbabilityMeasure (P (DPTheory.PrivateOnlineLearning.Adaptive.attack x))],
  ∫ (a : Fin T → DPTheory.PrivateOnlineLearning.Simplex d),
      DPTheory.PrivateOnlineLearning.Adaptive.earned
        (DPTheory.PrivateOnlineLearning.Adaptive.attack x)
        a ∂P (DPTheory.PrivateOnlineLearning.Adaptive.attack x) ≤
    DPTheory.PrivateOnlineLearning.Adaptive.advantage P x
```

### `DPTheory.PrivateOnlineLearning.Adaptive.champ_lower` (`theorem`, L3644)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.champ_lower :
∀ {T d : ℕ} (m : ℕ) {s : ℝ} [inst : NeZero d],
  0 ≤ s →
    s ≤ 1 / 3 →
      0 < T →
        2 * ↑T ≤ ↑d * DPTheory.PrivateOnlineLearning.Adaptive.chance m T s →
          ∀ (x : DPTheory.PrivateOnlineLearning.VectorTree.Data T d)
            (a : DPTheory.PrivateOnlineLearning.Adaptive.Plays T d),
            ↑T * s / 4 - 2 * DPTheory.PrivateOnlineLearning.Adaptive.penalty m s x ≤
              DPTheory.PrivateOnlineLearning.Adaptive.champion
                (DPTheory.PrivateOnlineLearning.Adaptive.attack x) a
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

### `DPTheory.PrivateOnlineLearning.Adaptive.budget_ok` (`theorem`, L3709)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.budget_ok :
∀ {T : ℕ} (m : ℕ) {s ε δ : ℝ},
  0 ≤ s →
    0 ≤ ε →
      0 < T →
        δ ≤ ε / (4 * √↑T) →
          s * (24 * ε * √↑T) ≤ ↑m + 1 →
            2 * ε * (DPTheory.PrivateOnlineLearning.Adaptive.scale m s * √(2 * ↑T)) +
                2 * δ * (DPTheory.PrivateOnlineLearning.Adaptive.scale m s * ↑T) ≤
              1 / 8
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

### `DPTheory.PrivateOnlineLearning.Adaptive.tableSize` (`theorem`, L3745)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.tableSize :
∀ {T d : ℕ},
  64 ≤ T → (64 * T) ^ 2 ≤ d → ∃ k, 1536 * ↑T * √↑T * 4 ^ k ≤ ↑d ∧ Real.log ↑d ≤ 24 * (↑k + 1)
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

### `DPTheory.PrivateOnlineLearning.Adaptive.openingRegret` (`theorem`, L3827)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.openingRegret :
∀ {T d : ℕ} [inst : NeZero d] [inst_1 : NeZero T] (j k : Fin d),
  k ≠ j →
    ∀ (b : Bool) (a : DPTheory.PrivateOnlineLearning.Adaptive.Plays T d),
      (DPTheory.PrivateOnlineLearning.Adaptive.champion
              (DPTheory.PrivateOnlineLearning.Adaptive.opening j b) a -
            DPTheory.PrivateOnlineLearning.Adaptive.earned
              (DPTheory.PrivateOnlineLearning.Adaptive.opening j b) a) /
          2 =
        if b = true then ↑(a 0) j else 1 - ↑(a 0) j
```

### `DPTheory.PrivateOnlineLearning.Adaptive.firstIntegrable` (`theorem`, L3858)

```lean
theorem DPTheory.PrivateOnlineLearning.Adaptive.firstIntegrable :
∀ {T d : ℕ} (t : Fin T) (j : Fin d) (μ : DPTheory.PrivateOnlineLearning.Adaptive.Law T d)
  [MeasureTheory.IsProbabilityMeasure μ], MeasureTheory.Integrable (fun a => ↑(a t) j) μ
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

### `DPTheory.PrivateOnlineLearning.DyadicAttack.mass_lower` (`theorem`, L3910)

```lean
theorem DPTheory.PrivateOnlineLearning.DyadicAttack.mass_lower :
∀ {a b : ℝ},
  0 ≤ a →
    a ≤ b →
      b ≤ 2 → (b - a) / 32 ≤ DPTheory.PrivateOnlineLearning.DyadicAttack.std.real (Set.Ioc a b)
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.paired` (`theorem`, L3932)

```lean
theorem DPTheory.PrivateOnlineLearning.DyadicAttack.paired :
∀ {f : ℝ → ℝ},
  MeasureTheory.Integrable f DPTheory.PrivateOnlineLearning.DyadicAttack.std →
    ∫ (x : ℝ), f x + f (-x) ∂DPTheory.PrivateOnlineLearning.DyadicAttack.std =
      2 * ∫ (x : ℝ), f x ∂DPTheory.PrivateOnlineLearning.DyadicAttack.std
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.window` (`theorem`, L3943)

```lean
theorem DPTheory.PrivateOnlineLearning.DyadicAttack.window :
∀ {f : ℝ → ℝ},
  MeasureTheory.Integrable f DPTheory.PrivateOnlineLearning.DyadicAttack.std →
    ∀ {a b c : ℝ},
      0 ≤ a →
        a ≤ b →
          b ≤ 2 →
            0 ≤ c →
              (∀ (x : ℝ), 0 ≤ f x + f (-x)) →
                (∀ x ∈ Set.Ioc a b, c ≤ f x + f (-x)) →
                  (b - a) / 64 * c ≤ ∫ (x : ℝ), f x ∂DPTheory.PrivateOnlineLearning.DyadicAttack.std
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.observed` (`theorem`, L3963)

```lean
theorem DPTheory.PrivateOnlineLearning.DyadicAttack.observed :
∀ {r : ℝ},
  0 < r →
    ∀ (y : ℝ),
      DPTheory.PrivateOnlineLearning.DyadicAttack.direction y =
        if DPTheory.PrivateOnlineLearning.clip r y < 0 then -1 else 1
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.dir_pair` (`theorem`, L3973)

```lean
theorem DPTheory.PrivateOnlineLearning.DyadicAttack.dir_pair :
∀ (s w : ℝ),
  0 ≤
    DPTheory.PrivateOnlineLearning.DyadicAttack.direction s *
        DPTheory.PrivateOnlineLearning.DyadicAttack.direction (s + w) +
      DPTheory.PrivateOnlineLearning.DyadicAttack.direction s *
        DPTheory.PrivateOnlineLearning.DyadicAttack.direction (s - w)
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.clip_pair` (`theorem`, L3978)

```lean
theorem DPTheory.PrivateOnlineLearning.DyadicAttack.clip_pair :
∀ {r : ℝ},
  0 < r →
    ∀ (s w : ℝ),
      0 ≤
        DPTheory.PrivateOnlineLearning.DyadicAttack.direction s *
            DPTheory.PrivateOnlineLearning.clip r (s + w) +
          DPTheory.PrivateOnlineLearning.DyadicAttack.direction s *
            DPTheory.PrivateOnlineLearning.clip r (s - w)
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.aligned` (`theorem`, L3995)

```lean
theorem DPTheory.PrivateOnlineLearning.DyadicAttack.aligned :
∀ {r σ s w : ℝ},
  0 < r →
    0 < σ →
      σ ≤ |s| →
        |w| ≤ σ / 2 →
          DPTheory.PrivateOnlineLearning.DyadicAttack.direction s *
                DPTheory.PrivateOnlineLearning.DyadicAttack.direction (s + w) =
              1 ∧
            min 1 (σ / (2 * r)) ≤
              DPTheory.PrivateOnlineLearning.DyadicAttack.direction s *
                DPTheory.PrivateOnlineLearning.clip r (s + w)
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.unitInt` (`theorem`, L4014)

```lean
theorem DPTheory.PrivateOnlineLearning.DyadicAttack.unitInt :
∀ {f : ℝ → ℝ},
  Measurable f →
    (∀ (x : ℝ), |f x| ≤ 1) →
      MeasureTheory.Integrable f DPTheory.PrivateOnlineLearning.DyadicAttack.std
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.dir_meas` (`theorem`, L4019)

```lean
theorem DPTheory.PrivateOnlineLearning.DyadicAttack.dir_meas :
Measurable DPTheory.PrivateOnlineLearning.DyadicAttack.direction
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.dir_abs` (`theorem`, L4022)

```lean
theorem DPTheory.PrivateOnlineLearning.DyadicAttack.dir_abs :
∀ (x : ℝ), |DPTheory.PrivateOnlineLearning.DyadicAttack.direction x| = 1
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.clip_abs` (`theorem`, L4024)

```lean
theorem DPTheory.PrivateOnlineLearning.DyadicAttack.clip_abs :
∀ (r x : ℝ), |DPTheory.PrivateOnlineLearning.clip r x| ≤ 1
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.mean_lower` (`theorem`, L4026)

```lean
theorem DPTheory.PrivateOnlineLearning.DyadicAttack.mean_lower :
∀ {σ s v D c : ℝ},
  1 ≤ D →
    |v| ≤ D * σ →
      0 ≤ c →
        ∀ {f : ℝ → ℝ},
          Measurable f →
            (∀ (x : ℝ), |f x| ≤ 1) →
              (∀ (w : ℝ),
                  0 ≤
                    DPTheory.PrivateOnlineLearning.DyadicAttack.direction s * f (s + w) +
                      DPTheory.PrivateOnlineLearning.DyadicAttack.direction s * f (s - w)) →
                (∀ (w : ℝ),
                    |w| ≤ σ / 2 →
                      c ≤ DPTheory.PrivateOnlineLearning.DyadicAttack.direction s * f (s + w)) →
                  1 / (64 * D) * c ≤
                    DPTheory.PrivateOnlineLearning.DyadicAttack.direction s *
                      DPTheory.PrivateOnlineLearning.DyadicAttack.responseMean f v s
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.mean_nn` (`theorem`, L4052)

```lean
theorem DPTheory.PrivateOnlineLearning.DyadicAttack.mean_nn :
∀ {s v : ℝ} {f : ℝ → ℝ},
  Measurable f →
    (∀ (x : ℝ), |f x| ≤ 1) →
      (∀ (w : ℝ),
          0 ≤
            DPTheory.PrivateOnlineLearning.DyadicAttack.direction s * f (s + w) +
              DPTheory.PrivateOnlineLearning.DyadicAttack.direction s * f (s - w)) →
        0 ≤
          DPTheory.PrivateOnlineLearning.DyadicAttack.direction s *
            DPTheory.PrivateOnlineLearning.DyadicAttack.responseMean f v s
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.mean_meas` (`theorem`, L4065)

```lean
theorem DPTheory.PrivateOnlineLearning.DyadicAttack.mean_meas :
∀ {f : ℝ → ℝ},
  Measurable f →
    ∀ (v : ℝ), Measurable (DPTheory.PrivateOnlineLearning.DyadicAttack.responseMean f v)
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.mean_abs` (`theorem`, L4068)

```lean
theorem DPTheory.PrivateOnlineLearning.DyadicAttack.mean_abs :
∀ {f : ℝ → ℝ},
  (∀ (x : ℝ), |f x| ≤ 1) →
    ∀ (v s : ℝ), |DPTheory.PrivateOnlineLearning.DyadicAttack.responseMean f v s| ≤ 1
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.clip_meas` (`theorem`, L4077)

```lean
theorem DPTheory.PrivateOnlineLearning.DyadicAttack.clip_meas :
∀ (r : ℝ), Measurable (DPTheory.PrivateOnlineLearning.clip r)
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.payoff_meas` (`theorem`, L4079)

```lean
theorem DPTheory.PrivateOnlineLearning.DyadicAttack.payoff_meas :
∀ (r v w : ℝ), Measurable (DPTheory.PrivateOnlineLearning.DyadicAttack.payoff r v w)
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.payoff_abs` (`theorem`, L4082)

```lean
theorem DPTheory.PrivateOnlineLearning.DyadicAttack.payoff_abs :
∀ (r v w s : ℝ), |DPTheory.PrivateOnlineLearning.DyadicAttack.payoff r v w s| ≤ 1
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.payoff_eq` (`theorem`, L4087)

```lean
theorem DPTheory.PrivateOnlineLearning.DyadicAttack.payoff_eq :
∀ (r v w s : ℝ),
  DPTheory.PrivateOnlineLearning.DyadicAttack.payoff r v w s =
    DPTheory.PrivateOnlineLearning.DyadicAttack.direction s *
        DPTheory.PrivateOnlineLearning.DyadicAttack.responseMean
          DPTheory.PrivateOnlineLearning.DyadicAttack.direction v s *
      (DPTheory.PrivateOnlineLearning.DyadicAttack.direction s *
        DPTheory.PrivateOnlineLearning.DyadicAttack.responseMean
          (DPTheory.PrivateOnlineLearning.clip r) w s)
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.payoff_nn` (`theorem`, L4094)

```lean
theorem DPTheory.PrivateOnlineLearning.DyadicAttack.payoff_nn :
∀ {r : ℝ}, 0 < r → ∀ (v w s : ℝ), 0 ≤ DPTheory.PrivateOnlineLearning.DyadicAttack.payoff r v w s
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.payoff_lower` (`theorem`, L4099)

```lean
theorem DPTheory.PrivateOnlineLearning.DyadicAttack.payoff_lower :
∀ {r σ D v w s : ℝ},
  0 < r →
    0 < σ →
      1 ≤ D →
        |v| ≤ D * σ →
          |w| ≤ D * σ →
            σ ≤ |s| →
              (1 / (64 * D)) ^ 2 * min 1 (σ / (2 * r)) ≤
                DPTheory.PrivateOnlineLearning.DyadicAttack.payoff r v w s
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.block_lower` (`theorem`, L4115)

```lean
theorem DPTheory.PrivateOnlineLearning.DyadicAttack.block_lower :
∀ {r σ D v w : ℝ},
  0 < r →
    0 < σ →
      1 ≤ D →
        |v| ≤ D * σ →
          |w| ≤ D * σ →
            ∀ (y : ℝ),
              1 / 64 * ((1 / (64 * D)) ^ 2 * min 1 (σ / (2 * r))) ≤
                DPTheory.PrivateOnlineLearning.DyadicAttack.block r σ v w y
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.drift_meas` (`theorem`, L4143)

```lean
theorem DPTheory.PrivateOnlineLearning.DyadicAttack.drift_meas :
∀ {L : ℕ} (σ : ℝ) (i : ℕ), Measurable (DPTheory.PrivateOnlineLearning.DyadicAttack.drift σ i)
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.factor_ge` (`theorem`, L4156)

```lean
theorem DPTheory.PrivateOnlineLearning.DyadicAttack.factor_ge :
∀ (pad : Bool) (L : ℕ), 1 ≤ DPTheory.PrivateOnlineLearning.DyadicAttack.depthFactor pad L
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.widths` (`theorem`, L4161)

```lean
theorem DPTheory.PrivateOnlineLearning.DyadicAttack.widths :
∀ (pad : Bool) (L i : ℕ) {σ : ℝ},
  0 < σ →
    |DPTheory.PrivateOnlineLearning.DyadicAttack.residual pad L i σ| ≤
        DPTheory.PrivateOnlineLearning.DyadicAttack.depthFactor pad L * σ ∧
      |DPTheory.PrivateOnlineLearning.DyadicAttack.lastNoise pad L i σ| ≤
        DPTheory.PrivateOnlineLearning.DyadicAttack.depthFactor pad L * σ
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.advance_meas` (`theorem`, L4174)

```lean
theorem DPTheory.PrivateOnlineLearning.DyadicAttack.advance_meas :
∀ {L : ℕ} (pad : Bool) (σ : ℝ) (i : ℕ),
  Measurable (DPTheory.PrivateOnlineLearning.DyadicAttack.advance pad σ i)
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.statesProb` (`theorem`, L4187)

```lean
theorem DPTheory.PrivateOnlineLearning.DyadicAttack.statesProb :
∀ (pad : Bool) (L : ℕ) (σ : ℝ) (i : ℕ),
  MeasureTheory.IsProbabilityMeasure (DPTheory.PrivateOnlineLearning.DyadicAttack.states pad L σ i)
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.block_actions` (`theorem`, L4204)

```lean
theorem DPTheory.PrivateOnlineLearning.DyadicAttack.block_actions :
∀ {r : ℝ},
  0 < r →
    ∀ (σ v w y : ℝ),
      DPTheory.PrivateOnlineLearning.DyadicAttack.block r σ v w y =
        ∫ (z : ℝ),
          ∫ (a : ℝ),
            ∫ (b : ℝ),
              (if DPTheory.PrivateOnlineLearning.clip r (y + σ * z + v * a) < 0 then -1 else 1) *
                DPTheory.PrivateOnlineLearning.clip r
                  (y + σ * z +
                    w *
                      b) ∂DPTheory.PrivateOnlineLearning.DyadicAttack.std ∂DPTheory.PrivateOnlineLearning.DyadicAttack.std ∂DPTheory.PrivateOnlineLearning.DyadicAttack.std
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.persistence` (`theorem`, L4211)

```lean
theorem DPTheory.PrivateOnlineLearning.DyadicAttack.persistence :
∀ (pad : Bool) (T L : ℕ) {r σ : ℝ},
  0 < r →
    0 < σ →
      ↑(T / 4) *
          (1 / 64 *
            ((1 / (64 * DPTheory.PrivateOnlineLearning.DyadicAttack.depthFactor pad L)) ^ 2 *
              min 1 (σ / (2 * r)))) ≤
        DPTheory.PrivateOnlineLearning.DyadicAttack.dyadicLoss pad T L r σ
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.early` (`theorem`, L4238)

```lean
theorem DPTheory.PrivateOnlineLearning.DyadicAttack.early :
∀ {r t : ℝ},
  0 < r →
    t ≤ r / 2 →
      ∀ (v : ℝ),
        1 / 4 ≤
          ∫ (z : ℝ),
            1 +
              DPTheory.PrivateOnlineLearning.clip r
                (t + v * z) ∂DPTheory.PrivateOnlineLearning.DyadicAttack.std
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.constant_lower` (`theorem`, L4260)

```lean
theorem DPTheory.PrivateOnlineLearning.DyadicAttack.constant_lower :
∀ (pad : Bool) (T L : ℕ) {r : ℝ},
  0 < r →
    ∀ (σ : ℝ), min (↑T) r / 8 ≤ DPTheory.PrivateOnlineLearning.DyadicAttack.constantLoss pad T L r σ
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.allRates` (`theorem`, L4279)

```lean
theorem DPTheory.PrivateOnlineLearning.DyadicAttack.allRates :
∀ {T : ℕ} (pad : Bool) (L : ℕ) {r σ : ℝ},
  0 < r →
    0 < σ →
      16 ≤ T →
        T ≤ 2 ^ (L + 2) →
          have D := DPTheory.PrivateOnlineLearning.DyadicAttack.depthFactor pad L;
          min (↑T / D ^ 2) (√(↑T * σ) / D) / 4194304 ≤
            max (DPTheory.PrivateOnlineLearning.DyadicAttack.constantLoss pad T L r σ)
              (DPTheory.PrivateOnlineLearning.DyadicAttack.dyadicLoss pad T L r σ)
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.coarse_injective` (`theorem`, L4319)

```lean
theorem DPTheory.PrivateOnlineLearning.DyadicAttack.coarse_injective :
∀ {L : ℕ}, Function.Injective DPTheory.PrivateOnlineLearning.DyadicAttack.coarse
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.coarsePrefix` (`theorem`, L4327)

```lean
theorem DPTheory.PrivateOnlineLearning.DyadicAttack.coarsePrefix :
∀ {L : ℕ} (m r : ℕ),
  r < 4 →
    m < 2 ^ L →
      ∀ (k : ℕ) (hk : k ≤ L),
        DPTheory.PrivateOnlineLearning.dyadicPrefixNodesAux (L + 2) k ⋯ (4 * m + r) =
          Finset.image DPTheory.PrivateOnlineLearning.DyadicAttack.coarse
            (DPTheory.PrivateOnlineLearning.dyadicPrefixNodesAux L k hk m)
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.sharedNode` (`theorem`, L4345)

```lean
theorem DPTheory.PrivateOnlineLearning.DyadicAttack.sharedNode :
∀ {L : ℕ} (m : ℕ) (hm : m < 2 ^ L),
  have a := ⟨⟨L + 1, ⋯⟩, ⟨2 * m, ⋯⟩⟩;
  have b := ⟨⟨L + 2, ⋯⟩, ⟨4 * m + 2, ⋯⟩⟩;
  have S :=
    Finset.image DPTheory.PrivateOnlineLearning.DyadicAttack.coarse
      (DPTheory.PrivateOnlineLearning.dyadicPrefixNodes L m);
  DPTheory.PrivateOnlineLearning.dyadicPrefixNodes (L + 2) (4 * m + 2) = insert a S ∧
    DPTheory.PrivateOnlineLearning.dyadicPrefixNodes (L + 2) (4 * m + 3) = insert b (insert a S) ∧
      (insert a S).card = (DPTheory.PrivateOnlineLearning.dyadicPrefixNodes L m).card + 1 ∧
        (insert b (insert a S)).card =
          (DPTheory.PrivateOnlineLearning.dyadicPrefixNodes L m).card + 2
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.paddingCounts` (`theorem`, L4405)

```lean
theorem DPTheory.PrivateOnlineLearning.DyadicAttack.paddingCounts :
∀ {L : ℕ},
  ∀ m < 2 ^ L,
    L + 3 - (DPTheory.PrivateOnlineLearning.dyadicPrefixNodes (L + 2) (4 * m + 2)).card =
        L + 2 - (DPTheory.PrivateOnlineLearning.dyadicPrefixNodes L m).card ∧
      1 + (L + 3 - (DPTheory.PrivateOnlineLearning.dyadicPrefixNodes (L + 2) (4 * m + 3)).card) =
        L + 2 - (DPTheory.PrivateOnlineLearning.dyadicPrefixNodes L m).card
```

### `DPTheory.PrivateOnlineLearning.DyadicAttack.transition` (`theorem`, L4415)

```lean
theorem DPTheory.PrivateOnlineLearning.DyadicAttack.transition :
∀ {L : ℕ} (pad : Bool) {r : ℝ},
  0 < r →
    ∀ (σ : ℝ) (i : ℕ) (q : DPTheory.PrivateOnlineLearning.DyadicAttack.State L),
      DPTheory.PrivateOnlineLearning.DyadicAttack.block r σ
          (DPTheory.PrivateOnlineLearning.DyadicAttack.residual pad L i σ)
          (DPTheory.PrivateOnlineLearning.DyadicAttack.lastNoise pad L i σ)
          (DPTheory.PrivateOnlineLearning.DyadicAttack.drift σ i q) =
        ∫ (z : ℝ),
          ∫ (a : ℝ),
            ∫ (b : ℝ),
              ((DPTheory.PrivateOnlineLearning.DyadicAttack.advance pad σ i (q, z, a)).2 - q.2) *
                DPTheory.PrivateOnlineLearning.clip r
                  (DPTheory.PrivateOnlineLearning.DyadicAttack.drift σ i q + σ * z +
                    DPTheory.PrivateOnlineLearning.DyadicAttack.lastNoise pad L i σ *
                      b) ∂DPTheory.PrivateOnlineLearning.DyadicAttack.std ∂DPTheory.PrivateOnlineLearning.DyadicAttack.std ∂DPTheory.PrivateOnlineLearning.DyadicAttack.std
```

### `DPTheory.PrivateOnlineLearning.responsePrivate` (`theorem`, L4519)

```lean
theorem DPTheory.PrivateOnlineLearning.responsePrivate :
∀ {X Y : Type} [inst : MeasurableSpace Y] {ε : ℝ},
  0 ≤ ε →
    ∀ (read : X → Bool) (out : Bool → Y) (adj : X → X → Prop),
      DPTheory.ProbPureDP (DPTheory.PrivateOnlineLearning.response ε read out) adj ε
```

### `DPTheory.PrivateOnlineLearning.responseDifferent` (`theorem`, L4527)

```lean
theorem DPTheory.PrivateOnlineLearning.responseDifferent :
∀ {X Y : Type} [inst : MeasurableSpace Y] {ε : ℝ},
  0 < ε →
    ∀ {read : X → Bool} {out : Bool → Y} {x y : X},
      read x = true →
        read y = false →
          ∀ (decodeBit : Y → Bool),
            Measurable decodeBit →
              Function.LeftInverse decodeBit out →
                DPTheory.PrivateOnlineLearning.response ε read out x ≠
                  DPTheory.PrivateOnlineLearning.response ε read out y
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

## 5. Index of Remaining Public Declarations (0)

_None._
