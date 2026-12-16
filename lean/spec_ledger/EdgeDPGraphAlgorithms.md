# Kernel SpecAudit Ledger: `EdgeDPGraphAlgorithms.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/EdgeDPGraphAlgorithms.lean` |
| Module | `DPTheory.Papers.EdgeDPGraphAlgorithms` |
| SHA-256 | `05afd86fac55bf53f4fc38107d6670b15c69d87291d4fb102c5a977e2b314c5c` |
| Line Count | 3,081 |
| Total Local Kernel Declarations | 480 |
| User-Visible Declarations | 252 (252 public, 0 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 0 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 38 / 38 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 10 |
| Negative-Control / Anti-Gaming Theorems | 5 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (71)

### `DPTheory.EdgeGraph.Edge` (`abbrev`, L91)

```lean
abbrev DPTheory.EdgeGraph.Edge :
ℕ → Type
:=
fun n => { e // e.1 < e.2 }
```

### `DPTheory.EdgeGraph.Graph` (`abbrev`, L92)

```lean
abbrev DPTheory.EdgeGraph.Graph :
ℕ → Type
:=
fun n => Finset (DPTheory.EdgeGraph.Edge n)
```

### `DPTheory.EdgeGraph.Vertices` (`abbrev`, L93)

```lean
abbrev DPTheory.EdgeGraph.Vertices :
ℕ → Type
:=
fun n => Finset (Fin n)
```

### `DPTheory.EdgeGraph.EdgeAdj` (`def`, L95)

```lean
def DPTheory.EdgeGraph.EdgeAdj :
{n : ℕ} → DPTheory.EdgeGraph.Graph n → DPTheory.EdgeGraph.Graph n → Prop
:=
fun {n} G H => G = H ∨ (∃ e, H = insert e G) ∨ ∃ e, G = insert e H
```

### `DPTheory.EdgeGraph.inside` (`def`, L109)

```lean
def DPTheory.EdgeGraph.inside :
{n : ℕ} →
  DPTheory.EdgeGraph.Graph n → DPTheory.EdgeGraph.Vertices n → Finset (DPTheory.EdgeGraph.Edge n)
:=
fun {n} G S => {e ∈ G | (↑e).1 ∈ S ∧ (↑e).2 ∈ S}
```

### `DPTheory.EdgeGraph.density` (`def`, L112)

```lean
def DPTheory.EdgeGraph.density :
{n : ℕ} → DPTheory.EdgeGraph.Graph n → DPTheory.EdgeGraph.Vertices n → ℝ
:=
fun {n} G S => ↑(DPTheory.EdgeGraph.inside G S).card / ↑(Finset.card S)
```

### `DPTheory.EdgeGraph.degree` (`def`, L134)

```lean
def DPTheory.EdgeGraph.degree :
{n : ℕ} → DPTheory.EdgeGraph.Graph n → Fin n → ℤ
:=
fun {n} G v => ↑{e ∈ G | (↑e).1 = v ∨ (↑e).2 = v}.card
```

### `DPTheory.EdgeGraph.IsMatching` (`def`, L137)

```lean
def DPTheory.EdgeGraph.IsMatching :
{n : ℕ} → DPTheory.EdgeGraph.Graph n → Prop
:=
fun {n} G => ∀ (v : Fin n), DPTheory.EdgeGraph.degree G v ≤ 1
```

### `DPTheory.EdgeGraph.nu` (`def`, L139)

```lean
def DPTheory.EdgeGraph.nu :
{n : ℕ} → DPTheory.EdgeGraph.Graph n → ℕ
:=
fun {n} G =>
  (Finset.powerset G).sup fun H =>
    if ∀ (v : Fin n), DPTheory.EdgeGraph.degree H v ≤ 1 then H.card else 0
```

### `DPTheory.EdgeGraph.matchingRelease` (`def`, L191)

```lean
def DPTheory.EdgeGraph.matchingRelease :
{n : ℕ} → (ε : ℝ) → 0 < ε → DPTheory.EdgeGraph.Graph n → MeasureTheory.Measure ℤ
:=
fun {n} ε hε G =>
  (DPTheory.discLapMech (fun H => ↑(DPTheory.EdgeGraph.nu H)) 1
      DPTheory.EdgeGraph.matchingRelease._proof_1 ε hε G).toMeasure
```

### `DPTheory.EdgeGraph.Layer` (`abbrev`, L213)

```lean
abbrev DPTheory.EdgeGraph.Layer :
{n : ℕ} → Fin n → Type
:=
fun {n} i => ↥(Finset.powersetCard (↑i + 1) Finset.univ)
```

### `DPTheory.EdgeGraph.edgesAt` (`def`, L222)

```lean
def DPTheory.EdgeGraph.edgesAt :
{n : ℕ} → (i : Fin n) → DPTheory.EdgeGraph.Graph n → DPTheory.EdgeGraph.Layer i → ℝ
:=
fun {n} i G S => ↑(DPTheory.EdgeGraph.inside G ↑S).card
```

### `DPTheory.EdgeGraph.best` (`def`, L223)

```lean
def DPTheory.EdgeGraph.best :
{n : ℕ} → DPTheory.EdgeGraph.Graph n → Fin n → ℝ
:=
fun {n} G i => DPTheory.optScore (fun H S => DPTheory.EdgeGraph.density H ↑S) G
```

### `DPTheory.EdgeGraph.chooseLayer` (`def`, L258)

```lean
def DPTheory.EdgeGraph.chooseLayer :
{n : ℕ} → [NeZero n] → ℝ → DPTheory.EdgeGraph.Graph n → PMF (Fin n)
:=
fun {n} [NeZero n] ε G => DPTheory.expMechPMF DPTheory.EdgeGraph.best (1 / 2) (ε / 2) G
```

### `DPTheory.EdgeGraph.within` (`def`, L259)

```lean
def DPTheory.EdgeGraph.within :
{n : ℕ} → ℝ → DPTheory.EdgeGraph.Graph n → Fin n → PMF (Finset (Fin n))
:=
fun {n} ε G i =>
  PMF.map Subtype.val (DPTheory.expMechPMF (DPTheory.EdgeGraph.edgesAt i) 1 (ε / 2) G)
```

### `DPTheory.EdgeGraph.denseRelease` (`def`, L261)

```lean
def DPTheory.EdgeGraph.denseRelease :
{n : ℕ} → [NeZero n] → ℝ → DPTheory.EdgeGraph.Graph n → MeasureTheory.Measure (Finset (Fin n))
:=
fun {n} [NeZero n] ε G =>
  ((DPTheory.EdgeGraph.chooseLayer ε G).bind (DPTheory.EdgeGraph.within ε G)).toMeasure
```

### `DPTheory.EdgeGraph.marginal` (`def`, L356)

```lean
def DPTheory.EdgeGraph.marginal :
{n : ℕ} → (ε : ℝ) → 0 < ε → Fin n → DPTheory.EdgeGraph.Graph n → MeasureTheory.Measure ℤ
:=
fun {n} ε hε v G =>
  (DPTheory.discLapMech (fun H => DPTheory.EdgeGraph.degree H v) 1 Nat.zero_lt_one (ε / 2) ⋯
      G).toMeasure
```

### `DPTheory.EdgeGraph.degreeRelease` (`def`, L362)

```lean
def DPTheory.EdgeGraph.degreeRelease :
{n : ℕ} → (ε : ℝ) → 0 < ε → DPTheory.EdgeGraph.Graph n → MeasureTheory.Measure (Fin n → ℤ)
:=
fun {n} ε hε G => MeasureTheory.Measure.pi fun v => DPTheory.EdgeGraph.marginal ε hε v G
```

### `DPTheory.EdgeGraph.Vec` (`abbrev`, L413)

```lean
abbrev DPTheory.EdgeGraph.Vec :
ℕ → Type
:=
fun n => Fin n → ℝ
```

### `DPTheory.EdgeGraph.energy` (`def`, L414)

```lean
def DPTheory.EdgeGraph.energy :
{n : ℕ} → DPTheory.EdgeGraph.Vec n → ℝ
:=
fun {n} x => ∑ v, x v ^ 2
```

### `DPTheory.EdgeGraph.lap` (`def`, L415)

```lean
def DPTheory.EdgeGraph.lap :
{n : ℕ} → DPTheory.EdgeGraph.Graph n → DPTheory.EdgeGraph.Vec n → ℝ
:=
fun {n} G x => ∑ e ∈ G, (x (↑e).1 - x (↑e).2) ^ 2
```

### `DPTheory.EdgeGraph.diag` (`def`, L416)

```lean
def DPTheory.EdgeGraph.diag :
{n : ℕ} → DPTheory.EdgeGraph.Vec n → DPTheory.EdgeGraph.Vec n → ℝ
:=
fun {n} d x => ∑ v, d v * x v ^ 2
```

### `DPTheory.EdgeGraph.deg` (`def`, L417)

```lean
def DPTheory.EdgeGraph.deg :
{n : ℕ} → DPTheory.EdgeGraph.Graph n → DPTheory.EdgeGraph.Vec n
:=
fun {n} G v => ↑(DPTheory.EdgeGraph.degree G v)
```

### `DPTheory.EdgeGraph.Orients` (`def`, L441)

```lean
def DPTheory.EdgeGraph.Orients :
{n : ℕ} →
  DPTheory.EdgeGraph.Graph n →
    (DPTheory.EdgeGraph.Edge n → Fin n) → (DPTheory.EdgeGraph.Edge n → Fin n) → Prop
:=
fun {n} G u w => ∀ e ∈ G, u e = (↑e).1 ∧ w e = (↑e).2 ∨ u e = (↑e).2 ∧ w e = (↑e).1
```

### `DPTheory.EdgeGraph.Load` (`def`, L444)

```lean
def DPTheory.EdgeGraph.Load :
{n : ℕ} → DPTheory.EdgeGraph.Graph n → (DPTheory.EdgeGraph.Edge n → Fin n) → ℕ → Prop
:=
fun {n} G u a => ∀ (v : Fin n), {e ∈ G | u e = v}.card ≤ a
```

### `DPTheory.EdgeGraph.ArboricityLE` (`def`, L447)

```lean
def DPTheory.EdgeGraph.ArboricityLE :
{n : ℕ} → DPTheory.EdgeGraph.Graph n → ℕ → Prop
:=
fun {n} G a =>
  ∃ u w c r,
    DPTheory.EdgeGraph.Orients G u w ∧
      (∀ e ∈ G, c e < a) ∧
        (∀ e ∈ G, r (c e) (u e) < r (c e) (w e)) ∧ ∀ e ∈ G, ∀ f ∈ G, u e = u f → c e = c f → e = f
```

### `DPTheory.EdgeGraph.MaxDegreeLE` (`def`, L454)

```lean
def DPTheory.EdgeGraph.MaxDegreeLE :
{n : ℕ} → DPTheory.EdgeGraph.Graph n → ℕ → Prop
:=
fun {n} G D => ∀ (v : Fin n), DPTheory.EdgeGraph.degree G v ≤ ↑D
```

### `DPTheory.EdgeGraph.avg` (`def`, L506)

```lean
def DPTheory.EdgeGraph.avg :
{n : ℕ} → DPTheory.EdgeGraph.Vec n → ℝ
:=
fun {n} x => (∑ v, x v) / ↑n
```

### `DPTheory.EdgeGraph.center` (`def`, L507)

```lean
def DPTheory.EdgeGraph.center :
{n : ℕ} → DPTheory.EdgeGraph.Vec n → DPTheory.EdgeGraph.Vec n
:=
fun {n} x v => x v - DPTheory.EdgeGraph.avg x
```

### `DPTheory.EdgeGraph.degreeSum` (`def`, L508)

```lean
def DPTheory.EdgeGraph.degreeSum :
{n : ℕ} → DPTheory.EdgeGraph.Vec n → DPTheory.EdgeGraph.Vec n → ℝ
:=
fun {n} d x =>
  DPTheory.EdgeGraph.diag d (DPTheory.EdgeGraph.center x) +
    DPTheory.EdgeGraph.avg d * DPTheory.EdgeGraph.energy (DPTheory.EdgeGraph.center x)
```

### `DPTheory.EdgeGraph.clipped` (`def`, L509)

```lean
def DPTheory.EdgeGraph.clipped :
{n : ℕ} → (Fin n → ℤ) → DPTheory.EdgeGraph.Vec n
:=
fun {n} z v => max (↑(z v)) 0
```

### `DPTheory.EdgeGraph.SpectralOK` (`def`, L619)

```lean
def DPTheory.EdgeGraph.SpectralOK :
{n : ℕ} → DPTheory.EdgeGraph.Graph n → (Fin n → ℤ) → ℝ → Prop
:=
fun {n} G z b =>
  ∀ (x : DPTheory.EdgeGraph.Vec n),
    |DPTheory.EdgeGraph.degreeSum (DPTheory.EdgeGraph.clipped z) x - DPTheory.EdgeGraph.lap G x| ≤
      b * DPTheory.EdgeGraph.energy x
```

### `DPTheory.EdgeGraph.cutVec` (`def`, L622)

```lean
def DPTheory.EdgeGraph.cutVec :
{n : ℕ} → DPTheory.EdgeGraph.Vertices n → DPTheory.EdgeGraph.Vec n
:=
fun {n} S v => if v ∈ S then 1 else 0
```

### `DPTheory.EdgeGraph.CutOK` (`def`, L623)

```lean
def DPTheory.EdgeGraph.CutOK :
{n : ℕ} → DPTheory.EdgeGraph.Graph n → (Fin n → ℤ) → ℝ → Prop
:=
fun {n} G z b =>
  ∀ (S : DPTheory.EdgeGraph.Vertices n),
    |DPTheory.EdgeGraph.degreeSum (DPTheory.EdgeGraph.clipped z) (DPTheory.EdgeGraph.cutVec S) -
          DPTheory.EdgeGraph.lap G (DPTheory.EdgeGraph.cutVec S)| ≤
      b * ↑(Finset.card S)
```

### `DPTheory.EdgeGraph.clique` (`def`, L651)

```lean
def DPTheory.EdgeGraph.clique :
{n : ℕ} → DPTheory.EdgeGraph.Vertices n → DPTheory.EdgeGraph.Graph n
:=
fun {n} T => DPTheory.EdgeGraph.inside Finset.univ T
```

### `DPTheory.EdgeGraph.share` (`def`, L702)

```lean
def DPTheory.EdgeGraph.share :
{n : ℕ} → Fin n → DPTheory.EdgeGraph.Vertices n → ℝ
:=
fun {n} v S => if v ∈ S ∧ 2 ≤ Finset.card S then 2 / ↑(Finset.card S) else 0
```

### `DPTheory.EdgeGraph.slack` (`def`, L771)

```lean
def DPTheory.EdgeGraph.slack :
ℕ → ℝ → ℝ → ℝ
:=
fun k ε δ => (∑ j ∈ Finset.range k, Real.exp (↑j * ε)) * δ
```

### `DPTheory.EdgeGraph.matchings` (`def`, L927)

```lean
def DPTheory.EdgeGraph.matchings :
(n : ℕ) → ℕ → Finset (DPTheory.EdgeGraph.Graph n)
:=
fun n k =>
  {G ∈ Finset.powersetCard k Finset.univ | ∀ (v : Fin n), DPTheory.EdgeGraph.degree G v ≤ 1}
```

### `DPTheory.EdgeGraph.overlap` (`def`, L973)

```lean
def DPTheory.EdgeGraph.overlap :
{n : ℕ} → DPTheory.EdgeGraph.Graph n → DPTheory.EdgeGraph.Graph n → ℝ
:=
fun {n} G H => ↑(Finset.card (G ∩ H))
```

### `DPTheory.EdgeGraph.Sparse` (`def`, L1117)

```lean
def DPTheory.EdgeGraph.Sparse :
{n : ℕ} → DPTheory.EdgeGraph.Graph n → ℕ → Prop
:=
fun {n} G d => DPTheory.EdgeGraph.ArboricityLE G 1 ∧ DPTheory.EdgeGraph.MaxDegreeLE G d
```

### `DPTheory.EdgeGraph.e01` (`def`, L1305)

```lean
def DPTheory.EdgeGraph.e01 :
DPTheory.EdgeGraph.Edge 4
:=
⟨(0, 1), DPTheory.EdgeGraph.e01._proof_1⟩
```

### `DPTheory.EdgeGraph.e23` (`def`, L1306)

```lean
def DPTheory.EdgeGraph.e23 :
DPTheory.EdgeGraph.Edge 4
:=
⟨(2, 3), DPTheory.EdgeGraph.e23._proof_1⟩
```

### `DPTheory.EdgeGraph.pairGraph` (`def`, L1307)

```lean
def DPTheory.EdgeGraph.pairGraph :
DPTheory.EdgeGraph.Graph 4
:=
{DPTheory.EdgeGraph.e01, DPTheory.EdgeGraph.e23}
```

### `DPTheory.EdgeGraph.lone` (`def`, L1308)

```lean
def DPTheory.EdgeGraph.lone :
DPTheory.EdgeGraph.Graph 4
:=
{DPTheory.EdgeGraph.e01}
```

### `DPTheory.EdgeGraph.single` (`def`, L1367)

```lean
def DPTheory.EdgeGraph.single :
DPTheory.EdgeGraph.Graph 2
:=
{⟨(0, 1), DPTheory.EdgeGraph.single._proof_1⟩}
```

### `DPTheory.EdgeGraph.loss` (`def`, L1480)

```lean
def DPTheory.EdgeGraph.loss :
{α : Type} → [DecidableEq α] → Finset α → α → ℝ → ℝ
:=
fun {α} [DecidableEq α] S v p => if v ∈ S then 1 - p else p
```

### `DPTheory.EdgeGraph.Oracle` (`abbrev`, L1562)

```lean
abbrev DPTheory.EdgeGraph.Oracle :
ℕ → Type
:=
fun n => DPTheory.EdgeGraph.Vertices n → ℝ
```

### `DPTheory.EdgeGraph.cutLoss` (`def`, L1563)

```lean
def DPTheory.EdgeGraph.cutLoss :
{n : ℕ} → ℝ → DPTheory.EdgeGraph.Oracle n → DPTheory.EdgeGraph.Graph n → ℝ
:=
fun {n} γ Q G =>
  Finset.univ.sup' ⋯ fun S =>
    |Q S - DPTheory.EdgeGraph.lap G (DPTheory.EdgeGraph.cutVec S)| -
      γ * DPTheory.EdgeGraph.lap G (DPTheory.EdgeGraph.cutVec S)
```

### `DPTheory.EdgeGraph.Separated` (`def`, L1693)

```lean
def DPTheory.EdgeGraph.Separated :
{n : ℕ} → DPTheory.EdgeGraph.Vertices n → DPTheory.EdgeGraph.Vertices n → Prop
:=
fun {n} C W => ∀ i ∈ C, ∀ j ∈ W, i < j
```

### `DPTheory.EdgeGraph.action` (`def`, L1751)

```lean
def DPTheory.EdgeGraph.action :
{n : ℕ} → DPTheory.EdgeGraph.Graph n → DPTheory.EdgeGraph.Vec n → Fin n → ℝ
:=
fun {n} G x v =>
  ∑ e ∈ G, ((if (↑e).1 = v then 1 else 0) - if (↑e).2 = v then 1 else 0) * (x (↑e).1 - x (↑e).2)
```

### `DPTheory.EdgeGraph.OperatorOK` (`def`, L1806)

```lean
def DPTheory.EdgeGraph.OperatorOK :
{n : ℕ} →
  DPTheory.EdgeGraph.Graph n → (DPTheory.EdgeGraph.Vec n → DPTheory.EdgeGraph.Vec n) → ℝ → Prop
:=
fun {n} G L b =>
  0 ≤ b ∧
    ∀ (x : DPTheory.EdgeGraph.Vec n),
      DPTheory.EdgeGraph.energy (L x - DPTheory.EdgeGraph.action G x) ≤
        b ^ 2 * DPTheory.EdgeGraph.energy x
```

### `DPTheory.EdgeGraph.Insertions` (`abbrev`, L1918)

```lean
abbrev DPTheory.EdgeGraph.Insertions :
ℕ → ℕ → Type
:=
fun n T => Fin T ↪ DPTheory.EdgeGraph.Edge n
```

### `DPTheory.EdgeGraph.Replacement` (`def`, L1923)

```lean
def DPTheory.EdgeGraph.Replacement :
{n T : ℕ} → DPTheory.EdgeGraph.Insertions n T → DPTheory.EdgeGraph.Insertions n T → Prop
:=
fun {n T} x y => DPTheory.HammingAdj x.toFun y.toFun
```

### `DPTheory.EdgeGraph.prefixGraph` (`def`, L1944)

```lean
def DPTheory.EdgeGraph.prefixGraph :
{n T : ℕ} → DPTheory.EdgeGraph.Insertions n T → Fin T → DPTheory.EdgeGraph.Graph n
:=
fun {n T} x t => Finset.image ⇑x {i | i ≤ t}
```

### `DPTheory.EdgeGraph.exactPath` (`def`, L1947)

```lean
def DPTheory.EdgeGraph.exactPath :
{n T : ℕ} → DPTheory.EdgeGraph.Insertions n T → Fin T → ℕ
:=
fun {n T} x t => DPTheory.EdgeGraph.nu (DPTheory.EdgeGraph.prefixGraph x t)
```

### `DPTheory.EdgeGraph.pathRelease` (`def`, L1954)

```lean
def DPTheory.EdgeGraph.pathRelease :
{n T : ℕ} → DPTheory.EdgeGraph.Insertions n T → MeasureTheory.Measure (Fin T → ℕ)
:=
fun {n T} x => MeasureTheory.Measure.dirac (DPTheory.EdgeGraph.exactPath x)
```

### `DPTheory.EdgeGraph.pathRMS` (`def`, L1964)

```lean
def DPTheory.EdgeGraph.pathRMS :
{n T : ℕ} → DPTheory.EdgeGraph.Insertions n T → ℝ
:=
fun {n T} x =>
  √(∫ (y : Fin T → ℕ),
      ↑(Finset.univ.sup fun t =>
            (↑(y t) - ↑(DPTheory.EdgeGraph.nu (DPTheory.EdgeGraph.prefixGraph x t))).natAbs) ^
        2 ∂DPTheory.EdgeGraph.pathRelease x)
```

### `DPTheory.EdgeGraph.Padded` (`abbrev`, L1993)

```lean
abbrev DPTheory.EdgeGraph.Padded :
ℕ → ℕ → Type
:=
fun n T =>
  { x // ∀ (i j : Fin T) (e : DPTheory.EdgeGraph.Edge n), x i = some e → x j = some e → i = j }
```

### `DPTheory.EdgeGraph.PadAdj` (`def`, L1999)

```lean
def DPTheory.EdgeGraph.PadAdj :
{n T : ℕ} → DPTheory.EdgeGraph.Padded n T → DPTheory.EdgeGraph.Padded n T → Prop
:=
fun {n T} x y => ∃ i, ↑x i ≠ ↑y i ∧ ∀ (j : Fin T), j ≠ i → ↑x j = ↑y j
```

### `DPTheory.EdgeGraph.seen` (`def`, L2001)

```lean
def DPTheory.EdgeGraph.seen :
{n T : ℕ} → DPTheory.EdgeGraph.Padded n T → Fin T → DPTheory.EdgeGraph.Graph n
:=
fun {n T} x t => {e | ∃ i ≤ t, ↑x i = some e}
```

### `DPTheory.EdgeGraph.padPath` (`def`, L2004)

```lean
def DPTheory.EdgeGraph.padPath :
{n T : ℕ} → DPTheory.EdgeGraph.Padded n T → Fin T → ℕ
:=
fun {n T} x t => DPTheory.EdgeGraph.nu (DPTheory.EdgeGraph.seen x t)
```

### `DPTheory.EdgeGraph.pathSquare` (`def`, L2138)

```lean
def DPTheory.EdgeGraph.pathSquare :
{n T : ℕ} → [NeZero T] → DPTheory.EdgeGraph.Padded n T → (Fin T → ℝ) → ℝ
:=
fun {n T} [NeZero T] x z =>
  Finset.univ.sup' ⋯ fun t => (z t - ↑(DPTheory.EdgeGraph.padPath x t)) ^ 2
```

### `DPTheory.EdgeGraph.Heights` (`abbrev`, L2242)

```lean
abbrev DPTheory.EdgeGraph.Heights :
ℕ → ℕ → Type
:=
fun n L => Fin n → Fin (L + 1)
```

### `DPTheory.EdgeGraph.weight` (`def`, L2247)

```lean
def DPTheory.EdgeGraph.weight :
{n L : ℕ} → ℝ → DPTheory.EdgeGraph.Heights n L → ℝ
:=
fun {n L} q x => ∏ v, q ^ ↑(x v)
```

### `DPTheory.EdgeGraph.staircase` (`def`, L2282)

```lean
def DPTheory.EdgeGraph.staircase :
{n L : ℕ} → ℕ → DPTheory.EdgeGraph.Heights n L → DPTheory.EdgeGraph.Graph n
:=
fun {n L} b x => {e | b * L ≤ ↑(↑e).2 ∧ ↑(↑e).1 < b * ↑(x (↑e).2)}
```

### `DPTheory.EdgeGraph.token` (`def`, L2321)

```lean
def DPTheory.EdgeGraph.token :
{n : ℕ} → ℕ → Fin n → DPTheory.EdgeGraph.Vertices n → ℝ
:=
fun {n} b v S => if v ∈ S ∧ b ≤ Finset.card S then ↑b / ↑(Finset.card S) else 0
```

### `DPTheory.EdgeGraph.checkLaw` (`def`, L2730)

```lean
def DPTheory.EdgeGraph.checkLaw :
{n T m : ℕ} →
  (Fin m → Fin T) →
    (ε : ℝ) → 0 < ε → Fin m → DPTheory.EdgeGraph.Padded n T → MeasureTheory.Measure ℤ
:=
fun {n T m} s ε he j x =>
  (DPTheory.discLapMech (fun y => ↑(DPTheory.EdgeGraph.padPath y (s j))) 1
      DPTheory.EdgeGraph.matchingRelease._proof_1 ε he x).toMeasure
```

### `DPTheory.EdgeGraph.checkpoints` (`def`, L2736)

```lean
def DPTheory.EdgeGraph.checkpoints :
{n T m : ℕ} →
  (Fin m → Fin T) →
    (ε : ℝ) → 0 < ε → DPTheory.EdgeGraph.Padded n T → MeasureTheory.Measure (Fin m → ℤ)
:=
fun {n T m} s ε he x => MeasureTheory.Measure.pi fun j => DPTheory.EdgeGraph.checkLaw s ε he j x
```

### `DPTheory.EdgeGraph.gridIndex` (`def`, L2797)

```lean
def DPTheory.EdgeGraph.gridIndex :
{m : ℕ} → (n : ℕ) → ℕ → [NeZero n] → Fin m → Fin n
:=
fun {m} n b [NeZero n] j => ⟨min ((↑j + 1) * b) n - 1, ⋯⟩
```

### `DPTheory.EdgeGraph.gridScore` (`def`, L2806)

```lean
def DPTheory.EdgeGraph.gridScore :
{n m : ℕ} → [NeZero n] → ℕ → DPTheory.EdgeGraph.Graph n → Fin m → ℝ
:=
fun {n m} [NeZero n] b G j => DPTheory.EdgeGraph.best G (DPTheory.EdgeGraph.gridIndex n b j)
```

### `DPTheory.EdgeGraph.gridRelease` (`def`, L2808)

```lean
def DPTheory.EdgeGraph.gridRelease :
{n : ℕ} →
  [NeZero n] →
    (m : ℕ) →
      ℕ → [NeZero m] → ℝ → DPTheory.EdgeGraph.Graph n → MeasureTheory.Measure (Finset (Fin n))
:=
fun {n} [NeZero n] m b [NeZero m] ε G =>
  ((DPTheory.expMechPMF (DPTheory.EdgeGraph.gridScore b) (1 / 2) (ε / 2) G).bind fun j =>
      DPTheory.EdgeGraph.within ε G (DPTheory.EdgeGraph.gridIndex n b j)).toMeasure
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (20)

### `DPTheory.EdgeGraph.removal_step` (`theorem`, L802)

```lean
theorem DPTheory.EdgeGraph.removal_step :
∀ {n : ℕ} {M : DPTheory.EdgeGraph.Graph n → MeasureTheory.Measure (DPTheory.EdgeGraph.Vertices n)}
  {ε δ : ℝ},
  DPTheory.ProbApproxDP M DPTheory.EdgeGraph.EdgeAdj ε δ →
    ∀ (k : ℕ) (T : DPTheory.EdgeGraph.Vertices n),
      Finset.card T = k + 1 →
        ∀ v ∈ T,
          ∫ (S : DPTheory.EdgeGraph.Vertices n),
              DPTheory.EdgeGraph.share v S ∂M (DPTheory.EdgeGraph.clique T) ≤
            Real.exp (↑k * ε) *
                ∫ (S : DPTheory.EdgeGraph.Vertices n),
                  DPTheory.EdgeGraph.share v S ∂M (DPTheory.EdgeGraph.clique (Finset.erase T v)) +
              DPTheory.EdgeGraph.slack k ε δ
```

### `DPTheory.EdgeGraph.density_lower` (`theorem`, L853)

```lean
theorem DPTheory.EdgeGraph.density_lower :
∀ {n : ℕ} {M : DPTheory.EdgeGraph.Graph n → MeasureTheory.Measure (DPTheory.EdgeGraph.Vertices n)}
  {ε δ : ℝ},
  DPTheory.ProbApproxDP M DPTheory.EdgeGraph.EdgeAdj ε δ →
    ∀ k < n,
      ∀ (α β : ℝ),
        (∀ (G : DPTheory.EdgeGraph.Graph n) (S : DPTheory.EdgeGraph.Vertices n),
            Finset.Nonempty S →
              DPTheory.EdgeGraph.density G S / α - β ≤
                ∫ (U : DPTheory.EdgeGraph.Vertices n), DPTheory.EdgeGraph.density G U ∂M G) →
          ↑k / 2 *
              (1 / α - (↑k + 1) * Real.exp (↑k * ε) / ↑(n - k) -
                (↑k + 1) * DPTheory.EdgeGraph.slack k ε δ / 2) ≤
            β
```

### `DPTheory.EdgeGraph.kernel_bound` (`theorem`, L975)

```lean
theorem DPTheory.EdgeGraph.kernel_bound :
∀ {n : ℕ} {Ω : Type} [Finite Ω] [inst : MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {M : DPTheory.EdgeGraph.Graph n → MeasureTheory.Measure Ω} {ε δ : ℝ},
  DPTheory.ProbApproxDP M DPTheory.EdgeGraph.EdgeAdj ε δ →
    ∀ (out : Ω → DPTheory.EdgeGraph.Graph n) (k : ℕ) (p : ℝ),
      (∀ (T : DPTheory.EdgeGraph.Vertices n),
          Finset.card T = n - 2 * k →
            ∀ (y : Ω),
              DPTheory.EdgeGraph.overlap (DPTheory.EdgeGraph.clique T) (out y) ≤
                ↑(Finset.card (DPTheory.EdgeGraph.clique T)) * p) →
        ∑ G ∈ DPTheory.EdgeGraph.matchings n (k + 1),
            ∫ (y : Ω), DPTheory.EdgeGraph.overlap G (out y) ∂M G ≤
          ↑(DPTheory.EdgeGraph.matchings n (k + 1)).card * ((↑k + 1) * (Real.exp ε * p + δ))
```

### `DPTheory.EdgeGraph.kernel_degree` (`theorem`, L1019)

```lean
theorem DPTheory.EdgeGraph.kernel_degree :
∀ {n : ℕ} {Ω : Type} [Finite Ω] [inst : MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {M : DPTheory.EdgeGraph.Graph n → MeasureTheory.Measure Ω} {ε δ : ℝ},
  DPTheory.ProbApproxDP M DPTheory.EdgeGraph.EdgeAdj ε δ →
    ∀ (out : Ω → DPTheory.EdgeGraph.Graph n) (k b : ℕ),
      2 * (k + 1) ≤ n →
        (∀ (y : Ω), DPTheory.EdgeGraph.MaxDegreeLE (out y) b) →
          ∑ G ∈ DPTheory.EdgeGraph.matchings n (k + 1),
              ∫ (y : Ω), DPTheory.EdgeGraph.overlap G (out y) ∂M G ≤
            ↑(DPTheory.EdgeGraph.matchings n (k + 1)).card *
              ((↑k + 1) * (Real.exp ε * (↑b / (↑(n - 2 * k) - 1)) + δ))
```

### `DPTheory.EdgeGraph.kernel_size` (`theorem`, L1033)

```lean
theorem DPTheory.EdgeGraph.kernel_size :
∀ {n : ℕ} {Ω : Type} [Finite Ω] [inst : MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {M : DPTheory.EdgeGraph.Graph n → MeasureTheory.Measure Ω} {ε δ : ℝ},
  DPTheory.ProbApproxDP M DPTheory.EdgeGraph.EdgeAdj ε δ →
    ∀ (out : Ω → DPTheory.EdgeGraph.Graph n) (k s : ℕ),
      2 * (k + 1) ≤ n →
        (∀ (y : Ω), Finset.card (out y) ≤ s) →
          ∑ G ∈ DPTheory.EdgeGraph.matchings n (k + 1),
              ∫ (y : Ω), DPTheory.EdgeGraph.overlap G (out y) ∂M G ≤
            ↑(DPTheory.EdgeGraph.matchings n (k + 1)).card *
              ((↑k + 1) * (Real.exp ε * (↑s / (↑(n - 2 * k) * (↑(n - 2 * k) - 1) / 2)) + δ))
```

### `DPTheory.EdgeGraph.star_packing` (`theorem`, L1131)

```lean
theorem DPTheory.EdgeGraph.star_packing :
∀ {n : ℕ} {Ω : Type} [inst : MeasurableSpace Ω]
  {M : DPTheory.EdgeGraph.Graph n → MeasureTheory.Measure Ω} {ε δ : ℝ},
  DPTheory.ProbApproxDP M DPTheory.EdgeGraph.EdgeAdj ε δ →
    ∀ d < n,
      2 < d →
        ∀ (readout : Ω → DPTheory.EdgeGraph.Vec n),
          (∀ (i : Fin n), Measurable fun y => readout y i) →
            ∀ (η : ℝ),
              (∀ (G : DPTheory.EdgeGraph.Graph n),
                  DPTheory.EdgeGraph.Sparse G d →
                    ENNReal.ofReal (1 - η) ≤
                      (M G)
                        {y | ∀ (i : Fin n), |readout y i - DPTheory.EdgeGraph.deg G i| ≤ ↑d / 4}) →
                ↑n * (1 - η - DPTheory.EdgeGraph.slack d ε δ) ≤ Real.exp (↑d * ε)
```

### `DPTheory.EdgeGraph.spectral_cut_lower` (`theorem`, L1165)

```lean
theorem DPTheory.EdgeGraph.spectral_cut_lower :
∀ {n : ℕ} {Ω : Type} [inst : MeasurableSpace Ω]
  {M : DPTheory.EdgeGraph.Graph n → MeasureTheory.Measure Ω} {ε δ : ℝ},
  DPTheory.ProbApproxDP M DPTheory.EdgeGraph.EdgeAdj ε δ →
    ∀ d < n,
      2 < d →
        ∀ (Q : Ω → DPTheory.EdgeGraph.Vec n → ℝ),
          (∀ (x : DPTheory.EdgeGraph.Vec n), Measurable fun y => Q y x) →
            ∀ (η b : ℝ),
              Real.exp (↑d * ε) < ↑n * (1 - η - DPTheory.EdgeGraph.slack d ε δ) →
                (∀ (G : DPTheory.EdgeGraph.Graph n),
                    DPTheory.EdgeGraph.Sparse G d →
                      ENNReal.ofReal (1 - η) ≤
                        (M G)
                          {y |
                            (∀ (x : DPTheory.EdgeGraph.Vec n),
                                |Q y x - DPTheory.EdgeGraph.lap G x| ≤
                                  b * DPTheory.EdgeGraph.energy x) ∨
                              ∀ (S : DPTheory.EdgeGraph.Vertices n),
                                |Q y (DPTheory.EdgeGraph.cutVec S) -
                                      DPTheory.EdgeGraph.lap G (DPTheory.EdgeGraph.cutVec S)| ≤
                                  b}) →
                  ↑d / 4 < b
```

### `DPTheory.EdgeGraph.bernoulli_correlation` (`theorem`, L1213)

```lean
theorem DPTheory.EdgeGraph.bernoulli_correlation :
∀ {n : ℕ} {Ω : Type} [inst : MeasurableSpace Ω]
  {M : DPTheory.EdgeGraph.Graph n → MeasureTheory.Measure Ω} {ε δ : ℝ},
  DPTheory.ProbApproxDP M DPTheory.EdgeGraph.EdgeAdj ε δ →
    ∀ {G H : DPTheory.EdgeGraph.Graph n},
      DPTheory.EdgeGraph.EdgeAdj G H →
        ∀ (f : Ω → ℝ),
          Measurable f →
            (∀ (y : Ω), f y ∈ Set.Icc 0 1) →
              ∀ p ∈ Set.Icc 0 1,
                have q₀ := ∫ (y : Ω), f y ∂M G;
                have q₁ := ∫ (y : Ω), f y ∂M H;
                p * (1 - p) * (q₁ - q₀) ≤
                  p * (1 - p) * ((Real.exp ε - 1) * (p * q₁ + (1 - p) * q₀) + δ)
```

### `DPTheory.EdgeGraph.bit_cube` (`theorem`, L1486)

```lean
theorem DPTheory.EdgeGraph.bit_cube :
∀ {n : ℕ} {α Ω : Type} [inst : DecidableEq α] [inst_1 : MeasurableSpace Ω]
  {M : DPTheory.EdgeGraph.Graph n → MeasureTheory.Measure Ω} {ε δ : ℝ},
  DPTheory.ProbApproxDP M DPTheory.EdgeGraph.EdgeAdj ε δ →
    ∀ (T : Finset α) (F : Finset α → DPTheory.EdgeGraph.Graph n) (r : ℕ),
      (∀ v ∈ T,
          ∀ S ⊆ T.erase v, DPTheory.AdjChain DPTheory.EdgeGraph.EdgeAdj r (F S) (F (insert v S))) →
        ∀ (f : Ω → α → ℝ),
          (∀ (i : α), Measurable fun y => f y i) →
            (∀ (y : Ω) (i : α), f y i ∈ Set.Icc 0 1) →
              ↑T.powerset.card *
                  (↑T.card * ((1 - DPTheory.EdgeGraph.slack r ε δ) / (Real.exp (↑r * ε) + 1))) ≤
                ∑ S ∈ T.powerset, ∑ v ∈ T, ∫ (y : Ω), DPTheory.EdgeGraph.loss S v (f y v) ∂M (F S)
```

### `DPTheory.EdgeGraph.cut_separation` (`theorem`, L1570)

```lean
theorem DPTheory.EdgeGraph.cut_separation :
∀ {n : ℕ} {T X Y : DPTheory.EdgeGraph.Graph n},
  DPTheory.EdgeGraph.IsMatching T →
    X ⊆ T →
      Y ⊆ T →
        ∀ (γ : ℝ) (Q : DPTheory.EdgeGraph.Oracle n),
          (1 - γ) * ↑(Finset.card (X \ Y)) ≤
            DPTheory.EdgeGraph.cutLoss γ Q X + DPTheory.EdgeGraph.cutLoss γ Q Y
```

### `DPTheory.EdgeGraph.cut_lower` (`theorem`, L1633)

```lean
theorem DPTheory.EdgeGraph.cut_lower :
∀ {n : ℕ} {Ω : Type} [inst : MeasurableSpace Ω]
  {M : DPTheory.EdgeGraph.Graph n → MeasureTheory.Measure Ω} {ε δ γ β : ℝ},
  DPTheory.ProbApproxDP M DPTheory.EdgeGraph.EdgeAdj ε δ →
    ∀ (T : DPTheory.EdgeGraph.Graph n),
      DPTheory.EdgeGraph.IsMatching T →
        ∀ (Q : Ω → DPTheory.EdgeGraph.Oracle n),
          (∀ (S : DPTheory.EdgeGraph.Vertices n), Measurable fun y => Q y S) →
            γ ≤ 1 →
              (∀ (X : DPTheory.EdgeGraph.Graph n),
                  DPTheory.EdgeGraph.IsMatching X →
                    MeasureTheory.Integrable (fun y => DPTheory.EdgeGraph.cutLoss γ (Q y) X) (M X) ∧
                      ∫ (y : Ω), DPTheory.EdgeGraph.cutLoss γ (Q y) X ∂M X ≤ β) →
                (1 - γ) * ↑(Finset.card T) * ((1 - δ) / (Real.exp ε + 1)) / 4 ≤ β
```

### `DPTheory.EdgeGraph.planted_lower` (`theorem`, L1842)

```lean
theorem DPTheory.EdgeGraph.planted_lower :
∀ {n : ℕ} {Ω : Type} [inst : MeasurableSpace Ω]
  {M : DPTheory.EdgeGraph.Graph n → MeasureTheory.Measure Ω} {ε δ β : ℝ},
  DPTheory.ProbApproxDP M DPTheory.EdgeGraph.EdgeAdj ε δ →
    ∀ (C W : DPTheory.EdgeGraph.Vertices n),
      DPTheory.EdgeGraph.Separated C W →
        Finset.Nonempty C →
          Finset.card C ≤ Finset.card W →
            ∀ (L : Ω → DPTheory.EdgeGraph.Vec n → DPTheory.EdgeGraph.Vec n),
              (∀ (x : DPTheory.EdgeGraph.Vec n) (v : Fin n), Measurable fun y => L y x v) →
                (∀ (G : DPTheory.EdgeGraph.Graph n),
                    DPTheory.EdgeGraph.ArboricityLE G (Finset.card C) →
                      DPTheory.EdgeGraph.MaxDegreeLE G (Finset.card W) →
                        ∃ B,
                          MeasureTheory.Integrable B (M G) ∧
                            ∫ (y : Ω), B y ∂M G ≤ β ∧
                              ∀ (y : Ω), DPTheory.EdgeGraph.OperatorOK G (L y) (B y)) →
                  √(↑(Finset.card C) * ↑(Finset.card W)) *
                      ((1 - DPTheory.EdgeGraph.slack (Finset.card C) ε δ) /
                        (Real.exp (↑(Finset.card C) * ε) + 1)) ≤
                    β
```

### `DPTheory.EdgeGraph.continual_matching_lower` (`theorem`, L2097)

```lean
theorem DPTheory.EdgeGraph.continual_matching_lower :
∀ {n T m r : ℕ} {Ω : Type} [inst : MeasurableSpace Ω]
  {M : DPTheory.EdgeGraph.Padded n T → MeasureTheory.Measure Ω} {ε δ : ℝ},
  DPTheory.ProbApproxDP M DPTheory.EdgeGraph.PadAdj ε δ →
    2 * r ≤ n →
      0 < r →
        m * r ≤ T →
          ∀ (readout : Ω → Fin T → ℝ),
            (∀ (t : Fin T), Measurable fun y => readout y t) →
              ∀ (η : ℝ),
                (∀ (x : DPTheory.EdgeGraph.Padded n T),
                    ENNReal.ofReal (1 - η) ≤
                      (M x)
                        {y |
                          ∀ (t : Fin T),
                            |readout y t - ↑(DPTheory.EdgeGraph.padPath x t)| < ↑r / 2}) →
                  ↑m * (1 - η - DPTheory.EdgeGraph.slack r ε δ) ≤ Real.exp (↑r * ε)
```

### `DPTheory.EdgeGraph.continual_matching_rms` (`theorem`, L2141)

```lean
theorem DPTheory.EdgeGraph.continual_matching_rms :
∀ {n T m r : ℕ} {Ω : Type} [inst : MeasurableSpace Ω]
  {M : DPTheory.EdgeGraph.Padded n T → MeasureTheory.Measure Ω} {ε δ : ℝ} [inst_1 : NeZero T],
  DPTheory.ProbApproxDP M DPTheory.EdgeGraph.PadAdj ε δ →
    2 * r ≤ n →
      0 < r →
        m * r ≤ T →
          ∀ (readout : Ω → Fin T → ℝ),
            (∀ (t : Fin T), Measurable fun y => readout y t) →
              (∀ (x : DPTheory.EdgeGraph.Padded n T),
                  MeasureTheory.Integrable (fun y => DPTheory.EdgeGraph.pathSquare x (readout y))
                    (M x)) →
                ∀ (β : ℝ),
                  (∀ (x : DPTheory.EdgeGraph.Padded n T),
                      √(∫ (y : Ω), DPTheory.EdgeGraph.pathSquare x (readout y) ∂M x) ≤ β) →
                    ↑m * (1 - β ^ 2 / (↑r / 2) ^ 2 - DPTheory.EdgeGraph.slack r ε δ) ≤
                      Real.exp (↑r * ε)
```

### `DPTheory.EdgeGraph.continual_matching_gap` (`theorem`, L2177)

```lean
theorem DPTheory.EdgeGraph.continual_matching_gap :
∀ {n T m r : ℕ} {Ω : Type} [inst : MeasurableSpace Ω]
  {M : DPTheory.EdgeGraph.Padded n T → MeasureTheory.Measure Ω} {ε δ : ℝ} [inst_1 : NeZero T],
  DPTheory.ProbApproxDP M DPTheory.EdgeGraph.PadAdj ε δ →
    2 * r ≤ n →
      0 < r →
        m * r ≤ T →
          DPTheory.EdgeGraph.slack r ε δ ≤ 1 / 4 →
            2 * Real.exp (↑r * ε) < ↑m →
              ∀ (readout : Ω → Fin T → ℝ),
                (∀ (t : Fin T), Measurable fun y => readout y t) →
                  (∀ (x : DPTheory.EdgeGraph.Padded n T),
                      MeasureTheory.Integrable
                        (fun y => DPTheory.EdgeGraph.pathSquare x (readout y)) (M x)) →
                    ∃ x, ↑r / 4 < √(∫ (y : Ω), DPTheory.EdgeGraph.pathSquare x (readout y) ∂M x)
```

### `DPTheory.EdgeGraph.continual_matching_pure` (`theorem`, L2193)

```lean
theorem DPTheory.EdgeGraph.continual_matching_pure :
∀ {n T m r : ℕ} {Ω : Type} [inst : MeasurableSpace Ω]
  {M : DPTheory.EdgeGraph.Padded n T → MeasureTheory.Measure Ω} {ε : ℝ},
  DPTheory.ProbPureDP M DPTheory.EdgeGraph.PadAdj ε →
    2 * r ≤ n →
      0 < r →
        m * r ≤ T →
          ∀ (readout : Ω → Fin T → ℝ),
            (∀ (t : Fin T), Measurable fun y => readout y t) →
              ∀ (η : ℝ),
                (∀ (x : DPTheory.EdgeGraph.Padded n T),
                    ENNReal.ofReal (1 - η) ≤
                      (M x)
                        {y |
                          ∀ (t : Fin T),
                            |readout y t - ↑(DPTheory.EdgeGraph.padPath x t)| < ↑r / 2}) →
                  ↑m * (1 - η) ≤ Real.exp (↑r * ε)
```

### `DPTheory.EdgeGraph.column_charge` (`theorem`, L2377)

```lean
theorem DPTheory.EdgeGraph.column_charge :
∀ {n b : ℕ} {ε δ q : ℝ}
  {M : DPTheory.EdgeGraph.Graph n → MeasureTheory.Measure (DPTheory.EdgeGraph.Vertices n)},
  DPTheory.ProbApproxDP M DPTheory.EdgeGraph.EdgeAdj ε δ →
    0 < b →
      0 < q →
        ∀ (L : ℕ) (v : Fin n),
          have f := fun x =>
            ∫ (S : DPTheory.EdgeGraph.Vertices n),
              DPTheory.EdgeGraph.token b v S ∂M (DPTheory.EdgeGraph.staircase b x);
          ∑ x, DPTheory.EdgeGraph.weight q x * (↑↑(x v) * f x) ≤
            ∑ x,
              DPTheory.EdgeGraph.weight q x *
                (↑L * q * (Real.exp (↑b * ε) * f x + DPTheory.EdgeGraph.slack b ε δ))
```

### `DPTheory.EdgeGraph.fingerprint_upper` (`theorem`, L2539)

```lean
theorem DPTheory.EdgeGraph.fingerprint_upper :
∀ {n b : ℕ} {ε δ q : ℝ}
  {M : DPTheory.EdgeGraph.Graph n → MeasureTheory.Measure (DPTheory.EdgeGraph.Vertices n)},
  DPTheory.ProbApproxDP M DPTheory.EdgeGraph.EdgeAdj ε δ →
    0 < b →
      0 < q →
        ∀ (L : ℕ),
          ∑ x,
              DPTheory.EdgeGraph.weight q x *
                ∫ (S : DPTheory.EdgeGraph.Vertices n),
                  DPTheory.EdgeGraph.density (DPTheory.EdgeGraph.staircase b x)
                    S ∂M (DPTheory.EdgeGraph.staircase b x) ≤
            (∑ x, DPTheory.EdgeGraph.weight q x) *
              (↑b + ↑L * q * (Real.exp (↑b * ε) * ↑b + ↑n * DPTheory.EdgeGraph.slack b ε δ))
```

### `DPTheory.EdgeGraph.fingerprint_lower` (`theorem`, L2572)

```lean
theorem DPTheory.EdgeGraph.fingerprint_lower :
∀ {n L b : ℕ} {ε δ q : ℝ}
  {M : DPTheory.EdgeGraph.Graph n → MeasureTheory.Measure (DPTheory.EdgeGraph.Vertices n)},
  DPTheory.ProbApproxDP M DPTheory.EdgeGraph.EdgeAdj ε δ →
    0 < b →
      0 < L →
        b * L ≤ n →
          0 < q →
            2 * ↑L * q * Real.exp (↑b * ε) ≤ 1 →
              ↑n * δ ≤ 1 →
                ∀ (R : DPTheory.EdgeGraph.Vertices n),
                  (∀ v ∈ R, b * L ≤ ↑v) →
                    (2 * ∑ d, q ^ ↑d) * ↑(b * L) ≤ ↑(Finset.card R) * q ^ L →
                      ∀ (α β : ℝ),
                        0 < α →
                          6 * α ≤ ↑L →
                            (∀ (G : DPTheory.EdgeGraph.Graph n) (S : DPTheory.EdgeGraph.Vertices n),
                                Finset.Nonempty S →
                                  DPTheory.EdgeGraph.density G S / α - β ≤
                                    ∫ (U : DPTheory.EdgeGraph.Vertices n),
                                      DPTheory.EdgeGraph.density G U ∂M G) →
                              ↑(b * L) / (6 * α) ≤ β
```

### `DPTheory.EdgeGraph.fingerprint_population` (`theorem`, L2619)

```lean
theorem DPTheory.EdgeGraph.fingerprint_population :
∀ {n L b : ℕ} {ε δ : ℝ}
  {M : DPTheory.EdgeGraph.Graph n → MeasureTheory.Measure (DPTheory.EdgeGraph.Vertices n)},
  DPTheory.ProbApproxDP M DPTheory.EdgeGraph.EdgeAdj ε δ →
    0 < b →
      0 < L →
        b * L ≤ n →
          ↑n * δ ≤ 1 →
            2 * (↑L + 1) * ↑(b * L) * (2 * ↑L * Real.exp (↑b * ε)) ^ L ≤ ↑(n - b * L) →
              ∀ (α β : ℝ),
                0 < α →
                  6 * α ≤ ↑L →
                    (∀ (G : DPTheory.EdgeGraph.Graph n) (S : DPTheory.EdgeGraph.Vertices n),
                        Finset.Nonempty S →
                          DPTheory.EdgeGraph.density G S / α - β ≤
                            ∫ (U : DPTheory.EdgeGraph.Vertices n),
                              DPTheory.EdgeGraph.density G U ∂M G) →
                      ↑(b * L) / (6 * α) ≤ β
```

## 3. Compiled Non-Vacuity Witnesses (10)

### `DPTheory.EdgeGraph.matching_witness` (`theorem`, L1315)

```lean
theorem DPTheory.EdgeGraph.matching_witness :
DPTheory.ProbPureDP
    (DPTheory.EdgeGraph.matchingRelease 10 DPTheory.EdgeGraph.matching_witness._proof_1)
    DPTheory.EdgeGraph.EdgeAdj 10 ∧
  DPTheory.EdgeGraph.nu DPTheory.EdgeGraph.pairGraph = 2 ∧
    (DPTheory.EdgeGraph.matchingRelease 10 DPTheory.EdgeGraph.matching_witness._proof_1
          DPTheory.EdgeGraph.pairGraph)
        {z | z ≠ 2} ≤
      ENNReal.ofReal (2 / 11)
```

### `DPTheory.EdgeGraph.matching_lower_witness` (`theorem`, L1325)

```lean
theorem DPTheory.EdgeGraph.matching_lower_witness :
∀ {P : DPTheory.EdgeGraph.Graph 4 → MeasureTheory.Measure ℤ},
  DPTheory.ProbApproxDP P DPTheory.EdgeGraph.EdgeAdj 0 0 →
    1 ≤ (P DPTheory.EdgeGraph.pairGraph).real {z | z ≠ 2} + (P ∅).real {z | z ≠ 0}
```

### `DPTheory.EdgeGraph.density_witness` (`theorem`, L1332)

```lean
theorem DPTheory.EdgeGraph.density_witness :
DPTheory.ProbPureDP (DPTheory.EdgeGraph.denseRelease 960) DPTheory.EdgeGraph.EdgeAdj 960 ∧
  DPTheory.EdgeGraph.density DPTheory.EdgeGraph.lone Finset.univ = 1 / 4 ∧
    DPTheory.EdgeGraph.density DPTheory.EdgeGraph.lone ∅ = 0 ∧
      (DPTheory.EdgeGraph.denseRelease 960 DPTheory.EdgeGraph.lone)
          {S | DPTheory.EdgeGraph.density DPTheory.EdgeGraph.lone S ≤ 1 / 3} ≤
        ENNReal.ofReal (8 / 21)
```

### `DPTheory.EdgeGraph.density_lower_witness` (`theorem`, L1359)

```lean
theorem DPTheory.EdgeGraph.density_lower_witness :
∀ {M : DPTheory.EdgeGraph.Graph 9 → MeasureTheory.Measure (DPTheory.EdgeGraph.Vertices 9)} {β : ℝ},
  DPTheory.ProbApproxDP M DPTheory.EdgeGraph.EdgeAdj 0 0 →
    (∀ (G : DPTheory.EdgeGraph.Graph 9) (S : DPTheory.EdgeGraph.Vertices 9),
        Finset.Nonempty S →
          DPTheory.EdgeGraph.density G S - β ≤
            ∫ (U : DPTheory.EdgeGraph.Vertices 9), DPTheory.EdgeGraph.density G U ∂M G) →
      3 / 8 ≤ β
```

### `DPTheory.EdgeGraph.spectral_witness` (`theorem`, L1369)

```lean
theorem DPTheory.EdgeGraph.spectral_witness :
DPTheory.ProbApproxDP
    (DPTheory.EdgeGraph.degreeRelease 40 DPTheory.EdgeGraph.spectral_witness._proof_1)
    DPTheory.EdgeGraph.EdgeAdj 40 0 ∧
  DPTheory.EdgeGraph.lap DPTheory.EdgeGraph.single (DPTheory.EdgeGraph.cutVec {0}) = 1 ∧
    (DPTheory.EdgeGraph.degreeRelease 40 DPTheory.EdgeGraph.spectral_witness._proof_1
          DPTheory.EdgeGraph.single)
        {z | ¬DPTheory.EdgeGraph.SpectralOK DPTheory.EdgeGraph.single z 0} ≤
      ENNReal.ofReal (4 / 21)
```

### `DPTheory.EdgeGraph.kernel_witness` (`theorem`, L1430)

```lean
theorem DPTheory.EdgeGraph.kernel_witness :
∀ {P : DPTheory.EdgeGraph.Graph 4 → MeasureTheory.Measure (DPTheory.EdgeGraph.Graph 4)},
  DPTheory.ProbApproxDP P DPTheory.EdgeGraph.EdgeAdj 0 0 →
    ∀ (out : DPTheory.EdgeGraph.Graph 4 → DPTheory.EdgeGraph.Graph 4),
      (∀ (y : DPTheory.EdgeGraph.Graph 4), DPTheory.EdgeGraph.IsMatching (out y)) →
        DPTheory.EdgeGraph.lone ∈ DPTheory.EdgeGraph.matchings 4 1 ∧
          ∑ G ∈ DPTheory.EdgeGraph.matchings 4 1,
              ∫ (y : DPTheory.EdgeGraph.Graph 4), DPTheory.EdgeGraph.overlap G (out y) ∂P G ≤
            ↑(DPTheory.EdgeGraph.matchings 4 1).card * (1 / 3)
```

### `DPTheory.EdgeGraph.star_witness` (`theorem`, L1440)

```lean
theorem DPTheory.EdgeGraph.star_witness :
∀ {Ω : Type} [inst : MeasurableSpace Ω] {P : DPTheory.EdgeGraph.Graph 8 → MeasureTheory.Measure Ω},
  DPTheory.ProbApproxDP P DPTheory.EdgeGraph.EdgeAdj (1 / 3) 0 →
    ∀ (Q : Ω → DPTheory.EdgeGraph.Vec 8 → ℝ),
      (∀ (x : DPTheory.EdgeGraph.Vec 8), Measurable fun y => Q y x) →
        ∀ (b : ℝ),
          (∀ (G : DPTheory.EdgeGraph.Graph 8),
              DPTheory.EdgeGraph.Sparse G 3 →
                ENNReal.ofReal (1 / 2) ≤
                  (P G)
                    {y |
                      ∀ (x : DPTheory.EdgeGraph.Vec 8),
                        |Q y x - DPTheory.EdgeGraph.lap G x| ≤ b * DPTheory.EdgeGraph.energy x}) →
            3 / 4 < b
```

### `DPTheory.EdgeGraph.cut_witness` (`theorem`, L1887)

```lean
theorem DPTheory.EdgeGraph.cut_witness :
∀ {Ω : Type} [inst : MeasurableSpace Ω] {M : DPTheory.EdgeGraph.Graph 4 → MeasureTheory.Measure Ω}
  {β : ℝ},
  DPTheory.ProbApproxDP M DPTheory.EdgeGraph.EdgeAdj 0 0 →
    ∀ (Q : Ω → DPTheory.EdgeGraph.Oracle 4),
      (∀ (S : DPTheory.EdgeGraph.Vertices 4), Measurable fun y => Q y S) →
        (∀ (X : DPTheory.EdgeGraph.Graph 4),
            DPTheory.EdgeGraph.IsMatching X →
              MeasureTheory.Integrable (fun y => DPTheory.EdgeGraph.cutLoss 0 (Q y) X) (M X) ∧
                ∫ (y : Ω), DPTheory.EdgeGraph.cutLoss 0 (Q y) X ∂M X ≤ β) →
          1 / 4 ≤ β
```

### `DPTheory.EdgeGraph.planted_witness` (`theorem`, L1897)

```lean
theorem DPTheory.EdgeGraph.planted_witness :
∀ {Ω : Type} [inst : MeasurableSpace Ω] {M : DPTheory.EdgeGraph.Graph 5 → MeasureTheory.Measure Ω}
  {β : ℝ},
  DPTheory.ProbApproxDP M DPTheory.EdgeGraph.EdgeAdj 0 0 →
    ∀ (L : Ω → DPTheory.EdgeGraph.Vec 5 → DPTheory.EdgeGraph.Vec 5),
      (∀ (x : DPTheory.EdgeGraph.Vec 5) (v : Fin 5), Measurable fun y => L y x v) →
        (∀ (G : DPTheory.EdgeGraph.Graph 5),
            DPTheory.EdgeGraph.Sparse G 4 →
              ∃ B,
                MeasureTheory.Integrable B (M G) ∧
                  ∫ (y : Ω), B y ∂M G ≤ β ∧
                    ∀ (y : Ω), DPTheory.EdgeGraph.OperatorOK G (L y) (B y)) →
          1 ≤ β
```

### `DPTheory.EdgeGraph.padded_witness` (`theorem`, L2204)

```lean
theorem DPTheory.EdgeGraph.padded_witness :
∀ {Ω : Type} [inst : MeasurableSpace Ω]
  {M : DPTheory.EdgeGraph.Padded 16 120 → MeasureTheory.Measure Ω},
  DPTheory.ProbApproxDP M DPTheory.EdgeGraph.PadAdj 1 (1 / 100) →
    ∀ (readout : Ω → Fin 120 → ℝ),
      (∀ (t : Fin 120), Measurable fun y => readout y t) →
        (∀ (x : DPTheory.EdgeGraph.Padded 16 120),
            MeasureTheory.Integrable (fun y => DPTheory.EdgeGraph.pathSquare x (readout y)) (M x)) →
          ∃ x, 3 / 4 < √(∫ (y : Ω), DPTheory.EdgeGraph.pathSquare x (readout y) ∂M x)
```

## 4. Negative-Control / Anti-Gaming Theorems (5)

### `DPTheory.EdgeGraph.zero_rejected` (`theorem`, L1400)

```lean
theorem DPTheory.EdgeGraph.zero_rejected :
∀ {n : ℕ} (ε δ : ℝ), ¬DPTheory.ProbApproxDP (fun x => 0) DPTheory.EdgeGraph.EdgeAdj ε δ
```

### `DPTheory.EdgeGraph.exact_rejected` (`theorem`, L1406)

```lean
theorem DPTheory.EdgeGraph.exact_rejected :
∀ (ε : ℝ) {δ : ℝ},
  δ < 1 →
    ¬DPTheory.ProbApproxDP (fun G => MeasureTheory.Measure.dirac G) DPTheory.EdgeGraph.EdgeAdj ε δ
```

### `DPTheory.EdgeGraph.input_independent_rejected` (`theorem`, L1411)

```lean
theorem DPTheory.EdgeGraph.input_independent_rejected :
∀ (P : DPTheory.EdgeGraph.Graph 2 → MeasureTheory.Measure (DPTheory.EdgeGraph.Graph 2)),
  (∀ (G : DPTheory.EdgeGraph.Graph 2), MeasureTheory.IsProbabilityMeasure (P G)) →
    (∀ (G H : DPTheory.EdgeGraph.Graph 2), P G = P H) →
      ¬∀ (G : DPTheory.EdgeGraph.Graph 2),
          1 / 2 <
            (P G).real
              {H |
                |DPTheory.EdgeGraph.lap H (DPTheory.EdgeGraph.cutVec {0}) -
                      DPTheory.EdgeGraph.lap G (DPTheory.EdgeGraph.cutVec {0})| <
                  1 / 2}
```

### `DPTheory.EdgeGraph.saturated_counterexample` (`theorem`, L1972)

```lean
theorem DPTheory.EdgeGraph.saturated_counterexample :
∀ {n : ℕ},
  16 ≤ n →
    ∃ T,
      8 ≤ T ∧
        Nonempty (DPTheory.EdgeGraph.Insertions n T) ∧
          DPTheory.ProbApproxDP DPTheory.EdgeGraph.pathRelease DPTheory.EdgeGraph.Replacement 1 0 ∧
            (∀ (x y : DPTheory.EdgeGraph.Insertions n T) (t : Fin T),
                (∀ i ≤ t, x i = y i) →
                  DPTheory.EdgeGraph.exactPath x t = DPTheory.EdgeGraph.exactPath y t) ∧
              ∀ (x : DPTheory.EdgeGraph.Insertions n T), DPTheory.EdgeGraph.pathRMS x = 0
```

### `DPTheory.EdgeGraph.padded_exact_rejected` (`theorem`, L2216)

```lean
theorem DPTheory.EdgeGraph.padded_exact_rejected :
∀ {ε δ : ℝ},
  δ < 1 →
    Fintype.card (DPTheory.EdgeGraph.Edge 16) = 120 ∧
      ¬DPTheory.ProbApproxDP (fun x => MeasureTheory.Measure.dirac (DPTheory.EdgeGraph.padPath x))
          DPTheory.EdgeGraph.PadAdj ε δ
```

## 5. Index of Remaining Public Declarations (146)

| Line | Kind | Declaration |
|---:|---|---|
| L98 | `theorem` | `DPTheory.EdgeGraph.EdgeAdj.symm` |
| L102 | `theorem` | `DPTheory.EdgeGraph.chain_empty` |
| L115 | `theorem` | `DPTheory.EdgeGraph.filter_sens` |
| L142 | `theorem` | `DPTheory.EdgeGraph.nu_ge` |
| L147 | `theorem` | `DPTheory.EdgeGraph.nu_le` |
| L154 | `theorem` | `DPTheory.EdgeGraph.nu_insert` |
| L180 | `theorem` | `DPTheory.EdgeGraph.nu_sens` |
| L194 | `theorem` | `DPTheory.EdgeGraph.matching_private` |
| L199 | `theorem` | `DPTheory.EdgeGraph.lap_tail` |
| L206 | `theorem` | `DPTheory.EdgeGraph.matching_utility` |
| L214 | `theorem` | `DPTheory.EdgeGraph.instNonemptyLayer` |
| L219 | `theorem` | `DPTheory.EdgeGraph.layer_card` |
| L225 | `theorem` | `DPTheory.EdgeGraph.edges_sens` |
| L230 | `theorem` | `DPTheory.EdgeGraph.density_sens` |
| L246 | `theorem` | `DPTheory.EdgeGraph.best_sens` |
| L264 | `theorem` | `DPTheory.EdgeGraph.dense_private` |
| L273 | `theorem` | `DPTheory.EdgeGraph.density_le_opt` |
| L282 | `theorem` | `DPTheory.EdgeGraph.within_count` |
| L313 | `theorem` | `DPTheory.EdgeGraph.within_tail` |
| L322 | `theorem` | `DPTheory.EdgeGraph.bind_failure` |
| L339 | `theorem` | `DPTheory.EdgeGraph.dense_utility` |
| L359 | `theorem` | `DPTheory.EdgeGraph.instIsProbabilityMeasureIntMarginal` |
| L365 | `theorem` | `DPTheory.EdgeGraph.instIsProbabilityMeasureForallFinIntDegreeRelease` |
| L368 | `theorem` | `DPTheory.EdgeGraph.degree_private` |
| L397 | `theorem` | `DPTheory.EdgeGraph.degree_tail` |
| L419 | `theorem` | `DPTheory.EdgeGraph.deg_nn` |
| L423 | `theorem` | `DPTheory.EdgeGraph.diag_eq` |
| L456 | `theorem` | `DPTheory.EdgeGraph.loads` |
| L475 | `theorem` | `DPTheory.EdgeGraph.load_energy` |
| L487 | `theorem` | `DPTheory.EdgeGraph.adjacency_bound` |
| L511 | `theorem` | `DPTheory.EdgeGraph.avg_id` |
| L514 | `theorem` | `DPTheory.EdgeGraph.center_sum` |
| L517 | `theorem` | `DPTheory.EdgeGraph.center_energy` |
| L525 | `theorem` | `DPTheory.EdgeGraph.center_lap` |
| L528 | `theorem` | `DPTheory.EdgeGraph.degreeSum_weights` |
| L545 | `theorem` | `DPTheory.EdgeGraph.avg_le` |
| L549 | `theorem` | `DPTheory.EdgeGraph.deg_avg_bound` |
| L560 | `theorem` | `DPTheory.EdgeGraph.degreeSum_noise` |
| L588 | `theorem` | `DPTheory.EdgeGraph.diag_bound` |
| L593 | `def` | `DPTheory.EdgeGraph.bias` |
| L596 | `theorem` | `DPTheory.EdgeGraph.degreeSum_bias` |
| L627 | `theorem` | `DPTheory.EdgeGraph.SpectralOK.cuts` |
| L632 | `theorem` | `DPTheory.EdgeGraph.spectral_utility` |
| L653 | `theorem` | `DPTheory.EdgeGraph.mem_clique` |
| L656 | `theorem` | `DPTheory.EdgeGraph.clique_mono` |
| L659 | `def` | `DPTheory.EdgeGraph.other` |
| L661 | `theorem` | `DPTheory.EdgeGraph.clique_diff` |
| L681 | `theorem` | `DPTheory.EdgeGraph.clique_size` |
| L692 | `theorem` | `DPTheory.EdgeGraph.chain_sub` |
| L705 | `theorem` | `DPTheory.EdgeGraph.share_range` |
| L713 | `theorem` | `DPTheory.EdgeGraph.share_sum` |
| L719 | `theorem` | `DPTheory.EdgeGraph.density_share` |
| L738 | `def` | `DPTheory.EdgeGraph.extSet` |
| L741 | `theorem` | `DPTheory.EdgeGraph.deletion_sum` |
| L760 | `theorem` | `DPTheory.EdgeGraph.deletion_bound` |
| L773 | `theorem` | `DPTheory.EdgeGraph.share_integral` |
| L788 | `def` | `DPTheory.EdgeGraph.layers` |
| L790 | `theorem` | `DPTheory.EdgeGraph.layer_ext` |
| L816 | `theorem` | `DPTheory.EdgeGraph.one_vertex_removal` |
| L883 | `def` | `DPTheory.EdgeGraph.free` |
| L885 | `theorem` | `DPTheory.EdgeGraph.degree_insert` |
| L894 | `theorem` | `DPTheory.EdgeGraph.inc_iff` |
| L911 | `theorem` | `DPTheory.EdgeGraph.free_size` |
| L930 | `theorem` | `DPTheory.EdgeGraph.mem_matchings` |
| L933 | `theorem` | `DPTheory.EdgeGraph.matching_ext` |
| L953 | `theorem` | `DPTheory.EdgeGraph.inside_bound` |
| L1051 | `def` | `DPTheory.EdgeGraph.star` |
| L1053 | `theorem` | `DPTheory.EdgeGraph.star_pair` |
| L1060 | `theorem` | `DPTheory.EdgeGraph.star_forest` |
| L1081 | `theorem` | `DPTheory.EdgeGraph.degree_le_edges` |
| L1084 | `theorem` | `DPTheory.EdgeGraph.star_center` |
| L1092 | `theorem` | `DPTheory.EdgeGraph.star_leaf` |
| L1107 | `theorem` | `DPTheory.EdgeGraph.singleton_cut` |
| L1119 | `theorem` | `DPTheory.EdgeGraph.stars_exist` |
| L1190 | `theorem` | `DPTheory.EdgeGraph.bit_gap_general` |
| L1208 | `theorem` | `DPTheory.EdgeGraph.bit_gap` |
| L1234 | `theorem` | `DPTheory.EdgeGraph.matching_lower` |
| L1267 | `theorem` | `DPTheory.EdgeGraph.relax` |
| L1271 | `theorem` | `DPTheory.EdgeGraph.dense_log` |
| L1286 | `theorem` | `DPTheory.EdgeGraph.lap_exact` |
| L1310 | `theorem` | `DPTheory.EdgeGraph.pair_nu` |
| L1457 | `theorem` | `DPTheory.EdgeGraph.cube_split` |
| L1474 | `theorem` | `DPTheory.EdgeGraph.reverse_chain` |
| L1528 | `theorem` | `DPTheory.EdgeGraph.matching_sub` |
| L1532 | `theorem` | `DPTheory.EdgeGraph.endpoints_unique` |
| L1540 | `def` | `DPTheory.EdgeGraph.leftEnds` |
| L1542 | `theorem` | `DPTheory.EdgeGraph.matching_cut` |
| L1566 | `theorem` | `DPTheory.EdgeGraph.cutLoss_le` |
| L1584 | `theorem` | `DPTheory.EdgeGraph.measurable_minimizer` |
| L1614 | `def` | `DPTheory.EdgeGraph.guess` |
| L1616 | `theorem` | `DPTheory.EdgeGraph.mistakes` |
| L1627 | `theorem` | `DPTheory.EdgeGraph.cut_decode` |
| L1687 | `def` | `DPTheory.EdgeGraph.bip` |
| L1690 | `theorem` | `DPTheory.EdgeGraph.mem_bip` |
| L1695 | `theorem` | `DPTheory.EdgeGraph.bip_arboricity` |
| L1713 | `theorem` | `DPTheory.EdgeGraph.bip_degree` |
| L1734 | `theorem` | `DPTheory.EdgeGraph.bip_chain` |
| L1755 | `theorem` | `DPTheory.EdgeGraph.bip_action` |
| L1782 | `def` | `DPTheory.EdgeGraph.estimate` |
| L1785 | `theorem` | `DPTheory.EdgeGraph.estimate_range` |
| L1789 | `theorem` | `DPTheory.EdgeGraph.estimate_loss` |
| L1809 | `theorem` | `DPTheory.EdgeGraph.planted_error` |
| L1925 | `theorem` | `DPTheory.EdgeGraph.saturated_rigid` |
| L1949 | `theorem` | `DPTheory.EdgeGraph.exactPath_online` |
| L1956 | `theorem` | `DPTheory.EdgeGraph.saturated_private` |
| L1969 | `theorem` | `DPTheory.EdgeGraph.exactPath_zero` |
| L2006 | `theorem` | `DPTheory.EdgeGraph.pad_online` |
| L2014 | `def` | `DPTheory.EdgeGraph.rung` |
| L2017 | `theorem` | `DPTheory.EdgeGraph.rung_inj` |
| L2020 | `def` | `DPTheory.EdgeGraph.silent` |
| L2022 | `def` | `DPTheory.EdgeGraph.burst` |
| L2033 | `theorem` | `DPTheory.EdgeGraph.burst_chain` |
| L2052 | `theorem` | `DPTheory.EdgeGraph.burst_before` |
| L2062 | `theorem` | `DPTheory.EdgeGraph.burst_after` |
| L2249 | `theorem` | `DPTheory.EdgeGraph.column_average` |
| L2285 | `theorem` | `DPTheory.EdgeGraph.column_chain` |
| L2324 | `theorem` | `DPTheory.EdgeGraph.token_range` |
| L2333 | `theorem` | `DPTheory.EdgeGraph.token_sum` |
| L2339 | `theorem` | `DPTheory.EdgeGraph.staircase_density` |
| L2414 | `def` | `DPTheory.EdgeGraph.tall` |
| L2418 | `def` | `DPTheory.EdgeGraph.fraction` |
| L2421 | `theorem` | `DPTheory.EdgeGraph.staircase_opt` |
| L2451 | `def` | `DPTheory.EdgeGraph.reward` |
| L2454 | `theorem` | `DPTheory.EdgeGraph.fraction_compl` |
| L2460 | `theorem` | `DPTheory.EdgeGraph.reward_nn` |
| L2468 | `theorem` | `DPTheory.EdgeGraph.reward_charge` |
| L2506 | `theorem` | `DPTheory.EdgeGraph.fraction_average` |
| L2655 | `theorem` | `DPTheory.EdgeGraph.matching_exact_tail` |
| L2662 | `theorem` | `DPTheory.EdgeGraph.saturated_contrast` |
| L2673 | `theorem` | `DPTheory.EdgeGraph.nu_sdiff` |
| L2687 | `theorem` | `DPTheory.EdgeGraph.pad_sensitivity` |
| L2705 | `theorem` | `DPTheory.EdgeGraph.pad_drift` |
| L2733 | `theorem` | `DPTheory.EdgeGraph.instIsProbabilityMeasureIntCheckLaw` |
| L2739 | `theorem` | `DPTheory.EdgeGraph.checkpoint_private` |
| L2746 | `theorem` | `DPTheory.EdgeGraph.checkpoint_utility` |
| L2777 | `theorem` | `DPTheory.EdgeGraph.layer_entropy` |
| L2801 | `theorem` | `DPTheory.EdgeGraph.grid_size` |
| L2812 | `theorem` | `DPTheory.EdgeGraph.grid_private` |
| L2824 | `theorem` | `DPTheory.EdgeGraph.grid_round` |
| L2868 | `theorem` | `DPTheory.EdgeGraph.grid_log` |
| L2920 | `def` | `DPTheory.EdgeGraph.nextLevel` |
| L2922 | `def` | `DPTheory.EdgeGraph.advance` |
| L2927 | `def` | `DPTheory.EdgeGraph.hybridLevel` |
| L2931 | `theorem` | `DPTheory.EdgeGraph.hybrid_succ` |
| L2938 | `theorem` | `DPTheory.EdgeGraph.advance_invariant` |
| L2949 | `theorem` | `DPTheory.EdgeGraph.hybrid_utility` |
