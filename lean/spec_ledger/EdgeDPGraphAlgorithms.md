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
| Headline Transitive Local Defs Included | 87 / 87 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 10 |
| Negative-Control / Anti-Gaming Theorems | 5 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (89)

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

### `DPTheory.EdgeGraph.bias` (`def`, L593)

```lean
def DPTheory.EdgeGraph.bias :
ℕ → ℕ → ℝ
:=
fun a D => min (2 * ↑D) (min (2 * ↑a) ↑D + 2 * √(↑a * ↑D))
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

### `DPTheory.EdgeGraph.extSet` (`def`, L738)

```lean
def DPTheory.EdgeGraph.extSet :
{α : Type} → [DecidableEq α] → [Fintype α] → Finset (Finset α) → Finset α → Finset α
:=
fun {α} [DecidableEq α] [Fintype α] A U => {v | v ∉ U ∧ insert v U ∈ A}
```

### `DPTheory.EdgeGraph.slack` (`def`, L771)

```lean
def DPTheory.EdgeGraph.slack :
ℕ → ℝ → ℝ → ℝ
:=
fun k ε δ => (∑ j ∈ Finset.range k, Real.exp (↑j * ε)) * δ
```

### `DPTheory.EdgeGraph.layers` (`def`, L788)

```lean
def DPTheory.EdgeGraph.layers :
(n : ℕ) → ℕ → Finset (Finset (Fin n))
:=
fun n k => Finset.powersetCard k Finset.univ
```

### `DPTheory.EdgeGraph.free` (`def`, L883)

```lean
def DPTheory.EdgeGraph.free :
{n : ℕ} → DPTheory.EdgeGraph.Graph n → Finset (Fin n)
:=
fun {n} G => {v | DPTheory.EdgeGraph.degree G v = 0}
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

### `DPTheory.EdgeGraph.star` (`def`, L1051)

```lean
def DPTheory.EdgeGraph.star :
{n : ℕ} → Fin n → DPTheory.EdgeGraph.Vertices n → DPTheory.EdgeGraph.Graph n
:=
fun {n} v T => DPTheory.EdgeGraph.clique (insert v T) \ DPTheory.EdgeGraph.clique T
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

### `DPTheory.EdgeGraph.leftEnds` (`def`, L1540)

```lean
def DPTheory.EdgeGraph.leftEnds :
{n : ℕ} → DPTheory.EdgeGraph.Graph n → Finset (Fin n)
:=
fun {n} G => Finset.image (fun e => (↑e).1) G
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

### `DPTheory.EdgeGraph.guess` (`def`, L1614)

```lean
def DPTheory.EdgeGraph.guess :
{n : ℕ} → DPTheory.EdgeGraph.Graph n → DPTheory.EdgeGraph.Edge n → ℝ
:=
fun {n} Y e => if e ∈ Y then 1 else 0
```

### `DPTheory.EdgeGraph.bip` (`def`, L1687)

```lean
def DPTheory.EdgeGraph.bip :
{n : ℕ} → DPTheory.EdgeGraph.Vertices n → DPTheory.EdgeGraph.Vertices n → DPTheory.EdgeGraph.Graph n
:=
fun {n} C X => {e | (↑e).1 ∈ C ∧ (↑e).2 ∈ X}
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

### `DPTheory.EdgeGraph.estimate` (`def`, L1782)

```lean
def DPTheory.EdgeGraph.estimate :
{n : ℕ} → DPTheory.EdgeGraph.Vertices n → DPTheory.EdgeGraph.Vec n → Fin n → ℝ
:=
fun {n} C z v => min 1 (max 0 (-z v / ↑(Finset.card C)))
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

### `DPTheory.EdgeGraph.rung` (`def`, L2014)

```lean
def DPTheory.EdgeGraph.rung :
{n r : ℕ} → 2 * r ≤ n → Fin r → DPTheory.EdgeGraph.Edge n
:=
fun {n r} hn i => ⟨(⟨↑i, ⋯⟩, ⟨r + ↑i, ⋯⟩), ⋯⟩
```

### `DPTheory.EdgeGraph.silent` (`def`, L2020)

```lean
def DPTheory.EdgeGraph.silent :
(n T : ℕ) → DPTheory.EdgeGraph.Padded n T
:=
fun n T => ⟨fun x => none, ⋯⟩
```

### `DPTheory.EdgeGraph.burst` (`def`, L2022)

```lean
def DPTheory.EdgeGraph.burst :
{n T r : ℕ} → 2 * r ≤ n → ℕ → ℕ → DPTheory.EdgeGraph.Padded n T
:=
fun {n T r} hn a k =>
  ⟨fun t =>
    if h : a ≤ ↑t ∧ ↑t < a + k ∧ ↑t < a + r then some (DPTheory.EdgeGraph.rung hn ⟨↑t - a, ⋯⟩)
    else none,
    ⋯⟩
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

### `DPTheory.EdgeGraph.tall` (`def`, L2414)

```lean
def DPTheory.EdgeGraph.tall :
{n L : ℕ} → ℕ → DPTheory.EdgeGraph.Heights n L → DPTheory.EdgeGraph.Vertices n
:=
fun {n L} b x => {v | b * L ≤ ↑v ∧ x v = Fin.last L}
```

### `DPTheory.EdgeGraph.fraction` (`def`, L2418)

```lean
def DPTheory.EdgeGraph.fraction :
{n L : ℕ} → ℕ → DPTheory.EdgeGraph.Heights n L → ℝ
:=
fun {n L} b x =>
  ↑(Finset.card (DPTheory.EdgeGraph.tall b x)) /
    (↑(b * L) + ↑(Finset.card (DPTheory.EdgeGraph.tall b x)))
```

### `DPTheory.EdgeGraph.reward` (`def`, L2451)

```lean
def DPTheory.EdgeGraph.reward :
{n L : ℕ} → ℕ → Fin n → DPTheory.EdgeGraph.Heights n L → ℝ
:=
fun {n L} b v x =>
  if v ∈ DPTheory.EdgeGraph.tall b x then 1 - DPTheory.EdgeGraph.fraction b x else 0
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

### `DPTheory.EdgeGraph.nextLevel` (`def`, L2920)

```lean
def DPTheory.EdgeGraph.nextLevel :
ℝ → ℝ → ℝ → ℝ
:=
fun E γ a => a + max (2 * E + 2) (γ * a)
```

### `DPTheory.EdgeGraph.advance` (`def`, L2922)

```lean
def DPTheory.EdgeGraph.advance :
ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
:=
fun E γ a u z =>
  if DPTheory.EdgeGraph.nextLevel E γ a ≤ u + z then DPTheory.EdgeGraph.nextLevel E γ a else a
```

### `DPTheory.EdgeGraph.hybridLevel` (`def`, L2927)

```lean
def DPTheory.EdgeGraph.hybridLevel :
{n T : ℕ} → DPTheory.EdgeGraph.Padded n T → ℝ → ℝ → (Fin T → ℝ) → ℕ → ℝ
:=
fun {n T} x E γ z t =>
  Nat.rec 0
    (fun t a =>
      if h : t < T then
        DPTheory.EdgeGraph.advance E γ a (↑(DPTheory.EdgeGraph.padPath x ⟨t, h⟩)) (z ⟨t, h⟩)
      else 0)
    t
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (147)

### `DPTheory.EdgeGraph.EdgeAdj.symm` (`theorem`, L98)

```lean
theorem DPTheory.EdgeGraph.EdgeAdj.symm :
∀ {n : ℕ} {G H : DPTheory.EdgeGraph.Graph n},
  DPTheory.EdgeGraph.EdgeAdj G H → DPTheory.EdgeGraph.EdgeAdj H G
```

### `DPTheory.EdgeGraph.chain_empty` (`theorem`, L102)

```lean
theorem DPTheory.EdgeGraph.chain_empty :
∀ {n : ℕ} (G : DPTheory.EdgeGraph.Graph n),
  DPTheory.AdjChain DPTheory.EdgeGraph.EdgeAdj (Finset.card G) G ∅
```

### `DPTheory.EdgeGraph.filter_sens` (`theorem`, L115)

```lean
theorem DPTheory.EdgeGraph.filter_sens :
∀ {n : ℕ} (G H : DPTheory.EdgeGraph.Graph n),
  DPTheory.EdgeGraph.EdgeAdj G H →
    ∀ (p : DPTheory.EdgeGraph.Edge n → Prop) [inst : DecidablePred p],
      |↑(Finset.filter p G).card - ↑(Finset.filter p H).card| ≤ 1
```

### `DPTheory.EdgeGraph.nu_ge` (`theorem`, L142)

```lean
theorem DPTheory.EdgeGraph.nu_ge :
∀ {n : ℕ} {G H : DPTheory.EdgeGraph.Graph n},
  H ⊆ G → DPTheory.EdgeGraph.IsMatching H → Finset.card H ≤ DPTheory.EdgeGraph.nu G
```

### `DPTheory.EdgeGraph.nu_le` (`theorem`, L147)

```lean
theorem DPTheory.EdgeGraph.nu_le :
∀ {n : ℕ} (G : DPTheory.EdgeGraph.Graph n), DPTheory.EdgeGraph.nu G ≤ Finset.card G
```

### `DPTheory.EdgeGraph.nu_insert` (`theorem`, L154)

```lean
theorem DPTheory.EdgeGraph.nu_insert :
∀ {n : ℕ} (G : DPTheory.EdgeGraph.Graph n) (e : DPTheory.EdgeGraph.Edge n),
  DPTheory.EdgeGraph.nu G ≤ DPTheory.EdgeGraph.nu (insert e G) ∧
    DPTheory.EdgeGraph.nu (insert e G) ≤ DPTheory.EdgeGraph.nu G + 1
```

### `DPTheory.EdgeGraph.nu_sens` (`theorem`, L180)

```lean
theorem DPTheory.EdgeGraph.nu_sens :
∀ {n : ℕ} (G H : DPTheory.EdgeGraph.Graph n),
  DPTheory.EdgeGraph.EdgeAdj G H → |↑(DPTheory.EdgeGraph.nu G) - ↑(DPTheory.EdgeGraph.nu H)| ≤ 1
```

### `DPTheory.EdgeGraph.matching_private` (`theorem`, L194)

```lean
theorem DPTheory.EdgeGraph.matching_private :
∀ {n : ℕ} {ε : ℝ} (hε : 0 < ε),
  DPTheory.ProbPureDP (DPTheory.EdgeGraph.matchingRelease ε hε) DPTheory.EdgeGraph.EdgeAdj ε
```

### `DPTheory.EdgeGraph.lap_tail` (`theorem`, L199)

```lean
theorem DPTheory.EdgeGraph.lap_tail :
∀ {α : Type} (q : α → ℤ) (x : α) {ε : ℝ} (hε : 0 < ε) (t : ℕ),
  (DPTheory.discLapMech q 1 DPTheory.EdgeGraph.matchingRelease._proof_1 ε hε x).toMeasure
      {z | ↑t < |z - q x|} ≤
    ENNReal.ofReal (Real.exp (-ε * ↑t))
```

### `DPTheory.EdgeGraph.matching_utility` (`theorem`, L206)

```lean
theorem DPTheory.EdgeGraph.matching_utility :
∀ {n : ℕ} {ε : ℝ} (hε : 0 < ε) (G : DPTheory.EdgeGraph.Graph n) (t : ℕ),
  (DPTheory.EdgeGraph.matchingRelease ε hε G) {z | ↑t < |z - ↑(DPTheory.EdgeGraph.nu G)|} ≤
    ENNReal.ofReal (Real.exp (-ε * ↑t))
```

### `DPTheory.EdgeGraph.instNonemptyLayer` (`theorem`, L214)

```lean
theorem DPTheory.EdgeGraph.instNonemptyLayer :
∀ {n : ℕ} (i : Fin n), Nonempty (DPTheory.EdgeGraph.Layer i)
```

### `DPTheory.EdgeGraph.layer_card` (`theorem`, L219)

```lean
theorem DPTheory.EdgeGraph.layer_card :
∀ {n : ℕ} {i : Fin n} (S : DPTheory.EdgeGraph.Layer i), (↑S).card = ↑i + 1
```

### `DPTheory.EdgeGraph.edges_sens` (`theorem`, L225)

```lean
theorem DPTheory.EdgeGraph.edges_sens :
∀ {n : ℕ} (i : Fin n) (G H : DPTheory.EdgeGraph.Graph n),
  DPTheory.EdgeGraph.EdgeAdj G H →
    ∀ (S : DPTheory.EdgeGraph.Layer i),
      |DPTheory.EdgeGraph.edgesAt i G S - DPTheory.EdgeGraph.edgesAt i H S| ≤ 1
```

### `DPTheory.EdgeGraph.density_sens` (`theorem`, L230)

```lean
theorem DPTheory.EdgeGraph.density_sens :
∀ {n : ℕ} (G H : DPTheory.EdgeGraph.Graph n),
  DPTheory.EdgeGraph.EdgeAdj G H →
    ∀ (S : DPTheory.EdgeGraph.Vertices n),
      |DPTheory.EdgeGraph.density G S - DPTheory.EdgeGraph.density H S| ≤ 1 / 2
```

### `DPTheory.EdgeGraph.best_sens` (`theorem`, L246)

```lean
theorem DPTheory.EdgeGraph.best_sens :
∀ {n : ℕ} (G H : DPTheory.EdgeGraph.Graph n),
  DPTheory.EdgeGraph.EdgeAdj G H →
    ∀ (i : Fin n), |DPTheory.EdgeGraph.best G i - DPTheory.EdgeGraph.best H i| ≤ 1 / 2
```

### `DPTheory.EdgeGraph.dense_private` (`theorem`, L264)

```lean
theorem DPTheory.EdgeGraph.dense_private :
∀ {n : ℕ} [inst : NeZero n] {ε : ℝ},
  0 ≤ ε → DPTheory.ProbPureDP (DPTheory.EdgeGraph.denseRelease ε) DPTheory.EdgeGraph.EdgeAdj ε
```

### `DPTheory.EdgeGraph.density_le_opt` (`theorem`, L273)

```lean
theorem DPTheory.EdgeGraph.density_le_opt :
∀ {n : ℕ} [inst : NeZero n] (G : DPTheory.EdgeGraph.Graph n) (S : DPTheory.EdgeGraph.Vertices n),
  Finset.Nonempty S → DPTheory.EdgeGraph.density G S ≤ DPTheory.optScore DPTheory.EdgeGraph.best G
```

### `DPTheory.EdgeGraph.within_count` (`theorem`, L282)

```lean
theorem DPTheory.EdgeGraph.within_count :
∀ {n : ℕ} {ε : ℝ},
  0 ≤ ε →
    ∀ (G : DPTheory.EdgeGraph.Graph n) (i : Fin n) (b : ℝ) {C : ℝ},
      0 ≤ C →
        ↑(Fintype.card (DPTheory.EdgeGraph.Layer i)) ≤ C ^ (↑i + 1) →
          C * Real.exp (-(ε * b / 4)) ≤ 1 →
            (DPTheory.EdgeGraph.within ε G i).toMeasure
                {S | S = ∅ ∨ DPTheory.EdgeGraph.density G S ≤ DPTheory.EdgeGraph.best G i - b} ≤
              ENNReal.ofReal (C * Real.exp (-(ε * b / 4)))
```

### `DPTheory.EdgeGraph.within_tail` (`theorem`, L313)

```lean
theorem DPTheory.EdgeGraph.within_tail :
∀ {n : ℕ} {ε : ℝ},
  0 ≤ ε →
    ∀ (G : DPTheory.EdgeGraph.Graph n) (i : Fin n) (b : ℝ),
      ↑n * Real.exp (-(ε * b / 4)) ≤ 1 →
        (DPTheory.EdgeGraph.within ε G i).toMeasure
            {S | S = ∅ ∨ DPTheory.EdgeGraph.density G S ≤ DPTheory.EdgeGraph.best G i - b} ≤
          ENNReal.ofReal (↑n * Real.exp (-(ε * b / 4)))
```

### `DPTheory.EdgeGraph.bind_failure` (`theorem`, L322)

```lean
theorem DPTheory.EdgeGraph.bind_failure :
∀ {α β : Type} [inst : MeasurableSpace α] [inst_1 : MeasurableSpace β] [DiscreteMeasurableSpace α]
  [DiscreteMeasurableSpace β] (p : PMF α) (q : α → PMF β) (A : Set α) (B : Set β) (r : ENNReal),
  (∀ i ∉ A, (q i).toMeasure B ≤ r) → (p.bind q).toMeasure B ≤ p.toMeasure A + r
```

### `DPTheory.EdgeGraph.dense_utility` (`theorem`, L339)

```lean
theorem DPTheory.EdgeGraph.dense_utility :
∀ {n : ℕ} [inst : NeZero n] {ε : ℝ},
  0 ≤ ε →
    ∀ (G : DPTheory.EdgeGraph.Graph n) (a b : ℝ),
      ↑n * Real.exp (-(ε * b / 4)) ≤ 1 →
        (DPTheory.EdgeGraph.denseRelease ε G)
            {S |
              S = ∅ ∨
                DPTheory.EdgeGraph.density G S ≤
                  DPTheory.optScore DPTheory.EdgeGraph.best G - (a + b)} ≤
          ENNReal.ofReal (↑n * Real.exp (-(ε * a / 2))) +
            ENNReal.ofReal (↑n * Real.exp (-(ε * b / 4)))
```

### `DPTheory.EdgeGraph.instIsProbabilityMeasureIntMarginal` (`theorem`, L359)

```lean
theorem DPTheory.EdgeGraph.instIsProbabilityMeasureIntMarginal :
∀ {n : ℕ} {ε : ℝ} (hε : 0 < ε) (v : Fin n) (G : DPTheory.EdgeGraph.Graph n),
  MeasureTheory.IsProbabilityMeasure (DPTheory.EdgeGraph.marginal ε hε v G)
```

### `DPTheory.EdgeGraph.instIsProbabilityMeasureForallFinIntDegreeRelease` (`theorem`, L365)

```lean
theorem DPTheory.EdgeGraph.instIsProbabilityMeasureForallFinIntDegreeRelease :
∀ {n : ℕ} {ε : ℝ} (hε : 0 < ε) (G : DPTheory.EdgeGraph.Graph n),
  MeasureTheory.IsProbabilityMeasure (DPTheory.EdgeGraph.degreeRelease ε hε G)
```

### `DPTheory.EdgeGraph.degree_private` (`theorem`, L368)

```lean
theorem DPTheory.EdgeGraph.degree_private :
∀ {n : ℕ} {ε : ℝ} (hε : 0 < ε),
  DPTheory.ProbPureDP (DPTheory.EdgeGraph.degreeRelease ε hε) DPTheory.EdgeGraph.EdgeAdj ε
```

### `DPTheory.EdgeGraph.degree_tail` (`theorem`, L397)

```lean
theorem DPTheory.EdgeGraph.degree_tail :
∀ {n : ℕ} {ε : ℝ} (hε : 0 < ε) (G : DPTheory.EdgeGraph.Graph n) (t : ℕ),
  (DPTheory.EdgeGraph.degreeRelease ε hε G) {z | ∃ v, ↑t < |z v - DPTheory.EdgeGraph.degree G v|} ≤
    ↑n * ENNReal.ofReal (Real.exp (-(ε / 2) * ↑t))
```

### `DPTheory.EdgeGraph.deg_nn` (`theorem`, L419)

```lean
theorem DPTheory.EdgeGraph.deg_nn :
∀ {n : ℕ} (G : DPTheory.EdgeGraph.Graph n) (v : Fin n), 0 ≤ DPTheory.EdgeGraph.deg G v
```

### `DPTheory.EdgeGraph.diag_eq` (`theorem`, L423)

```lean
theorem DPTheory.EdgeGraph.diag_eq :
∀ {n : ℕ} (G : DPTheory.EdgeGraph.Graph n) (x : DPTheory.EdgeGraph.Vec n),
  DPTheory.EdgeGraph.diag (DPTheory.EdgeGraph.deg G) x = ∑ e ∈ G, (x (↑e).1 ^ 2 + x (↑e).2 ^ 2)
```

### `DPTheory.EdgeGraph.loads` (`theorem`, L456)

```lean
theorem DPTheory.EdgeGraph.loads :
∀ {n : ℕ} {G : DPTheory.EdgeGraph.Graph n} {a D : ℕ},
  DPTheory.EdgeGraph.ArboricityLE G a →
    DPTheory.EdgeGraph.MaxDegreeLE G D →
      ∃ u w,
        DPTheory.EdgeGraph.Orients G u w ∧
          DPTheory.EdgeGraph.Load G u a ∧ DPTheory.EdgeGraph.Load G w D
```

### `DPTheory.EdgeGraph.load_energy` (`theorem`, L475)

```lean
theorem DPTheory.EdgeGraph.load_energy :
∀ {n : ℕ} {G : DPTheory.EdgeGraph.Graph n} {u : DPTheory.EdgeGraph.Edge n → Fin n} {a : ℕ},
  DPTheory.EdgeGraph.Load G u a →
    ∀ (x : DPTheory.EdgeGraph.Vec n), ∑ e ∈ G, x (u e) ^ 2 ≤ ↑a * DPTheory.EdgeGraph.energy x
```

### `DPTheory.EdgeGraph.adjacency_bound` (`theorem`, L487)

```lean
theorem DPTheory.EdgeGraph.adjacency_bound :
∀ {n : ℕ} {G : DPTheory.EdgeGraph.Graph n} {a D : ℕ},
  DPTheory.EdgeGraph.ArboricityLE G a →
    DPTheory.EdgeGraph.MaxDegreeLE G D →
      ∀ (x : DPTheory.EdgeGraph.Vec n),
        |DPTheory.EdgeGraph.diag (DPTheory.EdgeGraph.deg G) x - DPTheory.EdgeGraph.lap G x| ≤
          2 * √(↑a * ↑D) * DPTheory.EdgeGraph.energy x
```

### `DPTheory.EdgeGraph.avg_id` (`theorem`, L511)

```lean
theorem DPTheory.EdgeGraph.avg_id :
∀ {n : ℕ} [NeZero n] (x : DPTheory.EdgeGraph.Vec n), ↑n * DPTheory.EdgeGraph.avg x = ∑ v, x v
```

### `DPTheory.EdgeGraph.center_sum` (`theorem`, L514)

```lean
theorem DPTheory.EdgeGraph.center_sum :
∀ {n : ℕ} [NeZero n] (x : DPTheory.EdgeGraph.Vec n), ∑ v, DPTheory.EdgeGraph.center x v = 0
```

### `DPTheory.EdgeGraph.center_energy` (`theorem`, L517)

```lean
theorem DPTheory.EdgeGraph.center_energy :
∀ {n : ℕ} [NeZero n] (x : DPTheory.EdgeGraph.Vec n),
  DPTheory.EdgeGraph.energy (DPTheory.EdgeGraph.center x) ≤ DPTheory.EdgeGraph.energy x
```

### `DPTheory.EdgeGraph.center_lap` (`theorem`, L525)

```lean
theorem DPTheory.EdgeGraph.center_lap :
∀ {n : ℕ} (G : DPTheory.EdgeGraph.Graph n) (x : DPTheory.EdgeGraph.Vec n),
  DPTheory.EdgeGraph.lap G (DPTheory.EdgeGraph.center x) = DPTheory.EdgeGraph.lap G x
```

### `DPTheory.EdgeGraph.degreeSum_weights` (`theorem`, L528)

```lean
theorem DPTheory.EdgeGraph.degreeSum_weights :
∀ {n : ℕ} [NeZero n] (d x : DPTheory.EdgeGraph.Vec n),
  DPTheory.EdgeGraph.degreeSum d x = ∑ i, ∑ j, d i / ↑n * (x i - x j) ^ 2
```

### `DPTheory.EdgeGraph.avg_le` (`theorem`, L545)

```lean
theorem DPTheory.EdgeGraph.avg_le :
∀ {n : ℕ} [NeZero n] {d : DPTheory.EdgeGraph.Vec n} {b : ℝ},
  (∀ (v : Fin n), d v ≤ b) → DPTheory.EdgeGraph.avg d ≤ b
```

### `DPTheory.EdgeGraph.deg_avg_bound` (`theorem`, L549)

```lean
theorem DPTheory.EdgeGraph.deg_avg_bound :
∀ {n : ℕ} [NeZero n] {G : DPTheory.EdgeGraph.Graph n} {a D : ℕ},
  DPTheory.EdgeGraph.ArboricityLE G a →
    DPTheory.EdgeGraph.MaxDegreeLE G D →
      DPTheory.EdgeGraph.avg (DPTheory.EdgeGraph.deg G) ≤ min (2 * ↑a) ↑D
```

### `DPTheory.EdgeGraph.degreeSum_noise` (`theorem`, L560)

```lean
theorem DPTheory.EdgeGraph.degreeSum_noise :
∀ {n : ℕ} [NeZero n] {G : DPTheory.EdgeGraph.Graph n} {z : Fin n → ℤ} {t : ℕ},
  (∀ (v : Fin n), |z v - DPTheory.EdgeGraph.degree G v| ≤ ↑t) →
    ∀ (x : DPTheory.EdgeGraph.Vec n),
      |DPTheory.EdgeGraph.degreeSum (DPTheory.EdgeGraph.clipped z) x -
            DPTheory.EdgeGraph.degreeSum (DPTheory.EdgeGraph.deg G) x| ≤
        2 * ↑t * DPTheory.EdgeGraph.energy (DPTheory.EdgeGraph.center x)
```

### `DPTheory.EdgeGraph.diag_bound` (`theorem`, L588)

```lean
theorem DPTheory.EdgeGraph.diag_bound :
∀ {n : ℕ} {d x : DPTheory.EdgeGraph.Vec n} {D : ℕ},
  (∀ (v : Fin n), d v ≤ ↑D) → DPTheory.EdgeGraph.diag d x ≤ ↑D * DPTheory.EdgeGraph.energy x
```

### `DPTheory.EdgeGraph.degreeSum_bias` (`theorem`, L596)

```lean
theorem DPTheory.EdgeGraph.degreeSum_bias :
∀ {n : ℕ} [NeZero n] {G : DPTheory.EdgeGraph.Graph n} {a D : ℕ},
  DPTheory.EdgeGraph.ArboricityLE G a →
    DPTheory.EdgeGraph.MaxDegreeLE G D →
      ∀ (x : DPTheory.EdgeGraph.Vec n),
        |DPTheory.EdgeGraph.degreeSum (DPTheory.EdgeGraph.deg G) x - DPTheory.EdgeGraph.lap G x| ≤
          DPTheory.EdgeGraph.bias a D * DPTheory.EdgeGraph.energy (DPTheory.EdgeGraph.center x)
```

### `DPTheory.EdgeGraph.SpectralOK.cuts` (`theorem`, L627)

```lean
theorem DPTheory.EdgeGraph.SpectralOK.cuts :
∀ {n : ℕ} {G : DPTheory.EdgeGraph.Graph n} {z : Fin n → ℤ} {b : ℝ},
  DPTheory.EdgeGraph.SpectralOK G z b → DPTheory.EdgeGraph.CutOK G z b
```

### `DPTheory.EdgeGraph.spectral_utility` (`theorem`, L632)

```lean
theorem DPTheory.EdgeGraph.spectral_utility :
∀ {n : ℕ} [NeZero n] {ε : ℝ} (hε : 0 < ε) {G : DPTheory.EdgeGraph.Graph n} {a D : ℕ},
  DPTheory.EdgeGraph.ArboricityLE G a →
    DPTheory.EdgeGraph.MaxDegreeLE G D →
      ∀ (t : ℕ),
        (DPTheory.EdgeGraph.degreeRelease ε hε G)
            {z |
              ¬(DPTheory.EdgeGraph.SpectralOK G z (DPTheory.EdgeGraph.bias a D + 2 * ↑t) ∧
                  DPTheory.EdgeGraph.CutOK G z (DPTheory.EdgeGraph.bias a D + 2 * ↑t))} ≤
          ↑n * ENNReal.ofReal (Real.exp (-(ε / 2) * ↑t))
```

### `DPTheory.EdgeGraph.mem_clique` (`theorem`, L653)

```lean
theorem DPTheory.EdgeGraph.mem_clique :
∀ {n : ℕ} {T : DPTheory.EdgeGraph.Vertices n} {e : DPTheory.EdgeGraph.Edge n},
  e ∈ DPTheory.EdgeGraph.clique T ↔ (↑e).1 ∈ T ∧ (↑e).2 ∈ T
```

### `DPTheory.EdgeGraph.clique_mono` (`theorem`, L656)

```lean
theorem DPTheory.EdgeGraph.clique_mono :
∀ {n : ℕ} {T U : DPTheory.EdgeGraph.Vertices n},
  T ⊆ U → DPTheory.EdgeGraph.clique T ⊆ DPTheory.EdgeGraph.clique U
```

### `DPTheory.EdgeGraph.clique_diff` (`theorem`, L661)

```lean
theorem DPTheory.EdgeGraph.clique_diff :
∀ {n : ℕ} (T : DPTheory.EdgeGraph.Vertices n),
  ∀ v ∉ T,
    Finset.card (DPTheory.EdgeGraph.clique (insert v T) \ DPTheory.EdgeGraph.clique T) =
      Finset.card T
```

### `DPTheory.EdgeGraph.clique_size` (`theorem`, L681)

```lean
theorem DPTheory.EdgeGraph.clique_size :
∀ {n : ℕ} (T : DPTheory.EdgeGraph.Vertices n),
  2 * ↑(Finset.card (DPTheory.EdgeGraph.clique T)) = ↑(Finset.card T) * (↑(Finset.card T) - 1)
```

### `DPTheory.EdgeGraph.chain_sub` (`theorem`, L692)

```lean
theorem DPTheory.EdgeGraph.chain_sub :
∀ {n : ℕ} {G H : DPTheory.EdgeGraph.Graph n},
  H ⊆ G → DPTheory.AdjChain DPTheory.EdgeGraph.EdgeAdj (Finset.card (G \ H)) G H
```

### `DPTheory.EdgeGraph.share_range` (`theorem`, L705)

```lean
theorem DPTheory.EdgeGraph.share_range :
∀ {n : ℕ} (v : Fin n) (S : DPTheory.EdgeGraph.Vertices n),
  0 ≤ DPTheory.EdgeGraph.share v S ∧ DPTheory.EdgeGraph.share v S ≤ 1
```

### `DPTheory.EdgeGraph.share_sum` (`theorem`, L713)

```lean
theorem DPTheory.EdgeGraph.share_sum :
∀ {n : ℕ} (T S : DPTheory.EdgeGraph.Vertices n),
  ∑ v ∈ T, DPTheory.EdgeGraph.share v S =
    if 2 ≤ Finset.card S then ↑(Finset.card (T ∩ S)) * (2 / ↑(Finset.card S)) else 0
```

### `DPTheory.EdgeGraph.density_share` (`theorem`, L719)

```lean
theorem DPTheory.EdgeGraph.density_share :
∀ {n : ℕ} (T S : DPTheory.EdgeGraph.Vertices n),
  DPTheory.EdgeGraph.density (DPTheory.EdgeGraph.clique T) S ≤
    (↑(Finset.card T) - 1) / 4 * ∑ v ∈ T, DPTheory.EdgeGraph.share v S
```

### `DPTheory.EdgeGraph.deletion_sum` (`theorem`, L741)

```lean
theorem DPTheory.EdgeGraph.deletion_sum :
∀ {α : Type} [inst : DecidableEq α] [inst_1 : Fintype α] (A : Finset (Finset α))
  (f : Finset α → α → ℝ),
  ∑ T ∈ A, ∑ v ∈ T, f (T.erase v) v = ∑ U, ∑ v ∈ DPTheory.EdgeGraph.extSet A U, f U v
```

### `DPTheory.EdgeGraph.deletion_bound` (`theorem`, L760)

```lean
theorem DPTheory.EdgeGraph.deletion_bound :
∀ {α : Type} [inst : DecidableEq α] [inst_1 : Fintype α] (A : Finset (Finset α))
  (f : Finset α → α → ℝ) (b : ℝ),
  (∀ (U : Finset α),
      (DPTheory.EdgeGraph.extSet A U).Nonempty →
        ∑ v ∈ DPTheory.EdgeGraph.extSet A U, f U v ≤ ↑(DPTheory.EdgeGraph.extSet A U).card * b) →
    ∑ T ∈ A, ∑ v ∈ T, f (T.erase v) v ≤ ∑ T ∈ A, ∑ _v ∈ T, b
```

### `DPTheory.EdgeGraph.share_integral` (`theorem`, L773)

```lean
theorem DPTheory.EdgeGraph.share_integral :
∀ {n : ℕ} (μ : MeasureTheory.Measure (DPTheory.EdgeGraph.Vertices n))
  [MeasureTheory.IsProbabilityMeasure μ] (U : DPTheory.EdgeGraph.Vertices n),
  ∑ v ∈ U, ∫ (S : DPTheory.EdgeGraph.Vertices n), DPTheory.EdgeGraph.share v S ∂μ ≤ 2
```

### `DPTheory.EdgeGraph.layer_ext` (`theorem`, L790)

```lean
theorem DPTheory.EdgeGraph.layer_ext :
∀ {n : ℕ} {U : DPTheory.EdgeGraph.Vertices n} {k : ℕ},
  (DPTheory.EdgeGraph.extSet (DPTheory.EdgeGraph.layers n (k + 1)) U).Nonempty →
    (DPTheory.EdgeGraph.extSet (DPTheory.EdgeGraph.layers n (k + 1)) U).card = n - k
```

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

### `DPTheory.EdgeGraph.one_vertex_removal` (`theorem`, L816)

```lean
theorem DPTheory.EdgeGraph.one_vertex_removal :
∀ {n : ℕ} {M : DPTheory.EdgeGraph.Graph n → MeasureTheory.Measure (DPTheory.EdgeGraph.Vertices n)}
  {ε δ : ℝ},
  DPTheory.ProbApproxDP M DPTheory.EdgeGraph.EdgeAdj ε δ →
    ∀ k < n,
      ∑ T ∈ DPTheory.EdgeGraph.layers n (k + 1),
          ∫ (S : DPTheory.EdgeGraph.Vertices n),
            DPTheory.EdgeGraph.density (DPTheory.EdgeGraph.clique T)
              S ∂M (DPTheory.EdgeGraph.clique T) ≤
        ↑(DPTheory.EdgeGraph.layers n (k + 1)).card *
          ((↑k + 1) * ↑k / 2 * (Real.exp (↑k * ε) / ↑(n - k) + DPTheory.EdgeGraph.slack k ε δ / 2))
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

### `DPTheory.EdgeGraph.degree_insert` (`theorem`, L885)

```lean
theorem DPTheory.EdgeGraph.degree_insert :
∀ {n : ℕ} {G : DPTheory.EdgeGraph.Graph n} {e : DPTheory.EdgeGraph.Edge n},
  e ∉ G →
    ∀ (v : Fin n),
      DPTheory.EdgeGraph.degree (insert e G) v =
        DPTheory.EdgeGraph.degree G v + if (↑e).1 = v ∨ (↑e).2 = v then 1 else 0
```

### `DPTheory.EdgeGraph.inc_iff` (`theorem`, L894)

```lean
theorem DPTheory.EdgeGraph.inc_iff :
∀ {n : ℕ} {G : DPTheory.EdgeGraph.Graph n} {e : DPTheory.EdgeGraph.Edge n},
  e ∉ G →
    (DPTheory.EdgeGraph.IsMatching (insert e G) ↔
      DPTheory.EdgeGraph.IsMatching G ∧ e ∈ DPTheory.EdgeGraph.clique (DPTheory.EdgeGraph.free G))
```

### `DPTheory.EdgeGraph.free_size` (`theorem`, L911)

```lean
theorem DPTheory.EdgeGraph.free_size :
∀ {n : ℕ} {G : DPTheory.EdgeGraph.Graph n},
  DPTheory.EdgeGraph.IsMatching G → (DPTheory.EdgeGraph.free G).card + 2 * Finset.card G = n
```

### `DPTheory.EdgeGraph.mem_matchings` (`theorem`, L930)

```lean
theorem DPTheory.EdgeGraph.mem_matchings :
∀ {n : ℕ} {G : DPTheory.EdgeGraph.Graph n} {k : ℕ},
  G ∈ DPTheory.EdgeGraph.matchings n k ↔ Finset.card G = k ∧ DPTheory.EdgeGraph.IsMatching G
```

### `DPTheory.EdgeGraph.matching_ext` (`theorem`, L933)

```lean
theorem DPTheory.EdgeGraph.matching_ext :
∀ {n : ℕ} {G : DPTheory.EdgeGraph.Graph n} {k : ℕ},
  (DPTheory.EdgeGraph.extSet (DPTheory.EdgeGraph.matchings n (k + 1)) G).Nonempty →
    Finset.card G = k ∧
      DPTheory.EdgeGraph.IsMatching G ∧
        DPTheory.EdgeGraph.extSet (DPTheory.EdgeGraph.matchings n (k + 1)) G =
          DPTheory.EdgeGraph.clique (DPTheory.EdgeGraph.free G)
```

### `DPTheory.EdgeGraph.inside_bound` (`theorem`, L953)

```lean
theorem DPTheory.EdgeGraph.inside_bound :
∀ {n : ℕ} {G : DPTheory.EdgeGraph.Graph n} {b : ℕ},
  DPTheory.EdgeGraph.MaxDegreeLE G b →
    ∀ (T : DPTheory.EdgeGraph.Vertices n),
      2 * ↑(Finset.card (DPTheory.EdgeGraph.clique T ∩ G)) ≤ ↑b * ↑(Finset.card T)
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

### `DPTheory.EdgeGraph.star_pair` (`theorem`, L1053)

```lean
theorem DPTheory.EdgeGraph.star_pair :
∀ {n : ℕ} {v : Fin n} {T : DPTheory.EdgeGraph.Vertices n},
  v ∉ T →
    ∀ {e : DPTheory.EdgeGraph.Edge n},
      e ∈ DPTheory.EdgeGraph.star v T → (↑e).1 = v ∧ (↑e).2 ∈ T ∨ (↑e).2 = v ∧ (↑e).1 ∈ T
```

### `DPTheory.EdgeGraph.star_forest` (`theorem`, L1060)

```lean
theorem DPTheory.EdgeGraph.star_forest :
∀ {n : ℕ} {v : Fin n} {T : DPTheory.EdgeGraph.Vertices n},
  v ∉ T → DPTheory.EdgeGraph.ArboricityLE (DPTheory.EdgeGraph.star v T) 1
```

### `DPTheory.EdgeGraph.degree_le_edges` (`theorem`, L1081)

```lean
theorem DPTheory.EdgeGraph.degree_le_edges :
∀ {n : ℕ} (G : DPTheory.EdgeGraph.Graph n) (v : Fin n),
  DPTheory.EdgeGraph.degree G v ≤ ↑(Finset.card G)
```

### `DPTheory.EdgeGraph.star_center` (`theorem`, L1084)

```lean
theorem DPTheory.EdgeGraph.star_center :
∀ {n : ℕ} {v : Fin n} {T : DPTheory.EdgeGraph.Vertices n},
  v ∉ T → DPTheory.EdgeGraph.degree (DPTheory.EdgeGraph.star v T) v = ↑(Finset.card T)
```

### `DPTheory.EdgeGraph.star_leaf` (`theorem`, L1092)

```lean
theorem DPTheory.EdgeGraph.star_leaf :
∀ {n : ℕ} {v w : Fin n} {T : DPTheory.EdgeGraph.Vertices n},
  v ∉ T → w ≠ v → DPTheory.EdgeGraph.degree (DPTheory.EdgeGraph.star v T) w ≤ 1
```

### `DPTheory.EdgeGraph.singleton_cut` (`theorem`, L1107)

```lean
theorem DPTheory.EdgeGraph.singleton_cut :
∀ {n : ℕ} (G : DPTheory.EdgeGraph.Graph n) (v : Fin n),
  DPTheory.EdgeGraph.lap G (DPTheory.EdgeGraph.cutVec {v}) = DPTheory.EdgeGraph.deg G v
```

### `DPTheory.EdgeGraph.stars_exist` (`theorem`, L1119)

```lean
theorem DPTheory.EdgeGraph.stars_exist :
∀ {n : ℕ},
  ∀ d < n,
    ∀ (v : Fin n),
      ∃ G,
        DPTheory.EdgeGraph.Sparse G d ∧
          Finset.card G = d ∧
            DPTheory.EdgeGraph.degree G v = ↑d ∧
              ∀ (w : Fin n), w ≠ v → DPTheory.EdgeGraph.degree G w ≤ 1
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

### `DPTheory.EdgeGraph.bit_gap_general` (`theorem`, L1190)

```lean
theorem DPTheory.EdgeGraph.bit_gap_general :
∀ {n : ℕ} {Ω : Type} [inst : MeasurableSpace Ω]
  {M : DPTheory.EdgeGraph.Graph n → MeasureTheory.Measure Ω} {ε δ : ℝ}
  {P : DPTheory.EdgeGraph.Graph n → DPTheory.EdgeGraph.Graph n → Prop},
  DPTheory.ProbApproxDP M P ε δ →
    ∀ {G H : DPTheory.EdgeGraph.Graph n},
      P G H →
        P H G →
          ∀ (f : Ω → ℝ),
            Measurable f →
              (∀ (y : Ω), f y ∈ Set.Icc 0 1) →
                (∫ (y : Ω), f y ∂M G + (1 - ∫ (y : Ω), f y ∂M H)) / 2 ≥ (1 - δ) / (Real.exp ε + 1)
```

### `DPTheory.EdgeGraph.bit_gap` (`theorem`, L1208)

```lean
theorem DPTheory.EdgeGraph.bit_gap :
∀ {n : ℕ} {Ω : Type} [inst : MeasurableSpace Ω]
  {M : DPTheory.EdgeGraph.Graph n → MeasureTheory.Measure Ω} {ε δ : ℝ},
  DPTheory.ProbApproxDP M DPTheory.EdgeGraph.EdgeAdj ε δ →
    ∀ {G H : DPTheory.EdgeGraph.Graph n},
      DPTheory.EdgeGraph.EdgeAdj G H →
        ∀ (f : Ω → ℝ),
          Measurable f →
            (∀ (y : Ω), f y ∈ Set.Icc 0 1) →
              (∫ (y : Ω), f y ∂M G + (1 - ∫ (y : Ω), f y ∂M H)) / 2 ≥ (1 - δ) / (Real.exp ε + 1)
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

### `DPTheory.EdgeGraph.matching_lower` (`theorem`, L1234)

```lean
theorem DPTheory.EdgeGraph.matching_lower :
∀ {n : ℕ} {ε δ : ℝ} {P : DPTheory.EdgeGraph.Graph n → MeasureTheory.Measure ℤ},
  DPTheory.ProbApproxDP P DPTheory.EdgeGraph.EdgeAdj ε δ →
    ∀ (G : DPTheory.EdgeGraph.Graph n),
      DPTheory.EdgeGraph.IsMatching G →
        ∀ (t : ℕ),
          2 * t < Finset.card G →
            1 ≤
              (P G).real {z | ↑t < |z - ↑(DPTheory.EdgeGraph.nu G)|} +
                  Real.exp (↑(Finset.card G) * ε) *
                    (P ∅).real {z | ↑t < |z - ↑(DPTheory.EdgeGraph.nu ∅)|} +
                DPTheory.EdgeGraph.slack (Finset.card G) ε δ
```

### `DPTheory.EdgeGraph.relax` (`theorem`, L1267)

```lean
theorem DPTheory.EdgeGraph.relax :
∀ {n : ℕ} {Ω : Type} [inst : MeasurableSpace Ω]
  {M : DPTheory.EdgeGraph.Graph n → MeasureTheory.Measure Ω} {ε δ : ℝ},
  DPTheory.ProbPureDP M DPTheory.EdgeGraph.EdgeAdj ε →
    0 ≤ δ → DPTheory.ProbApproxDP M DPTheory.EdgeGraph.EdgeAdj ε δ
```

### `DPTheory.EdgeGraph.dense_log` (`theorem`, L1271)

```lean
theorem DPTheory.EdgeGraph.dense_log :
∀ {n : ℕ} [inst : NeZero n] {ε γ : ℝ},
  0 < ε →
    0 < γ →
      γ ≤ 1 →
        ∀ (G : DPTheory.EdgeGraph.Graph n),
          (DPTheory.EdgeGraph.denseRelease ε G)
              {S |
                S = ∅ ∨
                  DPTheory.EdgeGraph.density G S ≤
                    DPTheory.optScore DPTheory.EdgeGraph.best G - 6 * Real.log (2 * ↑n / γ) / ε} ≤
            ENNReal.ofReal γ
```

### `DPTheory.EdgeGraph.lap_exact` (`theorem`, L1286)

```lean
theorem DPTheory.EdgeGraph.lap_exact :
∀ {α : Type} (q : α → ℤ) (x : α) {ε : ℝ} (he : 0 < ε),
  (DPTheory.discLapMech q 1 DPTheory.EdgeGraph.matchingRelease._proof_1 ε he x).toMeasure
      {z | z ≠ q x} ≤
    ENNReal.ofReal (2 / (ε + 1))
```

### `DPTheory.EdgeGraph.pair_nu` (`theorem`, L1310)

```lean
theorem DPTheory.EdgeGraph.pair_nu :
DPTheory.EdgeGraph.nu DPTheory.EdgeGraph.pairGraph = 2
```

### `DPTheory.EdgeGraph.cube_split` (`theorem`, L1457)

```lean
theorem DPTheory.EdgeGraph.cube_split :
∀ {α : Type} [inst : DecidableEq α] (T : Finset α) {v : α},
  v ∈ T →
    ∀ (f : Finset α → ℝ), ∑ S ∈ T.powerset, f S = ∑ S ∈ (T.erase v).powerset, (f S + f (insert v S))
```

### `DPTheory.EdgeGraph.reverse_chain` (`theorem`, L1474)

```lean
theorem DPTheory.EdgeGraph.reverse_chain :
∀ {n k : ℕ} {G H : DPTheory.EdgeGraph.Graph n},
  DPTheory.AdjChain DPTheory.EdgeGraph.EdgeAdj k G H →
    DPTheory.AdjChain DPTheory.EdgeGraph.EdgeAdj k H G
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

### `DPTheory.EdgeGraph.matching_sub` (`theorem`, L1528)

```lean
theorem DPTheory.EdgeGraph.matching_sub :
∀ {n : ℕ} {G H : DPTheory.EdgeGraph.Graph n},
  G ⊆ H → DPTheory.EdgeGraph.IsMatching H → DPTheory.EdgeGraph.IsMatching G
```

### `DPTheory.EdgeGraph.endpoints_unique` (`theorem`, L1532)

```lean
theorem DPTheory.EdgeGraph.endpoints_unique :
∀ {n : ℕ} {G : DPTheory.EdgeGraph.Graph n},
  DPTheory.EdgeGraph.IsMatching G →
    ∀ (v : Fin n) {e f : DPTheory.EdgeGraph.Edge n},
      e ∈ G → f ∈ G → (↑e).1 = v ∨ (↑e).2 = v → (↑f).1 = v ∨ (↑f).2 = v → e = f
```

### `DPTheory.EdgeGraph.matching_cut` (`theorem`, L1542)

```lean
theorem DPTheory.EdgeGraph.matching_cut :
∀ {n : ℕ} {T X A : DPTheory.EdgeGraph.Graph n},
  DPTheory.EdgeGraph.IsMatching T →
    X ⊆ T →
      A ⊆ T →
        DPTheory.EdgeGraph.lap X (DPTheory.EdgeGraph.cutVec (DPTheory.EdgeGraph.leftEnds A)) =
          ↑(Finset.card (X ∩ A))
```

### `DPTheory.EdgeGraph.cutLoss_le` (`theorem`, L1566)

```lean
theorem DPTheory.EdgeGraph.cutLoss_le :
∀ {n : ℕ} (γ : ℝ) (Q : DPTheory.EdgeGraph.Oracle n) (G : DPTheory.EdgeGraph.Graph n)
  (S : DPTheory.EdgeGraph.Vertices n),
  |Q S - DPTheory.EdgeGraph.lap G (DPTheory.EdgeGraph.cutVec S)| -
      γ * DPTheory.EdgeGraph.lap G (DPTheory.EdgeGraph.cutVec S) ≤
    DPTheory.EdgeGraph.cutLoss γ Q G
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

### `DPTheory.EdgeGraph.measurable_minimizer` (`theorem`, L1584)

```lean
theorem DPTheory.EdgeGraph.measurable_minimizer :
∀ {Ω ι : Type} [inst : MeasurableSpace Ω] [inst_1 : MeasurableSpace ι] (s : Finset ι),
  s.Nonempty →
    ∀ (q : ι → Ω → ℝ),
      (∀ (i : ι), Measurable (q i)) →
        ∃ D,
          Measurable D ∧
            (Measurable fun y => q (D y) y) ∧ ∀ (y : Ω), D y ∈ s ∧ ∀ i ∈ s, q (D y) y ≤ q i y
```

### `DPTheory.EdgeGraph.mistakes` (`theorem`, L1616)

```lean
theorem DPTheory.EdgeGraph.mistakes :
∀ {n : ℕ} {T X Y : DPTheory.EdgeGraph.Graph n},
  X ⊆ T →
    Y ⊆ T →
      ∑ e ∈ T, DPTheory.EdgeGraph.loss X e (DPTheory.EdgeGraph.guess Y e) =
        ↑(Finset.card (X \ Y)) + ↑(Finset.card (Y \ X))
```

### `DPTheory.EdgeGraph.cut_decode` (`theorem`, L1627)

```lean
theorem DPTheory.EdgeGraph.cut_decode :
∀ {n : ℕ} {T X : DPTheory.EdgeGraph.Graph n},
  DPTheory.EdgeGraph.IsMatching T →
    X ⊆ T →
      ∀ (γ : ℝ) (Q : DPTheory.EdgeGraph.Oracle n),
        ∀ Y ⊆ T,
          DPTheory.EdgeGraph.cutLoss γ Q Y ≤ DPTheory.EdgeGraph.cutLoss γ Q X →
            (1 - γ) * ∑ e ∈ T, DPTheory.EdgeGraph.loss X e (DPTheory.EdgeGraph.guess Y e) ≤
              4 * DPTheory.EdgeGraph.cutLoss γ Q X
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

### `DPTheory.EdgeGraph.mem_bip` (`theorem`, L1690)

```lean
theorem DPTheory.EdgeGraph.mem_bip :
∀ {n : ℕ} {C X : DPTheory.EdgeGraph.Vertices n} {e : DPTheory.EdgeGraph.Edge n},
  e ∈ DPTheory.EdgeGraph.bip C X ↔ (↑e).1 ∈ C ∧ (↑e).2 ∈ X
```

### `DPTheory.EdgeGraph.bip_arboricity` (`theorem`, L1695)

```lean
theorem DPTheory.EdgeGraph.bip_arboricity :
∀ {n : ℕ} (C X : DPTheory.EdgeGraph.Vertices n),
  DPTheory.EdgeGraph.ArboricityLE (DPTheory.EdgeGraph.bip C X) (Finset.card C)
```

### `DPTheory.EdgeGraph.bip_degree` (`theorem`, L1713)

```lean
theorem DPTheory.EdgeGraph.bip_degree :
∀ {n : ℕ} {C W X : DPTheory.EdgeGraph.Vertices n},
  DPTheory.EdgeGraph.Separated C W →
    Finset.card C ≤ Finset.card W →
      X ⊆ W → DPTheory.EdgeGraph.MaxDegreeLE (DPTheory.EdgeGraph.bip C X) (Finset.card W)
```

### `DPTheory.EdgeGraph.bip_chain` (`theorem`, L1734)

```lean
theorem DPTheory.EdgeGraph.bip_chain :
∀ {n : ℕ} {C W : DPTheory.EdgeGraph.Vertices n},
  DPTheory.EdgeGraph.Separated C W →
    ∀ v ∈ W,
      ∀ X ⊆ Finset.erase W v,
        DPTheory.AdjChain DPTheory.EdgeGraph.EdgeAdj (Finset.card C) (DPTheory.EdgeGraph.bip C X)
          (DPTheory.EdgeGraph.bip C (insert v X))
```

### `DPTheory.EdgeGraph.bip_action` (`theorem`, L1755)

```lean
theorem DPTheory.EdgeGraph.bip_action :
∀ {n : ℕ} {C W X : DPTheory.EdgeGraph.Vertices n},
  DPTheory.EdgeGraph.Separated C W →
    X ⊆ W →
      ∀ {v : Fin n},
        v ∈ W →
          DPTheory.EdgeGraph.action (DPTheory.EdgeGraph.bip C X) (DPTheory.EdgeGraph.cutVec C) v =
            if v ∈ X then -↑(Finset.card C) else 0
```

### `DPTheory.EdgeGraph.estimate_range` (`theorem`, L1785)

```lean
theorem DPTheory.EdgeGraph.estimate_range :
∀ {n : ℕ} (C : DPTheory.EdgeGraph.Vertices n) (z : DPTheory.EdgeGraph.Vec n) (v : Fin n),
  DPTheory.EdgeGraph.estimate C z v ∈ Set.Icc 0 1
```

### `DPTheory.EdgeGraph.estimate_loss` (`theorem`, L1789)

```lean
theorem DPTheory.EdgeGraph.estimate_loss :
∀ {n : ℕ} {C W X : DPTheory.EdgeGraph.Vertices n},
  DPTheory.EdgeGraph.Separated C W →
    X ⊆ W →
      Finset.Nonempty C →
        ∀ (z : DPTheory.EdgeGraph.Vec n),
          ∀ v ∈ W,
            ↑(Finset.card C) * DPTheory.EdgeGraph.loss X v (DPTheory.EdgeGraph.estimate C z v) ≤
              |z v -
                  DPTheory.EdgeGraph.action (DPTheory.EdgeGraph.bip C X)
                    (DPTheory.EdgeGraph.cutVec C) v|
```

### `DPTheory.EdgeGraph.planted_error` (`theorem`, L1809)

```lean
theorem DPTheory.EdgeGraph.planted_error :
∀ {n : ℕ} {C W X : DPTheory.EdgeGraph.Vertices n},
  DPTheory.EdgeGraph.Separated C W →
    X ⊆ W →
      Finset.Nonempty C →
        ∀ (L : DPTheory.EdgeGraph.Vec n → DPTheory.EdgeGraph.Vec n) {b : ℝ},
          DPTheory.EdgeGraph.OperatorOK (DPTheory.EdgeGraph.bip C X) L b →
            √(↑(Finset.card C) * ↑(Finset.card W)) *
                ∑ v ∈ W,
                  DPTheory.EdgeGraph.loss X v
                    (DPTheory.EdgeGraph.estimate C (L (DPTheory.EdgeGraph.cutVec C)) v) ≤
              ↑(Finset.card W) * b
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

### `DPTheory.EdgeGraph.saturated_rigid` (`theorem`, L1925)

```lean
theorem DPTheory.EdgeGraph.saturated_rigid :
∀ {n T : ℕ},
  T = Fintype.card (DPTheory.EdgeGraph.Edge n) →
    ∀ {x y : DPTheory.EdgeGraph.Insertions n T}, DPTheory.EdgeGraph.Replacement x y → x = y
```

### `DPTheory.EdgeGraph.exactPath_online` (`theorem`, L1949)

```lean
theorem DPTheory.EdgeGraph.exactPath_online :
∀ {n T : ℕ} (x y : DPTheory.EdgeGraph.Insertions n T) (t : Fin T),
  (∀ i ≤ t, x i = y i) → DPTheory.EdgeGraph.exactPath x t = DPTheory.EdgeGraph.exactPath y t
```

### `DPTheory.EdgeGraph.saturated_private` (`theorem`, L1956)

```lean
theorem DPTheory.EdgeGraph.saturated_private :
∀ {n T : ℕ},
  T = Fintype.card (DPTheory.EdgeGraph.Edge n) →
    DPTheory.ProbApproxDP DPTheory.EdgeGraph.pathRelease DPTheory.EdgeGraph.Replacement 1 0
```

### `DPTheory.EdgeGraph.exactPath_zero` (`theorem`, L1969)

```lean
theorem DPTheory.EdgeGraph.exactPath_zero :
∀ {n T : ℕ} (x : DPTheory.EdgeGraph.Insertions n T), DPTheory.EdgeGraph.pathRMS x = 0
```

### `DPTheory.EdgeGraph.pad_online` (`theorem`, L2006)

```lean
theorem DPTheory.EdgeGraph.pad_online :
∀ {n T : ℕ} (x y : DPTheory.EdgeGraph.Padded n T) (t : Fin T),
  (∀ i ≤ t, ↑x i = ↑y i) → DPTheory.EdgeGraph.padPath x t = DPTheory.EdgeGraph.padPath y t
```

### `DPTheory.EdgeGraph.rung_inj` (`theorem`, L2017)

```lean
theorem DPTheory.EdgeGraph.rung_inj :
∀ {n r : ℕ} (hn : 2 * r ≤ n), Function.Injective (DPTheory.EdgeGraph.rung hn)
```

### `DPTheory.EdgeGraph.burst_chain` (`theorem`, L2033)

```lean
theorem DPTheory.EdgeGraph.burst_chain :
∀ {n T r : ℕ} (hn : 2 * r ≤ n) (a : ℕ),
  a + r ≤ T →
    ∀ k ≤ r,
      DPTheory.AdjChain DPTheory.EdgeGraph.PadAdj k (DPTheory.EdgeGraph.burst hn a k)
        (DPTheory.EdgeGraph.silent n T)
```

### `DPTheory.EdgeGraph.burst_before` (`theorem`, L2052)

```lean
theorem DPTheory.EdgeGraph.burst_before :
∀ {n T r : ℕ} (hn : 2 * r ≤ n) (a : ℕ) (t : Fin T),
  ↑t < a → DPTheory.EdgeGraph.padPath (DPTheory.EdgeGraph.burst hn a r) t = 0
```

### `DPTheory.EdgeGraph.burst_after` (`theorem`, L2062)

```lean
theorem DPTheory.EdgeGraph.burst_after :
∀ {n T r : ℕ} (hn : 2 * r ≤ n) (a : ℕ) (t : Fin T),
  a + r ≤ ↑t + 1 → DPTheory.EdgeGraph.padPath (DPTheory.EdgeGraph.burst hn a r) t = r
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

### `DPTheory.EdgeGraph.column_average` (`theorem`, L2249)

```lean
theorem DPTheory.EdgeGraph.column_average :
∀ {n L : ℕ} {q : ℝ},
  0 < q →
    ∀ (v : Fin n) (F G : DPTheory.EdgeGraph.Heights n L → ℝ),
      (∀ (x : Fin n → Fin (L + 1)),
          ∑ d, q ^ ↑d * F (Function.update x v d) ≤ ∑ d, q ^ ↑d * G (Function.update x v d)) →
        ∑ x, DPTheory.EdgeGraph.weight q x * F x ≤ ∑ x, DPTheory.EdgeGraph.weight q x * G x
```

### `DPTheory.EdgeGraph.column_chain` (`theorem`, L2285)

```lean
theorem DPTheory.EdgeGraph.column_chain :
∀ {n L : ℕ} (b : ℕ) (x : DPTheory.EdgeGraph.Heights n L) (v : Fin n) (d : Fin L),
  ∃ k ≤ b,
    DPTheory.AdjChain DPTheory.EdgeGraph.EdgeAdj k
      (DPTheory.EdgeGraph.staircase b (Function.update x v d.succ))
      (DPTheory.EdgeGraph.staircase b (Function.update x v d.castSucc))
```

### `DPTheory.EdgeGraph.token_range` (`theorem`, L2324)

```lean
theorem DPTheory.EdgeGraph.token_range :
∀ {n b : ℕ},
  0 < b →
    ∀ (v : Fin n) (S : DPTheory.EdgeGraph.Vertices n), DPTheory.EdgeGraph.token b v S ∈ Set.Icc 0 1
```

### `DPTheory.EdgeGraph.token_sum` (`theorem`, L2333)

```lean
theorem DPTheory.EdgeGraph.token_sum :
∀ {n b : ℕ}, 0 < b → ∀ (S : DPTheory.EdgeGraph.Vertices n), ∑ v, DPTheory.EdgeGraph.token b v S ≤ ↑b
```

### `DPTheory.EdgeGraph.staircase_density` (`theorem`, L2339)

```lean
theorem DPTheory.EdgeGraph.staircase_density :
∀ {n L b : ℕ},
  0 < b →
    ∀ (x : DPTheory.EdgeGraph.Heights n L) (S : DPTheory.EdgeGraph.Vertices n),
      DPTheory.EdgeGraph.density (DPTheory.EdgeGraph.staircase b x) S ≤
        ↑b + ∑ v, ↑↑(x v) * DPTheory.EdgeGraph.token b v S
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

### `DPTheory.EdgeGraph.staircase_opt` (`theorem`, L2421)

```lean
theorem DPTheory.EdgeGraph.staircase_opt :
∀ {n L b : ℕ} (x : DPTheory.EdgeGraph.Heights n L),
  0 < b * L →
    b * L ≤ n →
      ∃ S,
        Finset.Nonempty S ∧
          ↑(b * L) * DPTheory.EdgeGraph.fraction b x ≤
            DPTheory.EdgeGraph.density (DPTheory.EdgeGraph.staircase b x) S
```

### `DPTheory.EdgeGraph.fraction_compl` (`theorem`, L2454)

```lean
theorem DPTheory.EdgeGraph.fraction_compl :
∀ {n L b : ℕ},
  0 < b * L →
    ∀ (x : DPTheory.EdgeGraph.Heights n L),
      1 - DPTheory.EdgeGraph.fraction b x =
        ↑(b * L) / (↑(b * L) + ↑(Finset.card (DPTheory.EdgeGraph.tall b x)))
```

### `DPTheory.EdgeGraph.reward_nn` (`theorem`, L2460)

```lean
theorem DPTheory.EdgeGraph.reward_nn :
∀ {n L b : ℕ},
  0 < b * L →
    ∀ (v : Fin n) (x : DPTheory.EdgeGraph.Heights n L), 0 ≤ DPTheory.EdgeGraph.reward b v x
```

### `DPTheory.EdgeGraph.reward_charge` (`theorem`, L2468)

```lean
theorem DPTheory.EdgeGraph.reward_charge :
∀ {n L b : ℕ} {q : ℝ},
  0 < b * L →
    0 < q →
      ∀ (v : Fin n),
        b * L ≤ ↑v →
          have Z := ∑ d, q ^ ↑d;
          ∑ x, DPTheory.EdgeGraph.weight q x * (q ^ L * (1 - DPTheory.EdgeGraph.fraction b x)) ≤
            ∑ x, DPTheory.EdgeGraph.weight q x * (2 * Z * DPTheory.EdgeGraph.reward b v x)
```

### `DPTheory.EdgeGraph.fraction_average` (`theorem`, L2506)

```lean
theorem DPTheory.EdgeGraph.fraction_average :
∀ {n L b : ℕ} {q : ℝ},
  0 < b * L →
    0 < q →
      ∀ (R : DPTheory.EdgeGraph.Vertices n),
        (∀ v ∈ R, b * L ≤ ↑v) →
          (2 * ∑ d, q ^ ↑d) * ↑(b * L) ≤ ↑(Finset.card R) * q ^ L →
            ∑ x, DPTheory.EdgeGraph.weight q x ≤
              2 * ∑ x, DPTheory.EdgeGraph.weight q x * DPTheory.EdgeGraph.fraction b x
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

### `DPTheory.EdgeGraph.matching_exact_tail` (`theorem`, L2655)

```lean
theorem DPTheory.EdgeGraph.matching_exact_tail :
∀ {n : ℕ} {ε : ℝ} (he : 0 < ε) (G : DPTheory.EdgeGraph.Graph n) (t : ℕ),
  (DPTheory.EdgeGraph.matchingRelease ε he G) {z | ↑t < |z - ↑(DPTheory.EdgeGraph.nu G)|} =
    ENNReal.ofReal (2 * Real.exp (-ε) ^ (t + 1) / (1 + Real.exp (-ε)))
```

### `DPTheory.EdgeGraph.saturated_contrast` (`theorem`, L2662)

```lean
theorem DPTheory.EdgeGraph.saturated_contrast :
DPTheory.ProbApproxDP DPTheory.EdgeGraph.pathRelease DPTheory.EdgeGraph.Replacement 1 0 ∧
  (∀ (x : DPTheory.EdgeGraph.Insertions 16 120), DPTheory.EdgeGraph.pathRMS x = 0) ∧
    ¬DPTheory.ProbApproxDP (fun x => MeasureTheory.Measure.dirac (DPTheory.EdgeGraph.padPath x))
        DPTheory.EdgeGraph.PadAdj 1 0
```

### `DPTheory.EdgeGraph.nu_sdiff` (`theorem`, L2673)

```lean
theorem DPTheory.EdgeGraph.nu_sdiff :
∀ {n : ℕ} (G H : DPTheory.EdgeGraph.Graph n),
  DPTheory.EdgeGraph.nu G ≤ DPTheory.EdgeGraph.nu H + Finset.card (G \ H)
```

### `DPTheory.EdgeGraph.pad_sensitivity` (`theorem`, L2687)

```lean
theorem DPTheory.EdgeGraph.pad_sensitivity :
∀ {n T : ℕ} (t : Fin T) (x y : DPTheory.EdgeGraph.Padded n T),
  DPTheory.EdgeGraph.PadAdj x y →
    |↑(DPTheory.EdgeGraph.padPath x t) - ↑(DPTheory.EdgeGraph.padPath y t)| ≤ 1
```

### `DPTheory.EdgeGraph.pad_drift` (`theorem`, L2705)

```lean
theorem DPTheory.EdgeGraph.pad_drift :
∀ {n T : ℕ} (x : DPTheory.EdgeGraph.Padded n T) (s t : Fin T),
  s ≤ t →
    DPTheory.EdgeGraph.padPath x s ≤ DPTheory.EdgeGraph.padPath x t ∧
      DPTheory.EdgeGraph.padPath x t ≤ DPTheory.EdgeGraph.padPath x s + (↑t - ↑s)
```

### `DPTheory.EdgeGraph.instIsProbabilityMeasureIntCheckLaw` (`theorem`, L2733)

```lean
theorem DPTheory.EdgeGraph.instIsProbabilityMeasureIntCheckLaw :
∀ {n T m : ℕ} (s : Fin m → Fin T) (ε : ℝ) (he : 0 < ε) (j : Fin m)
  (x : DPTheory.EdgeGraph.Padded n T),
  MeasureTheory.IsProbabilityMeasure (DPTheory.EdgeGraph.checkLaw s ε he j x)
```

### `DPTheory.EdgeGraph.checkpoint_private` (`theorem`, L2739)

```lean
theorem DPTheory.EdgeGraph.checkpoint_private :
∀ {n T m : ℕ} (s : Fin m → Fin T) {ε : ℝ} (he : 0 < ε),
  DPTheory.ProbPureDP (DPTheory.EdgeGraph.checkpoints s ε he) DPTheory.EdgeGraph.PadAdj (↑m * ε)
```

### `DPTheory.EdgeGraph.checkpoint_utility` (`theorem`, L2746)

```lean
theorem DPTheory.EdgeGraph.checkpoint_utility :
∀ {n T m : ℕ} (s : Fin m → Fin T) (j : Fin T → Fin m) (B : ℕ),
  (∀ (t : Fin T), s (j t) ≤ t) →
    (∀ (t : Fin T), ↑t - ↑(s (j t)) ≤ B) →
      ∀ {ε : ℝ} (he : 0 < ε) (x : DPTheory.EdgeGraph.Padded n T) (a : ℕ),
        (DPTheory.EdgeGraph.checkpoints s ε he x)
            {z | ∃ t, ↑a + ↑B < |z (j t) - ↑(DPTheory.EdgeGraph.padPath x t)|} ≤
          ↑m * ENNReal.ofReal (Real.exp (-ε * ↑a))
```

### `DPTheory.EdgeGraph.layer_entropy` (`theorem`, L2777)

```lean
theorem DPTheory.EdgeGraph.layer_entropy :
∀ {n m : ℕ} (i : Fin n),
  n ≤ m * (↑i + 1) → ↑(Fintype.card (DPTheory.EdgeGraph.Layer i)) ≤ (Real.exp 1 * ↑m) ^ (↑i + 1)
```

### `DPTheory.EdgeGraph.grid_size` (`theorem`, L2801)

```lean
theorem DPTheory.EdgeGraph.grid_size :
∀ {n m b : ℕ} [inst : NeZero n],
  0 < b → ∀ (j : Fin m), ↑(DPTheory.EdgeGraph.gridIndex n b j) + 1 = min ((↑j + 1) * b) n
```

### `DPTheory.EdgeGraph.grid_private` (`theorem`, L2812)

```lean
theorem DPTheory.EdgeGraph.grid_private :
∀ {n m : ℕ} [inst : NeZero n] [inst_1 : NeZero m] (b : ℕ) {ε : ℝ},
  0 ≤ ε → DPTheory.ProbPureDP (DPTheory.EdgeGraph.gridRelease m b ε) DPTheory.EdgeGraph.EdgeAdj ε
```

### `DPTheory.EdgeGraph.grid_round` (`theorem`, L2824)

```lean
theorem DPTheory.EdgeGraph.grid_round :
∀ {n m b : ℕ} [inst : NeZero n] [inst_1 : NeZero m],
  0 < b →
    n ≤ m * b →
      ∀ (G : DPTheory.EdgeGraph.Graph n),
        DPTheory.optScore DPTheory.EdgeGraph.best G ≤
          DPTheory.optScore (DPTheory.EdgeGraph.gridScore b) G + ↑b / 2
```

### `DPTheory.EdgeGraph.grid_log` (`theorem`, L2868)

```lean
theorem DPTheory.EdgeGraph.grid_log :
∀ {n m b : ℕ} [inst : NeZero n] [inst_1 : NeZero m],
  0 < b →
    b ≤ n →
      n ≤ m * b →
        ∀ {ε γ : ℝ},
          0 < ε →
            0 < γ →
              γ ≤ 1 →
                ∀ (G : DPTheory.EdgeGraph.Graph n),
                  (DPTheory.EdgeGraph.gridRelease m b ε G)
                      {S |
                        S = ∅ ∨
                          DPTheory.EdgeGraph.density G S ≤
                            DPTheory.optScore DPTheory.EdgeGraph.best G -
                              (↑b / 2 + (6 * Real.log (2 * ↑m / γ) + 4) / ε)} ≤
                    ENNReal.ofReal γ
```

### `DPTheory.EdgeGraph.hybrid_succ` (`theorem`, L2931)

```lean
theorem DPTheory.EdgeGraph.hybrid_succ :
∀ {n T : ℕ} (x : DPTheory.EdgeGraph.Padded n T) (E γ : ℝ) (z : Fin T → ℝ) {t : ℕ} (ht : t < T),
  DPTheory.EdgeGraph.hybridLevel x E γ z (t + 1) =
    DPTheory.EdgeGraph.advance E γ (DPTheory.EdgeGraph.hybridLevel x E γ z t)
      (↑(DPTheory.EdgeGraph.padPath x ⟨t, ht⟩)) (z ⟨t, ht⟩)
```

### `DPTheory.EdgeGraph.advance_invariant` (`theorem`, L2938)

```lean
theorem DPTheory.EdgeGraph.advance_invariant :
∀ {E γ a u v z : ℝ},
  0 ≤ E →
    |z| ≤ E →
      a ≤ u + E →
        u < DPTheory.EdgeGraph.nextLevel E γ a + E →
          u ≤ v →
            v ≤ u + 1 →
              DPTheory.EdgeGraph.advance E γ a v z ≤ v + E ∧
                v < DPTheory.EdgeGraph.nextLevel E γ (DPTheory.EdgeGraph.advance E γ a v z) + E
```

### `DPTheory.EdgeGraph.hybrid_utility` (`theorem`, L2949)

```lean
theorem DPTheory.EdgeGraph.hybrid_utility :
∀ {n T : ℕ} (x : DPTheory.EdgeGraph.Padded n T) {E γ : ℝ},
  0 ≤ E →
    0 ≤ γ →
      ∀ (z : Fin T → ℝ),
        (∀ (t : Fin T), |z t| ≤ E) →
          ∀ (t : Fin T),
            |DPTheory.EdgeGraph.hybridLevel x E γ z (↑t + 1) - ↑(DPTheory.EdgeGraph.padPath x t)| ≤
              γ * ↑(DPTheory.EdgeGraph.padPath x t) + (3 + γ) * E + 2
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

## 5. Index of Remaining Public Declarations (1)

| Line | Kind | Declaration |
|---:|---|---|
| L659 | `def` | `DPTheory.EdgeGraph.other` |
