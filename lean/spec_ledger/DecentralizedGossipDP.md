# Kernel SpecAudit Ledger: `DecentralizedGossipDP.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/DecentralizedGossipDP.lean` |
| Module | `DPTheory.Papers.DecentralizedGossipDP` |
| SHA-256 | `dd5a203e5d8b78912a9b1106e8983a0f048eb5020272a30b7fb27a4c084a3cff` |
| Line Count | 1,696 |
| Total Local Kernel Declarations | 246 |
| User-Visible Declarations | 122 (122 public, 0 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 2 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 25 / 25 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 1 |
| Negative-Control / Anti-Gaming Theorems | 3 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (30)

### `DPTheory.DecentralizedGossip.slope` (`def`, L118)

```lean
def DPTheory.DecentralizedGossip.slope :
ℝ → ℝ
:=
fun E => (E - 1) / (E + 1)
```

### `DPTheory.DecentralizedGossip.lcTerm` (`def`, L120)

```lean
def DPTheory.DecentralizedGossip.lcTerm :
ℝ → ℝ → ℝ
:=
fun a b => (a - b) ^ 2 / (a + b)
```

### `DPTheory.DecentralizedGossip.leCam` (`def`, L163)

```lean
def DPTheory.DecentralizedGossip.leCam :
{Y : Type} → [Fintype Y] → (Y → ℝ) → (Y → ℝ) → ℝ
:=
fun {Y} [Fintype Y] p q => (∑ i, DPTheory.DecentralizedGossip.lcTerm (p i) (q i)) / 2
```

### `DPTheory.DecentralizedGossip.excess` (`def`, L165)

```lean
def DPTheory.DecentralizedGossip.excess :
{Y : Type} → [Fintype Y] → (Y → ℝ) → (Y → ℝ) → ℝ → ℝ
:=
fun {Y} [Fintype Y] p q E => ∑ i, max (p i - E * q i) 0
```

### `DPTheory.DecentralizedGossip.atoms` (`def`, L185)

```lean
def DPTheory.DecentralizedGossip.atoms :
{Y : Type} → [inst : MeasurableSpace Y] → MeasureTheory.Measure Y → Y → ℝ
:=
fun {Y} [MeasurableSpace Y] μ i => μ.real {i}
```

### `DPTheory.DecentralizedGossip.boundary` (`def`, L268)

```lean
def DPTheory.DecentralizedGossip.boundary :
{V : Type} → [Fintype V] → [DecidableEq V] → (V → V → Bool) → Finset V → Finset V
:=
fun {V} [Fintype V] [DecidableEq V] G C => {v ∈ Finset.univ \ C | ∃ u ∈ C, G u v = true}
```

### `DPTheory.DecentralizedGossip.joined` (`def`, L272)

```lean
def DPTheory.DecentralizedGossip.joined :
{V : Type} → [DecidableEq V] → (V → V → Bool) → Finset V → Prop
:=
fun {V} [DecidableEq V] G C =>
  ∀ A ⊆ C, A.Nonempty → (C \ A).Nonempty → ∃ a ∈ A, ∃ b ∈ C \ A, G a b = true
```

### `DPTheory.DecentralizedGossip.isolable` (`def`, L276)

```lean
def DPTheory.DecentralizedGossip.isolable :
{V : Type} → [Fintype V] → [DecidableEq V] → (V → V → Bool) → ℕ → Finset V → Prop
:=
fun {V} [Fintype V] [DecidableEq V] G k C =>
  C.Nonempty ∧
    DPTheory.DecentralizedGossip.joined G C ∧ (DPTheory.DecentralizedGossip.boundary G C).card ≤ k
```

### `DPTheory.DecentralizedGossip.cover` (`def`, L279)

```lean
def DPTheory.DecentralizedGossip.cover :
{V : Type} → [Fintype V] → [DecidableEq V] → (V → V → Bool) → ℕ → (V → ℝ) → Prop
:=
fun {V} [Fintype V] [DecidableEq V] G k w =>
  (∀ (i : V), 0 ≤ w i) ∧
    ∀ (C : Finset V), DPTheory.DecentralizedGossip.isolable G k C → 1 ≤ ∑ i ∈ C, w i
```

### `DPTheory.DecentralizedGossip.resilient` (`def`, L282)

```lean
def DPTheory.DecentralizedGossip.resilient :
{V : Type} → [Fintype V] → [DecidableEq V] → (V → V → Bool) → ℕ → Prop
:=
fun {V} [Fintype V] [DecidableEq V] G k =>
  ∀ (S : Finset V), S.card ≤ k → DPTheory.DecentralizedGossip.joined G (Finset.univ \ S)
```

### `DPTheory.DecentralizedGossip.clique` (`def`, L285)

```lean
def DPTheory.DecentralizedGossip.clique :
{V : Type} → [DecidableEq V] → V → V → Bool
:=
fun {V} [DecidableEq V] a b => decide (a ≠ b)
```

### `DPTheory.DecentralizedGossip.PairInput` (`abbrev`, L399)

```lean
abbrev DPTheory.DecentralizedGossip.PairInput :
Type
:=
ℤ × ℤ
```

### `DPTheory.DecentralizedGossip.oneChange` (`def`, L400)

```lean
def DPTheory.DecentralizedGossip.oneChange :
DPTheory.DecentralizedGossip.PairInput → DPTheory.DecentralizedGossip.PairInput → Prop
:=
fun x y => x.1 = y.1 ∧ |x.2 - y.2| ≤ 1 ∨ x.2 = y.2 ∧ |x.1 - y.1| ≤ 1
```

### `DPTheory.DecentralizedGossip.noisy` (`def`, L403)

```lean
def DPTheory.DecentralizedGossip.noisy :
{X : Type} → (X → ℤ) → (ε : ℝ) → 0 < ε → X → MeasureTheory.Measure ℤ
:=
fun {X} q ε h x =>
  (DPTheory.discLapMech q 1 DPTheory.DecentralizedGossip.noisy._proof_1 ε h x).toMeasure
```

### `DPTheory.DecentralizedGossip.independentView` (`def`, L419)

```lean
def DPTheory.DecentralizedGossip.independentView :
(ε : ℝ) → 0 < ε → DPTheory.DecentralizedGossip.PairInput → MeasureTheory.Measure (ℤ × ℤ)
:=
fun ε h x =>
  (DPTheory.DecentralizedGossip.noisy Prod.fst ε h x).prod
    (DPTheory.DecentralizedGossip.noisy Prod.snd ε h x)
```

### `DPTheory.DecentralizedGossip.maskedView` (`def`, L439)

```lean
def DPTheory.DecentralizedGossip.maskedView :
(a b : ℝ) → 0 < a → 0 < b → DPTheory.DecentralizedGossip.PairInput → MeasureTheory.Measure (ℤ × ℤ)
:=
fun a b ha hb x =>
  MeasureTheory.Measure.map (fun z => (x.1 + z.1 - z.2, x.2 + z.2))
    ((DPTheory.discLapPMF a ha).toMeasure.prod (DPTheory.discLapPMF b hb).toMeasure)
```

### `DPTheory.DecentralizedGossip.lapVar` (`def`, L484)

```lean
def DPTheory.DecentralizedGossip.lapVar :
ℝ → ℝ
:=
fun a => 2 * Real.exp (-a) / (1 - Real.exp (-a)) ^ 2
```

### `DPTheory.DecentralizedGossip.twoRisk` (`def`, L508)

```lean
def DPTheory.DecentralizedGossip.twoRisk :
(a : ℝ) → 0 < a → ℝ
:=
fun a ha =>
  ∫ (u : ℤ),
    ∫ (v : ℤ),
      (↑u + ↑v) ^ 2 ∂(DPTheory.discLapPMF a ha).toMeasure ∂(DPTheory.discLapPMF a ha).toMeasure
```

### `DPTheory.DecentralizedGossip.threeRisk` (`def`, L511)

```lean
def DPTheory.DecentralizedGossip.threeRisk :
(a : ℝ) → 0 < a → ℝ
:=
fun a ha =>
  ∫ (u : ℤ),
    ∫ (v : ℤ),
      ∫ (w : ℤ),
        (↑u + ↑v + ↑w) ^
          2 ∂(DPTheory.discLapPMF a
            ha).toMeasure ∂(DPTheory.discLapPMF a
          ha).toMeasure ∂(DPTheory.discLapPMF a ha).toMeasure
```

### `DPTheory.DecentralizedGossip.pendant` (`def`, L715)

```lean
def DPTheory.DecentralizedGossip.pendant :
{N L : ℕ} → (Fin L ↪ Fin N) → Fin N ⊕ Fin L → Fin N ⊕ Fin L → Bool
:=
fun {N L} f x x_1 =>
  match x, x_1 with
  | Sum.inl a, Sum.inl b => DPTheory.DecentralizedGossip.clique a b
  | Sum.inl a, Sum.inr j => decide (a = f j)
  | Sum.inr j, Sum.inl a => decide (a = f j)
  | Sum.inr val, Sum.inr val_1 => false
```

### `DPTheory.DecentralizedGossip.bit` (`def`, L780)

```lean
def DPTheory.DecentralizedGossip.bit :
Bool → ℤ
:=
fun a => if a = true then 1 else 0
```

### `DPTheory.DecentralizedGossip.weight` (`def`, L781)

```lean
def DPTheory.DecentralizedGossip.weight :
{n : ℕ} → (Fin n → Bool) → ℤ
:=
fun {n} a => ∑ j, DPTheory.DecentralizedGossip.bit (a j)
```

### `DPTheory.DecentralizedGossip.matchesLocal` (`def`, L864)

```lean
def DPTheory.DecentralizedGossip.matchesLocal :
{M B : Type} → (List B → M) → List (M × B) → Prop
:=
fun {M B} emit x => List.brecOn x (DPTheory.DecentralizedGossip.matchesLocal._f emit)
```

### `DPTheory.DecentralizedGossip.smallCut` (`def`, L1048)

```lean
def DPTheory.DecentralizedGossip.smallCut :
{V : Type} → [Fintype V] → [DecidableEq V] → (V → V → Bool) → ℕ → Finset V → Prop
:=
fun {V} [Fintype V] [DecidableEq V] G k C =>
  C.Nonempty ∧ (DPTheory.DecentralizedGossip.boundary G C).card ≤ k
```

### `DPTheory.DecentralizedGossip.minimalCut` (`def`, L1050)

```lean
def DPTheory.DecentralizedGossip.minimalCut :
{V : Type} → [Fintype V] → [DecidableEq V] → (V → V → Bool) → ℕ → Finset V → Prop
:=
fun {V} [Fintype V] [DecidableEq V] G k C =>
  DPTheory.DecentralizedGossip.smallCut G k C ∧
    ∀ D ⊆ C, DPTheory.DecentralizedGossip.smallCut G k D → D = C
```

### `DPTheory.DecentralizedGossip.packing` (`def`, L1077)

```lean
def DPTheory.DecentralizedGossip.packing :
{V : Type} → [Fintype V] → [DecidableEq V] → (V → V → Bool) → ℕ → Finset (Finset V) → Prop
:=
fun {V} [Fintype V] [DecidableEq V] G k F =>
  (∀ A ∈ F, DPTheory.DecentralizedGossip.isolable G k A) ∧ (↑F).PairwiseDisjoint id
```

### `DPTheory.DecentralizedGossip.ν` (`def`, L1080)

```lean
def DPTheory.DecentralizedGossip.ν :
{V : Type} → [Fintype V] → [DecidableEq V] → (V → V → Bool) → ℕ → ℕ
:=
fun {V} [Fintype V] [DecidableEq V] G k =>
  (Finset.filter (DPTheory.DecentralizedGossip.packing G k) Finset.univ).sup Finset.card
```

### `DPTheory.DecentralizedGossip.collectorA` (`def`, L1301)

```lean
def DPTheory.DecentralizedGossip.collectorA :
(n : ℕ) → (a : ℝ) → 0 < a → (Fin n → Bool) → MeasureTheory.Measure ((Fin n → ℤ) × ℤ)
:=
fun n a ha x =>
  MeasureTheory.Measure.map (fun z => (z.1, z.2 - ∑ i, z.1 i))
    ((MeasureTheory.Measure.pi fun i =>
          DPTheory.DecentralizedGossip.noisy DPTheory.DecentralizedGossip.bit a ha (x i)).prod
      (DPTheory.DecentralizedGossip.noisy DPTheory.DecentralizedGossip.weight a ha x))
```

### `DPTheory.DecentralizedGossip.masks` (`def`, L1310)

```lean
def DPTheory.DecentralizedGossip.masks :
(n : ℕ) → (a : ℝ) → 0 < a → MeasureTheory.Measure (Fin n → ℤ)
:=
fun n a ha => MeasureTheory.Measure.pi fun x => (DPTheory.discLapPMF a ha).toMeasure
```

### `DPTheory.DecentralizedGossip.collectorB` (`def`, L1364)

```lean
def DPTheory.DecentralizedGossip.collectorB :
(n : ℕ) → (a : ℝ) → 0 < a → (Fin n → Bool) → MeasureTheory.Measure (((Fin n → ℤ) × ℤ) × ℤ)
:=
fun n a ha x =>
  MeasureTheory.Measure.map (fun z => (z.2, z.1 + z.2.2))
    ((DPTheory.DecentralizedGossip.noisy DPTheory.DecentralizedGossip.weight a ha x).prod
      ((DPTheory.DecentralizedGossip.masks n a ha).prod (DPTheory.discLapPMF a ha).toMeasure))
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (20)

### `DPTheory.DecentralizedGossip.excessBound` (`theorem`, L187)

```lean
theorem DPTheory.DecentralizedGossip.excessBound :
∀ {Y : Type} [inst : Fintype Y] [inst_1 : MeasurableSpace Y] [MeasurableSingletonClass Y]
  {μ ν : MeasureTheory.Measure Y} [MeasureTheory.IsProbabilityMeasure μ]
  [MeasureTheory.IsProbabilityMeasure ν] {ε δ : ℝ},
  0 ≤ δ →
    DPTheory.EpsDeltaClose μ ν ε δ →
      DPTheory.DecentralizedGossip.excess (DPTheory.DecentralizedGossip.atoms μ)
          (DPTheory.DecentralizedGossip.atoms ν) (Real.exp ε) ≤
        δ
```

### `DPTheory.DecentralizedGossip.leCamOfDP` (`theorem`, L210)

```lean
theorem DPTheory.DecentralizedGossip.leCamOfDP :
∀ {Y : Type} [inst : Fintype Y] [inst_1 : MeasurableSpace Y] [MeasurableSingletonClass Y] {X : Type}
  {M : X → MeasureTheory.Measure Y} {A : X → X → Prop} {ε δ : ℝ},
  DPTheory.ProbApproxDP M A ε δ →
    ∀ {x y : X},
      A x y →
        A y x →
          DPTheory.DecentralizedGossip.leCam (DPTheory.DecentralizedGossip.atoms (M x))
              (DPTheory.DecentralizedGossip.atoms (M y)) ≤
            DPTheory.DecentralizedGossip.slope (Real.exp ε) ^ 2 +
              (1 - DPTheory.DecentralizedGossip.slope (Real.exp ε) ^ 2) * δ
```

### `DPTheory.DecentralizedGossip.privateQuery` (`theorem`, L409)

```lean
theorem DPTheory.DecentralizedGossip.privateQuery :
∀ {X : Type} {A : X → X → Prop} (q : X → ℤ) {ε : ℝ} (h : 0 < ε),
  (∀ (x y : X), A x y → |q x - q y| ≤ 1) →
    DPTheory.ProbPureDP (DPTheory.DecentralizedGossip.noisy q ε h) A ε
```

### `DPTheory.DecentralizedGossip.unchanged` (`theorem`, L414)

```lean
theorem DPTheory.DecentralizedGossip.unchanged :
∀ {X : Type} {A : X → X → Prop} (q : X → ℤ) {ε : ℝ} (h : 0 < ε),
  (∀ (x y : X), A x y → q x = q y) → DPTheory.PureDP (DPTheory.DecentralizedGossip.noisy q ε h) A 0
```

### `DPTheory.DecentralizedGossip.independentPrivacy` (`theorem`, L423)

```lean
theorem DPTheory.DecentralizedGossip.independentPrivacy :
∀ {ε : ℝ} (h : 0 < ε),
  DPTheory.ProbPureDP (DPTheory.DecentralizedGossip.independentView ε h)
    DPTheory.DecentralizedGossip.oneChange ε
```

### `DPTheory.DecentralizedGossip.maskedPrivacy` (`theorem`, L446)

```lean
theorem DPTheory.DecentralizedGossip.maskedPrivacy :
∀ {a b : ℝ} (ha : 0 < a) (hb : 0 < b),
  DPTheory.ProbPureDP (DPTheory.DecentralizedGossip.maskedView a b ha hb)
    DPTheory.DecentralizedGossip.oneChange (a + b)
```

### `DPTheory.DecentralizedGossip.receiverView` (`theorem`, L469)

```lean
theorem DPTheory.DecentralizedGossip.receiverView :
∀ {X Y Z : Type} [inst : MeasurableSpace Y] [inst_1 : MeasurableSpace Z]
  {M : X → MeasureTheory.Measure Y} {A : X → X → Prop} {ε : ℝ},
  DPTheory.ProbPureDP M A ε →
    ∀ (coins : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure coins] {T : Type}
      [inst_3 : MeasurableSpace T] {f : Y × Z → T},
      Measurable f →
        DPTheory.ProbPureDP (fun x => MeasureTheory.Measure.map f ((M x).prod coins)) A ε
```

### `DPTheory.DecentralizedGossip.standardContraction` (`theorem`, L622)

```lean
theorem DPTheory.DecentralizedGossip.standardContraction :
∀ {γ x : ℝ}, 0 ≤ x → x ≤ 1 - γ → ∀ (r : ℕ), |x ^ r| ≤ Real.exp (↑r * -γ)
```

### `DPTheory.DecentralizedGossip.weightSensitivity` (`theorem`, L807)

```lean
theorem DPTheory.DecentralizedGossip.weightSensitivity :
∀ {n : ℕ} (x y : Fin n → Bool),
  DPTheory.HammingAdj x y →
    |DPTheory.DecentralizedGossip.weight x - DPTheory.DecentralizedGossip.weight y| ≤ 1
```

### `DPTheory.DecentralizedGossip.weightPrivate` (`theorem`, L819)

```lean
theorem DPTheory.DecentralizedGossip.weightPrivate :
∀ {n : ℕ} {a : ℝ} (ha : 0 < a),
  DPTheory.ProbPureDP (DPTheory.DecentralizedGossip.noisy DPTheory.DecentralizedGossip.weight a ha)
    DPTheory.HammingAdj a
```

### `DPTheory.DecentralizedGossip.fixedWeightPrivacy` (`theorem`, L823)

```lean
theorem DPTheory.DecentralizedGossip.fixedWeightPrivacy :
∀ (n : ℕ),
  DPTheory.ProbPureDP
    (DPTheory.DecentralizedGossip.noisy DPTheory.DecentralizedGossip.weight 10
      DPTheory.DecentralizedGossip.fixedWeightPrivacy._proof_1)
    DPTheory.HammingAdj 10
```

### `DPTheory.DecentralizedGossip.boundaryPrivacy` (`theorem`, L909)

```lean
theorem DPTheory.DecentralizedGossip.boundaryPrivacy :
∀ {A Y Z : Type} [inst : MeasurableSpace Y] [inst_1 : MeasurableSpace Z]
  {M : A → MeasureTheory.Measure Y} {rel : A → A → Prop} {ε δ : ℝ},
  DPTheory.ProbApproxDP M rel ε δ →
    ∀ {π : Y → Z},
      Measurable π → DPTheory.ProbApproxDP (fun x => MeasureTheory.Measure.map π (M x)) rel ε δ
```

### `DPTheory.DecentralizedGossip.testingLower` (`theorem`, L921)

```lean
theorem DPTheory.DecentralizedGossip.testingLower :
∀ {X Y : Type} [inst : MeasurableSpace Y] {M : X → MeasureTheory.Measure Y} {rel : X → X → Prop}
  {ε δ : ℝ},
  DPTheory.ProbApproxDP M rel ε δ →
    ∀ {x y : X},
      rel x y →
        ∀ (A : Set Y),
          MeasurableSet A → (1 - δ) / (1 + Real.exp ε) ≤ max ((M x).real Aᶜ) ((M y).real A)
```

### `DPTheory.DecentralizedGossip.triangleSeparation` (`theorem`, L945)

```lean
theorem DPTheory.DecentralizedGossip.triangleSeparation :
have a := Real.log (9 / 4);
have b := Real.log (10 / 9);
have ε := Real.log (5 / 2);
∃ (ha : 0 < a) (hb : 0 < b) (he : 0 < ε),
  ε ≤ 1 ∧
    DPTheory.ProbPureDP (DPTheory.DecentralizedGossip.maskedView a b ha hb)
        DPTheory.DecentralizedGossip.oneChange ε ∧
      DPTheory.ProbPureDP (DPTheory.DecentralizedGossip.independentView a ha)
          DPTheory.DecentralizedGossip.oneChange ε ∧
        DPTheory.ProbPureDP (DPTheory.DecentralizedGossip.independentView ε he)
            DPTheory.DecentralizedGossip.oneChange ε ∧
          DPTheory.DecentralizedGossip.twoRisk a ha < DPTheory.DecentralizedGossip.threeRisk ε he
```

### `DPTheory.DecentralizedGossip.gaussianFloor` (`theorem`, L1221)

```lean
theorem DPTheory.DecentralizedGossip.gaussianFloor :
∀ {v : NNReal},
  v ≠ 0 →
    ∀ {ρ : ℝ},
      DPTheory.ProbZCDP (DPTheory.gaussianMech (fun x => x) v) (fun x y => |x - y| ≤ 1) ρ →
        1 / (2 * ↑v) ≤ ρ
```

### `DPTheory.DecentralizedGossip.unboundedPrivateGossip` (`theorem`, L1274)

```lean
theorem DPTheory.DecentralizedGossip.unboundedPrivateGossip :
∀ {δ : ℝ},
  0 < δ →
    ∀ (L : ℝ),
      ∃ v,
        DPTheory.ProbApproxDP (DPTheory.gaussianMech (fun x => x) v) (fun x y => |x - y| ≤ 1) 1 δ ∧
          L <
            ∫ (z : ℝ),
              (z / 2) ^
                2 ∂(ProbabilityTheory.gaussianReal 0 v).conv (ProbabilityTheory.gaussianReal 0 v)
```

### `DPTheory.DecentralizedGossip.collectorAPrivacy` (`theorem`, L1339)

```lean
theorem DPTheory.DecentralizedGossip.collectorAPrivacy :
∀ {a : ℝ} (n : ℕ) (ha : 0 < a),
  DPTheory.ProbPureDP (DPTheory.DecentralizedGossip.collectorA n a ha) DPTheory.HammingAdj (a + a)
```

### `DPTheory.DecentralizedGossip.groupSumLower` (`theorem`, L1409)

```lean
theorem DPTheory.DecentralizedGossip.groupSumLower :
∀ {n : ℕ} {ε δ : ℝ} {M : (Fin n → Bool) → MeasureTheory.Measure ℝ},
  DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
    ∀ (k : ℕ) (x y : Fin n → Bool),
      DPTheory.HammingDist x y ≤ k →
        have d :=
          |↑(DPTheory.DecentralizedGossip.weight x) - ↑(DPTheory.DecentralizedGossip.weight y)| / 2;
        (1 - (∑ j ∈ Finset.range k, Real.exp (↑j * ε)) * δ) / (1 + Real.exp (↑k * ε)) ≤
          max ((M x).real {z | d ≤ |z - ↑(DPTheory.DecentralizedGossip.weight x)|})
            ((M y).real {z | d ≤ |z - ↑(DPTheory.DecentralizedGossip.weight y)|})
```

### `DPTheory.DecentralizedGossip.weightPairPrivate` (`theorem`, L1448)

```lean
theorem DPTheory.DecentralizedGossip.weightPairPrivate :
∀ (n : ℕ),
  DPTheory.ProbPureDP
    (fun x =>
      DPTheory.DecentralizedGossip.independentView 10
        DPTheory.DecentralizedGossip.fixedWeightPrivacy._proof_1
        (DPTheory.DecentralizedGossip.weight x.1, DPTheory.DecentralizedGossip.weight x.2))
    (fun x y => x.1 = y.1 ∧ DPTheory.HammingAdj x.2 y.2 ∨ x.2 = y.2 ∧ DPTheory.HammingAdj x.1 y.1)
    10
```

### `DPTheory.DecentralizedGossip.smallBudgetSeparation` (`theorem`, L1496)

```lean
theorem DPTheory.DecentralizedGossip.smallBudgetSeparation :
∀ {N L : ℕ} (f : Fin L ↪ Fin N),
  25 ≤ L →
    ∀ (s : ℝ),
      0 ≤ s →
        s ≤ ↑L →
          have ε := 1 / ↑L;
          ∃ (ha : 0 < ε / 2),
            DPTheory.ProbPureDP (DPTheory.DecentralizedGossip.collectorA N (ε / 2) ha)
                DPTheory.HammingAdj ε ∧
              DPTheory.ProbPureDP (DPTheory.DecentralizedGossip.collectorB N (ε / 2) ha)
                  DPTheory.HammingAdj ε ∧
                ∫ (u : ℤ),
                    ∫ (v : ℤ),
                      (↑L / 2 - s + ↑u + ↑v) ^
                        2 ∂(DPTheory.discLapPMF (ε / 2)
                          ha).toMeasure ∂(DPTheory.discLapPMF (ε / 2) ha).toMeasure <
                  ↑(DPTheory.DecentralizedGossip.ν (DPTheory.DecentralizedGossip.pendant f) 1) *
                    DPTheory.DecentralizedGossip.lapVar ε
```

## 3. Compiled Non-Vacuity Witnesses (1)

### `DPTheory.DecentralizedGossip.strictGraphWitness` (`theorem`, L1536)

```lean
theorem DPTheory.DecentralizedGossip.strictGraphWitness :
DPTheory.DecentralizedGossip.ν DPTheory.DecentralizedGossip.clique 1 = 1 ∧
  DPTheory.DecentralizedGossip.ν (DPTheory.DecentralizedGossip.pendant (Fin.castLEEmb ⋯)) 1 = 3 ∧
    DPTheory.DecentralizedGossip.ν DPTheory.DecentralizedGossip.clique 6 = 7
```

## 4. Negative-Control / Anti-Gaming Theorems (3)

### `DPTheory.DecentralizedGossip.rejectZero` (`theorem`, L989)

```lean
theorem DPTheory.DecentralizedGossip.rejectZero :
∀ (ε δ : ℝ), ¬DPTheory.ProbApproxDP (fun x => 0) (fun x x_1 => True) ε δ
```

### `DPTheory.DecentralizedGossip.rejectNoiseless` (`theorem`, L995)

```lean
theorem DPTheory.DecentralizedGossip.rejectNoiseless :
∀ {ε δ : ℝ},
  δ < 1 →
    ¬DPTheory.ProbApproxDP (fun x => MeasureTheory.Measure.dirac (x.1 + x.2))
        DPTheory.DecentralizedGossip.oneChange ε δ
```

### `DPTheory.DecentralizedGossip.rejectIndependent` (`theorem`, L1002)

```lean
theorem DPTheory.DecentralizedGossip.rejectIndependent :
∀ {Ω : Type} [inst : Fintype Ω] (p z : Ω → ℝ),
  (∀ (i : Ω), 0 ≤ p i) →
    ∑ i, p i = 1 → ∀ (n : ℝ), n / 2 ≤ max (∑ i, p i * |z i|) (∑ i, p i * |z i - n|)
```

## 5. Index of Remaining Public Declarations (68)

| Line | Kind | Declaration |
|---:|---|---|
| L83 | `def` | `DPTheory.DecentralizedGossip.replayMass` |
| L89 | `def` | `DPTheory.DecentralizedGossip.kernel` |
| L92 | `theorem` | `DPTheory.DecentralizedGossip.transcriptFactorization` |
| L105 | `theorem` | `DPTheory.DecentralizedGossip.boundaryRatio` |
| L122 | `theorem` | `DPTheory.DecentralizedGossip.slope_bounds` |
| L128 | `theorem` | `DPTheory.DecentralizedGossip.lcOrdered` |
| L150 | `theorem` | `DPTheory.DecentralizedGossip.lcPoint` |
| L167 | `theorem` | `DPTheory.DecentralizedGossip.sharpLeCam` |
| L224 | `def` | `DPTheory.DecentralizedGossip.revealRR` |
| L227 | `def` | `DPTheory.DecentralizedGossip.swapRR` |
| L230 | `theorem` | `DPTheory.DecentralizedGossip.lcScale` |
| L239 | `theorem` | `DPTheory.DecentralizedGossip.leCamAttained` |
| L288 | `theorem` | `DPTheory.DecentralizedGossip.cliqueJoined` |
| L292 | `theorem` | `DPTheory.DecentralizedGossip.cliqueCut` |
| L304 | `theorem` | `DPTheory.DecentralizedGossip.resilientSize` |
| L322 | `theorem` | `DPTheory.DecentralizedGossip.centralThreshold` |
| L341 | `theorem` | `DPTheory.DecentralizedGossip.localThreshold` |
| L353 | `theorem` | `DPTheory.DecentralizedGossip.oddClique` |
| L386 | `theorem` | `DPTheory.DecentralizedGossip.gapSupremum` |
| L406 | `theorem` | `DPTheory.DecentralizedGossip.noisyProb` |
| L481 | `theorem` | `DPTheory.DecentralizedGossip.cancelTriangle` |
| L486 | `theorem` | `DPTheory.DecentralizedGossip.shiftedSecond` |
| L515 | `theorem` | `DPTheory.DecentralizedGossip.shiftedPlus` |
| L529 | `theorem` | `DPTheory.DecentralizedGossip.riskFormula` |
| L546 | `def` | `DPTheory.DecentralizedGossip.stretch` |
| L548 | `theorem` | `DPTheory.DecentralizedGossip.denominatorBounds` |
| L580 | `theorem` | `DPTheory.DecentralizedGossip.chebyshevAcceleration` |
| L601 | `theorem` | `DPTheory.DecentralizedGossip.obliviousLower` |
| L632 | `theorem` | `DPTheory.DecentralizedGossip.lightCone` |
| L663 | `def` | `DPTheory.DecentralizedGossip.crossing` |
| L666 | `theorem` | `DPTheory.DecentralizedGossip.conductanceLower` |
| L722 | `theorem` | `DPTheory.DecentralizedGossip.pendantSingleton` |
| L738 | `theorem` | `DPTheory.DecentralizedGossip.pendantHit` |
| L761 | `theorem` | `DPTheory.DecentralizedGossip.pendantOptimum` |
| L782 | `def` | `DPTheory.DecentralizedGossip.signedIP` |
| L785 | `theorem` | `DPTheory.DecentralizedGossip.universalEmbedding` |
| L827 | `theorem` | `DPTheory.DecentralizedGossip.weightTail` |
| L845 | `theorem` | `DPTheory.DecentralizedGossip.regimePartition` |
| L854 | `def` | `DPTheory.DecentralizedGossip.execute` |
| L868 | `def` | `DPTheory.DecentralizedGossip.incident` |
| L872 | `theorem` | `DPTheory.DecentralizedGossip.replayIff` |
| L891 | `theorem` | `DPTheory.DecentralizedGossip.interactiveFactorization` |
| L968 | `theorem` | `DPTheory.DecentralizedGossip.triangleConsensus` |
| L971 | `theorem` | `DPTheory.DecentralizedGossip.twoVertexEndpoint` |
| L976 | `theorem` | `DPTheory.DecentralizedGossip.oddFive` |
| L982 | `theorem` | `DPTheory.DecentralizedGossip.cliqueLeaves` |
| L1019 | `def` | `DPTheory.DecentralizedGossip.closedN` |
| L1021 | `theorem` | `DPTheory.DecentralizedGossip.closed_mem` |
| L1025 | `theorem` | `DPTheory.DecentralizedGossip.closed_card` |
| L1030 | `theorem` | `DPTheory.DecentralizedGossip.boundarySubmodular` |
| L1053 | `theorem` | `DPTheory.DecentralizedGossip.containsMinimal` |
| L1063 | `theorem` | `DPTheory.DecentralizedGossip.minimalJoined` |
| L1084 | `theorem` | `DPTheory.DecentralizedGossip.packing_le` |
| L1089 | `theorem` | `DPTheory.DecentralizedGossip.packingCover` |
| L1105 | `theorem` | `DPTheory.DecentralizedGossip.uncrossStep` |
| L1139 | `theorem` | `DPTheory.DecentralizedGossip.integralHitting` |
| L1156 | `theorem` | `DPTheory.DecentralizedGossip.sandwich` |
| L1179 | `theorem` | `DPTheory.DecentralizedGossip.centralPacking` |
| L1197 | `theorem` | `DPTheory.DecentralizedGossip.exactPendant` |
| L1226 | `theorem` | `DPTheory.DecentralizedGossip.largeGaussian` |
| L1313 | `theorem` | `DPTheory.DecentralizedGossip.collectorLaw` |
| L1370 | `theorem` | `DPTheory.DecentralizedGossip.collectorBPrivacy` |
| L1378 | `theorem` | `DPTheory.DecentralizedGossip.collectorCorrect` |
| L1384 | `theorem` | `DPTheory.DecentralizedGossip.varianceBound` |
| L1398 | `theorem` | `DPTheory.DecentralizedGossip.cliqueCoreRisk` |
| L1436 | `theorem` | `DPTheory.DecentralizedGossip.shiftedCoreRisk` |
| L1444 | `theorem` | `DPTheory.DecentralizedGossip.oddPacking` |
| L1461 | `theorem` | `DPTheory.DecentralizedGossip.embeddingConfidence` |
