# Kernel SpecAudit Ledger: `Paper05_ProperPureDP.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/Paper05_ProperPureDP.lean` |
| Module | `DPTheory.Papers.Paper05_ProperPureDP` |
| SHA-256 | `cf608af1f735583e9a33d4691575bd285ecd8475e35ac2c7590ff4f8d6669f2b` |
| Line Count | 3,673 |
| Total Local Kernel Declarations | 238 |
| User-Visible Declarations | 113 (105 public, 8 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 0 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 23 / 23 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 3 |
| Negative-Control / Anti-Gaming Theorems | 3 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (23)

### `DPTheory.Paper05.FinDist` (`structure`, L95)

```lean
structure DPTheory.Paper05.FinDist : Type u_1 → Type u_1 where
  .supp : {X : Type u_1} → DPTheory.Paper05.FinDist X → Finset X
  .weight : {X : Type u_1} → DPTheory.Paper05.FinDist X → X → ℝ
  .weight_nonneg : ∀ {X : Type u_1} (self : DPTheory.Paper05.FinDist X) (x : X), 0 ≤ self.weight x
  .weight_eq_zero_of_notMem : ∀ {X : Type u_1} (self : DPTheory.Paper05.FinDist X), ∀ x ∉ self.supp, self.weight x = 0
  .sum_weight : ∀ {X : Type u_1} (self : DPTheory.Paper05.FinDist X), ∑ x ∈ self.supp, self.weight x = 1
```

### `DPTheory.Paper05.FinDist.dirac` (`def`, L110)

```lean
def DPTheory.Paper05.FinDist.dirac :
{X : Type u_1} → [DecidableEq X] → X → DPTheory.Paper05.FinDist X
:=
fun {X} [DecidableEq X] x₀ =>
  { supp := {x₀}, weight := fun x => if x = x₀ then 1 else 0, weight_nonneg := ⋯,
    weight_eq_zero_of_notMem := ⋯, sum_weight := ⋯ }
```

### `DPTheory.Paper05.FinDist.twoPoint` (`def`, L120)

```lean
def DPTheory.Paper05.FinDist.twoPoint :
{X : Type u_1} → [DecidableEq X] → (x₁ x₂ : X) → x₁ ≠ x₂ → DPTheory.Paper05.FinDist X
:=
fun {X} [DecidableEq X] x₁ x₂ hne =>
  { supp := {x₁, x₂}, weight := fun x => if x = x₁ ∨ x = x₂ then 1 / 2 else 0, weight_nonneg := ⋯,
    weight_eq_zero_of_notMem := ⋯, sum_weight := ⋯ }
```

### `DPTheory.Paper05.FinDist.uniform` (`def`, L132)

```lean
def DPTheory.Paper05.FinDist.uniform :
{X : Type u_1} → [DecidableEq X] → (S : Finset X) → S.Nonempty → DPTheory.Paper05.FinDist X
:=
fun {X} [DecidableEq X] S hS =>
  { supp := S, weight := fun x => if x ∈ S then (↑S.card)⁻¹ else 0, weight_nonneg := ⋯,
    weight_eq_zero_of_notMem := ⋯, sum_weight := ⋯ }
```

### `DPTheory.Paper05.trueErr` (`def`, L149)

```lean
def DPTheory.Paper05.trueErr :
{X : Type u_1} → DPTheory.Paper05.FinDist X → (X → Bool) → (X → Bool) → ℝ
:=
fun {X} D c h => ∑ x ∈ D.supp, D.weight x * if h x ≠ c x then 1 else 0
```

### `DPTheory.Paper05.errorBall` (`def`, L220)

```lean
def DPTheory.Paper05.errorBall :
{X : Type u_1} → (H : Set (X → Bool)) → DPTheory.Paper05.FinDist X → (X → Bool) → ℝ → Set ↑H
:=
fun {X} H D c α => {h | DPTheory.Paper05.trueErr D c ↑h ≤ α}
```

### `DPTheory.Paper05.sampleMeasure` (`def`, L232)

```lean
def DPTheory.Paper05.sampleMeasure :
{X : Type u_1} →
  [inst : MeasurableSpace X] →
    DPTheory.Paper05.FinDist X → (X → Bool) → (n : ℕ) → MeasureTheory.Measure (Fin n → X × Bool)
:=
fun {X} [MeasurableSpace X] D c n =>
  MeasureTheory.Measure.sum fun f =>
    ENNReal.ofReal (∏ i, D.weight ↑(f i)) • MeasureTheory.Measure.dirac fun i => (↑(f i), c ↑(f i))
```

### `DPTheory.Paper05.IsPureDPPACLearner` (`def`, L299)

```lean
def DPTheory.Paper05.IsPureDPPACLearner :
{X : Type u_1} →
  [DecidableEq X] →
    [MeasurableSpace X] →
      Set (X → Bool) →
        (H : Set (X → Bool)) →
          (n : ℕ) → ℝ → ℝ → ℝ → ((Fin n → X × Bool) → MeasureTheory.Measure ↑H) → Prop
:=
fun {X} [DecidableEq X] [MeasurableSpace X] C H n ε α β A =>
  (∀ (S : Fin n → X × Bool), MeasureTheory.IsProbabilityMeasure (A S)) ∧
    DPTheory.PureDP A DPTheory.HammingAdj ε ∧
      ∀ c ∈ C,
        ∀ (D : DPTheory.Paper05.FinDist X),
          ENNReal.ofReal (1 - β) ≤
            ∫⁻ (S : Fin n → X × Bool),
              (A S) (DPTheory.Paper05.errorBall H D c α) ∂DPTheory.Paper05.sampleMeasure D c n
```

### `DPTheory.Paper05.IsProperPureDPPACLearner` (`abbrev`, L319)

```lean
abbrev DPTheory.Paper05.IsProperPureDPPACLearner :
{X : Type u_1} →
  [DecidableEq X] →
    [MeasurableSpace X] →
      (C : Set (X → Bool)) →
        (n : ℕ) → ℝ → ℝ → ℝ → ((Fin n → X × Bool) → MeasureTheory.Measure ↑C) → Prop
:=
fun {X} [DecidableEq X] [MeasurableSpace X] C n ε α β A =>
  DPTheory.Paper05.IsPureDPPACLearner C C n ε α β A
```

### `DPTheory.Paper05.IsFracCover` (`def`, L325)

```lean
def DPTheory.Paper05.IsFracCover :
{X : Type u_1} → Set (X → Bool) → (H : Set (X → Bool)) → ℝ → ℝ → MeasureTheory.Measure ↑H → Prop
:=
fun {X} C H α δ μ =>
  MeasureTheory.IsProbabilityMeasure μ ∧
    ∀ c ∈ C,
      ∀ (D : DPTheory.Paper05.FinDist X), ENNReal.ofReal δ ≤ μ (DPTheory.Paper05.errorBall H D c α)
```

### `DPTheory.Paper05.walshChar` (`def`, L379)

```lean
def DPTheory.Paper05.walshChar :
{m : ℕ} → Finset (Fin m) → (Fin m → Bool) → ℝ
:=
fun {m} S z => ∏ i ∈ S, DPTheory.signBool (z i)
```

### `DPTheory.Paper05.fourierCoeff` (`def`, L498)

```lean
def DPTheory.Paper05.fourierCoeff :
{m : ℕ} → ((Fin m → Bool) → ℝ) → Finset (Fin m) → ℝ
:=
fun {m} f S => (2 ^ m)⁻¹ * ∑ z, f z * DPTheory.Paper05.walshChar S z
```

### `DPTheory.Paper05.DualShatters` (`def`, L573)

```lean
def DPTheory.Paper05.DualShatters :
{X : Type u_1} → Set (X → Bool) → ℕ → Prop
:=
fun {X} C m => ∃ c, (∀ (i : Fin m), c i ∈ C) ∧ ∀ (z : Fin m → Bool), ∃ x, ∀ (i : Fin m), c i x = z i
```

### `DPTheory.Paper05.binEntNat` (`def`, L1166)

```lean
def DPTheory.Paper05.binEntNat :
ℝ → ℝ
:=
fun α => -(α * Real.log α + (1 - α) * Real.log (1 - α))
```

### `DPTheory.Paper05.PrimalShatters` (`def`, L1255)

```lean
def DPTheory.Paper05.PrimalShatters :
{X : Type u_1} → Set (X → Bool) → Finset X → Prop
:=
fun {X} C S => ∀ (f : ↥S → Bool), ∃ c ∈ C, ∀ (x : ↥S), c ↑x = f x
```

### `DPTheory.Paper05.empErrCount` (`def`, L2315)

```lean
def DPTheory.Paper05.empErrCount :
{X : Type u_1} → {n : ℕ} → (Fin n → X × Bool) → (X → Bool) → ℕ
:=
fun {X} {n} S h => {i | h (S i).1 ≠ (S i).2}.card
```

### `DPTheory.Paper05.empErr` (`def`, L2319)

```lean
def DPTheory.Paper05.empErr :
{X : Type u_1} → {n : ℕ} → (Fin n → X × Bool) → (X → Bool) → ℝ
:=
fun {X} {n} S h => (↑n)⁻¹ * ↑(DPTheory.Paper05.empErrCount S h)
```

### `DPTheory.Paper05.negEmpErrScore` (`def`, L2592)

```lean
def DPTheory.Paper05.negEmpErrScore :
{X : Type u_1} → {Ω : Type u_2} → {n : ℕ} → (Ω → X → Bool) → (Fin n → X × Bool) → Ω → ℝ
:=
fun {X} {Ω} {n} hyps S ω => -↑(DPTheory.Paper05.empErrCount S (hyps ω))
```

### `DPTheory.Paper05.expMechHypPMF` (`def`, L2598)

```lean
def DPTheory.Paper05.expMechHypPMF :
{X : Type u_1} →
  {Ω : Type u_2} →
    [Fintype Ω] → [Nonempty Ω] → {n : ℕ} → (Ω → X → Bool) → ℝ → (Fin n → X × Bool) → PMF Ω
:=
fun {X} {Ω} [Fintype Ω] [Nonempty Ω] {n} hyps ε S =>
  DPTheory.expMechPMF (DPTheory.Paper05.negEmpErrScore hyps) 1 ε S
```

### `DPTheory.Paper05.pointConcept` (`def`, L2974)

```lean
def DPTheory.Paper05.pointConcept :
{X : Type u_1} → [DecidableEq X] → X → X → Bool
:=
fun {X} [DecidableEq X] a x => decide (x = a)
```

### `DPTheory.Paper05.POINT` (`def`, L2978)

```lean
def DPTheory.Paper05.POINT :
(X : Type u_1) → [DecidableEq X] → Set (X → Bool)
:=
fun X [DecidableEq X] => Set.range DPTheory.Paper05.pointConcept
```

### `DPTheory.Paper05.unifFin` (`def`, L3065)

```lean
def DPTheory.Paper05.unifFin :
(m : ℕ) → [NeZero m] → MeasureTheory.Measure (Fin m)
:=
fun m [NeZero m] => (↑m)⁻¹ • MeasureTheory.Measure.count
```

### `DPTheory.Paper05.hashMeasure` (`def`, L3074)

```lean
def DPTheory.Paper05.hashMeasure :
(X : Type u_1) → (m : ℕ) → [NeZero m] → MeasureTheory.Measure (X → Fin m)
:=
fun X m [NeZero m] => MeasureTheory.Measure.infinitePi fun x => DPTheory.Paper05.unifFin m
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (75)

### `DPTheory.Paper05.trueErr_nonneg` (`theorem`, L153)

```lean
theorem DPTheory.Paper05.trueErr_nonneg :
∀ {X : Type u_1} (D : DPTheory.Paper05.FinDist X) (c h : X → Bool),
  0 ≤ DPTheory.Paper05.trueErr D c h
```

### `DPTheory.Paper05.trueErr_le_one` (`theorem`, L159)

```lean
theorem DPTheory.Paper05.trueErr_le_one :
∀ {X : Type u_1} (D : DPTheory.Paper05.FinDist X) (c h : X → Bool),
  DPTheory.Paper05.trueErr D c h ≤ 1
```

### `DPTheory.Paper05.trueErr_self` (`theorem`, L170)

```lean
theorem DPTheory.Paper05.trueErr_self :
∀ {X : Type u_1} (D : DPTheory.Paper05.FinDist X) (c : X → Bool), DPTheory.Paper05.trueErr D c c = 0
```

### `DPTheory.Paper05.trueErr_comm` (`theorem`, L174)

```lean
theorem DPTheory.Paper05.trueErr_comm :
∀ {X : Type u_1} (D : DPTheory.Paper05.FinDist X) (c h : X → Bool),
  DPTheory.Paper05.trueErr D c h = DPTheory.Paper05.trueErr D h c
```

### `DPTheory.Paper05.trueErr_triangle` (`theorem`, L182)

```lean
theorem DPTheory.Paper05.trueErr_triangle :
∀ {X : Type u_1} (D : DPTheory.Paper05.FinDist X) (c₁ c₂ h : X → Bool),
  DPTheory.Paper05.trueErr D c₁ c₂ ≤
    DPTheory.Paper05.trueErr D c₁ h + DPTheory.Paper05.trueErr D c₂ h
```

### `DPTheory.Paper05.trueErr_dirac` (`theorem`, L191)

```lean
theorem DPTheory.Paper05.trueErr_dirac :
∀ {X : Type u_1} [inst : DecidableEq X] (x₀ : X) (c h : X → Bool),
  DPTheory.Paper05.trueErr (DPTheory.Paper05.FinDist.dirac x₀) c h = if h x₀ ≠ c x₀ then 1 else 0
```

### `DPTheory.Paper05.trueErr_twoPoint` (`theorem`, L195)

```lean
theorem DPTheory.Paper05.trueErr_twoPoint :
∀ {X : Type u_1} [inst : DecidableEq X] {x₁ x₂ : X} (hne : x₁ ≠ x₂) (c h : X → Bool),
  DPTheory.Paper05.trueErr (DPTheory.Paper05.FinDist.twoPoint x₁ x₂ hne) c h =
    (1 / 2 * if h x₁ ≠ c x₁ then 1 else 0) + 1 / 2 * if h x₂ ≠ c x₂ then 1 else 0
```

### `DPTheory.Paper05.trueErr_uniform` (`theorem`, L202)

```lean
theorem DPTheory.Paper05.trueErr_uniform :
∀ {X : Type u_1} [inst : DecidableEq X] (S : Finset X) (hS : S.Nonempty) (c h : X → Bool),
  DPTheory.Paper05.trueErr (DPTheory.Paper05.FinDist.uniform S hS) c h =
    (↑S.card)⁻¹ * ∑ x ∈ S, if h x ≠ c x then 1 else 0
```

### `DPTheory.Paper05.measurable_trueErr` (`theorem`, L211)

```lean
theorem DPTheory.Paper05.measurable_trueErr :
∀ {X : Type u_1} (D : DPTheory.Paper05.FinDist X) (c : X → Bool),
  Measurable fun h => DPTheory.Paper05.trueErr D c h
```

### `DPTheory.Paper05.measurableSet_errorBall` (`theorem`, L225)

```lean
theorem DPTheory.Paper05.measurableSet_errorBall :
∀ {X : Type u_1} (H : Set (X → Bool)) (D : DPTheory.Paper05.FinDist X) (c : X → Bool) (α : ℝ),
  MeasurableSet (DPTheory.Paper05.errorBall H D c α)
```

### `DPTheory.Paper05.prod_weight_nonneg` (`theorem`, L239)

```lean
theorem DPTheory.Paper05.prod_weight_nonneg :
∀ {X : Type u_1} (D : DPTheory.Paper05.FinDist X) {n : ℕ} (f : Fin n → ↥D.supp),
  0 ≤ ∏ i, D.weight ↑(f i)
```

### `DPTheory.Paper05.sum_prod_weight` (`theorem`, L243)

```lean
theorem DPTheory.Paper05.sum_prod_weight :
∀ {X : Type u_1} (D : DPTheory.Paper05.FinDist X) (n : ℕ), ∑ f, ∏ i, D.weight ↑(f i) = 1
```

### `DPTheory.Paper05.instIsProbabilityMeasureSampleMeasure` (`theorem`, L252)

```lean
theorem DPTheory.Paper05.instIsProbabilityMeasureSampleMeasure :
∀ {X : Type u_1} [inst : MeasurableSpace X] (D : DPTheory.Paper05.FinDist X) (c : X → Bool) (n : ℕ),
  MeasureTheory.IsProbabilityMeasure (DPTheory.Paper05.sampleMeasure D c n)
```

### `DPTheory.Paper05.lintegral_sampleMeasure` (`theorem`, L263)

```lean
theorem DPTheory.Paper05.lintegral_sampleMeasure :
∀ {X : Type u_1} [inst : MeasurableSpace X] (D : DPTheory.Paper05.FinDist X) (c : X → Bool) (n : ℕ)
  {F : (Fin n → X × Bool) → ENNReal},
  Measurable F →
    ∫⁻ (S : Fin n → X × Bool), F S ∂DPTheory.Paper05.sampleMeasure D c n =
      ∑ f, ENNReal.ofReal (∏ i, D.weight ↑(f i)) * F fun i => (↑(f i), c ↑(f i))
```

### `DPTheory.Paper05.lintegral_sampleMeasure_of_measurableSingleton` (`theorem`, L274)

```lean
theorem DPTheory.Paper05.lintegral_sampleMeasure_of_measurableSingleton :
∀ {X : Type u_1} [inst : MeasurableSpace X] [MeasurableSingletonClass X]
  (D : DPTheory.Paper05.FinDist X) (c : X → Bool) (n : ℕ) (F : (Fin n → X × Bool) → ENNReal),
  ∫⁻ (S : Fin n → X × Bool), F S ∂DPTheory.Paper05.sampleMeasure D c n =
    ∑ f, ENNReal.ofReal (∏ i, D.weight ↑(f i)) * F fun i => (↑(f i), c ↑(f i))
```

### `DPTheory.Paper05.sampleMeasure_apply` (`theorem`, L287)

```lean
theorem DPTheory.Paper05.sampleMeasure_apply :
∀ {X : Type u_1} [inst : MeasurableSpace X] (D : DPTheory.Paper05.FinDist X) (c : X → Bool) (n : ℕ)
  {E : Set (Fin n → X × Bool)},
  MeasurableSet E →
    (DPTheory.Paper05.sampleMeasure D c n) E =
      ∑ f, ENNReal.ofReal (∏ i, D.weight ↑(f i)) * E.indicator 1 fun i => (↑(f i), c ↑(f i))
```

### `DPTheory.Paper05.IsPureDPPACLearner.to_fracCover` (`theorem`, L331)

```lean
theorem DPTheory.Paper05.IsPureDPPACLearner.to_fracCover :
∀ {X : Type u_1} [inst : DecidableEq X] [inst_1 : MeasurableSpace X] {C H : Set (X → Bool)} {n : ℕ}
  {ε α β : ℝ} {A : (Fin n → X × Bool) → MeasureTheory.Measure ↑H},
  DPTheory.Paper05.IsPureDPPACLearner C H n ε α β A →
    ∀ (S₀ : Fin n → X × Bool),
      DPTheory.Paper05.IsFracCover C H α ((1 - β) * Real.exp (-(↑n * ε))) (A S₀)
```

### `DPTheory.Paper05.signBool_mul_self` (`theorem`, L366)

```lean
theorem DPTheory.Paper05.signBool_mul_self :
∀ (b : Bool), DPTheory.signBool b * DPTheory.signBool b = 1
```

### `DPTheory.Paper05.signBool_sq` (`theorem`, L369)

```lean
theorem DPTheory.Paper05.signBool_sq :
∀ (b : Bool), DPTheory.signBool b ^ 2 = 1
```

### `DPTheory.Paper05.signBool_not` (`theorem`, L372)

```lean
theorem DPTheory.Paper05.signBool_not :
∀ (b : Bool), (DPTheory.signBool !b) = -DPTheory.signBool b
```

### `DPTheory.Paper05.signBool_mul_eq_one_sub_two_ne` (`theorem`, L375)

```lean
theorem DPTheory.Paper05.signBool_mul_eq_one_sub_two_ne :
∀ (b₁ b₂ : Bool), DPTheory.signBool b₁ * DPTheory.signBool b₂ = 1 - 2 * if b₁ ≠ b₂ then 1 else 0
```

### `DPTheory.Paper05.walshChar_empty` (`theorem`, L386)

```lean
theorem DPTheory.Paper05.walshChar_empty :
∀ {m : ℕ} (z : Fin m → Bool), DPTheory.Paper05.walshChar ∅ z = 1
```

### `DPTheory.Paper05.walshChar_singleton` (`theorem`, L390)

```lean
theorem DPTheory.Paper05.walshChar_singleton :
∀ {m : ℕ} (i : Fin m) (z : Fin m → Bool), DPTheory.Paper05.walshChar {i} z = DPTheory.signBool (z i)
```

### `DPTheory.Paper05.walshChar_mul` (`theorem`, L395)

```lean
theorem DPTheory.Paper05.walshChar_mul :
∀ {m : ℕ} (S T : Finset (Fin m)) (z : Fin m → Bool),
  DPTheory.Paper05.walshChar S z * DPTheory.Paper05.walshChar T z =
    DPTheory.Paper05.walshChar (symmDiff S T) z
```

### `DPTheory.Paper05.walshChar_sum_eq` (`theorem`, L424)

```lean
theorem DPTheory.Paper05.walshChar_sum_eq :
∀ {m : ℕ} (S : Finset (Fin m)), ∑ z, DPTheory.Paper05.walshChar S z = if S = ∅ then 2 ^ m else 0
```

### `DPTheory.Paper05.walshChar_orthogonality` (`theorem`, L464)

```lean
theorem DPTheory.Paper05.walshChar_orthogonality :
∀ {m : ℕ} (S T : Finset (Fin m)),
  ∑ z, DPTheory.Paper05.walshChar S z * DPTheory.Paper05.walshChar T z = if S = T then 2 ^ m else 0
```

### `DPTheory.Paper05.walshChar_dual_orthogonality` (`theorem`, L473)

```lean
theorem DPTheory.Paper05.walshChar_dual_orthogonality :
∀ {m : ℕ} (z z' : Fin m → Bool),
  ∑ S, DPTheory.Paper05.walshChar S z * DPTheory.Paper05.walshChar S z' =
    if z = z' then 2 ^ m else 0
```

### `DPTheory.Paper05.parseval_boolCube` (`theorem`, L502)

```lean
theorem DPTheory.Paper05.parseval_boolCube :
∀ {m : ℕ} (f : (Fin m → Bool) → ℝ),
  ∑ S, DPTheory.Paper05.fourierCoeff f S ^ 2 = (2 ^ m)⁻¹ * ∑ z, f z ^ 2
```

### `DPTheory.Paper05.degreeOne_parseval_le` (`theorem`, L546)

```lean
theorem DPTheory.Paper05.degreeOne_parseval_le :
∀ {m : ℕ} (f : (Fin m → Bool) → ℝ),
  (∀ (z : Fin m → Bool), f z ^ 2 ≤ 1) → ∑ i, DPTheory.Paper05.fourierCoeff f {i} ^ 2 ≤ 1
```

### `DPTheory.Paper05.fourierCoeff_singleton_eq_one_sub_two_err` (`theorem`, L578)

```lean
theorem DPTheory.Paper05.fourierCoeff_singleton_eq_one_sub_two_err :
∀ {X : Type u_1} [inst : DecidableEq X] {m : ℕ} (c : Fin m → X → Bool) (x : (Fin m → Bool) → X),
  (∀ (z : Fin m → Bool) (i : Fin m), c i (x z) = z i) →
    ∀ (h : X → Bool) (i : Fin m),
      let S_X := Finset.image x Finset.univ;
      have hne := ⋯;
      DPTheory.Paper05.fourierCoeff (fun z => DPTheory.signBool (h (x z))) {i} =
        1 - 2 * DPTheory.Paper05.trueErr (DPTheory.Paper05.FinDist.uniform S_X hne) (c i) h
```

### `DPTheory.Paper05.parseval_dual_vc_bound` (`theorem`, L616)

```lean
theorem DPTheory.Paper05.parseval_dual_vc_bound :
∀ {X : Type u_1} [DecidableEq X] {C H : Set (X → Bool)} {α δ : ℝ} {μ : MeasureTheory.Measure ↑H},
  DPTheory.Paper05.IsFracCover C H α δ μ →
    α < 1 / 2 → ∀ {m : ℕ}, DPTheory.Paper05.DualShatters C m → ↑m * δ ≤ 1 / (1 - 2 * α) ^ 2
```

### `DPTheory.Paper05.sharp_dual_vc_bound_lt_quarter` (`theorem`, L700)

```lean
theorem DPTheory.Paper05.sharp_dual_vc_bound_lt_quarter :
∀ {X : Type u_1} [DecidableEq X] {C H : Set (X → Bool)} {α δ : ℝ} {μ : MeasureTheory.Measure ↑H},
  DPTheory.Paper05.IsFracCover C H α δ μ →
    α < 1 / 4 → ∀ {m : ℕ}, DPTheory.Paper05.DualShatters C m → ↑m * δ ≤ 1
```

### `DPTheory.Paper05.pureDP_dual_vc_bound` (`theorem`, L757)

```lean
theorem DPTheory.Paper05.pureDP_dual_vc_bound :
∀ {X : Type u_1} [inst : DecidableEq X] [inst_1 : MeasurableSpace X] [Nonempty X]
  {C H : Set (X → Bool)} {n : ℕ} {ε α β : ℝ} {A : (Fin n → X × Bool) → MeasureTheory.Measure ↑H},
  DPTheory.Paper05.IsPureDPPACLearner C H n ε α β A →
    α < 1 / 2 →
      β < 1 →
        ∀ {m : ℕ},
          DPTheory.Paper05.DualShatters C m → ↑m ≤ Real.exp (↑n * ε) / ((1 - β) * (1 - 2 * α) ^ 2)
```

### `DPTheory.Paper05.measurableSet_sep` (`theorem`, L794)

```lean
theorem DPTheory.Paper05.measurableSet_sep :
∀ {X : Type u_1} (C : Set (X → Bool)) (x₁ x₂ : X), MeasurableSet {c' | ↑c' x₁ ≠ ↑c' x₂}
```

### `DPTheory.Paper05.pairwise_column_separation` (`theorem`, L808)

```lean
theorem DPTheory.Paper05.pairwise_column_separation :
∀ {X : Type u_1} [DecidableEq X] {C : Set (X → Bool)} {α δ : ℝ} {μ : MeasureTheory.Measure ↑C},
  DPTheory.Paper05.IsFracCover C C α δ μ →
    α < 1 / 2 → ∀ {x₁ x₂ : X}, (∃ c ∈ C, c x₁ ≠ c x₂) → ENNReal.ofReal δ ≤ μ {c' | ↑c' x₁ ≠ ↑c' x₂}
```

### `DPTheory.Paper05.sum_choose_le_exp_pow` (`theorem`, L830)

```lean
theorem DPTheory.Paper05.sum_choose_le_exp_pow :
∀ {k d : ℕ}, 1 ≤ d → d ≤ k → ↑(∑ j ≤ d, k.choose j) ≤ (Real.exp 1 * ↑k / ↑d) ^ d
```

### `DPTheory.Paper05.dual_vc_packing_bound` (`theorem`, L883)

```lean
theorem DPTheory.Paper05.dual_vc_packing_bound :
∀ {X : Type u_1} [DecidableEq X] {C : Set (X → Bool)} {α δ : ℝ} {μ : MeasureTheory.Measure ↑C},
  DPTheory.Paper05.IsFracCover C C α δ μ →
    α < 1 / 2 →
      0 < δ →
        δ ≤ 1 →
          ∀ {dstar : ℕ},
            1 ≤ dstar →
              (∀ (m : ℕ), DPTheory.Paper05.DualShatters C m → m ≤ dstar) →
                ∀ (F : Finset X),
                  (∀ x₁ ∈ F, ∀ x₂ ∈ F, x₁ ≠ x₂ → ∃ c ∈ C, c x₁ ≠ c x₂) →
                    Real.log ↑F.card ≤
                      ↑dstar *
                        (Real.log (1 / δ) + Real.log (2 * Real.log (1 / δ) + 4 * Real.log 2 + 2) +
                            Real.log 2 +
                          1)
```

### `DPTheory.Paper05.log_two_sub_binEntNat_pos` (`theorem`, L1170)

```lean
theorem DPTheory.Paper05.log_two_sub_binEntNat_pos :
∀ {α : ℝ}, 0 < α → α < 1 / 2 → 0 < Real.log 2 - DPTheory.Paper05.binEntNat α
```

### `DPTheory.Paper05.sum_choose_le_exp_binEntNat` (`theorem`, L1199)

```lean
theorem DPTheory.Paper05.sum_choose_le_exp_binEntNat :
∀ {α : ℝ},
  0 < α →
    α < 1 / 2 →
      ∀ (d : ℕ), ↑(∑ j ≤ ⌊α * ↑d⌋₊, d.choose j) ≤ Real.exp (↑d * DPTheory.Paper05.binEntNat α)
```

### `DPTheory.Paper05.primal_vc_bound` (`theorem`, L1259)

```lean
theorem DPTheory.Paper05.primal_vc_bound :
∀ {X : Type u_1} [DecidableEq X] {C H : Set (X → Bool)} {α δ : ℝ} {μ : MeasureTheory.Measure ↑H},
  DPTheory.Paper05.IsFracCover C H α δ μ →
    0 < α →
      α < 1 / 2 →
        0 < δ →
          δ ≤ 1 →
            ∀ {S : Finset X},
              DPTheory.Paper05.PrimalShatters C S →
                ↑S.card ≤ Real.log (1 / δ) / (Real.log 2 - DPTheory.Paper05.binEntNat α)
```

### `DPTheory.Paper05.dual_vc_packing_bound_class` (`theorem`, L1382)

```lean
theorem DPTheory.Paper05.dual_vc_packing_bound_class :
∀ {X : Type u_1} [DecidableEq X] (C : Finset (X → Bool)) {α δ : ℝ} {μ : MeasureTheory.Measure ↑↑C},
  DPTheory.Paper05.IsFracCover (↑C) (↑C) α δ μ →
    α < 1 / 2 →
      0 < δ →
        δ ≤ 1 →
          ∀ {d dstar : ℕ},
            1 ≤ d →
              1 ≤ dstar →
                (∀ (S : Finset X), DPTheory.Paper05.PrimalShatters (↑C) S → S.card ≤ d) →
                  (∀ (m : ℕ), DPTheory.Paper05.DualShatters (↑C) m → m ≤ dstar) →
                    Real.log ↑C.card ≤
                      ↑d * ↑dstar *
                        (Real.log (1 / δ) + Real.log (2 * Real.log (1 / δ) + 4 * Real.log 2 + 2) +
                            Real.log 2 +
                          2)
```

### `DPTheory.Paper05.exp_one_lt_three` (`theorem`, L1556)

```lean
theorem DPTheory.Paper05.exp_one_lt_three :
Real.exp 1 < 3
```

### `DPTheory.Paper05.two_lt_exp_one` (`theorem`, L1573)

```lean
theorem DPTheory.Paper05.two_lt_exp_one :
2 < Real.exp 1
```

### `DPTheory.Paper05.one_lt_log_three` (`theorem`, L1586)

```lean
theorem DPTheory.Paper05.one_lt_log_three :
1 < Real.log 3
```

### `DPTheory.Paper05.half_lt_log_two` (`theorem`, L1592)

```lean
theorem DPTheory.Paper05.half_lt_log_two :
1 / 2 < Real.log 2
```

### `DPTheory.Paper05.log_two_lt_one` (`theorem`, L1605)

```lean
theorem DPTheory.Paper05.log_two_lt_one :
Real.log 2 < 1
```

### `DPTheory.Paper05.binEntNat_pos` (`theorem`, L1611)

```lean
theorem DPTheory.Paper05.binEntNat_pos :
∀ {α : ℝ}, 0 < α → α < 1 → 0 < DPTheory.Paper05.binEntNat α
```

### `DPTheory.Paper05.universal_double_log_floor_domain` (`theorem`, L1620)

```lean
theorem DPTheory.Paper05.universal_double_log_floor_domain :
∀ {X : Type u_1} [DecidableEq X] {C : Set (X → Bool)} {α δ : ℝ} {μ : MeasureTheory.Measure ↑C},
  DPTheory.Paper05.IsFracCover C C α δ μ →
    0 < α →
      α < 1 / 2 →
        0 < δ →
          δ ≤ 1 →
            ∀ (F : Finset X),
              3 ≤ F.card →
                (∀ x₁ ∈ F, ∀ x₂ ∈ F, x₁ ≠ x₂ → ∃ c ∈ C, c x₁ ≠ c x₂) →
                  have k' := Real.log (1 / δ);
                  have L_X := Real.log (Real.log ↑F.card);
                  L_X - Real.log (L_X + Real.log (2 * L_X + 4 * Real.log 2 + 2) + Real.log 2 + 1) -
                      2 * Real.log (1 / (1 - 2 * α)) ≤
                    k'
```

### `DPTheory.Paper05.universal_double_log_floor_domain_lt_quarter` (`theorem`, L1705)

```lean
theorem DPTheory.Paper05.universal_double_log_floor_domain_lt_quarter :
∀ {X : Type u_1} [DecidableEq X] {C : Set (X → Bool)} {α δ : ℝ} {μ : MeasureTheory.Measure ↑C},
  DPTheory.Paper05.IsFracCover C C α δ μ →
    α < 1 / 4 →
      0 < δ →
        δ ≤ 1 →
          ∀ (F : Finset X),
            3 ≤ F.card →
              (∀ x₁ ∈ F, ∀ x₂ ∈ F, x₁ ≠ x₂ → ∃ c ∈ C, c x₁ ≠ c x₂) →
                have k' := Real.log (1 / δ);
                have L_X := Real.log (Real.log ↑F.card);
                L_X - Real.log (L_X + Real.log (2 * L_X + 4 * Real.log 2 + 2) + Real.log 2 + 1) ≤ k'
```

### `DPTheory.Paper05.universal_double_log_floor_cover` (`theorem`, L1780)

```lean
theorem DPTheory.Paper05.universal_double_log_floor_cover :
∀ {X : Type u_1} [DecidableEq X] (C : Finset (X → Bool)),
  3 ≤ C.card →
    ∀ {α δ : ℝ} {μ : MeasureTheory.Measure ↑↑C},
      DPTheory.Paper05.IsFracCover (↑C) (↑C) α δ μ →
        0 < α →
          α < 1 / 2 →
            0 < δ →
              δ ≤ 1 →
                have k' := Real.log (1 / δ);
                have L := Real.log (Real.log ↑C.card);
                have C_α :=
                  Real.log (1 / ((1 - 2 * α) ^ 2 * (Real.log 2 - DPTheory.Paper05.binEntNat α)));
                L -
                      2 *
                        Real.log
                          (L + (Real.log (2 * L + 4 * Real.log 2 + 2) + Real.log 2 + 2) / 2) -
                    C_α ≤
                  k'
```

### `DPTheory.Paper05.universal_double_log_floor_cover_lt_quarter` (`theorem`, L1900)

```lean
theorem DPTheory.Paper05.universal_double_log_floor_cover_lt_quarter :
∀ {X : Type u_1} [DecidableEq X] (C : Finset (X → Bool)),
  3 ≤ C.card →
    ∀ {α δ : ℝ} {μ : MeasureTheory.Measure ↑↑C},
      DPTheory.Paper05.IsFracCover (↑C) (↑C) α δ μ →
        0 < α →
          α < 1 / 4 →
            0 < δ →
              δ ≤ 1 →
                have k' := Real.log (1 / δ);
                have L := Real.log (Real.log ↑C.card);
                have C_α := Real.log (1 / (Real.log 2 - DPTheory.Paper05.binEntNat α));
                L -
                      2 *
                        Real.log
                          (L + (Real.log (2 * L + 4 * Real.log 2 + 2) + Real.log 2 + 2) / 2) -
                    C_α ≤
                  k'
```

### `DPTheory.Paper05.IsFracCover.finite` (`theorem`, L2003)

```lean
theorem DPTheory.Paper05.IsFracCover.finite :
∀ {X : Type u_1} [DecidableEq X] {C : Set (X → Bool)} {α δ : ℝ} {μ : MeasureTheory.Measure ↑C},
  DPTheory.Paper05.IsFracCover C C α δ μ → α < 1 / 2 → 0 < δ → δ ≤ 1 → C.Finite
```

### `DPTheory.Paper05.universal_double_log_floor_cover_set` (`theorem`, L2083)

```lean
theorem DPTheory.Paper05.universal_double_log_floor_cover_set :
∀ {X : Type u_1} [inst : DecidableEq X] {C : Set (X → Bool)} {α δ : ℝ}
  {μ : MeasureTheory.Measure ↑C} (hcov : DPTheory.Paper05.IsFracCover C C α δ μ),
  0 < α →
    ∀ (hαhalf : α < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1),
      3 ≤ ⋯.toFinset.card →
        have k' := Real.log (1 / δ);
        have L := Real.log (Real.log ↑⋯.toFinset.card);
        have C_α := Real.log (1 / ((1 - 2 * α) ^ 2 * (Real.log 2 - DPTheory.Paper05.binEntNat α)));
        L - 2 * Real.log (L + (Real.log (2 * L + 4 * Real.log 2 + 2) + Real.log 2 + 2) / 2) - C_α ≤
          k'
```

### `DPTheory.Paper05.universal_double_log_floor_pureDP` (`theorem`, L2110)

```lean
theorem DPTheory.Paper05.universal_double_log_floor_pureDP :
∀ {X : Type u_1} [inst : DecidableEq X] [inst_1 : MeasurableSpace X] [Nonempty X]
  (C : Finset (X → Bool)),
  3 ≤ C.card →
    ∀ {n : ℕ} {ε α β : ℝ} {A : (Fin n → X × Bool) → MeasureTheory.Measure ↑↑C},
      DPTheory.Paper05.IsProperPureDPPACLearner (↑C) n ε α β A →
        0 ≤ ε →
          0 < α →
            α < 1 / 2 →
              0 ≤ β →
                β < 1 →
                  have L := Real.log (Real.log ↑C.card);
                  have C_α :=
                    Real.log (1 / ((1 - 2 * α) ^ 2 * (Real.log 2 - DPTheory.Paper05.binEntNat α)));
                  L -
                        2 *
                          Real.log
                            (L + (Real.log (2 * L + 4 * Real.log 2 + 2) + Real.log 2 + 2) / 2) -
                      C_α ≤
                    ↑n * ε + Real.log (1 / (1 - β))
```

### `DPTheory.Paper05.proper_pureDP_implies_finite` (`theorem`, L2145)

```lean
theorem DPTheory.Paper05.proper_pureDP_implies_finite :
∀ {X : Type u_1} [inst : DecidableEq X] [inst_1 : MeasurableSpace X] {C : Set (X → Bool)} {n : ℕ}
  {ε α β : ℝ} {A : (Fin n → X × Bool) → MeasureTheory.Measure ↑C},
  DPTheory.Paper05.IsProperPureDPPACLearner C n ε α β A →
    0 ≤ ε → α < 1 / 2 → 0 ≤ β → β < 1 → C.Finite
```

### `DPTheory.Paper05.measurableSingletonClass_of_countable` (`theorem`, L2168)

```lean
theorem DPTheory.Paper05.measurableSingletonClass_of_countable :
∀ {X : Type u_1} {H : Set (X → Bool)}, H.Countable → MeasurableSingletonClass ↑H
```

### `DPTheory.Paper05.countable_hypothesis_impossible` (`theorem`, L2199)

```lean
theorem DPTheory.Paper05.countable_hypothesis_impossible :
∀ {X : Type u_1} [inst : DecidableEq X] [inst_1 : MeasurableSpace X] {C H : Set (X → Bool)},
  C.Infinite →
    H.Countable →
      ∀ {n : ℕ} {ε α β : ℝ} {A : (Fin n → X × Bool) → MeasureTheory.Measure ↑H},
        DPTheory.Paper05.IsPureDPPACLearner C H n ε α β A → α < 1 / 2 → β < 1 → False
```

### `DPTheory.Paper05.empErrCount_sensitivity` (`theorem`, L2323)

```lean
theorem DPTheory.Paper05.empErrCount_sensitivity :
∀ {X : Type u_1} [inst : DecidableEq X] {n : ℕ} {S S' : Fin n → X × Bool},
  DPTheory.HammingAdj S S' →
    ∀ (h : X → Bool),
      |↑(DPTheory.Paper05.empErrCount S h) - ↑(DPTheory.Paper05.empErrCount S' h)| ≤ 1
```

### `DPTheory.Paper05.measurable_empErrCount` (`theorem`, L2370)

```lean
theorem DPTheory.Paper05.measurable_empErrCount :
∀ {X : Type u_1} [inst : MeasurableSpace X] [DiscreteMeasurableSpace X] {n : ℕ} (h : X → Bool),
  Measurable fun S => DPTheory.Paper05.empErrCount S h
```

### `DPTheory.Paper05.measurable_empErr` (`theorem`, L2389)

```lean
theorem DPTheory.Paper05.measurable_empErr :
∀ {X : Type u_1} [inst : MeasurableSpace X] [DiscreteMeasurableSpace X] {n : ℕ} (h : X → Bool),
  Measurable fun S => DPTheory.Paper05.empErr S h
```

### `DPTheory.Paper05.sampleMeasure_chebyshev_empErr` (`theorem`, L2394)

```lean
theorem DPTheory.Paper05.sampleMeasure_chebyshev_empErr :
∀ {X : Type u_1} [inst : MeasurableSpace X] [DiscreteMeasurableSpace X]
  (D : DPTheory.Paper05.FinDist X) (c h : X → Bool) {n : ℕ},
  1 ≤ n →
    ∀ {t : ℝ},
      0 < t →
        (DPTheory.Paper05.sampleMeasure D c n)
            {S | t ≤ |DPTheory.Paper05.empErr S h - DPTheory.Paper05.trueErr D c h|} ≤
          ENNReal.ofReal (1 / (↑n * t ^ 2))
```

### `DPTheory.Paper05.expMechHypPMF_pureDP` (`theorem`, L2604)

```lean
theorem DPTheory.Paper05.expMechHypPMF_pureDP :
∀ {X : Type u_1} {Ω : Type u_2} [inst : DecidableEq X] [inst_1 : Fintype Ω] [inst_2 : Nonempty Ω]
  [inst_3 : MeasurableSpace Ω] [MeasurableSingletonClass Ω] {n : ℕ} (hyps : Ω → X → Bool) {ε : ℝ},
  0 ≤ ε →
    DPTheory.PureDP (fun S => (DPTheory.Paper05.expMechHypPMF hyps ε S).toMeasure)
      DPTheory.HammingAdj ε
```

### `DPTheory.Paper05.expMechHypPMF_bad_prob_le` (`theorem`, L2617)

```lean
theorem DPTheory.Paper05.expMechHypPMF_bad_prob_le :
∀ {X : Type u_1} {Ω : Type u_2} [DecidableEq X] [inst : MeasurableSpace X]
  [DiscreteMeasurableSpace X] [inst_2 : Fintype Ω] [inst_3 : Nonempty Ω]
  [inst_4 : MeasurableSpace Ω] [MeasurableSingletonClass Ω] [DiscreteMeasurableSpace Ω]
  (hyps : Ω → X → Bool) (D : DPTheory.Paper05.FinDist X) (c : X → Bool) {n : ℕ},
  1 ≤ n →
    ∀ {ε α γ : ℝ},
      0 ≤ ε →
        0 < γ →
          (∃ ω_good, DPTheory.Paper05.trueErr D c (hyps ω_good) ≤ α - 3 * γ) →
            ∫⁻ (S : Fin n → X × Bool),
                (DPTheory.Paper05.expMechHypPMF hyps ε S).toMeasure
                  {ω |
                    α <
                      DPTheory.Paper05.trueErr D c (hyps ω)} ∂DPTheory.Paper05.sampleMeasure D c n ≤
              ENNReal.ofReal
                (↑(Fintype.card Ω) / (↑n * γ ^ 2) +
                  ↑(Fintype.card Ω) * Real.exp (-(ε * (↑n * γ) / 2)))
```

### `DPTheory.Paper05.finite_admits_proper_pureDP` (`theorem`, L2726)

```lean
theorem DPTheory.Paper05.finite_admits_proper_pureDP :
∀ {X : Type u_1} [inst : DecidableEq X] [inst_1 : MeasurableSpace X] [DiscreteMeasurableSpace X]
  (C : Finset (X → Bool)),
  C.Nonempty →
    ∀ {ε α β : ℝ},
      0 < ε →
        0 < α →
          0 < β →
            have n := ⌈Real.log (↑C.card / β) / (α * (1 - Real.exp (-(ε / 2))))⌉₊;
            ∃ A, DPTheory.Paper05.IsProperPureDPPACLearner (↑C) n ε α β A
```

### `DPTheory.Paper05.infinite_class_dichotomy` (`theorem`, L2950)

```lean
theorem DPTheory.Paper05.infinite_class_dichotomy :
∀ {X : Type u_1} [inst : DecidableEq X] [inst_1 : MeasurableSpace X] [DiscreteMeasurableSpace X]
  (C : Set (X → Bool)),
  C.Nonempty →
    ∀ {ε α β : ℝ},
      0 < ε →
        0 < α →
          α < 1 / 2 →
            0 < β →
              β < 1 → ((∃ n A, DPTheory.Paper05.IsProperPureDPPACLearner C n ε α β A) ↔ C.Finite)
```

### `DPTheory.Paper05.pointConcept_injective` (`theorem`, L2982)

```lean
theorem DPTheory.Paper05.pointConcept_injective :
∀ {X : Type u_1} [inst : DecidableEq X], Function.Injective DPTheory.Paper05.pointConcept
```

### `DPTheory.Paper05.point_proper_pureDP_lower_bound` (`theorem`, L2988)

```lean
theorem DPTheory.Paper05.point_proper_pureDP_lower_bound :
∀ {N n : ℕ},
  1 ≤ N →
    ∀ {ε α β : ℝ}
      {A : (Fin n → Fin N × Bool) → MeasureTheory.Measure ↑(DPTheory.Paper05.POINT (Fin N))},
      DPTheory.Paper05.IsProperPureDPPACLearner (DPTheory.Paper05.POINT (Fin N)) n ε α β A →
        α < 1 →
          β < 1 → ↑N * (1 - β) ≤ Real.exp (↑n * ε) ∧ Real.log ↑N - Real.log (1 / (1 - β)) ≤ ↑n * ε
```

### `DPTheory.Paper05.instIsProbabilityMeasureUnifFin` (`theorem`, L3069)

```lean
theorem DPTheory.Paper05.instIsProbabilityMeasureUnifFin :
∀ (m : ℕ) [inst : NeZero m], MeasureTheory.IsProbabilityMeasure (DPTheory.Paper05.unifFin m)
```

### `DPTheory.Paper05.instIsProbabilityMeasureHashMeasure` (`theorem`, L3078)

```lean
theorem DPTheory.Paper05.instIsProbabilityMeasureHashMeasure :
∀ (X : Type u_1) (m : ℕ) [inst : NeZero m],
  MeasureTheory.IsProbabilityMeasure (DPTheory.Paper05.hashMeasure X m)
```

### `DPTheory.Paper05.hashMeasure_collision` (`theorem`, L3082)

```lean
theorem DPTheory.Paper05.hashMeasure_collision :
∀ {X : Type u_1} [DecidableEq X] {m : ℕ} [inst : NeZero m] {a x : X},
  x ≠ a → (DPTheory.Paper05.hashMeasure X m) {g | g x = g a} = (↑m)⁻¹
```

### `DPTheory.Paper05.point_improper_pureDP_upper_bound_any` (`theorem`, L3186)

```lean
theorem DPTheory.Paper05.point_improper_pureDP_upper_bound_any :
∀ {ε α β : ℝ},
  0 < ε →
    0 < α →
      0 < β →
        β < 1 →
          ∃ n₀,
            ∀ (X : Type u_1) [inst : DecidableEq X] [inst_1 : MeasurableSpace X]
              [DiscreteMeasurableSpace X],
              ∃ A,
                DPTheory.Paper05.IsPureDPPACLearner (DPTheory.Paper05.POINT X) Set.univ n₀ ε α β A
```

### `DPTheory.Paper05.point_improper_pureDP_upper_bound` (`theorem`, L3377)

```lean
theorem DPTheory.Paper05.point_improper_pureDP_upper_bound :
∀ {ε α β : ℝ},
  0 < ε →
    0 < α →
      0 < β →
        β < 1 →
          ∃ n₀,
            ∀ (N : ℕ),
              1 ≤ N →
                ∃ A,
                  DPTheory.Paper05.IsPureDPPACLearner (DPTheory.Paper05.POINT (Fin N)) Set.univ n₀ ε
                    α β A
```

### `DPTheory.Paper05.proper_vs_improper_separation` (`theorem`, L3388)

```lean
theorem DPTheory.Paper05.proper_vs_improper_separation :
∀ {ε α β : ℝ},
  0 < ε →
    0 < α →
      α < 1 / 2 →
        0 < β →
          β < 1 →
            ∃ n₀,
              (∀ (N : ℕ),
                  1 ≤ N →
                    (∃ A,
                        DPTheory.Paper05.IsPureDPPACLearner (DPTheory.Paper05.POINT (Fin N))
                          Set.univ n₀ ε α β A) ∧
                      ∀ (n : ℕ)
                        (A :
                          (Fin n → Fin N × Bool) →
                            MeasureTheory.Measure ↑(DPTheory.Paper05.POINT (Fin N))),
                        DPTheory.Paper05.IsProperPureDPPACLearner (DPTheory.Paper05.POINT (Fin N)) n
                            ε α β A →
                          Real.log ↑N - Real.log (1 / (1 - β)) ≤ ↑n * ε) ∧
                ∀ (M : ℝ),
                  ∃ N,
                    1 ≤ N ∧
                      (∃ A,
                          DPTheory.Paper05.IsPureDPPACLearner (DPTheory.Paper05.POINT (Fin N))
                            Set.univ n₀ ε α β A) ∧
                        ∀ (n : ℕ)
                          (A :
                            (Fin n → Fin N × Bool) →
                              MeasureTheory.Measure ↑(DPTheory.Paper05.POINT (Fin N))),
                          DPTheory.Paper05.IsProperPureDPPACLearner (DPTheory.Paper05.POINT (Fin N))
                              n ε α β A →
                            M < ↑n
```

### `DPTheory.Paper05.point_nat_not_properly_learnable` (`theorem`, L3429)

```lean
theorem DPTheory.Paper05.point_nat_not_properly_learnable :
∀ {ε α β : ℝ},
  0 ≤ ε →
    α < 1 / 2 →
      0 ≤ β →
        β < 1 →
          ¬∃ n A, DPTheory.Paper05.IsProperPureDPPACLearner (DPTheory.Paper05.POINT ℕ) n ε α β A
```

### `DPTheory.Paper05.point_nat_separation` (`theorem`, L3440)

```lean
theorem DPTheory.Paper05.point_nat_separation :
∀ {ε α β : ℝ},
  0 < ε →
    0 < α →
      α < 1 / 2 →
        0 < β →
          β < 1 →
            (∃ n A,
                DPTheory.Paper05.IsPureDPPACLearner (DPTheory.Paper05.POINT ℕ) Set.univ n ε α β A) ∧
              ¬∃ n A, DPTheory.Paper05.IsProperPureDPPACLearner (DPTheory.Paper05.POINT ℕ) n ε α β A
```

## 3. Compiled Non-Vacuity Witnesses (3)

### `DPTheory.Paper05.witness_universal_double_log_floor_pureDP_concrete` (`theorem`, L3458)

```lean
theorem DPTheory.Paper05.witness_universal_double_log_floor_pureDP_concrete :
have C := Finset.univ;
have n := ⌈Real.log (↑C.card / (1 / 4)) / (1 / 4 * (1 - Real.exp (-(1 / 2))))⌉₊;
C.card = 4 ∧
  ∃ A,
    DPTheory.Paper05.IsProperPureDPPACLearner (↑C) n 1 (1 / 4) (1 / 4) A ∧
      have L := Real.log (Real.log 4);
      have C_α :=
        Real.log (1 / ((1 - 2 * (1 / 4)) ^ 2 * (Real.log 2 - DPTheory.Paper05.binEntNat (1 / 4))));
      L - 2 * Real.log (L + (Real.log (2 * L + 4 * Real.log 2 + 2) + Real.log 2 + 2) / 2) - C_α ≤
        ↑n * 1 + Real.log (1 / (1 - 1 / 4))
```

### `DPTheory.Paper05.witness_point4_proper_upper_and_lower` (`theorem`, L3483)

```lean
theorem DPTheory.Paper05.witness_point4_proper_upper_and_lower :
have Cfin := Finset.image DPTheory.Paper05.pointConcept Finset.univ;
have n := ⌈Real.log (↑Cfin.card / (1 / 4)) / (1 / 4 * (1 - Real.exp (-(1 / 2))))⌉₊;
∃ A,
  DPTheory.Paper05.IsProperPureDPPACLearner (DPTheory.Paper05.POINT (Fin 4)) n 1 (1 / 4) (1 / 4) A ∧
    4 * (1 - 1 / 4) ≤ Real.exp (↑n * 1) ∧ Real.log 4 - Real.log (1 / (1 - 1 / 4)) ≤ ↑n * 1
```

### `DPTheory.Paper05.witness_point_nat_separation_and_dichotomy_concrete` (`theorem`, L3514)

```lean
theorem DPTheory.Paper05.witness_point_nat_separation_and_dichotomy_concrete :
(∃ n A,
    DPTheory.Paper05.IsPureDPPACLearner (DPTheory.Paper05.POINT ℕ) Set.univ n 1 (1 / 4) (1 / 4) A) ∧
  (¬∃ n A,
        DPTheory.Paper05.IsProperPureDPPACLearner (DPTheory.Paper05.POINT ℕ) n 1 (1 / 4) (1 / 4)
          A) ∧
    ∃ n A,
      DPTheory.Paper05.IsProperPureDPPACLearner (DPTheory.Paper05.POINT (Fin 2)) n 1 (1 / 4) (1 / 4)
        A
```

## 4. Negative-Control / Anti-Gaming Theorems (3)

### `DPTheory.Paper05.neg_ctrl_zero_measure_not_learner_or_cover` (`theorem`, L3533)

```lean
theorem DPTheory.Paper05.neg_ctrl_zero_measure_not_learner_or_cover :
∀ (ε α β δ : ℝ),
  have M0 := fun x => 0;
  DPTheory.PureDP M0 DPTheory.HammingAdj ε ∧
    ¬DPTheory.ProbPureDP M0 DPTheory.HammingAdj ε ∧
      ¬DPTheory.Paper05.IsProperPureDPPACLearner (DPTheory.Paper05.POINT (Fin 2)) 1 ε α β M0 ∧
        ¬DPTheory.Paper05.IsFracCover (DPTheory.Paper05.POINT (Fin 2))
            (DPTheory.Paper05.POINT (Fin 2)) α δ 0
```

### `DPTheory.Paper05.neg_ctrl_deterministic_point_learner_not_pureDP` (`theorem`, L3552)

```lean
theorem DPTheory.Paper05.neg_ctrl_deterministic_point_learner_not_pureDP :
have A_det := fun S => MeasureTheory.Measure.dirac ⟨DPTheory.Paper05.pointConcept (S 0).1, ⋯⟩;
(∀ (ε : ℝ), ¬DPTheory.PureDP A_det DPTheory.HammingAdj ε) ∧
  ∀ (ε α β : ℝ),
    ¬DPTheory.Paper05.IsProperPureDPPACLearner (DPTheory.Paper05.POINT (Fin 2)) 1 ε α β A_det
```

### `DPTheory.Paper05.neg_ctrl_dirac_not_fracCover_point2` (`theorem`, L3587)

```lean
theorem DPTheory.Paper05.neg_ctrl_dirac_not_fracCover_point2 :
∀ {δ : ℝ},
  0 < δ →
    have μ := MeasureTheory.Measure.dirac ⟨DPTheory.Paper05.pointConcept 0, ⋯⟩;
    MeasureTheory.IsProbabilityMeasure μ ∧
      ¬DPTheory.Paper05.IsFracCover (DPTheory.Paper05.POINT (Fin 2))
          (DPTheory.Paper05.POINT (Fin 2)) (1 / 4) δ μ
```

## 5. Index of Remaining Public Declarations (1)

| Line | Kind | Declaration |
|---:|---|---|
| L3061 | `def` | `DPTheory.Paper05.hashHyp` |
