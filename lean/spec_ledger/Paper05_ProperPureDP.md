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
| Headline Transitive Local Defs Included | 15 / 15 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 3 |
| Negative-Control / Anti-Gaming Theorems | 3 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (18)

### `DPTheory.Paper05.FinDist` (`structure`, L95)

```lean
structure DPTheory.Paper05.FinDist : Type u_1 → Type u_1 where
  .supp : {X : Type u_1} → DPTheory.Paper05.FinDist X → Finset X
  .weight : {X : Type u_1} → DPTheory.Paper05.FinDist X → X → ℝ
  .weight_nonneg : ∀ {X : Type u_1} (self : DPTheory.Paper05.FinDist X) (x : X), 0 ≤ self.weight x
  .weight_eq_zero_of_notMem : ∀ {X : Type u_1} (self : DPTheory.Paper05.FinDist X), ∀ x ∉ self.supp, self.weight x = 0
  .sum_weight : ∀ {X : Type u_1} (self : DPTheory.Paper05.FinDist X), ∑ x ∈ self.supp, self.weight x = 1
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

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (20)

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

### `DPTheory.Paper05.pairwise_column_separation` (`theorem`, L808)

```lean
theorem DPTheory.Paper05.pairwise_column_separation :
∀ {X : Type u_1} [DecidableEq X] {C : Set (X → Bool)} {α δ : ℝ} {μ : MeasureTheory.Measure ↑C},
  DPTheory.Paper05.IsFracCover C C α δ μ →
    α < 1 / 2 → ∀ {x₁ x₂ : X}, (∃ c ∈ C, c x₁ ≠ c x₂) → ENNReal.ofReal δ ≤ μ {c' | ↑c' x₁ ≠ ↑c' x₂}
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

## 5. Index of Remaining Public Declarations (61)

| Line | Kind | Declaration |
|---:|---|---|
| L110 | `def` | `DPTheory.Paper05.FinDist.dirac` |
| L120 | `def` | `DPTheory.Paper05.FinDist.twoPoint` |
| L132 | `def` | `DPTheory.Paper05.FinDist.uniform` |
| L153 | `theorem` | `DPTheory.Paper05.trueErr_nonneg` |
| L159 | `theorem` | `DPTheory.Paper05.trueErr_le_one` |
| L170 | `theorem` | `DPTheory.Paper05.trueErr_self` |
| L174 | `theorem` | `DPTheory.Paper05.trueErr_comm` |
| L182 | `theorem` | `DPTheory.Paper05.trueErr_triangle` |
| L191 | `theorem` | `DPTheory.Paper05.trueErr_dirac` |
| L195 | `theorem` | `DPTheory.Paper05.trueErr_twoPoint` |
| L202 | `theorem` | `DPTheory.Paper05.trueErr_uniform` |
| L211 | `theorem` | `DPTheory.Paper05.measurable_trueErr` |
| L225 | `theorem` | `DPTheory.Paper05.measurableSet_errorBall` |
| L239 | `theorem` | `DPTheory.Paper05.prod_weight_nonneg` |
| L243 | `theorem` | `DPTheory.Paper05.sum_prod_weight` |
| L252 | `theorem` | `DPTheory.Paper05.instIsProbabilityMeasureSampleMeasure` |
| L263 | `theorem` | `DPTheory.Paper05.lintegral_sampleMeasure` |
| L274 | `theorem` | `DPTheory.Paper05.lintegral_sampleMeasure_of_measurableSingleton` |
| L287 | `theorem` | `DPTheory.Paper05.sampleMeasure_apply` |
| L331 | `theorem` | `DPTheory.Paper05.IsPureDPPACLearner.to_fracCover` |
| L366 | `theorem` | `DPTheory.Paper05.signBool_mul_self` |
| L369 | `theorem` | `DPTheory.Paper05.signBool_sq` |
| L372 | `theorem` | `DPTheory.Paper05.signBool_not` |
| L375 | `theorem` | `DPTheory.Paper05.signBool_mul_eq_one_sub_two_ne` |
| L379 | `def` | `DPTheory.Paper05.walshChar` |
| L386 | `theorem` | `DPTheory.Paper05.walshChar_empty` |
| L390 | `theorem` | `DPTheory.Paper05.walshChar_singleton` |
| L395 | `theorem` | `DPTheory.Paper05.walshChar_mul` |
| L424 | `theorem` | `DPTheory.Paper05.walshChar_sum_eq` |
| L464 | `theorem` | `DPTheory.Paper05.walshChar_orthogonality` |
| L473 | `theorem` | `DPTheory.Paper05.walshChar_dual_orthogonality` |
| L498 | `def` | `DPTheory.Paper05.fourierCoeff` |
| L502 | `theorem` | `DPTheory.Paper05.parseval_boolCube` |
| L546 | `theorem` | `DPTheory.Paper05.degreeOne_parseval_le` |
| L578 | `theorem` | `DPTheory.Paper05.fourierCoeff_singleton_eq_one_sub_two_err` |
| L616 | `theorem` | `DPTheory.Paper05.parseval_dual_vc_bound` |
| L700 | `theorem` | `DPTheory.Paper05.sharp_dual_vc_bound_lt_quarter` |
| L794 | `theorem` | `DPTheory.Paper05.measurableSet_sep` |
| L830 | `theorem` | `DPTheory.Paper05.sum_choose_le_exp_pow` |
| L1170 | `theorem` | `DPTheory.Paper05.log_two_sub_binEntNat_pos` |
| L1199 | `theorem` | `DPTheory.Paper05.sum_choose_le_exp_binEntNat` |
| L1259 | `theorem` | `DPTheory.Paper05.primal_vc_bound` |
| L1556 | `theorem` | `DPTheory.Paper05.exp_one_lt_three` |
| L1573 | `theorem` | `DPTheory.Paper05.two_lt_exp_one` |
| L1586 | `theorem` | `DPTheory.Paper05.one_lt_log_three` |
| L1592 | `theorem` | `DPTheory.Paper05.half_lt_log_two` |
| L1605 | `theorem` | `DPTheory.Paper05.log_two_lt_one` |
| L1611 | `theorem` | `DPTheory.Paper05.binEntNat_pos` |
| L1620 | `theorem` | `DPTheory.Paper05.universal_double_log_floor_domain` |
| L1705 | `theorem` | `DPTheory.Paper05.universal_double_log_floor_domain_lt_quarter` |
| L2003 | `theorem` | `DPTheory.Paper05.IsFracCover.finite` |
| L2083 | `theorem` | `DPTheory.Paper05.universal_double_log_floor_cover_set` |
| L2168 | `theorem` | `DPTheory.Paper05.measurableSingletonClass_of_countable` |
| L2370 | `theorem` | `DPTheory.Paper05.measurable_empErrCount` |
| L2389 | `theorem` | `DPTheory.Paper05.measurable_empErr` |
| L2394 | `theorem` | `DPTheory.Paper05.sampleMeasure_chebyshev_empErr` |
| L2982 | `theorem` | `DPTheory.Paper05.pointConcept_injective` |
| L3061 | `def` | `DPTheory.Paper05.hashHyp` |
| L3069 | `theorem` | `DPTheory.Paper05.instIsProbabilityMeasureUnifFin` |
| L3078 | `theorem` | `DPTheory.Paper05.instIsProbabilityMeasureHashMeasure` |
| L3082 | `theorem` | `DPTheory.Paper05.hashMeasure_collision` |
