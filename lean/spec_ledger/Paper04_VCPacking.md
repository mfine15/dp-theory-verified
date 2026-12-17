# Kernel SpecAudit Ledger: `Paper04_VCPacking.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/Paper04_VCPacking.lean` |
| Module | `DPTheory.Papers.Paper04_VCPacking` |
| SHA-256 | `271d0f5091c71c9ef2e1fd5fa88a86a03b6f63992ddd4ba28104671f3d2d434e` |
| Line Count | 4,308 |
| Total Local Kernel Declarations | 297 |
| User-Visible Declarations | 138 (136 public, 2 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 0 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 33 / 33 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 3 |
| Negative-Control / Anti-Gaming Theorems | 4 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (33)

### `DPTheory.Paper04.IsProbDist` (`def`, L85)

```lean
def DPTheory.Paper04.IsProbDist :
{X : Type u_1} → [Fintype X] → (X → ℝ) → Prop
:=
fun {X} [Fintype X] D => (∀ (x : X), 0 ≤ D x) ∧ ∑ x, D x = 1
```

### `DPTheory.Paper04.pmfToDist` (`def`, L89)

```lean
def DPTheory.Paper04.pmfToDist :
{X : Type u_1} → PMF X → X → ℝ
:=
fun {X} p x => (p x).toReal
```

### `DPTheory.Paper04.conceptErr` (`def`, L103)

```lean
def DPTheory.Paper04.conceptErr :
{X : Type u_1} → [Fintype X] → (X → ℝ) → (X → Bool) → (X → Bool) → ℝ
:=
fun {X} [Fintype X] D c h => ∑ x, if h x ≠ c x then D x else 0
```

### `DPTheory.Paper04.disagreementOverlap` (`def`, L108)

```lean
def DPTheory.Paper04.disagreementOverlap :
{X : Type u_1} → [Fintype X] → (X → ℝ) → (X → Bool) → (X → ℝ) → (X → Bool) → ℝ
:=
fun {X} [Fintype X] D₁ c₁ D₂ c₂ => ∑ x, if c₁ x ≠ c₂ x then min (D₁ x) (D₂ x) else 0
```

### `DPTheory.Paper04.AlphaConflict` (`def`, L113)

```lean
def DPTheory.Paper04.AlphaConflict :
{X : Type u_1} → [Fintype X] → ℝ → (X → ℝ) → (X → Bool) → (X → ℝ) → (X → Bool) → Prop
:=
fun {X} [Fintype X] α D₁ c₁ D₂ c₂ =>
  ∀ (h : X → Bool),
    ¬(DPTheory.Paper04.conceptErr D₁ c₁ h ≤ α ∧ DPTheory.Paper04.conceptErr D₂ c₂ h ≤ α)
```

### `DPTheory.Paper04.accurateHypotheses` (`def`, L118)

```lean
def DPTheory.Paper04.accurateHypotheses :
{X : Type u_1} → [Fintype X] → ℝ → (X → ℝ) → (X → Bool) → Set (X → Bool)
:=
fun {X} [Fintype X] α D c => {h | DPTheory.Paper04.conceptErr D c h ≤ α}
```

### `DPTheory.Paper04.conceptSupport` (`def`, L122)

```lean
def DPTheory.Paper04.conceptSupport :
{X : Type u_1} → [Fintype X] → (X → Bool) → Finset X
:=
fun {X} [Fintype X] c => {x | c x = true}
```

### `DPTheory.Paper04.conceptFamily` (`def`, L126)

```lean
def DPTheory.Paper04.conceptFamily :
{X : Type u_1} → [Fintype X] → [DecidableEq X] → Finset (X → Bool) → Finset (Finset X)
:=
fun {X} [Fintype X] [DecidableEq X] C => Finset.image DPTheory.Paper04.conceptSupport C
```

### `DPTheory.Paper04.classVCDim` (`def`, L130)

```lean
def DPTheory.Paper04.classVCDim :
{X : Type u_1} → [Fintype X] → [DecidableEq X] → Finset (X → Bool) → ℕ
:=
fun {X} [Fintype X] [DecidableEq X] C => (DPTheory.Paper04.conceptFamily C).vcDim
```

### `DPTheory.Paper04.optimalHypothesis` (`def`, L344)

```lean
def DPTheory.Paper04.optimalHypothesis :
{X : Type u_1} → (X → ℝ) → (X → Bool) → (X → ℝ) → (X → Bool) → X → Bool
:=
fun {X} D₁ c₁ D₂ c₂ x => if c₁ x = c₂ x then c₁ x else if D₂ x ≤ D₁ x then c₁ x else c₂ x
```

### `DPTheory.Paper04.peelDist` (`def`, L924)

```lean
def DPTheory.Paper04.peelDist :
{X : Type u_1} → (X → ℝ) → (X → ℝ) → X → ℝ
:=
fun {X} D P x => max (D x - P x) 0
```

### `DPTheory.Paper04.prop1AsymptoticError` (`def`, L1564)

```lean
def DPTheory.Paper04.prop1AsymptoticError :
ℝ → ℝ
:=
fun γ => (15 + 2 * Real.log (1 + Real.log (1 / γ))) / Real.log (1 / γ)
```

### `DPTheory.Paper04.MeasurableConcept` (`def`, L1882)

```lean
def DPTheory.Paper04.MeasurableConcept :
{X : Type u_1} → [MeasurableSpace X] → (X → Bool) → Prop
:=
fun {X} [MeasurableSpace X] c => MeasurableSet {x | c x = true}
```

### `DPTheory.Paper04.measConceptErr` (`def`, L1933)

```lean
def DPTheory.Paper04.measConceptErr :
{X : Type u_1} → [inst : MeasurableSpace X] → MeasureTheory.Measure X → (X → Bool) → (X → Bool) → ℝ
:=
fun {X} [MeasurableSpace X] D c h => (D {x | h x ≠ c x}).toReal
```

### `DPTheory.Paper04.measDisagreementOverlapWith` (`def`, L1944)

```lean
def DPTheory.Paper04.measDisagreementOverlapWith :
{X : Type u_1} →
  [inst : MeasurableSpace X] →
    MeasureTheory.Measure X →
      MeasureTheory.Measure X → (X → Bool) → MeasureTheory.Measure X → (X → Bool) → ℝ
:=
fun {X} [MeasurableSpace X] μ D₁ c₁ D₂ c₂ =>
  (∫⁻ (x : X) in {x | c₁ x ≠ c₂ x}, min (D₁.rnDeriv μ x) (D₂.rnDeriv μ x) ∂μ).toReal
```

### `DPTheory.Paper04.measDisagreementOverlap` (`def`, L1950)

```lean
def DPTheory.Paper04.measDisagreementOverlap :
{X : Type u_1} →
  [inst : MeasurableSpace X] →
    MeasureTheory.Measure X → (X → Bool) → MeasureTheory.Measure X → (X → Bool) → ℝ
:=
fun {X} [MeasurableSpace X] D₁ c₁ D₂ c₂ =>
  DPTheory.Paper04.measDisagreementOverlapWith (D₁ + D₂) D₁ c₁ D₂ c₂
```

### `DPTheory.Paper04.MeasAlphaConflict` (`def`, L1957)

```lean
def DPTheory.Paper04.MeasAlphaConflict :
{X : Type u_1} →
  [inst : MeasurableSpace X] →
    ℝ → MeasureTheory.Measure X → (X → Bool) → MeasureTheory.Measure X → (X → Bool) → Prop
:=
fun {X} [MeasurableSpace X] α D₁ c₁ D₂ c₂ =>
  ∀ (h : X → Bool),
    DPTheory.Paper04.MeasurableConcept h →
      ¬(DPTheory.Paper04.measConceptErr D₁ c₁ h ≤ α ∧ DPTheory.Paper04.measConceptErr D₂ c₂ h ≤ α)
```

### `DPTheory.Paper04.measOptimalHypothesis` (`def`, L1964)

```lean
def DPTheory.Paper04.measOptimalHypothesis :
{X : Type u_1} →
  [inst : MeasurableSpace X] →
    MeasureTheory.Measure X →
      MeasureTheory.Measure X → MeasureTheory.Measure X → (X → Bool) → (X → Bool) → X → Bool
:=
fun {X} [MeasurableSpace X] D₁ D₂ μ c₁ c₂ x =>
  if c₁ x = c₂ x then c₁ x else if D₂.rnDeriv μ x ≤ D₁.rnDeriv μ x then c₁ x else c₂ x
```

### `DPTheory.Paper04.SetShatters` (`def`, L2231)

```lean
def DPTheory.Paper04.SetShatters :
{X : Type u_1} → Set (X → Bool) → Finset X → Prop
:=
fun {X} C s => ∀ (f : ↥s → Bool), ∃ c ∈ C, ∀ (x : ↥s), c ↑x = f x
```

### `DPTheory.Paper04.HasVCDimLe` (`def`, L2236)

```lean
def DPTheory.Paper04.HasVCDimLe :
{X : Type u_1} → Set (X → Bool) → ℕ → Prop
:=
fun {X} C v => ∀ (s : Finset X), DPTheory.Paper04.SetShatters C s → s.card ≤ v
```

### `DPTheory.Paper04.metricPackingNumber` (`def`, L2517)

```lean
def DPTheory.Paper04.metricPackingNumber :
{M : Type u_1} → [PseudoMetricSpace M] → Set M → ℝ → ENNReal
:=
fun {M} [PseudoMetricSpace M] P sep =>
  ⨆ P₀, ⨆ (_ : ↑P₀ ⊆ P), ⨆ (_ : ∀ x ∈ P₀, ∀ y ∈ P₀, x ≠ y → sep ≤ dist x y), ↑P₀.card
```

### `DPTheory.Paper04.labeledSampleMeasure` (`def`, L2769)

```lean
def DPTheory.Paper04.labeledSampleMeasure :
{X : Type u_1} →
  (n : ℕ) →
    [inst : MeasurableSpace (Fin n → X × Bool)] →
      (X → ℝ) → (X → Bool) → MeasureTheory.Measure (Fin n → X × Bool)
:=
fun {X} n [MeasurableSpace (Fin n → X × Bool)] D c =>
  MeasureTheory.Measure.sum fun xs =>
    ENNReal.ofReal (∏ i, D (xs i)) • MeasureTheory.Measure.dirac fun i => (xs i, c (xs i))
```

### `DPTheory.Paper04.IsPureDPPACLearner` (`def`, L2806)

```lean
def DPTheory.Paper04.IsPureDPPACLearner :
{X : Type u_1} →
  [Fintype X] →
    [DecidableEq X] →
      (n : ℕ) →
        [inst : MeasurableSpace (Fin n → X × Bool)] →
          [DiscreteMeasurableSpace (Fin n → X × Bool)] →
            [inst : MeasurableSpace (X → Bool)] →
              [DiscreteMeasurableSpace (X → Bool)] →
                Finset (X → Bool) →
                  ℝ → ℝ → ℝ → ((Fin n → X × Bool) → MeasureTheory.Measure (X → Bool)) → Prop
:=
fun {X} [Fintype X] [DecidableEq X] n [MeasurableSpace (Fin n → X × Bool)]
    [DiscreteMeasurableSpace (Fin n → X × Bool)] [MeasurableSpace (X → Bool)]
    [DiscreteMeasurableSpace (X → Bool)] C ε α β_err A =>
  DPTheory.ProbPureDP A DPTheory.HammingAdj ε ∧
    0 ≤ β_err ∧
      β_err < 1 ∧
        ∀ c ∈ C,
          ∀ (D : X → ℝ),
            DPTheory.Paper04.IsProbDist D →
              ENNReal.ofReal (1 - β_err) ≤
                ∫⁻ (S : Fin n → X × Bool),
                  (A S)
                    (DPTheory.Paper04.accurateHypotheses α D
                      c) ∂DPTheory.Paper04.labeledSampleMeasure n D c
```

### `DPTheory.Paper04.IsApproxDPPACLearner` (`def`, L2822)

```lean
def DPTheory.Paper04.IsApproxDPPACLearner :
{X : Type u_1} →
  [Fintype X] →
    [DecidableEq X] →
      (n : ℕ) →
        [inst : MeasurableSpace (Fin n → X × Bool)] →
          [DiscreteMeasurableSpace (Fin n → X × Bool)] →
            [inst : MeasurableSpace (X → Bool)] →
              [DiscreteMeasurableSpace (X → Bool)] →
                Finset (X → Bool) →
                  ℝ → ℝ → ℝ → ℝ → ((Fin n → X × Bool) → MeasureTheory.Measure (X → Bool)) → Prop
:=
fun {X} [Fintype X] [DecidableEq X] n [MeasurableSpace (Fin n → X × Bool)]
    [DiscreteMeasurableSpace (Fin n → X × Bool)] [MeasurableSpace (X → Bool)]
    [DiscreteMeasurableSpace (X → Bool)] C ε δ α β_err A =>
  DPTheory.ProbApproxDP A DPTheory.HammingAdj ε δ ∧
    δ < 1 ∧
      0 ≤ β_err ∧
        β_err < 1 ∧
          ∀ c ∈ C,
            ∀ (D : X → ℝ),
              DPTheory.Paper04.IsProbDist D →
                ENNReal.ofReal (1 - β_err) ≤
                  ∫⁻ (S : Fin n → X × Bool),
                    (A S)
                      (DPTheory.Paper04.accurateHypotheses α D
                        c) ∂DPTheory.Paper04.labeledSampleMeasure n D c
```

### `DPTheory.Paper04.treeNode` (`def`, L3310)

```lean
def DPTheory.Paper04.treeNode :
(k : ℕ) → Fin k → ℕ → ℕ
:=
fun k ℓ p => p * 2 ^ (k - ↑ℓ) + 2 ^ (k - ↑ℓ - 1) - 1
```

### `DPTheory.Paper04.treePathNode` (`def`, L3351)

```lean
def DPTheory.Paper04.treePathNode :
(k : ℕ) → Fin (2 ^ k) → Fin k → Fin (2 ^ k - 1)
:=
fun k t ℓ => ⟨DPTheory.Paper04.treeNode k ℓ (↑t / 2 ^ (k - ↑ℓ)), ⋯⟩
```

### `DPTheory.Paper04.treePath` (`def`, L3383)

```lean
def DPTheory.Paper04.treePath :
(k : ℕ) → Fin (2 ^ k) → Finset (Fin (2 ^ k - 1))
:=
fun k t => Finset.image (DPTheory.Paper04.treePathNode k t) Finset.univ
```

### `DPTheory.Paper04.treeDist` (`def`, L3392)

```lean
def DPTheory.Paper04.treeDist :
(k : ℕ) → Fin (2 ^ k) → Fin (2 ^ k - 1) → ℝ
:=
fun k t u => if u ∈ DPTheory.Paper04.treePath k t then 1 / ↑k else 0
```

### `DPTheory.Paper04.treeConcept` (`def`, L3403)

```lean
def DPTheory.Paper04.treeConcept :
(k : ℕ) → Fin (2 ^ k) → Fin (2 ^ k - 1) → Bool
:=
fun k t u => decide (↑u < ↑t)
```

### `DPTheory.Paper04.treeClass` (`def`, L3407)

```lean
def DPTheory.Paper04.treeClass :
(k : ℕ) → Finset (Fin (2 ^ k - 1) → Bool)
:=
fun k => Finset.image (DPTheory.Paper04.treeConcept k) Finset.univ
```

### `DPTheory.Paper04.prodTreeConcept` (`def`, L3583)

```lean
def DPTheory.Paper04.prodTreeConcept :
(k v : ℕ) → (Fin v → Fin (2 ^ k)) → Fin v × Fin (2 ^ k - 1) → Bool
:=
fun k v t p => DPTheory.Paper04.treeConcept k (t p.1) p.2
```

### `DPTheory.Paper04.prodTreeClass` (`def`, L3588)

```lean
def DPTheory.Paper04.prodTreeClass :
(k v : ℕ) → Finset (Fin v × Fin (2 ^ k - 1) → Bool)
:=
fun k v => Finset.image (DPTheory.Paper04.prodTreeConcept k v) Finset.univ
```

### `DPTheory.Paper04.prodTreeDist` (`def`, L3593)

```lean
def DPTheory.Paper04.prodTreeDist :
(k v : ℕ) → (Fin v → Fin (2 ^ k)) → Fin v × Fin (2 ^ k - 1) → ℝ
:=
fun k v t p => DPTheory.Paper04.treeDist k (t p.1) p.2 / ↑v
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (96)

### `DPTheory.Paper04.isProbDist_pmfToDist` (`theorem`, L93)

```lean
theorem DPTheory.Paper04.isProbDist_pmfToDist :
∀ {X : Type u_1} [inst : Fintype X] (p : PMF X),
  DPTheory.Paper04.IsProbDist (DPTheory.Paper04.pmfToDist p)
```

### `DPTheory.Paper04.mem_conceptSupport` (`theorem`, L135)

```lean
theorem DPTheory.Paper04.mem_conceptSupport :
∀ {X : Type u_1} [inst : Fintype X] {c : X → Bool} {x : X},
  x ∈ DPTheory.Paper04.conceptSupport c ↔ c x = true
```

### `DPTheory.Paper04.conceptSupport_injective` (`theorem`, L139)

```lean
theorem DPTheory.Paper04.conceptSupport_injective :
∀ {X : Type u_1} [inst : Fintype X], Function.Injective DPTheory.Paper04.conceptSupport
```

### `DPTheory.Paper04.shatters_conceptFamily_iff` (`theorem`, L146)

```lean
theorem DPTheory.Paper04.shatters_conceptFamily_iff :
∀ {X : Type u_1} [inst : Fintype X] [inst_1 : DecidableEq X] {C : Finset (X → Bool)} {s : Finset X},
  (DPTheory.Paper04.conceptFamily C).Shatters s ↔ ∀ t ⊆ s, ∃ c ∈ C, ∀ x ∈ s, c x = decide (x ∈ t)
```

### `DPTheory.Paper04.conceptErr_nonneg` (`theorem`, L176)

```lean
theorem DPTheory.Paper04.conceptErr_nonneg :
∀ {X : Type u_1} [inst : Fintype X] {D : X → ℝ},
  (∀ (x : X), 0 ≤ D x) → ∀ (c h : X → Bool), 0 ≤ DPTheory.Paper04.conceptErr D c h
```

### `DPTheory.Paper04.conceptErr_comm` (`theorem`, L181)

```lean
theorem DPTheory.Paper04.conceptErr_comm :
∀ {X : Type u_1} [inst : Fintype X] (D : X → ℝ) (c₁ c₂ : X → Bool),
  DPTheory.Paper04.conceptErr D c₁ c₂ = DPTheory.Paper04.conceptErr D c₂ c₁
```

### `DPTheory.Paper04.conceptErr_self` (`theorem`, L190)

```lean
theorem DPTheory.Paper04.conceptErr_self :
∀ {X : Type u_1} [inst : Fintype X] (D : X → ℝ) (c : X → Bool),
  DPTheory.Paper04.conceptErr D c c = 0
```

### `DPTheory.Paper04.conceptErr_le_sum` (`theorem`, L194)

```lean
theorem DPTheory.Paper04.conceptErr_le_sum :
∀ {X : Type u_1} [inst : Fintype X] {D : X → ℝ},
  (∀ (x : X), 0 ≤ D x) → ∀ (c h : X → Bool), DPTheory.Paper04.conceptErr D c h ≤ ∑ x, D x
```

### `DPTheory.Paper04.conceptErr_triangle` (`theorem`, L202)

```lean
theorem DPTheory.Paper04.conceptErr_triangle :
∀ {X : Type u_1} [inst : Fintype X] {D : X → ℝ},
  (∀ (x : X), 0 ≤ D x) →
    ∀ (c₁ c₂ c₃ : X → Bool),
      DPTheory.Paper04.conceptErr D c₁ c₃ ≤
        DPTheory.Paper04.conceptErr D c₁ c₂ + DPTheory.Paper04.conceptErr D c₂ c₃
```

### `DPTheory.Paper04.conceptErr_smul` (`theorem`, L218)

```lean
theorem DPTheory.Paper04.conceptErr_smul :
∀ {X : Type u_1} [inst : Fintype X] (a : ℝ) (D : X → ℝ) (c h : X → Bool),
  DPTheory.Paper04.conceptErr (fun x => a * D x) c h = a * DPTheory.Paper04.conceptErr D c h
```

### `DPTheory.Paper04.disagreementOverlap_nonneg` (`theorem`, L225)

```lean
theorem DPTheory.Paper04.disagreementOverlap_nonneg :
∀ {X : Type u_1} [inst : Fintype X] {D₁ D₂ : X → ℝ},
  (∀ (x : X), 0 ≤ D₁ x) →
    (∀ (x : X), 0 ≤ D₂ x) →
      ∀ (c₁ c₂ : X → Bool), 0 ≤ DPTheory.Paper04.disagreementOverlap D₁ c₁ D₂ c₂
```

### `DPTheory.Paper04.disagreementOverlap_comm` (`theorem`, L233)

```lean
theorem DPTheory.Paper04.disagreementOverlap_comm :
∀ {X : Type u_1} [inst : Fintype X] (D₁ : X → ℝ) (c₁ : X → Bool) (D₂ : X → ℝ) (c₂ : X → Bool),
  DPTheory.Paper04.disagreementOverlap D₁ c₁ D₂ c₂ =
    DPTheory.Paper04.disagreementOverlap D₂ c₂ D₁ c₁
```

### `DPTheory.Paper04.disagreementOverlap_le_sum_left` (`theorem`, L242)

```lean
theorem DPTheory.Paper04.disagreementOverlap_le_sum_left :
∀ {X : Type u_1} [inst : Fintype X] {D₁ D₂ : X → ℝ},
  (∀ (x : X), 0 ≤ D₁ x) →
    ∀ (c₁ c₂ : X → Bool), DPTheory.Paper04.disagreementOverlap D₁ c₁ D₂ c₂ ≤ ∑ x, D₁ x
```

### `DPTheory.Paper04.disagreementOverlap_le_sum_right` (`theorem`, L251)

```lean
theorem DPTheory.Paper04.disagreementOverlap_le_sum_right :
∀ {X : Type u_1} [inst : Fintype X] {D₁ D₂ : X → ℝ},
  (∀ (x : X), 0 ≤ D₂ x) →
    ∀ (c₁ c₂ : X → Bool), DPTheory.Paper04.disagreementOverlap D₁ c₁ D₂ c₂ ≤ ∑ x, D₂ x
```

### `DPTheory.Paper04.disagreementOverlap_same_dist` (`theorem`, L257)

```lean
theorem DPTheory.Paper04.disagreementOverlap_same_dist :
∀ {X : Type u_1} [inst : Fintype X] (D : X → ℝ) (c₁ c₂ : X → Bool),
  DPTheory.Paper04.disagreementOverlap D c₁ D c₂ = DPTheory.Paper04.conceptErr D c₁ c₂
```

### `DPTheory.Paper04.disagreementOverlap_le_one_sub_tvFin` (`theorem`, L266)

```lean
theorem DPTheory.Paper04.disagreementOverlap_le_one_sub_tvFin :
∀ {X : Type u_1} [inst : Fintype X] {D₁ D₂ : X → ℝ},
  DPTheory.Paper04.IsProbDist D₁ →
    DPTheory.Paper04.IsProbDist D₂ →
      ∀ (c₁ c₂ : X → Bool),
        DPTheory.Paper04.disagreementOverlap D₁ c₁ D₂ c₂ ≤ 1 - DPTheory.tvFin D₁ D₂
```

### `DPTheory.Paper04.disagreementOverlap_eq_one_sub_tvFin_of_ne` (`theorem`, L288)

```lean
theorem DPTheory.Paper04.disagreementOverlap_eq_one_sub_tvFin_of_ne :
∀ {X : Type u_1} [inst : Fintype X] {D₁ D₂ : X → ℝ},
  DPTheory.Paper04.IsProbDist D₁ →
    DPTheory.Paper04.IsProbDist D₂ →
      ∀ {c₁ c₂ : X → Bool},
        (∀ (x : X), c₁ x ≠ c₂ x) →
          DPTheory.Paper04.disagreementOverlap D₁ c₁ D₂ c₂ = 1 - DPTheory.tvFin D₁ D₂
```

### `DPTheory.Paper04.disagreementOverlap_pmf_le_one_sub_tvProb` (`theorem`, L307)

```lean
theorem DPTheory.Paper04.disagreementOverlap_pmf_le_one_sub_tvProb :
∀ {X : Type u_1} [inst : Fintype X] [inst_1 : MeasurableSpace X] [DiscreteMeasurableSpace X]
  (p q : PMF X) (c₁ c₂ : X → Bool),
  DPTheory.Paper04.disagreementOverlap (DPTheory.Paper04.pmfToDist p) c₁
      (DPTheory.Paper04.pmfToDist q) c₂ ≤
    1 - DPTheory.tvProb p.toMeasure q.toMeasure
```

### `DPTheory.Paper04.disagreementOverlap_pmf_eq_one_sub_tvProb_of_ne` (`theorem`, L321)

```lean
theorem DPTheory.Paper04.disagreementOverlap_pmf_eq_one_sub_tvProb_of_ne :
∀ {X : Type u_1} [inst : Fintype X] [inst_1 : MeasurableSpace X] [DiscreteMeasurableSpace X]
  (p q : PMF X) {c₁ c₂ : X → Bool},
  (∀ (x : X), c₁ x ≠ c₂ x) →
    DPTheory.Paper04.disagreementOverlap (DPTheory.Paper04.pmfToDist p) c₁
        (DPTheory.Paper04.pmfToDist q) c₂ =
      1 - DPTheory.tvProb p.toMeasure q.toMeasure
```

### `DPTheory.Paper04.disagreementOverlap_le_err_add` (`theorem`, L349)

```lean
theorem DPTheory.Paper04.disagreementOverlap_le_err_add :
∀ {X : Type u_1} [inst : Fintype X] {D₁ D₂ : X → ℝ},
  (∀ (x : X), 0 ≤ D₁ x) →
    (∀ (x : X), 0 ≤ D₂ x) →
      ∀ (c₁ c₂ h : X → Bool),
        DPTheory.Paper04.disagreementOverlap D₁ c₁ D₂ c₂ ≤
          DPTheory.Paper04.conceptErr D₁ c₁ h + DPTheory.Paper04.conceptErr D₂ c₂ h
```

### `DPTheory.Paper04.err_add_optimalHypothesis` (`theorem`, L360)

```lean
theorem DPTheory.Paper04.err_add_optimalHypothesis :
∀ {X : Type u_1} [inst : Fintype X] (D₁ : X → ℝ) (c₁ : X → Bool) (D₂ : X → ℝ) (c₂ : X → Bool),
  DPTheory.Paper04.conceptErr D₁ c₁ (DPTheory.Paper04.optimalHypothesis D₁ c₁ D₂ c₂) +
      DPTheory.Paper04.conceptErr D₂ c₂ (DPTheory.Paper04.optimalHypothesis D₁ c₁ D₂ c₂) =
    DPTheory.Paper04.disagreementOverlap D₁ c₁ D₂ c₂
```

### `DPTheory.Paper04.lemma1_iInf_err_add_eq_disagreementOverlap` (`theorem`, L376)

```lean
theorem DPTheory.Paper04.lemma1_iInf_err_add_eq_disagreementOverlap :
∀ {X : Type u_1} [inst : Fintype X] {D₁ D₂ : X → ℝ},
  (∀ (x : X), 0 ≤ D₁ x) →
    (∀ (x : X), 0 ≤ D₂ x) →
      ∀ (c₁ c₂ : X → Bool),
        ⨅ h, DPTheory.Paper04.conceptErr D₁ c₁ h + DPTheory.Paper04.conceptErr D₂ c₂ h =
          DPTheory.Paper04.disagreementOverlap D₁ c₁ D₂ c₂
```

### `DPTheory.Paper04.lemma1_alphaConflict_of_two_mul_lt_overlap` (`theorem`, L395)

```lean
theorem DPTheory.Paper04.lemma1_alphaConflict_of_two_mul_lt_overlap :
∀ {X : Type u_1} [inst : Fintype X] {α : ℝ} {D₁ D₂ : X → ℝ},
  (∀ (x : X), 0 ≤ D₁ x) →
    (∀ (x : X), 0 ≤ D₂ x) →
      ∀ {c₁ c₂ : X → Bool},
        2 * α < DPTheory.Paper04.disagreementOverlap D₁ c₁ D₂ c₂ →
          DPTheory.Paper04.AlphaConflict α D₁ c₁ D₂ c₂
```

### `DPTheory.Paper04.lemma1_alpha_lt_overlap_of_alphaConflict` (`theorem`, L404)

```lean
theorem DPTheory.Paper04.lemma1_alpha_lt_overlap_of_alphaConflict :
∀ {X : Type u_1} [inst : Fintype X] {α : ℝ} {D₁ D₂ : X → ℝ},
  (∀ (x : X), 0 ≤ D₁ x) →
    (∀ (x : X), 0 ≤ D₂ x) →
      ∀ {c₁ c₂ : X → Bool},
        DPTheory.Paper04.AlphaConflict α D₁ c₁ D₂ c₂ →
          α < DPTheory.Paper04.disagreementOverlap D₁ c₁ D₂ c₂
```

### `DPTheory.Paper04.alphaConflict_iff_disjoint_accurate` (`theorem`, L418)

```lean
theorem DPTheory.Paper04.alphaConflict_iff_disjoint_accurate :
∀ {X : Type u_1} [inst : Fintype X] {α : ℝ} (D₁ : X → ℝ) (c₁ : X → Bool) (D₂ : X → ℝ)
  (c₂ : X → Bool),
  DPTheory.Paper04.AlphaConflict α D₁ c₁ D₂ c₂ ↔
    Disjoint (DPTheory.Paper04.accurateHypotheses α D₁ c₁)
      (DPTheory.Paper04.accurateHypotheses α D₂ c₂)
```

### `DPTheory.Paper04.disjoint_accurate_of_two_mul_lt_overlap` (`theorem`, L432)

```lean
theorem DPTheory.Paper04.disjoint_accurate_of_two_mul_lt_overlap :
∀ {X : Type u_1} [inst : Fintype X] {α : ℝ} {D₁ D₂ : X → ℝ},
  (∀ (x : X), 0 ≤ D₁ x) →
    (∀ (x : X), 0 ≤ D₂ x) →
      ∀ {c₁ c₂ : X → Bool},
        2 * α < DPTheory.Paper04.disagreementOverlap D₁ c₁ D₂ c₂ →
          Disjoint (DPTheory.Paper04.accurateHypotheses α D₁ c₁)
            (DPTheory.Paper04.accurateHypotheses α D₂ c₂)
```

### `DPTheory.Paper04.lemma1_sharp_upper` (`theorem`, L440)

```lean
theorem DPTheory.Paper04.lemma1_sharp_upper :
∀ {α : ℝ},
  0 < α →
    α < 1 / 2 →
      ∃ D₁ D₂ c₁ c₂,
        DPTheory.Paper04.IsProbDist D₁ ∧
          DPTheory.Paper04.IsProbDist D₂ ∧
            DPTheory.Paper04.disagreementOverlap D₁ c₁ D₂ c₂ = 2 * α ∧
              ¬DPTheory.Paper04.AlphaConflict α D₁ c₁ D₂ c₂
```

### `DPTheory.Paper04.lemma1_sharp_lower` (`theorem`, L465)

```lean
theorem DPTheory.Paper04.lemma1_sharp_lower :
∀ {α η : ℝ},
  0 < α →
    0 < η →
      α + η ≤ 1 →
        ∃ D₁ D₂ c₁ c₂,
          DPTheory.Paper04.IsProbDist D₁ ∧
            DPTheory.Paper04.IsProbDist D₂ ∧
              DPTheory.Paper04.disagreementOverlap D₁ c₁ D₂ c₂ = α + η ∧
                DPTheory.Paper04.AlphaConflict α D₁ c₁ D₂ c₂
```

### `DPTheory.Paper04.sum_choose_le_exp_div_pow` (`theorem`, L499)

```lean
theorem DPTheory.Paper04.sum_choose_le_exp_div_pow :
∀ {v N : ℕ}, 1 ≤ v → v ≤ N → ∑ k ≤ v, ↑(N.choose k) ≤ (Real.exp 1 * ↑N / ↑v) ^ v
```

### `DPTheory.Paper04.growth_bound_of_vcDim` (`theorem`, L551)

```lean
theorem DPTheory.Paper04.growth_bound_of_vcDim :
∀ {X : Type u_1} [inst : Fintype X] [inst_1 : DecidableEq X] {C : Finset (X → Bool)} {v N : ℕ},
  DPTheory.Paper04.classVCDim C ≤ v →
    1 ≤ v →
      v ≤ N →
        ∀ (xs : Fin N → X),
          ↑(Finset.image (fun c i => c (xs i)) C).card ≤ (Real.exp 1 * ↑N / ↑v) ^ v
```

### `DPTheory.Paper04.exists_separating_sample_of_packing` (`theorem`, L622)

```lean
theorem DPTheory.Paper04.exists_separating_sample_of_packing :
∀ {X : Type u_1} [inst : Fintype X] [DecidableEq X] {P : X → ℝ},
  DPTheory.Paper04.IsProbDist P →
    ∀ {F : Finset (X → Bool)} {δ : ℝ},
      (∀ h₁ ∈ F, ∀ h₂ ∈ F, h₁ ≠ h₂ → δ < DPTheory.Paper04.conceptErr P h₁ h₂) →
        ∀ {N : ℕ},
          1 ≤ N →
            2 ≤ F.card →
              ↑F.card * (↑F.card - 1) / 2 * (1 - δ) ^ N ≤ 1 →
                ∃ xs, Set.InjOn (fun c i => c (xs i)) ↑F
```

### `DPTheory.Paper04.sauer_shelah_single_dist_packing` (`theorem`, L759)

```lean
theorem DPTheory.Paper04.sauer_shelah_single_dist_packing :
∀ {X : Type u_1} [inst : Fintype X] [inst_1 : DecidableEq X] {P : X → ℝ},
  DPTheory.Paper04.IsProbDist P →
    ∀ {C F : Finset (X → Bool)},
      F ⊆ C →
        ∀ {v : ℕ},
          DPTheory.Paper04.classVCDim C ≤ v →
            1 ≤ v →
              ∀ {δ : ℝ},
                0 < δ →
                  δ ≤ 1 →
                    (∀ h₁ ∈ F, ∀ h₂ ∈ F, h₁ ≠ h₂ → δ < DPTheory.Paper04.conceptErr P h₁ h₂) →
                      ↑F.card ≤ (4 * Real.exp 1 / δ * Real.log (4 * Real.exp 1 / δ)) ^ v
```

### `DPTheory.Paper04.sauer_shelah_single_dist_packing_sq` (`theorem`, L893)

```lean
theorem DPTheory.Paper04.sauer_shelah_single_dist_packing_sq :
∀ {X : Type u_1} [inst : Fintype X] [inst_1 : DecidableEq X] {P : X → ℝ},
  DPTheory.Paper04.IsProbDist P →
    ∀ {C F : Finset (X → Bool)},
      F ⊆ C →
        ∀ {v : ℕ},
          DPTheory.Paper04.classVCDim C ≤ v →
            1 ≤ v →
              ∀ {δ : ℝ},
                0 < δ →
                  δ ≤ 1 →
                    (∀ h₁ ∈ F, ∀ h₂ ∈ F, h₁ ≠ h₂ → δ < DPTheory.Paper04.conceptErr P h₁ h₂) →
                      ↑F.card ≤ (4 * Real.exp 1 / δ) ^ (2 * v)
```

### `DPTheory.Paper04.peelDist_nonneg` (`theorem`, L929)

```lean
theorem DPTheory.Paper04.peelDist_nonneg :
∀ {X : Type u_1} (D P : X → ℝ) (x : X), 0 ≤ DPTheory.Paper04.peelDist D P x
```

### `DPTheory.Paper04.sub_posPart_eq_min` (`theorem`, L932)

```lean
theorem DPTheory.Paper04.sub_posPart_eq_min :
∀ (a p : ℝ), a - max (a - p) 0 = min a p
```

### `DPTheory.Paper04.min_sub_le_min_posPart` (`theorem`, L939)

```lean
theorem DPTheory.Paper04.min_sub_le_min_posPart :
∀ (a b p : ℝ), min a b - p ≤ min (max (a - p) 0) (max (b - p) 0)
```

### `DPTheory.Paper04.sum_peelDist_le` (`theorem`, L946)

```lean
theorem DPTheory.Paper04.sum_peelDist_le :
∀ {X : Type u_1} [inst : Fintype X] {D P : X → ℝ},
  (∀ (x : X), 0 ≤ D x) →
    (∀ (x : X), 0 ≤ P x) →
      ∀ (c c₀ : X → Bool),
        ∑ x, DPTheory.Paper04.peelDist D P x ≤
          ∑ x, D x - DPTheory.Paper04.disagreementOverlap D c P c₀
```

### `DPTheory.Paper04.disagreementOverlap_peelDist_ge` (`theorem`, L961)

```lean
theorem DPTheory.Paper04.disagreementOverlap_peelDist_ge :
∀ {X : Type u_1} [inst : Fintype X] (D₁ D₂ P : X → ℝ) (c₁ c₂ : X → Bool),
  DPTheory.Paper04.disagreementOverlap D₁ c₁ D₂ c₂ - DPTheory.Paper04.conceptErr P c₁ c₂ ≤
    DPTheory.Paper04.disagreementOverlap (DPTheory.Paper04.peelDist D₁ P) c₁
      (DPTheory.Paper04.peelDist D₂ P) c₂
```

### `DPTheory.Paper04.exists_large_cluster` (`theorem`, L978)

```lean
theorem DPTheory.Paper04.exists_large_cluster :
∀ {X : Type u_1} [inst : Fintype X] {ι : Type u_2} [DecidableEq ι] {C : Finset (X → Bool)}
  {Pbar : X → ℝ} {δ₀ K : ℝ},
  0 < δ₀ →
    (∀ F ⊆ C,
        (∀ h₁ ∈ F, ∀ h₂ ∈ F, h₁ ≠ h₂ → δ₀ < DPTheory.Paper04.conceptErr Pbar h₁ h₂) → ↑F.card ≤ K) →
      ∀ {S : Finset ι},
        S.Nonempty →
          ∀ (c : ι → X → Bool),
            (∀ i ∈ S, c i ∈ C) →
              ∃ S' hstar,
                S' ⊆ S ∧
                  S'.Nonempty ∧
                    ↑S.card ≤ K * ↑S'.card ∧
                      ∀ j ∈ S', DPTheory.Paper04.conceptErr Pbar (c j) hstar ≤ δ₀
```

### `DPTheory.Paper04.pivot_peeling_step` (`theorem`, L1070)

```lean
theorem DPTheory.Paper04.pivot_peeling_step :
∀ {X : Type u_1} [inst : Fintype X] {ι : Type u_2} [DecidableEq ι] {C : Finset (X → Bool)}
  {K δ₀ : ℝ},
  0 < δ₀ →
    (∀ (P : X → ℝ),
        DPTheory.Paper04.IsProbDist P →
          ∀ F ⊆ C,
            (∀ h₁ ∈ F, ∀ h₂ ∈ F, h₁ ≠ h₂ → δ₀ < DPTheory.Paper04.conceptErr P h₁ h₂) →
              ↑F.card ≤ K) →
      ∀ (c : ι → X → Bool) {S : Finset ι},
        2 ≤ S.card →
          ∀ (D : ι → X → ℝ) {M_mass γ_cur : ℝ},
            (∀ i ∈ S, c i ∈ C) →
              (∀ i ∈ S, ∀ (x : X), 0 ≤ D i x) →
                (∀ i ∈ S, ∑ x, D i x ≤ M_mass) →
                  M_mass ≤ 1 →
                    0 < γ_cur →
                      (∀ i ∈ S,
                          ∀ j ∈ S,
                            i ≠ j →
                              γ_cur ≤
                                DPTheory.Paper04.disagreementOverlap (D i) (c i) (D j) (c j)) →
                        ∃ S' D',
                          S' ⊆ S ∧
                            S'.Nonempty ∧
                              ↑S.card ≤ K * ↑S'.card + 1 ∧
                                (∀ j ∈ S', ∀ (x : X), 0 ≤ D' j x) ∧
                                  (∀ j ∈ S', ∑ x, D' j x ≤ M_mass - γ_cur) ∧
                                    ∀ j ∈ S',
                                      ∀ k ∈ S',
                                        j ≠ k →
                                          γ_cur - 2 * δ₀ ≤
                                            DPTheory.Paper04.disagreementOverlap (D' j) (c j) (D' k)
                                              (c k)
```

### `DPTheory.Paper04.pivot_peeling_induction` (`theorem`, L1156)

```lean
theorem DPTheory.Paper04.pivot_peeling_induction :
∀ {X : Type u_1} [inst : Fintype X] {ι : Type u_2} [DecidableEq ι] {C : Finset (X → Bool)}
  {K δ₀ : ℝ},
  2 ≤ K →
    0 < δ₀ →
      (∀ (P : X → ℝ),
          DPTheory.Paper04.IsProbDist P →
            ∀ F ⊆ C,
              (∀ h₁ ∈ F, ∀ h₂ ∈ F, h₁ ≠ h₂ → δ₀ < DPTheory.Paper04.conceptErr P h₁ h₂) →
                ↑F.card ≤ K) →
        ∀ (c : ι → X → Bool) (r : ℕ) (S : Finset ι) (D : ι → X → ℝ) (M_mass γ_cur : ℝ),
          (∀ i ∈ S, c i ∈ C) →
            (∀ i ∈ S, ∀ (x : X), 0 ≤ D i x) →
              (∀ i ∈ S, ∑ x, D i x ≤ M_mass) →
                M_mass ≤ 1 →
                  (∀ i ∈ S,
                      ∀ j ∈ S,
                        i ≠ j →
                          γ_cur ≤ DPTheory.Paper04.disagreementOverlap (D i) (c i) (D j) (c j)) →
                    (∀ s < r, 0 < γ_cur - 2 * ↑s * δ₀) →
                      M_mass - ∑ s ∈ Finset.range r, (γ_cur - 2 * ↑s * δ₀) < γ_cur - 2 * ↑r * δ₀ →
                        ↑S.card ≤ (K ^ (r + 1) - 1) / (K - 1)
```

### `DPTheory.Paper04.geom_sum_le_two_mul_pow` (`theorem`, L1242)

```lean
theorem DPTheory.Paper04.geom_sum_le_two_mul_pow :
∀ {K : ℝ}, 2 ≤ K → ∀ (r : ℕ), (K ^ (r + 1) - 1) / (K - 1) ≤ 2 * K ^ r
```

### `DPTheory.Paper04.sum_range_cast_real` (`theorem`, L1251)

```lean
theorem DPTheory.Paper04.sum_range_cast_real :
∀ (n : ℕ), ∑ s ∈ Finset.range n, ↑s = ↑n * (↑n - 1) / 2
```

### `DPTheory.Paper04.prop1_tight_peeling_bound` (`theorem`, L1261)

```lean
theorem DPTheory.Paper04.prop1_tight_peeling_bound :
∀ {X : Type u_1} [inst : Fintype X] {ι : Type u_2} [inst_1 : Fintype ι] [DecidableEq ι]
  {C : Finset (X → Bool)} {γ θ K : ℝ},
  0 < γ →
    γ ≤ 1 →
      0 < θ →
        θ ≤ 1 / 2 →
          2 ≤ K →
            ∀ (D : ι → X → ℝ) (c : ι → X → Bool),
              (∀ (i : ι), DPTheory.Paper04.IsProbDist (D i)) →
                (∀ (i : ι), c i ∈ C) →
                  (∀ (i j : ι),
                      i ≠ j → γ ≤ DPTheory.Paper04.disagreementOverlap (D i) (c i) (D j) (c j)) →
                    (∀ (P : X → ℝ),
                        DPTheory.Paper04.IsProbDist P →
                          ∀ F ⊆ C,
                            (∀ h₁ ∈ F,
                                ∀ h₂ ∈ F,
                                  h₁ ≠ h₂ →
                                    θ * γ / ↑⌊1 / ((1 - θ) * γ)⌋₊ <
                                      DPTheory.Paper04.conceptErr P h₁ h₂) →
                              ↑F.card ≤ K) →
                      ↑(Fintype.card ι) ≤ 2 * K ^ ⌊1 / ((1 - θ) * γ)⌋₊
```

### `DPTheory.Paper04.theorem1a_main_peeling_bound` (`theorem`, L1327)

```lean
theorem DPTheory.Paper04.theorem1a_main_peeling_bound :
∀ {X : Type u_1} [inst : Fintype X] {ι : Type u_2} [inst_1 : Fintype ι] [DecidableEq ι]
  {C : Finset (X → Bool)} {γ K : ℝ},
  0 < γ →
    γ ≤ 1 →
      2 ≤ K →
        ∀ (D : ι → X → ℝ) (c : ι → X → Bool),
          (∀ (i : ι), DPTheory.Paper04.IsProbDist (D i)) →
            (∀ (i : ι), c i ∈ C) →
              (∀ (i j : ι),
                  i ≠ j → γ ≤ DPTheory.Paper04.disagreementOverlap (D i) (c i) (D j) (c j)) →
                (∀ (P : X → ℝ),
                    DPTheory.Paper04.IsProbDist P →
                      ∀ F ⊆ C,
                        (∀ h₁ ∈ F,
                            ∀ h₂ ∈ F,
                              h₁ ≠ h₂ → γ / (4 * ↑⌈2 / γ⌉₊) < DPTheory.Paper04.conceptErr P h₁ h₂) →
                          ↑F.card ≤ K) →
                  ↑(Fintype.card ι) ≤ 2 * K ^ (⌈2 / γ⌉₊ - 1)
```

### `DPTheory.Paper04.theorem1a_vc_zero` (`theorem`, L1387)

```lean
theorem DPTheory.Paper04.theorem1a_vc_zero :
∀ {X : Type u_1} [inst : Fintype X] [inst_1 : DecidableEq X] {ι : Type u_2} [inst_2 : Fintype ι]
  {C : Finset (X → Bool)},
  DPTheory.Paper04.classVCDim C = 0 →
    ∀ {γ : ℝ},
      0 < γ →
        ∀ (D : ι → X → ℝ) (c : ι → X → Bool),
          (∀ (i : ι), c i ∈ C) →
            (∀ (i j : ι),
                i ≠ j → γ ≤ DPTheory.Paper04.disagreementOverlap (D i) (c i) (D j) (c j)) →
              Fintype.card ι ≤ 1
```

### `DPTheory.Paper04.theorem1a_universal_packing_ub` (`theorem`, L1429)

```lean
theorem DPTheory.Paper04.theorem1a_universal_packing_ub :
∀ {X : Type u_1} [inst : Fintype X] [inst_1 : DecidableEq X] {ι : Type u_2} [inst_2 : Fintype ι]
  [DecidableEq ι] {C : Finset (X → Bool)} {v : ℕ},
  DPTheory.Paper04.classVCDim C ≤ v →
    1 ≤ v →
      ∀ {γ : ℝ},
        0 < γ →
          γ ≤ 1 →
            ∀ (D : ι → X → ℝ) (c : ι → X → Bool),
              (∀ (i : ι), DPTheory.Paper04.IsProbDist (D i)) →
                (∀ (i : ι), c i ∈ C) →
                  (∀ (i j : ι),
                      i ≠ j → γ ≤ DPTheory.Paper04.disagreementOverlap (D i) (c i) (D j) (c j)) →
                    ↑(Fintype.card ι) ≤ Real.exp (17 * ↑v / γ * Real.log (Real.exp 1 / γ))
```

### `DPTheory.Paper04.prop1_tight_asymptotic_ub_finite` (`theorem`, L1570)

```lean
theorem DPTheory.Paper04.prop1_tight_asymptotic_ub_finite :
∀ {X : Type u_1} [inst : Fintype X] [inst_1 : DecidableEq X] {ι : Type u_2} [inst_2 : Fintype ι]
  [DecidableEq ι] {C : Finset (X → Bool)} {v : ℕ},
  DPTheory.Paper04.classVCDim C ≤ v →
    1 ≤ v →
      ∀ {γ : ℝ},
        0 < γ →
          γ ≤ 1 →
            ∀ (D : ι → X → ℝ) (c : ι → X → Bool),
              (∀ (i : ι), DPTheory.Paper04.IsProbDist (D i)) →
                (∀ (i : ι), c i ∈ C) →
                  (∀ (i j : ι),
                      i ≠ j → γ ≤ DPTheory.Paper04.disagreementOverlap (D i) (c i) (D j) (c j)) →
                    ↑(Fintype.card ι) ≤
                      Real.exp
                        (↑v / γ *
                          (2 * Real.log (Real.exp 1 / γ) + 13 +
                            2 * Real.log (Real.log (Real.exp 1 / γ))))
```

### `DPTheory.Paper04.prop1_tight_asymptotic_ub_finite_of_lt_one` (`theorem`, L1749)

```lean
theorem DPTheory.Paper04.prop1_tight_asymptotic_ub_finite_of_lt_one :
∀ {X : Type u_1} [inst : Fintype X] [inst_1 : DecidableEq X] {ι : Type u_2} [inst_2 : Fintype ι]
  [DecidableEq ι] {C : Finset (X → Bool)} {v : ℕ},
  DPTheory.Paper04.classVCDim C ≤ v →
    1 ≤ v →
      ∀ {γ : ℝ},
        0 < γ →
          γ < 1 →
            ∀ (D : ι → X → ℝ) (c : ι → X → Bool),
              (∀ (i : ι), DPTheory.Paper04.IsProbDist (D i)) →
                (∀ (i : ι), c i ∈ C) →
                  (∀ (i j : ι),
                      i ≠ j → γ ≤ DPTheory.Paper04.disagreementOverlap (D i) (c i) (D j) (c j)) →
                    ↑(Fintype.card ι) ≤
                      Real.exp
                        ((2 + DPTheory.Paper04.prop1AsymptoticError γ) * (↑v / γ) *
                          Real.log (1 / γ))
```

### `DPTheory.Paper04.prop1_asymptotic_error_tendsto_zero` (`theorem`, L1775)

```lean
theorem DPTheory.Paper04.prop1_asymptotic_error_tendsto_zero :
Filter.Tendsto DPTheory.Paper04.prop1AsymptoticError (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
```

### `DPTheory.Paper04.prop1_asymptotic_const_two_finite` (`theorem`, L1837)

```lean
theorem DPTheory.Paper04.prop1_asymptotic_const_two_finite :
∀ {η : ℝ},
  0 < η →
    ∃ γ₀,
      0 < γ₀ ∧
        γ₀ < 1 ∧
          ∀ {γ : ℝ},
            0 < γ →
              γ < γ₀ →
                ∀ {X' : Type u_2} [inst : Fintype X'] [inst_1 : DecidableEq X'] {ι : Type u_3}
                  [inst_2 : Fintype ι] [DecidableEq ι] {C : Finset (X' → Bool)} {v : ℕ},
                  DPTheory.Paper04.classVCDim C ≤ v →
                    1 ≤ v →
                      ∀ (D : ι → X' → ℝ) (c : ι → X' → Bool),
                        (∀ (i : ι), DPTheory.Paper04.IsProbDist (D i)) →
                          (∀ (i : ι), c i ∈ C) →
                            (∀ (i j : ι),
                                i ≠ j →
                                  γ ≤
                                    DPTheory.Paper04.disagreementOverlap (D i) (c i) (D j) (c j)) →
                              ↑(Fintype.card ι) ≤ Real.exp ((2 + η) * (↑v / γ) * Real.log (1 / γ))
```

### `DPTheory.Paper04.measurableSet_eq_false_of_measurableConcept` (`theorem`, L1887)

```lean
theorem DPTheory.Paper04.measurableSet_eq_false_of_measurableConcept :
∀ {X : Type u_1} [inst : MeasurableSpace X] {c : X → Bool},
  DPTheory.Paper04.MeasurableConcept c → MeasurableSet {x | c x = false}
```

### `DPTheory.Paper04.measurableSet_eq_bool_of_measurableConcept` (`theorem`, L1895)

```lean
theorem DPTheory.Paper04.measurableSet_eq_bool_of_measurableConcept :
∀ {X : Type u_1} [inst : MeasurableSpace X] {c : X → Bool},
  DPTheory.Paper04.MeasurableConcept c → ∀ (b : Bool), MeasurableSet {x | c x = b}
```

### `DPTheory.Paper04.measurableSet_ne_of_measurableConcept` (`theorem`, L1902)

```lean
theorem DPTheory.Paper04.measurableSet_ne_of_measurableConcept :
∀ {X : Type u_1} [inst : MeasurableSpace X] {c₁ c₂ : X → Bool},
  DPTheory.Paper04.MeasurableConcept c₁ →
    DPTheory.Paper04.MeasurableConcept c₂ → MeasurableSet {x | c₁ x ≠ c₂ x}
```

### `DPTheory.Paper04.measurableSet_eq_of_measurableConcept` (`theorem`, L1925)

```lean
theorem DPTheory.Paper04.measurableSet_eq_of_measurableConcept :
∀ {X : Type u_1} [inst : MeasurableSpace X] {c₁ c₂ : X → Bool},
  DPTheory.Paper04.MeasurableConcept c₁ →
    DPTheory.Paper04.MeasurableConcept c₂ → MeasurableSet {x | c₁ x = c₂ x}
```

### `DPTheory.Paper04.measConceptErr_nonneg` (`theorem`, L1939)

```lean
theorem DPTheory.Paper04.measConceptErr_nonneg :
∀ {X : Type u_1} [inst : MeasurableSpace X] (D : MeasureTheory.Measure X) (c h : X → Bool),
  0 ≤ DPTheory.Paper04.measConceptErr D c h
```

### `DPTheory.Paper04.measurableConcept_measOptimalHypothesis` (`theorem`, L1972)

```lean
theorem DPTheory.Paper04.measurableConcept_measOptimalHypothesis :
∀ {X : Type u_1} [inst : MeasurableSpace X] (D₁ D₂ μ : MeasureTheory.Measure X) {c₁ c₂ : X → Bool},
  DPTheory.Paper04.MeasurableConcept c₁ →
    DPTheory.Paper04.MeasurableConcept c₂ →
      DPTheory.Paper04.MeasurableConcept (DPTheory.Paper04.measOptimalHypothesis D₁ D₂ μ c₁ c₂)
```

### `DPTheory.Paper04.measDisagreementOverlapWith_le_err_add` (`theorem`, L1995)

```lean
theorem DPTheory.Paper04.measDisagreementOverlapWith_le_err_add :
∀ {X : Type u_1} [inst : MeasurableSpace X] {D₁ D₂ μ : MeasureTheory.Measure X}
  [MeasureTheory.IsFiniteMeasure D₁] [MeasureTheory.IsFiniteMeasure D₂]
  [MeasureTheory.SigmaFinite μ],
  D₁.AbsolutelyContinuous μ →
    D₂.AbsolutelyContinuous μ →
      ∀ {c₁ c₂ h : X → Bool},
        DPTheory.Paper04.MeasurableConcept c₁ →
          DPTheory.Paper04.MeasurableConcept c₂ →
            DPTheory.Paper04.MeasurableConcept h →
              DPTheory.Paper04.measDisagreementOverlapWith μ D₁ c₁ D₂ c₂ ≤
                DPTheory.Paper04.measConceptErr D₁ c₁ h + DPTheory.Paper04.measConceptErr D₂ c₂ h
```

### `DPTheory.Paper04.meas_err_add_optimalHypothesis` (`theorem`, L2034)

```lean
theorem DPTheory.Paper04.meas_err_add_optimalHypothesis :
∀ {X : Type u_1} [inst : MeasurableSpace X] {D₁ D₂ μ : MeasureTheory.Measure X}
  [MeasureTheory.IsFiniteMeasure D₁] [MeasureTheory.IsFiniteMeasure D₂]
  [MeasureTheory.SigmaFinite μ],
  D₁.AbsolutelyContinuous μ →
    D₂.AbsolutelyContinuous μ →
      ∀ {c₁ c₂ : X → Bool},
        DPTheory.Paper04.MeasurableConcept c₁ →
          DPTheory.Paper04.MeasurableConcept c₂ →
            DPTheory.Paper04.measConceptErr D₁ c₁
                  (DPTheory.Paper04.measOptimalHypothesis D₁ D₂ μ c₁ c₂) +
                DPTheory.Paper04.measConceptErr D₂ c₂
                  (DPTheory.Paper04.measOptimalHypothesis D₁ D₂ μ c₁ c₂) =
              DPTheory.Paper04.measDisagreementOverlapWith μ D₁ c₁ D₂ c₂
```

### `DPTheory.Paper04.measLemma1_iInf_err_add_eq_overlapWith` (`theorem`, L2066)

```lean
theorem DPTheory.Paper04.measLemma1_iInf_err_add_eq_overlapWith :
∀ {X : Type u_1} [inst : MeasurableSpace X] {D₁ D₂ μ : MeasureTheory.Measure X}
  [MeasureTheory.IsFiniteMeasure D₁] [MeasureTheory.IsFiniteMeasure D₂]
  [MeasureTheory.SigmaFinite μ],
  D₁.AbsolutelyContinuous μ →
    D₂.AbsolutelyContinuous μ →
      ∀ {c₁ c₂ : X → Bool},
        DPTheory.Paper04.MeasurableConcept c₁ →
          DPTheory.Paper04.MeasurableConcept c₂ →
            ⨅ h,
                DPTheory.Paper04.measConceptErr D₁ c₁ ↑h +
                  DPTheory.Paper04.measConceptErr D₂ c₂ ↑h =
              DPTheory.Paper04.measDisagreementOverlapWith μ D₁ c₁ D₂ c₂
```

### `DPTheory.Paper04.measDisagreementOverlap_eq_of_dominating` (`theorem`, L2096)

```lean
theorem DPTheory.Paper04.measDisagreementOverlap_eq_of_dominating :
∀ {X : Type u_1} [inst : MeasurableSpace X] {D₁ D₂ μ : MeasureTheory.Measure X}
  [MeasureTheory.IsFiniteMeasure D₁] [MeasureTheory.IsFiniteMeasure D₂]
  [MeasureTheory.SigmaFinite μ],
  D₁.AbsolutelyContinuous μ →
    D₂.AbsolutelyContinuous μ →
      ∀ {c₁ c₂ : X → Bool},
        DPTheory.Paper04.MeasurableConcept c₁ →
          DPTheory.Paper04.MeasurableConcept c₂ →
            DPTheory.Paper04.measDisagreementOverlap D₁ c₁ D₂ c₂ =
              DPTheory.Paper04.measDisagreementOverlapWith μ D₁ c₁ D₂ c₂
```

### `DPTheory.Paper04.measLemma1_iInf_err_add_eq_overlap` (`theorem`, L2109)

```lean
theorem DPTheory.Paper04.measLemma1_iInf_err_add_eq_overlap :
∀ {X : Type u_1} [inst : MeasurableSpace X] (D₁ D₂ : MeasureTheory.Measure X)
  [MeasureTheory.IsFiniteMeasure D₁] [MeasureTheory.IsFiniteMeasure D₂] {c₁ c₂ : X → Bool},
  DPTheory.Paper04.MeasurableConcept c₁ →
    DPTheory.Paper04.MeasurableConcept c₂ →
      ⨅ h, DPTheory.Paper04.measConceptErr D₁ c₁ ↑h + DPTheory.Paper04.measConceptErr D₂ c₂ ↑h =
        DPTheory.Paper04.measDisagreementOverlap D₁ c₁ D₂ c₂
```

### `DPTheory.Paper04.measLemma1_alphaConflict_of_two_mul_lt_overlap` (`theorem`, L2118)

```lean
theorem DPTheory.Paper04.measLemma1_alphaConflict_of_two_mul_lt_overlap :
∀ {X : Type u_1} [inst : MeasurableSpace X] {α : ℝ} {D₁ D₂ : MeasureTheory.Measure X}
  [MeasureTheory.IsFiniteMeasure D₁] [MeasureTheory.IsFiniteMeasure D₂] {c₁ c₂ : X → Bool},
  DPTheory.Paper04.MeasurableConcept c₁ →
    DPTheory.Paper04.MeasurableConcept c₂ →
      2 * α < DPTheory.Paper04.measDisagreementOverlap D₁ c₁ D₂ c₂ →
        DPTheory.Paper04.MeasAlphaConflict α D₁ c₁ D₂ c₂
```

### `DPTheory.Paper04.measLemma1_alpha_lt_overlap_of_alphaConflict` (`theorem`, L2131)

```lean
theorem DPTheory.Paper04.measLemma1_alpha_lt_overlap_of_alphaConflict :
∀ {X : Type u_1} [inst : MeasurableSpace X] {α : ℝ} {D₁ D₂ : MeasureTheory.Measure X}
  [MeasureTheory.IsFiniteMeasure D₁] [MeasureTheory.IsFiniteMeasure D₂] {c₁ c₂ : X → Bool},
  DPTheory.Paper04.MeasurableConcept c₁ →
    DPTheory.Paper04.MeasurableConcept c₂ →
      DPTheory.Paper04.MeasAlphaConflict α D₁ c₁ D₂ c₂ →
        α < DPTheory.Paper04.measDisagreementOverlap D₁ c₁ D₂ c₂
```

### `DPTheory.Paper04.measDisagreementOverlap_le_one_sub_tvProb` (`theorem`, L2150)

```lean
theorem DPTheory.Paper04.measDisagreementOverlap_le_one_sub_tvProb :
∀ {X : Type u_1} [inst : MeasurableSpace X] (D₁ D₂ : MeasureTheory.Measure X)
  [MeasureTheory.IsProbabilityMeasure D₁] [MeasureTheory.IsProbabilityMeasure D₂]
  {c₁ c₂ : X → Bool},
  DPTheory.Paper04.MeasurableConcept c₁ →
    DPTheory.Paper04.MeasurableConcept c₂ →
      DPTheory.Paper04.measDisagreementOverlap D₁ c₁ D₂ c₂ ≤ 1 - DPTheory.tvProb D₁ D₂
```

### `DPTheory.Paper04.measDisagreementOverlap_eq_one_sub_tvProb_of_ne` (`theorem`, L2205)

```lean
theorem DPTheory.Paper04.measDisagreementOverlap_eq_one_sub_tvProb_of_ne :
∀ {X : Type u_1} [inst : MeasurableSpace X] (D₁ D₂ : MeasureTheory.Measure X)
  [MeasureTheory.IsProbabilityMeasure D₁] [MeasureTheory.IsProbabilityMeasure D₂]
  {c₁ c₂ : X → Bool},
  DPTheory.Paper04.MeasurableConcept c₁ →
    DPTheory.Paper04.MeasurableConcept c₂ →
      (∀ (x : X), c₁ x ≠ c₂ x) →
        DPTheory.Paper04.measDisagreementOverlap D₁ c₁ D₂ c₂ = 1 - DPTheory.tvProb D₁ D₂
```

### `DPTheory.Paper04.hasVCDimLe_finset_iff` (`theorem`, L2241)

```lean
theorem DPTheory.Paper04.hasVCDimLe_finset_iff :
∀ {X : Type u_1} [inst : Fintype X] [inst_1 : DecidableEq X] (C : Finset (X → Bool)) (v : ℕ),
  DPTheory.Paper04.HasVCDimLe (↑C) v ↔ DPTheory.Paper04.classVCDim C ≤ v
```

### `DPTheory.Paper04.exists_finite_coarsening_of_measurable` (`theorem`, L2271)

```lean
theorem DPTheory.Paper04.exists_finite_coarsening_of_measurable :
∀ {X : Type u} [inst : MeasurableSpace X] {ι : Type v_u} [Fintype ι] [DecidableEq ι]
  {C : Set (X → Bool)} {v : ℕ},
  DPTheory.Paper04.HasVCDimLe C v →
    ∀ (D : ι → MeasureTheory.Measure X) [∀ (i : ι), MeasureTheory.IsProbabilityMeasure (D i)]
      (c : ι → X → Bool),
      (∀ (i : ι), c i ∈ C) →
        (∀ (i : ι), DPTheory.Paper04.MeasurableConcept (c i)) →
          ∃ Y x x_1 C_fin D_fin c_fin,
            DPTheory.Paper04.classVCDim C_fin ≤ v ∧
              (∀ (i : ι), DPTheory.Paper04.IsProbDist (D_fin i)) ∧
                (∀ (i : ι), c_fin i ∈ C_fin) ∧
                  ∀ (i j : ι),
                    DPTheory.Paper04.measDisagreementOverlap (D i) (c i) (D j) (c j) ≤
                      DPTheory.Paper04.disagreementOverlap (D_fin i) (c_fin i) (D_fin j) (c_fin j)
```

### `DPTheory.Paper04.theorem1a_vc_zero_measurable` (`theorem`, L2433)

```lean
theorem DPTheory.Paper04.theorem1a_vc_zero_measurable :
∀ {X : Type u_1} [inst : MeasurableSpace X] {ι : Type u_2} [inst_1 : Fintype ι] [DecidableEq ι]
  {C : Set (X → Bool)},
  DPTheory.Paper04.HasVCDimLe C 0 →
    ∀ {γ : ℝ},
      0 < γ →
        ∀ (D : ι → MeasureTheory.Measure X) [∀ (i : ι), MeasureTheory.IsProbabilityMeasure (D i)]
          (c : ι → X → Bool),
          (∀ (i : ι), c i ∈ C) →
            (∀ (i : ι), DPTheory.Paper04.MeasurableConcept (c i)) →
              (∀ (i j : ι),
                  i ≠ j → γ ≤ DPTheory.Paper04.measDisagreementOverlap (D i) (c i) (D j) (c j)) →
                Fintype.card ι ≤ 1
```

### `DPTheory.Paper04.theorem1a_universal_packing_ub_measurable` (`theorem`, L2448)

```lean
theorem DPTheory.Paper04.theorem1a_universal_packing_ub_measurable :
∀ {X : Type u_1} [inst : MeasurableSpace X] {ι : Type u_2} [inst_1 : Fintype ι] [DecidableEq ι]
  {C : Set (X → Bool)} {v : ℕ},
  DPTheory.Paper04.HasVCDimLe C v →
    1 ≤ v →
      ∀ {γ : ℝ},
        0 < γ →
          γ ≤ 1 →
            ∀ (D : ι → MeasureTheory.Measure X)
              [∀ (i : ι), MeasureTheory.IsProbabilityMeasure (D i)] (c : ι → X → Bool),
              (∀ (i : ι), c i ∈ C) →
                (∀ (i : ι), DPTheory.Paper04.MeasurableConcept (c i)) →
                  (∀ (i j : ι),
                      i ≠ j →
                        γ ≤ DPTheory.Paper04.measDisagreementOverlap (D i) (c i) (D j) (c j)) →
                    ↑(Fintype.card ι) ≤ Real.exp (17 * ↑v / γ * Real.log (Real.exp 1 / γ))
```

### `DPTheory.Paper04.prop1_tight_asymptotic_ub_measurable` (`theorem`, L2468)

```lean
theorem DPTheory.Paper04.prop1_tight_asymptotic_ub_measurable :
∀ {X : Type u_1} [inst : MeasurableSpace X] {ι : Type u_2} [inst_1 : Fintype ι] [DecidableEq ι]
  {C : Set (X → Bool)} {v : ℕ},
  DPTheory.Paper04.HasVCDimLe C v →
    1 ≤ v →
      ∀ {γ : ℝ},
        0 < γ →
          γ < 1 →
            ∀ (D : ι → MeasureTheory.Measure X)
              [∀ (i : ι), MeasureTheory.IsProbabilityMeasure (D i)] (c : ι → X → Bool),
              (∀ (i : ι), c i ∈ C) →
                (∀ (i : ι), DPTheory.Paper04.MeasurableConcept (c i)) →
                  (∀ (i j : ι),
                      i ≠ j →
                        γ ≤ DPTheory.Paper04.measDisagreementOverlap (D i) (c i) (D j) (c j)) →
                    ↑(Fintype.card ι) ≤
                      Real.exp
                        ((2 + DPTheory.Paper04.prop1AsymptoticError γ) * (↑v / γ) *
                          Real.log (1 / γ))
```

### `DPTheory.Paper04.prop1_asymptotic_const_two_measurable` (`theorem`, L2486)

```lean
theorem DPTheory.Paper04.prop1_asymptotic_const_two_measurable :
∀ {η : ℝ},
  0 < η →
    ∃ γ₀,
      0 < γ₀ ∧
        γ₀ < 1 ∧
          ∀ {γ : ℝ},
            0 < γ →
              γ < γ₀ →
                ∀ {X : Type u} [inst : MeasurableSpace X] {ι : Type v_u} [inst_1 : Fintype ι]
                  [DecidableEq ι] {C : Set (X → Bool)} {v : ℕ},
                  DPTheory.Paper04.HasVCDimLe C v →
                    1 ≤ v →
                      ∀ (D : ι → MeasureTheory.Measure X)
                        [∀ (i : ι), MeasureTheory.IsProbabilityMeasure (D i)] (c : ι → X → Bool),
                        (∀ (i : ι), c i ∈ C) →
                          (∀ (i : ι), DPTheory.Paper04.MeasurableConcept (c i)) →
                            (∀ (i j : ι),
                                i ≠ j →
                                  γ ≤
                                    DPTheory.Paper04.measDisagreementOverlap (D i) (c i) (D j)
                                      (c j)) →
                              ↑(Fintype.card ι) ≤ Real.exp ((2 + η) * (↑v / γ) * Real.log (1 / γ))
```

### `DPTheory.Paper04.corollary1_unique_decoding_barrier_measurable` (`theorem`, L2525)

```lean
theorem DPTheory.Paper04.corollary1_unique_decoding_barrier_measurable :
∀ {X : Type u_1} {M : Type u_2} [inst : MeasurableSpace X] [inst_1 : PseudoMetricSpace M]
  [inst_2 : MeasurableSpace M] {C : Set (X → Bool)} {v : ℕ},
  DPTheory.Paper04.HasVCDimLe C v →
    1 ≤ v →
      ∀ {α r : ℝ},
        0 < α →
          α < 1 / 2 →
            0 < r →
              ∀ (P : Set M) (D : M → MeasureTheory.Measure X)
                [∀ (p : M), MeasureTheory.IsProbabilityMeasure (D p)] (c : M → X → Bool),
                (∀ p ∈ P, c p ∈ C) →
                  (∀ p ∈ P, DPTheory.Paper04.MeasurableConcept (c p)) →
                    ∀ (Φ : (X → Bool) → MeasureTheory.Measure M)
                      [∀ (h : X → Bool), MeasureTheory.IsProbabilityMeasure (Φ h)],
                      (∀ p ∈ P, MeasurableSet (Metric.ball p r)) →
                        (∀ p ∈ P,
                            ∀ (h : X → Bool),
                              DPTheory.Paper04.MeasurableConcept h →
                                DPTheory.Paper04.measConceptErr (D p) (c p) h ≤ α →
                                  ENNReal.ofReal (1 / 2) < (Φ h) (Metric.ball p r)) →
                          DPTheory.Paper04.metricPackingNumber P (2 * r) ≤
                            ENNReal.ofReal (Real.exp (17 * ↑v / α * Real.log (Real.exp 1 / α)))
```

### `DPTheory.Paper04.corollary1_unique_decoding_barrier` (`theorem`, L2589)

```lean
theorem DPTheory.Paper04.corollary1_unique_decoding_barrier :
∀ {X : Type u_1} [inst : Fintype X] [inst_1 : DecidableEq X] {ι : Type u_2} {M : Type u_3}
  [inst_2 : Fintype ι] [DecidableEq ι] [inst_4 : PseudoMetricSpace M] [inst_5 : MeasurableSpace M]
  {C : Finset (X → Bool)} {v : ℕ},
  DPTheory.Paper04.classVCDim C ≤ v →
    1 ≤ v →
      ∀ {α r : ℝ},
        0 < α →
          α < 1 / 2 →
            0 < r →
              ∀ (p : ι → M),
                (∀ (i j : ι), i ≠ j → 2 * r ≤ dist (p i) (p j)) →
                  ∀ (D : ι → X → ℝ) (c : ι → X → Bool),
                    (∀ (i : ι), DPTheory.Paper04.IsProbDist (D i)) →
                      (∀ (i : ι), c i ∈ C) →
                        ∀ (Φ : (X → Bool) → MeasureTheory.Measure M)
                          [∀ (h : X → Bool), MeasureTheory.IsProbabilityMeasure (Φ h)],
                          (∀ (i : ι), MeasurableSet (Metric.ball (p i) r)) →
                            (∀ (i : ι) (h : X → Bool),
                                DPTheory.Paper04.conceptErr (D i) (c i) h ≤ α →
                                  ENNReal.ofReal (1 / 2) < (Φ h) (Metric.ball (p i) r)) →
                              ↑(Fintype.card ι) ≤ Real.exp (17 * ↑v / α * Real.log (Real.exp 1 / α))
```

### `DPTheory.Paper04.fixed_dataset_packing_barrier_pureDP` (`theorem`, L2638)

```lean
theorem DPTheory.Paper04.fixed_dataset_packing_barrier_pureDP :
∀ {X : Type u_1} [inst : Fintype X] [inst_1 : DecidableEq X] {n v k : ℕ} {ι : Type u_2}
  [inst_2 : Fintype ι] [DecidableEq ι] [inst_4 : MeasurableSpace (X → Bool)]
  [DiscreteMeasurableSpace (X → Bool)] {C : Finset (X → Bool)},
  DPTheory.Paper04.classVCDim C ≤ v →
    1 ≤ v →
      ∀ {α ε β_err : ℝ},
        0 < α →
          α < 1 / 2 →
            0 ≤ β_err →
              β_err < 1 →
                ∀ (A : (Fin n → X × Bool) → MeasureTheory.Measure (X → Bool)),
                  DPTheory.ProbPureDP A DPTheory.HammingAdj ε →
                    ∀ (S₀ : Fin n → X × Bool) (S : ι → Fin n → X × Bool),
                      (∀ (i : ι), DPTheory.HammingDist (S i) S₀ ≤ k) →
                        ∀ (D : ι → X → ℝ) (c : ι → X → Bool),
                          (∀ (i : ι), DPTheory.Paper04.IsProbDist (D i)) →
                            (∀ (i : ι), c i ∈ C) →
                              (∀ (i j : ι),
                                  i ≠ j →
                                    DPTheory.Paper04.AlphaConflict α (D i) (c i) (D j) (c j)) →
                                (∀ (i : ι),
                                    ENNReal.ofReal (1 - β_err) ≤
                                      (A (S i))
                                        (DPTheory.Paper04.accurateHypotheses α (D i) (c i))) →
                                  ↑(Fintype.card ι) * (1 - β_err) ≤ Real.exp (↑k * ε) ∧
                                    ↑(Fintype.card ι) ≤
                                      Real.exp (17 * ↑v / α * Real.log (Real.exp 1 / α))
```

### `DPTheory.Paper04.fixed_dataset_packing_barrier_approxDP` (`theorem`, L2678)

```lean
theorem DPTheory.Paper04.fixed_dataset_packing_barrier_approxDP :
∀ {X : Type u_1} [inst : Fintype X] [inst_1 : DecidableEq X] {n v k : ℕ} {ι : Type u_2}
  [inst_2 : Fintype ι] [DecidableEq ι] [inst_4 : MeasurableSpace (X → Bool)]
  [DiscreteMeasurableSpace (X → Bool)] {C : Finset (X → Bool)},
  DPTheory.Paper04.classVCDim C ≤ v →
    1 ≤ v →
      ∀ {α ε δ β_err : ℝ},
        0 < α →
          α < 1 / 2 →
            δ < 1 →
              0 ≤ β_err →
                β_err < 1 →
                  ∀ (A : (Fin n → X × Bool) → MeasureTheory.Measure (X → Bool)),
                    DPTheory.ProbApproxDP A DPTheory.HammingAdj ε δ →
                      ∀ (S₀ : Fin n → X × Bool) (S : ι → Fin n → X × Bool),
                        (∀ (i : ι), DPTheory.HammingDist (S i) S₀ ≤ k) →
                          ∀ (D : ι → X → ℝ) (c : ι → X → Bool),
                            (∀ (i : ι), DPTheory.Paper04.IsProbDist (D i)) →
                              (∀ (i : ι), c i ∈ C) →
                                (∀ (i j : ι),
                                    i ≠ j →
                                      DPTheory.Paper04.AlphaConflict α (D i) (c i) (D j) (c j)) →
                                  (∀ (i : ι),
                                      ENNReal.ofReal (1 - β_err) ≤
                                        (A (S i))
                                          (DPTheory.Paper04.accurateHypotheses α (D i) (c i))) →
                                    ↑(Fintype.card ι) *
                                          (1 - β_err -
                                            (∑ j ∈ Finset.range k, Real.exp (↑j * ε)) * δ) ≤
                                        Real.exp (↑k * ε) ∧
                                      ↑(Fintype.card ι) ≤
                                        Real.exp (17 * ↑v / α * Real.log (Real.exp 1 / α))
```

### `DPTheory.Paper04.fixed_dataset_unique_decoding_postprocess_barrier` (`theorem`, L2715)

```lean
theorem DPTheory.Paper04.fixed_dataset_unique_decoding_postprocess_barrier :
∀ {X : Type u_1} [inst : Fintype X] [inst_1 : DecidableEq X] {n v k : ℕ} {ι : Type u_2}
  {M : Type u_3} [inst_2 : Fintype ι] [DecidableEq ι] [inst_4 : PseudoMetricSpace M]
  [inst_5 : MeasurableSpace M] [inst_6 : MeasurableSpace (X → Bool)]
  [DiscreteMeasurableSpace (X → Bool)] {C : Finset (X → Bool)},
  DPTheory.Paper04.classVCDim C ≤ v →
    1 ≤ v →
      ∀ {α r ε δ β_err : ℝ},
        0 < α →
          α < 1 / 2 →
            0 < r →
              δ < 1 →
                0 ≤ β_err →
                  β_err < 1 →
                    ∀ (A : (Fin n → X × Bool) → MeasureTheory.Measure (X → Bool)),
                      DPTheory.ProbApproxDP A DPTheory.HammingAdj ε δ →
                        ∀ (S₀ : Fin n → X × Bool) (S : ι → Fin n → X × Bool),
                          (∀ (i : ι), DPTheory.HammingDist (S i) S₀ ≤ k) →
                            ∀ (p : ι → M),
                              (∀ (i j : ι), i ≠ j → 2 * r ≤ dist (p i) (p j)) →
                                ∀ (D : ι → X → ℝ) (c : ι → X → Bool),
                                  (∀ (i : ι), DPTheory.Paper04.IsProbDist (D i)) →
                                    (∀ (i : ι), c i ∈ C) →
                                      ∀ (Φ : (X → Bool) → MeasureTheory.Measure M),
                                        Measurable Φ →
                                          ∀
                                            [∀ (h : X → Bool),
                                                MeasureTheory.IsProbabilityMeasure (Φ h)],
                                            (∀ (i : ι), MeasurableSet (Metric.ball (p i) r)) →
                                              (∀ (i : ι) (h : X → Bool),
                                                  DPTheory.Paper04.conceptErr (D i) (c i) h ≤ α →
                                                    ENNReal.ofReal (1 / 2) <
                                                      (Φ h) (Metric.ball (p i) r)) →
                                                (∀ (i : ι),
                                                    ENNReal.ofReal (1 - β_err) ≤
                                                      ((A (S i)).bind Φ) (Metric.ball (p i) r)) →
                                                  DPTheory.ProbApproxDP (fun S' => (A S').bind Φ)
                                                      DPTheory.HammingAdj ε δ ∧
                                                    ↑(Fintype.card ι) *
                                                          (1 - β_err -
                                                            (∑ j ∈ Finset.range k,
                                                                Real.exp (↑j * ε)) *
                                                              δ) ≤
                                                        Real.exp (↑k * ε) ∧
                                                      ↑(Fintype.card ι) ≤
                                                        Real.exp
                                                          (17 * ↑v / α * Real.log (Real.exp 1 / α))
```

### `DPTheory.Paper04.isProbabilityMeasure_labeledSampleMeasure` (`theorem`, L2777)

```lean
theorem DPTheory.Paper04.isProbabilityMeasure_labeledSampleMeasure :
∀ {X : Type u_1} [inst : Fintype X] (n : ℕ) [inst_1 : MeasurableSpace (Fin n → X × Bool)]
  {D : X → ℝ},
  DPTheory.Paper04.IsProbDist D →
    ∀ (c : X → Bool),
      MeasureTheory.IsProbabilityMeasure (DPTheory.Paper04.labeledSampleMeasure n D c)
```

### `DPTheory.Paper04.lintegral_labeledSampleMeasure` (`theorem`, L2795)

```lean
theorem DPTheory.Paper04.lintegral_labeledSampleMeasure :
∀ {X : Type u_1} [inst : Fintype X] (n : ℕ) [inst_1 : MeasurableSpace (Fin n → X × Bool)]
  [DiscreteMeasurableSpace (Fin n → X × Bool)] (D : X → ℝ) (c : X → Bool)
  (F : (Fin n → X × Bool) → ENNReal),
  ∫⁻ (S : Fin n → X × Bool), F S ∂DPTheory.Paper04.labeledSampleMeasure n D c =
    ∑ xs, ENNReal.ofReal (∏ i, D (xs i)) * F fun i => (xs i, c (xs i))
```

### `DPTheory.Paper04.dp_pac_packing_lower_bound_pureDP` (`theorem`, L2973)

```lean
theorem DPTheory.Paper04.dp_pac_packing_lower_bound_pureDP :
∀ {X : Type u_1} [inst : Fintype X] [inst_1 : DecidableEq X] {n v : ℕ} {ι : Type u_2}
  [inst_2 : Fintype ι] [DecidableEq ι] [inst_4 : MeasurableSpace (Fin n → X × Bool)]
  [inst_5 : DiscreteMeasurableSpace (Fin n → X × Bool)] [inst_6 : MeasurableSpace (X → Bool)]
  [inst_7 : DiscreteMeasurableSpace (X → Bool)] {C : Finset (X → Bool)},
  DPTheory.Paper04.classVCDim C ≤ v →
    1 ≤ v →
      ∀ {α ε β_err : ℝ},
        0 < α →
          α < 1 / 2 →
            ∀ {A : (Fin n → X × Bool) → MeasureTheory.Measure (X → Bool)},
              DPTheory.Paper04.IsPureDPPACLearner n C ε α β_err A →
                ∀ (D : ι → X → ℝ) (c : ι → X → Bool),
                  (∀ (i : ι), DPTheory.Paper04.IsProbDist (D i)) →
                    (∀ (i : ι), c i ∈ C) →
                      (∀ (i j : ι),
                          i ≠ j → DPTheory.Paper04.AlphaConflict α (D i) (c i) (D j) (c j)) →
                        ↑(Fintype.card ι) * (1 - β_err) ≤ Real.exp (↑n * ε) ∧
                          (1 ≤ Fintype.card ι →
                              0 < ε → Real.log (↑(Fintype.card ι) * (1 - β_err)) / ε ≤ ↑n) ∧
                            ↑(Fintype.card ι) ≤ Real.exp (17 * ↑v / α * Real.log (Real.exp 1 / α))
```

### `DPTheory.Paper04.dp_pac_packing_lower_bound_approxDP` (`theorem`, L3057)

```lean
theorem DPTheory.Paper04.dp_pac_packing_lower_bound_approxDP :
∀ {X : Type u_1} [inst : Fintype X] [inst_1 : DecidableEq X] {n v : ℕ} {ι : Type u_2}
  [inst_2 : Fintype ι] [DecidableEq ι] [inst_4 : MeasurableSpace (Fin n → X × Bool)]
  [inst_5 : DiscreteMeasurableSpace (Fin n → X × Bool)] [inst_6 : MeasurableSpace (X → Bool)]
  [inst_7 : DiscreteMeasurableSpace (X → Bool)] {C : Finset (X → Bool)},
  DPTheory.Paper04.classVCDim C ≤ v →
    1 ≤ v →
      ∀ {α ε δ β_err : ℝ},
        0 < α →
          α < 1 / 2 →
            ∀ {A : (Fin n → X × Bool) → MeasureTheory.Measure (X → Bool)},
              DPTheory.Paper04.IsApproxDPPACLearner n C ε δ α β_err A →
                ∀ (D : ι → X → ℝ) (c : ι → X → Bool),
                  (∀ (i : ι), DPTheory.Paper04.IsProbDist (D i)) →
                    (∀ (i : ι), c i ∈ C) →
                      (∀ (i j : ι),
                          i ≠ j → DPTheory.Paper04.AlphaConflict α (D i) (c i) (D j) (c j)) →
                        have δ_n := (∑ j ∈ Finset.range n, Real.exp (↑j * ε)) * δ;
                        ↑(Fintype.card ι) * (1 - β_err - δ_n) ≤ Real.exp (↑n * ε) ∧
                          (1 ≤ Fintype.card ι →
                              0 < ε →
                                0 < 1 - β_err - δ_n →
                                  Real.log (↑(Fintype.card ι) * (1 - β_err - δ_n)) / ε ≤ ↑n) ∧
                            ↑(Fintype.card ι) ≤ Real.exp (17 * ↑v / α * Real.log (Real.exp 1 / α))
```

### `DPTheory.Paper04.dp_pac_unique_decoding_postprocess_approxDP` (`theorem`, L3151)

```lean
theorem DPTheory.Paper04.dp_pac_unique_decoding_postprocess_approxDP :
∀ {X : Type u_1} [inst : Fintype X] [inst_1 : DecidableEq X] {n v : ℕ} {ι : Type u_2} {M : Type u_3}
  [inst_2 : Fintype ι] [DecidableEq ι] [inst_4 : PseudoMetricSpace M] [inst_5 : MeasurableSpace M]
  [inst_6 : MeasurableSpace (Fin n → X × Bool)]
  [inst_7 : DiscreteMeasurableSpace (Fin n → X × Bool)] [inst_8 : MeasurableSpace (X → Bool)]
  [inst_9 : DiscreteMeasurableSpace (X → Bool)] {C : Finset (X → Bool)},
  DPTheory.Paper04.classVCDim C ≤ v →
    1 ≤ v →
      ∀ {α r q ε δ β_err : ℝ},
        0 < α →
          α < 1 / 2 →
            0 < r →
              1 / 2 < q →
                ∀ {A : (Fin n → X × Bool) → MeasureTheory.Measure (X → Bool)},
                  DPTheory.Paper04.IsApproxDPPACLearner n C ε δ α β_err A →
                    ∀ (p : ι → M),
                      (∀ (i j : ι), i ≠ j → 2 * r ≤ dist (p i) (p j)) →
                        ∀ (D : ι → X → ℝ) (c : ι → X → Bool),
                          (∀ (i : ι), DPTheory.Paper04.IsProbDist (D i)) →
                            (∀ (i : ι), c i ∈ C) →
                              ∀ (Φ : (X → Bool) → MeasureTheory.Measure M),
                                Measurable Φ →
                                  ∀ [∀ (h : X → Bool), MeasureTheory.IsProbabilityMeasure (Φ h)],
                                    (∀ (i : ι), MeasurableSet (Metric.ball (p i) r)) →
                                      (∀ (i : ι) (h : X → Bool),
                                          DPTheory.Paper04.conceptErr (D i) (c i) h ≤ α →
                                            ENNReal.ofReal q ≤ (Φ h) (Metric.ball (p i) r)) →
                                        have δ_n := (∑ j ∈ Finset.range n, Real.exp (↑j * ε)) * δ;
                                        DPTheory.ProbApproxDP (fun S' => (A S').bind Φ)
                                            DPTheory.HammingAdj ε δ ∧
                                          (∀ (i : ι),
                                              ENNReal.ofReal (q * (1 - β_err)) ≤
                                                ∫⁻ (S : Fin n → X × Bool),
                                                  ((A S).bind Φ)
                                                    (Metric.ball (p i)
                                                      r) ∂DPTheory.Paper04.labeledSampleMeasure n
                                                    (D i) (c i)) ∧
                                            ↑(Fintype.card ι) * (q * (1 - β_err) - δ_n) ≤
                                                Real.exp (↑n * ε) ∧
                                              (1 ≤ Fintype.card ι →
                                                  0 < ε →
                                                    0 < q * (1 - β_err) - δ_n →
                                                      Real.log
                                                            (↑(Fintype.card ι) *
                                                              (q * (1 - β_err) - δ_n)) /
                                                          ε ≤
                                                        ↑n) ∧
                                                ↑(Fintype.card ι) ≤
                                                  Real.exp (17 * ↑v / α * Real.log (Real.exp 1 / α))
```

### `DPTheory.Paper04.treeNode_add_one` (`theorem`, L3316)

```lean
theorem DPTheory.Paper04.treeNode_add_one :
∀ (k : ℕ) (ℓ : Fin k) (p : ℕ), DPTheory.Paper04.treeNode k ℓ p + 1 = (2 * p + 1) * 2 ^ (k - ↑ℓ - 1)
```

### `DPTheory.Paper04.treeNode_lt` (`theorem`, L3328)

```lean
theorem DPTheory.Paper04.treeNode_lt :
∀ {k t : ℕ}, t < 2 ^ k → ∀ (ℓ : Fin k), DPTheory.Paper04.treeNode k ℓ (t / 2 ^ (k - ↑ℓ)) < 2 ^ k - 1
```

### `DPTheory.Paper04.treePathNode_injective` (`theorem`, L3355)

```lean
theorem DPTheory.Paper04.treePathNode_injective :
∀ (k : ℕ) (t : Fin (2 ^ k)), Function.Injective (DPTheory.Paper04.treePathNode k t)
```

### `DPTheory.Paper04.card_treePath` (`theorem`, L3387)

```lean
theorem DPTheory.Paper04.card_treePath :
∀ (k : ℕ) (t : Fin (2 ^ k)), (DPTheory.Paper04.treePath k t).card = k
```

### `DPTheory.Paper04.isProbDist_treeDist` (`theorem`, L3396)

```lean
theorem DPTheory.Paper04.isProbDist_treeDist :
∀ {k : ℕ}, 1 ≤ k → ∀ (t : Fin (2 ^ k)), DPTheory.Paper04.IsProbDist (DPTheory.Paper04.treeDist k t)
```

### `DPTheory.Paper04.classVCDim_treeClass` (`theorem`, L3411)

```lean
theorem DPTheory.Paper04.classVCDim_treeClass :
∀ {k : ℕ}, 1 ≤ k → DPTheory.Paper04.classVCDim (DPTheory.Paper04.treeClass k) = 1
```

### `DPTheory.Paper04.tree_lca_disagreement` (`theorem`, L3454)

```lean
theorem DPTheory.Paper04.tree_lca_disagreement :
∀ {k : ℕ} {t₁ t₂ : Fin (2 ^ k)},
  ↑t₁ < ↑t₂ →
    ∃ ℓ,
      DPTheory.Paper04.treePathNode k t₁ ℓ = DPTheory.Paper04.treePathNode k t₂ ℓ ∧
        DPTheory.Paper04.treeConcept k t₁ (DPTheory.Paper04.treePathNode k t₁ ℓ) ≠
          DPTheory.Paper04.treeConcept k t₂ (DPTheory.Paper04.treePathNode k t₁ ℓ)
```

### `DPTheory.Paper04.tree_disagreementOverlap_ge` (`theorem`, L3529)

```lean
theorem DPTheory.Paper04.tree_disagreementOverlap_ge :
∀ {k : ℕ},
  1 ≤ k →
    ∀ {t₁ t₂ : Fin (2 ^ k)},
      t₁ ≠ t₂ →
        1 / ↑k ≤
          DPTheory.Paper04.disagreementOverlap (DPTheory.Paper04.treeDist k t₁)
            (DPTheory.Paper04.treeConcept k t₁) (DPTheory.Paper04.treeDist k t₂)
            (DPTheory.Paper04.treeConcept k t₂)
```

### `DPTheory.Paper04.theorem1b_vc_one` (`theorem`, L3558)

```lean
theorem DPTheory.Paper04.theorem1b_vc_one :
∀ {γ : ℝ},
  0 < γ →
    γ ≤ 1 →
      have k := ⌊1 / γ⌋₊;
      DPTheory.Paper04.classVCDim (DPTheory.Paper04.treeClass k) = 1 ∧
        Fintype.card (Fin (2 ^ k)) = 2 ^ ⌊1 / γ⌋₊ ∧
          (∀ (t : Fin (2 ^ k)),
              DPTheory.Paper04.IsProbDist (DPTheory.Paper04.treeDist k t) ∧
                DPTheory.Paper04.treeConcept k t ∈ DPTheory.Paper04.treeClass k) ∧
            ∀ (t₁ t₂ : Fin (2 ^ k)),
              t₁ ≠ t₂ →
                γ ≤
                  DPTheory.Paper04.disagreementOverlap (DPTheory.Paper04.treeDist k t₁)
                    (DPTheory.Paper04.treeConcept k t₁) (DPTheory.Paper04.treeDist k t₂)
                    (DPTheory.Paper04.treeConcept k t₂)
```

### `DPTheory.Paper04.isProbDist_prodTreeDist` (`theorem`, L3598)

```lean
theorem DPTheory.Paper04.isProbDist_prodTreeDist :
∀ {k v : ℕ},
  1 ≤ k →
    1 ≤ v →
      ∀ (t : Fin v → Fin (2 ^ k)), DPTheory.Paper04.IsProbDist (DPTheory.Paper04.prodTreeDist k v t)
```

### `DPTheory.Paper04.classVCDim_prodTreeClass` (`theorem`, L3611)

```lean
theorem DPTheory.Paper04.classVCDim_prodTreeClass :
∀ {k v : ℕ}, 1 ≤ k → DPTheory.Paper04.classVCDim (DPTheory.Paper04.prodTreeClass k v) = v
```

### `DPTheory.Paper04.prodTree_disagreementOverlap_ge` (`theorem`, L3665)

```lean
theorem DPTheory.Paper04.prodTree_disagreementOverlap_ge :
∀ {k v : ℕ},
  1 ≤ k →
    1 ≤ v →
      ∀ (t₁ t₂ : Fin v → Fin (2 ^ k)),
        ↑(hammingDist t₁ t₂) / (↑v * ↑k) ≤
          DPTheory.Paper04.disagreementOverlap (DPTheory.Paper04.prodTreeDist k v t₁)
            (DPTheory.Paper04.prodTreeConcept k v t₁) (DPTheory.Paper04.prodTreeDist k v t₂)
            (DPTheory.Paper04.prodTreeConcept k v t₂)
```

### `DPTheory.Paper04.exists_gilbert_varshamov_code` (`theorem`, L3721)

```lean
theorem DPTheory.Paper04.exists_gilbert_varshamov_code :
∀ {v q : ℕ},
  1 ≤ v →
    1 ≤ q →
      ∃ W,
        (∀ t₁ ∈ W, ∀ t₂ ∈ W, t₁ ≠ t₂ → (v + 1) / 2 ≤ hammingDist t₁ t₂) ∧
          q ^ v ≤ W.card * (2 ^ v * q ^ ((v + 1) / 2 - 1))
```

### `DPTheory.Paper04.theorem1b_general` (`theorem`, L3827)

```lean
theorem DPTheory.Paper04.theorem1b_general :
∀ {v : ℕ},
  1 ≤ v →
    ∀ {γ : ℝ},
      0 < γ →
        γ ≤ 1 / 6 →
          have k := ⌊1 / (2 * γ)⌋₊;
          DPTheory.Paper04.classVCDim (DPTheory.Paper04.prodTreeClass k v) = v ∧
            ∃ W,
              2 ^ (↑v / (16 * γ)) ≤ ↑W.card ∧
                (∀ t ∈ W,
                    DPTheory.Paper04.IsProbDist (DPTheory.Paper04.prodTreeDist k v t) ∧
                      DPTheory.Paper04.prodTreeConcept k v t ∈ DPTheory.Paper04.prodTreeClass k v) ∧
                  ∀ t₁ ∈ W,
                    ∀ t₂ ∈ W,
                      t₁ ≠ t₂ →
                        γ ≤
                          DPTheory.Paper04.disagreementOverlap
                            (DPTheory.Paper04.prodTreeDist k v t₁)
                            (DPTheory.Paper04.prodTreeConcept k v t₁)
                            (DPTheory.Paper04.prodTreeDist k v t₂)
                            (DPTheory.Paper04.prodTreeConcept k v t₂)
```

## 3. Compiled Non-Vacuity Witnesses (3)

### `DPTheory.Paper04.witness_theorem1a_and_1b_vc_one` (`theorem`, L3937)

```lean
theorem DPTheory.Paper04.witness_theorem1a_and_1b_vc_one :
DPTheory.Paper04.classVCDim (DPTheory.Paper04.treeClass 2) = 1 ∧
  (∀ (t : Fin (2 ^ 2)),
      DPTheory.Paper04.IsProbDist (DPTheory.Paper04.treeDist 2 t) ∧
        DPTheory.Paper04.treeConcept 2 t ∈ DPTheory.Paper04.treeClass 2) ∧
    (∀ (t₁ t₂ : Fin (2 ^ 2)),
        t₁ ≠ t₂ →
          1 / 2 ≤
            DPTheory.Paper04.disagreementOverlap (DPTheory.Paper04.treeDist 2 t₁)
              (DPTheory.Paper04.treeConcept 2 t₁) (DPTheory.Paper04.treeDist 2 t₂)
              (DPTheory.Paper04.treeConcept 2 t₂)) ∧
      4 ≤ Real.exp (17 * 1 / (1 / 2) * Real.log (Real.exp 1 / (1 / 2)))
```

### `DPTheory.Paper04.witness_theorem1b_general_and_ub_v2` (`theorem`, L3963)

```lean
theorem DPTheory.Paper04.witness_theorem1b_general_and_ub_v2 :
DPTheory.Paper04.classVCDim (DPTheory.Paper04.prodTreeClass 3 2) = 2 ∧
  ∃ W,
    2 ^ (2 / (16 * (1 / 6))) ≤ ↑W.card ∧
      ↑W.card ≤ Real.exp (17 * 2 / (1 / 6) * Real.log (Real.exp 1 / (1 / 6)))
```

### `DPTheory.Paper04.witness_corollary1_and_dp_pac_pureDP` (`theorem`, L3989)

```lean
theorem DPTheory.Paper04.witness_corollary1_and_dp_pac_pureDP :
have c := fun b x => b;
have C := Finset.image c Finset.univ;
have A := fun S =>
  ENNReal.ofReal (3 / 4) • MeasureTheory.Measure.dirac (c (S 0).2) +
    ENNReal.ofReal (1 / 4) • MeasureTheory.Measure.dirac (c !(S 0).2);
DPTheory.Paper04.classVCDim C = 1 ∧
  DPTheory.Paper04.IsPureDPPACLearner 1 C (Real.log 3) (1 / 4) (1 / 4) A ∧
    2 * (1 - 1 / 4) ≤ Real.exp (1 * Real.log 3) ∧
      Real.log (2 * (1 - 1 / 4)) / Real.log 3 ≤ 1 ∧
        2 ≤ Real.exp (17 * 1 / (1 / 4) * Real.log (Real.exp 1 / (1 / 4)))
```

## 4. Negative-Control / Anti-Gaming Theorems (4)

### `DPTheory.Paper04.fixed_dataset_not_pac_counterexample` (`theorem`, L2838)

```lean
theorem DPTheory.Paper04.fixed_dataset_not_pac_counterexample :
∃ C A S₀ S_wit D c,
  DPTheory.Paper04.classVCDim C = 1 ∧
    DPTheory.ProbPureDP A DPTheory.HammingAdj (Real.log 3) ∧
      (∀ (i : Bool), DPTheory.HammingDist (S_wit i) S₀ ≤ 1) ∧
        (∀ (i : Bool), DPTheory.Paper04.IsProbDist (D i) ∧ c i ∈ C) ∧
          (∀ (i j : Bool), i ≠ j → DPTheory.Paper04.AlphaConflict (1 / 4) (D i) (c i) (D j) (c j)) ∧
            (∀ (i : Bool),
                ENNReal.ofReal (1 - 1 / 4) ≤
                  (A (S_wit i)) (DPTheory.Paper04.accurateHypotheses (1 / 4) (D i) (c i))) ∧
              (∀ (i : Bool),
                  ∫⁻ (S : Fin 1 → Unit × Bool),
                      (A S)
                        (DPTheory.Paper04.accurateHypotheses (1 / 4) (D i)
                          (c i)) ∂DPTheory.Paper04.labeledSampleMeasure 1 (D i) (c i) =
                    ENNReal.ofReal (1 / 4)) ∧
                ¬DPTheory.Paper04.IsPureDPPACLearner 1 C (Real.log 3) (1 / 4) (1 / 4) A
```

### `DPTheory.Paper04.neg_ctrl_zero_measure_not_probDP_or_pac` (`theorem`, L4131)

```lean
theorem DPTheory.Paper04.neg_ctrl_zero_measure_not_probDP_or_pac :
∀ (ε δ α β_err : ℝ) (C : Finset (Unit → Bool)),
  have M0 := fun x => 0;
  DPTheory.PureDP M0 DPTheory.HammingAdj ε ∧
    DPTheory.ApproxDP M0 DPTheory.HammingAdj ε δ ∧
      ¬DPTheory.ProbPureDP M0 DPTheory.HammingAdj ε ∧
        ¬DPTheory.ProbApproxDP M0 DPTheory.HammingAdj ε δ ∧
          ¬DPTheory.Paper04.IsPureDPPACLearner 1 C ε α β_err M0 ∧
            ¬DPTheory.Paper04.IsApproxDPPACLearner 1 C ε δ α β_err M0
```

### `DPTheory.Paper04.neg_ctrl_deterministic_erm_not_dp` (`theorem`, L4155)

```lean
theorem DPTheory.Paper04.neg_ctrl_deterministic_erm_not_dp :
have A_det := fun S => MeasureTheory.Measure.dirac fun x => (S 0).2;
(∀ (ε : ℝ), ¬DPTheory.ProbPureDP A_det DPTheory.HammingAdj ε) ∧
  ∀ (ε δ : ℝ), δ < 1 → ¬DPTheory.ProbApproxDP A_det DPTheory.HammingAdj ε δ
```

### `DPTheory.Paper04.neg_ctrl_vc_zero_no_two_packing` (`theorem`, L4191)

```lean
theorem DPTheory.Paper04.neg_ctrl_vc_zero_no_two_packing :
∀ {γ : ℝ},
  0 < γ →
    have C := {fun x => false};
    DPTheory.Paper04.classVCDim C = 0 ∧
      ¬∃ D c,
          (∀ (i : Fin 2), c i ∈ C) ∧
            ∀ (i j : Fin 2),
              i ≠ j → γ ≤ DPTheory.Paper04.disagreementOverlap (D i) (c i) (D j) (c j)
```

## 5. Index of Remaining Public Declarations (0)

_None._
