# Kernel SpecAudit Ledger: `HeavyTailedMeanDP.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/HeavyTailedMeanDP.lean` |
| Module | `DPTheory.Papers.HeavyTailedMeanDP` |
| SHA-256 | `48a2cfcbe8e85f65426a06697c63688466ca6cb2361263d9c87c3a36bea88866` |
| Line Count | 1,078 |
| Total Local Kernel Declarations | 138 |
| User-Visible Declarations | 89 (89 public, 0 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 0 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 27 / 27 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 5 |
| Negative-Control / Anti-Gaming Theorems | 3 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (28)

### `DPTheory.HeavyTailedMeanDP.V` (`abbrev`, L59)

```lean
abbrev DPTheory.HeavyTailedMeanDP.V :
ℕ → Type
:=
fun d => EuclideanSpace ℝ (Fin d)
```

### `DPTheory.HeavyTailedMeanDP.mahal` (`def`, L61)

```lean
def DPTheory.HeavyTailedMeanDP.mahal :
{d : ℕ} →
  (DPTheory.HeavyTailedMeanDP.V d ≃ₗ[ℝ] DPTheory.HeavyTailedMeanDP.V d) →
    DPTheory.HeavyTailedMeanDP.V d → DPTheory.HeavyTailedMeanDP.V d → ℝ
:=
fun {d} W x μ => ‖W (x - μ)‖
```

### `DPTheory.HeavyTailedMeanDP.directional` (`def`, L68)

```lean
def DPTheory.HeavyTailedMeanDP.directional :
{d : ℕ} →
  MeasureTheory.Measure (DPTheory.HeavyTailedMeanDP.V d) →
    (DPTheory.HeavyTailedMeanDP.V d → DPTheory.HeavyTailedMeanDP.V d) → ℝ → ℝ → Prop
:=
fun {d} P Z k C =>
  ∀ (v : DPTheory.HeavyTailedMeanDP.V d),
    ‖v‖ = 1 →
      MeasureTheory.Integrable (fun x => |inner ℝ (Z x) v| ^ k) P ∧
        ∫ (x : DPTheory.HeavyTailedMeanDP.V d), |inner ℝ (Z x) v| ^ k ∂P ≤ C ^ k
```

### `DPTheory.HeavyTailedMeanDP.knownScale` (`def`, L73)

```lean
def DPTheory.HeavyTailedMeanDP.knownScale :
{d : ℕ} →
  MeasureTheory.Measure (DPTheory.HeavyTailedMeanDP.V d) →
    DPTheory.HeavyTailedMeanDP.V d → ℝ → ℝ → Prop
:=
fun {d} P μ k σ =>
  MeasureTheory.IsProbabilityMeasure P ∧
    2 ≤ k ∧
      0 < σ ∧
        MeasureTheory.Integrable id P ∧
          ∫ (x : DPTheory.HeavyTailedMeanDP.V d), x ∂P = μ ∧
            DPTheory.HeavyTailedMeanDP.directional P (fun x => x - μ) k σ
```

### `DPTheory.HeavyTailedMeanDP.hypercontractive` (`def`, L77)

```lean
def DPTheory.HeavyTailedMeanDP.hypercontractive :
{d : ℕ} →
  MeasureTheory.Measure (DPTheory.HeavyTailedMeanDP.V d) →
    DPTheory.HeavyTailedMeanDP.V d →
      (DPTheory.HeavyTailedMeanDP.V d ≃ₗ[ℝ] DPTheory.HeavyTailedMeanDP.V d) → ℝ → ℝ → Prop
:=
fun {d} P μ W k C =>
  MeasureTheory.IsProbabilityMeasure P ∧
    2 ≤ k ∧
      1 ≤ C ∧
        MeasureTheory.Integrable id P ∧
          ∫ (x : DPTheory.HeavyTailedMeanDP.V d), x ∂P = μ ∧
            (∀ (v : DPTheory.HeavyTailedMeanDP.V d),
                MeasureTheory.Integrable (fun x => inner ℝ (W (x - μ)) v ^ 2) P ∧
                  ∫ (x : DPTheory.HeavyTailedMeanDP.V d), inner ℝ (W (x - μ)) v ^ 2 ∂P = ‖v‖ ^ 2) ∧
              DPTheory.HeavyTailedMeanDP.directional P (fun x => W (x - μ)) k C
```

### `DPTheory.HeavyTailedMeanDP.Atom` (`abbrev`, L86)

```lean
abbrev DPTheory.HeavyTailedMeanDP.Atom :
ℕ → Type
:=
fun d => Option (Fin d × Bool)
```

### `DPTheory.HeavyTailedMeanDP.mass` (`def`, L88)

```lean
def DPTheory.HeavyTailedMeanDP.mass :
{d : ℕ} → ℝ → DPTheory.HeavyTailedMeanDP.Atom d → ℝ
:=
fun {d} p x =>
  match x with
  | none => 1 - p
  | some val => p / (2 * ↑d)
```

### `DPTheory.HeavyTailedMeanDP.spike` (`def`, L92)

```lean
def DPTheory.HeavyTailedMeanDP.spike :
{d : ℕ} → ℝ → DPTheory.HeavyTailedMeanDP.Atom d → Fin d → ℝ
:=
fun {d} a x =>
  match (motive := DPTheory.HeavyTailedMeanDP.Atom d → Fin d → ℝ) x with
  | none => 0
  | some (i, b) => fun j => if i = j then if b = true then a else -a else 0
```

### `DPTheory.HeavyTailedMeanDP.iidMass` (`def`, L133)

```lean
def DPTheory.HeavyTailedMeanDP.iidMass :
{n d : ℕ} → ℝ → (Fin n → DPTheory.HeavyTailedMeanDP.Atom d) → ℝ
:=
fun {n d} p u => ∏ i, DPTheory.HeavyTailedMeanDP.mass p (u i)
```

### `DPTheory.HeavyTailedMeanDP.scatterFailure` (`def`, L142)

```lean
def DPTheory.HeavyTailedMeanDP.scatterFailure :
{n d : ℕ} → ((Fin n → Fin d → ℝ) → MeasureTheory.Measure ℝ) → ℝ → ℝ → ℝ → ℝ
:=
fun {n d} M p a L =>
  have s := p / (2 * ↑d) * 2 * a ^ 2;
  ∑ u,
    DPTheory.HeavyTailedMeanDP.iidMass p u *
      (1 - (M (DPTheory.HeavyTailedMeanDP.spike a ∘ u)).real (Set.Icc (s / L) (L * s)))
```

### `DPTheory.HeavyTailedMeanDP.clip` (`def`, L291)

```lean
def DPTheory.HeavyTailedMeanDP.clip :
{H : Type} → [inst : NormedAddCommGroup H] → [InnerProductSpace ℝ H] → ℝ → H → H
:=
fun {H} [NormedAddCommGroup H] [InnerProductSpace ℝ H] B x => if ‖x‖ ≤ B then x else (B / ‖x‖) • x
```

### `DPTheory.HeavyTailedMeanDP.score` (`def`, L393)

```lean
def DPTheory.HeavyTailedMeanDP.score :
{n : ℕ} →
  {H : Type} → [inst : NormedAddCommGroup H] → [InnerProductSpace ℝ H] → ℝ → (Fin n → H) → H → H
:=
fun {n} {H} [NormedAddCommGroup H] [InnerProductSpace ℝ H] B D x =>
  ∑ i, DPTheory.HeavyTailedMeanDP.clip B (x - D i)
```

### `DPTheory.HeavyTailedMeanDP.inliers` (`def`, L395)

```lean
def DPTheory.HeavyTailedMeanDP.inliers :
{n : ℕ} → {H : Type} → [NormedAddCommGroup H] → ℝ → (Fin n → H) → H → Finset (Fin n)
:=
fun {n} {H} [NormedAddCommGroup H] B D x => {i | ‖x - D i‖ ≤ B / 2}
```

### `DPTheory.HeavyTailedMeanDP.block` (`def`, L474)

```lean
def DPTheory.HeavyTailedMeanDP.block :
{b m : ℕ} → {X : Type} → (Fin (b * m) → X) → Fin b → Fin m → X
:=
fun {b m} {X} D j i => D (finProdFinEquiv (j, i))
```

### `DPTheory.HeavyTailedMeanDP.chooseBlock` (`def`, L477)

```lean
def DPTheory.HeavyTailedMeanDP.chooseBlock :
{b m : ℕ} →
  {X Y : Type} →
    [inst : MeasurableSpace Y] → ((Fin m → X) → Y) → (Fin (b * m) → X) → MeasureTheory.Measure Y
:=
fun {b m} {X Y} [MeasurableSpace Y] q D =>
  (↑b)⁻¹ • ∑ j, MeasureTheory.Measure.dirac (q (DPTheory.HeavyTailedMeanDP.block D j))
```

### `DPTheory.HeavyTailedMeanDP.avg` (`def`, L526)

```lean
def DPTheory.HeavyTailedMeanDP.avg :
{m : ℕ} → {H : Type} → [inst : NormedAddCommGroup H] → [NormedSpace ℝ H] → (Fin m → H) → H
:=
fun {m} {H} [NormedAddCommGroup H] [NormedSpace ℝ H] D => (↑m)⁻¹ • ∑ i, D i
```

### `DPTheory.HeavyTailedMeanDP.samples` (`def`, L542)

```lean
def DPTheory.HeavyTailedMeanDP.samples :
{d : ℕ} →
  MeasureTheory.Measure (DPTheory.HeavyTailedMeanDP.V d) →
    (n : ℕ) → MeasureTheory.Measure (Fin n → DPTheory.HeavyTailedMeanDP.V d)
:=
fun {d} P n => MeasureTheory.Measure.pi fun x => P
```

### `DPTheory.HeavyTailedMeanDP.weight` (`def`, L652)

```lean
def DPTheory.HeavyTailedMeanDP.weight :
ℝ → ℝ → ℝ
:=
fun B r => min 1 (max 0 ((B / 2 - r) / (B / 4)))
```

### `DPTheory.HeavyTailedMeanDP.pin` (`def`, L654)

```lean
def DPTheory.HeavyTailedMeanDP.pin :
{n : ℕ} → (Fin n → ℝ) → ℝ → ℝ → ℝ
:=
fun {n} D B x => (∑ i, DPTheory.HeavyTailedMeanDP.weight B ‖x - D i‖) / ↑n
```

### `DPTheory.HeavyTailedMeanDP.margin` (`def`, L656)

```lean
def DPTheory.HeavyTailedMeanDP.margin :
{n : ℕ} → (Fin n → ℝ) → ℝ → ℝ → ℝ
:=
fun {n} D B x =>
  if
      n < 64 ∨
        B / 200 < ‖DPTheory.HeavyTailedMeanDP.score B D x‖ ∨
          DPTheory.HeavyTailedMeanDP.pin D B x ≤ 1 / 2 then
    0
  else ↑n / 34 * (DPTheory.HeavyTailedMeanDP.pin D B x - 1 / 2)
```

### `DPTheory.HeavyTailedMeanDP.huberGD` (`def`, L690)

```lean
def DPTheory.HeavyTailedMeanDP.huberGD :
{n : ℕ} → (Fin n → ℝ) → ℝ → ℝ
:=
fun {n} D B =>
  have median := ((List.ofFn D).mergeSort fun a b => decide (a ≤ b))[n / 2]?.getD 0;
  have T := ⌈16 / 3 + 5 * Real.log (200 * ↑n)⌉₊;
  (fun x => x - DPTheory.HeavyTailedMeanDP.score B D x / (2 * ↑n))^[T] median
```

### `DPTheory.HeavyTailedMeanDP.pass` (`def`, L695)

```lean
def DPTheory.HeavyTailedMeanDP.pass :
ℝ → ℝ → ℝ → ℝ
:=
fun ε δ γ =>
  have z := ε / 2 * (2 - γ) + Real.log (4 / δ);
  if γ = 0 then 0 else if 0 ≤ z then Real.exp (-z) / 2 else 1 - Real.exp z / 2
```

### `DPTheory.HeavyTailedMeanDP.Output` (`abbrev`, L726)

```lean
abbrev DPTheory.HeavyTailedMeanDP.Output :
Type
:=
Unit ⊕ ℝ
```

### `DPTheory.HeavyTailedMeanDP.testRelease` (`def`, L728)

```lean
def DPTheory.HeavyTailedMeanDP.testRelease :
ℝ → MeasureTheory.Measure ℝ → MeasureTheory.Measure DPTheory.HeavyTailedMeanDP.Output
:=
fun p ν =>
  ENNReal.ofReal (1 - p) • MeasureTheory.Measure.dirac (Sum.inl ()) +
    ENNReal.ofReal p • MeasureTheory.Measure.map Sum.inr ν
```

### `DPTheory.HeavyTailedMeanDP.huberPTR` (`def`, L758)

```lean
def DPTheory.HeavyTailedMeanDP.huberPTR :
{n : ℕ} → ℝ → ℝ → ℝ → (Fin n → ℝ) → MeasureTheory.Measure DPTheory.HeavyTailedMeanDP.Output
:=
fun {n} B ε δ D =>
  have x := DPTheory.HeavyTailedMeanDP.huberGD D B;
  have τ := 8.1 * B / ↑n / min (ε / 2 / (5 * √(Real.log (4 / δ)))) (√(ε / 2) / 2);
  DPTheory.HeavyTailedMeanDP.testRelease
    (DPTheory.HeavyTailedMeanDP.pass ε δ (DPTheory.HeavyTailedMeanDP.margin D B x))
    (ProbabilityTheory.gaussianReal x (τ ^ 2).toNNReal)
```

### `DPTheory.HeavyTailedMeanDP.step` (`def`, L788)

```lean
def DPTheory.HeavyTailedMeanDP.step :
{n : ℕ} → ℝ → ℝ → (Fin n → ℝ) → ℝ
:=
fun {n} B c D => c - DPTheory.HeavyTailedMeanDP.score B D c / (2 * ↑n)
```

### `DPTheory.HeavyTailedMeanDP.normalizedMoment` (`def`, L900)

```lean
def DPTheory.HeavyTailedMeanDP.normalizedMoment :
ℝ → ℝ → ℝ → ℝ
:=
fun p a k =>
  ∑ i,
    DPTheory.HeavyTailedMeanDP.mass p i *
      |DPTheory.HeavyTailedMeanDP.spike a i 0 / a * p ^ (-1 / 2)| ^ k
```

### `DPTheory.HeavyTailedMeanDP.hardMass` (`def`, L914)

```lean
def DPTheory.HeavyTailedMeanDP.hardMass :
ℝ → ℝ → ℝ
:=
fun C k => (C / 2) ^ (-(2 * k / (k - 2)))
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (20)

### `DPTheory.HeavyTailedMeanDP.common_atom` (`theorem`, L148)

```lean
theorem DPTheory.HeavyTailedMeanDP.common_atom :
∀ {n d : ℕ} (M : (Fin n → Fin d → ℝ) → MeasureTheory.Measure ℝ),
  (∀ (x : Fin n → Fin d → ℝ), MeasureTheory.IsProbabilityMeasure (M x)) →
    ∀ {p : ℝ},
      0 ≤ p →
        p ≤ 1 →
          ∀ (a L : ℝ),
            have s := p / (2 * ↑d) * 2 * a ^ 2;
            (1 - p) ^ n * (1 - (M 0).real (Set.Icc (s / L) (L * s))) ≤
              DPTheory.HeavyTailedMeanDP.scatterFailure M p a L
```

### `DPTheory.HeavyTailedMeanDP.scatter_two_point` (`theorem`, L166)

```lean
theorem DPTheory.HeavyTailedMeanDP.scatter_two_point :
∀ {n d : ℕ} [NeZero d] (M : (Fin n → Fin d → ℝ) → MeasureTheory.Measure ℝ),
  (∀ (x : Fin n → Fin d → ℝ), MeasureTheory.IsProbabilityMeasure (M x)) →
    ∀ {p L : ℝ},
      0 < p →
        p ≤ 1 →
          ↑n * p ≤ 1 / 10 →
            1 ≤ L →
              9 / 20 ≤ DPTheory.HeavyTailedMeanDP.scatterFailure M p 1 L ∨
                9 / 20 ≤ DPTheory.HeavyTailedMeanDP.scatterFailure M p (2 * L) L
```

### `DPTheory.HeavyTailedMeanDP.finite_packing` (`theorem`, L232)

```lean
theorem DPTheory.HeavyTailedMeanDP.finite_packing :
∀ {n : ℕ} {X Y : Type} [inst : DecidableEq X] [inst_1 : MeasurableSpace Y]
  {M : (Fin n → X) → MeasureTheory.Measure Y} {ε : ℝ} {ι : Type} [inst_2 : Fintype ι],
  DPTheory.ProbApproxDP M DPTheory.HammingAdj ε 0 →
    ∀ (D : Fin n → X) (E : ι → Set Y),
      (∀ (i : ι), MeasurableSet (E i)) →
        (Pairwise fun i j => Disjoint (E i) (E j)) →
          (∀ (i : ι), ∃ x, ENNReal.ofReal (3 / 4) ≤ (M x) (E i)) →
            ↑(Fintype.card ι) * (3 / 4) ≤ Real.exp (↑n * ε)
```

### `DPTheory.HeavyTailedMeanDP.no_infinite_packing` (`theorem`, L248)

```lean
theorem DPTheory.HeavyTailedMeanDP.no_infinite_packing :
∀ {n : ℕ} {X Y : Type} [inst : DecidableEq X] [inst_1 : MeasurableSpace Y]
  {M : (Fin n → X) → MeasureTheory.Measure Y} {ε : ℝ},
  DPTheory.ProbApproxDP M DPTheory.HammingAdj ε 0 →
    ∀ (D : Fin n → X) (E : ℕ → Set Y),
      (∀ (i : ℕ), MeasurableSet (E i)) →
        (Pairwise fun i j => Disjoint (E i) (E j)) →
          ∃ i, ∀ (x : Fin n → X), (M x) (E i) < ENNReal.ofReal (3 / 4)
```

### `DPTheory.HeavyTailedMeanDP.pure_range_barrier` (`theorem`, L261)

```lean
theorem DPTheory.HeavyTailedMeanDP.pure_range_barrier :
∀ {n : ℕ} {M : (Fin n → ℝ) → MeasureTheory.Measure ℝ} {ε α : ℝ},
  DPTheory.ProbApproxDP M DPTheory.HammingAdj ε 0 →
    0 < α → ∃ μ, ∀ (x : Fin n → ℝ), (M x) (Set.Icc (μ - α) (μ + α)) < ENNReal.ofReal (3 / 4)
```

### `DPTheory.HeavyTailedMeanDP.pure_scale_barrier` (`theorem`, L274)

```lean
theorem DPTheory.HeavyTailedMeanDP.pure_scale_barrier :
∀ {n : ℕ} {M : (Fin n → ℝ) → MeasureTheory.Measure ℝ} {ε : ℝ},
  DPTheory.ProbApproxDP M DPTheory.HammingAdj ε 0 →
    ∃ σ, 0 < σ ∧ ∀ (x : Fin n → ℝ), (M x) (Set.Icc (2 * σ - σ) (2 * σ + σ)) < ENNReal.ofReal (3 / 4)
```

### `DPTheory.HeavyTailedMeanDP.clipping_bias` (`theorem`, L347)

```lean
theorem DPTheory.HeavyTailedMeanDP.clipping_bias :
∀ {d : ℕ} {B : ℝ} (P : MeasureTheory.Measure (DPTheory.HeavyTailedMeanDP.V d))
  [MeasureTheory.IsProbabilityMeasure P],
  0 < B →
    ∀ {k : ℝ},
      1 ≤ k →
        MeasureTheory.Integrable id P →
          MeasureTheory.Integrable (fun x => ‖x‖ ^ k) P →
            ‖∫ (x : DPTheory.HeavyTailedMeanDP.V d), x ∂P -
                  ∫ (x : DPTheory.HeavyTailedMeanDP.V d), DPTheory.HeavyTailedMeanDP.clip B x ∂P‖ ≤
              (∫ (x : DPTheory.HeavyTailedMeanDP.V d), ‖x‖ ^ k ∂P) / B ^ (k - 1)
```

### `DPTheory.HeavyTailedMeanDP.replace_sum` (`theorem`, L415)

```lean
theorem DPTheory.HeavyTailedMeanDP.replace_sum :
∀ {n : ℕ} {H : Type} [inst : NormedAddCommGroup H] [inst_1 : DecidableEq H] {D D' : Fin n → H},
  DPTheory.HammingAdj D D' →
    ∀ (f : H → H) {r : ℝ},
      0 ≤ r → (∀ (a b : H), ‖f a - f b‖ ≤ r) → ‖∑ i, f (D i) - ∑ i, f (D' i)‖ ≤ r
```

### `DPTheory.HeavyTailedMeanDP.certified_stability` (`theorem`, L429)

```lean
theorem DPTheory.HeavyTailedMeanDP.certified_stability :
∀ {n : ℕ} {H : Type} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H] {B : ℝ}
  [inst_2 : DecidableEq H] {D D' : Fin n → H},
  DPTheory.HammingAdj D D' →
    0 < B →
      64 ≤ n →
        ∀ {x y : H},
          n ≤ 2 * (DPTheory.HeavyTailedMeanDP.inliers B D x).card →
            ‖DPTheory.HeavyTailedMeanDP.score B D x‖ ≤ B / 200 →
              ‖DPTheory.HeavyTailedMeanDP.score B D' y‖ ≤ B / 200 → ‖y - x‖ ≤ 8.02 * B / ↑n
```

### `DPTheory.HeavyTailedMeanDP.block_adj` (`theorem`, L485)

```lean
theorem DPTheory.HeavyTailedMeanDP.block_adj :
∀ {b m : ℕ} {X : Type} [inst : DecidableEq X] {D D' : Fin (b * m) → X},
  DPTheory.HammingAdj D D' →
    DPTheory.HammingAdj (DPTheory.HeavyTailedMeanDP.block D) (DPTheory.HeavyTailedMeanDP.block D')
```

### `DPTheory.HeavyTailedMeanDP.chooseBlock_private` (`theorem`, L497)

```lean
theorem DPTheory.HeavyTailedMeanDP.chooseBlock_private :
∀ {b m : ℕ} {X Y : Type} [inst : MeasurableSpace Y] [inst_1 : DecidableEq X] (q : (Fin m → X) → Y),
  0 < b →
    DPTheory.ProbApproxDP (DPTheory.HeavyTailedMeanDP.chooseBlock q) DPTheory.HammingAdj 0 (↑b)⁻¹
```

### `DPTheory.HeavyTailedMeanDP.block_moment` (`theorem`, L548)

```lean
theorem DPTheory.HeavyTailedMeanDP.block_moment :
∀ {d b m : ℕ} {P : MeasureTheory.Measure (DPTheory.HeavyTailedMeanDP.V d)}
  [MeasureTheory.IsProbabilityMeasure P] (j : Fin b) (f : DPTheory.HeavyTailedMeanDP.V d → ℝ),
  MeasureTheory.MemLp f 2 P →
    ∫ (x : DPTheory.HeavyTailedMeanDP.V d), f x ∂P = 0 →
      have S := fun D => ∑ i, f (DPTheory.HeavyTailedMeanDP.block D j i);
      MeasureTheory.Integrable (fun D => S D ^ 2) (DPTheory.HeavyTailedMeanDP.samples P (b * m)) ∧
        ∫ (D : Fin (b * m) → DPTheory.HeavyTailedMeanDP.V d),
            S D ^ 2 ∂DPTheory.HeavyTailedMeanDP.samples P (b * m) =
          ↑m * ∫ (x : DPTheory.HeavyTailedMeanDP.V d), f x ^ 2 ∂P
```

### `DPTheory.HeavyTailedMeanDP.block_mahal_tail` (`theorem`, L586)

```lean
theorem DPTheory.HeavyTailedMeanDP.block_mahal_tail :
∀ {d b m : ℕ} {P : MeasureTheory.Measure (DPTheory.HeavyTailedMeanDP.V d)}
  [MeasureTheory.IsProbabilityMeasure P] {μ : DPTheory.HeavyTailedMeanDP.V d}
  {W : DPTheory.HeavyTailedMeanDP.V d ≃ₗ[ℝ] DPTheory.HeavyTailedMeanDP.V d} {k C α : ℝ},
  DPTheory.HeavyTailedMeanDP.hypercontractive P μ W k C →
    0 < m →
      0 < α →
        ∀ (j : Fin b),
          (DPTheory.HeavyTailedMeanDP.samples P (b * m)).real
              {D |
                α ≤
                  DPTheory.HeavyTailedMeanDP.mahal W
                    (DPTheory.HeavyTailedMeanDP.avg (DPTheory.HeavyTailedMeanDP.block D j)) μ} ≤
            ↑d / (↑m * α ^ 2)
```

### `DPTheory.HeavyTailedMeanDP.block_estimation` (`theorem`, L638)

```lean
theorem DPTheory.HeavyTailedMeanDP.block_estimation :
∀ {d b m : ℕ} {P : MeasureTheory.Measure (DPTheory.HeavyTailedMeanDP.V d)}
  {μ : DPTheory.HeavyTailedMeanDP.V d}
  {W : DPTheory.HeavyTailedMeanDP.V d ≃ₗ[ℝ] DPTheory.HeavyTailedMeanDP.V d} {k C α : ℝ},
  DPTheory.HeavyTailedMeanDP.hypercontractive P μ W k C →
    0 < b →
      0 < m →
        0 < α →
          DPTheory.ProbApproxDP
              (DPTheory.HeavyTailedMeanDP.chooseBlock DPTheory.HeavyTailedMeanDP.avg)
              DPTheory.HammingAdj 0 (↑b)⁻¹ ∧
            (↑b)⁻¹ *
                ∑ j,
                  (DPTheory.HeavyTailedMeanDP.samples P (b * m)).real
                    {D |
                      α ≤
                        DPTheory.HeavyTailedMeanDP.mahal W
                          (DPTheory.HeavyTailedMeanDP.avg (DPTheory.HeavyTailedMeanDP.block D j))
                          μ} ≤
              ↑d / (↑m * α ^ 2)
```

### `DPTheory.HeavyTailedMeanDP.rare_close` (`theorem`, L737)

```lean
theorem DPTheory.HeavyTailedMeanDP.rare_close :
∀ {p q δ ε : ℝ},
  0 ≤ ε →
    0 ≤ p ∧ p ≤ 1 →
      0 ≤ q ∧ q ≤ 1 →
        p ≤ δ →
          q ≤ δ →
            ∀ (ν ξ : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure ν]
              [MeasureTheory.IsProbabilityMeasure ξ],
              DPTheory.EpsDeltaClose (DPTheory.HeavyTailedMeanDP.testRelease p ν)
                (DPTheory.HeavyTailedMeanDP.testRelease q ξ) ε δ
```

### `DPTheory.HeavyTailedMeanDP.huberPTR_small_private` (`theorem`, L763)

```lean
theorem DPTheory.HeavyTailedMeanDP.huberPTR_small_private :
∀ {n : ℕ} {ε δ : ℝ} (B : ℝ),
  0 < ε →
    0 < δ →
      δ ≤ 1 →
        n ≤ 68 →
          DPTheory.ProbApproxDP (DPTheory.HeavyTailedMeanDP.huberPTR B ε δ) DPTheory.HammingAdj ε δ
```

### `DPTheory.HeavyTailedMeanDP.certified_gaussian` (`theorem`, L770)

```lean
theorem DPTheory.HeavyTailedMeanDP.certified_gaussian :
∀ {n : ℕ} {B ρ : ℝ},
  0 < B →
    64 ≤ n →
      0 < ρ →
        ∀ {v : NNReal},
          v ≠ 0 →
            (8.02 * B / ↑n) ^ 2 / (2 * ρ) ≤ ↑v →
              DPTheory.ProbZCDP
                (DPTheory.gaussianMech (fun D => DPTheory.HeavyTailedMeanDP.huberGD D B) v)
                (fun D E =>
                  DPTheory.HammingAdj D E ∧
                    0 <
                        DPTheory.HeavyTailedMeanDP.margin D B
                          (DPTheory.HeavyTailedMeanDP.huberGD D B) ∧
                      0 <
                        DPTheory.HeavyTailedMeanDP.margin E B
                          (DPTheory.HeavyTailedMeanDP.huberGD E B))
                ρ
```

### `DPTheory.HeavyTailedMeanDP.step_gaussian` (`theorem`, L791)

```lean
theorem DPTheory.HeavyTailedMeanDP.step_gaussian :
∀ {n : ℕ} {B ρ : ℝ} (c : ℝ),
  0 < B →
    0 < n →
      0 < ρ →
        ∀ {v : NNReal},
          v ≠ 0 →
            (B / ↑n) ^ 2 / (2 * ρ) ≤ ↑v →
              DPTheory.ProbZCDP (DPTheory.gaussianMech (DPTheory.HeavyTailedMeanDP.step B c) v)
                DPTheory.HammingAdj ρ
```

### `DPTheory.HeavyTailedMeanDP.no_zcdp_support_gap` (`theorem`, L804)

```lean
theorem DPTheory.HeavyTailedMeanDP.no_zcdp_support_gap :
∀ {X Y : Type} [inst : MeasurableSpace Y] {M : X → MeasureTheory.Measure Y} {R : X → X → Prop}
  {x y : X}, R x y → ∀ {s : Set Y}, (M x) s ≠ 0 → (M y) s = 0 → ∀ (ρ : ℝ), ¬DPTheory.ProbZCDP M R ρ
```

### `DPTheory.HeavyTailedMeanDP.scatter_higher` (`theorem`, L929)

```lean
theorem DPTheory.HeavyTailedMeanDP.scatter_higher :
∀ {n : ℕ} (M : (Fin n → Fin 1 → ℝ) → MeasureTheory.Measure ℝ),
  (∀ (D : Fin n → Fin 1 → ℝ), MeasureTheory.IsProbabilityMeasure (M D)) →
    ∀ {C k L : ℝ},
      2 ≤ C →
        2 < k →
          1 ≤ L →
            ↑n ≤ (C / 2) ^ (2 * k / (k - 2)) / 10 →
              have p := DPTheory.HeavyTailedMeanDP.hardMass C k;
              0 < p ∧
                p ≤ 1 ∧
                  ∃ a,
                    0 < a ∧
                      DPTheory.HeavyTailedMeanDP.normalizedMoment p a 2 = 1 ∧
                        DPTheory.HeavyTailedMeanDP.normalizedMoment p a k = (C / 2) ^ k ∧
                          9 / 20 ≤ DPTheory.HeavyTailedMeanDP.scatterFailure M p a L
```

## 3. Compiled Non-Vacuity Witnesses (5)

### `DPTheory.HeavyTailedMeanDP.scatter_witness` (`theorem`, L851)

```lean
theorem DPTheory.HeavyTailedMeanDP.scatter_witness :
∀ (M : (Fin 100 → Fin 2 → ℝ) → MeasureTheory.Measure ℝ),
  (∀ (D : Fin 100 → Fin 2 → ℝ), MeasureTheory.IsProbabilityMeasure (M D)) →
    9 / 20 ≤ DPTheory.HeavyTailedMeanDP.scatterFailure M (1 / 1000) 1 3 ∨
      9 / 20 ≤ DPTheory.HeavyTailedMeanDP.scatterFailure M (1 / 1000) 6 3
```

### `DPTheory.HeavyTailedMeanDP.block_witness` (`theorem`, L858)

```lean
theorem DPTheory.HeavyTailedMeanDP.block_witness :
DPTheory.ProbApproxDP (DPTheory.HeavyTailedMeanDP.chooseBlock DPTheory.HeavyTailedMeanDP.avg)
    DPTheory.HammingAdj 0 (1 / 16) ∧
  ¬DPTheory.ProbApproxDP (DPTheory.HeavyTailedMeanDP.chooseBlock DPTheory.HeavyTailedMeanDP.avg)
      DPTheory.HammingAdj 0 0
```

### `DPTheory.HeavyTailedMeanDP.step_witness` (`theorem`, L876)

```lean
theorem DPTheory.HeavyTailedMeanDP.step_witness :
DPTheory.ProbZCDP (DPTheory.gaussianMech (DPTheory.HeavyTailedMeanDP.step 8 3) 1)
  DPTheory.HammingAdj (1 / 128)
```

### `DPTheory.HeavyTailedMeanDP.ptr_witness` (`theorem`, L880)

```lean
theorem DPTheory.HeavyTailedMeanDP.ptr_witness :
DPTheory.ProbApproxDP (DPTheory.HeavyTailedMeanDP.huberPTR 64 1 (1 / 10)) DPTheory.HammingAdj 1
    (1 / 10) ∧
  0 <
    DPTheory.HeavyTailedMeanDP.pass 1 (1 / 10)
      (DPTheory.HeavyTailedMeanDP.margin 0 64 (DPTheory.HeavyTailedMeanDP.huberGD 0 64))
```

### `DPTheory.HeavyTailedMeanDP.affine_witness` (`theorem`, L894)

```lean
theorem DPTheory.HeavyTailedMeanDP.affine_witness :
∀ (D : Fin 3 → ℝ),
  (DPTheory.HeavyTailedMeanDP.avg fun i => -D i + 7) = -DPTheory.HeavyTailedMeanDP.avg D + 7
```

## 4. Negative-Control / Anti-Gaming Theorems (3)

### `DPTheory.HeavyTailedMeanDP.zero_rejected` (`theorem`, L831)

```lean
theorem DPTheory.HeavyTailedMeanDP.zero_rejected :
∀ (ε δ : ℝ), ¬DPTheory.ProbApproxDP (fun x => 0) DPTheory.HammingAdj ε δ
```

### `DPTheory.HeavyTailedMeanDP.deterministic_rejected` (`theorem`, L836)

```lean
theorem DPTheory.HeavyTailedMeanDP.deterministic_rejected :
∀ {n : ℕ},
  0 < n →
    ∀ (ε : ℝ) {δ : ℝ},
      δ < 1 →
        ¬DPTheory.ProbApproxDP
            (fun D => MeasureTheory.Measure.dirac (DPTheory.HeavyTailedMeanDP.avg D))
            DPTheory.HammingAdj ε δ
```

### `DPTheory.HeavyTailedMeanDP.pure_rejected` (`theorem`, L844)

```lean
theorem DPTheory.HeavyTailedMeanDP.pure_rejected :
∀ (M : (Fin 64 → ℝ) → MeasureTheory.Measure ℝ),
  (∀ (μ : ℝ), ENNReal.ofReal (3 / 4) ≤ (M fun x => μ) (Set.Icc (μ - 1) (μ + 1))) →
    ¬DPTheory.ProbApproxDP M DPTheory.HammingAdj 1 0
```

## 5. Index of Remaining Public Declarations (33)

| Line | Kind | Declaration |
|---:|---|---|
| L64 | `theorem` | `DPTheory.HeavyTailedMeanDP.mahal_affine` |
| L96 | `def` | `DPTheory.HeavyTailedMeanDP.proj` |
| L98 | `theorem` | `DPTheory.HeavyTailedMeanDP.mass_probability` |
| L110 | `theorem` | `DPTheory.HeavyTailedMeanDP.spike_centered` |
| L114 | `theorem` | `DPTheory.HeavyTailedMeanDP.spike_covariance` |
| L123 | `theorem` | `DPTheory.HeavyTailedMeanDP.spike_posDef` |
| L136 | `theorem` | `DPTheory.HeavyTailedMeanDP.iid_probability` |
| L196 | `theorem` | `DPTheory.HeavyTailedMeanDP.scatter_k2` |
| L210 | `def` | `DPTheory.HeavyTailedMeanDP.pairSpike` |
| L212 | `theorem` | `DPTheory.HeavyTailedMeanDP.collapse_bound` |
| L220 | `theorem` | `DPTheory.HeavyTailedMeanDP.score_edge` |
| L293 | `theorem` | `DPTheory.HeavyTailedMeanDP.clip_norm` |
| L301 | `theorem` | `DPTheory.HeavyTailedMeanDP.clipping_residual` |
| L320 | `theorem` | `DPTheory.HeavyTailedMeanDP.clip_support` |
| L333 | `theorem` | `DPTheory.HeavyTailedMeanDP.clip_firm` |
| L342 | `theorem` | `DPTheory.HeavyTailedMeanDP.clip_lipschitz` |
| L363 | `theorem` | `DPTheory.HeavyTailedMeanDP.clip_inlier` |
| L397 | `theorem` | `DPTheory.HeavyTailedMeanDP.score_growth` |
| L453 | `theorem` | `DPTheory.HeavyTailedMeanDP.root_error` |
| L480 | `theorem` | `DPTheory.HeavyTailedMeanDP.chooseBlock_apply` |
| L528 | `theorem` | `DPTheory.HeavyTailedMeanDP.avg_affine` |
| L532 | `theorem` | `DPTheory.HeavyTailedMeanDP.block_affine` |
| L544 | `theorem` | `DPTheory.HeavyTailedMeanDP.instIsProbabilityMeasureForallFinVSamples` |
| L660 | `theorem` | `DPTheory.HeavyTailedMeanDP.pin_inliers` |
| L676 | `theorem` | `DPTheory.HeavyTailedMeanDP.margin_small` |
| L700 | `theorem` | `DPTheory.HeavyTailedMeanDP.pass_bounds` |
| L713 | `theorem` | `DPTheory.HeavyTailedMeanDP.pass_rare` |
| L732 | `theorem` | `DPTheory.HeavyTailedMeanDP.release_prob` |
| L812 | `theorem` | `DPTheory.HeavyTailedMeanDP.affine_score` |
| L820 | `theorem` | `DPTheory.HeavyTailedMeanDP.huberGD_constant` |
| L904 | `theorem` | `DPTheory.HeavyTailedMeanDP.normalized_eq` |
| L916 | `theorem` | `DPTheory.HeavyTailedMeanDP.hardMass_identity` |
| L924 | `theorem` | `DPTheory.HeavyTailedMeanDP.background_edge` |
