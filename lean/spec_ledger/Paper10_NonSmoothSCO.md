# Kernel SpecAudit Ledger: `Paper10_NonSmoothSCO.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/Paper10_NonSmoothSCO.lean` |
| Module | `DPTheory.Papers.Paper10_NonSmoothSCO` |
| SHA-256 | `0a44261df8d32155e4da1c0b5ec282749185bc269a00a03f557c740d20a5dab8` |
| Line Count | 6,997 |
| Total Local Kernel Declarations | 593 |
| User-Visible Declarations | 188 (180 public, 8 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 1 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 26 / 26 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 9 |
| Negative-Control / Anti-Gaming Theorems | 6 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (33)

### `DPTheory.Paper10.bernoulliBool` (`def`, L1611)

```lean
def DPTheory.Paper10.bernoulliBool :
ℝ → MeasureTheory.Measure Bool
:=
fun q =>
  ENNReal.ofReal (1 - q) • MeasureTheory.Measure.dirac false +
    ENNReal.ofReal q • MeasureTheory.Measure.dirac true
```

### `DPTheory.Paper10.poissonSubsampledGaussianStep` (`def`, L1622)

```lean
def DPTheory.Paper10.poissonSubsampledGaussianStep :
(n : ℕ) → ℝ → NNReal → (Fin n → Bool) → MeasureTheory.Measure ℝ
:=
fun n q v S =>
  (MeasureTheory.Measure.pi fun x => DPTheory.Paper10.bernoulliBool q).bind fun mask =>
    ProbabilityTheory.gaussianReal (∑ i, if (mask i && S i) = true then 1 else 0) v
```

### `DPTheory.Paper10.poissonSubsampledGaussianMech` (`def`, L1630)

```lean
def DPTheory.Paper10.poissonSubsampledGaussianMech :
(n T : ℕ) → ℝ → ℝ → (Fin n → Bool) → MeasureTheory.Measure (Fin T → ℝ)
:=
fun n T q σ S =>
  MeasureTheory.Measure.pi fun x =>
    DPTheory.Paper10.poissonSubsampledGaussianStep n q (Nonneg.mk (σ ^ 2) ⋯) S
```

### `DPTheory.Paper10.IsSubgradientOn` (`def`, L1722)

```lean
def DPTheory.Paper10.IsSubgradientOn :
{E : Type u_1} →
  [inst : NormedAddCommGroup E] → [InnerProductSpace ℝ E] → (E → ℝ) → Set E → E → E → Prop
:=
fun {E} [NormedAddCommGroup E] [InnerProductSpace ℝ E] f W x g =>
  ∀ y ∈ W, f y ≥ f x + inner ℝ g (y - x)
```

### `DPTheory.Paper10.IsSubgradient` (`def`, L1726)

```lean
def DPTheory.Paper10.IsSubgradient :
{E : Type u_1} → [inst : NormedAddCommGroup E] → [InnerProductSpace ℝ E] → (E → ℝ) → E → E → Prop
:=
fun {E} [NormedAddCommGroup E] [InnerProductSpace ℝ E] f x g =>
  ∀ (y : E), f y ≥ f x + inner ℝ g (y - x)
```

### `DPTheory.Paper10.IsLipschitzOn` (`def`, L1730)

```lean
def DPTheory.Paper10.IsLipschitzOn :
{E : Type u_1} → [NormedAddCommGroup E] → (E → ℝ) → Set E → ℝ → Prop
:=
fun {E} [NormedAddCommGroup E] f W L => ∀ x ∈ W, ∀ y ∈ W, |f x - f y| ≤ L * ‖x - y‖
```

### `DPTheory.Paper10.IsStronglyConvexOn` (`def`, L1734)

```lean
def DPTheory.Paper10.IsStronglyConvexOn :
{E : Type u_1} →
  [inst : NormedAddCommGroup E] → [InnerProductSpace ℝ E] → (E → ℝ) → Set E → ℝ → Prop
:=
fun {E} [NormedAddCommGroup E] [InnerProductSpace ℝ E] f W μ =>
  Convex ℝ W ∧
    ∀ x ∈ W,
      ∀ y ∈ W,
        ∀ (a b : ℝ),
          0 ≤ a →
            0 ≤ b → a + b = 1 → f (a • x + b • y) ≤ a * f x + b * f y - μ / 2 * a * b * ‖x - y‖ ^ 2
```

### `DPTheory.Paper10.IsProxStep` (`def`, L1834)

```lean
def DPTheory.Paper10.IsProxStep :
{E : Type u_1} →
  [inst : NormedAddCommGroup E] → [InnerProductSpace ℝ E] → (E → ℝ) → ℝ → E → E → Prop
:=
fun {E} [NormedAddCommGroup E] [InnerProductSpace ℝ E] f η x y =>
  DPTheory.Paper10.IsSubgradient f y ((1 / η) • (x - y))
```

### `DPTheory.Paper10.projIcc` (`def`, L1987)

```lean
def DPTheory.Paper10.projIcc :
ℝ → ℝ → ℝ → ℝ
:=
fun a b x => max a (min b x)
```

### `DPTheory.Paper10.sgd1dIter` (`def`, L2152)

```lean
def DPTheory.Paper10.sgd1dIter :
{Z : Type u_1} → ℝ → ℝ → ℝ → (Z → ℝ → ℝ) → ℝ → {m : ℕ} → (Fin m → Z) → ℕ → ℝ
:=
fun {Z} a b η g x₀ {m} S x => Nat.brecOn x (DPTheory.Paper10.sgd1dIter._f a b η g x₀ S)
```

### `DPTheory.Paper10.sgd1dAvg` (`def`, L2162)

```lean
def DPTheory.Paper10.sgd1dAvg :
{Z : Type u_1} → ℝ → ℝ → ℝ → (Z → ℝ → ℝ) → ℝ → {m : ℕ} → (Fin m → Z) → ℝ
:=
fun {Z} a b η g x₀ {m} S =>
  if m = 0 then x₀ else 1 / ↑m * ∑ t, DPTheory.Paper10.sgd1dIter a b η g x₀ S (↑t + 1)
```

### `DPTheory.Paper10.sgd1dPreAvg` (`def`, L2170)

```lean
def DPTheory.Paper10.sgd1dPreAvg :
{Z : Type u_1} → ℝ → ℝ → ℝ → (Z → ℝ → ℝ) → ℝ → {m : ℕ} → (Fin m → Z) → ℝ
:=
fun {Z} a b η g x₀ {m} S =>
  if m = 0 then x₀ else 1 / ↑m * ∑ t, DPTheory.Paper10.sgd1dIter a b η g x₀ S ↑t
```

### `DPTheory.Paper10.projGaussianKernel` (`def`, L2722)

```lean
def DPTheory.Paper10.projGaussianKernel :
ℝ →
  ℝ →
    NNReal →
      {γ : Type u_1} →
        [inst : MeasurableSpace γ] → (q : γ → ℝ) → Measurable q → ProbabilityTheory.Kernel γ ℝ
:=
fun a b v {γ} [MeasurableSpace γ] q hq =>
  {
    toFun := fun h =>
      MeasureTheory.Measure.map (DPTheory.Paper10.projIcc a b)
        (ProbabilityTheory.gaussianReal (q h) v),
    measurable' := ⋯ }
```

### `DPTheory.Paper10.dyadicSliceIdx` (`def`, L2801)

```lean
def DPTheory.Paper10.dyadicSliceIdx :
{n k : ℕ} → 1 ≤ n → (j : Fin k) → Fin (n / 2 ^ (↑j + 1)) → Fin n
:=
fun {n k} hn j t => ⟨∑ i ∈ Finset.range ↑j, n / 2 ^ (i + 1) + ↑t, ⋯⟩
```

### `DPTheory.Paper10.prevIterate` (`def`, L2833)

```lean
def DPTheory.Paper10.prevIterate :
ℝ → ℝ → ℝ → (j : ℕ) → (Fin j → ℝ) → ℝ
:=
fun a b x₀ x x_1 =>
  match x, x_1 with
  | 0, x => DPTheory.Paper10.projIcc a b x₀
  | j'.succ, h => DPTheory.Paper10.projIcc a b (h ⟨j', ⋯⟩)
```

### `DPTheory.Paper10.phasedSGD1dPhaseKernel` (`def`, L2849)

```lean
def DPTheory.Paper10.phasedSGD1dPhaseKernel :
{Z : Type u_1} →
  ℝ →
    ℝ →
      ℝ →
        ℝ →
          ℝ →
            ℝ →
              ℝ →
                (g : Z → ℝ → ℝ) →
                  (∀ (z : Z), Measurable (g z)) →
                    (j m : ℕ) → (Fin m → Z) → ProbabilityTheory.Kernel (Fin j → ℝ) ℝ
:=
fun {Z} a b η L ε δ x₀ g hg j m S =>
  let η_j := 4 ^ (-↑j) * η;
  let σ_j := 4 * η_j * L * √(Real.log (2 / δ)) / ε;
  have v_j := Nonneg.mk (σ_j ^ 2) ⋯;
  DPTheory.Paper10.projGaussianKernel a b v_j
    (fun h => DPTheory.Paper10.sgd1dPreAvg a b η_j g (DPTheory.Paper10.prevIterate a b x₀ j h) S) ⋯
```

### `DPTheory.Paper10.phasedSGD1dTranscript` (`def`, L2871)

```lean
def DPTheory.Paper10.phasedSGD1dTranscript :
{Z : Type u_1} →
  {n : ℕ} →
    1 ≤ n →
      (k : ℕ) →
        ℝ →
          ℝ →
            ℝ →
              ℝ →
                ℝ →
                  ℝ →
                    ℝ →
                      (g : Z → ℝ → ℝ) →
                        (∀ (z : Z), Measurable (g z)) →
                          (Fin n → Z) → MeasureTheory.Measure (Fin k → ℝ)
:=
fun {Z} {n} hn k a b η L ε δ x₀ g hg S =>
  have κ := fun j D =>
    if hj : j < k then
      DPTheory.Paper10.phasedSGD1dPhaseKernel a b η L ε δ x₀ g hg j (n / 2 ^ (j + 1)) fun t =>
        D (DPTheory.Paper10.dyadicSliceIdx hn ⟨j, hj⟩ t)
    else
      ProbabilityTheory.Kernel.const (Fin j → ℝ)
        (MeasureTheory.Measure.dirac (DPTheory.Paper10.projIcc a b x₀));
  DPTheory.adaptivePi κ k S
```

### `DPTheory.Paper10.Vec2` (`abbrev`, L3444)

```lean
abbrev DPTheory.Paper10.Vec2 :
Type
:=
EuclideanSpace ℝ (Fin 2)
```

### `DPTheory.Paper10.mkVec2` (`def`, L3447)

```lean
def DPTheory.Paper10.mkVec2 :
ℝ → ℝ → DPTheory.Paper10.Vec2
:=
fun x y => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]
```

### `DPTheory.Paper10.e1` (`def`, L3457)

```lean
def DPTheory.Paper10.e1 :
DPTheory.Paper10.Vec2
:=
DPTheory.Paper10.mkVec2 1 0
```

### `DPTheory.Paper10.projBall2` (`def`, L3482)

```lean
def DPTheory.Paper10.projBall2 :
ℝ → DPTheory.Paper10.Vec2 → DPTheory.Paper10.Vec2
:=
fun r w => if ‖w‖ ≤ r then w else (r / ‖w‖) • w
```

### `DPTheory.Paper10.linLossNeg` (`def`, L3489)

```lean
def DPTheory.Paper10.linLossNeg :
ℝ → DPTheory.Paper10.Vec2 → ℝ
:=
fun L w => -L * w.ofLp 0
```

### `DPTheory.Paper10.linLossPos` (`def`, L3492)

```lean
def DPTheory.Paper10.linLossPos :
ℝ → DPTheory.Paper10.Vec2 → ℝ
:=
fun L w => L * w.ofLp 0
```

### `DPTheory.Paper10.hingeLoss` (`def`, L3495)

```lean
def DPTheory.Paper10.hingeLoss :
ℝ → DPTheory.Paper10.Vec2 → DPTheory.Paper10.Vec2 → ℝ
:=
fun L u w => L * |inner ℝ u w|
```

### `DPTheory.Paper10.orthDir` (`def`, L3597)

```lean
def DPTheory.Paper10.orthDir :
DPTheory.Paper10.Vec2 → DPTheory.Paper10.Vec2
:=
fun v =>
  if 0 ≤ v.ofLp 1 then DPTheory.Paper10.mkVec2 (-v.ofLp 1 / ‖v‖) (v.ofLp 0 / ‖v‖)
  else DPTheory.Paper10.mkVec2 (v.ofLp 1 / ‖v‖) (-v.ofLp 0 / ‖v‖)
```

### `DPTheory.Paper10.hingeDir` (`def`, L3619)

```lean
def DPTheory.Paper10.hingeDir :
ℝ → DPTheory.Paper10.Vec2 → DPTheory.Paper10.Vec2
:=
fun τ v => (1 / √(1 + τ ^ 2)) • (DPTheory.Paper10.orthDir v + (τ / ‖v‖) • v)
```

### `DPTheory.Paper10.zigzagPair` (`def`, L3643)

```lean
def DPTheory.Paper10.zigzagPair :
ℝ → ℝ → ℝ → ℕ → DPTheory.Paper10.Vec2 × DPTheory.Paper10.Vec2
:=
fun L η τ x => Nat.brecOn x (DPTheory.Paper10.zigzagPair._f L η τ)
```

### `DPTheory.Paper10.zigzagDiff` (`def`, L3655)

```lean
def DPTheory.Paper10.zigzagDiff :
ℝ → ℝ → ℝ → ℕ → DPTheory.Paper10.Vec2
:=
fun L η τ t => (DPTheory.Paper10.zigzagPair L η τ t).1 - (DPTheory.Paper10.zigzagPair L η τ t).2
```

### `DPTheory.Paper10.zigzagDir` (`def`, L3659)

```lean
def DPTheory.Paper10.zigzagDir :
ℝ → ℝ → ℝ → ℕ → DPTheory.Paper10.Vec2
:=
fun L η τ t => DPTheory.Paper10.hingeDir τ (DPTheory.Paper10.zigzagDiff L η τ t)
```

### `DPTheory.Paper10.sgd2dIter` (`def`, L4423)

```lean
def DPTheory.Paper10.sgd2dIter :
{Z : Type u_1} →
  ℝ →
    ℝ →
      (Z → DPTheory.Paper10.Vec2 → DPTheory.Paper10.Vec2) →
        DPTheory.Paper10.Vec2 → {T : ℕ} → (Fin T → Z) → ℕ → DPTheory.Paper10.Vec2
:=
fun {Z} r η g x₀ {T} S x => Nat.brecOn x (DPTheory.Paper10.sgd2dIter._f r η g x₀ S)
```

### `DPTheory.Paper10.sgd2dAvg` (`def`, L4433)

```lean
def DPTheory.Paper10.sgd2dAvg :
{Z : Type u_1} →
  ℝ →
    ℝ →
      (Z → DPTheory.Paper10.Vec2 → DPTheory.Paper10.Vec2) →
        DPTheory.Paper10.Vec2 → {T : ℕ} → (Fin T → Z) → DPTheory.Paper10.Vec2
:=
fun {Z} r η g x₀ {T} S =>
  if T = 0 then x₀ else (1 / ↑T) • ∑ t, DPTheory.Paper10.sgd2dIter r η g x₀ S (↑t + 1)
```

### `DPTheory.Paper10.huberReg` (`def`, L6012)

```lean
def DPTheory.Paper10.huberReg :
{E : Type u_1} → [NormedAddCommGroup E] → ℝ → ℝ → E → E → ℝ
:=
fun {E} [NormedAddCommGroup E] lam R₁ x₀ w =>
  if ‖w - x₀‖ ≤ R₁ then lam / 2 * ‖w - x₀‖ ^ 2 else lam * R₁ * ‖w - x₀‖ - lam / 2 * R₁ ^ 2
```

### `DPTheory.Paper10.restartRadius` (`def`, L6119)

```lean
def DPTheory.Paper10.restartRadius :
ℝ → ℝ → ℝ → ℝ → ℕ → ℝ
:=
fun L lam κ R₁ x => Nat.brecOn x (DPTheory.Paper10.restartRadius._f L lam κ R₁)
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (20)

### `DPTheory.Paper10.rdp_to_approxDP` (`theorem`, L350)

```lean
theorem DPTheory.Paper10.rdp_to_approxDP :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {M : α → MeasureTheory.Measure β}
  [∀ (x : α), MeasureTheory.IsProbabilityMeasure (M x)] {Adj : α → α → Prop} {r γ δ : ℝ},
  0 ≤ γ →
    0 < δ → DPTheory.RDP M Adj r γ → DPTheory.ApproxDP M Adj (γ + Real.log (1 / δ) / (r - 1)) δ
```

### `DPTheory.Paper10.zcdp_to_approxDP` (`theorem`, L358)

```lean
theorem DPTheory.Paper10.zcdp_to_approxDP :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {M : α → MeasureTheory.Measure β}
  [∀ (x : α), MeasureTheory.IsProbabilityMeasure (M x)] {Adj : α → α → Prop} {ρ δ : ℝ},
  0 < ρ →
    0 < δ →
      δ < 1 → DPTheory.ZCDP M Adj ρ → DPTheory.ApproxDP M Adj (ρ + 2 * √(ρ * Real.log (1 / δ))) δ
```

### `DPTheory.Paper10.gaussianMech_approxDP` (`theorem`, L394)

```lean
theorem DPTheory.Paper10.gaussianMech_approxDP :
∀ {α : Type u_1} {Adj : α → α → Prop} {q : α → ℝ} {Δ ε δ : ℝ},
  0 < Δ →
    0 < ε →
      ε ≤ 1 →
        0 < δ →
          δ < 1 / 2 →
            (∀ (x y : α), Adj x y → |q x - q y| ≤ Δ) →
              ∀ {v : NNReal},
                v ≠ 0 →
                  (2 * Δ * √(Real.log (2 / δ)) / ε) ^ 2 ≤ ↑v →
                    DPTheory.ApproxDP (DPTheory.gaussianMech q v) Adj ε δ
```

### `DPTheory.Paper10.lemma1_part1_calibration` (`theorem`, L672)

```lean
theorem DPTheory.Paper10.lemma1_part1_calibration :
∀ {T : ℕ},
  1 ≤ T →
    ∀ {q ε δ : ℝ},
      0 < q →
        q ≤ 1 / 2 →
          0 < ε →
            ε ≤ 1 →
              0 < δ →
                δ < 1 / 2 →
                  have δ₀ := δ / (6 * max 1 (↑T * q));
                  have ε₀ :=
                    min 1 (3 * ε / (8 * (Real.exp 1 - 1) * q * √(2 * ↑T * Real.log (2 / δ))));
                  have εtilde := 2 * (Real.exp 1 - 1) * q * ε₀;
                  have δtilde := 3 * q * δ₀;
                  δ₀ < 1 / 12 ∧
                    0 < ε₀ ∧
                      ε₀ ≤ 1 ∧
                        ↑T * δtilde + δ / 2 ≤ δ ∧
                          ↑T * εtilde * ((Real.exp εtilde - 1) / (Real.exp εtilde + 1)) +
                                εtilde * √(2 * ↑T * Real.log (2 / δ)) <
                              ε ∧
                            √(2 * Real.log (1.25 / δ₀)) / (2 * ε₀) ≤
                              max (1 / √2 * √(Real.log (8 * max 1 (↑T * q) / δ)))
                                (5 * q *
                                    √(↑T * Real.log (2 / δ) * Real.log (8 * max 1 (↑T * q) / δ)) /
                                  ε)
```

### `DPTheory.Paper10.lemma1_part2_rdp_calibration` (`theorem`, L860)

```lean
theorem DPTheory.Paper10.lemma1_part2_rdp_calibration :
∀ {T : ℕ},
  1 ≤ T →
    ∀ {q ε δ σ_rel : ℝ},
      0 < q →
        q ≤ 1 / 2 →
          0 < ε →
            ε ≤ 1 →
              0 < δ →
                δ < 1 / 2 →
                  2 ≤ σ_rel →
                    8 * √(Real.log (1 / δ) / (ε * Real.log (1 / q))) ≤ σ_rel →
                      14 * (q * √(↑T * Real.log (1 / δ)) / ε) ≤ σ_rel →
                        have α := ⌈1 + 2 * Real.log (1 / δ) / ε⌉₊;
                        3 ≤ α ∧
                          Real.log (1 / δ) / (↑α - 1) ≤ ε / 2 ∧
                            ↑α ≤ 5 * Real.log (1 / δ) / ε ∧
                              √(48 * ↑α / Real.log (1 / q)) ≤ 2 * σ_rel ∧
                                ↑T * (18 * ↑α * q ^ 2 / σ_rel ^ 2) + Real.log (1 / δ) / (↑α - 1) ≤ ε
```

### `DPTheory.Paper10.subsampling_noise_floor_violates_approxDP_all_T` (`theorem`, L1559)

```lean
theorem DPTheory.Paper10.subsampling_noise_floor_violates_approxDP_all_T :
∀ {q ε δ σ : ℝ} {T : ℕ},
  0 < q →
    q ≤ 1 / 4 →
      0 < ε →
        ε ≤ 1 →
          δ ≤ 48 / 100 →
            0 < σ →
              σ ≤ 1 / (2 * √(2 * Real.log (2 / q))) →
                ⌈1 / q⌉₊ ≤ T →
                  have v := Nonneg.mk (σ ^ 2) ⋯;
                  have P := ProbabilityTheory.gaussianReal 0 v;
                  have Q := ProbabilityTheory.gaussianReal 1 v;
                  have μ := ENNReal.ofReal (1 - q) • P + ENNReal.ofReal q • Q;
                  ¬DPTheory.EpsDeltaClose (MeasureTheory.Measure.pi fun x => μ)
                      (MeasureTheory.Measure.pi fun x => P) ε δ
```

### `DPTheory.Paper10.subsampling_noise_floor_violates_approxDP` (`theorem`, L1596)

```lean
theorem DPTheory.Paper10.subsampling_noise_floor_violates_approxDP :
∀ {q ε δ σ : ℝ},
  0 < q →
    q ≤ 1 / 4 →
      0 < ε →
        ε ≤ 1 →
          δ ≤ 48 / 100 →
            0 < σ →
              σ ≤ 1 / (2 * √(2 * Real.log (2 / q))) →
                have v := Nonneg.mk (σ ^ 2) ⋯;
                have P := ProbabilityTheory.gaussianReal 0 v;
                have Q := ProbabilityTheory.gaussianReal 1 v;
                have μ := ENNReal.ofReal (1 - q) • P + ENNReal.ofReal q • Q;
                have k := ⌈1 / q⌉₊;
                ¬DPTheory.EpsDeltaClose (MeasureTheory.Measure.pi fun x => μ)
                    (MeasureTheory.Measure.pi fun x => P) ε δ
```

### `DPTheory.Paper10.disjoint_slices_parallel_approxDP` (`theorem`, L2481)

```lean
theorem DPTheory.Paper10.disjoint_slices_parallel_approxDP :
∀ {n k : ℕ} {Z : Type u_1} [inst : DecidableEq Z] {m : Fin k → ℕ}
  (idx : (j : Fin k) → Fin (m j) → Fin n),
  (∀ (j : Fin k), Function.Injective (idx j)) →
    (∀ (j₁ j₂ : Fin k), j₁ ≠ j₂ → ∀ (a : Fin (m j₁)) (b : Fin (m j₂)), idx j₁ a ≠ idx j₂ b) →
      ∀ {β : Fin k → Type u_2} [inst_1 : (j : Fin k) → MeasurableSpace (β j)]
        (M : (j : Fin k) → (Fin (m j) → Z) → MeasureTheory.Measure (β j))
        [∀ (j : Fin k) (b : Fin (m j) → Z), MeasureTheory.IsProbabilityMeasure (M j b)] {ε δ : ℝ},
        0 ≤ ε →
          (∀ (j : Fin k), DPTheory.ApproxDP (M j) DPTheory.HammingAdj ε δ) →
            DPTheory.ApproxDP (fun S => MeasureTheory.Measure.pi fun j => M j fun t => S (idx j t))
              DPTheory.HammingAdj ε δ
```

### `DPTheory.Paper10.adaptive_disjoint_blocks_approxDP` (`theorem`, L2574)

```lean
theorem DPTheory.Paper10.adaptive_disjoint_blocks_approxDP :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {Adj : α → α → Prop}
  (κ : (j : ℕ) → α → ProbabilityTheory.Kernel (Fin j → β) β)
  [∀ (j : ℕ) (x : α), ProbabilityTheory.IsMarkovKernel (κ j x)] (k : ℕ) {ε δ : ℝ},
  0 ≤ ε →
    0 ≤ δ →
      (∀ (x y : α),
          Adj x y →
            (∀ j < k, κ j x = κ j y) ∨
              ∃ j₀ < k,
                (∀ (h : Fin j₀ → β), DPTheory.EpsDeltaClose ((κ j₀ x) h) ((κ j₀ y) h) ε δ) ∧
                  ∀ j < k, j ≠ j₀ → κ j x = κ j y) →
        DPTheory.ProbApproxDP (DPTheory.adaptivePi κ k) Adj ε δ
```

### `DPTheory.Paper10.adaptive_disjoint_slices_approxDP` (`theorem`, L2631)

```lean
theorem DPTheory.Paper10.adaptive_disjoint_slices_approxDP :
∀ {n k : ℕ} {Z : Type u_1} {β : Type u_2} [inst : DecidableEq Z] [inst_1 : MeasurableSpace β]
  [inst_2 : Nonempty β] {m : Fin k → ℕ} (idx : (j : Fin k) → Fin (m j) → Fin n),
  (∀ (j : Fin k), Function.Injective (idx j)) →
    (∀ (j₁ j₂ : Fin k), j₁ ≠ j₂ → ∀ (a : Fin (m j₁)) (b : Fin (m j₂)), idx j₁ a ≠ idx j₂ b) →
      ∀ (K : (j : Fin k) → (Fin (m j) → Z) → ProbabilityTheory.Kernel (Fin ↑j → β) β)
        [∀ (j : Fin k) (s : Fin (m j) → Z), ProbabilityTheory.IsMarkovKernel (K j s)] {ε δ : ℝ},
        0 ≤ ε →
          0 ≤ δ →
            (∀ (j : Fin k) (h : Fin ↑j → β),
                DPTheory.ApproxDP (fun s => (K j s) h) DPTheory.HammingAdj ε δ) →
              have κ := fun j S =>
                if hj : j < k then K ⟨j, hj⟩ fun t => S (idx ⟨j, hj⟩ t)
                else
                  ProbabilityTheory.Kernel.const (Fin j → β)
                    (MeasureTheory.Measure.dirac (Classical.arbitrary β));
              DPTheory.ProbApproxDP (DPTheory.adaptivePi κ k) DPTheory.HammingAdj ε δ
```

### `DPTheory.Paper10.phasedSGD1d_adaptive_privacy` (`theorem`, L2896)

```lean
theorem DPTheory.Paper10.phasedSGD1d_adaptive_privacy :
∀ {Z : Type u_1} [inst : DecidableEq Z] {n k : ℕ} (hn : 1 ≤ n) {a b η L ε δ x₀ : ℝ},
  a ≤ b →
    0 < η →
      0 < L →
        0 < ε →
          ε ≤ 1 →
            0 < δ →
              δ < 1 / 2 →
                ∀ (f g : Z → ℝ → ℝ) (hg : ∀ (z : Z), Measurable (g z)),
                  (∀ (z : Z),
                      ∀ x ∈ Set.Icc a b,
                        DPTheory.Paper10.IsSubgradientOn (f z) (Set.Icc a b) x (g z x)) →
                    (∀ (z : Z), ∀ x ∈ Set.Icc a b, |g z x| ≤ L) →
                      DPTheory.ProbApproxDP
                          (DPTheory.Paper10.phasedSGD1dTranscript hn k a b η L ε δ x₀ g hg)
                          DPTheory.HammingAdj ε δ ∧
                        (∀ (hk : 1 ≤ k),
                            DPTheory.ProbApproxDP
                              (fun S =>
                                MeasureTheory.Measure.map (fun h => h ⟨k - 1, ⋯⟩)
                                  (DPTheory.Paper10.phasedSGD1dTranscript hn k a b η L ε δ x₀ g hg
                                    S))
                              DPTheory.HammingAdj ε δ) ∧
                          ∑ j, n / 2 ^ (↑j + 1) < n
```

### `DPTheory.Paper10.phasedSGD1d_optimized_risk_and_queries` (`theorem`, L3332)

```lean
theorem DPTheory.Paper10.phasedSGD1d_optimized_risk_and_queries :
∀ {n_nat k : ℕ},
  4 ≤ n_nat →
    1 ≤ k →
      ∀ {R L c_priv : ℝ},
        0 < R →
          0 < L →
            0 ≤ c_priv →
              √↑n_nat ≤ 4 ^ (k - 1) →
                ∀ (n_i : ℕ → ℝ),
                  (∀ i < k, ↑n_nat / 2 ^ (i + 2) ≤ n_i i) →
                    ∀ (Fbar Fw : ℕ → ℝ) (Fstar : ℝ),
                      (have η := R / L / (√↑n_nat + c_priv);
                        Fbar 0 - Fstar ≤ R ^ 2 / (2 * η * n_i 0) + η * L ^ 2 / 2) →
                        (have η := R / L / (√↑n_nat + c_priv);
                          ∀ (i : ℕ),
                            1 ≤ i →
                              i < k →
                                Fbar i - Fbar (i - 1) ≤
                                  (c_priv * 4 ^ (-(↑i - 1)) * η * L) ^ 2 /
                                      (2 * (4 ^ (-↑i) * η) * n_i i) +
                                    4 ^ (-↑i) * η * L ^ 2 / 2) →
                          (have η := R / L / (√↑n_nat + c_priv);
                            Fw (k - 1) - Fbar (k - 1) ≤ L * (c_priv * 4 ^ (-(↑k - 1)) * η * L)) →
                            Fw (k - 1) - Fstar ≤
                                4 * R * L / √↑n_nat + 34 * R * L * c_priv / ↑n_nat ∧
                              ∑ i ∈ Finset.range k, n_nat / 2 ^ (i + 1) < n_nat
```

### `DPTheory.Paper10.d2_zigzag_stability_barrier` (`theorem`, L4210)

```lean
theorem DPTheory.Paper10.d2_zigzag_stability_barrier :
∀ {T : ℕ},
  1 ≤ T →
    ∀ {R L η ε : ℝ},
      0 < R →
        0 < L →
          0 < η →
            η ≤ R / (4 * L * √↑T) →
              0 < ε →
                ε ≤ 1 / 4 →
                  have ε' := ε / 3;
                  have τ := ε' / (4 * ↑T * √↑T);
                  have f₁ := DPTheory.Paper10.linLossNeg L;
                  have f₁' := DPTheory.Paper10.linLossPos L;
                  have f_step := fun t =>
                    DPTheory.Paper10.hingeLoss L (DPTheory.Paper10.zigzagDir L η τ (t - 1));
                  ConvexOn ℝ Set.univ f₁ ∧
                    DPTheory.Paper10.IsLipschitzOn f₁ Set.univ L ∧
                      ConvexOn ℝ Set.univ f₁' ∧
                        DPTheory.Paper10.IsLipschitzOn f₁' Set.univ L ∧
                          (∀ (t : ℕ),
                              2 ≤ t →
                                t ≤ T →
                                  ConvexOn ℝ Set.univ (f_step t) ∧
                                    DPTheory.Paper10.IsLipschitzOn (f_step t) Set.univ L) ∧
                            (∀ t ≤ T,
                                ‖(DPTheory.Paper10.zigzagPair L η τ t).1‖ ≤ R / 4 ∧
                                  ‖(DPTheory.Paper10.zigzagPair L η τ t).2‖ ≤ R / 4 ∧
                                    DPTheory.Paper10.projBall2 (R / 2)
                                          (DPTheory.Paper10.zigzagPair L η τ t).1 =
                                        (DPTheory.Paper10.zigzagPair L η τ t).1 ∧
                                      DPTheory.Paper10.projBall2 (R / 2)
                                          (DPTheory.Paper10.zigzagPair L η τ t).2 =
                                        (DPTheory.Paper10.zigzagPair L η τ t).2) ∧
                              (∀ (t : ℕ),
                                  1 ≤ t →
                                    t < T →
                                      DPTheory.Paper10.IsSubgradient (f_step (t + 1))
                                          (DPTheory.Paper10.zigzagPair L η τ t).1
                                          (L • DPTheory.Paper10.zigzagDir L η τ t) ∧
                                        DPTheory.Paper10.IsSubgradient (f_step (t + 1))
                                          (DPTheory.Paper10.zigzagPair L η τ t).2
                                          (-L • DPTheory.Paper10.zigzagDir L η τ t)) ∧
                                (1 - ε) * (2 * η * L * √↑T) ≤
                                    ‖DPTheory.Paper10.zigzagDiff L η τ T‖ ∧
                                  (1 - ε) * (2 * η * L / ↑T) * (1 + 2 / 3 * ↑(T - 1) * √↑(T - 1)) ≤
                                      ‖(1 / ↑T) •
                                          ∑ t ∈ Finset.Icc 1 T,
                                            DPTheory.Paper10.zigzagDiff L η τ t‖ ∧
                                    (1 - ε) * (1 - 3 / (2 * ↑T)) * (4 / 3) * η * L * √↑T ≤
                                      (1 - ε) * (2 * η * L / ↑T) *
                                        (1 + 2 / 3 * ↑(T - 1) * √↑(T - 1))
```

### `DPTheory.Paper10.d2_zigzag_generic_solver_barrier` (`theorem`, L4507)

```lean
theorem DPTheory.Paper10.d2_zigzag_generic_solver_barrier :
∀ {T : ℕ} (hT : 1 ≤ T) {R L η ε : ℝ},
  0 < R →
    0 < L →
      0 < η →
        η ≤ R / (4 * L * √↑T) →
          0 < ε →
            ε ≤ 1 / 4 →
              have ε' := ε / 3;
              have τ := ε' / (4 * ↑T * √↑T);
              have loss := fun z =>
                if ↑z = 0 then DPTheory.Paper10.linLossNeg L
                else
                  if ↑z = 1 then DPTheory.Paper10.linLossPos L
                  else DPTheory.Paper10.hingeLoss L (DPTheory.Paper10.zigzagDir L η τ (↑z - 1));
              have g := fun z w =>
                if ↑z = 0 then -L • DPTheory.Paper10.e1
                else
                  if ↑z = 1 then L • DPTheory.Paper10.e1
                  else
                    if 0 ≤ inner ℝ (DPTheory.Paper10.zigzagDir L η τ (↑z - 1)) w then
                      L • DPTheory.Paper10.zigzagDir L η τ (↑z - 1)
                    else -L • DPTheory.Paper10.zigzagDir L η τ (↑z - 1);
              have S := fun i => if ↑i = 0 then ⟨0, ⋯⟩ else ⟨↑i + 1, ⋯⟩;
              have S' := fun i => if ↑i = 0 then ⟨1, ⋯⟩ else ⟨↑i + 1, ⋯⟩;
              DPTheory.HammingAdj S S' ∧
                (∀ (t : ℕ), 1 ≤ t → t < T → ‖DPTheory.Paper10.zigzagDir L η τ t‖ = 1) ∧
                  (∀ (z : Fin (T + 1)),
                      ConvexOn ℝ Set.univ (loss z) ∧
                        DPTheory.Paper10.IsLipschitzOn (loss z) Set.univ L) ∧
                    (∀ t ≤ T,
                        DPTheory.Paper10.sgd2dIter (R / 2) η g 0 S t =
                            (DPTheory.Paper10.zigzagPair L η τ t).1 ∧
                          DPTheory.Paper10.sgd2dIter (R / 2) η g 0 S' t =
                            (DPTheory.Paper10.zigzagPair L η τ t).2) ∧
                      (∀ (i : Fin T),
                          HasFDerivAt (loss (S i))
                              ((innerSL ℝ)
                                (g (S i) (DPTheory.Paper10.sgd2dIter (R / 2) η g 0 S ↑i)))
                              (DPTheory.Paper10.sgd2dIter (R / 2) η g 0 S ↑i) ∧
                            (∀ (v : DPTheory.Paper10.Vec2),
                                DPTheory.Paper10.IsSubgradient (loss (S i))
                                    (DPTheory.Paper10.sgd2dIter (R / 2) η g 0 S ↑i) v →
                                  v = g (S i) (DPTheory.Paper10.sgd2dIter (R / 2) η g 0 S ↑i)) ∧
                              HasFDerivAt (loss (S' i))
                                  ((innerSL ℝ)
                                    (g (S' i) (DPTheory.Paper10.sgd2dIter (R / 2) η g 0 S' ↑i)))
                                  (DPTheory.Paper10.sgd2dIter (R / 2) η g 0 S' ↑i) ∧
                                ∀ (v : DPTheory.Paper10.Vec2),
                                  DPTheory.Paper10.IsSubgradient (loss (S' i))
                                      (DPTheory.Paper10.sgd2dIter (R / 2) η g 0 S' ↑i) v →
                                    v = g (S' i) (DPTheory.Paper10.sgd2dIter (R / 2) η g 0 S' ↑i)) ∧
                        (1 - ε) * (2 * η * L * √↑T) ≤
                            ‖DPTheory.Paper10.sgd2dIter (R / 2) η g 0 S T -
                                DPTheory.Paper10.sgd2dIter (R / 2) η g 0 S' T‖ ∧
                          (1 - ε) * (1 - 3 / (2 * ↑T)) * (4 / 3) * η * L * √↑T ≤
                            ‖DPTheory.Paper10.sgd2dAvg (R / 2) η g 0 S -
                                DPTheory.Paper10.sgd2dAvg (R / 2) η g 0 S'‖
```

### `DPTheory.Paper10.iterative_localization_telescope` (`theorem`, L4952)

```lean
theorem DPTheory.Paper10.iterative_localization_telescope :
∀ {kstar : ℕ},
  1 ≤ kstar →
    ∀ {R L n M_priv : ℝ},
      0 < R →
        0 < L →
          4 ≤ n →
            0 ≤ M_priv →
              ∀ (n_i : ℕ → ℝ),
                (∀ i < kstar, 2 / 3 * (n / 2 ^ (i + 1)) ≤ n_i i) →
                  (∀ i < kstar, n_i i ≤ n / 2 ^ (i + 1)) →
                    1 / √(n_i 0) + M_priv / n_i 0 ≤ 1 →
                      1 ≤ 5 * 2 ^ (kstar - 1) * (1 / √(n_i 0) + M_priv / n_i 0) →
                        ∀ (Fw Fwstar : ℕ → ℝ) (Fstar : ℝ),
                          Fwstar 0 - Fstar ≤
                              L / R * (1 / √(n_i 0) + M_priv / n_i 0) * R ^ 2 / 2 +
                                2 * L ^ 2 / (L / R * (1 / √(n_i 0) + M_priv / n_i 0) * n_i 0) →
                            (∀ (i : ℕ),
                                1 ≤ i →
                                  i < kstar →
                                    have α_prev := 1 / √(n_i (i - 1)) + M_priv / n_i (i - 1);
                                    have lam₀ := L / R * (1 / √(n_i 0) + M_priv / n_i 0);
                                    Fwstar i - Fwstar (i - 1) ≤
                                      8 * (L ^ 2 * α_prev ^ 2 / (lam₀ * 8 ^ (i - 1))) +
                                        2 * L ^ 2 / (lam₀ * 8 ^ i * n_i i)) →
                              (have α_last := 1 / √(n_i (kstar - 1)) + M_priv / n_i (kstar - 1);
                                have lam₀ := L / R * (1 / √(n_i 0) + M_priv / n_i 0);
                                Fw (kstar - 1) - Fwstar (kstar - 1) ≤
                                  √2 * L ^ 2 * α_last / (lam₀ * 8 ^ (kstar - 1))) →
                                have α₀ := 1 / √(n_i 0) + M_priv / n_i 0;
                                Fw (kstar - 1) - Fstar ≤ 153 * R * L * α₀
```

### `DPTheory.Paper10.remark1_dp_ac_sa_full_comparison` (`theorem`, L5440)

```lean
theorem DPTheory.Paper10.remark1_dp_ac_sa_full_comparison :
∀ {n d ε : ℝ},
  1 ≤ n →
    1 ≤ d →
      0 < ε →
        ε ≤ 1 →
          d ≤ ε ^ 2 * n ^ 2 →
            min n (ε ^ 2 * n ^ 2 / d) ≤
                min (n ^ (5 / 4) * d ^ (1 / 8) * ε ^ (1 / 2)) (ε * n ^ (3 / 2) / d ^ (1 / 8)) ∧
              min n (ε ^ 2 * n ^ 2 / d) +
                    min (n ^ (3 / 4) * d ^ (5 / 8)) (ε ^ (3 / 2) * n ^ (3 / 2) / d ^ (1 / 8)) ≤
                  2 *
                    min (n ^ (5 / 4) * d ^ (1 / 8) * ε ^ (1 / 2)) (ε * n ^ (3 / 2) / d ^ (1 / 8)) ∧
                (ε < 1 →
                  ε * n < d →
                    min (n ^ (3 / 4) * d ^ (5 / 8)) (ε ^ (3 / 2) * n ^ (3 / 2) / d ^ (1 / 8)) <
                        min (n ^ (5 / 4) * d ^ (1 / 8) * ε ^ (1 / 2))
                          (ε * n ^ (3 / 2) / d ^ (1 / 8)) ∧
                      min n (ε ^ 2 * n ^ 2 / d) +
                          min (n ^ (3 / 4) * d ^ (5 / 8))
                            (ε ^ (3 / 2) * n ^ (3 / 2) / d ^ (1 / 8)) <
                        2 *
                          min (n ^ (5 / 4) * d ^ (1 / 8) * ε ^ (1 / 2))
                            (ε * n ^ (3 / 2) / d ^ (1 / 8)))
```

### `DPTheory.Paper10.multilevel_estimator_bounds` (`theorem`, L5755)

```lean
theorem DPTheory.Paper10.multilevel_estimator_bounds :
∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {j_max : ℕ},
  1 ≤ j_max →
    ∀ {V₀ : ℝ},
      0 ≤ V₀ →
        ∀ (x : ℕ → E) (mse : ℕ → ℝ),
          (∀ j ≤ j_max, mse j ≤ V₀ / 2 ^ j) →
            (∀ j ≤ j_max, 0 ≤ mse j) →
              ∀ (adj_mse : ℕ → ℝ),
                (∀ (j : ℕ), 1 ≤ j → j ≤ j_max → 0 ≤ adj_mse j) →
                  (∀ (j : ℕ), 1 ≤ j → j ≤ j_max → adj_mse j ≤ 2 * mse j + 2 * mse (j - 1)) →
                    x 0 + ∑ j ∈ Finset.Icc 1 j_max, (1 / 2 ^ j) • 2 ^ j • (x j - x (j - 1)) =
                        x j_max ∧
                      ∑ j ∈ Finset.Icc 1 j_max, 2 ^ j * adj_mse j ≤ 6 * ↑j_max * V₀ ∧
                        2 * mse 0 + 2 * ∑ j ∈ Finset.Icc 1 j_max, 2 ^ j * adj_mse j ≤
                            14 * ↑j_max * V₀ ∧
                          V₀ / 2 ^ j_max +
                              (2 * mse 0 + 2 * ∑ j ∈ Finset.Icc 1 j_max, 2 ^ j * adj_mse j) /
                                ↑j_max ≤
                            16 * V₀
```

### `DPTheory.Paper10.boosted_restart_schedule_and_risk` (`theorem`, L6291)

```lean
theorem DPTheory.Paper10.boosted_restart_schedule_and_risk :
∀ {k_sc m_sc : ℕ},
  1 ≤ k_sc →
    ∀ {L lam κ n R₁ E_good E_total p_fail : ℝ},
      0 < L →
        0 < lam →
          432 < κ →
            1 ≤ n →
              κ ^ 2 ≤ n →
                864 * L / (lam * κ) < R₁ →
                  R₁ ≤ L / lam →
                    Real.log κ / Real.log 2 ≤ 2 ^ (k_sc - 1) →
                      0 ≤ p_fail →
                        0 ≤ E_good →
                          0 ≤ E_total →
                            8 * Real.log (4 * ↑k_sc * n) ≤ ↑m_sc →
                              p_fail ≤ ↑(k_sc - 1) * Real.exp (-(↑m_sc / 8)) →
                                E_good ≤
                                    6 * L * DPTheory.Paper10.restartRadius L lam κ R₁ (k_sc - 1) /
                                      κ →
                                  E_total ≤ E_good + p_fail * (5 * L ^ 2 / (2 * lam)) →
                                    DPTheory.Paper10.restartRadius L lam κ R₁ (k_sc - 1) <
                                        864 * L / (lam * κ) ∧
                                      p_fail < 1 / (4 * κ ^ 2) ∧
                                        E_total < 5185 * L ^ 2 / (lam * κ ^ 2)
```

### `DPTheory.Paper10.cor_small_eps_universal_linear` (`theorem`, L6337)

```lean
theorem DPTheory.Paper10.cor_small_eps_universal_linear :
∀ {n d ε : ℝ},
  1 ≤ n →
    1 ≤ d →
      0 < ε →
        ε ≤ n ^ (-(1 / 4)) →
          min n (ε ^ 2 * n ^ 2 / d) + min ((n * d) ^ (2 / 3)) ((ε * n) ^ (4 / 3)) ≤ 2 * n
```

### `DPTheory.Paper10.cor_narrowed_open_window` (`theorem`, L6358)

```lean
theorem DPTheory.Paper10.cor_narrowed_open_window :
∀ {n d ε : ℝ},
  1 ≤ n →
    1 ≤ d →
      0 < ε →
        ε ≤ n ^ (-(1 / 4)) ∨ d ≤ √n ∨ ε ^ 4 * n ^ 2 ≤ d →
          min n (ε ^ 2 * n ^ 2 / d) +
              min (min ((n * d) ^ (2 / 3)) ((ε * n) ^ (4 / 3))) (ε ^ 2 * n ^ 2 / √d) ≤
            2 * n
```

## 3. Compiled Non-Vacuity Witnesses (9)

### `DPTheory.Paper10.witness_d2_zigzag_stability_barrier` (`theorem`, L6443)

```lean
theorem DPTheory.Paper10.witness_d2_zigzag_stability_barrier :
have τ := 1 / 4 / 3 / (4 * 4 * √4);
ConvexOn ℝ Set.univ (DPTheory.Paper10.linLossNeg 1) ∧
  DPTheory.Paper10.IsLipschitzOn (DPTheory.Paper10.linLossNeg 1) Set.univ 1 ∧
    ConvexOn ℝ Set.univ (DPTheory.Paper10.linLossPos 1) ∧
      DPTheory.Paper10.IsLipschitzOn (DPTheory.Paper10.linLossPos 1) Set.univ 1 ∧
        (∀ (t : ℕ),
            2 ≤ t →
              t ≤ 4 →
                ConvexOn ℝ Set.univ
                    (DPTheory.Paper10.hingeLoss 1 (DPTheory.Paper10.zigzagDir 1 1 τ (t - 1))) ∧
                  DPTheory.Paper10.IsLipschitzOn
                    (DPTheory.Paper10.hingeLoss 1 (DPTheory.Paper10.zigzagDir 1 1 τ (t - 1)))
                    Set.univ 1) ∧
          3 ≤ ‖DPTheory.Paper10.zigzagDiff 1 1 τ 4‖ ∧
            5 / 4 ≤ ‖(1 / 4) • ∑ t ∈ Finset.Icc 1 4, DPTheory.Paper10.zigzagDiff 1 1 τ t‖
```

### `DPTheory.Paper10.witness_d2_generic_solver_and_asymptotic` (`theorem`, L6473)

```lean
theorem DPTheory.Paper10.witness_d2_generic_solver_and_asymptotic :
have τ4 := 1 / 4 / 3 / (4 * 4 * √4);
have g4 := fun z w =>
  if ↑z = 0 then -1 • DPTheory.Paper10.e1
  else
    if ↑z = 1 then 1 • DPTheory.Paper10.e1
    else
      if 0 ≤ inner ℝ (DPTheory.Paper10.zigzagDir 1 1 τ4 (↑z - 1)) w then
        1 • DPTheory.Paper10.zigzagDir 1 1 τ4 (↑z - 1)
      else -1 • DPTheory.Paper10.zigzagDir 1 1 τ4 (↑z - 1);
have S4 := fun i =>
  if ↑i = 0 then ⟨0, DPTheory.Paper10.witness_d2_generic_solver_and_asymptotic._proof_2⟩
  else ⟨↑i + 1, ⋯⟩;
have S4' := fun i =>
  if ↑i = 0 then ⟨1, DPTheory.Paper10.witness_d2_generic_solver_and_asymptotic._proof_6⟩
  else ⟨↑i + 1, ⋯⟩;
DPTheory.HammingAdj S4 S4' ∧
  3 ≤
      ‖DPTheory.Paper10.sgd2dIter (16 / 2) 1 g4 0 S4 4 -
          DPTheory.Paper10.sgd2dIter (16 / 2) 1 g4 0 S4' 4‖ ∧
    5 / 4 ≤
        ‖DPTheory.Paper10.sgd2dAvg (16 / 2) 1 g4 0 S4 -
            DPTheory.Paper10.sgd2dAvg (16 / 2) 1 g4 0 S4'‖ ∧
      have ε₀ := min (1 / 2) (1 / 4);
      have τ16 := ε₀ / 2 / 3 / (4 * 16 * √16);
      8 / 3 ≤ ‖(1 / 16) • ∑ t ∈ Finset.Icc 1 16, DPTheory.Paper10.zigzagDiff 1 1 τ16 t‖
```

### `DPTheory.Paper10.witness_noise_floor_violates_approxDP` (`theorem`, L6517)

```lean
theorem DPTheory.Paper10.witness_noise_floor_violates_approxDP :
(have v := Nonneg.mk ((1 / 5) ^ 2) ⋯;
  have P := ProbabilityTheory.gaussianReal 0 v;
  have Q := ProbabilityTheory.gaussianReal 1 v;
  have μ := ENNReal.ofReal (1 - 1 / 4) • P + ENNReal.ofReal (1 / 4) • Q;
  ¬DPTheory.EpsDeltaClose (MeasureTheory.Measure.pi fun x => μ)
      (MeasureTheory.Measure.pi fun x => P) 1 (48 / 100)) ∧
  ¬DPTheory.ApproxDP (DPTheory.Paper10.poissonSubsampledGaussianMech 4 6 (1 / 4) (1 / 5))
      DPTheory.HammingAdj 1 (48 / 100)
```

### `DPTheory.Paper10.witness_phasedSGD1d_privacy_and_queries` (`theorem`, L6549)

```lean
theorem DPTheory.Paper10.witness_phasedSGD1d_privacy_and_queries :
let g := fun b x => if b = true then 0 else -1;
have hg := ⋯;
have σ := 4 * 1 * 1 * √(Real.log (2 / (1 / 10))) / 1;
have v := Nonneg.mk (σ ^ 2) ⋯;
have M_raw := DPTheory.gaussianMech (DPTheory.Paper10.sgd1dAvg 0 1 1 g 0) v;
have M_proj := fun S => MeasureTheory.Measure.map (DPTheory.Paper10.projIcc 0 1) (M_raw S);
((DPTheory.Paper10.sgd1dAvg 0 1 1 g 0 fun x => true) ≠
    DPTheory.Paper10.sgd1dAvg 0 1 1 g 0 fun x => false) ∧
  DPTheory.ZCDP M_raw DPTheory.HammingAdj (1 ^ 2 / (8 * Real.log (2 / (1 / 10)))) ∧
    DPTheory.ApproxDP M_proj DPTheory.HammingAdj 1 (1 / 10) ∧
      DPTheory.ProbApproxDP
          (DPTheory.Paper10.phasedSGD1dTranscript
            DPTheory.Paper10.witness_phasedSGD1d_privacy_and_queries._proof_3 2 0 1 1 1 1 (1 / 10) 0
            g hg)
          DPTheory.HammingAdj 1 (1 / 10) ∧
        ∑ j, 8 / 2 ^ (↑j + 1) < 8
```

### `DPTheory.Paper10.witness_lemma1_accounting_calibrations` (`theorem`, L6590)

```lean
theorem DPTheory.Paper10.witness_lemma1_accounting_calibrations :
(have δ₀ := 1 / 100 / (6 * max 1 (4 * (1 / 10)));
  have ε₀ :=
    min 1 (3 * 1 / (8 * (Real.exp 1 - 1) * (1 / 10) * √(2 * 4 * Real.log (2 / (1 / 100)))));
  have εtilde := 2 * (Real.exp 1 - 1) * (1 / 10) * ε₀;
  have δtilde := 3 * (1 / 10) * δ₀;
  4 * δtilde + 1 / 100 / 2 ≤ 1 / 100 ∧
    4 * εtilde * ((Real.exp εtilde - 1) / (Real.exp εtilde + 1)) +
        εtilde * √(2 * 4 * Real.log (2 / (1 / 100))) <
      1) ∧
  have α := ⌈1 + 2 * Real.log (1 / (1 / 100)) / 1⌉₊;
  have σ_rel :=
    max (max 2 (8 * √(Real.log (1 / (1 / 100)) / (1 * Real.log (1 / (1 / 10))))))
      (14 * (1 / 10 * √(4 * Real.log (1 / (1 / 100))) / 1));
  3 ≤ α ∧ 4 * (18 * ↑α * (1 / 10) ^ 2 / σ_rel ^ 2) + Real.log (1 / (1 / 100)) / (↑α - 1) ≤ 1
```

### `DPTheory.Paper10.witness_boosted_restart_and_pigeonhole` (`theorem`, L6620)

```lean
theorem DPTheory.Paper10.witness_boosted_restart_and_pigeonhole :
(∃ jstar, 3 < 2 * {j' | ‖![0, 1, 100] jstar - ![0, 1, 100] j'‖ ≤ 2 * 1}.card) ∧
  have R_fin := DPTheory.Paper10.restartRadius 1 1 1024 1 4;
  have p_f := 4 * Real.exp (-(200 / 8));
  R_fin < 864 * 1 / (1 * 1024) ∧
    p_f < 1 / (4 * 1024 ^ 2) ∧
      6 * 1 * R_fin / 1024 + p_f * (5 * 1 ^ 2 / (2 * 1)) < 5185 * 1 ^ 2 / (1 * 1024 ^ 2)
```

### `DPTheory.Paper10.witness_corollary1_universal_linear` (`theorem`, L6677)

```lean
theorem DPTheory.Paper10.witness_corollary1_universal_linear :
min 16 ((1 / 2) ^ 2 * 16 ^ 2 / 10000) + min ((16 * 10000) ^ (2 / 3)) ((1 / 2 * 16) ^ (4 / 3)) ≤ 32 ∧
  min 16 (1 ^ 2 * 16 ^ 2 / 4) +
      min (min ((16 * 4) ^ (2 / 3)) ((1 * 16) ^ (4 / 3))) (1 ^ 2 * 16 ^ 2 / √4) ≤
    32
```

### `DPTheory.Paper10.witness_iterative_localization_telescope` (`theorem`, L6699)

```lean
theorem DPTheory.Paper10.witness_iterative_localization_telescope :
have n_i := fun i => 16 / 2 ^ (i + 1);
have Fw := fun i => (↑i + 2) / 100;
0 < Fw (3 - 1) - 0 ∧ Fw (3 - 1) - 0 ≤ 153 * 1 * 1 * (1 / √(n_i 0) + 1 / n_i 0)
```

### `DPTheory.Paper10.witness_multilevel_and_1d_optimized_risk` (`theorem`, L6785)

```lean
theorem DPTheory.Paper10.witness_multilevel_and_1d_optimized_risk :
(have mse := fun j => 1 / 2 ^ j;
  have adj := fun j => 2 * mse j + 2 * mse (j - 1);
  1 / 2 ^ 3 + (2 * mse 0 + 2 * ∑ j ∈ Finset.Icc 1 3, 2 ^ j * adj j) / 3 < 16 * 1) ∧
  have Fw := fun i => (↑i + 2) / 100;
  0 < Fw (3 - 1) - 0 ∧
    Fw (3 - 1) - 0 ≤ 4 * 1 * 1 / √16 + 34 * 1 * 1 * 2 / 16 ∧
      ∑ i ∈ Finset.range 3, 16 / 2 ^ (i + 1) < 16
```

## 4. Negative-Control / Anti-Gaming Theorems (6)

### `DPTheory.Paper10.subsampling_noise_floor_mechanism_not_approxDP` (`theorem`, L1635)

```lean
theorem DPTheory.Paper10.subsampling_noise_floor_mechanism_not_approxDP :
∀ {n T : ℕ},
  1 ≤ n →
    ∀ {q ε δ σ : ℝ},
      0 < q →
        q ≤ 1 / 4 →
          0 < ε →
            ε ≤ 1 →
              δ ≤ 48 / 100 →
                0 < σ →
                  σ ≤ 1 / (2 * √(2 * Real.log (2 / q))) →
                    ⌈1 / q⌉₊ ≤ T →
                      ¬DPTheory.ApproxDP (DPTheory.Paper10.poissonSubsampledGaussianMech n T q σ)
                          DPTheory.HammingAdj ε δ
```

### `DPTheory.Paper10.counterexample_unbounded_relative_subgrad_1d` (`theorem`, L2091)

```lean
theorem DPTheory.Paper10.counterexample_unbounded_relative_subgrad_1d :
have f₀ := fun x => 0;
have f_ext := fun x => max 0 (-10 * x);
(ConvexOn ℝ (Set.Icc 0 1) f₀ ∧
    DPTheory.Paper10.IsLipschitzOn f₀ (Set.Icc 0 1) 1 ∧
      DPTheory.Paper10.IsSubgradientOn f₀ (Set.Icc 0 1) 0 (-10) ∧
        DPTheory.Paper10.IsSubgradientOn f₀ (Set.Icc 0 1) (1 / 10) 0) ∧
  (ConvexOn ℝ Set.univ f_ext ∧
      DPTheory.Paper10.IsLipschitzOn f_ext (Set.Icc 0 1) 1 ∧
        DPTheory.Paper10.IsSubgradient f_ext 0 (-10) ∧
          DPTheory.Paper10.IsSubgradient f_ext (1 / 10) 0) ∧
    max |0 - 1 / 10| (2 * (1 / 10) * 1) <
      |DPTheory.Paper10.projIcc 0 1 (0 - 1 / 10 * -10) -
          DPTheory.Paper10.projIcc 0 1 (1 / 10 - 1 / 10 * 0)|
```

### `DPTheory.Paper10.counterexample_postupdate_avg_bridge_1d` (`theorem`, L2213)

```lean
theorem DPTheory.Paper10.counterexample_postupdate_avg_bridge_1d :
have signG := fun x x_1 => if x_1 < 0 then -1 else 1;
(∀ (x : ℝ), DPTheory.Paper10.IsSubgradient (fun y => |y|) x (signG () x) ∧ |signG () x| ≤ 1) ∧
  0 ^ 2 / (2 * 1 * 1) + 1 * 1 ^ 2 / 2 <
      |DPTheory.Paper10.sgd1dAvg (-1) 1 1 signG 0 fun x => ()| - |0| ∧
    |DPTheory.Paper10.sgd1dPreAvg (-1) 1 1 signG 0 fun x => ()| - |0| ≤
      0 ^ 2 / (2 * 1 * 1) + 1 * 1 ^ 2 / 2
```

### `DPTheory.Paper10.negcontrol_d2_violates_1d_stability_bound` (`theorem`, L6827)

```lean
theorem DPTheory.Paper10.negcontrol_d2_violates_1d_stability_bound :
have v₁ := DPTheory.Paper10.zigzagDiff 1 1 (1 / 100) 1;
have v₂ := DPTheory.Paper10.zigzagDiff 1 1 (1 / 100) 2;
‖v₁‖ = 2 * 1 * 1 ∧ max ‖v₁‖ (2 * 1 * 1) < ‖v₂‖
```

### `DPTheory.Paper10.negcontrol_sgd1d_no_noise_not_approxDP` (`theorem`, L6864)

```lean
theorem DPTheory.Paper10.negcontrol_sgd1d_no_noise_not_approxDP :
∀ (ε δ : ℝ),
  δ < 1 →
    have g := fun b x => if b = true then 0 else -1;
    have M := fun D => MeasureTheory.Measure.dirac (DPTheory.Paper10.sgd1dAvg 0 1 1 g 0 D);
    ¬DPTheory.ApproxDP M DPTheory.HammingAdj ε δ
```

### `DPTheory.Paper10.negcontrol_unboosted_restart_penalty_gap` (`theorem`, L6891)

```lean
theorem DPTheory.Paper10.negcontrol_unboosted_restart_penalty_gap :
∀ {L lam κ : ℝ},
  0 < L → 0 < lam → 10370 < κ → 5185 * L ^ 2 / (lam * κ ^ 2) < 1 / κ * (L ^ 2 / (2 * lam))
```

## 5. Index of Remaining Public Declarations (112)

| Line | Kind | Declaration |
|---:|---|---|
| L229 | `theorem` | `DPTheory.Paper10.epsDeltaClose_of_renyiDiv_le` |
| L448 | `theorem` | `DPTheory.Paper10.fullBatch_gaussian_rdp_budget` |
| L492 | `theorem` | `DPTheory.Paper10.poisson_subsampling_amplification_pair` |
| L614 | `theorem` | `DPTheory.Paper10.exp_sub_one_le_e_sub_one_mul` |
| L622 | `theorem` | `DPTheory.Paper10.replacement_subsampling_amplification` |
| L656 | `theorem` | `DPTheory.Paper10.replacement_subsampling_amplification_pair` |
| L986 | `theorem` | `DPTheory.Paper10.gaussianReal_tail_le_mills` |
| L1041 | `theorem` | `DPTheory.Paper10.gaussianReal_Ioi_eq_std` |
| L1061 | `theorem` | `DPTheory.Paper10.gaussianReal_Iic_eq_std_Ioi` |
| L1091 | `theorem` | `DPTheory.Paper10.gaussianReal_tail_le_refined` |
| L1307 | `def` | `DPTheory.Paper10.prefixMap` |
| L1311 | `theorem` | `DPTheory.Paper10.measurable_prefixMap` |
| L1315 | `theorem` | `DPTheory.Paper10.map_prefixMap_pi` |
| L1355 | `theorem` | `DPTheory.Paper10.subsampling_noise_floor_hockey_stick_gt_048` |
| L1615 | `theorem` | `DPTheory.Paper10.bernoulliBool_isProb` |
| L1739 | `theorem` | `DPTheory.Paper10.subgradient_monotone` |
| L1752 | `theorem` | `DPTheory.Paper10.subgradient_norm_le_of_lipschitz` |
| L1767 | `theorem` | `DPTheory.Paper10.stronglyConvex_quadratic_growth` |
| L1806 | `theorem` | `DPTheory.Paper10.stronglyConvexOn_add_sq_norm` |
| L1838 | `theorem` | `DPTheory.Paper10.prox_firmly_nonexpansive` |
| L1855 | `theorem` | `DPTheory.Paper10.prox_nonexpansive` |
| L1867 | `theorem` | `DPTheory.Paper10.prox_step_stability` |
| L1884 | `theorem` | `DPTheory.Paper10.strongly_convex_erm_stability` |
| L1990 | `theorem` | `DPTheory.Paper10.projIcc_mem` |
| L1993 | `theorem` | `DPTheory.Paper10.projIcc_eq_self` |
| L1997 | `theorem` | `DPTheory.Paper10.projIcc_nonexpansive` |
| L2030 | `theorem` | `DPTheory.Paper10.measurable_projIcc` |
| L2033 | `theorem` | `DPTheory.Paper10.one_step_stability_1d` |
| L2139 | `theorem` | `DPTheory.Paper10.one_step_stability_1d_of_global_lipschitz` |
| L2178 | `theorem` | `DPTheory.Paper10.sgd1dIter_mem` |
| L2188 | `theorem` | `DPTheory.Paper10.sgd1dPreAvg_mem` |
| L2243 | `theorem` | `DPTheory.Paper10.sgd1d_sensitivity` |
| L2334 | `theorem` | `DPTheory.Paper10.sgd1dPreAvg_sensitivity` |
| L2363 | `theorem` | `DPTheory.Paper10.sgd1d_sensitivity_of_global_lipschitz` |
| L2385 | `theorem` | `DPTheory.Paper10.phasedSGD1d_slice_privacy` |
| L2433 | `theorem` | `DPTheory.Paper10.phasedSGD1d_preAvg_slice_privacy` |
| L2536 | `theorem` | `DPTheory.Paper10.epsDeltaClose_compProd_right` |
| L2553 | `theorem` | `DPTheory.Paper10.epsDeltaClose_compProd_left` |
| L2565 | `theorem` | `DPTheory.Paper10.epsDeltaClose_map` |
| L2700 | `theorem` | `DPTheory.Paper10.measurable_gaussianReal_mean` |
| L2736 | `theorem` | `DPTheory.Paper10.instIsMarkovKernelProjGaussianKernel` |
| L2741 | `theorem` | `DPTheory.Paper10.measurable_sgd1dIter` |
| L2753 | `theorem` | `DPTheory.Paper10.measurable_sgd1dPreAvg` |
| L2762 | `theorem` | `DPTheory.Paper10.dyadicSliceOffset_add_lt` |
| L2804 | `theorem` | `DPTheory.Paper10.dyadicSliceIdx_injective` |
| L2812 | `theorem` | `DPTheory.Paper10.dyadicSliceIdx_disjoint` |
| L2839 | `theorem` | `DPTheory.Paper10.prevIterate_mem` |
| L2844 | `theorem` | `DPTheory.Paper10.measurable_prevIterate` |
| L2863 | `theorem` | `DPTheory.Paper10.instIsMarkovKernelPhasedSGD1dPhaseKernel` |
| L2974 | `theorem` | `DPTheory.Paper10.online_subgrad_regret_1d` |
| L3048 | `theorem` | `DPTheory.Paper10.sgd1dPreAvg_excess_loss_1d` |
| L3088 | `theorem` | `DPTheory.Paper10.online_subgrad_regret_1d_postupdate` |
| L3144 | `theorem` | `DPTheory.Paper10.phasedSGD1d_query_count_lt_n` |
| L3179 | `theorem` | `DPTheory.Paper10.phasedSGD1d_telescoping_risk` |
| L3451 | `theorem` | `DPTheory.Paper10.mkVec2_zero` |
| L3454 | `theorem` | `DPTheory.Paper10.mkVec2_one` |
| L3460 | `theorem` | `DPTheory.Paper10.norm_sq_vec2` |
| L3464 | `theorem` | `DPTheory.Paper10.inner_vec2` |
| L3468 | `theorem` | `DPTheory.Paper10.vec2_ext` |
| L3474 | `theorem` | `DPTheory.Paper10.norm_e1` |
| L3478 | `theorem` | `DPTheory.Paper10.norm_ge_coord0` |
| L3486 | `theorem` | `DPTheory.Paper10.projBall2_eq_self` |
| L3498 | `theorem` | `DPTheory.Paper10.linLossNeg_convex` |
| L3503 | `theorem` | `DPTheory.Paper10.linLossPos_convex` |
| L3508 | `theorem` | `DPTheory.Paper10.linLossNeg_lipschitz` |
| L3523 | `theorem` | `DPTheory.Paper10.linLossPos_lipschitz` |
| L3537 | `theorem` | `DPTheory.Paper10.linLossNeg_subgradient` |
| L3544 | `theorem` | `DPTheory.Paper10.linLossPos_subgradient` |
| L3551 | `theorem` | `DPTheory.Paper10.hingeLoss_convex` |
| L3564 | `theorem` | `DPTheory.Paper10.hingeLoss_lipschitz` |
| L3577 | `theorem` | `DPTheory.Paper10.hingeLoss_subgradient_pos` |
| L3587 | `theorem` | `DPTheory.Paper10.hingeLoss_subgradient_neg` |
| L3602 | `theorem` | `DPTheory.Paper10.orthDir_norm` |
| L3612 | `theorem` | `DPTheory.Paper10.orthDir_inner_self` |
| L3623 | `theorem` | `DPTheory.Paper10.hingeDir_norm` |
| L3635 | `theorem` | `DPTheory.Paper10.hingeDir_inner_self` |
| L3663 | `theorem` | `DPTheory.Paper10.zigzagPair_symm` |
| L3677 | `theorem` | `DPTheory.Paper10.zigzagPair_eq_half_diff` |
| L3689 | `theorem` | `DPTheory.Paper10.zigzagDiff_one` |
| L3694 | `theorem` | `DPTheory.Paper10.zigzagDiff_succ` |
| L3709 | `theorem` | `DPTheory.Paper10.zigzagDiff_norm_sq_succ` |
| L3722 | `theorem` | `DPTheory.Paper10.sum_sqrt_le_two_thirds_rpow` |
| L3745 | `theorem` | `DPTheory.Paper10.sum_sqrt_ge_two_thirds_rpow` |
| L3774 | `theorem` | `DPTheory.Paper10.arctan_two_mul_le` |
| L3808 | `theorem` | `DPTheory.Paper10.zigzag_angle_reflection` |
| L4387 | `theorem` | `DPTheory.Paper10.d2_zigzag_avg_asymptotic` |
| L4438 | `theorem` | `DPTheory.Paper10.linLossNeg_hasFDerivAt` |
| L4447 | `theorem` | `DPTheory.Paper10.linLossPos_hasFDerivAt` |
| L4456 | `theorem` | `DPTheory.Paper10.subgradient_unique_of_hasFDerivAt` |
| L4488 | `theorem` | `DPTheory.Paper10.hingeLoss_hasFDerivAt_pos` |
| L4497 | `theorem` | `DPTheory.Paper10.hingeLoss_hasFDerivAt_neg` |
| L4730 | `theorem` | `DPTheory.Paper10.smoothing_excess_risk_transfer` |
| L4745 | `theorem` | `DPTheory.Paper10.shrunk_domain_containment` |
| L4794 | `theorem` | `DPTheory.Paper10.dp_ac_sa_radius_decay` |
| L4817 | `theorem` | `DPTheory.Paper10.dp_ac_sa_variance_bound` |
| L4865 | `theorem` | `DPTheory.Paper10.dp_ac_sa_rounded_schedule_variance` |
| L5175 | `theorem` | `DPTheory.Paper10.early_stopping_implies_hstop` |
| L5268 | `theorem` | `DPTheory.Paper10.dp_ac_sa_query_geometric_sum` |
| L5371 | `theorem` | `DPTheory.Paper10.dp_ac_sa_beats_kll21` |
| L5592 | `theorem` | `DPTheory.Paper10.resque_mixture_amplification` |
| L5711 | `theorem` | `DPTheory.Paper10.resque_mixture_amplification_pair` |
| L5729 | `theorem` | `DPTheory.Paper10.resque_alg3_geom_sum` |
| L5850 | `theorem` | `DPTheory.Paper10.multilevel_estimator_strict_avg_bound` |
| L5873 | `theorem` | `DPTheory.Paper10.multilevel_discrete_level_expectation` |
| L5939 | `theorem` | `DPTheory.Paper10.resque_presampling_sum_bound` |
| L5979 | `theorem` | `DPTheory.Paper10.reg_erm_ball_containment` |
| L6018 | `theorem` | `DPTheory.Paper10.huberReg_properties` |
| L6126 | `theorem` | `DPTheory.Paper10.restart_radius_schedule_bound` |
| L6191 | `theorem` | `DPTheory.Paper10.cluster_center_selection_pigeonhole` |
| L6235 | `theorem` | `DPTheory.Paper10.boosted_restart_expected_excess_risk` |
| L6322 | `theorem` | `DPTheory.Paper10.resque_query_no_inv_eps` |
| L6398 | `theorem` | `DPTheory.Paper10.variable_batch_evades_n54` |
