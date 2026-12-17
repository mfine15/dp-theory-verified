# Kernel SpecAudit Ledger: `Paper12_MultiEpochPABI.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/Paper12_MultiEpochPABI.lean` |
| Module | `DPTheory.Papers.Paper12_MultiEpochPABI` |
| SHA-256 | `5783138228d42a0e87eb23d501142d6cdff178080109fcccd310751a3ec429a8` |
| Line Count | 20,424 |
| Total Local Kernel Declarations | 1,633 |
| User-Visible Declarations | 455 (420 public, 35 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 0 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 115 / 115 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 7 |
| Negative-Control / Anti-Gaming Theorems | 5 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (118)

### `DPTheory.Paper12.renyiIntegral` (`def`, L283)

```lean
def DPTheory.Paper12.renyiIntegral :
{β : Type u_1} →
  [inst : MeasurableSpace β] → ℝ → MeasureTheory.Measure β → MeasureTheory.Measure β → ENNReal
:=
fun {β} [MeasurableSpace β] α P Q => ∫⁻ (x : β), P.rnDeriv Q x ^ α ∂Q
```

### `DPTheory.Paper12.finAvgMeasure` (`def`, L1458)

```lean
def DPTheory.Paper12.finAvgMeasure :
{ι : Type u_2} →
  {β : Type u_3} →
    [Fintype ι] →
      [inst : MeasurableSpace β] → (ι → MeasureTheory.Measure β) → MeasureTheory.Measure β
:=
fun {ι} {β} [Fintype ι] [MeasurableSpace β] P => (↑(Fintype.card ι))⁻¹ • ∑ j, P j
```

### `DPTheory.Paper12.IsAdmissibleShiftSchedule` (`def`, L2089)

```lean
def DPTheory.Paper12.IsAdmissibleShiftSchedule :
{m : ℕ} → ℝ → (Fin m → ℝ) → (Fin m → ℝ) → Prop
:=
fun {m} z₀ s a =>
  (∀ (t : Fin m), 0 ≤ a t) ∧
    (∀ k ≤ m, 0 ≤ z₀ + ∑ t, if ↑t < k then s t - a t else 0) ∧ z₀ + ∑ t, (s t - a t) = 0
```

### `DPTheory.Paper12.pabiCost` (`def`, L2100)

```lean
def DPTheory.Paper12.pabiCost :
{m : ℕ} → ℝ → ℝ → (Fin m → ℝ) → ℝ
:=
fun {m} α σ_tilde a => α / (2 * σ_tilde ^ 2) * ∑ t, a t ^ 2
```

### `DPTheory.Paper12.PABIChainBound` (`def`, L2104)

```lean
def DPTheory.Paper12.PABIChainBound :
{β : Type u_1} →
  [inst : MeasurableSpace β] →
    {m : ℕ} → MeasureTheory.Measure β → MeasureTheory.Measure β → ℝ → ℝ → (Fin m → ℝ) → Prop
:=
fun {β} [MeasurableSpace β] {m} P Q z₀ σ_tilde s =>
  MeasureTheory.IsProbabilityMeasure P ∧
    MeasureTheory.IsProbabilityMeasure Q ∧
      0 ≤ z₀ ∧
        0 < σ_tilde ∧
          (∀ (t : Fin m), 0 ≤ s t) ∧
            ∀ (a : Fin m → ℝ),
              DPTheory.Paper12.IsAdmissibleShiftSchedule z₀ s a →
                (∀ (α : ℝ),
                    1 < α →
                      DPTheory.renyiDiv α P Q ≤
                        ENNReal.ofReal (DPTheory.Paper12.pabiCost α σ_tilde a)) ∧
                  InformationTheory.klDiv P Q ≤
                    ENNReal.ofReal (DPTheory.Paper12.pabiCost 1 σ_tilde a)
```

### `DPTheory.Paper12.oneStepNoisyProjKernel` (`def`, L2116)

```lean
def DPTheory.Paper12.oneStepNoisyProjKernel :
{E : Type u_2} →
  [inst : MeasurableSpace E] →
    [Add E] → (E → E) → (E → E) → MeasureTheory.Measure E → E → MeasureTheory.Measure E
:=
fun {E} [MeasurableSpace E] [Add E] proj φ ξ w =>
  MeasureTheory.Measure.map (fun z => proj (φ w + z)) ξ
```

### `DPTheory.Paper12.noisyProjChain` (`def`, L2122)

```lean
def DPTheory.Paper12.noisyProjChain :
{E : Type u_2} →
  [inst : MeasurableSpace E] →
    [Add E] →
      (E → E) →
        MeasureTheory.Measure E →
          {m : ℕ} → (Fin m → E → E) → MeasureTheory.Measure E → MeasureTheory.Measure E
:=
fun {E} [MeasurableSpace E] [Add E] proj ξ x x_1 x_2 =>
  Nat.brecOn (motive := fun x =>
    (Fin x → E → E) → MeasureTheory.Measure E → MeasureTheory.Measure E) x
    (DPTheory.Paper12.noisyProjChain._f proj ξ) x_1 x_2
```

### `DPTheory.Paper12.isoGaussian` (`def`, L2132)

```lean
def DPTheory.Paper12.isoGaussian :
(d : ℕ) → ℝ → MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))
:=
fun d σ_tilde =>
  MeasureTheory.Measure.map (⇑(MeasurableEquiv.toLp 2 (Fin d → ℝ)))
    (MeasureTheory.Measure.pi fun x => ProbabilityTheory.gaussianReal 0 (NNReal.mk (σ_tilde ^ 2) ⋯))
```

### `DPTheory.Paper12.HasWInfCoupling` (`def`, L2145)

```lean
def DPTheory.Paper12.HasWInfCoupling :
{E : Type u_2} →
  [NormedAddCommGroup E] →
    [inst : MeasurableSpace E] → MeasureTheory.Measure E → MeasureTheory.Measure E → ℝ → Prop
:=
fun {E} [NormedAddCommGroup E] [MeasurableSpace E] P₀ Q₀ z₀ =>
  ∃ γ,
    MeasureTheory.IsProbabilityMeasure γ ∧
      MeasureTheory.Measure.map Prod.fst γ = P₀ ∧
        MeasureTheory.Measure.map Prod.snd γ = Q₀ ∧ ∀ᵐ (p : E × E) ∂γ, ‖p.1 - p.2‖ ≤ z₀
```

### `DPTheory.Paper12.FMTT18Prop21` (`def`, L2205)

```lean
def DPTheory.Paper12.FMTT18Prop21 :
(d : ℕ) → (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) → ℝ → Prop
:=
fun d proj σ_tilde =>
  (∀ (x y : EuclideanSpace ℝ (Fin d)), ‖proj x - proj y‖ ≤ ‖x - y‖) →
    0 < σ_tilde →
      ∀ {m : ℕ} (φ φ' : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (s : Fin m → ℝ)
        (z₀ : ℝ) (P₀ Q₀ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))),
        MeasureTheory.IsProbabilityMeasure P₀ →
          MeasureTheory.IsProbabilityMeasure Q₀ →
            0 ≤ z₀ →
              DPTheory.Paper12.HasWInfCoupling P₀ Q₀ z₀ →
                (∀ (t : Fin m), 0 ≤ s t) →
                  (∀ (t : Fin m) (x y : EuclideanSpace ℝ (Fin d)), ‖φ t x - φ t y‖ ≤ ‖x - y‖) →
                    (∀ (t : Fin m) (x y : EuclideanSpace ℝ (Fin d)), ‖φ' t x - φ' t y‖ ≤ ‖x - y‖) →
                      (∀ (t : Fin m) (w : EuclideanSpace ℝ (Fin d)), ‖φ t w - φ' t w‖ ≤ s t) →
                        DPTheory.Paper12.PABIChainBound
                          (DPTheory.Paper12.noisyProjChain proj
                            (DPTheory.Paper12.isoGaussian d σ_tilde) φ P₀)
                          (DPTheory.Paper12.noisyProjChain proj
                            (DPTheory.Paper12.isoGaussian d σ_tilde) φ' Q₀)
                          z₀ σ_tilde s
```

### `DPTheory.Paper12.cyclicSensitivity` (`def`, L2527)

```lean
def DPTheory.Paper12.cyclicSensitivity :
(E n : ℕ) → ℕ → ℝ → Fin (E * n) → ℝ
:=
fun E n k s t => if ↑t % n = k - 1 then s else 0
```

### `DPTheory.Paper12.cyclicPayoffSchedule` (`def`, L2532)

```lean
def DPTheory.Paper12.cyclicPayoffSchedule :
(E n : ℕ) → ℕ → ℝ → Fin (E * n) → ℝ
:=
fun E n k s t =>
  if ↑t < k - 1 then 0 else if ↑t < (E - 1) * n + (k - 1) then s / ↑n else s / ↑(n - k + 1)
```

### `DPTheory.Paper12.bindChain` (`def`, L2913)

```lean
def DPTheory.Paper12.bindChain :
{α : Type u_1} →
  [inst : MeasurableSpace α] →
    (ℕ → α → MeasureTheory.Measure α) → ℕ → MeasureTheory.Measure α → MeasureTheory.Measure α
:=
fun {α} [MeasurableSpace α] K x x_1 =>
  Nat.brecOn (motive := fun x => MeasureTheory.Measure α → MeasureTheory.Measure α) x
    (DPTheory.Paper12.bindChain._f K) x_1
```

### `DPTheory.Paper12.linearSGDStepKernel` (`def`, L2931)

```lean
def DPTheory.Paper12.linearSGDStepKernel :
ℝ → ℝ → ℝ → ℝ → MeasureTheory.Measure ℝ
:=
fun η σ drift w => ProbabilityTheory.gaussianReal (w + drift) (NNReal.mk ((η * σ) ^ 2) ⋯)
```

### `DPTheory.Paper12.linearSGDVariance` (`def`, L2983)

```lean
def DPTheory.Paper12.linearSGDVariance :
ℕ → ℕ → ℝ → ℝ → NNReal
:=
fun E n η σ => NNReal.mk (↑E * ↑n * (η * σ) ^ 2) ⋯
```

### `DPTheory.Paper12.linearSGDChain` (`def`, L3003)

```lean
def DPTheory.Paper12.linearSGDChain :
{E n : ℕ} → (Fin E → Fin n) → ℝ → ℝ → ℝ → ℝ → ℝ → MeasureTheory.Measure ℝ
:=
fun {E n} v w₀ η L σ sgn =>
  DPTheory.Paper12.bindChain
    (fun t =>
      DPTheory.Paper12.linearSGDStepKernel η σ
        (if h : t / n < E then if t % n = ↑(v ⟨t / n, h⟩) then -(sgn * η * L) else 0 else 0))
    (E * n) (MeasureTheory.Measure.dirac w₀)
```

### `DPTheory.Paper12.uniformPayoffSchedule` (`def`, L3260)

```lean
def DPTheory.Paper12.uniformPayoffSchedule :
(M : ℕ) → ℝ → Fin M → ℝ
:=
fun M R x => R / ↑M
```

### `DPTheory.Paper12.thetaParam` (`def`, L3454)

```lean
def DPTheory.Paper12.thetaParam :
ℝ → ℝ → ℝ → ℝ → ℕ → ℝ
:=
fun R L η σ n => R * L / (η * ↑n * σ ^ 2)
```

### `DPTheory.Paper12.muEffSq` (`def`, L3458)

```lean
def DPTheory.Paper12.muEffSq :
ℝ → ℝ → ℕ → ℕ → ℕ → ℕ → ℝ
:=
fun L σ T M n r => if min T M ≥ r then 4 * L ^ 2 / σ ^ 2 * (min ↑T ↑M / ↑n ^ 2 + 1 / ↑r) else 0
```

### `DPTheory.Paper12.suffixCyclicSensitivity` (`def`, L3541)

```lean
def DPTheory.Paper12.suffixCyclicSensitivity :
ℕ → ℕ → ℕ → (m : ℕ) → ℝ → Fin m → ℝ
:=
fun E n k m s t => if (E * n - m + ↑t) % n = k - 1 then s else 0
```

### `DPTheory.Paper12.suffixPayoffSchedule` (`def`, L3546)

```lean
def DPTheory.Paper12.suffixPayoffSchedule :
ℕ → ℕ → ℕ → (m : ℕ) → ℝ → Fin m → ℝ
:=
fun _E n k m s =>
  have r := n - k + 1;
  if m < r then fun x => 0
  else
    have tLast := m - r;
    have q := tLast / n;
    have tFirst := tLast - q * n;
    fun t => if ↑t < tFirst then 0 else if ↑t < tLast then s / ↑n else s / ↑r
```

### `DPTheory.Paper12.gibbs1DDensity` (`def`, L3983)

```lean
def DPTheory.Paper12.gibbs1DDensity :
ℝ → ℝ → ℝ → ℝ
:=
fun R lam w => lam / (2 * Real.sinh (lam * R / 2)) * Real.exp (lam * w)
```

### `DPTheory.Paper12.gibbs1DMeasure` (`def`, L4032)

```lean
def DPTheory.Paper12.gibbs1DMeasure :
ℝ → ℝ → MeasureTheory.Measure ℝ
:=
fun R lam =>
  (MeasureTheory.volume.restrict (Set.Icc (-R / 2) (R / 2))).withDensity fun w =>
    ENNReal.ofReal (DPTheory.Paper12.gibbs1DDensity R lam w)
```

### `DPTheory.Paper12.alignedBlockSensitivity` (`def`, L5352)

```lean
def DPTheory.Paper12.alignedBlockSensitivity :
(B n : ℕ) → ℝ → Fin (B * n) → ℝ
:=
fun B n s t => if ↑t % n = 0 then s else 0
```

### `DPTheory.Paper12.prefixAlignedSensitivity` (`def`, L5471)

```lean
def DPTheory.Paper12.prefixAlignedSensitivity :
(e₀ n k : ℕ) → ℝ → Fin (e₀ * n + (k - 1)) → ℝ
:=
fun e₀ n k s t => if k - 1 ≤ ↑t ∧ (↑t - (k - 1)) % n = 0 then s else 0
```

### `DPTheory.Paper12.prefixAlignedPayoff` (`def`, L5477)

```lean
def DPTheory.Paper12.prefixAlignedPayoff :
(e₀ n k : ℕ) → ℝ → Fin (e₀ * n + (k - 1)) → ℝ
:=
fun e₀ n k s t => if ↑t < k - 1 then 0 else s / ↑n
```

### `DPTheory.Paper12.shuffledSensitivity` (`def`, L6233)

```lean
def DPTheory.Paper12.shuffledSensitivity :
{B n : ℕ} → (Fin B → Fin n) → ℝ → Fin (B * n) → ℝ
:=
fun {B n} v s t => if h : ↑t / n < B then if ↑t % n = ↑(v ⟨↑t / n, h⟩) then s else 0 else 0
```

### `DPTheory.Paper12.epochShiftedSchedule` (`def`, L6241)

```lean
def DPTheory.Paper12.epochShiftedSchedule :
{B n : ℕ} → 2 ≤ B → (Fin B → Fin n) → ℝ → Fin (B * n) → ℝ
:=
fun {B n} hB v s =>
  have tLast := (B - 1) * n + ↑(v ⟨B - 1, ⋯⟩);
  have rB := n - ↑(v ⟨B - 1, ⋯⟩);
  fun t => if ↑t < n then 0 else if ↑t < tLast then s / ↑n else s / ↑n + s / ↑rB
```

### `DPTheory.Paper12.harmonicNumber` (`def`, L6524)

```lean
def DPTheory.Paper12.harmonicNumber :
ℕ → ℝ
:=
fun n => ∑ r ∈ Finset.Icc 1 n, 1 / ↑r
```

### `DPTheory.Paper12.GeneratedPair` (`def`, L8167)

```lean
def DPTheory.Paper12.GeneratedPair :
{β : Type u_1} →
  [inst : MeasurableSpace β] →
    {m : ℕ} → MeasureTheory.Measure β → MeasureTheory.Measure β → ℝ → ℝ → (Fin m → ℝ) → Prop
:=
fun {β} [MeasurableSpace β] {m} P Q z σ s =>
  0 ≤ z ∧
    0 < σ ∧
      (∀ (t : Fin m), 0 ≤ s t) ∧
        ∃ d proj f g U V out,
          Measurable out ∧
            DPTheory.Paper12.HasWInfCoupling U V z ∧
              (∀ (x y : EuclideanSpace ℝ (Fin d)), ‖proj x - proj y‖ ≤ ‖x - y‖) ∧
                (∀ (t : Fin m) (x y : EuclideanSpace ℝ (Fin d)), ‖f t x - f t y‖ ≤ ‖x - y‖) ∧
                  (∀ (t : Fin m) (x y : EuclideanSpace ℝ (Fin d)), ‖g t x - g t y‖ ≤ ‖x - y‖) ∧
                    (∀ (t : Fin m) (x : EuclideanSpace ℝ (Fin d)), ‖f t x - g t x‖ ≤ s t) ∧
                      P =
                          MeasureTheory.Measure.map out
                            (DPTheory.Paper12.noisyProjChain proj (DPTheory.Paper12.isoGaussian d σ)
                              f U) ∧
                        Q =
                          MeasureTheory.Measure.map out
                            (DPTheory.Paper12.noisyProjChain proj (DPTheory.Paper12.isoGaussian d σ)
                              g V)
```

### `DPTheory.Paper12.doubleWell` (`def`, L8701)

```lean
def DPTheory.Paper12.doubleWell :
ℝ → ℝ → ℝ → ℝ
:=
fun β a w =>
  if |w| ≤ a then β * a ^ 2 / Real.pi ^ 2 * (1 + Real.cos (Real.pi * w / a))
  else β / 2 * (|w| - a) ^ 2
```

### `DPTheory.Paper12.doubleWellDeriv` (`def`, L8711)

```lean
def DPTheory.Paper12.doubleWellDeriv :
ℝ → ℝ → ℝ → ℝ
:=
fun β a w =>
  if |w| ≤ a then -(β * a / Real.pi) * Real.sin (Real.pi * w / a)
  else β * (w - if 0 ≤ w then a else -a)
```

### `DPTheory.Paper12.doubleWellDeriv2` (`def`, L8718)

```lean
def DPTheory.Paper12.doubleWellDeriv2 :
ℝ → ℝ → ℝ → ℝ
:=
fun β a w => if |w| ≤ a then -β * Real.cos (Real.pi * w / a) else β
```

### `DPTheory.Paper12.doubleWellGradMap` (`def`, L9025)

```lean
def DPTheory.Paper12.doubleWellGradMap :
ℝ → ℝ → ℝ → ℝ → ℝ
:=
fun β a η w => w - η * DPTheory.Paper12.doubleWellDeriv β a w
```

### `DPTheory.Paper12.stdNormalCDF` (`def`, L9181)

```lean
def DPTheory.Paper12.stdNormalCDF :
ℝ → ℝ
:=
fun z => ((ProbabilityTheory.gaussianReal 0 1) (Set.Iic z)).toReal
```

### `DPTheory.Paper12.erfReal` (`def`, L9185)

```lean
def DPTheory.Paper12.erfReal :
ℝ → ℝ
:=
fun z => 2 * DPTheory.Paper12.stdNormalCDF (√2 * z) - 1
```

### `DPTheory.Paper12.dwStepKernel` (`def`, L9364)

```lean
def DPTheory.Paper12.dwStepKernel :
ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → MeasureTheory.Measure ℝ
:=
fun β a η σ drift w =>
  ProbabilityTheory.gaussianReal (DPTheory.Paper12.doubleWellGradMap β a η w + drift)
    (NNReal.mk ((η * σ) ^ 2) ⋯)
```

### `DPTheory.Paper12.dwCyclicChain` (`def`, L9383)

```lean
def DPTheory.Paper12.dwCyclicChain :
ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ → ℕ → MeasureTheory.Measure ℝ
:=
fun β a η L σ n sgn x => Nat.brecOn x (DPTheory.Paper12.dwCyclicChain._f β a η L σ n sgn)
```

### `DPTheory.Paper12.dwAuxChain` (`def`, L9393)

```lean
def DPTheory.Paper12.dwAuxChain :
ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → MeasureTheory.Measure ℝ
:=
fun β a η L σ x => Nat.brecOn x (DPTheory.Paper12.dwAuxChain._f β a η L σ)
```

### `DPTheory.Paper12.StochDom` (`def`, L9474)

```lean
def DPTheory.Paper12.StochDom :
MeasureTheory.Measure ℝ → MeasureTheory.Measure ℝ → Prop
:=
fun μ ν => ∀ (A : Set ℝ), IsUpperSet A → MeasurableSet A → μ A ≤ ν A
```

### `DPTheory.Paper12.PosOddDom` (`def`, L9547)

```lean
def DPTheory.Paper12.PosOddDom :
MeasureTheory.Measure ℝ → Prop
:=
fun μ => ∀ (A : Set ℝ), MeasurableSet A → A ⊆ Set.Ioi 0 → μ (Neg.neg ⁻¹' A) ≤ μ A
```

### `DPTheory.Paper12.quinticSmoother` (`def`, L10170)

```lean
def DPTheory.Paper12.quinticSmoother :
ℝ → ℝ
:=
fun u => 10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5
```

### `DPTheory.Paper12.quinticSmootherDeriv` (`def`, L10174)

```lean
def DPTheory.Paper12.quinticSmootherDeriv :
ℝ → ℝ
:=
fun u => 30 * u ^ 2 * (1 - u) ^ 2
```

### `DPTheory.Paper12.quinticSmootherDeriv2` (`def`, L10178)

```lean
def DPTheory.Paper12.quinticSmootherDeriv2 :
ℝ → ℝ
:=
fun u => 60 * u * (1 - u) * (1 - 2 * u)
```

### `DPTheory.Paper12.quinticSmootherClamped` (`def`, L10415)

```lean
def DPTheory.Paper12.quinticSmootherClamped :
ℝ → ℝ
:=
fun u => if u ≤ 0 then 0 else if u ≤ 1 then DPTheory.Paper12.quinticSmoother u else 1
```

### `DPTheory.Paper12.quinticSmootherClampedDeriv` (`def`, L10420)

```lean
def DPTheory.Paper12.quinticSmootherClampedDeriv :
ℝ → ℝ
:=
fun u => if u ≤ 0 then 0 else if u ≤ 1 then DPTheory.Paper12.quinticSmootherDeriv u else 0
```

### `DPTheory.Paper12.quinticSmootherClampedDeriv2` (`def`, L10424)

```lean
def DPTheory.Paper12.quinticSmootherClampedDeriv2 :
ℝ → ℝ
:=
fun u => if u ≤ 0 then 0 else if u ≤ 1 then DPTheory.Paper12.quinticSmootherDeriv2 u else 0
```

### `DPTheory.Paper12.quinticSmootherIntegral` (`def`, L10428)

```lean
def DPTheory.Paper12.quinticSmootherIntegral :
ℝ → ℝ
:=
fun u => if u ≤ 0 then 0 else if u ≤ 1 then 5 / 2 * u ^ 4 - 3 * u ^ 5 + u ^ 6 else u - 1 / 2
```

### `DPTheory.Paper12.clockPotentialDeriv` (`def`, L10435)

```lean
def DPTheory.Paper12.clockPotentialDeriv :
ℕ → ℝ → ℝ → ℝ → ℝ → ℝ
:=
fun K β D_c v_clk c =>
  have cmin := -0.5 * D_c;
  have cmax := (↑K + 0.5) * D_c;
  if c < cmin then -v_clk - β * D_c * DPTheory.Paper12.quinticSmootherIntegral ((cmin - c) / D_c)
  else
    if c ≤ cmax then -v_clk
    else -v_clk + β * D_c * DPTheory.Paper12.quinticSmootherIntegral ((c - cmax) / D_c)
```

### `DPTheory.Paper12.clockWindow` (`def`, L10444)

```lean
def DPTheory.Paper12.clockWindow :
ℝ → ℕ → ℝ → ℝ
:=
fun D_c j c =>
  1 - DPTheory.Paper12.quinticSmootherClamped ((|c - ↑j * D_c| - 0.30 * D_c) / (0.15 * D_c))
```

### `DPTheory.Paper12.clockWindowDeriv` (`def`, L10448)

```lean
def DPTheory.Paper12.clockWindowDeriv :
ℝ → ℕ → ℝ → ℝ
:=
fun D_c j c =>
  have sgn := if ↑j * D_c ≤ c then 1 else -1;
  -(sgn / (0.15 * D_c)) *
    DPTheory.Paper12.quinticSmootherClampedDeriv ((|c - ↑j * D_c| - 0.30 * D_c) / (0.15 * D_c))
```

### `DPTheory.Paper12.clockWindowDeriv2` (`def`, L10454)

```lean
def DPTheory.Paper12.clockWindowDeriv2 :
ℝ → ℕ → ℝ → ℝ
:=
fun D_c j c =>
  -(1 / (0.15 * D_c) ^ 2) *
    DPTheory.Paper12.quinticSmootherClampedDeriv2 ((|c - ↑j * D_c| - 0.30 * D_c) / (0.15 * D_c))
```

### `DPTheory.Paper12.clockResetDeltaVDeriv` (`def`, L10459)

```lean
def DPTheory.Paper12.clockResetDeltaVDeriv :
ℝ → ℝ → ℝ → ℝ
:=
fun β r_w y =>
  if |y| ≤ 2 * r_w then 2 * β * y - DPTheory.Paper12.doubleWellDeriv β r_w y
  else
    if |y| ≤ 5 * r_w then
      have t := (|y| - 2 * r_w) / (3 * r_w);
      (if 0 ≤ y then 1 else -1) * β * r_w * (3 + 3 * t - 15 * t ^ 2 + 9 * t ^ 3)
    else 0
```

### `DPTheory.Paper12.clockTiltTauDeriv` (`def`, L10470)

```lean
def DPTheory.Paper12.clockTiltTauDeriv :
ℝ → ℝ → ℝ
:=
fun r_w y =>
  if |y| ≤ 2 * r_w then 1
  else
    if |y| ≤ 4 * r_w then 1 - DPTheory.Paper12.quinticSmoother ((|y| - 2 * r_w) / (2 * r_w)) else 0
```

### `DPTheory.Paper12.clockTiltTau` (`def`, L10478)

```lean
def DPTheory.Paper12.clockTiltTau :
ℝ → ℝ → ℝ
:=
fun r_w y =>
  if |y| ≤ 2 * r_w then y
  else
    if |y| ≤ 4 * r_w then
      have u := (|y| - 2 * r_w) / (2 * r_w);
      (if 0 ≤ y then 1 else -1) *
        (2 * r_w + 2 * r_w * (u - DPTheory.Paper12.quinticSmootherIntegral u))
    else (if 0 ≤ y then 1 else -1) * (3 * r_w)
```

### `DPTheory.Paper12.clockResetDeltaV` (`def`, L10488)

```lean
def DPTheory.Paper12.clockResetDeltaV :
ℝ → ℝ → ℝ → ℝ
:=
fun β r_w y =>
  if |y| ≤ 2 * r_w then β * y ^ 2 - DPTheory.Paper12.doubleWell β r_w y
  else
    if |y| ≤ 5 * r_w then
      have t := (|y| - 2 * r_w) / (3 * r_w);
      7 / 2 * β * r_w ^ 2 + 3 * β * r_w ^ 2 * (3 * t + 3 / 2 * t ^ 2 - 5 * t ^ 3 + 9 / 4 * t ^ 4)
    else 35 / 4 * β * r_w ^ 2
```

### `DPTheory.Paper12.clockLockedGradBase` (`def`, L10497)

```lean
def DPTheory.Paper12.clockLockedGradBase :
{K : ℕ} → ℝ → ℝ → ℝ → ℝ → ℝ × (Fin K → ℝ) → ℝ × (Fin K → ℝ)
:=
fun {K} β r_w D_c v_clk w =>
  (DPTheory.Paper12.clockPotentialDeriv K β D_c v_clk w.1, fun j =>
    DPTheory.Paper12.doubleWellDeriv β r_w (w.2 j))
```

### `DPTheory.Paper12.clockLockedGradZ1` (`def`, L10503)

```lean
def DPTheory.Paper12.clockLockedGradZ1 :
{K : ℕ} → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ × (Fin K → ℝ) → ℝ × (Fin K → ℝ)
:=
fun {K} β r_w D_c v_clk L sgn w =>
  (DPTheory.Paper12.clockPotentialDeriv K β D_c v_clk w.1 +
      ∑ j,
        DPTheory.Paper12.clockWindowDeriv D_c (↑j) w.1 *
          (DPTheory.Paper12.clockResetDeltaV β r_w (w.2 j) +
            sgn * L * DPTheory.Paper12.clockTiltTau r_w (w.2 j)),
    fun j =>
    DPTheory.Paper12.doubleWellDeriv β r_w (w.2 j) +
      DPTheory.Paper12.clockWindow D_c (↑j) w.1 *
        (DPTheory.Paper12.clockResetDeltaVDeriv β r_w (w.2 j) +
          sgn * L * DPTheory.Paper12.clockTiltTauDeriv r_w (w.2 j)))
```

### `DPTheory.Paper12.clockLockedDissipativityB` (`def`, L11015)

```lean
def DPTheory.Paper12.clockLockedDissipativityB :
ℕ → ℝ → ℝ → ℝ → ℝ → ℝ
:=
fun K β r_w D_c v_clk =>
  have M_c := (↑K + 1.5) * D_c;
  have B_clk :=
    β / 2 * M_c ^ 2 + (|v_clk| + β * M_c) * M_c + (|v_clk| + β * (↑K + 1) * D_c) ^ 2 / (2 * β);
  B_clk + ↑K * (β * r_w ^ 2 / 2) + 4.17 * β * r_w * (M_c + 5 * r_w)
```

### `DPTheory.Paper12.quinticSmootherDoubleIntegral` (`def`, L11472)

```lean
def DPTheory.Paper12.quinticSmootherDoubleIntegral :
ℝ → ℝ
:=
fun u =>
  if u ≤ 0 then 0
  else
    if u ≤ 1 then 1 / 2 * u ^ 5 - 1 / 2 * u ^ 6 + 1 / 7 * u ^ 7
    else 1 / 2 * u ^ 2 - 1 / 2 * u + 1 / 7
```

### `DPTheory.Paper12.clockPotential` (`def`, L11479)

```lean
def DPTheory.Paper12.clockPotential :
ℕ → ℝ → ℝ → ℝ → ℝ → ℝ
:=
fun K β D_c v_clk c =>
  have cmin := -0.5 * D_c;
  have cmax := (↑K + 0.5) * D_c;
  if c < cmin then
    -v_clk * c + β * D_c ^ 2 * DPTheory.Paper12.quinticSmootherDoubleIntegral ((cmin - c) / D_c)
  else
    if c ≤ cmax then -v_clk * c
    else
      -v_clk * c + β * D_c ^ 2 * DPTheory.Paper12.quinticSmootherDoubleIntegral ((c - cmax) / D_c)
```

### `DPTheory.Paper12.clockPotentialDeriv2` (`def`, L11488)

```lean
def DPTheory.Paper12.clockPotentialDeriv2 :
ℕ → ℝ → ℝ → ℝ → ℝ
:=
fun K β D_c c =>
  have cmin := -0.5 * D_c;
  have cmax := (↑K + 0.5) * D_c;
  if c < cmin then β * DPTheory.Paper12.quinticSmootherClamped ((cmin - c) / D_c)
  else if c ≤ cmax then 0 else β * DPTheory.Paper12.quinticSmootherClamped ((c - cmax) / D_c)
```

### `DPTheory.Paper12.clockResetDeltaVDeriv2` (`def`, L11496)

```lean
def DPTheory.Paper12.clockResetDeltaVDeriv2 :
ℝ → ℝ → ℝ → ℝ
:=
fun β r_w y =>
  if |y| ≤ 2 * r_w then 2 * β - DPTheory.Paper12.doubleWellDeriv2 β r_w y
  else
    if |y| ≤ 5 * r_w then
      have t := (|y| - 2 * r_w) / (3 * r_w);
      β * (1 - 10 * t + 9 * t ^ 2)
    else 0
```

### `DPTheory.Paper12.clockTiltTauDeriv2` (`def`, L11505)

```lean
def DPTheory.Paper12.clockTiltTauDeriv2 :
ℝ → ℝ → ℝ
:=
fun r_w y =>
  if |y| ≤ 2 * r_w then 0
  else
    if |y| ≤ 4 * r_w then
      (-if 0 ≤ y then 1 else -1) / (2 * r_w) *
        DPTheory.Paper12.quinticSmootherDeriv ((|y| - 2 * r_w) / (2 * r_w))
    else 0
```

### `DPTheory.Paper12.ClockDomain` (`abbrev`, L12474)

```lean
abbrev DPTheory.Paper12.ClockDomain :
ℕ → Type
:=
fun K => WithLp 2 (ℝ × EuclideanSpace ℝ (Fin K))
```

### `DPTheory.Paper12.clkProjC` (`def`, L12477)

```lean
def DPTheory.Paper12.clkProjC :
(K : ℕ) → DPTheory.Paper12.ClockDomain K →L[ℝ] ℝ
:=
fun K =>
  ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin K)) ∘SL
    LinearMap.toContinuousLinearMap ↑(WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin K)))
```

### `DPTheory.Paper12.clkProjY` (`def`, L12481)

```lean
def DPTheory.Paper12.clkProjY :
(K : ℕ) → Fin K → DPTheory.Paper12.ClockDomain K →L[ℝ] ℝ
:=
fun K j =>
  EuclideanSpace.proj j ∘SL
    ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin K)) ∘SL
      LinearMap.toContinuousLinearMap ↑(WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin K)))
```

### `DPTheory.Paper12.clkInjC` (`def`, L12486)

```lean
def DPTheory.Paper12.clkInjC :
(K : ℕ) → ℝ →L[ℝ] DPTheory.Paper12.ClockDomain K
:=
fun K =>
  LinearMap.toContinuousLinearMap ↑(WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin K))).symm ∘SL
    ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ (Fin K))
```

### `DPTheory.Paper12.clkInjY` (`def`, L12490)

```lean
def DPTheory.Paper12.clkInjY :
(K : ℕ) → Fin K → ℝ →L[ℝ] DPTheory.Paper12.ClockDomain K
:=
fun K j =>
  LinearMap.toContinuousLinearMap ↑(WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin K))).symm ∘SL
    ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin K)) ∘SL
      LinearMap.toContinuousLinearMap ↑(WithLp.linearEquiv 2 ℝ (Fin K → ℝ)).symm ∘SL
        ContinuousLinearMap.single ℝ (fun x => ℝ) j
```

### `DPTheory.Paper12.clockLockedBasePotential` (`def`, L12544)

```lean
def DPTheory.Paper12.clockLockedBasePotential :
{K : ℕ} → ℝ → ℝ → ℝ → ℝ → DPTheory.Paper12.ClockDomain K → ℝ
:=
fun {K} β r_w D_c v_clk w =>
  DPTheory.Paper12.clockPotential K β D_c v_clk w.ofLp.1 +
    ∑ j, DPTheory.Paper12.doubleWell β r_w (w.ofLp.2.ofLp j)
```

### `DPTheory.Paper12.clockLockedZ1Potential` (`def`, L12550)

```lean
def DPTheory.Paper12.clockLockedZ1Potential :
{K : ℕ} → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → DPTheory.Paper12.ClockDomain K → ℝ
:=
fun {K} β r_w D_c v_clk L sgn w =>
  DPTheory.Paper12.clockPotential K β D_c v_clk w.ofLp.1 +
    ∑ j,
      (DPTheory.Paper12.doubleWell β r_w (w.ofLp.2.ofLp j) +
        DPTheory.Paper12.clockWindow D_c (↑j) w.ofLp.1 *
          (DPTheory.Paper12.clockResetDeltaV β r_w (w.ofLp.2.ofLp j) +
            sgn * L * DPTheory.Paper12.clockTiltTau r_w (w.ofLp.2.ofLp j)))
```

### `DPTheory.Paper12.clockLockedGradBaseL2` (`def`, L12559)

```lean
def DPTheory.Paper12.clockLockedGradBaseL2 :
{K : ℕ} → ℝ → ℝ → ℝ → ℝ → DPTheory.Paper12.ClockDomain K → DPTheory.Paper12.ClockDomain K
:=
fun {K} β r_w D_c v_clk w =>
  have g := DPTheory.Paper12.clockLockedGradBase β r_w D_c v_clk (w.ofLp.1, w.ofLp.2.ofLp);
  WithLp.toLp 2 (g.1, WithLp.toLp 2 g.2)
```

### `DPTheory.Paper12.clockLockedGradZ1L2` (`def`, L12564)

```lean
def DPTheory.Paper12.clockLockedGradZ1L2 :
{K : ℕ} → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → DPTheory.Paper12.ClockDomain K → DPTheory.Paper12.ClockDomain K
:=
fun {K} β r_w D_c v_clk L sgn w =>
  have g := DPTheory.Paper12.clockLockedGradZ1 β r_w D_c v_clk L sgn (w.ofLp.1, w.ofLp.2.ofLp);
  WithLp.toLp 2 (g.1, WithLp.toLp 2 g.2)
```

### `DPTheory.Paper12.clockLockedHessBaseL2` (`def`, L12569)

```lean
def DPTheory.Paper12.clockLockedHessBaseL2 :
{K : ℕ} →
  ℝ →
    ℝ →
      ℝ →
        DPTheory.Paper12.ClockDomain K →
          DPTheory.Paper12.ClockDomain K →L[ℝ] DPTheory.Paper12.ClockDomain K
:=
fun {K} β r_w D_c w =>
  DPTheory.Paper12.clockPotentialDeriv2 K β D_c w.ofLp.1 •
      DPTheory.Paper12.clkInjC K ∘SL DPTheory.Paper12.clkProjC K +
    ∑ j,
      DPTheory.Paper12.doubleWellDeriv2 β r_w (w.ofLp.2.ofLp j) •
        DPTheory.Paper12.clkInjY K j ∘SL DPTheory.Paper12.clkProjY K j
```

### `DPTheory.Paper12.clockLockedHessZ1L2` (`def`, L12575)

```lean
def DPTheory.Paper12.clockLockedHessZ1L2 :
{K : ℕ} →
  ℝ →
    ℝ →
      ℝ →
        ℝ →
          ℝ →
            DPTheory.Paper12.ClockDomain K →
              DPTheory.Paper12.ClockDomain K →L[ℝ] DPTheory.Paper12.ClockDomain K
:=
fun {K} β r_w D_c L sgn w =>
  have c := w.ofLp.1;
  have y := w.ofLp.2.ofLp;
  (DPTheory.Paper12.clockPotentialDeriv2 K β D_c c +
        ∑ j,
          DPTheory.Paper12.clockWindowDeriv2 D_c (↑j) c *
            (DPTheory.Paper12.clockResetDeltaV β r_w (y j) +
              sgn * L * DPTheory.Paper12.clockTiltTau r_w (y j))) •
      DPTheory.Paper12.clkInjC K ∘SL DPTheory.Paper12.clkProjC K +
    ∑ j,
      ((DPTheory.Paper12.clockWindowDeriv D_c (↑j) c *
              (DPTheory.Paper12.clockResetDeltaVDeriv β r_w (y j) +
                sgn * L * DPTheory.Paper12.clockTiltTauDeriv r_w (y j))) •
            DPTheory.Paper12.clkInjC K ∘SL DPTheory.Paper12.clkProjY K j +
          (DPTheory.Paper12.clockWindowDeriv D_c (↑j) c *
              (DPTheory.Paper12.clockResetDeltaVDeriv β r_w (y j) +
                sgn * L * DPTheory.Paper12.clockTiltTauDeriv r_w (y j))) •
            DPTheory.Paper12.clkInjY K j ∘SL DPTheory.Paper12.clkProjC K +
        (DPTheory.Paper12.doubleWellDeriv2 β r_w (y j) +
            DPTheory.Paper12.clockWindow D_c (↑j) c *
              (DPTheory.Paper12.clockResetDeltaVDeriv2 β r_w (y j) +
                sgn * L * DPTheory.Paper12.clockTiltTauDeriv2 r_w (y j))) •
          DPTheory.Paper12.clkInjY K j ∘SL DPTheory.Paper12.clkProjY K j)
```

### `DPTheory.Paper12.radSum` (`def`, L13174)

```lean
def DPTheory.Paper12.radSum :
{E : ℕ} → (Fin E → Bool) → ℝ
:=
fun {E} b => ∑ j, if b j = true then 1 else -1
```

### `DPTheory.Paper12.bitWeight` (`def`, L13178)

```lean
def DPTheory.Paper12.bitWeight :
ℝ → Bool → ℝ
:=
fun p b => if b = true then p else 1 - p
```

### `DPTheory.Paper12.bernVecWeight` (`def`, L13182)

```lean
def DPTheory.Paper12.bernVecWeight :
{E : ℕ} → ℝ → (Fin E → Bool) → ℝ
:=
fun {E} p b => ∏ j, DPTheory.Paper12.bitWeight p (b j)
```

### `DPTheory.Paper12.bernVecMeasure` (`def`, L13196)

```lean
def DPTheory.Paper12.bernVecMeasure :
(E : ℕ) → ℝ → MeasureTheory.Measure (Fin E → Bool)
:=
fun E p => ∑ b, ENNReal.ofReal (DPTheory.Paper12.bernVecWeight p b) • MeasureTheory.Measure.dirac b
```

### `DPTheory.Paper12.clockLockedUniformDelta0` (`def`, L13548)

```lean
def DPTheory.Paper12.clockLockedUniformDelta0 :
ℕ → ℝ → ℝ
:=
fun K Δ₀ => 1 / 40 * min 1 (Δ₀ / (4 * √3)) / (1 + Real.exp (Δ₀ * √↑K / (4 * √3)))
```

### `DPTheory.Paper12.heteroBernVecWeight` (`def`, L13807)

```lean
def DPTheory.Paper12.heteroBernVecWeight :
{E : ℕ} → (Fin E → ℝ) → (Fin E → Bool) → ℝ
:=
fun {E} p b => ∏ j, DPTheory.Paper12.bitWeight (p j) (b j)
```

### `DPTheory.Paper12.heteroBernVecMeasure` (`def`, L13823)

```lean
def DPTheory.Paper12.heteroBernVecMeasure :
{E : ℕ} → (Fin E → ℝ) → MeasureTheory.Measure (Fin E → Bool)
:=
fun {E} p =>
  ∑ b, ENNReal.ofReal (DPTheory.Paper12.heteroBernVecWeight p b) • MeasureTheory.Measure.dirac b
```

### `DPTheory.Paper12.bscBitWeight` (`def`, L13841)

```lean
def DPTheory.Paper12.bscBitWeight :
ℝ → Bool → Bool → ℝ
:=
fun q b b' => if b' = b then 1 - q else q
```

### `DPTheory.Paper12.bscProdWeight` (`def`, L13844)

```lean
def DPTheory.Paper12.bscProdWeight :
{E : ℕ} → (Fin E → ℝ) → (Fin E → Bool) → (Fin E → Bool) → ℝ
:=
fun {E} q b b' => ∏ j, DPTheory.Paper12.bscBitWeight (q j) (b j) (b' j)
```

### `DPTheory.Paper12.bscProdKernel` (`def`, L13848)

```lean
def DPTheory.Paper12.bscProdKernel :
{E : ℕ} → (Fin E → ℝ) → (Fin E → Bool) → MeasureTheory.Measure (Fin E → Bool)
:=
fun {E} q b =>
  ∑ b', ENNReal.ofReal (DPTheory.Paper12.bscProdWeight q b b') • MeasureTheory.Measure.dirac b'
```

### `DPTheory.Paper12.entropicNeckH` (`def`, L14287)

```lean
def DPTheory.Paper12.entropicNeckH :
ℝ → ℝ → ℝ
:=
fun s x => Real.exp (-x ^ 2 / (2 * s ^ 2))
```

### `DPTheory.Paper12.entropicNeckPsi` (`def`, L14291)

```lean
def DPTheory.Paper12.entropicNeckPsi :
ℝ → ℝ → ℝ
:=
fun ρ u => ρ ^ 2 * u / (ρ ^ 2 + u)
```

### `DPTheory.Paper12.entropicNeckF0` (`def`, L14295)

```lean
def DPTheory.Paper12.entropicNeckF0 :
{m : ℕ} → ℝ → ℝ → EuclideanSpace ℝ (Fin m) → ℝ
:=
fun {m} s x y =>
  1 / 2 * ‖y‖ ^ 2 + 1 / 2000 * x ^ 2 +
    3 / 2 * DPTheory.Paper12.entropicNeckH s x * DPTheory.Paper12.entropicNeckPsi (s / 4) (‖y‖ ^ 2)
```

### `DPTheory.Paper12.entropicNeckF1` (`def`, L14301)

```lean
def DPTheory.Paper12.entropicNeckF1 :
{m : ℕ} → ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin m) → ℝ
:=
fun {m} s sgn x y =>
  1 / 8 * (1 + sgn * Real.tanh (x / s)) * DPTheory.Paper12.entropicNeckPsi (s / 4) (‖y‖ ^ 2)
```

### `DPTheory.Paper12.entropicNeckF0GradX` (`def`, L14306)

```lean
def DPTheory.Paper12.entropicNeckF0GradX :
{m : ℕ} → ℝ → ℝ → EuclideanSpace ℝ (Fin m) → ℝ
:=
fun {m} s x y =>
  1 / 1000 * x -
    3 / 2 * (x / s ^ 2) * DPTheory.Paper12.entropicNeckH s x *
      DPTheory.Paper12.entropicNeckPsi (s / 4) (‖y‖ ^ 2)
```

### `DPTheory.Paper12.entropicNeckF0GradY` (`def`, L14310)

```lean
def DPTheory.Paper12.entropicNeckF0GradY :
{m : ℕ} → ℝ → ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)
:=
fun {m} s x y =>
  have ρ := s / 4;
  (1 + 3 * DPTheory.Paper12.entropicNeckH s x * (ρ ^ 2 / (ρ ^ 2 + ‖y‖ ^ 2)) ^ 2) • y
```

### `DPTheory.Paper12.entropicNeckF1GradX` (`def`, L14316)

```lean
def DPTheory.Paper12.entropicNeckF1GradX :
{m : ℕ} → ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin m) → ℝ
:=
fun {m} s sgn x y =>
  sgn / (8 * s) * (1 / Real.cosh (x / s) ^ 2) * DPTheory.Paper12.entropicNeckPsi (s / 4) (‖y‖ ^ 2)
```

### `DPTheory.Paper12.entropicNeckF1GradY` (`def`, L14320)

```lean
def DPTheory.Paper12.entropicNeckF1GradY :
{m : ℕ} → ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)
:=
fun {m} s sgn x y =>
  have ρ := s / 4;
  (1 / 4 * (1 + sgn * Real.tanh (x / s)) * (ρ ^ 2 / (ρ ^ 2 + ‖y‖ ^ 2)) ^ 2) • y
```

### `DPTheory.Paper12.EntropicDomain` (`abbrev`, L14955)

```lean
abbrev DPTheory.Paper12.EntropicDomain :
ℕ → Type
:=
fun m => WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))
```

### `DPTheory.Paper12.entropicF0L2` (`def`, L14958)

```lean
def DPTheory.Paper12.entropicF0L2 :
{m : ℕ} → ℝ → DPTheory.Paper12.EntropicDomain m → ℝ
:=
fun {m} s p => DPTheory.Paper12.entropicNeckF0 s p.ofLp.1 p.ofLp.2
```

### `DPTheory.Paper12.entropicF0GradL2` (`def`, L14962)

```lean
def DPTheory.Paper12.entropicF0GradL2 :
{m : ℕ} → ℝ → DPTheory.Paper12.EntropicDomain m → DPTheory.Paper12.EntropicDomain m
:=
fun {m} s p =>
  WithLp.toLp 2
    (DPTheory.Paper12.entropicNeckF0GradX s p.ofLp.1 p.ofLp.2,
      DPTheory.Paper12.entropicNeckF0GradY s p.ofLp.1 p.ofLp.2)
```

### `DPTheory.Paper12.entropicF1L2` (`def`, L14967)

```lean
def DPTheory.Paper12.entropicF1L2 :
{m : ℕ} → ℝ → ℝ → DPTheory.Paper12.EntropicDomain m → ℝ
:=
fun {m} s sgn p => DPTheory.Paper12.entropicNeckF1 s sgn p.ofLp.1 p.ofLp.2
```

### `DPTheory.Paper12.entropicF1GradL2` (`def`, L14971)

```lean
def DPTheory.Paper12.entropicF1GradL2 :
{m : ℕ} → ℝ → ℝ → DPTheory.Paper12.EntropicDomain m → DPTheory.Paper12.EntropicDomain m
:=
fun {m} s sgn p =>
  WithLp.toLp 2
    (DPTheory.Paper12.entropicNeckF1GradX s sgn p.ofLp.1 p.ofLp.2,
      DPTheory.Paper12.entropicNeckF1GradY s sgn p.ofLp.1 p.ofLp.2)
```

### `DPTheory.Paper12.projX` (`def`, L14988)

```lean
def DPTheory.Paper12.projX :
(m : ℕ) → DPTheory.Paper12.EntropicDomain m →L[ℝ] ℝ
:=
fun m =>
  ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin m)) ∘SL
    LinearMap.toContinuousLinearMap ↑(WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin m)))
```

### `DPTheory.Paper12.projY` (`def`, L14993)

```lean
def DPTheory.Paper12.projY :
(m : ℕ) → DPTheory.Paper12.EntropicDomain m →L[ℝ] EuclideanSpace ℝ (Fin m)
:=
fun m =>
  ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin m)) ∘SL
    LinearMap.toContinuousLinearMap ↑(WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin m)))
```

### `DPTheory.Paper12.injX` (`def`, L14997)

```lean
def DPTheory.Paper12.injX :
(m : ℕ) → ℝ →L[ℝ] DPTheory.Paper12.EntropicDomain m
:=
fun m =>
  LinearMap.toContinuousLinearMap ↑(WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin m))).symm ∘SL
    ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ (Fin m))
```

### `DPTheory.Paper12.injY` (`def`, L15002)

```lean
def DPTheory.Paper12.injY :
(m : ℕ) → EuclideanSpace ℝ (Fin m) →L[ℝ] DPTheory.Paper12.EntropicDomain m
:=
fun m =>
  LinearMap.toContinuousLinearMap ↑(WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin m))).symm ∘SL
    ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin m))
```

### `DPTheory.Paper12.entropicF0Hess` (`def`, L15424)

```lean
def DPTheory.Paper12.entropicF0Hess :
{m : ℕ} →
  ℝ →
    DPTheory.Paper12.EntropicDomain m →
      DPTheory.Paper12.EntropicDomain m →L[ℝ] DPTheory.Paper12.EntropicDomain m
:=
fun {m} s p =>
  have x := p.ofLp.1;
  have y := p.ofLp.2;
  have ρ := s / 4;
  have h := DPTheory.Paper12.entropicNeckH s x;
  have d := ρ ^ 2 + ‖y‖ ^ 2;
  have axx :=
    1 / 1000 +
      3 / 2 * ((x ^ 2 / s ^ 2 - 1) / s ^ 2) * h * DPTheory.Paper12.entropicNeckPsi ρ (‖y‖ ^ 2);
  have csc := -(3 * (x / s ^ 2) * h * ρ ^ 4 / d ^ 2);
  have ltan := 1 + 3 * h * ρ ^ 4 / d ^ 2;
  have radC := -(12 * h * ρ ^ 4 / d ^ 3);
  DPTheory.Paper12.injX m ∘SL
      (axx • DPTheory.Paper12.projX m + csc • (innerSL ℝ) y ∘SL DPTheory.Paper12.projY m) +
    DPTheory.Paper12.injY m ∘SL
      (csc • (DPTheory.Paper12.projX m).smulRight y + ltan • DPTheory.Paper12.projY m +
        radC • ((innerSL ℝ) y ∘SL DPTheory.Paper12.projY m).smulRight y)
```

### `DPTheory.Paper12.entropicF1Hess` (`def`, L15713)

```lean
def DPTheory.Paper12.entropicF1Hess :
{m : ℕ} →
  ℝ →
    ℝ →
      DPTheory.Paper12.EntropicDomain m →
        DPTheory.Paper12.EntropicDomain m →L[ℝ] DPTheory.Paper12.EntropicDomain m
:=
fun {m} s sgn p =>
  have x := p.ofLp.1;
  have y := p.ofLp.2;
  have ρ := s / 4;
  have d := ρ ^ 2 + ‖y‖ ^ 2;
  have sech2 := 1 / Real.cosh (x / s) ^ 2;
  have axx :=
    -(sgn / (4 * s ^ 2)) * Real.tanh (x / s) * sech2 * DPTheory.Paper12.entropicNeckPsi ρ (‖y‖ ^ 2);
  have csc := sgn / (4 * s) * sech2 * ρ ^ 4 / d ^ 2;
  have ltan := 1 / 4 * (1 + sgn * Real.tanh (x / s)) * ρ ^ 4 / d ^ 2;
  have radC := -((1 + sgn * Real.tanh (x / s)) * ρ ^ 4 / d ^ 3);
  DPTheory.Paper12.injX m ∘SL
      (axx • DPTheory.Paper12.projX m + csc • (innerSL ℝ) y ∘SL DPTheory.Paper12.projY m) +
    DPTheory.Paper12.injY m ∘SL
      (csc • (DPTheory.Paper12.projX m).smulRight y + ltan • DPTheory.Paper12.projY m +
        radC • ((innerSL ℝ) y ∘SL DPTheory.Paper12.projY m).smulRight y)
```

### `DPTheory.Paper12.entropicBaseVol` (`def`, L17045)

```lean
def DPTheory.Paper12.entropicBaseVol :
(m : ℕ) → MeasureTheory.Measure (DPTheory.Paper12.EntropicDomain m)
:=
fun m =>
  MeasureTheory.Measure.map (⇑(MeasurableEquiv.toLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))
    (MeasureTheory.volume.prod MeasureTheory.volume)
```

### `DPTheory.Paper12.reflectX` (`def`, L17050)

```lean
def DPTheory.Paper12.reflectX :
{m : ℕ} → DPTheory.Paper12.EntropicDomain m → DPTheory.Paper12.EntropicDomain m
:=
fun {m} p => WithLp.toLp 2 (-p.ofLp.1, p.ofLp.2)
```

### `DPTheory.Paper12.entropicGibbs0Weight` (`def`, L17084)

```lean
def DPTheory.Paper12.entropicGibbs0Weight :
(m : ℕ) → ℝ → DPTheory.Paper12.EntropicDomain m → ℝ
:=
fun m s p => Real.exp (-DPTheory.Paper12.entropicF0L2 s p / ((s / 4) ^ 2 / (10 * ↑m)))
```

### `DPTheory.Paper12.entropicGibbs0Z` (`def`, L17088)

```lean
def DPTheory.Paper12.entropicGibbs0Z :
ℕ → ℝ → ENNReal
:=
fun m s =>
  ∫⁻ (p : DPTheory.Paper12.EntropicDomain m),
    ENNReal.ofReal (DPTheory.Paper12.entropicGibbs0Weight m s p) ∂DPTheory.Paper12.entropicBaseVol m
```

### `DPTheory.Paper12.entropicNeckGibbs0` (`def`, L17092)

```lean
def DPTheory.Paper12.entropicNeckGibbs0 :
(m : ℕ) → ℝ → MeasureTheory.Measure (DPTheory.Paper12.EntropicDomain m)
:=
fun m s =>
  (DPTheory.Paper12.entropicGibbs0Z m s)⁻¹ •
    (DPTheory.Paper12.entropicBaseVol m).withDensity fun p =>
      ENNReal.ofReal (DPTheory.Paper12.entropicGibbs0Weight m s p)
```

### `DPTheory.Paper12.entropicGibbsPertWeight` (`def`, L17098)

```lean
def DPTheory.Paper12.entropicGibbsPertWeight :
(m : ℕ) → ℕ → ℝ → ℝ → DPTheory.Paper12.EntropicDomain m → ℝ
:=
fun m n s sgn p =>
  Real.exp
    (-(DPTheory.Paper12.entropicF0L2 s p + 1 / ↑n * DPTheory.Paper12.entropicF1L2 s sgn p) /
      ((s / 4) ^ 2 / (10 * ↑m)))
```

### `DPTheory.Paper12.entropicGibbsPertZ` (`def`, L17102)

```lean
def DPTheory.Paper12.entropicGibbsPertZ :
ℕ → ℕ → ℝ → ℝ → ENNReal
:=
fun m n s sgn =>
  ∫⁻ (p : DPTheory.Paper12.EntropicDomain m),
    ENNReal.ofReal
      (DPTheory.Paper12.entropicGibbsPertWeight m n s sgn p) ∂DPTheory.Paper12.entropicBaseVol m
```

### `DPTheory.Paper12.entropicNeckGibbsPert` (`def`, L17106)

```lean
def DPTheory.Paper12.entropicNeckGibbsPert :
(m : ℕ) → ℕ → ℝ → ℝ → MeasureTheory.Measure (DPTheory.Paper12.EntropicDomain m)
:=
fun m n s sgn =>
  (DPTheory.Paper12.entropicGibbsPertZ m n s sgn)⁻¹ •
    (DPTheory.Paper12.entropicBaseVol m).withDensity fun p =>
      ENNReal.ofReal (DPTheory.Paper12.entropicGibbsPertWeight m n s sgn p)
```

### `DPTheory.Paper12.SatisfiesPoincare` (`def`, L17316)

```lean
def DPTheory.Paper12.SatisfiesPoincare :
{m : ℕ} → MeasureTheory.Measure (DPTheory.Paper12.EntropicDomain m) → ℝ → Prop
:=
fun {m} μ C_P =>
  MeasureTheory.IsProbabilityMeasure μ ∧
    0 ≤ C_P ∧
      ∀ (g : DPTheory.Paper12.EntropicDomain m → ℝ),
        ContDiff ℝ 1 g →
          (∃ B, ∀ (p : DPTheory.Paper12.EntropicDomain m), |g p| ≤ B) →
            (∃ L, ∀ (p : DPTheory.Paper12.EntropicDomain m), ‖fderiv ℝ g p‖ ≤ L) →
              ∫ (p : DPTheory.Paper12.EntropicDomain m),
                  (g p - ∫ (q : DPTheory.Paper12.EntropicDomain m), g q ∂μ) ^ 2 ∂μ ≤
                C_P * ∫ (p : DPTheory.Paper12.EntropicDomain m), ‖fderiv ℝ g p‖ ^ 2 ∂μ
```

### `DPTheory.Paper12.unitIntervalMeasure` (`def`, L17331)

```lean
def DPTheory.Paper12.unitIntervalMeasure :
MeasureTheory.Measure ℝ
:=
MeasureTheory.volume.restrict (Set.Icc 0 1)
```

### `DPTheory.Paper12.uniformCubeMeasure` (`def`, L17341)

```lean
def DPTheory.Paper12.uniformCubeMeasure :
(m : ℕ) → MeasureTheory.Measure (DPTheory.Paper12.EntropicDomain m)
:=
fun m =>
  MeasureTheory.Measure.map (⇑(MeasurableEquiv.toLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))
    (DPTheory.Paper12.unitIntervalMeasure.prod
      (MeasureTheory.Measure.map (⇑(MeasurableEquiv.toLp 2 (Fin m → ℝ)))
        (MeasureTheory.Measure.pi fun x => DPTheory.Paper12.unitIntervalMeasure)))
```

### `DPTheory.Paper12.smoothOddClip` (`def`, L18264)

```lean
def DPTheory.Paper12.smoothOddClip :
ℝ → ℝ
:=
fun u =>
  if u ≤ -1 then -1
  else
    if u ≤ -(99 / 100) then -1 + 10000 / 199 * (1 + u) ^ 2
    else if u ≤ 99 / 100 then 200 / 199 * u else if u ≤ 1 then 1 - 10000 / 199 * (1 - u) ^ 2 else 1
```

### `DPTheory.Paper12.smoothOddClipDeriv` (`def`, L18274)

```lean
def DPTheory.Paper12.smoothOddClipDeriv :
ℝ → ℝ
:=
fun u =>
  if u ≤ -1 then 0
  else
    if u ≤ -(99 / 100) then 20000 / 199 * (1 + u)
    else if u ≤ 99 / 100 then 200 / 199 else if u ≤ 1 then 20000 / 199 * (1 - u) else 0
```

### `DPTheory.Paper12.symmBoolMeasure` (`def`, L19532)

```lean
def DPTheory.Paper12.symmBoolMeasure :
ℝ → MeasureTheory.Measure Bool
:=
fun p =>
  ENNReal.ofReal p • MeasureTheory.Measure.dirac true +
    ENNReal.ofReal (1 - p) • MeasureTheory.Measure.dirac false
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (288)

### `DPTheory.Paper12.renyiDiv_eq_ofReal_log_renyiIntegral` (`theorem`, L287)

```lean
theorem DPTheory.Paper12.renyiDiv_eq_ofReal_log_renyiIntegral :
∀ {β : Type u_1} [inst : MeasurableSpace β] {α : ℝ},
  1 < α →
    ∀ {P Q : MeasureTheory.Measure β},
      P.AbsolutelyContinuous Q →
        DPTheory.Paper12.renyiIntegral α P Q ≠ ⊤ →
          DPTheory.renyiDiv α P Q =
            ENNReal.ofReal ((α - 1)⁻¹ * Real.log (DPTheory.Paper12.renyiIntegral α P Q).toReal)
```

### `DPTheory.Paper12.one_le_renyiIntegral` (`theorem`, L294)

```lean
theorem DPTheory.Paper12.one_le_renyiIntegral :
∀ {β : Type u_1} [inst : MeasurableSpace β] {α : ℝ},
  1 < α →
    ∀ (P Q : MeasureTheory.Measure β) [MeasureTheory.IsProbabilityMeasure P]
      [MeasureTheory.IsProbabilityMeasure Q],
      P.AbsolutelyContinuous Q → 1 ≤ DPTheory.Paper12.renyiIntegral α P Q
```

### `DPTheory.Paper12.renyiDiv_le_ofReal_iff` (`theorem`, L322)

```lean
theorem DPTheory.Paper12.renyiDiv_le_ofReal_iff :
∀ {β : Type u_1} [inst : MeasurableSpace β] {α B : ℝ},
  1 < α →
    0 ≤ B →
      ∀ (P Q : MeasureTheory.Measure β) [MeasureTheory.IsProbabilityMeasure P]
        [MeasureTheory.IsProbabilityMeasure Q],
        DPTheory.renyiDiv α P Q ≤ ENNReal.ofReal B ↔
          P.AbsolutelyContinuous Q ∧
            DPTheory.Paper12.renyiIntegral α P Q ≤ ENNReal.ofReal (Real.exp ((α - 1) * B))
```

### `DPTheory.Paper12.renyiDiv_mono_order` (`theorem`, L371)

```lean
theorem DPTheory.Paper12.renyiDiv_mono_order :
∀ {β : Type u_1} [inst : MeasurableSpace β] {α₁ α₂ : ℝ},
  1 < α₁ →
    α₁ ≤ α₂ →
      ∀ (P Q : MeasureTheory.Measure β) [MeasureTheory.IsProbabilityMeasure P]
        [MeasureTheory.IsProbabilityMeasure Q], DPTheory.renyiDiv α₁ P Q ≤ DPTheory.renyiDiv α₂ P Q
```

### `DPTheory.Paper12.klDiv_le_renyiDiv` (`theorem`, L474)

```lean
theorem DPTheory.Paper12.klDiv_le_renyiDiv :
∀ {β : Type u_1} [inst : MeasurableSpace β] {α : ℝ},
  1 < α →
    ∀ (P Q : MeasureTheory.Measure β) [MeasureTheory.IsProbabilityMeasure P]
      [MeasureTheory.IsProbabilityMeasure Q], InformationTheory.klDiv P Q ≤ DPTheory.renyiDiv α P Q
```

### `DPTheory.Paper12.renyiDiv_gen_weak_triangle` (`theorem`, L599)

```lean
theorem DPTheory.Paper12.renyiDiv_gen_weak_triangle :
∀ {β : Type u_1} [inst : MeasurableSpace β] {α lam : ℝ},
  1 < α →
    1 < lam →
      ∀ (P R Q : MeasureTheory.Measure β) [MeasureTheory.IsProbabilityMeasure P]
        [MeasureTheory.IsProbabilityMeasure R] [MeasureTheory.IsProbabilityMeasure Q],
        DPTheory.renyiDiv α P Q ≤
          ENNReal.ofReal ((α - 1 / lam) / (α - 1)) * DPTheory.renyiDiv (lam * α) P R +
            DPTheory.renyiDiv ((lam * α - 1) / (lam - 1)) R Q
```

### `DPTheory.Paper12.renyiDiv_weak_triangle` (`theorem`, L788)

```lean
theorem DPTheory.Paper12.renyiDiv_weak_triangle :
∀ {β : Type u_1} [inst : MeasurableSpace β] {α : ℝ},
  1 < α →
    ∀ (P R Q : MeasureTheory.Measure β) [MeasureTheory.IsProbabilityMeasure P]
      [MeasureTheory.IsProbabilityMeasure R] [MeasureTheory.IsProbabilityMeasure Q],
      DPTheory.renyiDiv α P Q ≤
        ENNReal.ofReal ((α - 1 / 2) / (α - 1)) * DPTheory.renyiDiv (2 * α) P R +
          DPTheory.renyiDiv (2 * α - 1) R Q
```

### `DPTheory.Paper12.epsDeltaClose_of_renyiDiv_le` (`theorem`, L800)

```lean
theorem DPTheory.Paper12.epsDeltaClose_of_renyiDiv_le :
∀ {β : Type u_1} [inst : MeasurableSpace β] {α B δ : ℝ},
  1 < α →
    0 ≤ B →
      0 < δ →
        ∀ (P Q : MeasureTheory.Measure β) [MeasureTheory.IsProbabilityMeasure P]
          [MeasureTheory.IsProbabilityMeasure Q],
          DPTheory.renyiDiv α P Q ≤ ENNReal.ofReal B →
            DPTheory.EpsDeltaClose P Q (B + Real.log (1 / δ) / (α - 1)) δ
```

### `DPTheory.Paper12.probRDP_to_probApproxDP` (`theorem`, L873)

```lean
theorem DPTheory.Paper12.probRDP_to_probApproxDP :
∀ {β : Type u_1} [inst : MeasurableSpace β] {α_in : Type u_2} {M : α_in → MeasureTheory.Measure β}
  {Adj : α_in → α_in → Prop} {α B δ : ℝ},
  DPTheory.ProbRDP M Adj α B →
    0 < δ → δ ≤ 1 → DPTheory.ProbApproxDP M Adj (B + Real.log (1 / δ) / (α - 1)) δ
```

### `DPTheory.Paper12.epsDeltaClose_of_quadratic_renyi` (`theorem`, L888)

```lean
theorem DPTheory.Paper12.epsDeltaClose_of_quadratic_renyi :
∀ {β : Type u_1} [inst : MeasurableSpace β] {μ δ' : ℝ},
  0 ≤ μ →
    0 < δ' →
      δ' < 1 →
        ∀ (P Q : MeasureTheory.Measure β) [MeasureTheory.IsProbabilityMeasure P]
          [MeasureTheory.IsProbabilityMeasure Q],
          (∀ (α : ℝ), 1 < α → DPTheory.renyiDiv α P Q ≤ ENNReal.ofReal (α / 2 * μ ^ 2)) →
            DPTheory.EpsDeltaClose P Q (μ * √(2 * Real.log (1 / δ')) + μ ^ 2 / 2) δ'
```

### `DPTheory.Paper12.probZCDP_to_probApproxDP` (`theorem`, L935)

```lean
theorem DPTheory.Paper12.probZCDP_to_probApproxDP :
∀ {β : Type u_1} [inst : MeasurableSpace β] {α_in : Type u_2} {M : α_in → MeasureTheory.Measure β}
  {Adj : α_in → α_in → Prop} {μ δ' : ℝ},
  DPTheory.ProbZCDP M Adj (μ ^ 2 / 2) →
    0 ≤ μ →
      0 < δ' → δ' < 1 → DPTheory.ProbApproxDP M Adj (μ * √(2 * Real.log (1 / δ')) + μ ^ 2 / 2) δ'
```

### `DPTheory.Paper12.epsDeltaClose_of_tvProb_add` (`theorem`, L947)

```lean
theorem DPTheory.Paper12.epsDeltaClose_of_tvProb_add :
∀ {β : Type u_1} [inst : MeasurableSpace β] {ε δ₁ δ₂ : ℝ},
  0 ≤ δ₁ →
    0 ≤ δ₂ →
      ∀ (P R Q : MeasureTheory.Measure β) [MeasureTheory.IsProbabilityMeasure P]
        [MeasureTheory.IsProbabilityMeasure R] [MeasureTheory.IsProbabilityMeasure Q],
        DPTheory.tvProb P R ≤ δ₁ →
          DPTheory.EpsDeltaClose R Q ε δ₂ → DPTheory.EpsDeltaClose P Q ε (δ₁ + δ₂)
```

### `DPTheory.Paper12.renyiDiv_two_ge_binary_symm` (`theorem`, L970)

```lean
theorem DPTheory.Paper12.renyiDiv_two_ge_binary_symm :
∀ {β : Type u_1} [inst : MeasurableSpace β] {P Q : MeasureTheory.Measure β}
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q] {S : Set β},
  MeasurableSet S →
    ∀ {p : ℝ},
      0 < p →
        p < 1 →
          (P S).toReal = p →
            (Q S).toReal = 1 - p →
              ENNReal.ofReal (Real.log (1 + 4 * (2 * p - 1) ^ 2)) ≤ DPTheory.renyiDiv 2 P Q
```

### `DPTheory.Paper12.ae_le_of_forall_setLIntegral_le` (`theorem`, L1059)

```lean
theorem DPTheory.Paper12.ae_le_of_forall_setLIntegral_le :
∀ {α : Type u_2} [inst : MeasurableSpace α] {μ : MeasureTheory.Measure α} {f g : α → ENNReal},
  Measurable f →
    Measurable g →
      ∫⁻ (x : α), g x ∂μ ≠ ⊤ →
        (∀ (A : Set α), MeasurableSet A → ∫⁻ (x : α) in A, f x ∂μ ≤ ∫⁻ (x : α) in A, g x ∂μ) →
          ∀ᵐ (x : α) ∂μ, f x ≤ g x
```

### `DPTheory.Paper12.exists_tv_maximal_coupling_decomp` (`theorem`, L1085)

```lean
theorem DPTheory.Paper12.exists_tv_maximal_coupling_decomp :
∀ {α : Type u_2} [inst : MeasurableSpace α] (P Q : MeasureTheory.Measure α)
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q],
  have p := DPTheory.tvProb P Q;
  ∃ U V W,
    MeasureTheory.IsProbabilityMeasure U ∧
      MeasureTheory.IsProbabilityMeasure V ∧
        MeasureTheory.IsProbabilityMeasure W ∧
          P = ENNReal.ofReal (1 - p) • U + ENNReal.ofReal p • V ∧
            Q = ENNReal.ofReal (1 - p) • U + ENNReal.ofReal p • W
```

### `DPTheory.Paper12.bind_convex_comb` (`theorem`, L1227)

```lean
theorem DPTheory.Paper12.bind_convex_comb :
∀ {α : Type u_2} {β : Type u_3} [inst : MeasurableSpace α] [inst_1 : MeasurableSpace β]
  {a b : ENNReal} (U V : MeasureTheory.Measure α) (K : α → MeasureTheory.Measure β),
  Measurable K → (a • U + b • V).bind K = a • U.bind K + b • V.bind K
```

### `DPTheory.Paper12.measure_finset_sum_apply` (`theorem`, L1238)

```lean
theorem DPTheory.Paper12.measure_finset_sum_apply :
∀ {ι : Type u_2} {β : Type u_3} [inst : MeasurableSpace β] (s : Finset ι)
  (P : ι → MeasureTheory.Measure β) (A : Set β), (∑ j ∈ s, P j) A = ∑ j ∈ s, (P j) A
```

### `DPTheory.Paper12.lintegral_finset_sum_meas` (`theorem`, L1247)

```lean
theorem DPTheory.Paper12.lintegral_finset_sum_meas :
∀ {ι : Type u_2} {β : Type u_3} [inst : MeasurableSpace β] (μ : MeasureTheory.Measure β)
  (s : Finset ι) (f : ι → β → ENNReal),
  (∀ j ∈ s, Measurable (f j)) → ∫⁻ (ω : β), ∑ j ∈ s, f j ω ∂μ = ∑ j ∈ s, ∫⁻ (ω : β), f j ω ∂μ
```

### `DPTheory.Paper12.renyiIntegral_bind_le` (`theorem`, L1258)

```lean
theorem DPTheory.Paper12.renyiIntegral_bind_le :
∀ {Ω : Type u_2} {β : Type u_3} [inst : MeasurableSpace Ω] [inst_1 : MeasurableSpace β] {α : ℝ},
  1 < α →
    ∀ (V U : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure V]
      [MeasureTheory.IsProbabilityMeasure U] (K : Ω → MeasureTheory.Measure β),
      Measurable K →
        ∀ [∀ (x : Ω), MeasureTheory.IsProbabilityMeasure (K x)],
          (∀ (x y : Ω), (K x).AbsolutelyContinuous (K y)) →
            ∀ {C : ENNReal},
              (∀ (x y : Ω), DPTheory.Paper12.renyiIntegral α (K x) (K y) ≤ C) →
                DPTheory.Paper12.renyiIntegral α (V.bind K) (U.bind K) ≤ C
```

### `DPTheory.Paper12.integrable_finset_sum_real` (`theorem`, L1427)

```lean
theorem DPTheory.Paper12.integrable_finset_sum_real :
∀ {ι : Type u_2} {β : Type u_3} [inst : MeasurableSpace β] (μ : MeasureTheory.Measure β)
  (s : Finset ι) (f : ι → β → ℝ),
  (∀ j ∈ s, MeasureTheory.Integrable (f j) μ) → MeasureTheory.Integrable (fun ω => ∑ j ∈ s, f j ω) μ
```

### `DPTheory.Paper12.integral_finset_sum_int` (`theorem`, L1439)

```lean
theorem DPTheory.Paper12.integral_finset_sum_int :
∀ {ι : Type u_2} {β : Type u_3} [inst : MeasurableSpace β] (μ : MeasureTheory.Measure β)
  (s : Finset ι) (f : ι → β → ℝ),
  (∀ j ∈ s, MeasureTheory.Integrable (f j) μ) →
    ∫ (ω : β), ∑ j ∈ s, f j ω ∂μ = ∑ j ∈ s, ∫ (ω : β), f j ω ∂μ
```

### `DPTheory.Paper12.withDensity_smul_left` (`theorem`, L1451)

```lean
theorem DPTheory.Paper12.withDensity_smul_left :
∀ {β : Type u_2} [inst : MeasurableSpace β] (c : ENNReal) (μ : MeasureTheory.Measure β)
  (f : β → ENNReal), (c • μ).withDensity f = c • μ.withDensity f
```

### `DPTheory.Paper12.finAvgMeasure_isProbabilityMeasure` (`theorem`, L1463)

```lean
theorem DPTheory.Paper12.finAvgMeasure_isProbabilityMeasure :
∀ {ι : Type u_2} {β : Type u_3} [inst : Fintype ι] [Nonempty ι] [inst_2 : MeasurableSpace β]
  (P : ι → MeasureTheory.Measure β) [∀ (j : ι), MeasureTheory.IsProbabilityMeasure (P j)],
  MeasureTheory.IsProbabilityMeasure (DPTheory.Paper12.finAvgMeasure P)
```

### `DPTheory.Paper12.finset_rpow_sum_le` (`theorem`, L1472)

```lean
theorem DPTheory.Paper12.finset_rpow_sum_le :
∀ {ι : Type u_2} [inst : Fintype ι] {α : ℝ},
  1 < α →
    ∀ (u v : ι → ENNReal),
      (∀ (j : ι), v j = 0 → u j = 0) →
        (∀ (j : ι), v j < ⊤) → (∑ j, u j) ^ α ≤ (∑ j, v j * (u j / v j) ^ α) * (∑ j, v j) ^ (α - 1)
```

### `DPTheory.Paper12.renyiIntegral_finAvg_le` (`theorem`, L1517)

```lean
theorem DPTheory.Paper12.renyiIntegral_finAvg_le :
∀ {ι : Type u_2} {β : Type u_3} [inst : Fintype ι] [Nonempty ι] [inst_2 : MeasurableSpace β]
  {α : ℝ},
  1 < α →
    ∀ (P Q : ι → MeasureTheory.Measure β) [∀ (j : ι), MeasureTheory.IsProbabilityMeasure (P j)]
      [∀ (j : ι), MeasureTheory.IsProbabilityMeasure (Q j)],
      (∀ (j : ι), (P j).AbsolutelyContinuous (Q j)) →
        (DPTheory.Paper12.finAvgMeasure P).AbsolutelyContinuous (DPTheory.Paper12.finAvgMeasure Q) ∧
          DPTheory.Paper12.renyiIntegral α (DPTheory.Paper12.finAvgMeasure P)
              (DPTheory.Paper12.finAvgMeasure Q) ≤
            (↑(Fintype.card ι))⁻¹ * ∑ j, DPTheory.Paper12.renyiIntegral α (P j) (Q j)
```

### `DPTheory.Paper12.finset_klFun_sum_le` (`theorem`, L1669)

```lean
theorem DPTheory.Paper12.finset_klFun_sum_le :
∀ {ι : Type u_2} [inst : Fintype ι] (u v : ι → ℝ),
  (∀ (j : ι), 0 ≤ u j) →
    (∀ (j : ι), 0 ≤ v j) →
      (∀ (j : ι), v j = 0 → u j = 0) →
        (∑ j, v j) * InformationTheory.klFun ((∑ j, u j) / ∑ j, v j) ≤
          ∑ j, v j * InformationTheory.klFun (u j / v j)
```

### `DPTheory.Paper12.klDiv_finAvg_le` (`theorem`, L1736)

```lean
theorem DPTheory.Paper12.klDiv_finAvg_le :
∀ {ι : Type u_2} {β : Type u_3} [inst : Fintype ι] [Nonempty ι] [inst_2 : MeasurableSpace β]
  (P Q : ι → MeasureTheory.Measure β) [∀ (j : ι), MeasureTheory.IsProbabilityMeasure (P j)]
  [∀ (j : ι), MeasureTheory.IsProbabilityMeasure (Q j)],
  InformationTheory.klDiv (DPTheory.Paper12.finAvgMeasure P) (DPTheory.Paper12.finAvgMeasure Q) ≤
    (↑(Fintype.card ι))⁻¹ * ∑ j, InformationTheory.klDiv (P j) (Q j)
```

### `DPTheory.Paper12.klDiv_gaussianReal` (`theorem`, L1963)

```lean
theorem DPTheory.Paper12.klDiv_gaussianReal :
∀ (μ₁ μ₂ : ℝ) {v : NNReal},
  v ≠ 0 →
    InformationTheory.klDiv (ProbabilityTheory.gaussianReal μ₁ v)
        (ProbabilityTheory.gaussianReal μ₂ v) =
      ENNReal.ofReal ((μ₁ - μ₂) ^ 2 / (2 * ↑v))
```

### `DPTheory.Paper12.gaussianReal_tail_le_half_exp` (`theorem`, L2004)

```lean
theorem DPTheory.Paper12.gaussianReal_tail_le_half_exp :
∀ {z : ℝ},
  0 ≤ z → ((ProbabilityTheory.gaussianReal 0 1) (Set.Ici z)).toReal ≤ 1 / 2 * Real.exp (-z ^ 2 / 2)
```

### `DPTheory.Paper12.two_pow_ceil_log2_le` (`theorem`, L2073)

```lean
theorem DPTheory.Paper12.two_pow_ceil_log2_le :
∀ {δ : ℝ}, 0 < δ → δ < 1 / 2 → (1 / 2) ^ ⌈Real.log (2 / δ) / Real.log 2⌉₊ ≤ δ / 2
```

### `DPTheory.Paper12.isoGaussian_isProbabilityMeasure` (`theorem`, L2138)

```lean
theorem DPTheory.Paper12.isoGaussian_isProbabilityMeasure :
∀ (d : ℕ) (σ_tilde : ℝ), MeasureTheory.IsProbabilityMeasure (DPTheory.Paper12.isoGaussian d σ_tilde)
```

### `DPTheory.Paper12.hasWInfCoupling_self` (`theorem`, L2155)

```lean
theorem DPTheory.Paper12.hasWInfCoupling_self :
∀ {E : Type u_2} [inst : NormedAddCommGroup E] [inst_1 : MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] (P₀ : MeasureTheory.Measure E)
  [MeasureTheory.IsProbabilityMeasure P₀], DPTheory.Paper12.HasWInfCoupling P₀ P₀ 0
```

### `DPTheory.Paper12.hasWInfCoupling_dirac` (`theorem`, L2171)

```lean
theorem DPTheory.Paper12.hasWInfCoupling_dirac :
∀ {E : Type u_2} [inst : NormedAddCommGroup E] [inst_1 : MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {x₀ y₀ : E} {z₀ : ℝ},
  ‖x₀ - y₀‖ ≤ z₀ →
    DPTheory.Paper12.HasWInfCoupling (MeasureTheory.Measure.dirac x₀)
      (MeasureTheory.Measure.dirac y₀) z₀
```

### `DPTheory.Paper12.oneStepNoisyProjKernel_measurable` (`theorem`, L2183)

```lean
theorem DPTheory.Paper12.oneStepNoisyProjKernel_measurable :
∀ {E : Type u_2} [inst : NormedAddCommGroup E] [inst_1 : MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {proj φ : E → E},
  Continuous proj →
    Continuous φ →
      ∀ (ξ : MeasureTheory.Measure E) [MeasureTheory.IsFiniteMeasure ξ],
        Measurable (DPTheory.Paper12.oneStepNoisyProjKernel proj φ ξ)
```

### `DPTheory.Paper12.noisyProjChain_1d_linear_pabiChainBound` (`theorem`, L2228)

```lean
theorem DPTheory.Paper12.noisyProjChain_1d_linear_pabiChainBound :
∀ {m : ℕ},
  1 ≤ m →
    ∀ {σ_tilde z₀ : ℝ},
      0 < σ_tilde →
        0 ≤ z₀ →
          ∀ {s : Fin m → ℝ},
            (∀ (t : Fin m), 0 ≤ s t) →
              ∀ (x₀ y₀ : EuclideanSpace ℝ (Fin 1)),
                ‖x₀ - y₀‖ ≤ z₀ →
                  ∀ (c c' : Fin m → EuclideanSpace ℝ (Fin 1)),
                    (∀ (t : Fin m), ‖c t - c' t‖ ≤ s t) →
                      DPTheory.Paper12.PABIChainBound
                        (DPTheory.Paper12.noisyProjChain id (DPTheory.Paper12.isoGaussian 1 σ_tilde)
                          (fun t w => w + c t) (MeasureTheory.Measure.dirac x₀))
                        (DPTheory.Paper12.noisyProjChain id (DPTheory.Paper12.isoGaussian 1 σ_tilde)
                          (fun t w => w + c' t) (MeasureTheory.Measure.dirac y₀))
                        z₀ σ_tilde s
```

### `DPTheory.Paper12.gradStep_oneLipschitz_1d` (`theorem`, L2491)

```lean
theorem DPTheory.Paper12.gradStep_oneLipschitz_1d :
∀ {f' : ℝ → ℝ} {β η : ℝ},
  0 < β →
    0 < η →
      η ≤ 2 / β →
        Monotone f' →
          (∀ (x y : ℝ), |f' x - f' y| ≤ β * |x - y|) →
            ∀ (x y : ℝ), |x - η * f' x - (y - η * f' y)| ≤ |x - y|
```

### `DPTheory.Paper12.cyclic_visit_count` (`theorem`, L2542)

```lean
theorem DPTheory.Paper12.cyclic_visit_count :
∀ {E n k m : ℕ},
  1 ≤ k →
    k ≤ n →
      m ≤ E * n → {t | ↑t < m ∧ ↑t % n = k - 1}.card = if m ≤ k - 1 then 0 else (m - k) / n + 1
```

### `DPTheory.Paper12.card_fin_Ico` (`theorem`, L2592)

```lean
theorem DPTheory.Paper12.card_fin_Ico :
∀ {N a b : ℕ}, a ≤ b → b ≤ N → {t | a ≤ ↑t ∧ ↑t < b}.card = b - a
```

### `DPTheory.Paper12.cyclicPayoffSchedule_admissible` (`theorem`, L2608)

```lean
theorem DPTheory.Paper12.cyclicPayoffSchedule_admissible :
∀ {E n k : ℕ} {s : ℝ},
  1 ≤ E →
    1 ≤ k →
      k ≤ n →
        0 ≤ s →
          DPTheory.Paper12.IsAdmissibleShiftSchedule 0 (DPTheory.Paper12.cyclicSensitivity E n k s)
            (DPTheory.Paper12.cyclicPayoffSchedule E n k s)
```

### `DPTheory.Paper12.cyclicPayoffSchedule_sum_sq` (`theorem`, L2770)

```lean
theorem DPTheory.Paper12.cyclicPayoffSchedule_sum_sq :
∀ {E n k : ℕ} {s : ℝ},
  1 ≤ E →
    1 ≤ k →
      k ≤ n →
        ∑ t, DPTheory.Paper12.cyclicPayoffSchedule E n k s t ^ 2 =
          s ^ 2 * (↑(E - 1) / ↑n + 1 / ↑(n - k + 1))
```

### `DPTheory.Paper12.thm_unbounded_cyclic_upper` (`theorem`, L2805)

```lean
theorem DPTheory.Paper12.thm_unbounded_cyclic_upper :
∀ {β : Type u_1} [inst : MeasurableSpace β] {E n k : ℕ} {η L σ : ℝ},
  1 ≤ E →
    1 ≤ k →
      k ≤ n →
        0 < η →
          0 ≤ L →
            0 < σ →
              ∀ {P_T Q_T : MeasureTheory.Measure β},
                DPTheory.Paper12.PABIChainBound P_T Q_T 0 (η * σ)
                    (DPTheory.Paper12.cyclicSensitivity E n k (2 * η * L)) →
                  (∀ (α : ℝ),
                      1 < α →
                        DPTheory.renyiDiv α P_T Q_T ≤
                          ENNReal.ofReal
                            (2 * α * L ^ 2 / σ ^ 2 * (↑(E - 1) / ↑n + 1 / ↑(n - k + 1)))) ∧
                    InformationTheory.klDiv P_T Q_T ≤
                      ENNReal.ofReal (2 * L ^ 2 / σ ^ 2 * (↑(E - 1) / ↑n + 1 / ↑(n - k + 1)))
```

### `DPTheory.Paper12.thm_unbounded_cyclic_upper_of_FMTT18` (`theorem`, L2839)

```lean
theorem DPTheory.Paper12.thm_unbounded_cyclic_upper_of_FMTT18 :
∀ {d E n k : ℕ} {η L σ : ℝ},
  1 ≤ E →
    1 ≤ k →
      k ≤ n →
        0 < η →
          0 ≤ L →
            0 < σ →
              DPTheory.Paper12.FMTT18Prop21 d id (η * σ) →
                ∀ (P₀ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
                  [MeasureTheory.IsProbabilityMeasure P₀]
                  (φ φ' : Fin (E * n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
                  (∀ (t : Fin (E * n)) (x y : EuclideanSpace ℝ (Fin d)),
                      ‖φ t x - φ t y‖ ≤ ‖x - y‖) →
                    (∀ (t : Fin (E * n)) (x y : EuclideanSpace ℝ (Fin d)),
                        ‖φ' t x - φ' t y‖ ≤ ‖x - y‖) →
                      (∀ (t : Fin (E * n)) (w : EuclideanSpace ℝ (Fin d)),
                          ‖φ t w - φ' t w‖ ≤
                            DPTheory.Paper12.cyclicSensitivity E n k (2 * η * L) t) →
                        have P_T :=
                          DPTheory.Paper12.noisyProjChain id
                            (DPTheory.Paper12.isoGaussian d (η * σ)) φ P₀;
                        have Q_T :=
                          DPTheory.Paper12.noisyProjChain id
                            (DPTheory.Paper12.isoGaussian d (η * σ)) φ' P₀;
                        (∀ (α : ℝ),
                            1 < α →
                              DPTheory.renyiDiv α P_T Q_T ≤
                                ENNReal.ofReal
                                  (2 * α * L ^ 2 / σ ^ 2 * (↑(E - 1) / ↑n + 1 / ↑(n - k + 1)))) ∧
                          InformationTheory.klDiv P_T Q_T ≤
                            ENNReal.ofReal (2 * L ^ 2 / σ ^ 2 * (↑(E - 1) / ↑n + 1 / ↑(n - k + 1)))
```

### `DPTheory.Paper12.thm_unbounded_cyclic_probZCDP` (`theorem`, L2870)

```lean
theorem DPTheory.Paper12.thm_unbounded_cyclic_probZCDP :
∀ {α_in : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {M : α_in → MeasureTheory.Measure β}
  {Adj : α_in → α_in → Prop} {E n k : ℕ} {η L σ : ℝ},
  1 ≤ E →
    1 ≤ k →
      k ≤ n →
        0 < η →
          0 ≤ L →
            0 < σ →
              (∀ (x : α_in), MeasureTheory.IsProbabilityMeasure (M x)) →
                (∀ (x y : α_in),
                    Adj x y →
                      DPTheory.Paper12.PABIChainBound (M x) (M y) 0 (η * σ)
                        (DPTheory.Paper12.cyclicSensitivity E n k (2 * η * L))) →
                  DPTheory.ProbZCDP M Adj (2 * L ^ 2 / σ ^ 2 * (↑(E - 1) / ↑n + 1 / ↑(n - k + 1)))
```

### `DPTheory.Paper12.thm_unbounded_cyclic_probZCDP_worstCase` (`theorem`, L2889)

```lean
theorem DPTheory.Paper12.thm_unbounded_cyclic_probZCDP_worstCase :
∀ {α_in : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {M : α_in → MeasureTheory.Measure β}
  {Adj : α_in → α_in → Prop} {E n : ℕ} {η L σ : ℝ},
  1 ≤ E →
    1 ≤ n →
      0 < η →
        0 ≤ L →
          0 < σ →
            (∀ (x : α_in), MeasureTheory.IsProbabilityMeasure (M x)) →
              (∀ (x y : α_in),
                  Adj x y →
                    ∃ k,
                      1 ≤ k ∧
                        k ≤ n ∧
                          DPTheory.Paper12.PABIChainBound (M x) (M y) 0 (η * σ)
                            (DPTheory.Paper12.cyclicSensitivity E n k (2 * η * L))) →
                DPTheory.ProbZCDP M Adj (2 * L ^ 2 / σ ^ 2 * (↑(E - 1) / ↑n + 1))
```

### `DPTheory.Paper12.bindChain_isProbabilityMeasure` (`theorem`, L2919)

```lean
theorem DPTheory.Paper12.bindChain_isProbabilityMeasure :
∀ {α : Type u_1} [inst : MeasurableSpace α] (K : ℕ → α → MeasureTheory.Measure α),
  (∀ (j : ℕ), Measurable (K j)) →
    ∀ [∀ (j : ℕ) (x : α), MeasureTheory.IsProbabilityMeasure (K j x)] (k : ℕ)
      (P : MeasureTheory.Measure α) [MeasureTheory.IsProbabilityMeasure P],
      MeasureTheory.IsProbabilityMeasure (DPTheory.Paper12.bindChain K k P)
```

### `DPTheory.Paper12.linearSGDStepKernel_measurable` (`theorem`, L2935)

```lean
theorem DPTheory.Paper12.linearSGDStepKernel_measurable :
∀ (η σ drift : ℝ), Measurable (DPTheory.Paper12.linearSGDStepKernel η σ drift)
```

### `DPTheory.Paper12.gaussianReal_bind_linearSGDStepKernel` (`theorem`, L2940)

```lean
theorem DPTheory.Paper12.gaussianReal_bind_linearSGDStepKernel :
∀ (μ : ℝ) (v : NNReal) (η σ drift : ℝ),
  (ProbabilityTheory.gaussianReal μ v).bind (DPTheory.Paper12.linearSGDStepKernel η σ drift) =
    ProbabilityTheory.gaussianReal (μ + drift) (v + NNReal.mk ((η * σ) ^ 2) ⋯)
```

### `DPTheory.Paper12.linearSGDChain_eq_gaussianReal` (`theorem`, L2960)

```lean
theorem DPTheory.Paper12.linearSGDChain_eq_gaussianReal :
∀ (η σ w₀ : ℝ) (drifts : ℕ → ℝ) (T : ℕ),
  DPTheory.Paper12.bindChain (fun t => DPTheory.Paper12.linearSGDStepKernel η σ (drifts t)) T
      (MeasureTheory.Measure.dirac w₀) =
    ProbabilityTheory.gaussianReal (w₀ + ∑ t ∈ Finset.range T, drifts t)
      (NNReal.mk (↑T * (η * σ) ^ 2) ⋯)
```

### `DPTheory.Paper12.linearSGDVariance_ne_zero` (`theorem`, L2992)

```lean
theorem DPTheory.Paper12.linearSGDVariance_ne_zero :
∀ {E n : ℕ} {η σ : ℝ},
  1 ≤ E → 1 ≤ n → 0 < η → 0 < σ → DPTheory.Paper12.linearSGDVariance E n η σ ≠ 0
```

### `DPTheory.Paper12.linearSGDChain_shuffled_eq_gaussianReal` (`theorem`, L3011)

```lean
theorem DPTheory.Paper12.linearSGDChain_shuffled_eq_gaussianReal :
∀ {E n : ℕ},
  1 ≤ n →
    ∀ (v : Fin E → Fin n) (w₀ η L σ sgn : ℝ),
      DPTheory.Paper12.linearSGDChain v w₀ η L σ sgn =
        ProbabilityTheory.gaussianReal (w₀ - sgn * ↑E * η * L)
          (DPTheory.Paper12.linearSGDVariance E n η σ)
```

### `DPTheory.Paper12.thm_unbounded_linear_lower_bound` (`theorem`, L3074)

```lean
theorem DPTheory.Paper12.thm_unbounded_linear_lower_bound :
∀ {E n : ℕ} {w₀ η L σ α : ℝ},
  1 ≤ E →
    1 ≤ n →
      0 < η →
        0 < σ →
          1 < α →
            have v := DPTheory.Paper12.linearSGDVariance E n η σ;
            have P_T := ProbabilityTheory.gaussianReal (w₀ - ↑E * η * L) v;
            have Q_T := ProbabilityTheory.gaussianReal (w₀ + ↑E * η * L) v;
            DPTheory.renyiDiv α P_T Q_T = ENNReal.ofReal (2 * α * L ^ 2 * ↑E / (↑n * σ ^ 2))
```

### `DPTheory.Paper12.thm_unbounded_linear_chain_lower_bound` (`theorem`, L3091)

```lean
theorem DPTheory.Paper12.thm_unbounded_linear_chain_lower_bound :
∀ {E n : ℕ} {w₀ η L σ : ℝ},
  1 ≤ E →
    1 ≤ n →
      0 < η →
        0 < σ →
          ∀ (v : Fin E → Fin n),
            (∀ (α : ℝ),
                1 < α →
                  DPTheory.renyiDiv α (DPTheory.Paper12.linearSGDChain v w₀ η L σ 1)
                      (DPTheory.Paper12.linearSGDChain v w₀ η L σ (-1)) =
                    ENNReal.ofReal (2 * α * L ^ 2 * ↑E / (↑n * σ ^ 2))) ∧
              InformationTheory.klDiv (DPTheory.Paper12.linearSGDChain v w₀ η L σ 1)
                  (DPTheory.Paper12.linearSGDChain v w₀ η L σ (-1)) =
                ENNReal.ofReal (2 * L ^ 2 * ↑E / (↑n * σ ^ 2))
```

### `DPTheory.Paper12.thm_unbounded_linear_approxDP_lower_bound` (`theorem`, L3120)

```lean
theorem DPTheory.Paper12.thm_unbounded_linear_approxDP_lower_bound :
∀ {n : ℕ} {w₀ η L σ ε δ : ℝ},
  1 ≤ n →
    0 < η →
      0 < L →
        0 < σ →
          δ < 1 / 4 →
            ∃ E₀,
              1 ≤ E₀ ∧
                ∀ (E : ℕ),
                  E₀ ≤ E →
                    ∀ (v : Fin E → Fin n),
                      ¬DPTheory.EpsDeltaClose (DPTheory.Paper12.linearSGDChain v w₀ η L σ (-1))
                          (DPTheory.Paper12.linearSGDChain v w₀ η L σ 1) ε δ
```

### `DPTheory.Paper12.uniformPayoffSchedule_admissible` (`theorem`, L3265)

```lean
theorem DPTheory.Paper12.uniformPayoffSchedule_admissible :
∀ {M : ℕ} {R : ℝ},
  1 ≤ M →
    0 ≤ R →
      DPTheory.Paper12.IsAdmissibleShiftSchedule R (fun x => 0)
        (DPTheory.Paper12.uniformPayoffSchedule M R)
```

### `DPTheory.Paper12.uniformPayoffSchedule_pabiCost` (`theorem`, L3290)

```lean
theorem DPTheory.Paper12.uniformPayoffSchedule_pabiCost :
∀ {M : ℕ} {α R σ_tilde : ℝ},
  1 ≤ M →
    DPTheory.Paper12.pabiCost α σ_tilde (DPTheory.Paper12.uniformPayoffSchedule M R) =
      α * R ^ 2 / (2 * ↑M * σ_tilde ^ 2)
```

### `DPTheory.Paper12.dobrushin_one_block` (`theorem`, L3298)

```lean
theorem DPTheory.Paper12.dobrushin_one_block :
∀ {β : Type u_1} [inst : MeasurableSpace β] {M₀ : ℕ} {R σ_tilde : ℝ},
  1 ≤ M₀ →
    0 ≤ R →
      0 < σ_tilde →
        R ^ 2 / σ_tilde ^ 2 ≤ ↑M₀ →
          ∀ {Kx Ky : MeasureTheory.Measure β} [MeasureTheory.IsProbabilityMeasure Kx]
            [MeasureTheory.IsProbabilityMeasure Ky],
            (DPTheory.Paper12.PABIChainBound Kx Ky R σ_tilde fun x => 0) →
              InformationTheory.klDiv Kx Ky ≤ ENNReal.ofReal (1 / 2) ∧ DPTheory.tvProb Kx Ky ≤ 1 / 2
```

### `DPTheory.Paper12.tvProb_bind_le_dobrushin` (`theorem`, L3327)

```lean
theorem DPTheory.Paper12.tvProb_bind_le_dobrushin :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace α] [inst_1 : MeasurableSpace β]
  (P Q : MeasureTheory.Measure α) [MeasureTheory.IsProbabilityMeasure P]
  [MeasureTheory.IsProbabilityMeasure Q] (K : α → MeasureTheory.Measure β),
  Measurable K →
    ∀ [∀ (x : α), MeasureTheory.IsProbabilityMeasure (K x)] {η : ℝ},
      0 ≤ η →
        (∀ (x y : α), DPTheory.tvProb (K x) (K y) ≤ η) →
          DPTheory.tvProb (P.bind K) (Q.bind K) ≤ η * DPTheory.tvProb P Q
```

### `DPTheory.Paper12.dobrushin_k_blocks` (`theorem`, L3423)

```lean
theorem DPTheory.Paper12.dobrushin_k_blocks :
∀ {α : Type u_1} [inst : MeasurableSpace α] (K : ℕ → α → MeasureTheory.Measure α),
  (∀ (j : ℕ), Measurable (K j)) →
    ∀ [∀ (j : ℕ) (x : α), MeasureTheory.IsProbabilityMeasure (K j x)],
      (∀ (j : ℕ) (x y : α), DPTheory.tvProb (K j x) (K j y) ≤ 1 / 2) →
        ∀ (P Q : MeasureTheory.Measure α) [MeasureTheory.IsProbabilityMeasure P]
          [MeasureTheory.IsProbabilityMeasure Q] (k : ℕ),
          DPTheory.tvProb (DPTheory.Paper12.bindChain K k P) (DPTheory.Paper12.bindChain K k Q) ≤
              (1 / 2) ^ k * DPTheory.tvProb P Q ∧
            DPTheory.tvProb (DPTheory.Paper12.bindChain K k P) (DPTheory.Paper12.bindChain K k Q) ≤
              (1 / 2) ^ k
```

### `DPTheory.Paper12.muEffSq_nonneg` (`theorem`, L3464)

```lean
theorem DPTheory.Paper12.muEffSq_nonneg :
∀ {L σ : ℝ} {T M n r : ℕ}, 0 ≤ DPTheory.Paper12.muEffSq L σ T M n r
```

### `DPTheory.Paper12.muEffSq_le_theta_sq` (`theorem`, L3468)

```lean
theorem DPTheory.Paper12.muEffSq_le_theta_sq :
∀ {R L η σ : ℝ} {T M₀ kδ n r : ℕ},
  0 < η →
    0 < σ →
      1 ≤ n →
        1 ≤ r →
          ↑M₀ ≤ R ^ 2 / (η * σ) ^ 2 + 1 →
            DPTheory.Paper12.muEffSq L σ T (kδ * M₀) n r ≤
              4 * ↑kδ * DPTheory.Paper12.thetaParam R L η σ n ^ 2 +
                4 * L ^ 2 / σ ^ 2 * (↑kδ / ↑n ^ 2 + 1 / ↑r)
```

### `DPTheory.Paper12.thm_bounded_eps_delta_pair` (`theorem`, L3498)

```lean
theorem DPTheory.Paper12.thm_bounded_eps_delta_pair :
∀ {β : Type u_1} [inst : MeasurableSpace β] {δ μ_eff : ℝ},
  0 < δ →
    δ < 1 / 2 →
      0 ≤ μ_eff →
        ∀ (P_T R_T Q_T : MeasureTheory.Measure β) [MeasureTheory.IsProbabilityMeasure P_T]
          [MeasureTheory.IsProbabilityMeasure R_T] [MeasureTheory.IsProbabilityMeasure Q_T],
          DPTheory.tvProb P_T R_T ≤ δ / 2 →
            (∀ (α : ℝ), 1 < α → DPTheory.renyiDiv α R_T Q_T ≤ ENNReal.ofReal (α / 2 * μ_eff ^ 2)) →
              DPTheory.EpsDeltaClose P_T Q_T (μ_eff * √(2 * Real.log (2 / δ)) + μ_eff ^ 2 / 2) δ
```

### `DPTheory.Paper12.thm_bounded_eps_delta_probApproxDP` (`theorem`, L3522)

```lean
theorem DPTheory.Paper12.thm_bounded_eps_delta_probApproxDP :
∀ {α_in : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {M : α_in → MeasureTheory.Measure β}
  {Adj : α_in → α_in → Prop} {δ μ_eff : ℝ},
  0 < δ →
    δ < 1 / 2 →
      0 ≤ μ_eff →
        (∀ (x : α_in), MeasureTheory.IsProbabilityMeasure (M x)) →
          (∀ (x y : α_in),
              Adj x y →
                ∃ R,
                  MeasureTheory.IsProbabilityMeasure R ∧
                    DPTheory.tvProb (M x) R ≤ δ / 2 ∧
                      ∀ (α : ℝ),
                        1 < α → DPTheory.renyiDiv α R (M y) ≤ ENNReal.ofReal (α / 2 * μ_eff ^ 2)) →
            DPTheory.ProbApproxDP M Adj (μ_eff * √(2 * Real.log (2 / δ)) + μ_eff ^ 2 / 2) δ
```

### `DPTheory.Paper12.suffixPayoffSchedule_admissible_and_cost` (`theorem`, L3564)

```lean
theorem DPTheory.Paper12.suffixPayoffSchedule_admissible_and_cost :
∀ {E n k m : ℕ} {s : ℝ},
  1 ≤ E →
    1 ≤ k →
      k ≤ n →
        m ≤ E * n →
          0 ≤ s →
            DPTheory.Paper12.IsAdmissibleShiftSchedule 0
                (DPTheory.Paper12.suffixCyclicSensitivity E n k m s)
                (DPTheory.Paper12.suffixPayoffSchedule E n k m s) ∧
              ∑ t, DPTheory.Paper12.suffixPayoffSchedule E n k m s t ^ 2 ≤
                if m ≥ n - k + 1 then s ^ 2 * (↑m / ↑n ^ 2 + 1 / ↑(n - k + 1)) else 0
```

### `DPTheory.Paper12.thm_bounded_eps_delta_full` (`theorem`, L3860)

```lean
theorem DPTheory.Paper12.thm_bounded_eps_delta_full :
∀ {β : Type u_1} [inst : MeasurableSpace β] {E n k M₀ : ℕ} {R L η σ δ : ℝ},
  1 ≤ E →
    1 ≤ k →
      k ≤ n →
        1 ≤ M₀ →
          0 ≤ R →
            0 ≤ L →
              0 < η →
                0 < σ →
                  0 < δ →
                    δ < 1 / 2 →
                      R ^ 2 / (η * σ) ^ 2 ≤ ↑M₀ →
                        ∀ (P_T Q_T : MeasureTheory.Measure β)
                          [MeasureTheory.IsProbabilityMeasure P_T]
                          [MeasureTheory.IsProbabilityMeasure Q_T],
                          (have kδ := ⌈Real.log (2 / δ) / Real.log 2⌉₊;
                            have M := kδ * M₀;
                            (E * n ≤ M →
                                DPTheory.Paper12.PABIChainBound P_T Q_T 0 (η * σ)
                                  (DPTheory.Paper12.suffixCyclicSensitivity E n k (E * n)
                                    (2 * η * L))) ∧
                              (M < E * n →
                                ∃ P_pre Q_pre K_blocks,
                                  MeasureTheory.IsProbabilityMeasure P_pre ∧
                                    MeasureTheory.IsProbabilityMeasure Q_pre ∧
                                      (∀ (j : ℕ), Measurable (K_blocks j)) ∧
                                        (∀ (j : ℕ) (x : β),
                                            MeasureTheory.IsProbabilityMeasure (K_blocks j x)) ∧
                                          (∀ (j : ℕ) (x y : β),
                                              DPTheory.Paper12.PABIChainBound (K_blocks j x)
                                                (K_blocks j y) R (η * σ) fun x => 0) ∧
                                            P_T = DPTheory.Paper12.bindChain K_blocks kδ P_pre ∧
                                              DPTheory.Paper12.PABIChainBound
                                                (DPTheory.Paper12.bindChain K_blocks kδ Q_pre) Q_T 0
                                                (η * σ)
                                                (DPTheory.Paper12.suffixCyclicSensitivity E n k M
                                                  (2 * η * L)))) →
                            have kδ := ⌈Real.log (2 / δ) / Real.log 2⌉₊;
                            have μ_eff :=
                              √(DPTheory.Paper12.muEffSq L σ (E * n) (kδ * M₀) n (n - k + 1));
                            DPTheory.EpsDeltaClose P_T Q_T
                              (μ_eff * √(2 * Real.log (2 / δ)) + μ_eff ^ 2 / 2) δ
```

### `DPTheory.Paper12.thm_bounded_eps_delta_full_probApproxDP` (`theorem`, L3941)

```lean
theorem DPTheory.Paper12.thm_bounded_eps_delta_full_probApproxDP :
∀ {α_in : Type u_1} {β : Type u_2} [inst : MeasurableSpace β]
  {M_mech : α_in → MeasureTheory.Measure β} {Adj : α_in → α_in → Prop} {E n k M₀ : ℕ}
  {R L η σ δ : ℝ},
  1 ≤ E →
    1 ≤ k →
      k ≤ n →
        1 ≤ M₀ →
          0 ≤ R →
            0 ≤ L →
              0 < η →
                0 < σ →
                  0 < δ →
                    δ < 1 / 2 →
                      R ^ 2 / (η * σ) ^ 2 ≤ ↑M₀ →
                        (∀ (x : α_in), MeasureTheory.IsProbabilityMeasure (M_mech x)) →
                          (∀ (x y : α_in),
                              Adj x y →
                                have kδ := ⌈Real.log (2 / δ) / Real.log 2⌉₊;
                                have M := kδ * M₀;
                                (E * n ≤ M →
                                    DPTheory.Paper12.PABIChainBound (M_mech x) (M_mech y) 0 (η * σ)
                                      (DPTheory.Paper12.suffixCyclicSensitivity E n k (E * n)
                                        (2 * η * L))) ∧
                                  (M < E * n →
                                    ∃ P_pre Q_pre K_blocks,
                                      MeasureTheory.IsProbabilityMeasure P_pre ∧
                                        MeasureTheory.IsProbabilityMeasure Q_pre ∧
                                          (∀ (j : ℕ), Measurable (K_blocks j)) ∧
                                            (∀ (j : ℕ) (x : β),
                                                MeasureTheory.IsProbabilityMeasure (K_blocks j x)) ∧
                                              (∀ (j : ℕ) (x y : β),
                                                  DPTheory.Paper12.PABIChainBound (K_blocks j x)
                                                    (K_blocks j y) R (η * σ) fun x => 0) ∧
                                                M_mech x =
                                                    DPTheory.Paper12.bindChain K_blocks kδ P_pre ∧
                                                  DPTheory.Paper12.PABIChainBound
                                                    (DPTheory.Paper12.bindChain K_blocks kδ Q_pre)
                                                    (M_mech y) 0 (η * σ)
                                                    (DPTheory.Paper12.suffixCyclicSensitivity E n k
                                                      M (2 * η * L)))) →
                            have kδ := ⌈Real.log (2 / δ) / Real.log 2⌉₊;
                            have μ_eff :=
                              √(DPTheory.Paper12.muEffSq L σ (E * n) (kδ * M₀) n (n - k + 1));
                            DPTheory.ProbApproxDP M_mech Adj
                              (μ_eff * √(2 * Real.log (2 / δ)) + μ_eff ^ 2 / 2) δ
```

### `DPTheory.Paper12.gibbs1DDensity_pos` (`theorem`, L4003)

```lean
theorem DPTheory.Paper12.gibbs1DDensity_pos :
∀ {R lam : ℝ}, 0 < R → lam ≠ 0 → ∀ (w : ℝ), 0 < DPTheory.Paper12.gibbs1DDensity R lam w
```

### `DPTheory.Paper12.integral_exp_mul_Icc_symm` (`theorem`, L4013)

```lean
theorem DPTheory.Paper12.integral_exp_mul_Icc_symm :
∀ {R a : ℝ}, a ≠ 0 → ∫ (w : ℝ) in -R / 2..R / 2, Real.exp (a * w) = 2 * Real.sinh (a * R / 2) / a
```

### `DPTheory.Paper12.gibbs1DMeasure_isProbabilityMeasure` (`theorem`, L4037)

```lean
theorem DPTheory.Paper12.gibbs1DMeasure_isProbabilityMeasure :
∀ {R lam : ℝ},
  0 < R → lam ≠ 0 → MeasureTheory.IsProbabilityMeasure (DPTheory.Paper12.gibbs1DMeasure R lam)
```

### `DPTheory.Paper12.gibbs1D_renyiDiv_exact` (`theorem`, L4061)

```lean
theorem DPTheory.Paper12.gibbs1D_renyiDiv_exact :
∀ {R lam α : ℝ},
  0 < R →
    0 < lam →
      1 < α →
        have θ := lam * R / 2;
        DPTheory.renyiDiv α (DPTheory.Paper12.gibbs1DMeasure R (-lam))
            (DPTheory.Paper12.gibbs1DMeasure R lam) =
          ENNReal.ofReal
            ((α - 1)⁻¹ * Real.log (Real.sinh ((2 * α - 1) * θ) / ((2 * α - 1) * Real.sinh θ)))
```

### `DPTheory.Paper12.gibbs1D_probPureDP` (`theorem`, L4170)

```lean
theorem DPTheory.Paper12.gibbs1D_probPureDP :
∀ {R lam : ℝ},
  0 < R →
    0 < lam →
      have θ := lam * R / 2;
      have M := fun b => DPTheory.Paper12.gibbs1DMeasure R (if b = true then -lam else lam);
      DPTheory.ProbPureDP M (fun x x_1 => True) (2 * θ)
```

### `DPTheory.Paper12.aligned_block_tv_recursion` (`theorem`, L4223)

```lean
theorem DPTheory.Paper12.aligned_block_tv_recursion :
∀ {d : ℕ → ℝ} {b : ℝ},
  0 ≤ b → d 0 ≤ b → (∀ (j : ℕ), d (j + 1) ≤ 1 / 2 * d j + b) → ∀ (j : ℕ), d j ≤ 2 * b
```

### `DPTheory.Paper12.aligned_block_tv_param_bounds` (`theorem`, L4233)

```lean
theorem DPTheory.Paper12.aligned_block_tv_param_bounds :
∀ {R L η σ : ℝ} {K₀ n : ℕ},
  0 ≤ R →
    0 ≤ L →
      0 < η →
        0 < σ →
          1 ≤ n →
            ↑K₀ ≤ R ^ 2 / (↑n * (η * σ) ^ 2) + 2 →
              have θ := DPTheory.Paper12.thetaParam R L η σ n;
              have b := L / σ * √(↑K₀ / ↑n);
              b ^ 2 ≤ θ ^ 2 + 2 * L ^ 2 / (↑n * σ ^ 2) ∧ 2 * b ≤ 2 * √2 * (θ + L / (σ * √↑n))
```

### `DPTheory.Paper12.abs_sub_pow_le_add_pow` (`theorem`, L4281)

```lean
theorem DPTheory.Paper12.abs_sub_pow_le_add_pow :
∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → ∀ (j : ℕ), |a - b| ^ j ≤ a ^ j + b ^ j
```

### `DPTheory.Paper12.choose_mul_factorial_le_pow` (`theorem`, L4294)

```lean
theorem DPTheory.Paper12.choose_mul_factorial_le_pow :
∀ (q j : ℕ), ↑(q.choose j) * ↑j.factorial ≤ ↑q ^ j
```

### `DPTheory.Paper12.sum_pow_div_factorial_le_exp_sub_two` (`theorem`, L4302)

```lean
theorem DPTheory.Paper12.sum_pow_div_factorial_le_exp_sub_two :
∀ (q : ℕ) {u : ℝ},
  0 ≤ u → u ≤ 1 → ∑ j ∈ Finset.Icc 2 q, u ^ j / ↑j.factorial ≤ (Real.exp 1 - 2) * u ^ 2
```

### `DPTheory.Paper12.first_order_tv_cancellation_renyiDiv` (`theorem`, L4355)

```lean
theorem DPTheory.Paper12.first_order_tv_cancellation_renyiDiv :
∀ {β : Type u_1} [inst : MeasurableSpace β] (μ ν₁ ν₂ : MeasureTheory.Measure β)
  [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν₁]
  [MeasureTheory.IsProbabilityMeasure ν₂],
  ν₁.AbsolutelyContinuous μ →
    ν₂.AbsolutelyContinuous μ →
      ∀ {q : ℕ},
        4 ≤ q →
          ∀ {p : ℝ},
            0 ≤ p →
              3 * ↑q * p ≤ 1 →
                (∀ (j : ℕ),
                    2 ≤ j →
                      j ≤ q →
                        DPTheory.Paper12.renyiIntegral (↑j) ν₁ μ ≤
                          ENNReal.ofReal (Real.exp (↑j - 1))) →
                  (∀ (j : ℕ),
                      2 ≤ j →
                        j ≤ q →
                          DPTheory.Paper12.renyiIntegral (↑j) ν₂ μ ≤
                            ENNReal.ofReal (Real.exp (↑j - 1))) →
                    have P := ENNReal.ofReal (1 - p) • μ + ENNReal.ofReal p • ν₁;
                    have R := ENNReal.ofReal (1 - p) • μ + ENNReal.ofReal p • ν₂;
                    DPTheory.Paper12.renyiIntegral (↑q) P R ≤
                        ENNReal.ofReal (1 + 4.26 * ↑q ^ 2 * p ^ 2) ∧
                      DPTheory.renyiDiv (↑q) P R ≤
                        ENNReal.ofReal (4.26 * (↑q ^ 2 / (↑q - 1)) * p ^ 2)
```

### `DPTheory.Paper12.first_order_tv_cancellation_q4` (`theorem`, L4738)

```lean
theorem DPTheory.Paper12.first_order_tv_cancellation_q4 :
∀ {β : Type u_1} [inst : MeasurableSpace β] (μ ν₁ ν₂ : MeasureTheory.Measure β)
  [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν₁]
  [MeasureTheory.IsProbabilityMeasure ν₂],
  ν₁.AbsolutelyContinuous μ →
    ν₂.AbsolutelyContinuous μ →
      ∀ {p : ℝ},
        0 ≤ p →
          12 * p ≤ 1 →
            (∀ (j : ℕ),
                2 ≤ j →
                  j ≤ 4 →
                    DPTheory.Paper12.renyiIntegral (↑j) ν₁ μ ≤ ENNReal.ofReal (Real.exp (↑j - 1))) →
              (∀ (j : ℕ),
                  2 ≤ j →
                    j ≤ 4 →
                      DPTheory.Paper12.renyiIntegral (↑j) ν₂ μ ≤
                        ENNReal.ofReal (Real.exp (↑j - 1))) →
                have P := ENNReal.ofReal (1 - p) • μ + ENNReal.ofReal p • ν₁;
                have R := ENNReal.ofReal (1 - p) • μ + ENNReal.ofReal p • ν₂;
                DPTheory.renyiDiv 4 P R ≤ ENNReal.ofReal (13.97 * p ^ 2)
```

### `DPTheory.Paper12.prop_real_alpha_ge_two` (`theorem`, L5011)

```lean
theorem DPTheory.Paper12.prop_real_alpha_ge_two :
∀ {β : Type u_1} [inst : MeasurableSpace β] {α θ L σ : ℝ} {n r : ℕ},
  2 ≤ α →
    0 ≤ θ →
      0 ≤ L →
        0 < σ →
          1 ≤ n →
            1 ≤ r →
              r ≤ n →
                α * (θ + L / (σ * √↑n)) ≤ 1 / (15 * √2) →
                  ∀ (P_T Q_T : MeasureTheory.Measure β) [MeasureTheory.IsProbabilityMeasure P_T]
                    [MeasureTheory.IsProbabilityMeasure Q_T],
                    (DPTheory.renyiDiv α P_T Q_T ≤
                          ENNReal.ofReal (5 / 2 * α ^ 2 * θ ^ 2 + 2 * α * L ^ 2 / (σ ^ 2 * ↑r)) ∨
                        ∃ p μ ν₁ ν₂,
                          MeasureTheory.IsProbabilityMeasure μ ∧
                            MeasureTheory.IsProbabilityMeasure ν₁ ∧
                              MeasureTheory.IsProbabilityMeasure ν₂ ∧
                                ν₁.AbsolutelyContinuous μ ∧
                                  ν₂.AbsolutelyContinuous μ ∧
                                    0 ≤ p ∧
                                      p ^ 2 ≤ 4 * (θ ^ 2 + 2 * L ^ 2 / (↑n * σ ^ 2)) ∧
                                        p ≤ 2 * √2 * (θ + L / (σ * √↑n)) ∧
                                          have q := ⌈2 * α⌉₊;
                                          have R_T :=
                                            ENNReal.ofReal (1 - p) • μ + ENNReal.ofReal p • ν₂;
                                          P_T = ENNReal.ofReal (1 - p) • μ + ENNReal.ofReal p • ν₁ ∧
                                            (∀ (j : ℕ),
                                                2 ≤ j →
                                                  j ≤ q →
                                                    DPTheory.Paper12.renyiIntegral (↑j) ν₁ μ ≤
                                                        ENNReal.ofReal (Real.exp (↑j - 1)) ∧
                                                      DPTheory.Paper12.renyiIntegral (↑j) ν₂ μ ≤
                                                        ENNReal.ofReal (Real.exp (↑j - 1))) ∧
                                              DPTheory.renyiDiv (2 * α - 1) R_T Q_T ≤
                                                ENNReal.ofReal
                                                  (5 * α ^ 2 * θ ^ 2 +
                                                    8 * α * L ^ 2 / (σ ^ 2 * ↑r))) →
                      DPTheory.renyiDiv α P_T Q_T ≤
                        ENNReal.ofReal (53 * α ^ 2 * θ ^ 2 + 198 * α * L ^ 2 / (σ ^ 2 * ↑r))
```

### `DPTheory.Paper12.prop_real_alpha_le_two` (`theorem`, L5169)

```lean
theorem DPTheory.Paper12.prop_real_alpha_le_two :
∀ {β : Type u_1} [inst : MeasurableSpace β] {θ L σ : ℝ} {n r : ℕ},
  0 ≤ θ →
    0 ≤ L →
      0 < σ →
        1 ≤ n →
          1 ≤ r →
            r ≤ n →
              θ + L / (σ * √↑n) ≤ 1 / (24 * √2) →
                ∀ (P_T Q_T : MeasureTheory.Measure β) [MeasureTheory.IsProbabilityMeasure P_T]
                  [MeasureTheory.IsProbabilityMeasure Q_T],
                  (DPTheory.renyiDiv 2 P_T Q_T ≤
                        ENNReal.ofReal (8 * θ ^ 2 + 4 * L ^ 2 / (σ ^ 2 * ↑r)) ∨
                      ∃ p μ ν₁ ν₂,
                        MeasureTheory.IsProbabilityMeasure μ ∧
                          MeasureTheory.IsProbabilityMeasure ν₁ ∧
                            MeasureTheory.IsProbabilityMeasure ν₂ ∧
                              ν₁.AbsolutelyContinuous μ ∧
                                ν₂.AbsolutelyContinuous μ ∧
                                  0 ≤ p ∧
                                    p ^ 2 ≤ 4 * (θ ^ 2 + 2 * L ^ 2 / (↑n * σ ^ 2)) ∧
                                      p ≤ 2 * √2 * (θ + L / (σ * √↑n)) ∧
                                        have R_T :=
                                          ENNReal.ofReal (1 - p) • μ + ENNReal.ofReal p • ν₂;
                                        P_T = ENNReal.ofReal (1 - p) • μ + ENNReal.ofReal p • ν₁ ∧
                                          (∀ (j : ℕ),
                                              2 ≤ j →
                                                j ≤ 4 →
                                                  DPTheory.Paper12.renyiIntegral (↑j) ν₁ μ ≤
                                                      ENNReal.ofReal (Real.exp (↑j - 1)) ∧
                                                    DPTheory.Paper12.renyiIntegral (↑j) ν₂ μ ≤
                                                      ENNReal.ofReal (Real.exp (↑j - 1))) ∧
                                            DPTheory.renyiDiv 3 R_T Q_T ≤
                                              ENNReal.ofReal
                                                (12 * θ ^ 2 + 12 * L ^ 2 / (σ ^ 2 * ↑r))) →
                    InformationTheory.klDiv P_T Q_T ≤
                        ENNReal.ofReal (96 * θ ^ 2 + 180 * L ^ 2 / (σ ^ 2 * ↑r)) ∧
                      ∀ (α : ℝ),
                        1 < α →
                          α ≤ 2 →
                            DPTheory.renyiDiv α P_T Q_T ≤
                              ENNReal.ofReal (96 * θ ^ 2 + 180 * L ^ 2 / (σ ^ 2 * ↑r))
```

### `DPTheory.Paper12.thm_bounded_rdp_probRDP` (`theorem`, L5255)

```lean
theorem DPTheory.Paper12.thm_bounded_rdp_probRDP :
∀ {α_in : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {M : α_in → MeasureTheory.Measure β}
  {Adj : α_in → α_in → Prop} {α θ L σ : ℝ} {n r : ℕ},
  1 < α →
    0 ≤ θ →
      0 ≤ L →
        0 < σ →
          1 ≤ n →
            1 ≤ r →
              r ≤ n →
                α * (θ + L / (σ * √↑n)) ≤ 1 / (24 * √2) →
                  (∀ (x : α_in), MeasureTheory.IsProbabilityMeasure (M x)) →
                    (∀ (x y : α_in),
                        Adj x y →
                          (2 ≤ α →
                              DPTheory.renyiDiv α (M x) (M y) ≤
                                  ENNReal.ofReal
                                    (5 / 2 * α ^ 2 * θ ^ 2 + 2 * α * L ^ 2 / (σ ^ 2 * ↑r)) ∨
                                ∃ p μ ν₁ ν₂,
                                  MeasureTheory.IsProbabilityMeasure μ ∧
                                    MeasureTheory.IsProbabilityMeasure ν₁ ∧
                                      MeasureTheory.IsProbabilityMeasure ν₂ ∧
                                        ν₁.AbsolutelyContinuous μ ∧
                                          ν₂.AbsolutelyContinuous μ ∧
                                            0 ≤ p ∧
                                              p ^ 2 ≤ 4 * (θ ^ 2 + 2 * L ^ 2 / (↑n * σ ^ 2)) ∧
                                                p ≤ 2 * √2 * (θ + L / (σ * √↑n)) ∧
                                                  have q := ⌈2 * α⌉₊;
                                                  have R_T :=
                                                    ENNReal.ofReal (1 - p) • μ +
                                                      ENNReal.ofReal p • ν₂;
                                                  M x =
                                                      ENNReal.ofReal (1 - p) • μ +
                                                        ENNReal.ofReal p • ν₁ ∧
                                                    (∀ (j : ℕ),
                                                        2 ≤ j →
                                                          j ≤ q →
                                                            DPTheory.Paper12.renyiIntegral (↑j) ν₁
                                                                  μ ≤
                                                                ENNReal.ofReal (Real.exp (↑j - 1)) ∧
                                                              DPTheory.Paper12.renyiIntegral (↑j) ν₂
                                                                  μ ≤
                                                                ENNReal.ofReal
                                                                  (Real.exp (↑j - 1))) ∧
                                                      DPTheory.renyiDiv (2 * α - 1) R_T (M y) ≤
                                                        ENNReal.ofReal
                                                          (5 * α ^ 2 * θ ^ 2 +
                                                            8 * α * L ^ 2 / (σ ^ 2 * ↑r))) ∧
                            (α < 2 →
                              DPTheory.renyiDiv 2 (M x) (M y) ≤
                                  ENNReal.ofReal (8 * θ ^ 2 + 4 * L ^ 2 / (σ ^ 2 * ↑r)) ∨
                                ∃ p μ ν₁ ν₂,
                                  MeasureTheory.IsProbabilityMeasure μ ∧
                                    MeasureTheory.IsProbabilityMeasure ν₁ ∧
                                      MeasureTheory.IsProbabilityMeasure ν₂ ∧
                                        ν₁.AbsolutelyContinuous μ ∧
                                          ν₂.AbsolutelyContinuous μ ∧
                                            0 ≤ p ∧
                                              p ^ 2 ≤ 4 * (θ ^ 2 + 2 * L ^ 2 / (↑n * σ ^ 2)) ∧
                                                p ≤ 2 * √2 * (θ + L / (σ * √↑n)) ∧
                                                  have R_T :=
                                                    ENNReal.ofReal (1 - p) • μ +
                                                      ENNReal.ofReal p • ν₂;
                                                  M x =
                                                      ENNReal.ofReal (1 - p) • μ +
                                                        ENNReal.ofReal p • ν₁ ∧
                                                    (∀ (j : ℕ),
                                                        2 ≤ j →
                                                          j ≤ 4 →
                                                            DPTheory.Paper12.renyiIntegral (↑j) ν₁
                                                                  μ ≤
                                                                ENNReal.ofReal (Real.exp (↑j - 1)) ∧
                                                              DPTheory.Paper12.renyiIntegral (↑j) ν₂
                                                                  μ ≤
                                                                ENNReal.ofReal
                                                                  (Real.exp (↑j - 1))) ∧
                                                      DPTheory.renyiDiv 3 R_T (M y) ≤
                                                        ENNReal.ofReal
                                                          (12 * θ ^ 2 +
                                                            12 * L ^ 2 / (σ ^ 2 * ↑r)))) →
                      DPTheory.ProbRDP M Adj α (96 * α ^ 2 * θ ^ 2 + 198 * α * L ^ 2 / (σ ^ 2 * ↑r))
```

### `DPTheory.Paper12.bind_ac_of_forall_ac` (`theorem`, L5329)

```lean
theorem DPTheory.Paper12.bind_ac_of_forall_ac :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace α] [inst_1 : MeasurableSpace β]
  (μ ν : MeasureTheory.Measure α) [MeasureTheory.IsProbabilityMeasure μ]
  [MeasureTheory.IsProbabilityMeasure ν] (K : α → MeasureTheory.Measure β),
  Measurable K →
    (∀ (x y : α), (K x).AbsolutelyContinuous (K y)) → (ν.bind K).AbsolutelyContinuous (μ.bind K)
```

### `DPTheory.Paper12.alignedBlock_pabi_tv_le` (`theorem`, L5362)

```lean
theorem DPTheory.Paper12.alignedBlock_pabi_tv_le :
∀ {β : Type u_1} [inst : MeasurableSpace β] {B n : ℕ} {η L σ : ℝ},
  1 ≤ B →
    1 ≤ n →
      0 < η →
        0 ≤ L →
          0 < σ →
            ∀ {P Q : MeasureTheory.Measure β} [MeasureTheory.IsProbabilityMeasure P]
              [MeasureTheory.IsProbabilityMeasure Q],
              DPTheory.Paper12.PABIChainBound P Q 0 (η * σ)
                  (DPTheory.Paper12.alignedBlockSensitivity B n (2 * η * L)) →
                InformationTheory.klDiv P Q ≤ ENNReal.ofReal (2 * L ^ 2 / σ ^ 2 * (↑B / ↑n)) ∧
                  DPTheory.tvProb P Q ≤ L / σ * √(↑B / ↑n)
```

### `DPTheory.Paper12.prefixAligned_pabi_tv_le` (`theorem`, L5481)

```lean
theorem DPTheory.Paper12.prefixAligned_pabi_tv_le :
∀ {β : Type u_1} [inst : MeasurableSpace β] {e₀ n k : ℕ} {η L σ : ℝ},
  1 ≤ e₀ →
    1 ≤ k →
      k ≤ n →
        0 < η →
          0 ≤ L →
            0 < σ →
              ∀ {P Q : MeasureTheory.Measure β} [MeasureTheory.IsProbabilityMeasure P]
                [MeasureTheory.IsProbabilityMeasure Q],
                DPTheory.Paper12.PABIChainBound P Q 0 (η * σ)
                    (DPTheory.Paper12.prefixAlignedSensitivity e₀ n k (2 * η * L)) →
                  DPTheory.tvProb P Q ≤ L / σ * √(↑e₀ / ↑n)
```

### `DPTheory.Paper12.suffixPayoffSchedule_exact_aligned_cost` (`theorem`, L5612)

```lean
theorem DPTheory.Paper12.suffixPayoffSchedule_exact_aligned_cost :
∀ {E n k K_last : ℕ} {s : ℝ},
  1 ≤ E →
    1 ≤ k →
      k ≤ n →
        have r := n - k + 1;
        ∑ t, DPTheory.Paper12.suffixPayoffSchedule E n k (K_last * n + r) s t ^ 2 =
          s ^ 2 * (↑K_last / ↑n + 1 / ↑r)
```

### `DPTheory.Paper12.aligned_checkpoint_tv_bound` (`theorem`, L5650)

```lean
theorem DPTheory.Paper12.aligned_checkpoint_tv_bound :
∀ {β : Type u_1} [inst : MeasurableSpace β] {E n k K₀ K_last : ℕ} {R L η σ : ℝ},
  1 ≤ E →
    1 ≤ n →
      1 ≤ k →
        k ≤ n →
          1 ≤ K₀ →
            K_last ≤ E - 1 →
              0 ≤ R →
                0 ≤ L →
                  0 < η →
                    0 < σ →
                      R ^ 2 / (↑n * (η * σ) ^ 2) ≤ ↑K₀ →
                        ∀ (P_ckpt Q_ckpt : ℕ → MeasureTheory.Measure β),
                          (∀ j ≤ (E - 1 - K_last) / K₀,
                              MeasureTheory.IsProbabilityMeasure (P_ckpt j)) →
                            (∀ j ≤ (E - 1 - K_last) / K₀,
                                MeasureTheory.IsProbabilityMeasure (Q_ckpt j)) →
                              ∀
                                (K_blk K_blk' :
                                  Fin ((E - 1 - K_last) / K₀) → β → MeasureTheory.Measure β),
                                (∀ (j : Fin ((E - 1 - K_last) / K₀)), Measurable (K_blk j)) →
                                  (∀ (j : Fin ((E - 1 - K_last) / K₀)) (x : β),
                                      MeasureTheory.IsProbabilityMeasure (K_blk j x)) →
                                    (∀ (j : Fin ((E - 1 - K_last) / K₀)), Measurable (K_blk' j)) →
                                      (∀ (j : Fin ((E - 1 - K_last) / K₀)) (x : β),
                                          MeasureTheory.IsProbabilityMeasure (K_blk' j x)) →
                                        ((E - 1 - K_last) % K₀ = 0 → P_ckpt 0 = Q_ckpt 0) →
                                          (1 ≤ (E - 1 - K_last) % K₀ →
                                              DPTheory.Paper12.PABIChainBound (P_ckpt 0) (Q_ckpt 0)
                                                0 (η * σ)
                                                (DPTheory.Paper12.prefixAlignedSensitivity
                                                  ((E - 1 - K_last) % K₀) n k (2 * η * L))) →
                                            (∀ (j : Fin ((E - 1 - K_last) / K₀)),
                                                P_ckpt (↑j + 1) = (P_ckpt ↑j).bind (K_blk j) ∧
                                                  Q_ckpt (↑j + 1) = (Q_ckpt ↑j).bind (K_blk' j)) →
                                              (∀ (j : Fin ((E - 1 - K_last) / K₀)) (x y : β),
                                                  DPTheory.Paper12.PABIChainBound (K_blk j x)
                                                    (K_blk j y) R (η * σ) fun x => 0) →
                                                (∀ (j : Fin ((E - 1 - K_last) / K₀)),
                                                    DPTheory.Paper12.PABIChainBound
                                                      ((Q_ckpt ↑j).bind (K_blk j))
                                                      ((Q_ckpt ↑j).bind (K_blk' j)) 0 (η * σ)
                                                      (DPTheory.Paper12.alignedBlockSensitivity K₀ n
                                                        (2 * η * L))) →
                                                  DPTheory.tvProb (P_ckpt ((E - 1 - K_last) / K₀))
                                                      (Q_ckpt ((E - 1 - K_last) / K₀)) ≤
                                                    2 * (L / σ * √(↑K₀ / ↑n))
```

### `DPTheory.Paper12.thm_bounded_rdp_chain_kl` (`theorem`, L5739)

```lean
theorem DPTheory.Paper12.thm_bounded_rdp_chain_kl :
∀ {β : Type u_1} [inst : MeasurableSpace β] {E n k K₀ : ℕ} {R L η σ : ℝ},
  1 ≤ E →
    1 ≤ n →
      1 ≤ k →
        k ≤ n →
          1 ≤ K₀ →
            0 ≤ R →
              0 ≤ L →
                0 < η →
                  0 < σ →
                    R ^ 2 / (↑n * (η * σ) ^ 2) ≤ ↑K₀ →
                      ↑K₀ ≤ R ^ 2 / (↑n * (η * σ) ^ 2) + 2 →
                        DPTheory.Paper12.thetaParam R L η σ n + L / (σ * √↑n) ≤ 1 / (24 * √2) →
                          ∀ (P_T Q_T : MeasureTheory.Measure β)
                            [MeasureTheory.IsProbabilityMeasure P_T]
                            [MeasureTheory.IsProbabilityMeasure Q_T],
                            (E - 1 < max 1 ⌈4 * R ^ 2 / (2 * ↑n * (η * σ) ^ 2)⌉₊ →
                                DPTheory.Paper12.PABIChainBound P_T Q_T 0 (η * σ)
                                  (DPTheory.Paper12.cyclicSensitivity E n k (2 * η * L))) →
                              (max 1 ⌈4 * R ^ 2 / (2 * ↑n * (η * σ) ^ 2)⌉₊ ≤ E - 1 →
                                  have K_last := max 1 ⌈4 * R ^ 2 / (2 * ↑n * (η * σ) ^ 2)⌉₊;
                                  have m := (E - 1 - K_last) / K₀;
                                  have e₀ := (E - 1 - K_last) % K₀;
                                  have r := n - k + 1;
                                  ∃ P_ckpt Q_ckpt K_blk K_blk' K_D,
                                    (∀ j ≤ m, MeasureTheory.IsProbabilityMeasure (P_ckpt j)) ∧
                                      (∀ j ≤ m, MeasureTheory.IsProbabilityMeasure (Q_ckpt j)) ∧
                                        (∀ (j : Fin m), Measurable (K_blk j)) ∧
                                          (∀ (j : Fin m) (x : β),
                                              MeasureTheory.IsProbabilityMeasure (K_blk j x)) ∧
                                            (∀ (j : Fin m), Measurable (K_blk' j)) ∧
                                              (∀ (j : Fin m) (x : β),
                                                  MeasureTheory.IsProbabilityMeasure (K_blk' j x)) ∧
                                                Measurable K_D ∧
                                                  (∀ (x : β),
                                                      MeasureTheory.IsProbabilityMeasure (K_D x)) ∧
                                                    (e₀ = 0 → P_ckpt 0 = Q_ckpt 0) ∧
                                                      (1 ≤ e₀ →
                                                          DPTheory.Paper12.PABIChainBound (P_ckpt 0)
                                                            (Q_ckpt 0) 0 (η * σ)
                                                            (DPTheory.Paper12.prefixAlignedSensitivity
                                                              e₀ n k (2 * η * L))) ∧
                                                        (∀ (j : Fin m),
                                                            P_ckpt (↑j + 1) =
                                                                (P_ckpt ↑j).bind (K_blk j) ∧
                                                              Q_ckpt (↑j + 1) =
                                                                (Q_ckpt ↑j).bind (K_blk' j)) ∧
                                                          (∀ (j : Fin m) (x y : β),
                                                              DPTheory.Paper12.PABIChainBound
                                                                (K_blk j x) (K_blk j y) R (η * σ)
                                                                fun x => 0) ∧
                                                            (∀ (j : Fin m),
                                                                DPTheory.Paper12.PABIChainBound
                                                                  ((Q_ckpt ↑j).bind (K_blk j))
                                                                  ((Q_ckpt ↑j).bind (K_blk' j)) 0
                                                                  (η * σ)
                                                                  (DPTheory.Paper12.alignedBlockSensitivity
                                                                    K₀ n (2 * η * L))) ∧
                                                              P_T = (P_ckpt m).bind K_D ∧
                                                                (∀ (x y : β),
                                                                    DPTheory.Paper12.PABIChainBound
                                                                      (K_D x) (K_D y) R (η * σ)
                                                                      fun x => 0) ∧
                                                                  DPTheory.Paper12.PABIChainBound
                                                                    ((Q_ckpt m).bind K_D) Q_T 0
                                                                    (η * σ)
                                                                    (DPTheory.Paper12.suffixCyclicSensitivity
                                                                      E n k (K_last * n + r)
                                                                      (2 * η * L))) →
                                InformationTheory.klDiv P_T Q_T ≤
                                    ENNReal.ofReal
                                      (96 * DPTheory.Paper12.thetaParam R L η σ n ^ 2 +
                                        180 * L ^ 2 / (σ ^ 2 * ↑(n - k + 1))) ∧
                                  ∀ (α : ℝ),
                                    1 < α →
                                      α ≤ 2 →
                                        DPTheory.renyiDiv α P_T Q_T ≤
                                          ENNReal.ofReal
                                            (96 * DPTheory.Paper12.thetaParam R L η σ n ^ 2 +
                                              180 * L ^ 2 / (σ ^ 2 * ↑(n - k + 1)))
```

### `DPTheory.Paper12.thm_bounded_rdp_chain` (`theorem`, L5926)

```lean
theorem DPTheory.Paper12.thm_bounded_rdp_chain :
∀ {β : Type u_1} [inst : MeasurableSpace β] {E n k K₀ : ℕ} {α R L η σ : ℝ},
  1 ≤ E →
    1 ≤ n →
      1 ≤ k →
        k ≤ n →
          1 ≤ K₀ →
            1 < α →
              0 ≤ R →
                0 ≤ L →
                  0 < η →
                    0 < σ →
                      R ^ 2 / (↑n * (η * σ) ^ 2) ≤ ↑K₀ →
                        ↑K₀ ≤ R ^ 2 / (↑n * (η * σ) ^ 2) + 2 →
                          α * (DPTheory.Paper12.thetaParam R L η σ n + L / (σ * √↑n)) ≤
                              1 / (24 * √2) →
                            ∀ (P_T Q_T : MeasureTheory.Measure β)
                              [MeasureTheory.IsProbabilityMeasure P_T]
                              [MeasureTheory.IsProbabilityMeasure Q_T],
                              (E - 1 <
                                    max 1
                                      ⌈↑(if 2 ≤ α then ⌈2 * α⌉₊ else 4) * R ^ 2 /
                                          (2 * ↑n * (η * σ) ^ 2)⌉₊ →
                                  DPTheory.Paper12.PABIChainBound P_T Q_T 0 (η * σ)
                                    (DPTheory.Paper12.cyclicSensitivity E n k (2 * η * L))) →
                                (max 1
                                        ⌈↑(if 2 ≤ α then ⌈2 * α⌉₊ else 4) * R ^ 2 /
                                            (2 * ↑n * (η * σ) ^ 2)⌉₊ ≤
                                      E - 1 →
                                    have K_last :=
                                      max 1
                                        ⌈↑(if 2 ≤ α then ⌈2 * α⌉₊ else 4) * R ^ 2 /
                                            (2 * ↑n * (η * σ) ^ 2)⌉₊;
                                    have m := (E - 1 - K_last) / K₀;
                                    have e₀ := (E - 1 - K_last) % K₀;
                                    have r := n - k + 1;
                                    ∃ P_ckpt Q_ckpt K_blk K_blk' K_D,
                                      (∀ j ≤ m, MeasureTheory.IsProbabilityMeasure (P_ckpt j)) ∧
                                        (∀ j ≤ m, MeasureTheory.IsProbabilityMeasure (Q_ckpt j)) ∧
                                          (∀ (j : Fin m), Measurable (K_blk j)) ∧
                                            (∀ (j : Fin m) (x : β),
                                                MeasureTheory.IsProbabilityMeasure (K_blk j x)) ∧
                                              (∀ (j : Fin m), Measurable (K_blk' j)) ∧
                                                (∀ (j : Fin m) (x : β),
                                                    MeasureTheory.IsProbabilityMeasure
                                                      (K_blk' j x)) ∧
                                                  Measurable K_D ∧
                                                    (∀ (x : β),
                                                        MeasureTheory.IsProbabilityMeasure
                                                          (K_D x)) ∧
                                                      (e₀ = 0 → P_ckpt 0 = Q_ckpt 0) ∧
                                                        (1 ≤ e₀ →
                                                            DPTheory.Paper12.PABIChainBound
                                                              (P_ckpt 0) (Q_ckpt 0) 0 (η * σ)
                                                              (DPTheory.Paper12.prefixAlignedSensitivity
                                                                e₀ n k (2 * η * L))) ∧
                                                          (∀ (j : Fin m),
                                                              P_ckpt (↑j + 1) =
                                                                  (P_ckpt ↑j).bind (K_blk j) ∧
                                                                Q_ckpt (↑j + 1) =
                                                                  (Q_ckpt ↑j).bind (K_blk' j)) ∧
                                                            (∀ (j : Fin m) (x y : β),
                                                                DPTheory.Paper12.PABIChainBound
                                                                  (K_blk j x) (K_blk j y) R (η * σ)
                                                                  fun x => 0) ∧
                                                              (∀ (j : Fin m),
                                                                  DPTheory.Paper12.PABIChainBound
                                                                    ((Q_ckpt ↑j).bind (K_blk j))
                                                                    ((Q_ckpt ↑j).bind (K_blk' j)) 0
                                                                    (η * σ)
                                                                    (DPTheory.Paper12.alignedBlockSensitivity
                                                                      K₀ n (2 * η * L))) ∧
                                                                P_T = (P_ckpt m).bind K_D ∧
                                                                  (∀ (x y : β),
                                                                      DPTheory.Paper12.PABIChainBound
                                                                        (K_D x) (K_D y) R (η * σ)
                                                                        fun x => 0) ∧
                                                                    DPTheory.Paper12.PABIChainBound
                                                                      ((Q_ckpt m).bind K_D) Q_T 0
                                                                      (η * σ)
                                                                      (DPTheory.Paper12.suffixCyclicSensitivity
                                                                        E n k (K_last * n + r)
                                                                        (2 * η * L))) →
                                  DPTheory.renyiDiv α P_T Q_T ≤
                                    ENNReal.ofReal
                                      (96 * α ^ 2 * DPTheory.Paper12.thetaParam R L η σ n ^ 2 +
                                        198 * α * L ^ 2 / (σ ^ 2 * ↑(n - k + 1)))
```

### `DPTheory.Paper12.thm_bounded_rdp_chain_probRDP` (`theorem`, L6180)

```lean
theorem DPTheory.Paper12.thm_bounded_rdp_chain_probRDP :
∀ {α_in : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {M : α_in → MeasureTheory.Measure β}
  {Adj : α_in → α_in → Prop} {E n k K₀ : ℕ} {α R L η σ : ℝ},
  1 ≤ E →
    1 ≤ n →
      1 ≤ k →
        k ≤ n →
          1 ≤ K₀ →
            1 < α →
              0 ≤ R →
                0 ≤ L →
                  0 < η →
                    0 < σ →
                      R ^ 2 / (↑n * (η * σ) ^ 2) ≤ ↑K₀ →
                        ↑K₀ ≤ R ^ 2 / (↑n * (η * σ) ^ 2) + 2 →
                          α * (DPTheory.Paper12.thetaParam R L η σ n + L / (σ * √↑n)) ≤
                              1 / (24 * √2) →
                            (∀ (x : α_in), MeasureTheory.IsProbabilityMeasure (M x)) →
                              (∀ (x y : α_in),
                                  Adj x y →
                                    E - 1 <
                                        max 1
                                          ⌈↑(if 2 ≤ α then ⌈2 * α⌉₊ else 4) * R ^ 2 /
                                              (2 * ↑n * (η * σ) ^ 2)⌉₊ →
                                      DPTheory.Paper12.PABIChainBound (M x) (M y) 0 (η * σ)
                                        (DPTheory.Paper12.cyclicSensitivity E n k (2 * η * L))) →
                                (∀ (x y : α_in),
                                    Adj x y →
                                      max 1
                                            ⌈↑(if 2 ≤ α then ⌈2 * α⌉₊ else 4) * R ^ 2 /
                                                (2 * ↑n * (η * σ) ^ 2)⌉₊ ≤
                                          E - 1 →
                                        let K_last :=
                                          max 1
                                            ⌈↑(if 2 ≤ α then ⌈2 * α⌉₊ else 4) * R ^ 2 /
                                                (2 * ↑n * (η * σ) ^ 2)⌉₊;
                                        let m := (E - 1 - K_last) / K₀;
                                        have e₀ := (E - 1 - K_last) % K₀;
                                        have r := n - k + 1;
                                        ∃ P_ckpt Q_ckpt K_blk K_blk' K_D,
                                          (∀ j ≤ m, MeasureTheory.IsProbabilityMeasure (P_ckpt j)) ∧
                                            (∀ j ≤ m,
                                                MeasureTheory.IsProbabilityMeasure (Q_ckpt j)) ∧
                                              (∀ (j : Fin m), Measurable (K_blk j)) ∧
                                                (∀ (j : Fin m) (z : β),
                                                    MeasureTheory.IsProbabilityMeasure
                                                      (K_blk j z)) ∧
                                                  (∀ (j : Fin m), Measurable (K_blk' j)) ∧
                                                    (∀ (j : Fin m) (z : β),
                                                        MeasureTheory.IsProbabilityMeasure
                                                          (K_blk' j z)) ∧
                                                      Measurable K_D ∧
                                                        (∀ (z : β),
                                                            MeasureTheory.IsProbabilityMeasure
                                                              (K_D z)) ∧
                                                          (e₀ = 0 → P_ckpt 0 = Q_ckpt 0) ∧
                                                            (1 ≤ e₀ →
                                                                DPTheory.Paper12.PABIChainBound
                                                                  (P_ckpt 0) (Q_ckpt 0) 0 (η * σ)
                                                                  (DPTheory.Paper12.prefixAlignedSensitivity
                                                                    e₀ n k (2 * η * L))) ∧
                                                              (∀ (j : Fin m),
                                                                  P_ckpt (↑j + 1) =
                                                                      (P_ckpt ↑j).bind (K_blk j) ∧
                                                                    Q_ckpt (↑j + 1) =
                                                                      (Q_ckpt ↑j).bind (K_blk' j)) ∧
                                                                (∀ (j : Fin m) (u v : β),
                                                                    DPTheory.Paper12.PABIChainBound
                                                                      (K_blk j u) (K_blk j v) R
                                                                      (η * σ) fun x => 0) ∧
                                                                  (∀ (j : Fin m),
                                                                      DPTheory.Paper12.PABIChainBound
                                                                        ((Q_ckpt ↑j).bind (K_blk j))
                                                                        ((Q_ckpt ↑j).bind
                                                                          (K_blk' j))
                                                                        0 (η * σ)
                                                                        (DPTheory.Paper12.alignedBlockSensitivity
                                                                          K₀ n (2 * η * L))) ∧
                                                                    M x = (P_ckpt m).bind K_D ∧
                                                                      (∀ (u v : β), ⋯) ∧
                                                                        DPTheory.Paper12.PABIChainBound
                                                                          ((Q_ckpt m).bind K_D)
                                                                          (M y) 0 (η * σ) ⋯) →
                                  DPTheory.ProbRDP M Adj α
                                    (96 * α ^ 2 * DPTheory.Paper12.thetaParam R L η σ n ^ 2 +
                                      198 * α * L ^ 2 / (σ ^ 2 * ↑(n - k + 1)))
```

### `DPTheory.Paper12.epochShiftedSchedule_admissible` (`theorem`, L6254)

```lean
theorem DPTheory.Paper12.epochShiftedSchedule_admissible :
∀ {B n : ℕ} {s : ℝ} (hB : 2 ≤ B),
  1 ≤ n →
    0 ≤ s →
      ∀ (v : Fin B → Fin n),
        DPTheory.Paper12.IsAdmissibleShiftSchedule 0 (DPTheory.Paper12.shuffledSensitivity v s)
          (DPTheory.Paper12.epochShiftedSchedule hB v s)
```

### `DPTheory.Paper12.epochShiftedSchedule_sum_sq` (`theorem`, L6479)

```lean
theorem DPTheory.Paper12.epochShiftedSchedule_sum_sq :
∀ {B n : ℕ} {s : ℝ} (hB : 2 ≤ B),
  1 ≤ n →
    ∀ (v : Fin B → Fin n),
      have rB := n - ↑(v ⟨B - 1, ⋯⟩);
      ∑ t, DPTheory.Paper12.epochShiftedSchedule hB v s t ^ 2 = s ^ 2 * ((↑B + 1) / ↑n + 1 / ↑rB)
```

### `DPTheory.Paper12.harmonicNumber_le_one_add_log` (`theorem`, L6528)

```lean
theorem DPTheory.Paper12.harmonicNumber_le_one_add_log :
∀ {n : ℕ}, 1 ≤ n → DPTheory.Paper12.harmonicNumber n ≤ 1 + Real.log ↑n
```

### `DPTheory.Paper12.exp_avg_inv_le_exp` (`theorem`, L6554)

```lean
theorem DPTheory.Paper12.exp_avg_inv_le_exp :
∀ {c : ℝ} {n : ℕ},
  0 ≤ c →
    c ≤ 1 →
      1 ≤ n →
        1 / ↑n * ∑ r ∈ Finset.Icc 1 n, Real.exp (c / ↑r) ≤
          Real.exp ((Real.exp 1 - 1) * c * (1 + Real.log ↑n) / ↑n)
```

### `DPTheory.Paper12.epochShifted_pabi_all_B` (`theorem`, L6597)

```lean
theorem DPTheory.Paper12.epochShifted_pabi_all_B :
∀ {β : Type u_1} [inst : MeasurableSpace β] {B n : ℕ} {η L σ : ℝ} (hB : 1 ≤ B),
  1 ≤ n →
    0 < η →
      0 ≤ L →
        0 < σ →
          ∀ (v : Fin B → Fin n) {P Q : MeasureTheory.Measure β},
            DPTheory.Paper12.PABIChainBound P Q 0 (η * σ)
                (DPTheory.Paper12.shuffledSensitivity v (2 * η * L)) →
              have rB := n - ↑(v ⟨B - 1, ⋯⟩);
              (∀ (α : ℝ),
                  1 < α →
                    DPTheory.renyiDiv α P Q ≤
                      ENNReal.ofReal (2 * α * L ^ 2 / σ ^ 2 * ((↑B + 1) / ↑n + 1 / ↑rB))) ∧
                InformationTheory.klDiv P Q ≤
                  ENNReal.ofReal (2 * L ^ 2 / σ ^ 2 * ((↑B + 1) / ↑n + 1 / ↑rB))
```

### `DPTheory.Paper12.sum_inv_sub_fin` (`theorem`, L6691)

```lean
theorem DPTheory.Paper12.sum_inv_sub_fin :
∀ (n : ℕ), ∑ j, 1 / ↑(n - ↑j) = DPTheory.Paper12.harmonicNumber n
```

### `DPTheory.Paper12.finAvgMeasure_bind_right` (`theorem`, L6704)

```lean
theorem DPTheory.Paper12.finAvgMeasure_bind_right :
∀ {ι : Type u_1} {α : Type u_2} {β : Type u_3} [inst : Fintype ι] [Nonempty ι]
  [inst_2 : MeasurableSpace α] [inst_3 : MeasurableSpace β] (P : MeasureTheory.Measure α)
  (K : ι → α → MeasureTheory.Measure β),
  (∀ (i : ι), Measurable (K i)) →
    (P.bind fun x => DPTheory.Paper12.finAvgMeasure fun i => K i x) =
      DPTheory.Paper12.finAvgMeasure fun i => P.bind (K i)
```

### `DPTheory.Paper12.finAvgMeasure_ac_of_forall_ac` (`theorem`, L6731)

```lean
theorem DPTheory.Paper12.finAvgMeasure_ac_of_forall_ac :
∀ {ι : Type u_1} {β : Type u_2} [inst : Fintype ι] [Nonempty ι] [inst_2 : MeasurableSpace β]
  (P Q : ι → MeasureTheory.Measure β),
  (∀ (i : ι), (P i).AbsolutelyContinuous (Q i)) →
    (DPTheory.Paper12.finAvgMeasure P).AbsolutelyContinuous (DPTheory.Paper12.finAvgMeasure Q)
```

### `DPTheory.Paper12.tvProb_finAvg_le` (`theorem`, L6743)

```lean
theorem DPTheory.Paper12.tvProb_finAvg_le :
∀ {ι : Type u_1} {β : Type u_2} [inst : Fintype ι] [Nonempty ι] [inst_2 : MeasurableSpace β]
  (P Q : ι → MeasureTheory.Measure β) [∀ (i : ι), MeasureTheory.IsProbabilityMeasure (P i)]
  [∀ (i : ι), MeasureTheory.IsProbabilityMeasure (Q i)],
  DPTheory.tvProb (DPTheory.Paper12.finAvgMeasure P) (DPTheory.Paper12.finAvgMeasure Q) ≤
    (↑(Fintype.card ι))⁻¹ * ∑ i, DPTheory.tvProb (P i) (Q i)
```

### `DPTheory.Paper12.bind_finAvgMeasure` (`theorem`, L6767)

```lean
theorem DPTheory.Paper12.bind_finAvgMeasure :
∀ {ι : Type u_1} {α : Type u_2} {β : Type u_3} [inst : Fintype ι] [Nonempty ι]
  [inst_2 : MeasurableSpace α] [inst_3 : MeasurableSpace β] (P : MeasureTheory.Measure α)
  (K : ι → α → MeasureTheory.Measure β),
  (∀ (i : ι), Measurable (K i)) →
    (P.bind fun x => DPTheory.Paper12.finAvgMeasure fun i => K i x) =
      DPTheory.Paper12.finAvgMeasure fun i => P.bind (K i)
```

### `DPTheory.Paper12.perm_finAvg_visit_offset_eq` (`theorem`, L6788)

```lean
theorem DPTheory.Paper12.perm_finAvg_visit_offset_eq :
∀ {n : ℕ},
  1 ≤ n →
    ∀ (j_star : Fin n) (F : Fin n → ℝ),
      (↑(Fintype.card (Equiv.Perm (Fin n))))⁻¹ * ∑ p, F ((Equiv.symm p) j_star) = (↑n)⁻¹ * ∑ r, F r
```

### `DPTheory.Paper12.shuffled_prefix_tv_bound` (`theorem`, L6850)

```lean
theorem DPTheory.Paper12.shuffled_prefix_tv_bound :
∀ {ι_blk : Type u_1} {β : Type u_2} [inst : Fintype ι_blk] [Nonempty ι_blk]
  [inst_2 : MeasurableSpace β] {E n K₀ K_last : ℕ} {R L η σ : ℝ},
  1 ≤ E →
    1 ≤ n →
      ∀ (hK₀ : 1 ≤ K₀),
        K_last < E →
          0 ≤ R →
            0 ≤ L →
              0 < η →
                0 < σ →
                  R ^ 2 / (↑n * (η * σ) ^ 2) ≤ ↑K₀ →
                    ↑K₀ ≤ R ^ 2 / (↑n * (η * σ) ^ 2) + 2 →
                      ∀ (P_ckpt Q_ckpt : ℕ → MeasureTheory.Measure β),
                        (∀ j ≤ (E - K_last) / K₀, MeasureTheory.IsProbabilityMeasure (P_ckpt j)) →
                          (∀ j ≤ (E - K_last) / K₀, MeasureTheory.IsProbabilityMeasure (Q_ckpt j)) →
                            ((E - K_last) % K₀ = 0 → P_ckpt 0 = Q_ckpt 0) →
                              (∀ (he0 : 1 ≤ (E - K_last) % K₀),
                                  ∃ P0_π Q0_π v0,
                                    (∀ (perm : ι_blk × Fin n),
                                        MeasureTheory.IsProbabilityMeasure (P0_π perm)) ∧
                                      (∀ (perm : ι_blk × Fin n),
                                          MeasureTheory.IsProbabilityMeasure (Q0_π perm)) ∧
                                        P_ckpt 0 = DPTheory.Paper12.finAvgMeasure P0_π ∧
                                          Q_ckpt 0 = DPTheory.Paper12.finAvgMeasure Q0_π ∧
                                            (∀ (perm : ι_blk × Fin n),
                                                v0 perm ⟨(E - K_last) % K₀ - 1, ⋯⟩ = perm.2) ∧
                                              ∀ (perm : ι_blk × Fin n),
                                                DPTheory.Paper12.PABIChainBound (P0_π perm)
                                                  (Q0_π perm) 0 (η * σ)
                                                  (DPTheory.Paper12.shuffledSensitivity (v0 perm)
                                                    (2 * η * L))) →
                                ∀
                                  (K_blk K_blk' :
                                    Fin ((E - K_last) / K₀) →
                                      ι_blk × Fin n → β → MeasureTheory.Measure β)
                                  (v_blk :
                                    Fin ((E - K_last) / K₀) → ι_blk × Fin n → Fin K₀ → Fin n),
                                  (∀ (j : Fin ((E - K_last) / K₀)) (perm : ι_blk × Fin n),
                                      Measurable (K_blk j perm)) →
                                    (∀ (j : Fin ((E - K_last) / K₀)) (perm : ι_blk × Fin n) (x : β),
                                        MeasureTheory.IsProbabilityMeasure (K_blk j perm x)) →
                                      (∀ (j : Fin ((E - K_last) / K₀)) (perm : ι_blk × Fin n),
                                          Measurable (K_blk' j perm)) →
                                        (∀ (j : Fin ((E - K_last) / K₀)) (perm : ι_blk × Fin n)
                                            (x : β),
                                            MeasureTheory.IsProbabilityMeasure (K_blk' j perm x)) →
                                          (∀ (j : Fin ((E - K_last) / K₀)) (perm : ι_blk × Fin n),
                                              v_blk j perm ⟨K₀ - 1, ⋯⟩ = perm.2) →
                                            (∀ (j : Fin ((E - K_last) / K₀)),
                                                (P_ckpt (↑j + 1) =
                                                    DPTheory.Paper12.finAvgMeasure fun perm =>
                                                      (P_ckpt ↑j).bind (K_blk j perm)) ∧
                                                  Q_ckpt (↑j + 1) =
                                                    DPTheory.Paper12.finAvgMeasure fun perm =>
                                                      (Q_ckpt ↑j).bind (K_blk' j perm)) →
                                              (∀ (j : Fin ((E - K_last) / K₀))
                                                  (perm : ι_blk × Fin n) (x y : β),
                                                  DPTheory.Paper12.PABIChainBound (K_blk j perm x)
                                                    (K_blk j perm y) R (η * σ) fun x => 0) →
                                                (∀ (j : Fin ((E - K_last) / K₀))
                                                    (perm : ι_blk × Fin n),
                                                    DPTheory.Paper12.PABIChainBound
                                                      ((Q_ckpt ↑j).bind (K_blk j perm))
                                                      ((Q_ckpt ↑j).bind (K_blk' j perm)) 0 (η * σ)
                                                      (DPTheory.Paper12.shuffledSensitivity
                                                        (v_blk j perm) (2 * η * L))) →
                                                  DPTheory.tvProb (P_ckpt ((E - K_last) / K₀))
                                                      (Q_ckpt ((E - K_last) / K₀)) ≤
                                                    2 * DPTheory.Paper12.thetaParam R L η σ n +
                                                      4 * L * √(1 + Real.log ↑n) / (σ * √↑n)
```

### `DPTheory.Paper12.cor_shuffling_kl_unrestricted` (`theorem`, L7078)

```lean
theorem DPTheory.Paper12.cor_shuffling_kl_unrestricted :
∀ {ι_prev : Type u_1} {β : Type u_2} [inst : Fintype ι_prev] [Nonempty ι_prev]
  [inst_2 : MeasurableSpace β] {E n K₀ : ℕ} {R L η σ : ℝ} (hE : 1 ≤ E),
  1 ≤ n →
    ∀ (hK₀ : 1 ≤ K₀),
      0 ≤ R →
        0 ≤ L →
          0 < η →
            0 < σ →
              R ^ 2 / (↑n * (η * σ) ^ 2) ≤ ↑K₀ →
                ↑K₀ ≤ R ^ 2 / (↑n * (η * σ) ^ 2) + 2 →
                  DPTheory.Paper12.thetaParam R L η σ n + L * √(1 + Real.log ↑n) / (σ * √↑n) ≤
                      1 / 48 →
                    ∀ (P_T Q_T : MeasureTheory.Measure β) [MeasureTheory.IsProbabilityMeasure P_T]
                      [MeasureTheory.IsProbabilityMeasure Q_T],
                      (E ≤ max 1 ⌈2 * R ^ 2 / (↑n * (η * σ) ^ 2)⌉₊ →
                          ∃ P_π Q_π v,
                            (∀ (perm : ι_prev × Fin n),
                                MeasureTheory.IsProbabilityMeasure (P_π perm)) ∧
                              (∀ (perm : ι_prev × Fin n),
                                  MeasureTheory.IsProbabilityMeasure (Q_π perm)) ∧
                                P_T = DPTheory.Paper12.finAvgMeasure P_π ∧
                                  Q_T = DPTheory.Paper12.finAvgMeasure Q_π ∧
                                    (∀ (perm : ι_prev × Fin n), v perm ⟨E - 1, ⋯⟩ = perm.2) ∧
                                      ∀ (perm : ι_prev × Fin n),
                                        DPTheory.Paper12.PABIChainBound (P_π perm) (Q_π perm) 0
                                          (η * σ)
                                          (DPTheory.Paper12.shuffledSensitivity (v perm)
                                            (2 * η * L))) →
                        (max 1 ⌈2 * R ^ 2 / (↑n * (η * σ) ^ 2)⌉₊ < E →
                            let K_last := max 1 ⌈2 * R ^ 2 / (↑n * (η * σ) ^ 2)⌉₊;
                            have m := (E - K_last) / K₀;
                            let e₀ := (E - K_last) % K₀;
                            ∃ P_ckpt Q_ckpt K_blk K_blk' v_blk K_D K_D' v,
                              (∀ j ≤ m, MeasureTheory.IsProbabilityMeasure (P_ckpt j)) ∧
                                (∀ j ≤ m, MeasureTheory.IsProbabilityMeasure (Q_ckpt j)) ∧
                                  (e₀ = 0 → P_ckpt 0 = Q_ckpt 0) ∧
                                    (∀ (he0 : 1 ≤ e₀),
                                        ∃ P0_π Q0_π v0,
                                          (∀ (perm : ι_prev × Fin n),
                                              MeasureTheory.IsProbabilityMeasure (P0_π perm)) ∧
                                            (∀ (perm : ι_prev × Fin n),
                                                MeasureTheory.IsProbabilityMeasure (Q0_π perm)) ∧
                                              P_ckpt 0 = DPTheory.Paper12.finAvgMeasure P0_π ∧
                                                Q_ckpt 0 = DPTheory.Paper12.finAvgMeasure Q0_π ∧
                                                  (∀ (perm : ι_prev × Fin n),
                                                      v0 perm ⟨e₀ - 1, ⋯⟩ = perm.2) ∧
                                                    ∀ (perm : ι_prev × Fin n),
                                                      DPTheory.Paper12.PABIChainBound (P0_π perm)
                                                        (Q0_π perm) 0 (η * σ)
                                                        (DPTheory.Paper12.shuffledSensitivity
                                                          (v0 perm) (2 * η * L))) ∧
                                      (∀ (j : Fin m) (perm : ι_prev × Fin n),
                                          Measurable (K_blk j perm)) ∧
                                        (∀ (j : Fin m) (perm : ι_prev × Fin n) (x : β),
                                            MeasureTheory.IsProbabilityMeasure (K_blk j perm x)) ∧
                                          (∀ (j : Fin m) (perm : ι_prev × Fin n),
                                              Measurable (K_blk' j perm)) ∧
                                            (∀ (j : Fin m) (perm : ι_prev × Fin n) (x : β),
                                                MeasureTheory.IsProbabilityMeasure
                                                  (K_blk' j perm x)) ∧
                                              (∀ (j : Fin m) (perm : ι_prev × Fin n),
                                                  v_blk j perm ⟨K₀ - 1, ⋯⟩ = perm.2) ∧
                                                (∀ (j : Fin m),
                                                    (P_ckpt (↑j + 1) =
                                                        DPTheory.Paper12.finAvgMeasure fun perm =>
                                                          (P_ckpt ↑j).bind (K_blk j perm)) ∧
                                                      Q_ckpt (↑j + 1) =
                                                        DPTheory.Paper12.finAvgMeasure fun perm =>
                                                          (Q_ckpt ↑j).bind (K_blk' j perm)) ∧
                                                  (∀ (j : Fin m) (perm : ι_prev × Fin n) (x y : β),
                                                      DPTheory.Paper12.PABIChainBound
                                                        (K_blk j perm x) (K_blk j perm y) R (η * σ)
                                                        fun x => 0) ∧
                                                    (∀ (j : Fin m) (perm : ι_prev × Fin n),
                                                        DPTheory.Paper12.PABIChainBound
                                                          ((Q_ckpt ↑j).bind (K_blk j perm))
                                                          ((Q_ckpt ↑j).bind (K_blk' j perm)) 0
                                                          (η * σ)
                                                          (DPTheory.Paper12.shuffledSensitivity
                                                            (v_blk j perm) (2 * η * L))) ∧
                                                      (∀ (perm : ι_prev × Fin n),
                                                          Measurable (K_D perm)) ∧
                                                        (∀ (perm : ι_prev × Fin n) (x : β),
                                                            MeasureTheory.IsProbabilityMeasure
                                                              (K_D perm x)) ∧
                                                          (∀ (perm : ι_prev × Fin n),
                                                              Measurable (K_D' perm)) ∧
                                                            (∀ (perm : ι_prev × Fin n) (x : β),
                                                                MeasureTheory.IsProbabilityMeasure
                                                                  (K_D' perm x)) ∧
                                                              (P_T =
                                                                  DPTheory.Paper12.finAvgMeasure
                                                                    fun perm =>
                                                                    (P_ckpt m).bind (K_D perm)) ∧
                                                                ⋯) →
                          InformationTheory.klDiv P_T Q_T ≤
                            ENNReal.ofReal
                              (180 * DPTheory.Paper12.thetaParam R L η σ n ^ 2 +
                                690 * L ^ 2 * (1 + Real.log ↑n) / (↑n * σ ^ 2))
```

### `DPTheory.Paper12.cor_shuffling_rdp_final_block` (`theorem`, L7421)

```lean
theorem DPTheory.Paper12.cor_shuffling_rdp_final_block :
∀ {β : Type u_1} [inst : MeasurableSpace β] {α K_last n : ℕ} {L σ : ℝ},
  2 ≤ α →
    1 ≤ n →
      0 ≤ L →
        0 < σ →
          2 * (2 * ↑α - 1) * (2 * ↑α - 2) * L ^ 2 / σ ^ 2 ≤ 1 →
            ∀ (R_T Q_T : MeasureTheory.Measure β) [MeasureTheory.IsProbabilityMeasure R_T]
              [MeasureTheory.IsProbabilityMeasure Q_T],
              R_T.AbsolutelyContinuous Q_T →
                DPTheory.Paper12.renyiIntegral (2 * ↑α - 1) R_T Q_T ≤
                    ENNReal.ofReal
                      (Real.exp
                          (2 * (2 * ↑α - 1) * (2 * ↑α - 2) * L ^ 2 * (↑K_last + 1) / (↑n * σ ^ 2)) *
                        (1 / ↑n *
                          ∑ r ∈ Finset.Icc 1 n,
                            Real.exp (2 * (2 * ↑α - 1) * (2 * ↑α - 2) * L ^ 2 / σ ^ 2 / ↑r))) →
                  DPTheory.renyiDiv (2 * ↑α - 1) R_T Q_T ≤
                    ENNReal.ofReal
                      (2 * (2 * ↑α - 1) * L ^ 2 / σ ^ 2 *
                        ((↑K_last + 1) / ↑n + (Real.exp 1 - 1) * (1 + Real.log ↑n) / ↑n))
```

### `DPTheory.Paper12.cor_shuffling_probRDP` (`theorem`, L7470)

```lean
theorem DPTheory.Paper12.cor_shuffling_probRDP :
∀ {α_in : Type u_1} {ι_prev : Type u_2} {β : Type u_3} [inst : Fintype ι_prev] [Nonempty ι_prev]
  [inst_2 : MeasurableSpace β] {M : α_in → MeasureTheory.Measure β} {Adj : α_in → α_in → Prop}
  {α E n K₀ : ℕ} {R L η σ : ℝ},
  2 ≤ α →
    ∀ (hE : 1 ≤ E),
      1 ≤ n →
        ∀ (hK₀ : 1 ≤ K₀),
          0 ≤ R →
            0 ≤ L →
              0 < η →
                0 < σ →
                  R ^ 2 / (↑n * (η * σ) ^ 2) ≤ ↑K₀ →
                    ↑K₀ ≤ R ^ 2 / (↑n * (η * σ) ^ 2) + 2 →
                      2 * (2 * ↑α - 1) * (2 * ↑α - 2) * L ^ 2 / σ ^ 2 ≤ 1 →
                        ↑α *
                              (DPTheory.Paper12.thetaParam R L η σ n +
                                L * √(1 + Real.log ↑n) / (σ * √↑n)) ≤
                            1 / 24 →
                          (∀ (x : α_in), MeasureTheory.IsProbabilityMeasure (M x)) →
                            (∀ (x y : α_in),
                                Adj x y →
                                  E ≤ max 1 ⌈↑α * R ^ 2 / (↑n * (η * σ) ^ 2)⌉₊ →
                                    ∃ P_π Q_π v,
                                      (∀ (perm : ι_prev × Fin n),
                                          MeasureTheory.IsProbabilityMeasure (P_π perm)) ∧
                                        (∀ (perm : ι_prev × Fin n),
                                            MeasureTheory.IsProbabilityMeasure (Q_π perm)) ∧
                                          M x = DPTheory.Paper12.finAvgMeasure P_π ∧
                                            M y = DPTheory.Paper12.finAvgMeasure Q_π ∧
                                              (∀ (perm : ι_prev × Fin n),
                                                  v perm ⟨E - 1, ⋯⟩ = perm.2) ∧
                                                ∀ (perm : ι_prev × Fin n),
                                                  DPTheory.Paper12.PABIChainBound (P_π perm)
                                                    (Q_π perm) 0 (η * σ)
                                                    (DPTheory.Paper12.shuffledSensitivity (v perm)
                                                      (2 * η * L))) →
                              (∀ (x y : α_in),
                                  Adj x y →
                                    max 1 ⌈↑α * R ^ 2 / (↑n * (η * σ) ^ 2)⌉₊ < E →
                                      let K_last := max 1 ⌈↑α * R ^ 2 / (↑n * (η * σ) ^ 2)⌉₊;
                                      let m := (E - K_last) / K₀;
                                      let e₀ := (E - K_last) % K₀;
                                      ∃ P_ckpt Q_ckpt K_blk K_blk' v_blk K_D K_D' v,
                                        (∀ j ≤ m, MeasureTheory.IsProbabilityMeasure (P_ckpt j)) ∧
                                          (∀ j ≤ m, MeasureTheory.IsProbabilityMeasure (Q_ckpt j)) ∧
                                            (e₀ = 0 → P_ckpt 0 = Q_ckpt 0) ∧
                                              (∀ (he0 : 1 ≤ e₀),
                                                  ∃ P0_π Q0_π v0,
                                                    (∀ (perm : ι_prev × Fin n),
                                                        MeasureTheory.IsProbabilityMeasure
                                                          (P0_π perm)) ∧
                                                      (∀ (perm : ι_prev × Fin n),
                                                          MeasureTheory.IsProbabilityMeasure
                                                            (Q0_π perm)) ∧
                                                        P_ckpt 0 =
                                                            DPTheory.Paper12.finAvgMeasure P0_π ∧
                                                          Q_ckpt 0 =
                                                              DPTheory.Paper12.finAvgMeasure Q0_π ∧
                                                            ⋯) ∧
                                                (∀ (j : Fin m) (perm : ι_prev × Fin n),
                                                    Measurable (K_blk j perm)) ∧
                                                  (∀ (j : Fin m) (perm : ι_prev × Fin n) (z : β),
                                                      MeasureTheory.IsProbabilityMeasure
                                                        (K_blk j perm z)) ∧
                                                    (∀ (j : Fin m) (perm : ι_prev × Fin n),
                                                        Measurable (K_blk' j perm)) ∧
                                                      (∀ (j : Fin m) (perm : ι_prev × Fin n)
                                                          (z : β),
                                                          MeasureTheory.IsProbabilityMeasure
                                                            (K_blk' j perm z)) ∧
                                                        (∀ (j : Fin m) (perm : ι_prev × Fin n),
                                                            v_blk j perm ⟨K₀ - 1, ⋯⟩ = perm.2) ∧
                                                          (∀ (j : Fin m),
                                                              (P_ckpt (↑j + 1) =
                                                                  DPTheory.Paper12.finAvgMeasure
                                                                    fun perm =>
                                                                    (P_ckpt ↑j).bind
                                                                      (K_blk j perm)) ∧
                                                                Q_ckpt (↑j + 1) =
                                                                  DPTheory.Paper12.finAvgMeasure
                                                                    fun perm =>
                                                                    (Q_ckpt ↑j).bind
                                                                      (K_blk' j perm)) ∧
                                                            (∀ (j : Fin m), ⋯) ∧ ⋯ ∧ ⋯) →
                                DPTheory.ProbRDP M Adj (↑α)
                                  (141 * ↑α ^ 2 * DPTheory.Paper12.thetaParam R L η σ n ^ 2 +
                                    562 * ↑α * L ^ 2 * (1 + Real.log ↑n) / (↑n * σ ^ 2))
```

### `DPTheory.Paper12.FMTT18Prop21_unconditional` (`theorem`, L8132)

```lean
theorem DPTheory.Paper12.FMTT18Prop21_unconditional :
∀ (d : ℕ) (proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ),
  DPTheory.Paper12.FMTT18Prop21 d proj σ
```

### `DPTheory.Paper12.GeneratedPair.bound` (`theorem`, L8181)

```lean
theorem DPTheory.Paper12.GeneratedPair.bound :
∀ {β : Type u_1} [inst : MeasurableSpace β] {m : ℕ} {P Q : MeasureTheory.Measure β} {z σ : ℝ}
  {s : Fin m → ℝ},
  DPTheory.Paper12.GeneratedPair P Q z σ s → DPTheory.Paper12.PABIChainBound P Q z σ s
```

### `DPTheory.Paper12.thm_unbounded_cyclic_upper_unconditional` (`theorem`, L8200)

```lean
theorem DPTheory.Paper12.thm_unbounded_cyclic_upper_unconditional :
∀ {β : Type u_1} [inst : MeasurableSpace β] {E n k : ℕ} {η L σ : ℝ},
  1 ≤ E →
    1 ≤ k →
      k ≤ n →
        0 < η →
          0 ≤ L →
            0 < σ →
              ∀ {P_T Q_T : MeasureTheory.Measure β},
                DPTheory.Paper12.GeneratedPair P_T Q_T 0 (η * σ)
                    (DPTheory.Paper12.cyclicSensitivity E n k (2 * η * L)) →
                  (∀ (α : ℝ),
                      1 < α →
                        DPTheory.renyiDiv α P_T Q_T ≤
                          ENNReal.ofReal
                            (2 * α * L ^ 2 / σ ^ 2 * (↑(E - 1) / ↑n + 1 / ↑(n - k + 1)))) ∧
                    InformationTheory.klDiv P_T Q_T ≤
                      ENNReal.ofReal (2 * L ^ 2 / σ ^ 2 * (↑(E - 1) / ↑n + 1 / ↑(n - k + 1)))
```

### `DPTheory.Paper12.thm_unbounded_cyclic_upper_of_FMTT18_unconditional` (`theorem`, L8214)

```lean
theorem DPTheory.Paper12.thm_unbounded_cyclic_upper_of_FMTT18_unconditional :
∀ {d E n k : ℕ} {η L σ : ℝ},
  1 ≤ E →
    1 ≤ k →
      k ≤ n →
        0 < η →
          0 ≤ L →
            0 < σ →
              ∀ (P₀ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
                [MeasureTheory.IsProbabilityMeasure P₀]
                (φ φ' : Fin (E * n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
                (∀ (t : Fin (E * n)) (x y : EuclideanSpace ℝ (Fin d)), ‖φ t x - φ t y‖ ≤ ‖x - y‖) →
                  (∀ (t : Fin (E * n)) (x y : EuclideanSpace ℝ (Fin d)),
                      ‖φ' t x - φ' t y‖ ≤ ‖x - y‖) →
                    (∀ (t : Fin (E * n)) (w : EuclideanSpace ℝ (Fin d)),
                        ‖φ t w - φ' t w‖ ≤ DPTheory.Paper12.cyclicSensitivity E n k (2 * η * L) t) →
                      have P_T :=
                        DPTheory.Paper12.noisyProjChain id (DPTheory.Paper12.isoGaussian d (η * σ))
                          φ P₀;
                      have Q_T :=
                        DPTheory.Paper12.noisyProjChain id (DPTheory.Paper12.isoGaussian d (η * σ))
                          φ' P₀;
                      (∀ (α : ℝ),
                          1 < α →
                            DPTheory.renyiDiv α P_T Q_T ≤
                              ENNReal.ofReal
                                (2 * α * L ^ 2 / σ ^ 2 * (↑(E - 1) / ↑n + 1 / ↑(n - k + 1)))) ∧
                        InformationTheory.klDiv P_T Q_T ≤
                          ENNReal.ofReal (2 * L ^ 2 / σ ^ 2 * (↑(E - 1) / ↑n + 1 / ↑(n - k + 1)))
```

### `DPTheory.Paper12.thm_unbounded_cyclic_probZCDP_unconditional` (`theorem`, L8233)

```lean
theorem DPTheory.Paper12.thm_unbounded_cyclic_probZCDP_unconditional :
∀ {α_in : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {M : α_in → MeasureTheory.Measure β}
  {Adj : α_in → α_in → Prop} {E n k : ℕ} {η L σ : ℝ},
  1 ≤ E →
    1 ≤ k →
      k ≤ n →
        0 < η →
          0 ≤ L →
            0 < σ →
              (∀ (x : α_in), MeasureTheory.IsProbabilityMeasure (M x)) →
                (∀ (x y : α_in),
                    Adj x y →
                      DPTheory.Paper12.GeneratedPair (M x) (M y) 0 (η * σ)
                        (DPTheory.Paper12.cyclicSensitivity E n k (2 * η * L))) →
                  DPTheory.ProbZCDP M Adj (2 * L ^ 2 / σ ^ 2 * (↑(E - 1) / ↑n + 1 / ↑(n - k + 1)))
```

### `DPTheory.Paper12.thm_unbounded_cyclic_probZCDP_worstCase_unconditional` (`theorem`, L8246)

```lean
theorem DPTheory.Paper12.thm_unbounded_cyclic_probZCDP_worstCase_unconditional :
∀ {α_in : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {M : α_in → MeasureTheory.Measure β}
  {Adj : α_in → α_in → Prop} {E n : ℕ} {η L σ : ℝ},
  1 ≤ E →
    1 ≤ n →
      0 < η →
        0 ≤ L →
          0 < σ →
            (∀ (x : α_in), MeasureTheory.IsProbabilityMeasure (M x)) →
              (∀ (x y : α_in),
                  Adj x y →
                    ∃ k,
                      1 ≤ k ∧
                        k ≤ n ∧
                          DPTheory.Paper12.GeneratedPair (M x) (M y) 0 (η * σ)
                            (DPTheory.Paper12.cyclicSensitivity E n k (2 * η * L))) →
                DPTheory.ProbZCDP M Adj (2 * L ^ 2 / σ ^ 2 * (↑(E - 1) / ↑n + 1))
```

### `DPTheory.Paper12.dobrushin_one_block_unconditional` (`theorem`, L8259)

```lean
theorem DPTheory.Paper12.dobrushin_one_block_unconditional :
∀ {β : Type u_1} [inst : MeasurableSpace β] {M₀ : ℕ} {R σ_tilde : ℝ},
  1 ≤ M₀ →
    0 ≤ R →
      0 < σ_tilde →
        R ^ 2 / σ_tilde ^ 2 ≤ ↑M₀ →
          ∀ {Kx Ky : MeasureTheory.Measure β} [MeasureTheory.IsProbabilityMeasure Kx]
            [MeasureTheory.IsProbabilityMeasure Ky],
            (DPTheory.Paper12.GeneratedPair Kx Ky R σ_tilde fun x => 0) →
              InformationTheory.klDiv Kx Ky ≤ ENNReal.ofReal (1 / 2) ∧ DPTheory.tvProb Kx Ky ≤ 1 / 2
```

### `DPTheory.Paper12.thm_bounded_eps_delta_full_unconditional` (`theorem`, L8267)

```lean
theorem DPTheory.Paper12.thm_bounded_eps_delta_full_unconditional :
∀ {β : Type u_1} [inst : MeasurableSpace β] {E n k M₀ : ℕ} {R L η σ δ : ℝ},
  1 ≤ E →
    1 ≤ k →
      k ≤ n →
        1 ≤ M₀ →
          0 ≤ R →
            0 ≤ L →
              0 < η →
                0 < σ →
                  0 < δ →
                    δ < 1 / 2 →
                      R ^ 2 / (η * σ) ^ 2 ≤ ↑M₀ →
                        ∀ (P_T Q_T : MeasureTheory.Measure β)
                          [MeasureTheory.IsProbabilityMeasure P_T]
                          [MeasureTheory.IsProbabilityMeasure Q_T],
                          (have kδ := ⌈Real.log (2 / δ) / Real.log 2⌉₊;
                            have M := kδ * M₀;
                            (E * n ≤ M →
                                DPTheory.Paper12.GeneratedPair P_T Q_T 0 (η * σ)
                                  (DPTheory.Paper12.suffixCyclicSensitivity E n k (E * n)
                                    (2 * η * L))) ∧
                              (M < E * n →
                                ∃ P_pre Q_pre K_blocks,
                                  MeasureTheory.IsProbabilityMeasure P_pre ∧
                                    MeasureTheory.IsProbabilityMeasure Q_pre ∧
                                      (∀ (j : ℕ), Measurable (K_blocks j)) ∧
                                        (∀ (j : ℕ) (x : β),
                                            MeasureTheory.IsProbabilityMeasure (K_blocks j x)) ∧
                                          (∀ (j : ℕ) (x y : β),
                                              DPTheory.Paper12.GeneratedPair (K_blocks j x)
                                                (K_blocks j y) R (η * σ) fun x => 0) ∧
                                            P_T = DPTheory.Paper12.bindChain K_blocks kδ P_pre ∧
                                              DPTheory.Paper12.GeneratedPair
                                                (DPTheory.Paper12.bindChain K_blocks kδ Q_pre) Q_T 0
                                                (η * σ)
                                                (DPTheory.Paper12.suffixCyclicSensitivity E n k M
                                                  (2 * η * L)))) →
                            have kδ := ⌈Real.log (2 / δ) / Real.log 2⌉₊;
                            have μ_eff :=
                              √(DPTheory.Paper12.muEffSq L σ (E * n) (kδ * M₀) n (n - k + 1));
                            DPTheory.EpsDeltaClose P_T Q_T
                              (μ_eff * √(2 * Real.log (2 / δ)) + μ_eff ^ 2 / 2) δ
```

### `DPTheory.Paper12.thm_bounded_eps_delta_full_probApproxDP_unconditional` (`theorem`, L8294)

```lean
theorem DPTheory.Paper12.thm_bounded_eps_delta_full_probApproxDP_unconditional :
∀ {α_in : Type u_1} {β : Type u_2} [inst : MeasurableSpace β]
  {M_mech : α_in → MeasureTheory.Measure β} {Adj : α_in → α_in → Prop} {E n k M₀ : ℕ}
  {R L η σ δ : ℝ},
  1 ≤ E →
    1 ≤ k →
      k ≤ n →
        1 ≤ M₀ →
          0 ≤ R →
            0 ≤ L →
              0 < η →
                0 < σ →
                  0 < δ →
                    δ < 1 / 2 →
                      R ^ 2 / (η * σ) ^ 2 ≤ ↑M₀ →
                        (∀ (x : α_in), MeasureTheory.IsProbabilityMeasure (M_mech x)) →
                          (∀ (x y : α_in),
                              Adj x y →
                                have kδ := ⌈Real.log (2 / δ) / Real.log 2⌉₊;
                                have M := kδ * M₀;
                                (E * n ≤ M →
                                    DPTheory.Paper12.GeneratedPair (M_mech x) (M_mech y) 0 (η * σ)
                                      (DPTheory.Paper12.suffixCyclicSensitivity E n k (E * n)
                                        (2 * η * L))) ∧
                                  (M < E * n →
                                    ∃ P_pre Q_pre K_blocks,
                                      MeasureTheory.IsProbabilityMeasure P_pre ∧
                                        MeasureTheory.IsProbabilityMeasure Q_pre ∧
                                          (∀ (j : ℕ), Measurable (K_blocks j)) ∧
                                            (∀ (j : ℕ) (x : β),
                                                MeasureTheory.IsProbabilityMeasure (K_blocks j x)) ∧
                                              (∀ (j : ℕ) (x y : β),
                                                  DPTheory.Paper12.GeneratedPair (K_blocks j x)
                                                    (K_blocks j y) R (η * σ) fun x => 0) ∧
                                                M_mech x =
                                                    DPTheory.Paper12.bindChain K_blocks kδ P_pre ∧
                                                  DPTheory.Paper12.GeneratedPair
                                                    (DPTheory.Paper12.bindChain K_blocks kδ Q_pre)
                                                    (M_mech y) 0 (η * σ)
                                                    (DPTheory.Paper12.suffixCyclicSensitivity E n k
                                                      M (2 * η * L)))) →
                            have kδ := ⌈Real.log (2 / δ) / Real.log 2⌉₊;
                            have μ_eff :=
                              √(DPTheory.Paper12.muEffSq L σ (E * n) (kδ * M₀) n (n - k + 1));
                            DPTheory.ProbApproxDP M_mech Adj
                              (μ_eff * √(2 * Real.log (2 / δ)) + μ_eff ^ 2 / 2) δ
```

### `DPTheory.Paper12.aligned_checkpoint_tv_bound_unconditional` (`theorem`, L8323)

```lean
theorem DPTheory.Paper12.aligned_checkpoint_tv_bound_unconditional :
∀ {β : Type u_1} [inst : MeasurableSpace β] {E n k K₀ K_last : ℕ} {R L η σ : ℝ},
  1 ≤ E →
    1 ≤ n →
      1 ≤ k →
        k ≤ n →
          1 ≤ K₀ →
            K_last ≤ E - 1 →
              0 ≤ R →
                0 ≤ L →
                  0 < η →
                    0 < σ →
                      R ^ 2 / (↑n * (η * σ) ^ 2) ≤ ↑K₀ →
                        ∀ (P_ckpt Q_ckpt : ℕ → MeasureTheory.Measure β),
                          (∀ j ≤ (E - 1 - K_last) / K₀,
                              MeasureTheory.IsProbabilityMeasure (P_ckpt j)) →
                            (∀ j ≤ (E - 1 - K_last) / K₀,
                                MeasureTheory.IsProbabilityMeasure (Q_ckpt j)) →
                              ∀
                                (K_blk K_blk' :
                                  Fin ((E - 1 - K_last) / K₀) → β → MeasureTheory.Measure β),
                                (∀ (j : Fin ((E - 1 - K_last) / K₀)), Measurable (K_blk j)) →
                                  (∀ (j : Fin ((E - 1 - K_last) / K₀)) (x : β),
                                      MeasureTheory.IsProbabilityMeasure (K_blk j x)) →
                                    (∀ (j : Fin ((E - 1 - K_last) / K₀)), Measurable (K_blk' j)) →
                                      (∀ (j : Fin ((E - 1 - K_last) / K₀)) (x : β),
                                          MeasureTheory.IsProbabilityMeasure (K_blk' j x)) →
                                        ((E - 1 - K_last) % K₀ = 0 → P_ckpt 0 = Q_ckpt 0) →
                                          (1 ≤ (E - 1 - K_last) % K₀ →
                                              DPTheory.Paper12.GeneratedPair (P_ckpt 0) (Q_ckpt 0) 0
                                                (η * σ)
                                                (DPTheory.Paper12.prefixAlignedSensitivity
                                                  ((E - 1 - K_last) % K₀) n k (2 * η * L))) →
                                            (∀ (j : Fin ((E - 1 - K_last) / K₀)),
                                                P_ckpt (↑j + 1) = (P_ckpt ↑j).bind (K_blk j) ∧
                                                  Q_ckpt (↑j + 1) = (Q_ckpt ↑j).bind (K_blk' j)) →
                                              (∀ (j : Fin ((E - 1 - K_last) / K₀)) (x y : β),
                                                  DPTheory.Paper12.GeneratedPair (K_blk j x)
                                                    (K_blk j y) R (η * σ) fun x => 0) →
                                                (∀ (j : Fin ((E - 1 - K_last) / K₀)),
                                                    DPTheory.Paper12.GeneratedPair
                                                      ((Q_ckpt ↑j).bind (K_blk j))
                                                      ((Q_ckpt ↑j).bind (K_blk' j)) 0 (η * σ)
                                                      (DPTheory.Paper12.alignedBlockSensitivity K₀ n
                                                        (2 * η * L))) →
                                                  DPTheory.tvProb (P_ckpt ((E - 1 - K_last) / K₀))
                                                      (Q_ckpt ((E - 1 - K_last) / K₀)) ≤
                                                    2 * (L / σ * √(↑K₀ / ↑n))
```

### `DPTheory.Paper12.thm_bounded_rdp_chain_kl_unconditional` (`theorem`, L8359)

```lean
theorem DPTheory.Paper12.thm_bounded_rdp_chain_kl_unconditional :
∀ {β : Type u_1} [inst : MeasurableSpace β] {E n k K₀ : ℕ} {R L η σ : ℝ},
  1 ≤ E →
    1 ≤ n →
      1 ≤ k →
        k ≤ n →
          1 ≤ K₀ →
            0 ≤ R →
              0 ≤ L →
                0 < η →
                  0 < σ →
                    R ^ 2 / (↑n * (η * σ) ^ 2) ≤ ↑K₀ →
                      ↑K₀ ≤ R ^ 2 / (↑n * (η * σ) ^ 2) + 2 →
                        DPTheory.Paper12.thetaParam R L η σ n + L / (σ * √↑n) ≤ 1 / (24 * √2) →
                          ∀ (P_T Q_T : MeasureTheory.Measure β)
                            [MeasureTheory.IsProbabilityMeasure P_T]
                            [MeasureTheory.IsProbabilityMeasure Q_T],
                            (E - 1 < max 1 ⌈4 * R ^ 2 / (2 * ↑n * (η * σ) ^ 2)⌉₊ →
                                DPTheory.Paper12.GeneratedPair P_T Q_T 0 (η * σ)
                                  (DPTheory.Paper12.cyclicSensitivity E n k (2 * η * L))) →
                              (max 1 ⌈4 * R ^ 2 / (2 * ↑n * (η * σ) ^ 2)⌉₊ ≤ E - 1 →
                                  have K_last := max 1 ⌈4 * R ^ 2 / (2 * ↑n * (η * σ) ^ 2)⌉₊;
                                  have m := (E - 1 - K_last) / K₀;
                                  have e₀ := (E - 1 - K_last) % K₀;
                                  have r := n - k + 1;
                                  ∃ P_ckpt Q_ckpt K_blk K_blk' K_D,
                                    (∀ j ≤ m, MeasureTheory.IsProbabilityMeasure (P_ckpt j)) ∧
                                      (∀ j ≤ m, MeasureTheory.IsProbabilityMeasure (Q_ckpt j)) ∧
                                        (∀ (j : Fin m), Measurable (K_blk j)) ∧
                                          (∀ (j : Fin m) (x : β),
                                              MeasureTheory.IsProbabilityMeasure (K_blk j x)) ∧
                                            (∀ (j : Fin m), Measurable (K_blk' j)) ∧
                                              (∀ (j : Fin m) (x : β),
                                                  MeasureTheory.IsProbabilityMeasure (K_blk' j x)) ∧
                                                Measurable K_D ∧
                                                  (∀ (x : β),
                                                      MeasureTheory.IsProbabilityMeasure (K_D x)) ∧
                                                    (e₀ = 0 → P_ckpt 0 = Q_ckpt 0) ∧
                                                      (1 ≤ e₀ →
                                                          DPTheory.Paper12.GeneratedPair (P_ckpt 0)
                                                            (Q_ckpt 0) 0 (η * σ)
                                                            (DPTheory.Paper12.prefixAlignedSensitivity
                                                              e₀ n k (2 * η * L))) ∧
                                                        (∀ (j : Fin m),
                                                            P_ckpt (↑j + 1) =
                                                                (P_ckpt ↑j).bind (K_blk j) ∧
                                                              Q_ckpt (↑j + 1) =
                                                                (Q_ckpt ↑j).bind (K_blk' j)) ∧
                                                          (∀ (j : Fin m) (x y : β),
                                                              DPTheory.Paper12.GeneratedPair
                                                                (K_blk j x) (K_blk j y) R (η * σ)
                                                                fun x => 0) ∧
                                                            (∀ (j : Fin m),
                                                                DPTheory.Paper12.GeneratedPair
                                                                  ((Q_ckpt ↑j).bind (K_blk j))
                                                                  ((Q_ckpt ↑j).bind (K_blk' j)) 0
                                                                  (η * σ)
                                                                  (DPTheory.Paper12.alignedBlockSensitivity
                                                                    K₀ n (2 * η * L))) ∧
                                                              P_T = (P_ckpt m).bind K_D ∧
                                                                (∀ (x y : β),
                                                                    DPTheory.Paper12.GeneratedPair
                                                                      (K_D x) (K_D y) R (η * σ)
                                                                      fun x => 0) ∧
                                                                  DPTheory.Paper12.GeneratedPair
                                                                    ((Q_ckpt m).bind K_D) Q_T 0
                                                                    (η * σ)
                                                                    (DPTheory.Paper12.suffixCyclicSensitivity
                                                                      E n k (K_last * n + r)
                                                                      (2 * η * L))) →
                                InformationTheory.klDiv P_T Q_T ≤
                                    ENNReal.ofReal
                                      (96 * DPTheory.Paper12.thetaParam R L η σ n ^ 2 +
                                        180 * L ^ 2 / (σ ^ 2 * ↑(n - k + 1))) ∧
                                  ∀ (α : ℝ),
                                    1 < α →
                                      α ≤ 2 →
                                        DPTheory.renyiDiv α P_T Q_T ≤
                                          ENNReal.ofReal
                                            (96 * DPTheory.Paper12.thetaParam R L η σ n ^ 2 +
                                              180 * L ^ 2 / (σ ^ 2 * ↑(n - k + 1)))
```

### `DPTheory.Paper12.thm_bounded_rdp_chain_unconditional` (`theorem`, L8406)

```lean
theorem DPTheory.Paper12.thm_bounded_rdp_chain_unconditional :
∀ {β : Type u_1} [inst : MeasurableSpace β] {E n k K₀ : ℕ} {α R L η σ : ℝ},
  1 ≤ E →
    1 ≤ n →
      1 ≤ k →
        k ≤ n →
          1 ≤ K₀ →
            1 < α →
              0 ≤ R →
                0 ≤ L →
                  0 < η →
                    0 < σ →
                      R ^ 2 / (↑n * (η * σ) ^ 2) ≤ ↑K₀ →
                        ↑K₀ ≤ R ^ 2 / (↑n * (η * σ) ^ 2) + 2 →
                          α * (DPTheory.Paper12.thetaParam R L η σ n + L / (σ * √↑n)) ≤
                              1 / (24 * √2) →
                            ∀ (P_T Q_T : MeasureTheory.Measure β)
                              [MeasureTheory.IsProbabilityMeasure P_T]
                              [MeasureTheory.IsProbabilityMeasure Q_T],
                              (E - 1 <
                                    max 1
                                      ⌈↑(if 2 ≤ α then ⌈2 * α⌉₊ else 4) * R ^ 2 /
                                          (2 * ↑n * (η * σ) ^ 2)⌉₊ →
                                  DPTheory.Paper12.GeneratedPair P_T Q_T 0 (η * σ)
                                    (DPTheory.Paper12.cyclicSensitivity E n k (2 * η * L))) →
                                (max 1
                                        ⌈↑(if 2 ≤ α then ⌈2 * α⌉₊ else 4) * R ^ 2 /
                                            (2 * ↑n * (η * σ) ^ 2)⌉₊ ≤
                                      E - 1 →
                                    have K_last :=
                                      max 1
                                        ⌈↑(if 2 ≤ α then ⌈2 * α⌉₊ else 4) * R ^ 2 /
                                            (2 * ↑n * (η * σ) ^ 2)⌉₊;
                                    have m := (E - 1 - K_last) / K₀;
                                    have e₀ := (E - 1 - K_last) % K₀;
                                    have r := n - k + 1;
                                    ∃ P_ckpt Q_ckpt K_blk K_blk' K_D,
                                      (∀ j ≤ m, MeasureTheory.IsProbabilityMeasure (P_ckpt j)) ∧
                                        (∀ j ≤ m, MeasureTheory.IsProbabilityMeasure (Q_ckpt j)) ∧
                                          (∀ (j : Fin m), Measurable (K_blk j)) ∧
                                            (∀ (j : Fin m) (x : β),
                                                MeasureTheory.IsProbabilityMeasure (K_blk j x)) ∧
                                              (∀ (j : Fin m), Measurable (K_blk' j)) ∧
                                                (∀ (j : Fin m) (x : β),
                                                    MeasureTheory.IsProbabilityMeasure
                                                      (K_blk' j x)) ∧
                                                  Measurable K_D ∧
                                                    (∀ (x : β),
                                                        MeasureTheory.IsProbabilityMeasure
                                                          (K_D x)) ∧
                                                      (e₀ = 0 → P_ckpt 0 = Q_ckpt 0) ∧
                                                        (1 ≤ e₀ →
                                                            DPTheory.Paper12.GeneratedPair
                                                              (P_ckpt 0) (Q_ckpt 0) 0 (η * σ)
                                                              (DPTheory.Paper12.prefixAlignedSensitivity
                                                                e₀ n k (2 * η * L))) ∧
                                                          (∀ (j : Fin m),
                                                              P_ckpt (↑j + 1) =
                                                                  (P_ckpt ↑j).bind (K_blk j) ∧
                                                                Q_ckpt (↑j + 1) =
                                                                  (Q_ckpt ↑j).bind (K_blk' j)) ∧
                                                            (∀ (j : Fin m) (x y : β),
                                                                DPTheory.Paper12.GeneratedPair
                                                                  (K_blk j x) (K_blk j y) R (η * σ)
                                                                  fun x => 0) ∧
                                                              (∀ (j : Fin m),
                                                                  DPTheory.Paper12.GeneratedPair
                                                                    ((Q_ckpt ↑j).bind (K_blk j))
                                                                    ((Q_ckpt ↑j).bind (K_blk' j)) 0
                                                                    (η * σ)
                                                                    (DPTheory.Paper12.alignedBlockSensitivity
                                                                      K₀ n (2 * η * L))) ∧
                                                                P_T = (P_ckpt m).bind K_D ∧
                                                                  (∀ (x y : β),
                                                                      DPTheory.Paper12.GeneratedPair
                                                                        (K_D x) (K_D y) R (η * σ)
                                                                        fun x => 0) ∧
                                                                    DPTheory.Paper12.GeneratedPair
                                                                      ((Q_ckpt m).bind K_D) Q_T 0
                                                                      (η * σ)
                                                                      (DPTheory.Paper12.suffixCyclicSensitivity
                                                                        E n k (K_last * n + r)
                                                                        (2 * η * L))) →
                                  DPTheory.renyiDiv α P_T Q_T ≤
                                    ENNReal.ofReal
                                      (96 * α ^ 2 * DPTheory.Paper12.thetaParam R L η σ n ^ 2 +
                                        198 * α * L ^ 2 / (σ ^ 2 * ↑(n - k + 1)))
```

### `DPTheory.Paper12.thm_bounded_rdp_chain_probRDP_unconditional` (`theorem`, L8452)

```lean
theorem DPTheory.Paper12.thm_bounded_rdp_chain_probRDP_unconditional :
∀ {α_in : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {M : α_in → MeasureTheory.Measure β}
  {Adj : α_in → α_in → Prop} {E n k K₀ : ℕ} {α R L η σ : ℝ},
  1 ≤ E →
    1 ≤ n →
      1 ≤ k →
        k ≤ n →
          1 ≤ K₀ →
            1 < α →
              0 ≤ R →
                0 ≤ L →
                  0 < η →
                    0 < σ →
                      R ^ 2 / (↑n * (η * σ) ^ 2) ≤ ↑K₀ →
                        ↑K₀ ≤ R ^ 2 / (↑n * (η * σ) ^ 2) + 2 →
                          α * (DPTheory.Paper12.thetaParam R L η σ n + L / (σ * √↑n)) ≤
                              1 / (24 * √2) →
                            (∀ (x : α_in), MeasureTheory.IsProbabilityMeasure (M x)) →
                              (∀ (x y : α_in),
                                  Adj x y →
                                    E - 1 <
                                        max 1
                                          ⌈↑(if 2 ≤ α then ⌈2 * α⌉₊ else 4) * R ^ 2 /
                                              (2 * ↑n * (η * σ) ^ 2)⌉₊ →
                                      DPTheory.Paper12.GeneratedPair (M x) (M y) 0 (η * σ)
                                        (DPTheory.Paper12.cyclicSensitivity E n k (2 * η * L))) →
                                (∀ (x y : α_in),
                                    Adj x y →
                                      max 1
                                            ⌈↑(if 2 ≤ α then ⌈2 * α⌉₊ else 4) * R ^ 2 /
                                                (2 * ↑n * (η * σ) ^ 2)⌉₊ ≤
                                          E - 1 →
                                        let K_last :=
                                          max 1
                                            ⌈↑(if 2 ≤ α then ⌈2 * α⌉₊ else 4) * R ^ 2 /
                                                (2 * ↑n * (η * σ) ^ 2)⌉₊;
                                        let m := (E - 1 - K_last) / K₀;
                                        have e₀ := (E - 1 - K_last) % K₀;
                                        have r := n - k + 1;
                                        ∃ P_ckpt Q_ckpt K_blk K_blk' K_D,
                                          (∀ j ≤ m, MeasureTheory.IsProbabilityMeasure (P_ckpt j)) ∧
                                            (∀ j ≤ m,
                                                MeasureTheory.IsProbabilityMeasure (Q_ckpt j)) ∧
                                              (∀ (j : Fin m), Measurable (K_blk j)) ∧
                                                (∀ (j : Fin m) (z : β),
                                                    MeasureTheory.IsProbabilityMeasure
                                                      (K_blk j z)) ∧
                                                  (∀ (j : Fin m), Measurable (K_blk' j)) ∧
                                                    (∀ (j : Fin m) (z : β),
                                                        MeasureTheory.IsProbabilityMeasure
                                                          (K_blk' j z)) ∧
                                                      Measurable K_D ∧
                                                        (∀ (z : β),
                                                            MeasureTheory.IsProbabilityMeasure
                                                              (K_D z)) ∧
                                                          (e₀ = 0 → P_ckpt 0 = Q_ckpt 0) ∧
                                                            (1 ≤ e₀ →
                                                                DPTheory.Paper12.GeneratedPair
                                                                  (P_ckpt 0) (Q_ckpt 0) 0 (η * σ)
                                                                  (DPTheory.Paper12.prefixAlignedSensitivity
                                                                    e₀ n k (2 * η * L))) ∧
                                                              (∀ (j : Fin m),
                                                                  P_ckpt (↑j + 1) =
                                                                      (P_ckpt ↑j).bind (K_blk j) ∧
                                                                    Q_ckpt (↑j + 1) =
                                                                      (Q_ckpt ↑j).bind (K_blk' j)) ∧
                                                                (∀ (j : Fin m) (u v : β),
                                                                    DPTheory.Paper12.GeneratedPair
                                                                      (K_blk j u) (K_blk j v) R
                                                                      (η * σ) fun x => 0) ∧
                                                                  (∀ (j : Fin m),
                                                                      DPTheory.Paper12.GeneratedPair
                                                                        ((Q_ckpt ↑j).bind (K_blk j))
                                                                        ((Q_ckpt ↑j).bind
                                                                          (K_blk' j))
                                                                        0 (η * σ)
                                                                        (DPTheory.Paper12.alignedBlockSensitivity
                                                                          K₀ n (2 * η * L))) ∧
                                                                    M x = (P_ckpt m).bind K_D ∧
                                                                      (∀ (u v : β), ⋯) ∧
                                                                        DPTheory.Paper12.GeneratedPair
                                                                          ((Q_ckpt m).bind K_D)
                                                                          (M y) 0 (η * σ) ⋯) →
                                  DPTheory.ProbRDP M Adj α
                                    (96 * α ^ 2 * DPTheory.Paper12.thetaParam R L η σ n ^ 2 +
                                      198 * α * L ^ 2 / (σ ^ 2 * ↑(n - k + 1)))
```

### `DPTheory.Paper12.epochShifted_pabi_all_B_unconditional` (`theorem`, L8500)

```lean
theorem DPTheory.Paper12.epochShifted_pabi_all_B_unconditional :
∀ {β : Type u_1} [inst : MeasurableSpace β] {B n : ℕ} {η L σ : ℝ} (hB : 1 ≤ B),
  1 ≤ n →
    0 < η →
      0 ≤ L →
        0 < σ →
          ∀ (v : Fin B → Fin n) {P Q : MeasureTheory.Measure β},
            DPTheory.Paper12.GeneratedPair P Q 0 (η * σ)
                (DPTheory.Paper12.shuffledSensitivity v (2 * η * L)) →
              have rB := n - ↑(v ⟨B - 1, ⋯⟩);
              (∀ (α : ℝ),
                  1 < α →
                    DPTheory.renyiDiv α P Q ≤
                      ENNReal.ofReal (2 * α * L ^ 2 / σ ^ 2 * ((↑B + 1) / ↑n + 1 / ↑rB))) ∧
                InformationTheory.klDiv P Q ≤
                  ENNReal.ofReal (2 * L ^ 2 / σ ^ 2 * ((↑B + 1) / ↑n + 1 / ↑rB))
```

### `DPTheory.Paper12.shuffled_prefix_tv_bound_unconditional` (`theorem`, L8514)

```lean
theorem DPTheory.Paper12.shuffled_prefix_tv_bound_unconditional :
∀ {ι_blk : Type u_1} {β : Type u_2} [inst : Fintype ι_blk] [Nonempty ι_blk]
  [inst_2 : MeasurableSpace β] {E n K₀ K_last : ℕ} {R L η σ : ℝ},
  1 ≤ E →
    1 ≤ n →
      ∀ (hK₀ : 1 ≤ K₀),
        K_last < E →
          0 ≤ R →
            0 ≤ L →
              0 < η →
                0 < σ →
                  R ^ 2 / (↑n * (η * σ) ^ 2) ≤ ↑K₀ →
                    ↑K₀ ≤ R ^ 2 / (↑n * (η * σ) ^ 2) + 2 →
                      ∀ (P_ckpt Q_ckpt : ℕ → MeasureTheory.Measure β),
                        (∀ j ≤ (E - K_last) / K₀, MeasureTheory.IsProbabilityMeasure (P_ckpt j)) →
                          (∀ j ≤ (E - K_last) / K₀, MeasureTheory.IsProbabilityMeasure (Q_ckpt j)) →
                            ((E - K_last) % K₀ = 0 → P_ckpt 0 = Q_ckpt 0) →
                              (∀ (he0 : 1 ≤ (E - K_last) % K₀),
                                  ∃ P0_π Q0_π v0,
                                    (∀ (perm : ι_blk × Fin n),
                                        MeasureTheory.IsProbabilityMeasure (P0_π perm)) ∧
                                      (∀ (perm : ι_blk × Fin n),
                                          MeasureTheory.IsProbabilityMeasure (Q0_π perm)) ∧
                                        P_ckpt 0 = DPTheory.Paper12.finAvgMeasure P0_π ∧
                                          Q_ckpt 0 = DPTheory.Paper12.finAvgMeasure Q0_π ∧
                                            (∀ (perm : ι_blk × Fin n),
                                                v0 perm ⟨(E - K_last) % K₀ - 1, ⋯⟩ = perm.2) ∧
                                              ∀ (perm : ι_blk × Fin n),
                                                DPTheory.Paper12.GeneratedPair (P0_π perm)
                                                  (Q0_π perm) 0 (η * σ)
                                                  (DPTheory.Paper12.shuffledSensitivity (v0 perm)
                                                    (2 * η * L))) →
                                ∀
                                  (K_blk K_blk' :
                                    Fin ((E - K_last) / K₀) →
                                      ι_blk × Fin n → β → MeasureTheory.Measure β)
                                  (v_blk :
                                    Fin ((E - K_last) / K₀) → ι_blk × Fin n → Fin K₀ → Fin n),
                                  (∀ (j : Fin ((E - K_last) / K₀)) (perm : ι_blk × Fin n),
                                      Measurable (K_blk j perm)) →
                                    (∀ (j : Fin ((E - K_last) / K₀)) (perm : ι_blk × Fin n) (x : β),
                                        MeasureTheory.IsProbabilityMeasure (K_blk j perm x)) →
                                      (∀ (j : Fin ((E - K_last) / K₀)) (perm : ι_blk × Fin n),
                                          Measurable (K_blk' j perm)) →
                                        (∀ (j : Fin ((E - K_last) / K₀)) (perm : ι_blk × Fin n)
                                            (x : β),
                                            MeasureTheory.IsProbabilityMeasure (K_blk' j perm x)) →
                                          (∀ (j : Fin ((E - K_last) / K₀)) (perm : ι_blk × Fin n),
                                              v_blk j perm ⟨K₀ - 1, ⋯⟩ = perm.2) →
                                            (∀ (j : Fin ((E - K_last) / K₀)),
                                                (P_ckpt (↑j + 1) =
                                                    DPTheory.Paper12.finAvgMeasure fun perm =>
                                                      (P_ckpt ↑j).bind (K_blk j perm)) ∧
                                                  Q_ckpt (↑j + 1) =
                                                    DPTheory.Paper12.finAvgMeasure fun perm =>
                                                      (Q_ckpt ↑j).bind (K_blk' j perm)) →
                                              (∀ (j : Fin ((E - K_last) / K₀))
                                                  (perm : ι_blk × Fin n) (x y : β),
                                                  DPTheory.Paper12.GeneratedPair (K_blk j perm x)
                                                    (K_blk j perm y) R (η * σ) fun x => 0) →
                                                (∀ (j : Fin ((E - K_last) / K₀))
                                                    (perm : ι_blk × Fin n),
                                                    DPTheory.Paper12.GeneratedPair
                                                      ((Q_ckpt ↑j).bind (K_blk j perm))
                                                      ((Q_ckpt ↑j).bind (K_blk' j perm)) 0 (η * σ)
                                                      (DPTheory.Paper12.shuffledSensitivity
                                                        (v_blk j perm) (2 * η * L))) →
                                                  DPTheory.tvProb (P_ckpt ((E - K_last) / K₀))
                                                      (Q_ckpt ((E - K_last) / K₀)) ≤
                                                    2 * DPTheory.Paper12.thetaParam R L η σ n +
                                                      4 * L * √(1 + Real.log ↑n) / (σ * √↑n)
```

### `DPTheory.Paper12.cor_shuffling_kl_unrestricted_unconditional` (`theorem`, L8560)

```lean
theorem DPTheory.Paper12.cor_shuffling_kl_unrestricted_unconditional :
∀ {ι_prev : Type u_1} {β : Type u_2} [inst : Fintype ι_prev] [Nonempty ι_prev]
  [inst_2 : MeasurableSpace β] {E n K₀ : ℕ} {R L η σ : ℝ} (hE : 1 ≤ E),
  1 ≤ n →
    ∀ (hK₀ : 1 ≤ K₀),
      0 ≤ R →
        0 ≤ L →
          0 < η →
            0 < σ →
              R ^ 2 / (↑n * (η * σ) ^ 2) ≤ ↑K₀ →
                ↑K₀ ≤ R ^ 2 / (↑n * (η * σ) ^ 2) + 2 →
                  DPTheory.Paper12.thetaParam R L η σ n + L * √(1 + Real.log ↑n) / (σ * √↑n) ≤
                      1 / 48 →
                    ∀ (P_T Q_T : MeasureTheory.Measure β) [MeasureTheory.IsProbabilityMeasure P_T]
                      [MeasureTheory.IsProbabilityMeasure Q_T],
                      (E ≤ max 1 ⌈2 * R ^ 2 / (↑n * (η * σ) ^ 2)⌉₊ →
                          ∃ P_π Q_π v,
                            (∀ (perm : ι_prev × Fin n),
                                MeasureTheory.IsProbabilityMeasure (P_π perm)) ∧
                              (∀ (perm : ι_prev × Fin n),
                                  MeasureTheory.IsProbabilityMeasure (Q_π perm)) ∧
                                P_T = DPTheory.Paper12.finAvgMeasure P_π ∧
                                  Q_T = DPTheory.Paper12.finAvgMeasure Q_π ∧
                                    (∀ (perm : ι_prev × Fin n), v perm ⟨E - 1, ⋯⟩ = perm.2) ∧
                                      ∀ (perm : ι_prev × Fin n),
                                        DPTheory.Paper12.GeneratedPair (P_π perm) (Q_π perm) 0
                                          (η * σ)
                                          (DPTheory.Paper12.shuffledSensitivity (v perm)
                                            (2 * η * L))) →
                        (max 1 ⌈2 * R ^ 2 / (↑n * (η * σ) ^ 2)⌉₊ < E →
                            let K_last := max 1 ⌈2 * R ^ 2 / (↑n * (η * σ) ^ 2)⌉₊;
                            have m := (E - K_last) / K₀;
                            let e₀ := (E - K_last) % K₀;
                            ∃ P_ckpt Q_ckpt K_blk K_blk' v_blk K_D K_D' v,
                              (∀ j ≤ m, MeasureTheory.IsProbabilityMeasure (P_ckpt j)) ∧
                                (∀ j ≤ m, MeasureTheory.IsProbabilityMeasure (Q_ckpt j)) ∧
                                  (e₀ = 0 → P_ckpt 0 = Q_ckpt 0) ∧
                                    (∀ (he0 : 1 ≤ e₀),
                                        ∃ P0_π Q0_π v0,
                                          (∀ (perm : ι_prev × Fin n),
                                              MeasureTheory.IsProbabilityMeasure (P0_π perm)) ∧
                                            (∀ (perm : ι_prev × Fin n),
                                                MeasureTheory.IsProbabilityMeasure (Q0_π perm)) ∧
                                              P_ckpt 0 = DPTheory.Paper12.finAvgMeasure P0_π ∧
                                                Q_ckpt 0 = DPTheory.Paper12.finAvgMeasure Q0_π ∧
                                                  (∀ (perm : ι_prev × Fin n),
                                                      v0 perm ⟨e₀ - 1, ⋯⟩ = perm.2) ∧
                                                    ∀ (perm : ι_prev × Fin n),
                                                      DPTheory.Paper12.GeneratedPair (P0_π perm)
                                                        (Q0_π perm) 0 (η * σ)
                                                        (DPTheory.Paper12.shuffledSensitivity
                                                          (v0 perm) (2 * η * L))) ∧
                                      (∀ (j : Fin m) (perm : ι_prev × Fin n),
                                          Measurable (K_blk j perm)) ∧
                                        (∀ (j : Fin m) (perm : ι_prev × Fin n) (x : β),
                                            MeasureTheory.IsProbabilityMeasure (K_blk j perm x)) ∧
                                          (∀ (j : Fin m) (perm : ι_prev × Fin n),
                                              Measurable (K_blk' j perm)) ∧
                                            (∀ (j : Fin m) (perm : ι_prev × Fin n) (x : β),
                                                MeasureTheory.IsProbabilityMeasure
                                                  (K_blk' j perm x)) ∧
                                              (∀ (j : Fin m) (perm : ι_prev × Fin n),
                                                  v_blk j perm ⟨K₀ - 1, ⋯⟩ = perm.2) ∧
                                                (∀ (j : Fin m),
                                                    (P_ckpt (↑j + 1) =
                                                        DPTheory.Paper12.finAvgMeasure fun perm =>
                                                          (P_ckpt ↑j).bind (K_blk j perm)) ∧
                                                      Q_ckpt (↑j + 1) =
                                                        DPTheory.Paper12.finAvgMeasure fun perm =>
                                                          (Q_ckpt ↑j).bind (K_blk' j perm)) ∧
                                                  (∀ (j : Fin m) (perm : ι_prev × Fin n) (x y : β),
                                                      DPTheory.Paper12.GeneratedPair
                                                        (K_blk j perm x) (K_blk j perm y) R (η * σ)
                                                        fun x => 0) ∧
                                                    (∀ (j : Fin m) (perm : ι_prev × Fin n),
                                                        DPTheory.Paper12.GeneratedPair
                                                          ((Q_ckpt ↑j).bind (K_blk j perm))
                                                          ((Q_ckpt ↑j).bind (K_blk' j perm)) 0
                                                          (η * σ)
                                                          (DPTheory.Paper12.shuffledSensitivity
                                                            (v_blk j perm) (2 * η * L))) ∧
                                                      (∀ (perm : ι_prev × Fin n),
                                                          Measurable (K_D perm)) ∧
                                                        (∀ (perm : ι_prev × Fin n) (x : β),
                                                            MeasureTheory.IsProbabilityMeasure
                                                              (K_D perm x)) ∧
                                                          (∀ (perm : ι_prev × Fin n),
                                                              Measurable (K_D' perm)) ∧
                                                            (∀ (perm : ι_prev × Fin n) (x : β),
                                                                MeasureTheory.IsProbabilityMeasure
                                                                  (K_D' perm x)) ∧
                                                              (P_T =
                                                                  DPTheory.Paper12.finAvgMeasure
                                                                    fun perm =>
                                                                    (P_ckpt m).bind (K_D perm)) ∧
                                                                ⋯) →
                          InformationTheory.klDiv P_T Q_T ≤
                            ENNReal.ofReal
                              (180 * DPTheory.Paper12.thetaParam R L η σ n ^ 2 +
                                690 * L ^ 2 * (1 + Real.log ↑n) / (↑n * σ ^ 2))
```

### `DPTheory.Paper12.cor_shuffling_probRDP_unconditional` (`theorem`, L8624)

```lean
theorem DPTheory.Paper12.cor_shuffling_probRDP_unconditional :
∀ {α_in : Type u_1} {ι_prev : Type u_2} {β : Type u_3} [inst : Fintype ι_prev] [Nonempty ι_prev]
  [inst_2 : MeasurableSpace β] {M : α_in → MeasureTheory.Measure β} {Adj : α_in → α_in → Prop}
  {α E n K₀ : ℕ} {R L η σ : ℝ},
  2 ≤ α →
    ∀ (hE : 1 ≤ E),
      1 ≤ n →
        ∀ (hK₀ : 1 ≤ K₀),
          0 ≤ R →
            0 ≤ L →
              0 < η →
                0 < σ →
                  R ^ 2 / (↑n * (η * σ) ^ 2) ≤ ↑K₀ →
                    ↑K₀ ≤ R ^ 2 / (↑n * (η * σ) ^ 2) + 2 →
                      2 * (2 * ↑α - 1) * (2 * ↑α - 2) * L ^ 2 / σ ^ 2 ≤ 1 →
                        ↑α *
                              (DPTheory.Paper12.thetaParam R L η σ n +
                                L * √(1 + Real.log ↑n) / (σ * √↑n)) ≤
                            1 / 24 →
                          (∀ (x : α_in), MeasureTheory.IsProbabilityMeasure (M x)) →
                            (∀ (x y : α_in),
                                Adj x y →
                                  E ≤ max 1 ⌈↑α * R ^ 2 / (↑n * (η * σ) ^ 2)⌉₊ →
                                    ∃ P_π Q_π v,
                                      (∀ (perm : ι_prev × Fin n),
                                          MeasureTheory.IsProbabilityMeasure (P_π perm)) ∧
                                        (∀ (perm : ι_prev × Fin n),
                                            MeasureTheory.IsProbabilityMeasure (Q_π perm)) ∧
                                          M x = DPTheory.Paper12.finAvgMeasure P_π ∧
                                            M y = DPTheory.Paper12.finAvgMeasure Q_π ∧
                                              (∀ (perm : ι_prev × Fin n),
                                                  v perm ⟨E - 1, ⋯⟩ = perm.2) ∧
                                                ∀ (perm : ι_prev × Fin n),
                                                  DPTheory.Paper12.GeneratedPair (P_π perm)
                                                    (Q_π perm) 0 (η * σ)
                                                    (DPTheory.Paper12.shuffledSensitivity (v perm)
                                                      (2 * η * L))) →
                              (∀ (x y : α_in),
                                  Adj x y →
                                    max 1 ⌈↑α * R ^ 2 / (↑n * (η * σ) ^ 2)⌉₊ < E →
                                      let K_last := max 1 ⌈↑α * R ^ 2 / (↑n * (η * σ) ^ 2)⌉₊;
                                      let m := (E - K_last) / K₀;
                                      let e₀ := (E - K_last) % K₀;
                                      ∃ P_ckpt Q_ckpt K_blk K_blk' v_blk K_D K_D' v,
                                        (∀ j ≤ m, MeasureTheory.IsProbabilityMeasure (P_ckpt j)) ∧
                                          (∀ j ≤ m, MeasureTheory.IsProbabilityMeasure (Q_ckpt j)) ∧
                                            (e₀ = 0 → P_ckpt 0 = Q_ckpt 0) ∧
                                              (∀ (he0 : 1 ≤ e₀),
                                                  ∃ P0_π Q0_π v0,
                                                    (∀ (perm : ι_prev × Fin n),
                                                        MeasureTheory.IsProbabilityMeasure
                                                          (P0_π perm)) ∧
                                                      (∀ (perm : ι_prev × Fin n),
                                                          MeasureTheory.IsProbabilityMeasure
                                                            (Q0_π perm)) ∧
                                                        P_ckpt 0 =
                                                            DPTheory.Paper12.finAvgMeasure P0_π ∧
                                                          Q_ckpt 0 =
                                                              DPTheory.Paper12.finAvgMeasure Q0_π ∧
                                                            ⋯) ∧
                                                (∀ (j : Fin m) (perm : ι_prev × Fin n),
                                                    Measurable (K_blk j perm)) ∧
                                                  (∀ (j : Fin m) (perm : ι_prev × Fin n) (z : β),
                                                      MeasureTheory.IsProbabilityMeasure
                                                        (K_blk j perm z)) ∧
                                                    (∀ (j : Fin m) (perm : ι_prev × Fin n),
                                                        Measurable (K_blk' j perm)) ∧
                                                      (∀ (j : Fin m) (perm : ι_prev × Fin n)
                                                          (z : β),
                                                          MeasureTheory.IsProbabilityMeasure
                                                            (K_blk' j perm z)) ∧
                                                        (∀ (j : Fin m) (perm : ι_prev × Fin n),
                                                            v_blk j perm ⟨K₀ - 1, ⋯⟩ = perm.2) ∧
                                                          (∀ (j : Fin m),
                                                              (P_ckpt (↑j + 1) =
                                                                  DPTheory.Paper12.finAvgMeasure
                                                                    fun perm =>
                                                                    (P_ckpt ↑j).bind
                                                                      (K_blk j perm)) ∧
                                                                Q_ckpt (↑j + 1) =
                                                                  DPTheory.Paper12.finAvgMeasure
                                                                    fun perm =>
                                                                    (Q_ckpt ↑j).bind
                                                                      (K_blk' j perm)) ∧
                                                            (∀ (j : Fin m), ⋯) ∧ ⋯ ∧ ⋯) →
                                DPTheory.ProbRDP M Adj (↑α)
                                  (141 * ↑α ^ 2 * DPTheory.Paper12.thetaParam R L η σ n ^ 2 +
                                    562 * ↑α * L ^ 2 * (1 + Real.log ↑n) / (↑n * σ ^ 2))
```

### `DPTheory.Paper12.doubleWell_hasDerivAt` (`theorem`, L8735)

```lean
theorem DPTheory.Paper12.doubleWell_hasDerivAt :
∀ {β a : ℝ},
  0 < a →
    ∀ (w : ℝ),
      HasDerivAt (DPTheory.Paper12.doubleWell β a) (DPTheory.Paper12.doubleWellDeriv β a w) w
```

### `DPTheory.Paper12.doubleWell_hasDerivAt_deriv` (`theorem`, L8857)

```lean
theorem DPTheory.Paper12.doubleWell_hasDerivAt_deriv :
∀ {β a : ℝ},
  0 < a →
    ∀ (w : ℝ),
      HasDerivAt (DPTheory.Paper12.doubleWellDeriv β a) (DPTheory.Paper12.doubleWellDeriv2 β a w) w
```

### `DPTheory.Paper12.doubleWell_smooth` (`theorem`, L8951)

```lean
theorem DPTheory.Paper12.doubleWell_smooth :
∀ {β a : ℝ}, 0 ≤ β → ∀ (w : ℝ), |DPTheory.Paper12.doubleWellDeriv2 β a w| ≤ β
```

### `DPTheory.Paper12.doubleWell_dissipative` (`theorem`, L8962)

```lean
theorem DPTheory.Paper12.doubleWell_dissipative :
∀ {β a : ℝ},
  0 ≤ β →
    0 < a → ∀ (w : ℝ), β / 2 * w ^ 2 - β / 2 * a ^ 2 ≤ w * DPTheory.Paper12.doubleWellDeriv β a w
```

### `DPTheory.Paper12.doubleWellGradMap_properties` (`theorem`, L9029)

```lean
theorem DPTheory.Paper12.doubleWellGradMap_properties :
∀ {β a η : ℝ},
  0 < β →
    0 < a →
      0 < η →
        η ≤ 1 / β →
          Monotone (DPTheory.Paper12.doubleWellGradMap β a η) ∧
            (∀ (w : ℝ),
                DPTheory.Paper12.doubleWellGradMap β a η (-w) =
                  -DPTheory.Paper12.doubleWellGradMap β a η w) ∧
              ∀ w ∈ Set.Icc 0 (a / 2),
                (1 + 2 / Real.pi * η * β) * w ≤ DPTheory.Paper12.doubleWellGradMap β a η w
```

### `DPTheory.Paper12.doubleWell_gamma_lower_bound` (`theorem`, L9088)

```lean
theorem DPTheory.Paper12.doubleWell_gamma_lower_bound :
∀ {u : ℝ},
  0 < u →
    u ≤ 1 →
      have γ := 1 + 2 / Real.pi * u;
      √(u / 2) ≤ √(γ ^ 2 - 1) / γ
```

### `DPTheory.Paper12.doubleWellDeriv2_continuous` (`theorem`, L9139)

```lean
theorem DPTheory.Paper12.doubleWellDeriv2_continuous :
∀ {β a : ℝ}, 0 < a → Continuous (DPTheory.Paper12.doubleWellDeriv2 β a)
```

### `DPTheory.Paper12.doubleWellDeriv_lipschitz` (`theorem`, L9169)

```lean
theorem DPTheory.Paper12.doubleWellDeriv_lipschitz :
∀ {β a : ℝ},
  0 ≤ β →
    0 < a →
      ∀ (x y : ℝ),
        |DPTheory.Paper12.doubleWellDeriv β a x - DPTheory.Paper12.doubleWellDeriv β a y| ≤
          β * |x - y|
```

### `DPTheory.Paper12.stdNormalCDF_nonneg` (`theorem`, L9189)

```lean
theorem DPTheory.Paper12.stdNormalCDF_nonneg :
∀ (z : ℝ), 0 ≤ DPTheory.Paper12.stdNormalCDF z
```

### `DPTheory.Paper12.stdNormalCDF_le_one` (`theorem`, L9192)

```lean
theorem DPTheory.Paper12.stdNormalCDF_le_one :
∀ (z : ℝ), DPTheory.Paper12.stdNormalCDF z ≤ 1
```

### `DPTheory.Paper12.stdNormalCDF_mono` (`theorem`, L9197)

```lean
theorem DPTheory.Paper12.stdNormalCDF_mono :
Monotone DPTheory.Paper12.stdNormalCDF
```

### `DPTheory.Paper12.erfReal_mono` (`theorem`, L9202)

```lean
theorem DPTheory.Paper12.erfReal_mono :
Monotone DPTheory.Paper12.erfReal
```

### `DPTheory.Paper12.gaussianReal_atom_zero` (`theorem`, L9208)

```lean
theorem DPTheory.Paper12.gaussianReal_atom_zero :
∀ (μ : ℝ) {v : NNReal}, v ≠ 0 → ∀ (c : ℝ), (ProbabilityTheory.gaussianReal μ v) {c} = 0
```

### `DPTheory.Paper12.gaussianReal_Ioi_eq_Ici` (`theorem`, L9213)

```lean
theorem DPTheory.Paper12.gaussianReal_Ioi_eq_Ici :
∀ (μ : ℝ) {v : NNReal},
  v ≠ 0 →
    ∀ (c : ℝ),
      (ProbabilityTheory.gaussianReal μ v) (Set.Ioi c) =
        (ProbabilityTheory.gaussianReal μ v) (Set.Ici c)
```

### `DPTheory.Paper12.stdNormalCDF_neg` (`theorem`, L9218)

```lean
theorem DPTheory.Paper12.stdNormalCDF_neg :
∀ (z : ℝ), DPTheory.Paper12.stdNormalCDF (-z) = 1 - DPTheory.Paper12.stdNormalCDF z
```

### `DPTheory.Paper12.stdNormalCDF_zero` (`theorem`, L9230)

```lean
theorem DPTheory.Paper12.stdNormalCDF_zero :
DPTheory.Paper12.stdNormalCDF 0 = 1 / 2
```

### `DPTheory.Paper12.erfReal_pos` (`theorem`, L9235)

```lean
theorem DPTheory.Paper12.erfReal_pos :
∀ {z : ℝ}, 0 < z → 0 < DPTheory.Paper12.erfReal z
```

### `DPTheory.Paper12.gaussianReal_Ici_zero_eq_stdNormal` (`theorem`, L9263)

```lean
theorem DPTheory.Paper12.gaussianReal_Ici_zero_eq_stdNormal :
∀ (μ σ : ℝ) (hσ : 0 < σ),
  (ProbabilityTheory.gaussianReal μ (NNReal.mk (σ ^ 2) ⋯)) (Set.Ici 0) =
    (ProbabilityTheory.gaussianReal 0 1) (Set.Iic (μ / σ))
```

### `DPTheory.Paper12.gaussianReal_integral_stdNormalCDF` (`theorem`, L9281)

```lean
theorem DPTheory.Paper12.gaussianReal_integral_stdNormalCDF :
∀ (μ s₀ σ_tilde : ℝ),
  0 < s₀ →
    ∀ (hσ : 0 < σ_tilde),
      ∫ (x : ℝ),
          DPTheory.Paper12.stdNormalCDF (x / s₀) -
            1 / 2 ∂ProbabilityTheory.gaussianReal μ (NNReal.mk (σ_tilde ^ 2) ⋯) =
        DPTheory.Paper12.stdNormalCDF (μ / √(s₀ ^ 2 + σ_tilde ^ 2)) - 1 / 2
```

### `DPTheory.Paper12.stdNormalCDF_neg_le_half_exp` (`theorem`, L9351)

```lean
theorem DPTheory.Paper12.stdNormalCDF_neg_le_half_exp :
∀ {z : ℝ}, 0 ≤ z → DPTheory.Paper12.stdNormalCDF (-z) ≤ 1 / 2 * Real.exp (-z ^ 2 / 2)
```

### `DPTheory.Paper12.doubleWellGradMap_continuous` (`theorem`, L9368)

```lean
theorem DPTheory.Paper12.doubleWellGradMap_continuous :
∀ {β a η : ℝ}, 0 < a → Continuous (DPTheory.Paper12.doubleWellGradMap β a η)
```

### `DPTheory.Paper12.dwStepKernel_measurable` (`theorem`, L9373)

```lean
theorem DPTheory.Paper12.dwStepKernel_measurable :
∀ {β a η σ : ℝ}, 0 < a → ∀ (drift : ℝ), Measurable (DPTheory.Paper12.dwStepKernel β a η σ drift)
```

### `DPTheory.Paper12.dwStepKernel_isProbabilityMeasure` (`theorem`, L9379)

```lean
theorem DPTheory.Paper12.dwStepKernel_isProbabilityMeasure :
∀ (β a η σ drift w : ℝ),
  MeasureTheory.IsProbabilityMeasure (DPTheory.Paper12.dwStepKernel β a η σ drift w)
```

### `DPTheory.Paper12.dwCyclicChain_isProbabilityMeasure` (`theorem`, L9399)

```lean
theorem DPTheory.Paper12.dwCyclicChain_isProbabilityMeasure :
∀ {β a η L σ : ℝ},
  0 < a →
    ∀ (n : ℕ) (sgn : ℝ) (t : ℕ),
      MeasureTheory.IsProbabilityMeasure (DPTheory.Paper12.dwCyclicChain β a η L σ n sgn t)
```

### `DPTheory.Paper12.dwAuxChain_isProbabilityMeasure` (`theorem`, L9408)

```lean
theorem DPTheory.Paper12.dwAuxChain_isProbabilityMeasure :
∀ {β a η L σ : ℝ},
  0 < a → ∀ (t : ℕ), MeasureTheory.IsProbabilityMeasure (DPTheory.Paper12.dwAuxChain β a η L σ t)
```

### `DPTheory.Paper12.dwCyclicChain_odd_symm` (`theorem`, L9418)

```lean
theorem DPTheory.Paper12.dwCyclicChain_odd_symm :
∀ {β a η L σ : ℝ},
  0 < β →
    0 < a →
      0 < η →
        η ≤ 1 / β →
          ∀ (n T : ℕ),
            DPTheory.Paper12.dwCyclicChain β a η L σ n (-1) T =
              MeasureTheory.Measure.map Neg.neg (DPTheory.Paper12.dwCyclicChain β a η L σ n 1 T)
```

### `DPTheory.Paper12.dwCyclicChain_eq_dwAuxChain_of_le` (`theorem`, L9438)

```lean
theorem DPTheory.Paper12.dwCyclicChain_eq_dwAuxChain_of_le :
∀ {β a η L σ : ℝ},
  0 < β →
    0 < a →
      0 < η →
        η ≤ 1 / β →
          ∀ {n T : ℕ},
            T ≤ n →
              DPTheory.Paper12.dwCyclicChain β a η L σ n 1 T =
                  DPTheory.Paper12.dwAuxChain β a η L σ T ∧
                DPTheory.Paper12.dwCyclicChain β a η L σ n (-1) T =
                  MeasureTheory.Measure.map Neg.neg (DPTheory.Paper12.dwAuxChain β a η L σ T)
```

### `DPTheory.Paper12.lintegral_mono_of_stochDom` (`theorem`, L9478)

```lean
theorem DPTheory.Paper12.lintegral_mono_of_stochDom :
∀ {μ ν : MeasureTheory.Measure ℝ},
  DPTheory.Paper12.StochDom μ ν →
    ∀ {f : ℝ → ENNReal},
      Measurable f → Monotone f → (∀ (x : ℝ), f x ≤ 1) → ∫⁻ (x : ℝ), f x ∂μ ≤ ∫⁻ (x : ℝ), f x ∂ν
```

### `DPTheory.Paper12.gaussianReal_upperSet_mono` (`theorem`, L9496)

```lean
theorem DPTheory.Paper12.gaussianReal_upperSet_mono :
∀ {μ₁ μ₂ : ℝ},
  μ₁ ≤ μ₂ →
    ∀ (v : NNReal) {A : Set ℝ},
      IsUpperSet A →
        MeasurableSet A →
          (ProbabilityTheory.gaussianReal μ₁ v) A ≤ (ProbabilityTheory.gaussianReal μ₂ v) A
```

### `DPTheory.Paper12.dwAuxChain_stochDom_dwCyclicChain` (`theorem`, L9506)

```lean
theorem DPTheory.Paper12.dwAuxChain_stochDom_dwCyclicChain :
∀ {β a η L σ : ℝ},
  0 < β →
    0 < a →
      0 < η →
        η ≤ 1 / β →
          0 ≤ L →
            ∀ (n T : ℕ),
              T ≥ 1 →
                DPTheory.Paper12.StochDom (DPTheory.Paper12.dwAuxChain β a η L σ T)
                  (DPTheory.Paper12.dwCyclicChain β a η L σ n 1 T)
```

### `DPTheory.Paper12.gaussianReal_posOddDom` (`theorem`, L9551)

```lean
theorem DPTheory.Paper12.gaussianReal_posOddDom :
∀ {μ : ℝ},
  0 ≤ μ → ∀ {v : NNReal}, v ≠ 0 → DPTheory.Paper12.PosOddDom (ProbabilityTheory.gaussianReal μ v)
```

### `DPTheory.Paper12.dwAuxChain_posOddDom` (`theorem`, L9568)

```lean
theorem DPTheory.Paper12.dwAuxChain_posOddDom :
∀ {β a η L σ : ℝ},
  0 < β →
    0 < a →
      0 < η →
        η ≤ 1 / β →
          0 ≤ L →
            0 < σ →
              ∀ T ≥ 1,
                DPTheory.Paper12.PosOddDom (DPTheory.Paper12.dwAuxChain β a η L σ T) ∧
                  (DPTheory.Paper12.dwAuxChain β a η L σ T) {0} = 0
```

### `DPTheory.Paper12.integral_odd_bounds_of_posOddDom` (`theorem`, L9670)

```lean
theorem DPTheory.Paper12.integral_odd_bounds_of_posOddDom :
∀ {μ : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure μ],
  DPTheory.Paper12.PosOddDom μ →
    μ {0} = 0 →
      ∀ {g : ℝ → ℝ},
        Measurable g →
          (∀ (w : ℝ), g (-w) = -g w) →
            ∀ {B : ℝ},
              (∀ (w : ℝ), |g w| ≤ B) →
                (∀ (c : ℝ),
                    (∀ w > 0, c ≤ g w) →
                      c * ((μ (Set.Ioi 0)).toReal - (μ (Set.Iio 0)).toReal) ≤ ∫ (w : ℝ), g w ∂μ) ∧
                  ∀ (M : ℝ),
                    (∀ w > 0, g w ≤ M) →
                      ∫ (w : ℝ), g w ∂μ ≤ M * ((μ (Set.Ioi 0)).toReal - (μ (Set.Iio 0)).toReal)
```

### `DPTheory.Paper12.dwCyclicChain_Ioi_symm_and_gap` (`theorem`, L9746)

```lean
theorem DPTheory.Paper12.dwCyclicChain_Ioi_symm_and_gap :
∀ {β a η L σ : ℝ} {n T : ℕ},
  0 < β →
    0 < a →
      0 < η →
        η ≤ 1 / β →
          0 < L →
            0 < σ →
              1 ≤ T →
                have γ := 1 + 2 / Real.pi * η * β;
                have p := ((DPTheory.Paper12.dwCyclicChain β a η L σ n 1 T) (Set.Ioi 0)).toReal;
                ((DPTheory.Paper12.dwCyclicChain β a η L σ n (-1) T) (Set.Ioi 0)).toReal = 1 - p ∧
                  (0 ≤ p ∧ p ≤ 1) ∧
                    (1 +
                          (DPTheory.Paper12.erfReal (L / (√2 * σ) * (√(γ ^ 2 - 1) / γ)) -
                            (↑T - 1) * Real.exp (-(β * a ^ 2) / (2 * Real.pi * η * σ ^ 2)))) /
                        2 ≤
                      p
```

### `DPTheory.Paper12.thm_double_well_chain_tv_lower_bound` (`theorem`, L10005)

```lean
theorem DPTheory.Paper12.thm_double_well_chain_tv_lower_bound :
∀ {β a η L σ : ℝ} {n T : ℕ},
  0 < β →
    0 < a →
      0 < η →
        η ≤ 1 / β →
          0 < L →
            0 < σ →
              1 ≤ T →
                have γ := 1 + 2 / Real.pi * η * β;
                DPTheory.Paper12.erfReal (L / (√2 * σ) * (√(γ ^ 2 - 1) / γ)) -
                    (↑T - 1) * Real.exp (-(β * a ^ 2) / (2 * Real.pi * η * σ ^ 2)) ≤
                  DPTheory.tvProb (DPTheory.Paper12.dwCyclicChain β a η L σ n 1 T)
                    (DPTheory.Paper12.dwCyclicChain β a η L σ n (-1) T)
```

### `DPTheory.Paper12.thm_double_well_renyi_separation` (`theorem`, L10030)

```lean
theorem DPTheory.Paper12.thm_double_well_renyi_separation :
∀ {α_in : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {M : α_in → MeasureTheory.Measure β}
  {Adj : α_in → α_in → Prop} {D' D : α_in},
  Adj D' D →
    ∀ [MeasureTheory.IsProbabilityMeasure (M D')] [MeasureTheory.IsProbabilityMeasure (M D)]
      {τ : ℝ},
      0 ≤ τ →
        τ ≤ DPTheory.tvProb (M D') (M D) →
          (∀ (α : ℝ),
              1 < α →
                ENNReal.ofReal (2 * τ ^ 2) ≤ InformationTheory.klDiv (M D') (M D) ∧
                  ENNReal.ofReal (2 * τ ^ 2) ≤ DPTheory.renyiDiv α (M D') (M D)) ∧
            ∀ (α B : ℝ), 1 < α → B < 2 * τ ^ 2 → ¬DPTheory.ProbRDP M Adj α B
```

### `DPTheory.Paper12.thm_double_well_chain_positive_regime` (`theorem`, L10070)

```lean
theorem DPTheory.Paper12.thm_double_well_chain_positive_regime :
∀ {β a η L σ : ℝ} {n T : ℕ},
  0 < β →
    0 < a →
      0 < η →
        η ≤ 1 / β →
          0 < L →
            0 < σ →
              1 ≤ T →
                (↑T - 1) * Real.exp (-(β * a ^ 2) / (2 * Real.pi * η * σ ^ 2)) ≤
                    1 / 2 * DPTheory.Paper12.erfReal (L / (2 * σ) * √(η * β)) →
                  have τ := 1 / 2 * DPTheory.Paper12.erfReal (L / (2 * σ) * √(η * β));
                  have M := fun b =>
                    DPTheory.Paper12.dwCyclicChain β a η L σ n (if b = true then 1 else -1) T;
                  0 < τ ∧
                    τ ≤ DPTheory.tvProb (M true) (M false) ∧
                      (∀ (α : ℝ),
                          1 < α →
                            ENNReal.ofReal (2 * τ ^ 2) ≤
                                InformationTheory.klDiv (M true) (M false) ∧
                              ENNReal.ofReal (2 * τ ^ 2) ≤ DPTheory.renyiDiv α (M true) (M false)) ∧
                        ∀ (α B : ℝ),
                          1 < α → B < 2 * τ ^ 2 → ¬DPTheory.ProbRDP M (fun x y => x ≠ y) α B
```

### `DPTheory.Paper12.thm_double_well_positive_regime_exists` (`theorem`, L10127)

```lean
theorem DPTheory.Paper12.thm_double_well_positive_regime_exists :
∀ {β η L σ : ℝ} {T : ℕ},
  0 < β →
    0 < η →
      0 < L →
        0 < σ →
          1 ≤ T →
            ∃ a,
              0 < a ∧
                (↑T - 1) * Real.exp (-(β * a ^ 2) / (2 * Real.pi * η * σ ^ 2)) ≤
                  1 / 2 * DPTheory.Paper12.erfReal (L / (2 * σ) * √(η * β))
```

### `DPTheory.Paper12.quinticSmoother_properties` (`theorem`, L10182)

```lean
theorem DPTheory.Paper12.quinticSmoother_properties :
(∀ (u : ℝ),
    HasDerivAt DPTheory.Paper12.quinticSmoother (DPTheory.Paper12.quinticSmootherDeriv u) u) ∧
  (∀ (u : ℝ),
      HasDerivAt DPTheory.Paper12.quinticSmootherDeriv (DPTheory.Paper12.quinticSmootherDeriv2 u)
        u) ∧
    (DPTheory.Paper12.quinticSmoother 0 = 0 ∧
        DPTheory.Paper12.quinticSmoother 1 = 1 ∧
          DPTheory.Paper12.quinticSmootherDeriv 0 = 0 ∧
            DPTheory.Paper12.quinticSmootherDeriv 1 = 0 ∧
              DPTheory.Paper12.quinticSmootherDeriv2 0 = 0 ∧
                DPTheory.Paper12.quinticSmootherDeriv2 1 = 0) ∧
      ∀ u ∈ Set.Icc 0 1,
        0 ≤ DPTheory.Paper12.quinticSmoother u ∧
          DPTheory.Paper12.quinticSmoother u ≤ 1 ∧
            0 ≤ DPTheory.Paper12.quinticSmootherDeriv u ∧
              DPTheory.Paper12.quinticSmootherDeriv u ≤ 15 / 8 ∧
                |DPTheory.Paper12.quinticSmootherDeriv2 u| ≤ 10 / √3
```

### `DPTheory.Paper12.clockLocked_scalar_sens_ineq` (`theorem`, L10271)

```lean
theorem DPTheory.Paper12.clockLocked_scalar_sens_ineq :
∀ {u : ℝ},
  0 ≤ u →
    u ≤ 1 →
      (1 - DPTheory.Paper12.quinticSmoother u) ^ 2 +
          (0.2 * DPTheory.Paper12.quinticSmootherDeriv u) ^ 2 ≤
        1
```

### `DPTheory.Paper12.clockLocked_gershgorin_3beta` (`theorem`, L10331)

```lean
theorem DPTheory.Paper12.clockLocked_gershgorin_3beta :
∀ {β r_w D_c H_cc H_cy H_yy : ℝ},
  0 < β →
    0 ≤ r_w →
      0 < D_c →
        r_w / D_c ≤ 1 / 100 →
          |H_cc| ≤ 256.7 / D_c ^ 2 * (11.75 * β * r_w ^ 2) →
            |H_cy| ≤ 12.5 / D_c * (337 / 81 * β * r_w) →
              |H_yy| ≤ 2.29 * β →
                |H_cc| < 0.31 * β ∧
                  |H_cy| < 0.53 * β ∧
                    max (|H_cc| + |H_cy|) (|H_yy| + |H_cy|) < 2.82 * β ∧
                      max (|H_cc| + |H_cy|) (|H_yy| + |H_cy|) < 3 * β
```

### `DPTheory.Paper12.clockLocked_one_step_reset` (`theorem`, L10356)

```lean
theorem DPTheory.Paper12.clockLocked_one_step_reset :
∀ {β L y ξ : ℝ},
  β ≠ 0 →
    ∀ (sgn : ℝ),
      have η := 1 / (2 * β);
      y - η * (2 * β * y + sgn * L) + ξ = -(sgn * (η * L)) + ξ
```

### `DPTheory.Paper12.exp_two_mul_le_ratio` (`theorem`, L10369)

```lean
theorem DPTheory.Paper12.exp_two_mul_le_ratio :
∀ {Δ₀ : ℝ}, 0 ≤ Δ₀ → Δ₀ < 1 → Real.exp (2 * Δ₀) ≤ (1 + Δ₀) / (1 - Δ₀)
```

### `DPTheory.Paper12.clockWindow_properties` (`theorem`, L10513)

```lean
theorem DPTheory.Paper12.clockWindow_properties :
∀ {D_c : ℝ},
  0 < D_c →
    (∀ (j : ℕ) (c : ℝ),
        0 ≤ DPTheory.Paper12.clockWindow D_c j c ∧ DPTheory.Paper12.clockWindow D_c j c ≤ 1) ∧
      (∀ (j : ℕ) (c : ℝ),
          0.45 * D_c ≤ |c - ↑j * D_c| →
            DPTheory.Paper12.clockWindow D_c j c = 0 ∧
              DPTheory.Paper12.clockWindowDeriv D_c j c = 0) ∧
        (∀ (j₁ j₂ : ℕ) (c : ℝ),
            j₁ ≠ j₂ →
              DPTheory.Paper12.clockWindow D_c j₁ c = 0 ∧
                  DPTheory.Paper12.clockWindowDeriv D_c j₁ c = 0 ∨
                DPTheory.Paper12.clockWindow D_c j₂ c = 0 ∧
                  DPTheory.Paper12.clockWindowDeriv D_c j₂ c = 0) ∧
          ∀ (j : ℕ) (c : ℝ),
            |DPTheory.Paper12.clockWindowDeriv D_c j c| ≤ 12.5 / D_c ∧
              |DPTheory.Paper12.clockWindowDeriv2 D_c j c| ≤ 256.7 / D_c ^ 2
```

### `DPTheory.Paper12.clockResetDeltaV_and_tau_bounds` (`theorem`, L10602)

```lean
theorem DPTheory.Paper12.clockResetDeltaV_and_tau_bounds :
∀ {β r_w : ℝ},
  0 < β →
    0 < r_w →
      (∀ (y : ℝ),
          |DPTheory.Paper12.clockTiltTau r_w y| ≤ 3 * r_w ∧
            |DPTheory.Paper12.clockTiltTauDeriv r_w y| ≤ 1) ∧
        ∀ (y : ℝ),
          |DPTheory.Paper12.clockResetDeltaV β r_w y| ≤ 8.75 * β * r_w ^ 2 ∧
            |DPTheory.Paper12.clockResetDeltaVDeriv β r_w y| ≤ 256 / 81 * β * r_w
```

### `DPTheory.Paper12.clockLocked_allPairs_sensitivity` (`theorem`, L10782)

```lean
theorem DPTheory.Paper12.clockLocked_allPairs_sensitivity :
∀ {K : ℕ} {β r_w D_c v_clk L : ℝ},
  0 < β →
    0 < r_w →
      0 < D_c →
        0 ≤ L →
          L ≤ β * r_w →
            r_w / D_c ≤ 1 / 100 →
              ∀ (w : ℝ × (Fin K → ℝ)),
                have gP := DPTheory.Paper12.clockLockedGradZ1 β r_w D_c v_clk L 1 w;
                have gM := DPTheory.Paper12.clockLockedGradZ1 β r_w D_c v_clk L (-1) w;
                have gB := DPTheory.Paper12.clockLockedGradBase β r_w D_c v_clk w;
                (gP.1 - gM.1) ^ 2 + ∑ j, (gP.2 j - gM.2 j) ^ 2 ≤ (2 * L) ^ 2 ∧
                  ∀ (sgn : ℝ),
                    |sgn| ≤ 1 →
                      have gS := DPTheory.Paper12.clockLockedGradZ1 β r_w D_c v_clk L sgn w;
                      (gS.1 - gB.1) ^ 2 + ∑ j, (gS.2 j - gB.2 j) ^ 2 ≤ (4.17 * β * r_w) ^ 2
```

### `DPTheory.Paper12.clockLockedDissipativityB_le` (`theorem`, L11023)

```lean
theorem DPTheory.Paper12.clockLockedDissipativityB_le :
∀ {K : ℕ} {β r_w D_c v_clk : ℝ},
  0 < β →
    0 < r_w →
      0 < D_c →
        r_w / D_c ≤ 1 / 100 →
          |v_clk| ≤ 2 * β * D_c →
            0 ≤ DPTheory.Paper12.clockLockedDissipativityB K β r_w D_c v_clk ∧
              DPTheory.Paper12.clockLockedDissipativityB K β r_w D_c v_clk ≤
                6 * β * (↑K + 2) ^ 2 * D_c ^ 2
```

### `DPTheory.Paper12.clockLocked_global_dissipative_explicit` (`theorem`, L11068)

```lean
theorem DPTheory.Paper12.clockLocked_global_dissipative_explicit :
∀ {K : ℕ} {β r_w D_c v_clk L : ℝ},
  0 < β →
    0 < r_w →
      0 < D_c →
        0 ≤ L →
          L ≤ β * r_w →
            r_w / D_c ≤ 1 / 100 →
              ∀ (w : ℝ × (Fin K → ℝ)),
                have B := DPTheory.Paper12.clockLockedDissipativityB K β r_w D_c v_clk;
                have gB := DPTheory.Paper12.clockLockedGradBase β r_w D_c v_clk w;
                β / 2 * (w.1 ^ 2 + ∑ j, w.2 j ^ 2) - B ≤ gB.1 * w.1 + ∑ j, gB.2 j * w.2 j ∧
                  ∀ (sgn : ℝ),
                    |sgn| ≤ 1 →
                      have gS := DPTheory.Paper12.clockLockedGradZ1 β r_w D_c v_clk L sgn w;
                      β / 2 * (w.1 ^ 2 + ∑ j, w.2 j ^ 2) - B ≤ gS.1 * w.1 + ∑ j, gS.2 j * w.2 j
```

### `DPTheory.Paper12.clockLocked_global_dissipative` (`theorem`, L11351)

```lean
theorem DPTheory.Paper12.clockLocked_global_dissipative :
∀ {K : ℕ} {β r_w D_c v_clk L : ℝ},
  0 < β →
    0 < r_w →
      0 < D_c →
        0 ≤ L →
          L ≤ β * r_w →
            r_w / D_c ≤ 1 / 100 →
              ∃ B,
                0 ≤ B ∧
                  ∀ (w : ℝ × (Fin K → ℝ)),
                    have gB := DPTheory.Paper12.clockLockedGradBase β r_w D_c v_clk w;
                    β / 2 * (w.1 ^ 2 + ∑ j, w.2 j ^ 2) - B ≤ gB.1 * w.1 + ∑ j, gB.2 j * w.2 j ∧
                      ∀ (sgn : ℝ),
                        |sgn| ≤ 1 →
                          have gS := DPTheory.Paper12.clockLockedGradZ1 β r_w D_c v_clk L sgn w;
                          β / 2 * (w.1 ^ 2 + ∑ j, w.2 j ^ 2) - B ≤ gS.1 * w.1 + ∑ j, gS.2 j * w.2 j
```

### `DPTheory.Paper12.quinticSmootherClamped_hasDerivAt` (`theorem`, L11513)

```lean
theorem DPTheory.Paper12.quinticSmootherClamped_hasDerivAt :
∀ (u : ℝ),
  HasDerivAt DPTheory.Paper12.quinticSmootherClamped
    (DPTheory.Paper12.quinticSmootherClampedDeriv u) u
```

### `DPTheory.Paper12.quinticSmootherClampedDeriv_hasDerivAt` (`theorem`, L11536)

```lean
theorem DPTheory.Paper12.quinticSmootherClampedDeriv_hasDerivAt :
∀ (u : ℝ),
  HasDerivAt DPTheory.Paper12.quinticSmootherClampedDeriv
    (DPTheory.Paper12.quinticSmootherClampedDeriv2 u) u
```

### `DPTheory.Paper12.quinticSmootherClampedDeriv2_continuous` (`theorem`, L11559)

```lean
theorem DPTheory.Paper12.quinticSmootherClampedDeriv2_continuous :
Continuous DPTheory.Paper12.quinticSmootherClampedDeriv2
```

### `DPTheory.Paper12.quinticSmootherIntegral_hasDerivAt` (`theorem`, L11577)

```lean
theorem DPTheory.Paper12.quinticSmootherIntegral_hasDerivAt :
∀ (u : ℝ),
  HasDerivAt DPTheory.Paper12.quinticSmootherIntegral (DPTheory.Paper12.quinticSmootherClamped u) u
```

### `DPTheory.Paper12.quinticSmootherDoubleIntegral_hasDerivAt` (`theorem`, L11607)

```lean
theorem DPTheory.Paper12.quinticSmootherDoubleIntegral_hasDerivAt :
∀ (u : ℝ),
  HasDerivAt DPTheory.Paper12.quinticSmootherDoubleIntegral
    (DPTheory.Paper12.quinticSmootherIntegral u) u
```

### `DPTheory.Paper12.clockPotential_hasDerivAt` (`theorem`, L11645)

```lean
theorem DPTheory.Paper12.clockPotential_hasDerivAt :
∀ (K : ℕ) {β D_c v_clk : ℝ},
  0 < D_c →
    ∀ (c : ℝ),
      HasDerivAt (DPTheory.Paper12.clockPotential K β D_c v_clk)
        (DPTheory.Paper12.clockPotentialDeriv K β D_c v_clk c) c
```

### `DPTheory.Paper12.clockPotentialDeriv_hasDerivAt` (`theorem`, L11707)

```lean
theorem DPTheory.Paper12.clockPotentialDeriv_hasDerivAt :
∀ (K : ℕ) {β D_c v_clk : ℝ},
  0 < D_c →
    ∀ (c : ℝ),
      HasDerivAt (DPTheory.Paper12.clockPotentialDeriv K β D_c v_clk)
        (DPTheory.Paper12.clockPotentialDeriv2 K β D_c c) c
```

### `DPTheory.Paper12.clockPotentialDeriv2_continuous` (`theorem`, L11765)

```lean
theorem DPTheory.Paper12.clockPotentialDeriv2_continuous :
∀ (K : ℕ) {β D_c : ℝ}, 0 < D_c → Continuous (DPTheory.Paper12.clockPotentialDeriv2 K β D_c)
```

### `DPTheory.Paper12.clockWindow_hasDerivAt` (`theorem`, L11798)

```lean
theorem DPTheory.Paper12.clockWindow_hasDerivAt :
∀ {D_c : ℝ},
  0 < D_c →
    ∀ (j : ℕ) (c : ℝ),
      HasDerivAt (DPTheory.Paper12.clockWindow D_c j) (DPTheory.Paper12.clockWindowDeriv D_c j c) c
```

### `DPTheory.Paper12.clockWindowDeriv_hasDerivAt` (`theorem`, L11852)

```lean
theorem DPTheory.Paper12.clockWindowDeriv_hasDerivAt :
∀ {D_c : ℝ},
  0 < D_c →
    ∀ (j : ℕ) (c : ℝ),
      HasDerivAt (DPTheory.Paper12.clockWindowDeriv D_c j)
        (DPTheory.Paper12.clockWindowDeriv2 D_c j c) c
```

### `DPTheory.Paper12.clockWindowDeriv2_continuous` (`theorem`, L11912)

```lean
theorem DPTheory.Paper12.clockWindowDeriv2_continuous :
∀ {D_c : ℝ} (j : ℕ), Continuous (DPTheory.Paper12.clockWindowDeriv2 D_c j)
```

### `DPTheory.Paper12.clockResetDeltaV_hasDerivAt` (`theorem`, L11967)

```lean
theorem DPTheory.Paper12.clockResetDeltaV_hasDerivAt :
∀ {β r_w : ℝ},
  0 < r_w →
    ∀ (y : ℝ),
      HasDerivAt (DPTheory.Paper12.clockResetDeltaV β r_w)
        (DPTheory.Paper12.clockResetDeltaVDeriv β r_w y) y
```

### `DPTheory.Paper12.clockResetDeltaVDeriv_hasDerivAt` (`theorem`, L12089)

```lean
theorem DPTheory.Paper12.clockResetDeltaVDeriv_hasDerivAt :
∀ {β r_w : ℝ},
  0 < r_w →
    ∀ (y : ℝ),
      HasDerivAt (DPTheory.Paper12.clockResetDeltaVDeriv β r_w)
        (DPTheory.Paper12.clockResetDeltaVDeriv2 β r_w y) y
```

### `DPTheory.Paper12.clockResetDeltaVDeriv2_continuous` (`theorem`, L12208)

```lean
theorem DPTheory.Paper12.clockResetDeltaVDeriv2_continuous :
∀ {β r_w : ℝ}, 0 < r_w → Continuous (DPTheory.Paper12.clockResetDeltaVDeriv2 β r_w)
```

### `DPTheory.Paper12.clockTiltTau_hasDerivAt` (`theorem`, L12252)

```lean
theorem DPTheory.Paper12.clockTiltTau_hasDerivAt :
∀ {r_w : ℝ},
  0 < r_w →
    ∀ (y : ℝ),
      HasDerivAt (DPTheory.Paper12.clockTiltTau r_w) (DPTheory.Paper12.clockTiltTauDeriv r_w y) y
```

### `DPTheory.Paper12.clockTiltTauDeriv_hasDerivAt` (`theorem`, L12352)

```lean
theorem DPTheory.Paper12.clockTiltTauDeriv_hasDerivAt :
∀ {r_w : ℝ},
  0 < r_w →
    ∀ (y : ℝ),
      HasDerivAt (DPTheory.Paper12.clockTiltTauDeriv r_w)
        (DPTheory.Paper12.clockTiltTauDeriv2 r_w y) y
```

### `DPTheory.Paper12.clockTiltTauDeriv2_continuous` (`theorem`, L12424)

```lean
theorem DPTheory.Paper12.clockTiltTauDeriv2_continuous :
∀ {r_w : ℝ}, 0 < r_w → Continuous (DPTheory.Paper12.clockTiltTauDeriv2 r_w)
```

### `DPTheory.Paper12.clkDomain_inner` (`theorem`, L12496)

```lean
theorem DPTheory.Paper12.clkDomain_inner :
∀ {K : ℕ} (u v : DPTheory.Paper12.ClockDomain K),
  inner ℝ u v = u.ofLp.1 * v.ofLp.1 + ∑ j, u.ofLp.2.ofLp j * v.ofLp.2.ofLp j
```

### `DPTheory.Paper12.clkDomain_norm_sq` (`theorem`, L12502)

```lean
theorem DPTheory.Paper12.clkDomain_norm_sq :
∀ {K : ℕ} (u : DPTheory.Paper12.ClockDomain K), ‖u‖ ^ 2 = u.ofLp.1 ^ 2 + ∑ j, u.ofLp.2.ofLp j ^ 2
```

### `DPTheory.Paper12.clkDomain_decomp` (`theorem`, L12506)

```lean
theorem DPTheory.Paper12.clkDomain_decomp :
∀ {K : ℕ} (u : DPTheory.Paper12.ClockDomain K),
  u =
    (DPTheory.Paper12.clkInjC K) ((DPTheory.Paper12.clkProjC K) u) +
      ∑ j, (DPTheory.Paper12.clkInjY K j) ((DPTheory.Paper12.clkProjY K j) u)
```

### `DPTheory.Paper12.hasFDerivAt_clockLockedBasePotential` (`theorem`, L12592)

```lean
theorem DPTheory.Paper12.hasFDerivAt_clockLockedBasePotential :
∀ {K : ℕ} {β r_w D_c v_clk : ℝ},
  0 < r_w →
    0 < D_c →
      ∀ (w : DPTheory.Paper12.ClockDomain K),
        HasFDerivAt (DPTheory.Paper12.clockLockedBasePotential β r_w D_c v_clk)
          ((innerSL ℝ) (DPTheory.Paper12.clockLockedGradBaseL2 β r_w D_c v_clk w)) w
```

### `DPTheory.Paper12.hasFDerivAt_clockLockedZ1Potential` (`theorem`, L12611)

```lean
theorem DPTheory.Paper12.hasFDerivAt_clockLockedZ1Potential :
∀ {K : ℕ} {β r_w D_c v_clk L sgn : ℝ},
  0 < r_w →
    0 < D_c →
      ∀ (w : DPTheory.Paper12.ClockDomain K),
        HasFDerivAt (DPTheory.Paper12.clockLockedZ1Potential β r_w D_c v_clk L sgn)
          ((innerSL ℝ) (DPTheory.Paper12.clockLockedGradZ1L2 β r_w D_c v_clk L sgn w)) w
```

### `DPTheory.Paper12.hasFDerivAt_clockLockedGradBaseL2` (`theorem`, L12632)

```lean
theorem DPTheory.Paper12.hasFDerivAt_clockLockedGradBaseL2 :
∀ {K : ℕ} {β r_w D_c v_clk : ℝ},
  0 < r_w →
    0 < D_c →
      ∀ (w : DPTheory.Paper12.ClockDomain K),
        HasFDerivAt (DPTheory.Paper12.clockLockedGradBaseL2 β r_w D_c v_clk)
          (DPTheory.Paper12.clockLockedHessBaseL2 β r_w D_c w) w
```

### `DPTheory.Paper12.hasFDerivAt_clockLockedGradZ1L2` (`theorem`, L12651)

```lean
theorem DPTheory.Paper12.hasFDerivAt_clockLockedGradZ1L2 :
∀ {K : ℕ} {β r_w D_c v_clk L sgn : ℝ},
  0 < r_w →
    0 < D_c →
      ∀ (w : DPTheory.Paper12.ClockDomain K),
        HasFDerivAt (DPTheory.Paper12.clockLockedGradZ1L2 β r_w D_c v_clk L sgn)
          (DPTheory.Paper12.clockLockedHessZ1L2 β r_w D_c L sgn w) w
```

### `DPTheory.Paper12.clockLockedBasePotential_contDiff_two` (`theorem`, L12704)

```lean
theorem DPTheory.Paper12.clockLockedBasePotential_contDiff_two :
∀ {K : ℕ} {β r_w D_c v_clk : ℝ},
  0 < r_w → 0 < D_c → ContDiff ℝ 2 (DPTheory.Paper12.clockLockedBasePotential β r_w D_c v_clk)
```

### `DPTheory.Paper12.clockLockedZ1Potential_contDiff_two` (`theorem`, L12732)

```lean
theorem DPTheory.Paper12.clockLockedZ1Potential_contDiff_two :
∀ {K : ℕ} {β r_w D_c v_clk L sgn : ℝ},
  0 < r_w → 0 < D_c → ContDiff ℝ 2 (DPTheory.Paper12.clockLockedZ1Potential β r_w D_c v_clk L sgn)
```

### `DPTheory.Paper12.clockLocked_Hyy_bound` (`theorem`, L12828)

```lean
theorem DPTheory.Paper12.clockLocked_Hyy_bound :
∀ {β r_w L sgn χ y : ℝ},
  0 < β →
    0 < r_w →
      0 ≤ L →
        L ≤ β * r_w →
          |sgn| ≤ 1 →
            0 ≤ χ →
              χ ≤ 1 →
                |DPTheory.Paper12.doubleWellDeriv2 β r_w y +
                      χ *
                        (DPTheory.Paper12.clockResetDeltaVDeriv2 β r_w y +
                          sgn * L * DPTheory.Paper12.clockTiltTauDeriv2 r_w y)| ≤
                  2.29 * β
```

### `DPTheory.Paper12.clockPotentialDeriv2_abs_le` (`theorem`, L12944)

```lean
theorem DPTheory.Paper12.clockPotentialDeriv2_abs_le :
∀ (K : ℕ) {β D_c : ℝ}, 0 ≤ β → ∀ (c : ℝ), |DPTheory.Paper12.clockPotentialDeriv2 K β D_c c| ≤ β
```

### `DPTheory.Paper12.clockLockedHessBaseL2_opNorm_le` (`theorem`, L12962)

```lean
theorem DPTheory.Paper12.clockLockedHessBaseL2_opNorm_le :
∀ {K : ℕ} {β r_w D_c : ℝ},
  0 ≤ β →
    ∀ (w : DPTheory.Paper12.ClockDomain K), ‖DPTheory.Paper12.clockLockedHessBaseL2 β r_w D_c w‖ ≤ β
```

### `DPTheory.Paper12.clockLockedGradBaseL2_lipschitz` (`theorem`, L12988)

```lean
theorem DPTheory.Paper12.clockLockedGradBaseL2_lipschitz :
∀ {K : ℕ} {β r_w D_c v_clk : ℝ},
  0 ≤ β →
    0 < r_w →
      0 < D_c →
        ∀ (w₁ w₂ : DPTheory.Paper12.ClockDomain K),
          ‖DPTheory.Paper12.clockLockedGradBaseL2 β r_w D_c v_clk w₁ -
                DPTheory.Paper12.clockLockedGradBaseL2 β r_w D_c v_clk w₂‖ ≤
            β * ‖w₁ - w₂‖
```

### `DPTheory.Paper12.clockWindow_deriv2_zero_outside` (`theorem`, L13001)

```lean
theorem DPTheory.Paper12.clockWindow_deriv2_zero_outside :
∀ {D_c : ℝ},
  0 < D_c →
    ∀ (j : ℕ) (c : ℝ), 0.45 * D_c ≤ |c - ↑j * D_c| → DPTheory.Paper12.clockWindowDeriv2 D_c j c = 0
```

### `DPTheory.Paper12.clockLockedHessZ1L2_opNorm_le` (`theorem`, L13013)

```lean
theorem DPTheory.Paper12.clockLockedHessZ1L2_opNorm_le :
∀ {K : ℕ} {β r_w D_c L sgn : ℝ},
  0 < β →
    0 < r_w →
      0 < D_c →
        0 ≤ L →
          L ≤ β * r_w →
            r_w / D_c ≤ 1 / 100 →
              |sgn| ≤ 1 →
                ∀ (w : DPTheory.Paper12.ClockDomain K),
                  ‖DPTheory.Paper12.clockLockedHessZ1L2 β r_w D_c L sgn w‖ ≤ 3 * β
```

### `DPTheory.Paper12.clockLockedGradZ1L2_lipschitz` (`theorem`, L13157)

```lean
theorem DPTheory.Paper12.clockLockedGradZ1L2_lipschitz :
∀ {K : ℕ} {β r_w D_c v_clk L sgn : ℝ},
  0 < β →
    0 < r_w →
      0 < D_c →
        0 ≤ L →
          L ≤ β * r_w →
            r_w / D_c ≤ 1 / 100 →
              |sgn| ≤ 1 →
                ∀ (w₁ w₂ : DPTheory.Paper12.ClockDomain K),
                  ‖DPTheory.Paper12.clockLockedGradZ1L2 β r_w D_c v_clk L sgn w₁ -
                        DPTheory.Paper12.clockLockedGradZ1L2 β r_w D_c v_clk L sgn w₂‖ ≤
                    3 * β * ‖w₁ - w₂‖
```

### `DPTheory.Paper12.bernVecWeight_nonneg` (`theorem`, L13186)

```lean
theorem DPTheory.Paper12.bernVecWeight_nonneg :
∀ {E : ℕ} {p : ℝ}, 0 ≤ p → p ≤ 1 → ∀ (b : Fin E → Bool), 0 ≤ DPTheory.Paper12.bernVecWeight p b
```

### `DPTheory.Paper12.sum_bernVecWeight` (`theorem`, L13190)

```lean
theorem DPTheory.Paper12.sum_bernVecWeight :
∀ {E : ℕ} (p : ℝ), ∑ b, DPTheory.Paper12.bernVecWeight p b = 1
```

### `DPTheory.Paper12.bernVecMeasure_isProbabilityMeasure` (`theorem`, L13200)

```lean
theorem DPTheory.Paper12.bernVecMeasure_isProbabilityMeasure :
∀ (E : ℕ) {p : ℝ},
  0 ≤ p → p ≤ 1 → MeasureTheory.IsProbabilityMeasure (DPTheory.Paper12.bernVecMeasure E p)
```

### `DPTheory.Paper12.bernVecMeasure_apply` (`theorem`, L13210)

```lean
theorem DPTheory.Paper12.bernVecMeasure_apply :
∀ (E : ℕ) {p : ℝ},
  0 ≤ p →
    p ≤ 1 →
      ∀ (A : Set (Fin E → Bool)) [inst : DecidablePred fun x => x ∈ A],
        ((DPTheory.Paper12.bernVecMeasure E p) A).toReal =
          ∑ b with b ∈ A, DPTheory.Paper12.bernVecWeight p b
```

### `DPTheory.Paper12.rademacher_moments` (`theorem`, L13227)

```lean
theorem DPTheory.Paper12.rademacher_moments :
∀ (E : ℕ),
  ∑ b, DPTheory.Paper12.bernVecWeight (1 / 2) b * DPTheory.Paper12.radSum b ^ 2 = ↑E ∧
    ∑ b, DPTheory.Paper12.bernVecWeight (1 / 2) b * DPTheory.Paper12.radSum b ^ 4 =
      3 * ↑E ^ 2 - 2 * ↑E
```

### `DPTheory.Paper12.rademacher_paley_zygmund` (`theorem`, L13289)

```lean
theorem DPTheory.Paper12.rademacher_paley_zygmund :
∀ {E : ℕ},
  1 ≤ E →
    1 / 24 ≤
      ((DPTheory.Paper12.bernVecMeasure E (1 / 2))
          {b | √↑E / (4 * √3) ≤ DPTheory.Paper12.radSum b}).toReal
```

### `DPTheory.Paper12.bernVecMeasure_paley_zygmund_and_lr` (`theorem`, L13411)

```lean
theorem DPTheory.Paper12.bernVecMeasure_paley_zygmund_and_lr :
∀ {E : ℕ} {Δ₀ : ℝ},
  1 ≤ E →
    0 < Δ₀ →
      Δ₀ < 1 →
        have k₀ := √↑E / (4 * √3);
        have A := {b | k₀ ≤ DPTheory.Paper12.radSum b};
        1 / 24 ≤ ((DPTheory.Paper12.bernVecMeasure E ((1 + Δ₀) / 2)) A).toReal ∧
          Real.exp (2 * Δ₀ * k₀) * ((DPTheory.Paper12.bernVecMeasure E ((1 - Δ₀) / 2)) A).toReal ≤
            ((DPTheory.Paper12.bernVecMeasure E ((1 + Δ₀) / 2)) A).toReal
```

### `DPTheory.Paper12.symmBinaryChannel_degrade` (`theorem`, L13534)

```lean
theorem DPTheory.Paper12.symmBinaryChannel_degrade :
∀ {Δ₀ p : ℝ},
  0 < Δ₀ →
    (1 + Δ₀) / 2 ≤ p →
      p ≤ 1 →
        ∃ q,
          0 ≤ q ∧
            q ≤ 1 / 2 ∧
              (1 - q) * p + q * (1 - p) = (1 + Δ₀) / 2 ∧ (1 - q) * (1 - p) + q * p = (1 - Δ₀) / 2
```

### `DPTheory.Paper12.clockLocked_uniform_delta0_cal` (`theorem`, L13558)

```lean
theorem DPTheory.Paper12.clockLocked_uniform_delta0_cal :
∀ {K : ℕ} {Δ₀ : ℝ},
  1 ≤ K →
    0 < Δ₀ →
      0 < DPTheory.Paper12.clockLockedUniformDelta0 K Δ₀ ∧
        ∀ (E : ℕ),
          1 ≤ E →
            E ≤ K →
              (1 + Real.exp (Δ₀ * √↑E / (4 * √3))) / 2 *
                  DPTheory.Paper12.clockLockedUniformDelta0 K Δ₀ ≤
                1 / 80 * min 1 (Δ₀ * √↑E / (4 * √3))
```

### `DPTheory.Paper12.epsDeltaClose_map` (`theorem`, L13595)

```lean
theorem DPTheory.Paper12.epsDeltaClose_map :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace α] [inst_1 : MeasurableSpace β]
  {P Q : MeasureTheory.Measure α} {ε δ : ℝ},
  DPTheory.EpsDeltaClose P Q ε δ →
    ∀ {Φ : α → β},
      Measurable Φ →
        DPTheory.EpsDeltaClose (MeasureTheory.Measure.map Φ P) (MeasureTheory.Measure.map Φ Q) ε δ
```

### `DPTheory.Paper12.clockLocked_dp_lower_bound` (`theorem`, L13603)

```lean
theorem DPTheory.Paper12.clockLocked_dp_lower_bound :
∀ {β : Type u_1} [inst : MeasurableSpace β] {Q_T P_T Q_hat P_hat : MeasureTheory.Measure β}
  [MeasureTheory.IsProbabilityMeasure Q_T] [MeasureTheory.IsProbabilityMeasure P_T]
  [MeasureTheory.IsProbabilityMeasure Q_hat] [MeasureTheory.IsProbabilityMeasure P_hat] {E : ℕ}
  {Δ₀ δ₀ : ℝ},
  1 ≤ E →
    0 < Δ₀ →
      0 ≤ δ₀ →
        DPTheory.tvProb Q_T Q_hat ≤ δ₀ / 2 →
          DPTheory.tvProb P_T P_hat ≤ δ₀ / 2 →
            ∀ {A : Set β},
              MeasurableSet A →
                1 / 24 ≤ (Q_hat A).toReal →
                  Real.exp (2 * (Δ₀ * √↑E / (4 * √3))) * (P_hat A).toReal ≤ (Q_hat A).toReal →
                    (1 + Real.exp (Δ₀ * √↑E / (4 * √3))) / 2 * δ₀ ≤
                        1 / 80 * min 1 (Δ₀ * √↑E / (4 * √3)) →
                      have ε := Δ₀ * √↑E / (4 * √3);
                      ∀ (ε' δ : ℝ),
                        ε' ≤ ε → δ < 1 / 80 * min 1 ε → ¬DPTheory.EpsDeltaClose Q_T P_T ε' δ
```

### `DPTheory.Paper12.clockLocked_dp_lower_bound_from_bits` (`theorem`, L13696)

```lean
theorem DPTheory.Paper12.clockLocked_dp_lower_bound_from_bits :
∀ {β : Type u_1} [inst : MeasurableSpace β] {K E : ℕ} {Δ₀ : ℝ},
  1 ≤ K →
    1 ≤ E →
      E ≤ K →
        0 < Δ₀ →
          Δ₀ < 1 →
            ∀ {Q_T P_T : MeasureTheory.Measure β} [MeasureTheory.IsProbabilityMeasure Q_T]
              [MeasureTheory.IsProbabilityMeasure P_T] {Φ : β → Fin E → Bool},
              Measurable Φ →
                DPTheory.tvProb (MeasureTheory.Measure.map Φ Q_T)
                      (DPTheory.Paper12.bernVecMeasure E ((1 + Δ₀) / 2)) ≤
                    DPTheory.Paper12.clockLockedUniformDelta0 K Δ₀ / 2 →
                  DPTheory.tvProb (MeasureTheory.Measure.map Φ P_T)
                        (DPTheory.Paper12.bernVecMeasure E ((1 - Δ₀) / 2)) ≤
                      DPTheory.Paper12.clockLockedUniformDelta0 K Δ₀ / 2 →
                    have ε := Δ₀ * √↑E / (4 * √3);
                    ∀ (ε' δ : ℝ),
                      ε' ≤ ε → δ < 1 / 80 * min 1 ε → ¬DPTheory.EpsDeltaClose Q_T P_T ε' δ
```

### `DPTheory.Paper12.epsDeltaClose_bind` (`theorem`, L13736)

```lean
theorem DPTheory.Paper12.epsDeltaClose_bind :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace α] [inst_1 : MeasurableSpace β]
  {P Q : MeasureTheory.Measure α} [MeasureTheory.SFinite P] [MeasureTheory.SFinite Q] {ε δ : ℝ},
  DPTheory.EpsDeltaClose P Q ε δ →
    ∀ {K : α → MeasureTheory.Measure β},
      Measurable K →
        ∀ [∀ (x : α), MeasureTheory.IsProbabilityMeasure (K x)],
          DPTheory.EpsDeltaClose (P.bind K) (Q.bind K) ε δ
```

### `DPTheory.Paper12.tvProb_bind_le` (`theorem`, L13798)

```lean
theorem DPTheory.Paper12.tvProb_bind_le :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace α] [inst_1 : MeasurableSpace β]
  {P Q : MeasureTheory.Measure α} [MeasureTheory.IsProbabilityMeasure P]
  [MeasureTheory.IsProbabilityMeasure Q] {K : α → MeasureTheory.Measure β},
  Measurable K →
    ∀ [∀ (x : α), MeasureTheory.IsProbabilityMeasure (K x)],
      DPTheory.tvProb (P.bind K) (Q.bind K) ≤ DPTheory.tvProb P Q
```

### `DPTheory.Paper12.heteroBernVecWeight_nonneg` (`theorem`, L13811)

```lean
theorem DPTheory.Paper12.heteroBernVecWeight_nonneg :
∀ {E : ℕ} {p : Fin E → ℝ},
  (∀ (j : Fin E), 0 ≤ p j) →
    (∀ (j : Fin E), p j ≤ 1) → ∀ (b : Fin E → Bool), 0 ≤ DPTheory.Paper12.heteroBernVecWeight p b
```

### `DPTheory.Paper12.sum_heteroBernVecWeight` (`theorem`, L13816)

```lean
theorem DPTheory.Paper12.sum_heteroBernVecWeight :
∀ {E : ℕ} (p : Fin E → ℝ), ∑ b, DPTheory.Paper12.heteroBernVecWeight p b = 1
```

### `DPTheory.Paper12.heteroBernVecMeasure_const` (`theorem`, L13827)

```lean
theorem DPTheory.Paper12.heteroBernVecMeasure_const :
∀ (E : ℕ) (p : ℝ),
  (DPTheory.Paper12.heteroBernVecMeasure fun x => p) = DPTheory.Paper12.bernVecMeasure E p
```

### `DPTheory.Paper12.heteroBernVecMeasure_isProbabilityMeasure` (`theorem`, L13830)

```lean
theorem DPTheory.Paper12.heteroBernVecMeasure_isProbabilityMeasure :
∀ {E : ℕ} {p : Fin E → ℝ},
  (∀ (j : Fin E), 0 ≤ p j) →
    (∀ (j : Fin E), p j ≤ 1) →
      MeasureTheory.IsProbabilityMeasure (DPTheory.Paper12.heteroBernVecMeasure p)
```

### `DPTheory.Paper12.bscProdKernel_isProbabilityMeasure` (`theorem`, L13853)

```lean
theorem DPTheory.Paper12.bscProdKernel_isProbabilityMeasure :
∀ {E : ℕ} {q : Fin E → ℝ},
  (∀ (j : Fin E), 0 ≤ q j) →
    (∀ (j : Fin E), q j ≤ 1) →
      ∀ (b : Fin E → Bool), MeasureTheory.IsProbabilityMeasure (DPTheory.Paper12.bscProdKernel q b)
```

### `DPTheory.Paper12.heteroBernVecMeasure_bind_bscProdKernel_eq` (`theorem`, L13870)

```lean
theorem DPTheory.Paper12.heteroBernVecMeasure_bind_bscProdKernel_eq :
∀ {E : ℕ} {p q r : Fin E → ℝ},
  (∀ (j : Fin E), 0 ≤ p j) →
    (∀ (j : Fin E), p j ≤ 1) →
      (∀ (j : Fin E), 0 ≤ q j) →
        (∀ (j : Fin E), q j ≤ 1) →
          (∀ (j : Fin E), (1 - q j) * p j + q j * (1 - p j) = r j) →
            (DPTheory.Paper12.heteroBernVecMeasure p).bind (DPTheory.Paper12.bscProdKernel q) =
              DPTheory.Paper12.heteroBernVecMeasure r
```

### `DPTheory.Paper12.exists_bscProdKernel_degrade` (`theorem`, L13931)

```lean
theorem DPTheory.Paper12.exists_bscProdKernel_degrade :
∀ {E : ℕ} {Δ₀ : ℝ} {p : Fin E → ℝ},
  0 < Δ₀ →
    (∀ (j : Fin E), (1 + Δ₀) / 2 ≤ p j) →
      (∀ (j : Fin E), p j ≤ 1) →
        ∃ q,
          (∀ (j : Fin E), 0 ≤ q j ∧ q j ≤ 1 / 2) ∧
            (DPTheory.Paper12.heteroBernVecMeasure p).bind (DPTheory.Paper12.bscProdKernel q) =
                DPTheory.Paper12.bernVecMeasure E ((1 + Δ₀) / 2) ∧
              (DPTheory.Paper12.heteroBernVecMeasure fun j => 1 - p j).bind
                  (DPTheory.Paper12.bscProdKernel q) =
                DPTheory.Paper12.bernVecMeasure E ((1 - Δ₀) / 2)
```

### `DPTheory.Paper12.clockLocked_delta0_from_doubleWell` (`theorem`, L13956)

```lean
theorem DPTheory.Paper12.clockLocked_delta0_from_doubleWell :
∀ {β r_w L σ : ℝ} {n T : ℕ},
  0 < β →
    0 < r_w →
      0 < L →
        0 < σ →
          1 ≤ T →
            (↑T - 1) * Real.exp (-(β * r_w ^ 2) / (2 * Real.pi * (1 / (2 * β)) * σ ^ 2)) ≤
                1 / 2 * DPTheory.Paper12.erfReal (0.65 * L / (√2 * σ)) →
              have Δ₀ := 1 / 2 * DPTheory.Paper12.erfReal (0.65 * L / (√2 * σ));
              have p :=
                ((DPTheory.Paper12.dwCyclicChain β r_w (1 / (2 * β)) L σ n 1 T) (Set.Ioi 0)).toReal;
              (0 < Δ₀ ∧ Δ₀ < 1) ∧
                ((DPTheory.Paper12.dwCyclicChain β r_w (1 / (2 * β)) L σ n (-1) T)
                        (Set.Ioi 0)).toReal =
                    1 - p ∧
                  (1 + Δ₀) / 2 ≤ p ∧ p ≤ 1
```

### `DPTheory.Paper12.clockLocked_dp_lower_bound_from_hetero_bits` (`theorem`, L14004)

```lean
theorem DPTheory.Paper12.clockLocked_dp_lower_bound_from_hetero_bits :
∀ {β : Type u_1} [inst : MeasurableSpace β] {K E : ℕ} {Δ₀ : ℝ} {p : Fin E → ℝ},
  1 ≤ K →
    1 ≤ E →
      E ≤ K →
        0 < Δ₀ →
          Δ₀ < 1 →
            (∀ (j : Fin E), (1 + Δ₀) / 2 ≤ p j) →
              (∀ (j : Fin E), p j ≤ 1) →
                ∀ {Q_T P_T : MeasureTheory.Measure β} [MeasureTheory.IsProbabilityMeasure Q_T]
                  [MeasureTheory.IsProbabilityMeasure P_T] {Φ : β → Fin E → Bool},
                  Measurable Φ →
                    DPTheory.tvProb (MeasureTheory.Measure.map Φ Q_T)
                          (DPTheory.Paper12.heteroBernVecMeasure p) ≤
                        DPTheory.Paper12.clockLockedUniformDelta0 K Δ₀ / 2 →
                      DPTheory.tvProb (MeasureTheory.Measure.map Φ P_T)
                            (DPTheory.Paper12.heteroBernVecMeasure fun j => 1 - p j) ≤
                          DPTheory.Paper12.clockLockedUniformDelta0 K Δ₀ / 2 →
                        have ε := Δ₀ * √↑E / (4 * √3);
                        ∀ (ε' δ : ℝ),
                          ε' ≤ ε → δ < 1 / 80 * min 1 ε → ¬DPTheory.EpsDeltaClose Q_T P_T ε' δ
```

### `DPTheory.Paper12.clockLocked_dp_lower_bound_from_doubleWell_bits` (`theorem`, L14055)

```lean
theorem DPTheory.Paper12.clockLocked_dp_lower_bound_from_doubleWell_bits :
∀ {α : Type u_1} [inst : MeasurableSpace α] {K E n : ℕ} {β r_w L σ : ℝ} {T_rem : Fin E → ℕ},
  1 ≤ K →
    1 ≤ E →
      E ≤ K →
        0 < β →
          0 < r_w →
            0 < L →
              0 < σ →
                (∀ (j : Fin E), 1 ≤ T_rem j) →
                  (∀ (j : Fin E),
                      (↑(T_rem j) - 1) *
                          Real.exp (-(β * r_w ^ 2) / (2 * Real.pi * (1 / (2 * β)) * σ ^ 2)) ≤
                        1 / 2 * DPTheory.Paper12.erfReal (0.65 * L / (√2 * σ))) →
                    ∀ {Q_T P_T : MeasureTheory.Measure α} [MeasureTheory.IsProbabilityMeasure Q_T]
                      [MeasureTheory.IsProbabilityMeasure P_T] {Φ : α → Fin E → Bool},
                      Measurable Φ →
                        DPTheory.tvProb (MeasureTheory.Measure.map Φ Q_T)
                              (DPTheory.Paper12.heteroBernVecMeasure fun j =>
                                ((DPTheory.Paper12.dwCyclicChain β r_w (1 / (2 * β)) L σ n 1
                                      (T_rem j))
                                    (Set.Ioi 0)).toReal) ≤
                            DPTheory.Paper12.clockLockedUniformDelta0 K
                                (1 / 2 * DPTheory.Paper12.erfReal (0.65 * L / (√2 * σ))) /
                              2 →
                          DPTheory.tvProb (MeasureTheory.Measure.map Φ P_T)
                                (DPTheory.Paper12.heteroBernVecMeasure fun j =>
                                  ((DPTheory.Paper12.dwCyclicChain β r_w (1 / (2 * β)) L σ n (-1)
                                        (T_rem j))
                                      (Set.Ioi 0)).toReal) ≤
                              DPTheory.Paper12.clockLockedUniformDelta0 K
                                  (1 / 2 * DPTheory.Paper12.erfReal (0.65 * L / (√2 * σ))) /
                                2 →
                            have Δ₀ := 1 / 2 * DPTheory.Paper12.erfReal (0.65 * L / (√2 * σ));
                            have ε := Δ₀ * √↑E / (4 * √3);
                            ∀ (ε' δ : ℝ),
                              ε' ≤ ε → δ < 1 / 80 * min 1 ε → ¬DPTheory.EpsDeltaClose Q_T P_T ε' δ
```

### `DPTheory.Paper12.clockLocked_dp_lower_bound_from_auxDoubleWell_bits` (`theorem`, L14112)

```lean
theorem DPTheory.Paper12.clockLocked_dp_lower_bound_from_auxDoubleWell_bits :
∀ {α : Type u_1} [inst : MeasurableSpace α] {K E : ℕ} {β r_w L σ : ℝ} {T_rem : Fin E → ℕ},
  1 ≤ K →
    1 ≤ E →
      E ≤ K →
        0 < β →
          0 < r_w →
            0 < L →
              0 < σ →
                (∀ (j : Fin E), 1 ≤ T_rem j) →
                  (∀ (j : Fin E),
                      (↑(T_rem j) - 1) *
                          Real.exp (-(β * r_w ^ 2) / (2 * Real.pi * (1 / (2 * β)) * σ ^ 2)) ≤
                        1 / 2 * DPTheory.Paper12.erfReal (0.65 * L / (√2 * σ))) →
                    ∀ {Q_T P_T : MeasureTheory.Measure α} [MeasureTheory.IsProbabilityMeasure Q_T]
                      [MeasureTheory.IsProbabilityMeasure P_T] {Φ : α → Fin E → Bool},
                      Measurable Φ →
                        DPTheory.tvProb (MeasureTheory.Measure.map Φ Q_T)
                              (DPTheory.Paper12.heteroBernVecMeasure fun j =>
                                ((DPTheory.Paper12.dwAuxChain β r_w (1 / (2 * β)) L σ (T_rem j))
                                    (Set.Ioi 0)).toReal) ≤
                            DPTheory.Paper12.clockLockedUniformDelta0 K
                                (1 / 2 * DPTheory.Paper12.erfReal (0.65 * L / (√2 * σ))) /
                              2 →
                          DPTheory.tvProb (MeasureTheory.Measure.map Φ P_T)
                                (DPTheory.Paper12.heteroBernVecMeasure fun j =>
                                  ((MeasureTheory.Measure.map Neg.neg
                                        (DPTheory.Paper12.dwAuxChain β r_w (1 / (2 * β)) L σ
                                          (T_rem j)))
                                      (Set.Ioi 0)).toReal) ≤
                              DPTheory.Paper12.clockLockedUniformDelta0 K
                                  (1 / 2 * DPTheory.Paper12.erfReal (0.65 * L / (√2 * σ))) /
                                2 →
                            have Δ₀ := 1 / 2 * DPTheory.Paper12.erfReal (0.65 * L / (√2 * σ));
                            have ε := Δ₀ * √↑E / (4 * √3);
                            ∀ (ε' δ : ℝ),
                              ε' ≤ ε → δ < 1 / 80 * min 1 ε → ¬DPTheory.EpsDeltaClose Q_T P_T ε' δ
```

### `DPTheory.Paper12.pl_1d_growth_ineq` (`theorem`, L14164)

```lean
theorem DPTheory.Paper12.pl_1d_growth_ineq :
∀ {F F' : ℝ → ℝ} {μ : ℝ},
  0 < μ →
    F 0 = 0 →
      ContinuousOn F (Set.Ici 0) →
        (∀ t > 0, 0 < F t) →
          (∀ t > 0, HasDerivAt F (F' t) t) →
            (∀ t > 0, 0 < F' t) →
              (∀ t > 0, μ * F t ≤ 1 / 2 * F' t ^ 2) →
                (∀ (x u : ℝ), 0 ≤ x → x ≤ u → √(μ / 2) * (u - x) ≤ √(F u) - √(F x)) ∧
                  (∀ (x u : ℝ),
                      0 ≤ x → x ≤ u → √(2 * μ * F x) * (u - x) + μ / 2 * (u - x) ^ 2 ≤ F u - F x) ∧
                    ∀ (u : ℝ), 0 ≤ u → μ / 2 * u ^ 2 ≤ F u
```

### `DPTheory.Paper12.mul_exp_neg_le_exp_neg_one` (`theorem`, L14326)

```lean
theorem DPTheory.Paper12.mul_exp_neg_le_exp_neg_one :
∀ {u : ℝ}, u * Real.exp (-u) ≤ Real.exp (-1)
```

### `DPTheory.Paper12.mul_exp_neg_half_le` (`theorem`, L14333)

```lean
theorem DPTheory.Paper12.mul_exp_neg_half_le :
∀ {v : ℝ}, v * Real.exp (-v / 2) ≤ 2 / Real.exp 1
```

### `DPTheory.Paper12.abs_div_cosh_sq_le_half` (`theorem`, L14343)

```lean
theorem DPTheory.Paper12.abs_div_cosh_sq_le_half :
∀ (u : ℝ), |u| / Real.cosh u ^ 2 ≤ 1 / 2
```

### `DPTheory.Paper12.entropicNeckF0_unique_min` (`theorem`, L14386)

```lean
theorem DPTheory.Paper12.entropicNeckF0_unique_min :
∀ {m : ℕ} {s : ℝ},
  0 < s →
    DPTheory.Paper12.entropicNeckF0 s 0 0 = 0 ∧
      ∀ (x : ℝ) (y : EuclideanSpace ℝ (Fin m)),
        x ≠ 0 ∨ y ≠ 0 → 0 < DPTheory.Paper12.entropicNeckF0 s x y
```

### `DPTheory.Paper12.entropicNeck_hasDerivAt_x` (`theorem`, L14404)

```lean
theorem DPTheory.Paper12.entropicNeck_hasDerivAt_x :
∀ {m : ℕ} {s sgn : ℝ},
  0 < s →
    ∀ (x : ℝ) (y : EuclideanSpace ℝ (Fin m)),
      HasDerivAt (fun t => DPTheory.Paper12.entropicNeckF0 s t y)
          (DPTheory.Paper12.entropicNeckF0GradX s x y) x ∧
        HasDerivAt (fun t => DPTheory.Paper12.entropicNeckF1 s sgn t y)
          (DPTheory.Paper12.entropicNeckF1GradX s sgn x y) x
```

### `DPTheory.Paper12.entropicNeck_F0_PL_exact` (`theorem`, L14488)

```lean
theorem DPTheory.Paper12.entropicNeck_F0_PL_exact :
∀ {m : ℕ} {s : ℝ},
  0 < s →
    (∀ (x : ℝ) (y : EuclideanSpace ℝ (Fin m)),
        1 / 1000 * DPTheory.Paper12.entropicNeckF0 s x y ≤
          1 / 2 *
            (DPTheory.Paper12.entropicNeckF0GradX s x y ^ 2 +
              ‖DPTheory.Paper12.entropicNeckF0GradY s x y‖ ^ 2)) ∧
      ∀ (x : ℝ),
        1 / 1000 * DPTheory.Paper12.entropicNeckF0 s x 0 =
          1 / 2 *
            (DPTheory.Paper12.entropicNeckF0GradX s x 0 ^ 2 +
              ‖DPTheory.Paper12.entropicNeckF0GradY s x 0‖ ^ 2)
```

### `DPTheory.Paper12.entropicNeck_perturbed_PL` (`theorem`, L14560)

```lean
theorem DPTheory.Paper12.entropicNeck_perturbed_PL :
∀ {m n : ℕ} {s sgn : ℝ},
  0 < s →
    1 ≤ n →
      |sgn| ≤ 1 →
        ∀ (x : ℝ) (y : EuclideanSpace ℝ (Fin m)),
          have FD :=
            DPTheory.Paper12.entropicNeckF0 s x y +
              1 / ↑n * DPTheory.Paper12.entropicNeckF1 s sgn x y;
          have gX :=
            DPTheory.Paper12.entropicNeckF0GradX s x y +
              1 / ↑n * DPTheory.Paper12.entropicNeckF1GradX s sgn x y;
          have gY :=
            DPTheory.Paper12.entropicNeckF0GradY s x y +
              (1 / ↑n) • DPTheory.Paper12.entropicNeckF1GradY s sgn x y;
          1 / 1000 * FD ≤ 1 / 2 * (gX ^ 2 + ‖gY‖ ^ 2)
```

### `DPTheory.Paper12.entropicNeck_smooth_and_dissipative` (`theorem`, L14686)

```lean
theorem DPTheory.Paper12.entropicNeck_smooth_and_dissipative :
∀ {v w : ℝ},
  0 ≤ v →
    0 ≤ w →
      have a := 1 / 1000 + 3 / 32 * (v - 1) * Real.exp (-v / 2) * (w / (1 + w));
      have b := 1 + 3 * Real.exp (-v / 2) * ((1 - 3 * w) / (1 + w) ^ 3);
      have cSq := 9 / 16 * v * Real.exp (-v) * (w / (1 + w) ^ 4);
      (-93e-3 ≤ a ∧ a ≤ 43e-3) ∧
        (1 / 4 ≤ b ∧ b ≤ 4) ∧
          cSq ≤ (4 - a) * (4 - b) ∧
            1 / 1000 ≤ 1 + 3 / 2 * Real.exp (-v / 2) * ((2 - v * (1 + w)) / (1 + w) ^ 2)
```

### `DPTheory.Paper12.entropicNeck_f1_lipschitz` (`theorem`, L14849)

```lean
theorem DPTheory.Paper12.entropicNeck_f1_lipschitz :
∀ {m : ℕ} {s sgn : ℝ},
  0 < s →
    sgn = 1 ∨ sgn = -1 →
      ∀ (x : ℝ) (y : EuclideanSpace ℝ (Fin m)),
        DPTheory.Paper12.entropicNeckF1GradX s sgn x y ^ 2 +
            ‖DPTheory.Paper12.entropicNeckF1GradY s sgn x y‖ ^ 2 ≤
          (3 * √3 / 128 * s) ^ 2
```

### `DPTheory.Paper12.entropicDomain_inner` (`theorem`, L14976)

```lean
theorem DPTheory.Paper12.entropicDomain_inner :
∀ {m : ℕ} (u v : DPTheory.Paper12.EntropicDomain m),
  inner ℝ u v = u.ofLp.1 * v.ofLp.1 + inner ℝ u.ofLp.2 v.ofLp.2
```

### `DPTheory.Paper12.entropicDomain_norm_sq` (`theorem`, L14983)

```lean
theorem DPTheory.Paper12.entropicDomain_norm_sq :
∀ {m : ℕ} (u : DPTheory.Paper12.EntropicDomain m), ‖u‖ ^ 2 = u.ofLp.1 ^ 2 + ‖u.ofLp.2‖ ^ 2
```

### `DPTheory.Paper12.projX_apply` (`theorem`, L15006)

```lean
theorem DPTheory.Paper12.projX_apply :
∀ {m : ℕ} (v : DPTheory.Paper12.EntropicDomain m), (DPTheory.Paper12.projX m) v = v.ofLp.1
```

### `DPTheory.Paper12.projY_apply` (`theorem`, L15007)

```lean
theorem DPTheory.Paper12.projY_apply :
∀ {m : ℕ} (v : DPTheory.Paper12.EntropicDomain m), (DPTheory.Paper12.projY m) v = v.ofLp.2
```

### `DPTheory.Paper12.injX_apply` (`theorem`, L15008)

```lean
theorem DPTheory.Paper12.injX_apply :
∀ {m : ℕ} (t : ℝ), (DPTheory.Paper12.injX m) t = WithLp.toLp 2 (t, 0)
```

### `DPTheory.Paper12.injY_apply` (`theorem`, L15009)

```lean
theorem DPTheory.Paper12.injY_apply :
∀ {m : ℕ} (y : EuclideanSpace ℝ (Fin m)), (DPTheory.Paper12.injY m) y = WithLp.toLp 2 (0, y)
```

### `DPTheory.Paper12.hasFDerivAt_projX` (`theorem`, L15011)

```lean
theorem DPTheory.Paper12.hasFDerivAt_projX :
∀ {m : ℕ} (p : DPTheory.Paper12.EntropicDomain m),
  HasFDerivAt (fun q => q.ofLp.1) (DPTheory.Paper12.projX m) p
```

### `DPTheory.Paper12.hasFDerivAt_projY` (`theorem`, L15015)

```lean
theorem DPTheory.Paper12.hasFDerivAt_projY :
∀ {m : ℕ} (p : DPTheory.Paper12.EntropicDomain m),
  HasFDerivAt (fun q => q.ofLp.2) (DPTheory.Paper12.projY m) p
```

### `DPTheory.Paper12.hasFDerivAt_norm_sq_projY` (`theorem`, L15019)

```lean
theorem DPTheory.Paper12.hasFDerivAt_norm_sq_projY :
∀ {m : ℕ} (p : DPTheory.Paper12.EntropicDomain m),
  HasFDerivAt (fun q => ‖q.ofLp.2‖ ^ 2) (2 • (innerSL ℝ) p.ofLp.2 ∘SL DPTheory.Paper12.projY m) p
```

### `DPTheory.Paper12.hasFDerivAt_entropicPsi` (`theorem`, L15026)

```lean
theorem DPTheory.Paper12.hasFDerivAt_entropicPsi :
∀ {m : ℕ} {ρ : ℝ},
  0 < ρ →
    ∀ (p : DPTheory.Paper12.EntropicDomain m),
      HasFDerivAt (fun q => DPTheory.Paper12.entropicNeckPsi ρ (‖q.ofLp.2‖ ^ 2))
        ((2 * ρ ^ 4 / (ρ ^ 2 + ‖p.ofLp.2‖ ^ 2) ^ 2) •
          (innerSL ℝ) p.ofLp.2 ∘SL DPTheory.Paper12.projY m)
        p
```

### `DPTheory.Paper12.hasFDerivAt_entropicF0` (`theorem`, L15046)

```lean
theorem DPTheory.Paper12.hasFDerivAt_entropicF0 :
∀ {m : ℕ} {s : ℝ},
  0 < s →
    ∀ (p : DPTheory.Paper12.EntropicDomain m),
      HasFDerivAt (DPTheory.Paper12.entropicF0L2 s)
        ((innerSL ℝ) (DPTheory.Paper12.entropicF0GradL2 s p)) p
```

### `DPTheory.Paper12.hasFDerivAt_entropicF1` (`theorem`, L15095)

```lean
theorem DPTheory.Paper12.hasFDerivAt_entropicF1 :
∀ {m : ℕ} {s : ℝ},
  0 < s →
    ∀ (sgn : ℝ) (p : DPTheory.Paper12.EntropicDomain m),
      HasFDerivAt (DPTheory.Paper12.entropicF1L2 s sgn)
        ((innerSL ℝ) (DPTheory.Paper12.entropicF1GradL2 s sgn p)) p
```

### `DPTheory.Paper12.norm_fderiv_entropicF0` (`theorem`, L15155)

```lean
theorem DPTheory.Paper12.norm_fderiv_entropicF0 :
∀ {m : ℕ} {s : ℝ},
  0 < s →
    ∀ (p : DPTheory.Paper12.EntropicDomain m),
      ‖fderiv ℝ (DPTheory.Paper12.entropicF0L2 s) p‖ = ‖DPTheory.Paper12.entropicF0GradL2 s p‖
```

### `DPTheory.Paper12.norm_fderiv_entropicF1` (`theorem`, L15159)

```lean
theorem DPTheory.Paper12.norm_fderiv_entropicF1 :
∀ {m : ℕ} {s : ℝ},
  0 < s →
    ∀ (sgn : ℝ) (p : DPTheory.Paper12.EntropicDomain m),
      ‖fderiv ℝ (DPTheory.Paper12.entropicF1L2 s sgn) p‖ =
        ‖DPTheory.Paper12.entropicF1GradL2 s sgn p‖
```

### `DPTheory.Paper12.entropicNeck_F0_fderiv_PL` (`theorem`, L15163)

```lean
theorem DPTheory.Paper12.entropicNeck_F0_fderiv_PL :
∀ {m : ℕ} {s : ℝ},
  0 < s →
    (∀ (p : DPTheory.Paper12.EntropicDomain m),
        1 / 1000 * DPTheory.Paper12.entropicF0L2 s p ≤
          1 / 2 * ‖fderiv ℝ (DPTheory.Paper12.entropicF0L2 s) p‖ ^ 2) ∧
      ∀ (x : ℝ),
        have p := WithLp.toLp 2 (x, 0);
        1 / 1000 * DPTheory.Paper12.entropicF0L2 s p =
          1 / 2 * ‖fderiv ℝ (DPTheory.Paper12.entropicF0L2 s) p‖ ^ 2
```

### `DPTheory.Paper12.entropicNeck_perturbed_fderiv_PL` (`theorem`, L15179)

```lean
theorem DPTheory.Paper12.entropicNeck_perturbed_fderiv_PL :
∀ {m n : ℕ} {s sgn : ℝ},
  0 < s →
    1 ≤ n →
      |sgn| ≤ 1 →
        ∀ (p : DPTheory.Paper12.EntropicDomain m),
          have FD := fun q =>
            DPTheory.Paper12.entropicF0L2 s q + 1 / ↑n * DPTheory.Paper12.entropicF1L2 s sgn q;
          1 / 1000 * FD p ≤ 1 / 2 * ‖fderiv ℝ FD p‖ ^ 2
```

### `DPTheory.Paper12.entropicNeck_f1_lipschitz_global` (`theorem`, L15199)

```lean
theorem DPTheory.Paper12.entropicNeck_f1_lipschitz_global :
∀ {m : ℕ} {s sgn : ℝ},
  0 < s →
    sgn = 1 ∨ sgn = -1 →
      ∀ (p q : DPTheory.Paper12.EntropicDomain m),
        |DPTheory.Paper12.entropicF1L2 s sgn p - DPTheory.Paper12.entropicF1L2 s sgn q| ≤
          3 * √3 / 128 * s * ‖p - q‖
```

### `DPTheory.Paper12.entropicNeck_f1_lipschitz_sharp` (`theorem`, L15218)

```lean
theorem DPTheory.Paper12.entropicNeck_f1_lipschitz_sharp :
∀ {m : ℕ},
  1 ≤ m →
    ∀ {s sgn : ℝ},
      0 < s →
        sgn = 1 ∨ sgn = -1 →
          ∀ {ε : ℝ},
            0 < ε → ∃ p, 3 * √3 / 128 * s - ε < ‖fderiv ℝ (DPTheory.Paper12.entropicF1L2 s sgn) p‖
```

### `DPTheory.Paper12.symm_opNorm_le_of_quadratic` (`theorem`, L15296)

```lean
theorem DPTheory.Paper12.symm_opNorm_le_of_quadratic :
∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] (H : E →L[ℝ] E),
  (∀ (u v : E), inner ℝ (H u) v = inner ℝ u (H v)) →
    ∀ {M : ℝ}, 0 ≤ M → (∀ (u : E), |inner ℝ (H u) u| ≤ M * ‖u‖ ^ 2) → ‖H‖ ≤ M
```

### `DPTheory.Paper12.entropicNeck_F0_inner_dissipative` (`theorem`, L15337)

```lean
theorem DPTheory.Paper12.entropicNeck_F0_inner_dissipative :
∀ {m : ℕ} {s : ℝ},
  0 < s →
    ∀ (p : DPTheory.Paper12.EntropicDomain m),
      1 / 1000 * ‖p‖ ^ 2 ≤ inner ℝ (DPTheory.Paper12.entropicF0GradL2 s p) p
```

### `DPTheory.Paper12.entropicNeck_F0_hessian_opNorm` (`theorem`, L15441)

```lean
theorem DPTheory.Paper12.entropicNeck_F0_hessian_opNorm :
∀ {m : ℕ} {s : ℝ},
  0 < s →
    ∀ (p : DPTheory.Paper12.EntropicDomain m),
      HasFDerivAt (DPTheory.Paper12.entropicF0GradL2 s) (DPTheory.Paper12.entropicF0Hess s p) p ∧
        (∀ (u v : DPTheory.Paper12.EntropicDomain m),
            inner ℝ ((DPTheory.Paper12.entropicF0Hess s p) u) v =
              inner ℝ u ((DPTheory.Paper12.entropicF0Hess s p) v)) ∧
          (∀ (u : DPTheory.Paper12.EntropicDomain m),
              |inner ℝ ((DPTheory.Paper12.entropicF0Hess s p) u) u| ≤ 4 * ‖u‖ ^ 2) ∧
            ‖fderiv ℝ (DPTheory.Paper12.entropicF0GradL2 s) p‖ ≤ 4
```

### `DPTheory.Paper12.entropicNeck_perturbed_smoothness` (`theorem`, L15729)

```lean
theorem DPTheory.Paper12.entropicNeck_perturbed_smoothness :
∀ {m n : ℕ} {s sgn : ℝ},
  0 < s →
    1 ≤ n →
      |sgn| ≤ 1 →
        ∀ (p : DPTheory.Paper12.EntropicDomain m),
          HasFDerivAt (DPTheory.Paper12.entropicF1GradL2 s sgn)
              (DPTheory.Paper12.entropicF1Hess s sgn p) p ∧
            ‖fderiv ℝ (DPTheory.Paper12.entropicF1GradL2 s sgn) p‖ ≤ 1 ∧
              ‖fderiv ℝ
                    (fun q =>
                      DPTheory.Paper12.entropicF0GradL2 s q +
                        (1 / ↑n) • DPTheory.Paper12.entropicF1GradL2 s sgn q)
                    p‖ ≤
                4 + 1 / ↑n
```

### `DPTheory.Paper12.entropicNeck_neck_energy_bounds` (`theorem`, L16025)

```lean
theorem DPTheory.Paper12.entropicNeck_neck_energy_bounds :
∀ {s x ySq : ℝ} {d : ℕ},
  0 < s →
    2 ≤ d →
      |x| ≤ 0.3 * s →
        0 ≤ ySq →
          have ρ := s / 4;
          have T := ρ ^ 2 / (10 * (↑d - 1));
          2.867 < 3 * DPTheory.Paper12.entropicNeckH s x ∧
            0.654 < Real.log 3.704 / 2 ∧
              (ySq ≤ 6e-2 * ρ ^ 2 →
                  3.704 * ySq ≤
                    ySq +
                      3 * DPTheory.Paper12.entropicNeckH s x *
                        DPTheory.Paper12.entropicNeckPsi ρ ySq) ∧
                (6e-2 * ρ ^ 2 < ySq →
                  0.811 * (↑d - 1) <
                    3 * DPTheory.Paper12.entropicNeckH s x *
                        DPTheory.Paper12.entropicNeckPsi ρ ySq /
                      (2 * T))
```

### `DPTheory.Paper12.entropicNeck_basin_exponent_bound` (`theorem`, L16120)

```lean
theorem DPTheory.Paper12.entropicNeck_basin_exponent_bound :
∀ {z δ : ℝ},
  3.24 ≤ z →
    z ≤ 4.0 →
      0 ≤ δ →
        δ ≤ 134e-4 →
          8e-2 * z + 1 / 2 * Real.log (1 + 3 * Real.exp (-z / 2)) < 0.493 ∧
            8e-2 * z + 1 / 2 * Real.log (1 + 3 * Real.exp (-z / 2) + δ) < 0.497
```

### `DPTheory.Paper12.entropicNeck_poincare_lsi_lower_bound` (`theorem`, L16281)

```lean
theorem DPTheory.Paper12.entropicNeck_poincare_lsi_lower_bound :
∀ {d : ℕ} {s pNeck C_P C_LSI : ℝ},
  13 ≤ d →
    0 < s →
      pNeck ≤ 3 * Real.exp (-0.161 * (↑d - 1)) →
        0 ≤ C_P →
          C_P ≤ C_LSI →
            1 - pNeck ≤ C_P * (1 / (9e-2 * s ^ 2) * pNeck) →
              pNeck < 1 / 2 ∧
                15e-3 * s ^ 2 * Real.exp (0.161 * (↑d - 1)) ≤ C_P ∧
                  15e-3 * s ^ 2 * Real.exp (0.161 * (↑d - 1)) ≤ C_LSI
```

### `DPTheory.Paper12.entropicNeck_tilt_energy_lower_bound` (`theorem`, L16347)

```lean
theorem DPTheory.Paper12.entropicNeck_tilt_energy_lower_bound :
∀ {d n : ℕ} {s x ySq : ℝ},
  2 ≤ d →
    1 ≤ n →
      0 < s →
        0.3 * s < x →
          (s / 4) ^ 2 / 82.5 ≤ ySq →
            have ρ := s / 4;
            have T := ρ ^ 2 / (10 * (↑d - 1));
            87e-4 * (↑d - 1) / ↑n ≤
              1 / 4 / (↑n * T) * Real.tanh (x / s) * DPTheory.Paper12.entropicNeckPsi ρ ySq
```

### `DPTheory.Paper12.entropicNeck_stationary_D2_separation` (`theorem`, L16422)

```lean
theorem DPTheory.Paper12.entropicNeck_stationary_D2_separation :
∀ {β : Type u_1} [inst : MeasurableSpace β] {πD πD' : MeasureTheory.Measure β}
  [MeasureTheory.IsProbabilityMeasure πD] [MeasureTheory.IsProbabilityMeasure πD'] {S : Set β},
  MeasurableSet S →
    ∀ {d n : ℕ} {p : ℝ},
      2 ≤ d →
        1 ≤ n →
          1 / 2 < p →
            p < 1 →
              πD S = ENNReal.ofReal p →
                πD' S = ENNReal.ofReal (1 - p) →
                  (1 - p) / p ≤ 1 / 2 + 1 / 2 * Real.exp (-87e-4 * (↑d - 1) / ↑n) →
                    1 / 4 * (1 - Real.exp (-87e-4 * (↑d - 1) / ↑n)) ≤ 2 * p - 1 ∧
                      ENNReal.ofReal
                            (Real.log (1 + 1 / 4 * (1 - Real.exp (-87e-4 * (↑d - 1) / ↑n)) ^ 2)) ≤
                          DPTheory.renyiDiv 2 πD πD' ∧
                        (87e-4 * (↑d - 1) ≤ ↑n →
                          ENNReal.ofReal (2 / 1000000 * ((↑d - 1) / ↑n) ^ 2) ≤
                            DPTheory.renyiDiv 2 πD πD')
```

### `DPTheory.Paper12.entropicNeck_beats_strongly_convex_probRDP` (`theorem`, L16536)

```lean
theorem DPTheory.Paper12.entropicNeck_beats_strongly_convex_probRDP :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {Adj : α → α → Prop}
  {M : α → MeasureTheory.Measure β} {x y : α},
  Adj x y →
    ∀ [MeasureTheory.IsProbabilityMeasure (M x)] [MeasureTheory.IsProbabilityMeasure (M y)]
      {S : Set β},
      MeasurableSet S →
        ∀ {d n : ℕ} {s p : ℝ},
          0 < s →
            300000000 ≤ d →
              1 ≤ n →
                87e-4 * (↑d - 1) ≤ ↑n →
                  1 / 2 < p →
                    p < 1 →
                      (M x) S = ENNReal.ofReal p →
                        (M y) S = ENNReal.ofReal (1 - p) →
                          (1 - p) / p ≤ 1 / 2 + 1 / 2 * Real.exp (-87e-4 * (↑d - 1) / ↑n) →
                            have L₁ := 3 * √3 / 128 * s;
                            have μ_PL := 1 / 1000;
                            have T := (s / 4) ^ 2 / (10 * (↑d - 1));
                            have scBench := 2 * L₁ ^ 2 / (μ_PL * ↑n ^ 2 * T);
                            scBench = 67500 / 128 * (↑d - 1) / ↑n ^ 2 ∧
                              ENNReal.ofReal scBench < DPTheory.renyiDiv 2 (M x) (M y) ∧
                                ¬DPTheory.ProbRDP M Adj 2 scBench
```

### `DPTheory.Paper12.integral_exp_neg_mul_norm_sq` (`theorem`, L16598)

```lean
theorem DPTheory.Paper12.integral_exp_neg_mul_norm_sq :
∀ {m : ℕ} {a : ℝ}, ∫ (y : EuclideanSpace ℝ (Fin m)), Real.exp (-a * ‖y‖ ^ 2) = √(Real.pi / a) ^ m
```

### `DPTheory.Paper12.lintegral_exp_neg_mul_norm_sq` (`theorem`, L16624)

```lean
theorem DPTheory.Paper12.lintegral_exp_neg_mul_norm_sq :
∀ {m : ℕ} {a : ℝ},
  0 < a →
    ∫⁻ (y : EuclideanSpace ℝ (Fin m)), ENNReal.ofReal (Real.exp (-a * ‖y‖ ^ 2)) =
      ENNReal.ofReal (√(Real.pi / a) ^ m)
```

### `DPTheory.Paper12.chiSq_lower_tail_lintegral_le` (`theorem`, L16646)

```lean
theorem DPTheory.Paper12.chiSq_lower_tail_lintegral_le :
∀ {m : ℕ},
  1 ≤ m →
    ∀ {b : ℝ},
      0 < b →
        ∫⁻ (y : EuclideanSpace ℝ (Fin m)) in {y | ‖y‖ ^ 2 < ↑m / (4 * b)},
            ENNReal.ofReal (Real.exp (-b * ‖y‖ ^ 2)) ≤
          ENNReal.ofReal (8 / ↑m) * ENNReal.ofReal (√(Real.pi / b) ^ m)
```

### `DPTheory.Paper12.mlr_lower_tail_le` (`theorem`, L16976)

```lean
theorem DPTheory.Paper12.mlr_lower_tail_le :
∀ {α : Type u_1} [inst : MeasurableSpace α] {μ : MeasureTheory.Measure α} {B : Set α},
  MeasurableSet B →
    ∀ {f w : α → ENNReal} {c q : ENNReal},
      c ≠ 0 →
        c ≠ ⊤ →
          (∀ y ∈ B, w y ≤ c) →
            (∀ y ∈ Bᶜ, c ≤ w y) →
              ∫⁻ (y : α), f y ∂μ ≠ ⊤ →
                ∫⁻ (y : α), w y * f y ∂μ ≠ ⊤ →
                  ∫⁻ (y : α) in B, f y ∂μ ≤ q * ∫⁻ (y : α), f y ∂μ →
                    ∫⁻ (y : α) in B, w y * f y ∂μ ≤ q * ∫⁻ (y : α), w y * f y ∂μ
```

### `DPTheory.Paper12.reflectX_measurable` (`theorem`, L17054)

```lean
theorem DPTheory.Paper12.reflectX_measurable :
∀ {m : ℕ}, Measurable DPTheory.Paper12.reflectX
```

### `DPTheory.Paper12.reflectX_involutive` (`theorem`, L17060)

```lean
theorem DPTheory.Paper12.reflectX_involutive :
∀ {m : ℕ} (p : DPTheory.Paper12.EntropicDomain m),
  DPTheory.Paper12.reflectX (DPTheory.Paper12.reflectX p) = p
```

### `DPTheory.Paper12.entropicBaseVol_measurePreserving_reflectX` (`theorem`, L17071)

```lean
theorem DPTheory.Paper12.entropicBaseVol_measurePreserving_reflectX :
∀ {m : ℕ},
  MeasureTheory.MeasurePreserving DPTheory.Paper12.reflectX (DPTheory.Paper12.entropicBaseVol m)
    (DPTheory.Paper12.entropicBaseVol m)
```

### `DPTheory.Paper12.entropicBaseVol_lintegral_eq` (`theorem`, L17112)

```lean
theorem DPTheory.Paper12.entropicBaseVol_lintegral_eq :
∀ {m : ℕ} {f : DPTheory.Paper12.EntropicDomain m → ENNReal},
  Measurable f →
    ∫⁻ (p : DPTheory.Paper12.EntropicDomain m), f p ∂DPTheory.Paper12.entropicBaseVol m =
      ∫⁻ (x : ℝ) (y : EuclideanSpace ℝ (Fin m)), f (WithLp.toLp 2 (x, y))
```

### `DPTheory.Paper12.entropicBaseVol_setLIntegral_x` (`theorem`, L17119)

```lean
theorem DPTheory.Paper12.entropicBaseVol_setLIntegral_x :
∀ {m : ℕ} {S : Set ℝ},
  MeasurableSet S →
    ∀ {f : DPTheory.Paper12.EntropicDomain m → ENNReal},
      Measurable f →
        ∫⁻ (p : DPTheory.Paper12.EntropicDomain m) in {p | p.ofLp.1 ∈ S},
            f p ∂DPTheory.Paper12.entropicBaseVol m =
          ∫⁻ (x : ℝ) in S, ∫⁻ (y : EuclideanSpace ℝ (Fin m)), f (WithLp.toLp 2 (x, y))
```

### `DPTheory.Paper12.entropicNeckGibbs_prob_and_symm` (`theorem`, L17137)

```lean
theorem DPTheory.Paper12.entropicNeckGibbs_prob_and_symm :
∀ {m n : ℕ} {s : ℝ},
  1 ≤ m →
    1 ≤ n →
      0 < s →
        (0 < DPTheory.Paper12.entropicGibbs0Z m s ∧
            DPTheory.Paper12.entropicGibbs0Z m s ≠ ⊤ ∧
              MeasureTheory.IsProbabilityMeasure (DPTheory.Paper12.entropicNeckGibbs0 m s) ∧
                MeasureTheory.Measure.map DPTheory.Paper12.reflectX
                    (DPTheory.Paper12.entropicNeckGibbs0 m s) =
                  DPTheory.Paper12.entropicNeckGibbs0 m s) ∧
          (∀ (sgn : ℝ),
              |sgn| ≤ 1 →
                0 < DPTheory.Paper12.entropicGibbsPertZ m n s sgn ∧
                  DPTheory.Paper12.entropicGibbsPertZ m n s sgn ≠ ⊤ ∧
                    MeasureTheory.IsProbabilityMeasure
                      (DPTheory.Paper12.entropicNeckGibbsPert m n s sgn)) ∧
            DPTheory.Paper12.entropicGibbsPertZ m n s (-1) =
                DPTheory.Paper12.entropicGibbsPertZ m n s 1 ∧
              MeasureTheory.Measure.map DPTheory.Paper12.reflectX
                  (DPTheory.Paper12.entropicNeckGibbsPert m n s 1) =
                DPTheory.Paper12.entropicNeckGibbsPert m n s (-1)
```

### `DPTheory.Paper12.unitIntervalMeasure_isProbabilityMeasure` (`theorem`, L17335)

```lean
theorem DPTheory.Paper12.unitIntervalMeasure_isProbabilityMeasure :
MeasureTheory.IsProbabilityMeasure DPTheory.Paper12.unitIntervalMeasure
```

### `DPTheory.Paper12.uniformCubeMeasure_isProbabilityMeasure` (`theorem`, L17347)

```lean
theorem DPTheory.Paper12.uniformCubeMeasure_isProbabilityMeasure :
∀ (m : ℕ), MeasureTheory.IsProbabilityMeasure (DPTheory.Paper12.uniformCubeMeasure m)
```

### `DPTheory.Paper12.uniformCubeMeasure_satisfiesPoincare` (`theorem`, L17815)

```lean
theorem DPTheory.Paper12.uniformCubeMeasure_satisfiesPoincare :
∀ (m : ℕ), DPTheory.Paper12.SatisfiesPoincare (DPTheory.Paper12.uniformCubeMeasure m) (1 / 2)
```

### `DPTheory.Paper12.entropicNeckGibbs0_neck_mass_le` (`theorem`, L18044)

```lean
theorem DPTheory.Paper12.entropicNeckGibbs0_neck_mass_le :
∀ {m : ℕ} {s : ℝ},
  1 ≤ m →
    0 < s →
      ((DPTheory.Paper12.entropicNeckGibbs0 m s) {p | |p.ofLp.1| ≤ 0.3 * s}).toReal ≤
        3 * Real.exp (-0.161 * ↑m)
```

### `DPTheory.Paper12.entropicNeckGibbs0_poincare_lower_bound` (`theorem`, L18517)

```lean
theorem DPTheory.Paper12.entropicNeckGibbs0_poincare_lower_bound :
∀ {m : ℕ} {s C_P : ℝ},
  12 ≤ m →
    0 < s →
      DPTheory.Paper12.SatisfiesPoincare (DPTheory.Paper12.entropicNeckGibbs0 m s) C_P →
        15e-3 * s ^ 2 * Real.exp (0.161 * ↑m) ≤ C_P
```

### `DPTheory.Paper12.entropicNeckGibbsPert_neck_avoidance` (`theorem`, L18680)

```lean
theorem DPTheory.Paper12.entropicNeckGibbsPert_neck_avoidance :
∀ {d n : ℕ} {s : ℝ},
  17 ≤ d →
    1 ≤ n →
      0 < s →
        have m := d - 1;
        have Spos := {q | 0 < q.ofLp.1};
        have Sneck := {q | 0 < q.ofLp.1 ∧ q.ofLp.1 ≤ 0.3 * s};
        have Z_pos :=
          ∫⁻ (q : DPTheory.Paper12.EntropicDomain m) in Spos,
            ENNReal.ofReal
              (DPTheory.Paper12.entropicGibbsPertWeight m n s (-1)
                q) ∂DPTheory.Paper12.entropicBaseVol m;
        have Z_neck :=
          ∫⁻ (q : DPTheory.Paper12.EntropicDomain m) in Sneck,
            ENNReal.ofReal
              (DPTheory.Paper12.entropicGibbsPertWeight m n s (-1)
                q) ∂DPTheory.Paper12.entropicBaseVol m;
        0 < Z_pos ∧
          Z_pos ≠ ⊤ ∧
            Z_neck ≤ ENNReal.ofReal (3 * Real.exp (-0.157 * (↑d - 1))) * Z_pos ∧
              Z_neck < ENNReal.ofReal (1 / 4) * Z_pos ∧
                (Z_neck / Z_pos).toReal ≤ 3 * Real.exp (-0.157 * (↑d - 1)) ∧
                  (Z_neck / Z_pos).toReal < 1 / 4
```

### `DPTheory.Paper12.entropicNeckGibbsPert_odds_unconditional` (`theorem`, L18974)

```lean
theorem DPTheory.Paper12.entropicNeckGibbsPert_odds_unconditional :
∀ {d n : ℕ} {s : ℝ},
  33 ≤ d →
    1 ≤ n →
      0 < s →
        have m := d - 1;
        have πD := DPTheory.Paper12.entropicNeckGibbsPert m n s 1;
        have πD' := DPTheory.Paper12.entropicNeckGibbsPert m n s (-1);
        have S := {q | q.ofLp.1 < 0};
        have p := (πD S).toReal;
        MeasurableSet S ∧
          1 / 2 < p ∧
            p < 1 ∧
              πD S = ENNReal.ofReal p ∧
                πD' S = ENNReal.ofReal (1 - p) ∧
                  (1 - p) / p ≤ 1 / 2 + 1 / 2 * Real.exp (-87e-4 * (↑d - 1) / ↑n)
```

### `DPTheory.Paper12.entropicNeckGibbsPert_stationary_D2_unconditional` (`theorem`, L19456)

```lean
theorem DPTheory.Paper12.entropicNeckGibbsPert_stationary_D2_unconditional :
∀ {d n : ℕ} {s : ℝ},
  33 ≤ d →
    1 ≤ n →
      0 < s →
        have πD := DPTheory.Paper12.entropicNeckGibbsPert (d - 1) n s 1;
        have πD' := DPTheory.Paper12.entropicNeckGibbsPert (d - 1) n s (-1);
        ENNReal.ofReal (Real.log (1 + 1 / 4 * (1 - Real.exp (-87e-4 * (↑d - 1) / ↑n)) ^ 2)) ≤
            DPTheory.renyiDiv 2 πD πD' ∧
          (87e-4 * (↑d - 1) ≤ ↑n →
            ENNReal.ofReal (2 / 1000000 * ((↑d - 1) / ↑n) ^ 2) ≤ DPTheory.renyiDiv 2 πD πD')
```

### `DPTheory.Paper12.entropicNeckGibbsPert_beats_scBench_unconditional` (`theorem`, L19482)

```lean
theorem DPTheory.Paper12.entropicNeckGibbsPert_beats_scBench_unconditional :
∀ {d n : ℕ} {s : ℝ},
  0 < s →
    300000000 ≤ d →
      1 ≤ n →
        87e-4 * (↑d - 1) ≤ ↑n →
          have M := fun b =>
            DPTheory.Paper12.entropicNeckGibbsPert (d - 1) n s (if b = true then 1 else -1);
          have L₁ := 3 * √3 / 128 * s;
          have μ_PL := 1 / 1000;
          have T := (s / 4) ^ 2 / (10 * (↑d - 1));
          have scBench := 2 * L₁ ^ 2 / (μ_PL * ↑n ^ 2 * T);
          scBench = 67500 / 128 * (↑d - 1) / ↑n ^ 2 ∧
            ENNReal.ofReal scBench < DPTheory.renyiDiv 2 (M true) (M false) ∧
              ¬DPTheory.ProbRDP M (fun x y => x ≠ y) 2 scBench
```

### `DPTheory.Paper12.symmBoolMeasure_isProbabilityMeasure` (`theorem`, L19537)

```lean
theorem DPTheory.Paper12.symmBoolMeasure_isProbabilityMeasure :
∀ {p : ℝ}, 0 ≤ p → p ≤ 1 → MeasureTheory.IsProbabilityMeasure (DPTheory.Paper12.symmBoolMeasure p)
```

### `DPTheory.Paper12.symmBoolMeasure_apply_true` (`theorem`, L19545)

```lean
theorem DPTheory.Paper12.symmBoolMeasure_apply_true :
∀ {p : ℝ}, (DPTheory.Paper12.symmBoolMeasure p) {true} = ENNReal.ofReal p
```

### `DPTheory.Paper12.symmBoolMeasure_apply_false` (`theorem`, L19549)

```lean
theorem DPTheory.Paper12.symmBoolMeasure_apply_false :
∀ {p : ℝ}, (DPTheory.Paper12.symmBoolMeasure p) {false} = ENNReal.ofReal (1 - p)
```

### `DPTheory.Paper12.gaussian_pabiChainBound_of_sum_le` (`theorem`, L19553)

```lean
theorem DPTheory.Paper12.gaussian_pabiChainBound_of_sum_le :
∀ {m : ℕ} (hm : 1 ≤ m) {μ₁ μ₂ σ_tilde : ℝ} (hσ : 0 < σ_tilde) {s : Fin m → ℝ},
  (∀ (t : Fin m), 0 ≤ s t) →
    (μ₁ - μ₂) ^ 2 ≤ (∑ t, s t) ^ 2 →
      DPTheory.Paper12.PABIChainBound
        (ProbabilityTheory.gaussianReal μ₁ (NNReal.mk (↑m * σ_tilde ^ 2) ⋯))
        (ProbabilityTheory.gaussianReal μ₂ (NNReal.mk (↑m * σ_tilde ^ 2) ⋯)) 0 σ_tilde s
```

## 3. Compiled Non-Vacuity Witnesses (7)

### `DPTheory.Paper12.witness_repaired_pabi_and_poincare` (`theorem`, L19611)

```lean
theorem DPTheory.Paper12.witness_repaired_pabi_and_poincare :
(have x₀ := WithLp.toLp 2 fun x => 1;
  have y₀ := WithLp.toLp 2 fun x => 0;
  have c := fun x => WithLp.toLp 2 fun x => 1 / 2;
  have c' := fun x => WithLp.toLp 2 fun x => -(1 / 2);
  DPTheory.Paper12.HasWInfCoupling (MeasureTheory.Measure.dirac x₀) (MeasureTheory.Measure.dirac y₀)
      1 ∧
    DPTheory.Paper12.PABIChainBound
      (DPTheory.Paper12.noisyProjChain id (DPTheory.Paper12.isoGaussian 1 1) (fun t w => w + c t)
        (MeasureTheory.Measure.dirac x₀))
      (DPTheory.Paper12.noisyProjChain id (DPTheory.Paper12.isoGaussian 1 1) (fun t w => w + c' t)
        (MeasureTheory.Measure.dirac y₀))
      1 1 fun x => 1) ∧
  DPTheory.Paper12.SatisfiesPoincare (DPTheory.Paper12.uniformCubeMeasure 12) (1 / 2) ∧
    DPTheory.Paper12.SatisfiesPoincare (DPTheory.Paper12.uniformCubeMeasure 299999999) (1 / 2)
```

### `DPTheory.Paper12.witness_thm_unbounded_cyclic_and_linear` (`theorem`, L19654)

```lean
theorem DPTheory.Paper12.witness_thm_unbounded_cyclic_and_linear :
DPTheory.Paper12.IsAdmissibleShiftSchedule 0 (DPTheory.Paper12.cyclicSensitivity 5 10 9 2)
    (DPTheory.Paper12.cyclicPayoffSchedule 5 10 9 2) ∧
  ∑ t, DPTheory.Paper12.cyclicPayoffSchedule 5 10 9 2 t ^ 2 = 4 * (4 / 10 + 1 / 2) ∧
    (have M := fun b =>
        DPTheory.Paper12.linearSGDChain (fun x => 0) 0 1 1 1 (if b = true then 1 else -1);
      DPTheory.ProbZCDP M (fun x y => x ≠ y) 2) ∧
      ∀ (v : Fin 5 → Fin 10),
        DPTheory.renyiDiv 2 (DPTheory.Paper12.linearSGDChain v 0 1 1 1 1)
              (DPTheory.Paper12.linearSGDChain v 0 1 1 1 (-1)) =
            ENNReal.ofReal 2 ∧
          InformationTheory.klDiv (DPTheory.Paper12.linearSGDChain v 0 1 1 1 1)
              (DPTheory.Paper12.linearSGDChain v 0 1 1 1 (-1)) =
            ENNReal.ofReal 1
```

### `DPTheory.Paper12.witness_dobrushin_and_bounded_eps_delta` (`theorem`, L19712)

```lean
theorem DPTheory.Paper12.witness_dobrushin_and_bounded_eps_delta :
(have K_nc := fun x x_1 => ProbabilityTheory.gaussianReal (max (-(1 / 2)) (min (1 / 2) x_1)) 1;
  DPTheory.tvProb (DPTheory.Paper12.bindChain K_nc 3 (ProbabilityTheory.gaussianReal 0 1))
      (DPTheory.Paper12.bindChain K_nc 3 (ProbabilityTheory.gaussianReal 1 1)) ≤
    (1 / 2) ^ 3) ∧
  have M_mech := fun b =>
    DPTheory.Paper12.linearSGDChain (fun x => 0) 0 1 1 1 (if b = true then 1 else -1);
  have kδ := ⌈Real.log (2 / (1 / 4)) / Real.log 2⌉₊;
  have μ_eff := √(DPTheory.Paper12.muEffSq 1 1 (1 * 1) (kδ * 1) 1 (1 - 1 + 1));
  DPTheory.ProbApproxDP M_mech (fun x y => x ≠ y)
    (μ_eff * √(2 * Real.log (2 / (1 / 4))) + μ_eff ^ 2 / 2) (1 / 4)
```

### `DPTheory.Paper12.witness_gibbs1D_exact_and_probPureDP` (`theorem`, L19793)

```lean
theorem DPTheory.Paper12.witness_gibbs1D_exact_and_probPureDP :
DPTheory.ProbPureDP (fun b => DPTheory.Paper12.gibbs1DMeasure 2 (if b = true then -1 else 1))
    (fun x x_1 => True) 2 ∧
  DPTheory.renyiDiv 2 (DPTheory.Paper12.gibbs1DMeasure 2 (-1))
      (DPTheory.Paper12.gibbs1DMeasure 2 1) =
    ENNReal.ofReal (Real.log (Real.sinh 3 / (3 * Real.sinh 1)))
```

### `DPTheory.Paper12.witness_theta_sq_rdp_and_shuffling` (`theorem`, L19809)

```lean
theorem DPTheory.Paper12.witness_theta_sq_rdp_and_shuffling :
(have μ := ProbabilityTheory.gaussianReal 0 1;
  have ν₁ := ProbabilityTheory.gaussianReal (1 / 2) 1;
  have ν₂ := ProbabilityTheory.gaussianReal (-(1 / 2)) 1;
  have P := ENNReal.ofReal (1 - 1 / 40) • μ + ENNReal.ofReal (1 / 40) • ν₁;
  have R := ENNReal.ofReal (1 - 1 / 40) • μ + ENNReal.ofReal (1 / 40) • ν₂;
  DPTheory.renyiDiv (↑4) P R ≤ ENNReal.ofReal (4.26 * (4 ^ 2 / (4 - 1)) * (1 / 40) ^ 2) ∧
    DPTheory.renyiDiv 4 P R ≤ ENNReal.ofReal (13.97 * (1 / 40) ^ 2)) ∧
  (have M_mix := fun b =>
      ENNReal.ofReal (1 - 1 / 1000) • ProbabilityTheory.gaussianReal 0 1 +
        ENNReal.ofReal (1 / 1000) •
          ProbabilityTheory.gaussianReal (if b = true then 1 / 1000 else -(1 / 1000)) 1;
    DPTheory.ProbRDP M_mix (fun x x_1 => True) 2
      (96 * 2 ^ 2 * (1 / 1000) ^ 2 + 198 * 2 * 1 ^ 2 / (100 ^ 2 * 10000))) ∧
    (have M_shuf := fun b =>
        DPTheory.Paper12.finAvgMeasure fun perm =>
          DPTheory.Paper12.linearSGDChain (fun x => perm.2) 0 1 1 100 (if b = true then 1 else -1);
      DPTheory.ProbRDP M_shuf (fun x x_1 => True) (↑2)
        (141 * ↑2 ^ 2 * DPTheory.Paper12.thetaParam 0 1 1 100 10000 ^ 2 +
          562 * ↑2 * 1 ^ 2 * (1 + Real.log 10000) / (10000 * 100 ^ 2))) ∧
      have P_kl :=
        DPTheory.Paper12.finAvgMeasure fun perm =>
          DPTheory.Paper12.linearSGDChain (fun x => perm.2) 0 1 2 1 1;
      have Q_kl :=
        DPTheory.Paper12.finAvgMeasure fun perm =>
          DPTheory.Paper12.linearSGDChain (fun x => perm.2) 0 1 2 1 (-1);
      InformationTheory.klDiv P_kl Q_kl ≤
        ENNReal.ofReal
          (180 * DPTheory.Paper12.thetaParam 0 2 1 1 100000000 ^ 2 +
            690 * 2 ^ 2 * (1 + Real.log 100000000) / (100000000 * 1 ^ 2))
```

### `DPTheory.Paper12.witness_doubleWell_and_clockLocked` (`theorem`, L20032)

```lean
theorem DPTheory.Paper12.witness_doubleWell_and_clockLocked :
(∀ (w : ℝ),
    HasDerivAt (DPTheory.Paper12.doubleWellDeriv 1 1) (DPTheory.Paper12.doubleWellDeriv2 1 1 w) w) ∧
  (∀ (u v : ℝ),
      |DPTheory.Paper12.doubleWellDeriv 1 1 u - DPTheory.Paper12.doubleWellDeriv 1 1 v| ≤
        1 * |u - v|) ∧
    (∀ (w : ℝ), 1 / 2 * w ^ 2 - 1 / 2 * 1 ^ 2 ≤ w * DPTheory.Paper12.doubleWellDeriv 1 1 w) ∧
      (∃ a,
          0 < a ∧
            have τ := 1 / 2 * DPTheory.Paper12.erfReal (1 / (2 * 1) * √(1 / 2 * 1));
            have M := fun b =>
              DPTheory.Paper12.dwCyclicChain 1 a (1 / 2) 1 1 10 (if b = true then 1 else -1) 2;
            0 < τ ∧
              τ ≤ DPTheory.tvProb (M true) (M false) ∧
                ¬DPTheory.ProbRDP M (fun x y => x ≠ y) 2 (τ ^ 2)) ∧
        ContDiff ℝ 2 (DPTheory.Paper12.clockLockedZ1Potential 1 1 100 1 1 1) ∧
          (∀ (w₁ w₂ : DPTheory.Paper12.ClockDomain 4),
              ‖DPTheory.Paper12.clockLockedGradZ1L2 1 1 100 1 1 1 w₁ -
                    DPTheory.Paper12.clockLockedGradZ1L2 1 1 100 1 1 1 w₂‖ ≤
                3 * 1 * ‖w₁ - w₂‖) ∧
            (∀ (w : ℝ × (Fin 4 → ℝ)),
                have gP := DPTheory.Paper12.clockLockedGradZ1 1 1 100 1 1 1 w;
                have gM := DPTheory.Paper12.clockLockedGradZ1 1 1 100 1 1 (-1) w;
                (gP.1 - gM.1) ^ 2 + ∑ j, (gP.2 j - gM.2 j) ^ 2 ≤ (2 * 1) ^ 2) ∧
              (DPTheory.Paper12.clockLockedDissipativityB 4 1 1 100 1 ≤
                    6 * 1 * (4 + 2) ^ 2 * 100 ^ 2 ∧
                  ∀ (w : ℝ × (Fin 4 → ℝ)),
                    have gB := DPTheory.Paper12.clockLockedGradBase 1 1 100 1 w;
                    1 / 2 * (w.1 ^ 2 + ∑ j, w.2 j ^ 2) -
                        DPTheory.Paper12.clockLockedDissipativityB 4 1 1 100 1 ≤
                      gB.1 * w.1 + ∑ j, gB.2 j * w.2 j) ∧
                have p := fun j => (1 + 1 / 4) / 2 + ↑↑j / 40;
                ¬DPTheory.EpsDeltaClose (DPTheory.Paper12.heteroBernVecMeasure p)
                    (DPTheory.Paper12.heteroBernVecMeasure fun j => 1 - p j) (1 / 4 * √4 / (4 * √3))
                    (1 / 10000)
```

### `DPTheory.Paper12.witness_entropicNeck_complete` (`theorem`, L20124)

```lean
theorem DPTheory.Paper12.witness_entropicNeck_complete :
(DPTheory.Paper12.entropicNeckF0 4 0 0 = 0 ∧
    ∀ (x : ℝ) (y : EuclideanSpace ℝ (Fin 299999999)),
      x ≠ 0 ∨ y ≠ 0 → 0 < DPTheory.Paper12.entropicNeckF0 4 x y) ∧
  (∀ (p : DPTheory.Paper12.EntropicDomain 299999999),
      1 / 1000 * DPTheory.Paper12.entropicF0L2 4 p ≤
        1 / 2 * ‖fderiv ℝ (DPTheory.Paper12.entropicF0L2 4) p‖ ^ 2) ∧
    (∀ (p : DPTheory.Paper12.EntropicDomain 299999999),
        have FD := fun q =>
          DPTheory.Paper12.entropicF0L2 4 q + 1 / 300000000 * DPTheory.Paper12.entropicF1L2 4 1 q;
        1 / 1000 * FD p ≤ 1 / 2 * ‖fderiv ℝ FD p‖ ^ 2) ∧
      (∀ (p : DPTheory.Paper12.EntropicDomain 299999999),
          ‖fderiv ℝ (DPTheory.Paper12.entropicF0GradL2 4) p‖ ≤ 4) ∧
        (∀ (p q : DPTheory.Paper12.EntropicDomain 299999999),
            |DPTheory.Paper12.entropicF1L2 4 1 p - DPTheory.Paper12.entropicF1L2 4 1 q| ≤
              3 * √3 / 128 * 4 * ‖p - q‖) ∧
          (∀ (ε : ℝ),
              0 < ε →
                ∃ p, 3 * √3 / 128 * 4 - ε < ‖fderiv ℝ (DPTheory.Paper12.entropicF1L2 4 1) p‖) ∧
            DPTheory.Paper12.SatisfiesPoincare (DPTheory.Paper12.uniformCubeMeasure 299999999)
                (1 / 2) ∧
              (∀ (C_P : ℝ),
                  DPTheory.Paper12.SatisfiesPoincare
                      (DPTheory.Paper12.entropicNeckGibbs0 299999999 4) C_P →
                    15e-3 * 4 ^ 2 * Real.exp (0.161 * 299999999) ≤ C_P) ∧
                have M := fun b =>
                  DPTheory.Paper12.entropicNeckGibbsPert 299999999 300000000 4
                    (if b = true then 1 else -1);
                have L₁ := 3 * √3 / 128 * 4;
                have T := (4 / 4) ^ 2 / (10 * (↑300000000 - 1));
                ¬DPTheory.ProbRDP M (fun x y => x ≠ y) 2
                    (2 * L₁ ^ 2 / (1 / 1000 * 300000000 ^ 2 * T))
```

## 4. Negative-Control / Anti-Gaming Theorems (5)

### `DPTheory.Paper12.negcontrol_no_noise_deterministic_not_probRDP` (`theorem`, L20177)

```lean
theorem DPTheory.Paper12.negcontrol_no_noise_deterministic_not_probRDP :
∀ (α ε : ℝ), ¬DPTheory.ProbRDP (fun b => MeasureTheory.Measure.dirac b) (fun x x_1 => True) α ε
```

### `DPTheory.Paper12.negcontrol_unbounded_linear_exceeds_any_budget` (`theorem`, L20185)

```lean
theorem DPTheory.Paper12.negcontrol_unbounded_linear_exceeds_any_budget :
∀ {n : ℕ} {η L σ α B : ℝ},
  1 ≤ n →
    0 < η →
      0 < L →
        0 < σ →
          1 < α →
            ∃ E,
              1 ≤ E ∧
                ∀ (v : Fin E → Fin n),
                  ENNReal.ofReal B <
                    DPTheory.renyiDiv α (DPTheory.Paper12.linearSGDChain v 0 η L σ 1)
                      (DPTheory.Paper12.linearSGDChain v 0 η L σ (-1))
```

### `DPTheory.Paper12.negcontrol_theta_sq_strictly_beats_linear_theta` (`theorem`, L20211)

```lean
theorem DPTheory.Paper12.negcontrol_theta_sq_strictly_beats_linear_theta :
∀ {α θ : ℝ}, 1 ≤ α → 0 < θ → θ < 1 / (96 * α) → 96 * α ^ 2 * θ ^ 2 < α * θ
```

### `DPTheory.Paper12.negcontrol_double_well_exceeds_convex_rate` (`theorem`, L20225)

```lean
theorem DPTheory.Paper12.negcontrol_double_well_exceeds_convex_rate :
∀ {τ α L σ : ℝ},
  0 < τ → 1 < α → 0 < L → 0 < σ → ∃ n, 1 ≤ n ∧ 2 * α * L ^ 2 / (↑n * σ ^ 2) < 2 * τ ^ 2
```

### `DPTheory.Paper12.negcontrol_entropic_neck_exceeds_strongly_convex_by_factor` (`theorem`, L20245)

```lean
theorem DPTheory.Paper12.negcontrol_entropic_neck_exceeds_strongly_convex_by_factor :
∀ (M : ℝ),
  0 < M →
    ∃ d n,
      2 ≤ d ∧
        1 ≤ n ∧
          87e-4 * (↑d - 1) ≤ ↑n ∧
            M * (67500 / 128 * (↑d - 1) / ↑n ^ 2) < 2 / 1000000 * ((↑d - 1) / ↑n) ^ 2
```

## 5. Index of Remaining Public Declarations (2)

| Line | Kind | Declaration |
|---:|---|---|
| L5358 | `def` | `DPTheory.Paper12.alignedBlockPayoff` |
| L17063 | `def` | `DPTheory.Paper12.reflectXEquiv` |
