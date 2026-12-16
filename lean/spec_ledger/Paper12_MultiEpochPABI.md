# Kernel SpecAudit Ledger: `Paper12_MultiEpochPABI.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/Paper12_MultiEpochPABI.lean` |
| Module | `DPTheory.Papers.Paper12_MultiEpochPABI` |
| SHA-256 | `2fa788454b71607c5a37c05b05818de074245c103859155019155aa836073e44` |
| Line Count | 19,655 |
| Total Local Kernel Declarations | 1,600 |
| User-Visible Declarations | 427 (402 public, 25 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 0 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 27 / 27 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 7 |
| Negative-Control / Anti-Gaming Theorems | 5 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (102)

### `DPTheory.Paper12.renyiIntegral` (`def`, L290)

```lean
def DPTheory.Paper12.renyiIntegral :
{β : Type u_1} →
  [inst : MeasurableSpace β] → ℝ → MeasureTheory.Measure β → MeasureTheory.Measure β → ENNReal
:=
fun {β} [MeasurableSpace β] α P Q => ∫⁻ (x : β), P.rnDeriv Q x ^ α ∂Q
```

### `DPTheory.Paper12.finAvgMeasure` (`def`, L1465)

```lean
def DPTheory.Paper12.finAvgMeasure :
{ι : Type u_2} →
  {β : Type u_3} →
    [Fintype ι] →
      [inst : MeasurableSpace β] → (ι → MeasureTheory.Measure β) → MeasureTheory.Measure β
:=
fun {ι} {β} [Fintype ι] [MeasurableSpace β] P => (↑(Fintype.card ι))⁻¹ • ∑ j, P j
```

### `DPTheory.Paper12.IsAdmissibleShiftSchedule` (`def`, L2096)

```lean
def DPTheory.Paper12.IsAdmissibleShiftSchedule :
{m : ℕ} → ℝ → (Fin m → ℝ) → (Fin m → ℝ) → Prop
:=
fun {m} z₀ s a =>
  (∀ (t : Fin m), 0 ≤ a t) ∧
    (∀ k ≤ m, 0 ≤ z₀ + ∑ t, if ↑t < k then s t - a t else 0) ∧ z₀ + ∑ t, (s t - a t) = 0
```

### `DPTheory.Paper12.pabiCost` (`def`, L2107)

```lean
def DPTheory.Paper12.pabiCost :
{m : ℕ} → ℝ → ℝ → (Fin m → ℝ) → ℝ
:=
fun {m} α σ_tilde a => α / (2 * σ_tilde ^ 2) * ∑ t, a t ^ 2
```

### `DPTheory.Paper12.PABIChainBound` (`def`, L2111)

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

### `DPTheory.Paper12.oneStepNoisyProjKernel` (`def`, L2123)

```lean
def DPTheory.Paper12.oneStepNoisyProjKernel :
{E : Type u_2} →
  [inst : MeasurableSpace E] →
    [Add E] → (E → E) → (E → E) → MeasureTheory.Measure E → E → MeasureTheory.Measure E
:=
fun {E} [MeasurableSpace E] [Add E] proj φ ξ w =>
  MeasureTheory.Measure.map (fun z => proj (φ w + z)) ξ
```

### `DPTheory.Paper12.noisyProjChain` (`def`, L2129)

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

### `DPTheory.Paper12.isoGaussian` (`def`, L2139)

```lean
def DPTheory.Paper12.isoGaussian :
(d : ℕ) → ℝ → MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))
:=
fun d σ_tilde =>
  MeasureTheory.Measure.map (⇑(MeasurableEquiv.toLp 2 (Fin d → ℝ)))
    (MeasureTheory.Measure.pi fun x => ProbabilityTheory.gaussianReal 0 (NNReal.mk (σ_tilde ^ 2) ⋯))
```

### `DPTheory.Paper12.HasWInfCoupling` (`def`, L2152)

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

### `DPTheory.Paper12.FMTT18Prop21` (`def`, L2212)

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

### `DPTheory.Paper12.cyclicSensitivity` (`def`, L2534)

```lean
def DPTheory.Paper12.cyclicSensitivity :
(E n : ℕ) → ℕ → ℝ → Fin (E * n) → ℝ
:=
fun E n k s t => if ↑t % n = k - 1 then s else 0
```

### `DPTheory.Paper12.cyclicPayoffSchedule` (`def`, L2539)

```lean
def DPTheory.Paper12.cyclicPayoffSchedule :
(E n : ℕ) → ℕ → ℝ → Fin (E * n) → ℝ
:=
fun E n k s t =>
  if ↑t < k - 1 then 0 else if ↑t < (E - 1) * n + (k - 1) then s / ↑n else s / ↑(n - k + 1)
```

### `DPTheory.Paper12.bindChain` (`def`, L2920)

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

### `DPTheory.Paper12.linearSGDStepKernel` (`def`, L2938)

```lean
def DPTheory.Paper12.linearSGDStepKernel :
ℝ → ℝ → ℝ → ℝ → MeasureTheory.Measure ℝ
:=
fun η σ drift w => ProbabilityTheory.gaussianReal (w + drift) (NNReal.mk ((η * σ) ^ 2) ⋯)
```

### `DPTheory.Paper12.linearSGDVariance` (`def`, L2990)

```lean
def DPTheory.Paper12.linearSGDVariance :
ℕ → ℕ → ℝ → ℝ → NNReal
:=
fun E n η σ => NNReal.mk (↑E * ↑n * (η * σ) ^ 2) ⋯
```

### `DPTheory.Paper12.linearSGDChain` (`def`, L3010)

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

### `DPTheory.Paper12.thetaParam` (`def`, L3461)

```lean
def DPTheory.Paper12.thetaParam :
ℝ → ℝ → ℝ → ℝ → ℕ → ℝ
:=
fun R L η σ n => R * L / (η * ↑n * σ ^ 2)
```

### `DPTheory.Paper12.muEffSq` (`def`, L3465)

```lean
def DPTheory.Paper12.muEffSq :
ℝ → ℝ → ℕ → ℕ → ℕ → ℕ → ℝ
:=
fun L σ T M n r => if min T M ≥ r then 4 * L ^ 2 / σ ^ 2 * (min ↑T ↑M / ↑n ^ 2 + 1 / ↑r) else 0
```

### `DPTheory.Paper12.suffixCyclicSensitivity` (`def`, L3548)

```lean
def DPTheory.Paper12.suffixCyclicSensitivity :
ℕ → ℕ → ℕ → (m : ℕ) → ℝ → Fin m → ℝ
:=
fun E n k m s t => if (E * n - m + ↑t) % n = k - 1 then s else 0
```

### `DPTheory.Paper12.gibbs1DDensity` (`def`, L3990)

```lean
def DPTheory.Paper12.gibbs1DDensity :
ℝ → ℝ → ℝ → ℝ
:=
fun R lam w => lam / (2 * Real.sinh (lam * R / 2)) * Real.exp (lam * w)
```

### `DPTheory.Paper12.gibbs1DMeasure` (`def`, L4039)

```lean
def DPTheory.Paper12.gibbs1DMeasure :
ℝ → ℝ → MeasureTheory.Measure ℝ
:=
fun R lam =>
  (MeasureTheory.volume.restrict (Set.Icc (-R / 2) (R / 2))).withDensity fun w =>
    ENNReal.ofReal (DPTheory.Paper12.gibbs1DDensity R lam w)
```

### `DPTheory.Paper12.alignedBlockSensitivity` (`def`, L5359)

```lean
def DPTheory.Paper12.alignedBlockSensitivity :
(B n : ℕ) → ℝ → Fin (B * n) → ℝ
:=
fun B n s t => if ↑t % n = 0 then s else 0
```

### `DPTheory.Paper12.prefixAlignedSensitivity` (`def`, L5478)

```lean
def DPTheory.Paper12.prefixAlignedSensitivity :
(e₀ n k : ℕ) → ℝ → Fin (e₀ * n + (k - 1)) → ℝ
:=
fun e₀ n k s t => if k - 1 ≤ ↑t ∧ (↑t - (k - 1)) % n = 0 then s else 0
```

### `DPTheory.Paper12.prefixAlignedPayoff` (`def`, L5484)

```lean
def DPTheory.Paper12.prefixAlignedPayoff :
(e₀ n k : ℕ) → ℝ → Fin (e₀ * n + (k - 1)) → ℝ
:=
fun e₀ n k s t => if ↑t < k - 1 then 0 else s / ↑n
```

### `DPTheory.Paper12.shuffledSensitivity` (`def`, L6240)

```lean
def DPTheory.Paper12.shuffledSensitivity :
{B n : ℕ} → (Fin B → Fin n) → ℝ → Fin (B * n) → ℝ
:=
fun {B n} v s t => if h : ↑t / n < B then if ↑t % n = ↑(v ⟨↑t / n, h⟩) then s else 0 else 0
```

### `DPTheory.Paper12.doubleWell` (`def`, L7949)

```lean
def DPTheory.Paper12.doubleWell :
ℝ → ℝ → ℝ → ℝ
:=
fun β a w =>
  if |w| ≤ a then β * a ^ 2 / Real.pi ^ 2 * (1 + Real.cos (Real.pi * w / a))
  else β / 2 * (|w| - a) ^ 2
```

### `DPTheory.Paper12.doubleWellDeriv` (`def`, L7959)

```lean
def DPTheory.Paper12.doubleWellDeriv :
ℝ → ℝ → ℝ → ℝ
:=
fun β a w =>
  if |w| ≤ a then -(β * a / Real.pi) * Real.sin (Real.pi * w / a)
  else β * (w - if 0 ≤ w then a else -a)
```

### `DPTheory.Paper12.doubleWellDeriv2` (`def`, L7966)

```lean
def DPTheory.Paper12.doubleWellDeriv2 :
ℝ → ℝ → ℝ → ℝ
:=
fun β a w => if |w| ≤ a then -β * Real.cos (Real.pi * w / a) else β
```

### `DPTheory.Paper12.doubleWellGradMap` (`def`, L8273)

```lean
def DPTheory.Paper12.doubleWellGradMap :
ℝ → ℝ → ℝ → ℝ → ℝ
:=
fun β a η w => w - η * DPTheory.Paper12.doubleWellDeriv β a w
```

### `DPTheory.Paper12.stdNormalCDF` (`def`, L8429)

```lean
def DPTheory.Paper12.stdNormalCDF :
ℝ → ℝ
:=
fun z => ((ProbabilityTheory.gaussianReal 0 1) (Set.Iic z)).toReal
```

### `DPTheory.Paper12.erfReal` (`def`, L8433)

```lean
def DPTheory.Paper12.erfReal :
ℝ → ℝ
:=
fun z => 2 * DPTheory.Paper12.stdNormalCDF (√2 * z) - 1
```

### `DPTheory.Paper12.dwStepKernel` (`def`, L8612)

```lean
def DPTheory.Paper12.dwStepKernel :
ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → MeasureTheory.Measure ℝ
:=
fun β a η σ drift w =>
  ProbabilityTheory.gaussianReal (DPTheory.Paper12.doubleWellGradMap β a η w + drift)
    (NNReal.mk ((η * σ) ^ 2) ⋯)
```

### `DPTheory.Paper12.dwCyclicChain` (`def`, L8631)

```lean
def DPTheory.Paper12.dwCyclicChain :
ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ → ℕ → MeasureTheory.Measure ℝ
:=
fun β a η L σ n sgn x => Nat.brecOn x (DPTheory.Paper12.dwCyclicChain._f β a η L σ n sgn)
```

### `DPTheory.Paper12.dwAuxChain` (`def`, L8641)

```lean
def DPTheory.Paper12.dwAuxChain :
ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → MeasureTheory.Measure ℝ
:=
fun β a η L σ x => Nat.brecOn x (DPTheory.Paper12.dwAuxChain._f β a η L σ)
```

### `DPTheory.Paper12.StochDom` (`def`, L8722)

```lean
def DPTheory.Paper12.StochDom :
MeasureTheory.Measure ℝ → MeasureTheory.Measure ℝ → Prop
:=
fun μ ν => ∀ (A : Set ℝ), IsUpperSet A → MeasurableSet A → μ A ≤ ν A
```

### `DPTheory.Paper12.PosOddDom` (`def`, L8795)

```lean
def DPTheory.Paper12.PosOddDom :
MeasureTheory.Measure ℝ → Prop
:=
fun μ => ∀ (A : Set ℝ), MeasurableSet A → A ⊆ Set.Ioi 0 → μ (Neg.neg ⁻¹' A) ≤ μ A
```

### `DPTheory.Paper12.quinticSmoother` (`def`, L9418)

```lean
def DPTheory.Paper12.quinticSmoother :
ℝ → ℝ
:=
fun u => 10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5
```

### `DPTheory.Paper12.quinticSmootherDeriv` (`def`, L9422)

```lean
def DPTheory.Paper12.quinticSmootherDeriv :
ℝ → ℝ
:=
fun u => 30 * u ^ 2 * (1 - u) ^ 2
```

### `DPTheory.Paper12.quinticSmootherDeriv2` (`def`, L9426)

```lean
def DPTheory.Paper12.quinticSmootherDeriv2 :
ℝ → ℝ
:=
fun u => 60 * u * (1 - u) * (1 - 2 * u)
```

### `DPTheory.Paper12.quinticSmootherClamped` (`def`, L9663)

```lean
def DPTheory.Paper12.quinticSmootherClamped :
ℝ → ℝ
:=
fun u => if u ≤ 0 then 0 else if u ≤ 1 then DPTheory.Paper12.quinticSmoother u else 1
```

### `DPTheory.Paper12.quinticSmootherClampedDeriv` (`def`, L9668)

```lean
def DPTheory.Paper12.quinticSmootherClampedDeriv :
ℝ → ℝ
:=
fun u => if u ≤ 0 then 0 else if u ≤ 1 then DPTheory.Paper12.quinticSmootherDeriv u else 0
```

### `DPTheory.Paper12.quinticSmootherClampedDeriv2` (`def`, L9672)

```lean
def DPTheory.Paper12.quinticSmootherClampedDeriv2 :
ℝ → ℝ
:=
fun u => if u ≤ 0 then 0 else if u ≤ 1 then DPTheory.Paper12.quinticSmootherDeriv2 u else 0
```

### `DPTheory.Paper12.quinticSmootherIntegral` (`def`, L9676)

```lean
def DPTheory.Paper12.quinticSmootherIntegral :
ℝ → ℝ
:=
fun u => if u ≤ 0 then 0 else if u ≤ 1 then 5 / 2 * u ^ 4 - 3 * u ^ 5 + u ^ 6 else u - 1 / 2
```

### `DPTheory.Paper12.clockPotentialDeriv` (`def`, L9683)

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

### `DPTheory.Paper12.clockWindow` (`def`, L9692)

```lean
def DPTheory.Paper12.clockWindow :
ℝ → ℕ → ℝ → ℝ
:=
fun D_c j c =>
  1 - DPTheory.Paper12.quinticSmootherClamped ((|c - ↑j * D_c| - 0.30 * D_c) / (0.15 * D_c))
```

### `DPTheory.Paper12.clockWindowDeriv` (`def`, L9696)

```lean
def DPTheory.Paper12.clockWindowDeriv :
ℝ → ℕ → ℝ → ℝ
:=
fun D_c j c =>
  have sgn := if ↑j * D_c ≤ c then 1 else -1;
  -(sgn / (0.15 * D_c)) *
    DPTheory.Paper12.quinticSmootherClampedDeriv ((|c - ↑j * D_c| - 0.30 * D_c) / (0.15 * D_c))
```

### `DPTheory.Paper12.clockWindowDeriv2` (`def`, L9702)

```lean
def DPTheory.Paper12.clockWindowDeriv2 :
ℝ → ℕ → ℝ → ℝ
:=
fun D_c j c =>
  -(1 / (0.15 * D_c) ^ 2) *
    DPTheory.Paper12.quinticSmootherClampedDeriv2 ((|c - ↑j * D_c| - 0.30 * D_c) / (0.15 * D_c))
```

### `DPTheory.Paper12.clockResetDeltaVDeriv` (`def`, L9707)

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

### `DPTheory.Paper12.clockTiltTauDeriv` (`def`, L9718)

```lean
def DPTheory.Paper12.clockTiltTauDeriv :
ℝ → ℝ → ℝ
:=
fun r_w y =>
  if |y| ≤ 2 * r_w then 1
  else
    if |y| ≤ 4 * r_w then 1 - DPTheory.Paper12.quinticSmoother ((|y| - 2 * r_w) / (2 * r_w)) else 0
```

### `DPTheory.Paper12.clockTiltTau` (`def`, L9726)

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

### `DPTheory.Paper12.clockResetDeltaV` (`def`, L9736)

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

### `DPTheory.Paper12.clockLockedGradBase` (`def`, L9745)

```lean
def DPTheory.Paper12.clockLockedGradBase :
{K : ℕ} → ℝ → ℝ → ℝ → ℝ → ℝ × (Fin K → ℝ) → ℝ × (Fin K → ℝ)
:=
fun {K} β r_w D_c v_clk w =>
  (DPTheory.Paper12.clockPotentialDeriv K β D_c v_clk w.1, fun j =>
    DPTheory.Paper12.doubleWellDeriv β r_w (w.2 j))
```

### `DPTheory.Paper12.clockLockedGradZ1` (`def`, L9751)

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

### `DPTheory.Paper12.clockLockedDissipativityB` (`def`, L10263)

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

### `DPTheory.Paper12.quinticSmootherDoubleIntegral` (`def`, L10720)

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

### `DPTheory.Paper12.clockPotential` (`def`, L10727)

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

### `DPTheory.Paper12.clockPotentialDeriv2` (`def`, L10736)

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

### `DPTheory.Paper12.clockResetDeltaVDeriv2` (`def`, L10744)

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

### `DPTheory.Paper12.clockTiltTauDeriv2` (`def`, L10753)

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

### `DPTheory.Paper12.ClockDomain` (`abbrev`, L11722)

```lean
abbrev DPTheory.Paper12.ClockDomain :
ℕ → Type
:=
fun K => WithLp 2 (ℝ × EuclideanSpace ℝ (Fin K))
```

### `DPTheory.Paper12.clkProjC` (`def`, L11725)

```lean
def DPTheory.Paper12.clkProjC :
(K : ℕ) → DPTheory.Paper12.ClockDomain K →L[ℝ] ℝ
:=
fun K =>
  ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin K)) ∘SL
    LinearMap.toContinuousLinearMap ↑(WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin K)))
```

### `DPTheory.Paper12.clkProjY` (`def`, L11729)

```lean
def DPTheory.Paper12.clkProjY :
(K : ℕ) → Fin K → DPTheory.Paper12.ClockDomain K →L[ℝ] ℝ
:=
fun K j =>
  EuclideanSpace.proj j ∘SL
    ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin K)) ∘SL
      LinearMap.toContinuousLinearMap ↑(WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin K)))
```

### `DPTheory.Paper12.clkInjC` (`def`, L11734)

```lean
def DPTheory.Paper12.clkInjC :
(K : ℕ) → ℝ →L[ℝ] DPTheory.Paper12.ClockDomain K
:=
fun K =>
  LinearMap.toContinuousLinearMap ↑(WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin K))).symm ∘SL
    ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ (Fin K))
```

### `DPTheory.Paper12.clkInjY` (`def`, L11738)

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

### `DPTheory.Paper12.clockLockedBasePotential` (`def`, L11792)

```lean
def DPTheory.Paper12.clockLockedBasePotential :
{K : ℕ} → ℝ → ℝ → ℝ → ℝ → DPTheory.Paper12.ClockDomain K → ℝ
:=
fun {K} β r_w D_c v_clk w =>
  DPTheory.Paper12.clockPotential K β D_c v_clk w.ofLp.1 +
    ∑ j, DPTheory.Paper12.doubleWell β r_w (w.ofLp.2.ofLp j)
```

### `DPTheory.Paper12.clockLockedZ1Potential` (`def`, L11798)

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

### `DPTheory.Paper12.clockLockedGradBaseL2` (`def`, L11807)

```lean
def DPTheory.Paper12.clockLockedGradBaseL2 :
{K : ℕ} → ℝ → ℝ → ℝ → ℝ → DPTheory.Paper12.ClockDomain K → DPTheory.Paper12.ClockDomain K
:=
fun {K} β r_w D_c v_clk w =>
  have g := DPTheory.Paper12.clockLockedGradBase β r_w D_c v_clk (w.ofLp.1, w.ofLp.2.ofLp);
  WithLp.toLp 2 (g.1, WithLp.toLp 2 g.2)
```

### `DPTheory.Paper12.clockLockedGradZ1L2` (`def`, L11812)

```lean
def DPTheory.Paper12.clockLockedGradZ1L2 :
{K : ℕ} → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → DPTheory.Paper12.ClockDomain K → DPTheory.Paper12.ClockDomain K
:=
fun {K} β r_w D_c v_clk L sgn w =>
  have g := DPTheory.Paper12.clockLockedGradZ1 β r_w D_c v_clk L sgn (w.ofLp.1, w.ofLp.2.ofLp);
  WithLp.toLp 2 (g.1, WithLp.toLp 2 g.2)
```

### `DPTheory.Paper12.clockLockedHessBaseL2` (`def`, L11817)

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

### `DPTheory.Paper12.clockLockedHessZ1L2` (`def`, L11823)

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

### `DPTheory.Paper12.bitWeight` (`def`, L12426)

```lean
def DPTheory.Paper12.bitWeight :
ℝ → Bool → ℝ
:=
fun p b => if b = true then p else 1 - p
```

### `DPTheory.Paper12.bernVecWeight` (`def`, L12430)

```lean
def DPTheory.Paper12.bernVecWeight :
{E : ℕ} → ℝ → (Fin E → Bool) → ℝ
:=
fun {E} p b => ∏ j, DPTheory.Paper12.bitWeight p (b j)
```

### `DPTheory.Paper12.bernVecMeasure` (`def`, L12444)

```lean
def DPTheory.Paper12.bernVecMeasure :
(E : ℕ) → ℝ → MeasureTheory.Measure (Fin E → Bool)
:=
fun E p => ∑ b, ENNReal.ofReal (DPTheory.Paper12.bernVecWeight p b) • MeasureTheory.Measure.dirac b
```

### `DPTheory.Paper12.clockLockedUniformDelta0` (`def`, L12796)

```lean
def DPTheory.Paper12.clockLockedUniformDelta0 :
ℕ → ℝ → ℝ
:=
fun K Δ₀ => 1 / 40 * min 1 (Δ₀ / (4 * √3)) / (1 + Real.exp (Δ₀ * √↑K / (4 * √3)))
```

### `DPTheory.Paper12.heteroBernVecWeight` (`def`, L13055)

```lean
def DPTheory.Paper12.heteroBernVecWeight :
{E : ℕ} → (Fin E → ℝ) → (Fin E → Bool) → ℝ
:=
fun {E} p b => ∏ j, DPTheory.Paper12.bitWeight (p j) (b j)
```

### `DPTheory.Paper12.heteroBernVecMeasure` (`def`, L13071)

```lean
def DPTheory.Paper12.heteroBernVecMeasure :
{E : ℕ} → (Fin E → ℝ) → MeasureTheory.Measure (Fin E → Bool)
:=
fun {E} p =>
  ∑ b, ENNReal.ofReal (DPTheory.Paper12.heteroBernVecWeight p b) • MeasureTheory.Measure.dirac b
```

### `DPTheory.Paper12.bscBitWeight` (`def`, L13089)

```lean
def DPTheory.Paper12.bscBitWeight :
ℝ → Bool → Bool → ℝ
:=
fun q b b' => if b' = b then 1 - q else q
```

### `DPTheory.Paper12.bscProdWeight` (`def`, L13092)

```lean
def DPTheory.Paper12.bscProdWeight :
{E : ℕ} → (Fin E → ℝ) → (Fin E → Bool) → (Fin E → Bool) → ℝ
:=
fun {E} q b b' => ∏ j, DPTheory.Paper12.bscBitWeight (q j) (b j) (b' j)
```

### `DPTheory.Paper12.bscProdKernel` (`def`, L13096)

```lean
def DPTheory.Paper12.bscProdKernel :
{E : ℕ} → (Fin E → ℝ) → (Fin E → Bool) → MeasureTheory.Measure (Fin E → Bool)
:=
fun {E} q b =>
  ∑ b', ENNReal.ofReal (DPTheory.Paper12.bscProdWeight q b b') • MeasureTheory.Measure.dirac b'
```

### `DPTheory.Paper12.entropicNeckH` (`def`, L13535)

```lean
def DPTheory.Paper12.entropicNeckH :
ℝ → ℝ → ℝ
:=
fun s x => Real.exp (-x ^ 2 / (2 * s ^ 2))
```

### `DPTheory.Paper12.entropicNeckPsi` (`def`, L13539)

```lean
def DPTheory.Paper12.entropicNeckPsi :
ℝ → ℝ → ℝ
:=
fun ρ u => ρ ^ 2 * u / (ρ ^ 2 + u)
```

### `DPTheory.Paper12.entropicNeckF0` (`def`, L13543)

```lean
def DPTheory.Paper12.entropicNeckF0 :
{m : ℕ} → ℝ → ℝ → EuclideanSpace ℝ (Fin m) → ℝ
:=
fun {m} s x y =>
  1 / 2 * ‖y‖ ^ 2 + 1 / 2000 * x ^ 2 +
    3 / 2 * DPTheory.Paper12.entropicNeckH s x * DPTheory.Paper12.entropicNeckPsi (s / 4) (‖y‖ ^ 2)
```

### `DPTheory.Paper12.entropicNeckF1` (`def`, L13549)

```lean
def DPTheory.Paper12.entropicNeckF1 :
{m : ℕ} → ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin m) → ℝ
:=
fun {m} s sgn x y =>
  1 / 8 * (1 + sgn * Real.tanh (x / s)) * DPTheory.Paper12.entropicNeckPsi (s / 4) (‖y‖ ^ 2)
```

### `DPTheory.Paper12.entropicNeckF0GradX` (`def`, L13554)

```lean
def DPTheory.Paper12.entropicNeckF0GradX :
{m : ℕ} → ℝ → ℝ → EuclideanSpace ℝ (Fin m) → ℝ
:=
fun {m} s x y =>
  1 / 1000 * x -
    3 / 2 * (x / s ^ 2) * DPTheory.Paper12.entropicNeckH s x *
      DPTheory.Paper12.entropicNeckPsi (s / 4) (‖y‖ ^ 2)
```

### `DPTheory.Paper12.entropicNeckF0GradY` (`def`, L13558)

```lean
def DPTheory.Paper12.entropicNeckF0GradY :
{m : ℕ} → ℝ → ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)
:=
fun {m} s x y =>
  have ρ := s / 4;
  (1 + 3 * DPTheory.Paper12.entropicNeckH s x * (ρ ^ 2 / (ρ ^ 2 + ‖y‖ ^ 2)) ^ 2) • y
```

### `DPTheory.Paper12.EntropicDomain` (`abbrev`, L14203)

```lean
abbrev DPTheory.Paper12.EntropicDomain :
ℕ → Type
:=
fun m => WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))
```

### `DPTheory.Paper12.entropicF0L2` (`def`, L14206)

```lean
def DPTheory.Paper12.entropicF0L2 :
{m : ℕ} → ℝ → DPTheory.Paper12.EntropicDomain m → ℝ
:=
fun {m} s p => DPTheory.Paper12.entropicNeckF0 s p.ofLp.1 p.ofLp.2
```

### `DPTheory.Paper12.entropicF0GradL2` (`def`, L14210)

```lean
def DPTheory.Paper12.entropicF0GradL2 :
{m : ℕ} → ℝ → DPTheory.Paper12.EntropicDomain m → DPTheory.Paper12.EntropicDomain m
:=
fun {m} s p =>
  WithLp.toLp 2
    (DPTheory.Paper12.entropicNeckF0GradX s p.ofLp.1 p.ofLp.2,
      DPTheory.Paper12.entropicNeckF0GradY s p.ofLp.1 p.ofLp.2)
```

### `DPTheory.Paper12.entropicF1L2` (`def`, L14215)

```lean
def DPTheory.Paper12.entropicF1L2 :
{m : ℕ} → ℝ → ℝ → DPTheory.Paper12.EntropicDomain m → ℝ
:=
fun {m} s sgn p => DPTheory.Paper12.entropicNeckF1 s sgn p.ofLp.1 p.ofLp.2
```

### `DPTheory.Paper12.entropicBaseVol` (`def`, L16293)

```lean
def DPTheory.Paper12.entropicBaseVol :
(m : ℕ) → MeasureTheory.Measure (DPTheory.Paper12.EntropicDomain m)
:=
fun m =>
  MeasureTheory.Measure.map (⇑(MeasurableEquiv.toLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))
    (MeasureTheory.volume.prod MeasureTheory.volume)
```

### `DPTheory.Paper12.entropicGibbs0Weight` (`def`, L16332)

```lean
def DPTheory.Paper12.entropicGibbs0Weight :
(m : ℕ) → ℝ → DPTheory.Paper12.EntropicDomain m → ℝ
:=
fun m s p => Real.exp (-DPTheory.Paper12.entropicF0L2 s p / ((s / 4) ^ 2 / (10 * ↑m)))
```

### `DPTheory.Paper12.entropicGibbs0Z` (`def`, L16336)

```lean
def DPTheory.Paper12.entropicGibbs0Z :
ℕ → ℝ → ENNReal
:=
fun m s =>
  ∫⁻ (p : DPTheory.Paper12.EntropicDomain m),
    ENNReal.ofReal (DPTheory.Paper12.entropicGibbs0Weight m s p) ∂DPTheory.Paper12.entropicBaseVol m
```

### `DPTheory.Paper12.entropicNeckGibbs0` (`def`, L16340)

```lean
def DPTheory.Paper12.entropicNeckGibbs0 :
(m : ℕ) → ℝ → MeasureTheory.Measure (DPTheory.Paper12.EntropicDomain m)
:=
fun m s =>
  (DPTheory.Paper12.entropicGibbs0Z m s)⁻¹ •
    (DPTheory.Paper12.entropicBaseVol m).withDensity fun p =>
      ENNReal.ofReal (DPTheory.Paper12.entropicGibbs0Weight m s p)
```

### `DPTheory.Paper12.entropicGibbsPertWeight` (`def`, L16346)

```lean
def DPTheory.Paper12.entropicGibbsPertWeight :
(m : ℕ) → ℕ → ℝ → ℝ → DPTheory.Paper12.EntropicDomain m → ℝ
:=
fun m n s sgn p =>
  Real.exp
    (-(DPTheory.Paper12.entropicF0L2 s p + 1 / ↑n * DPTheory.Paper12.entropicF1L2 s sgn p) /
      ((s / 4) ^ 2 / (10 * ↑m)))
```

### `DPTheory.Paper12.entropicGibbsPertZ` (`def`, L16350)

```lean
def DPTheory.Paper12.entropicGibbsPertZ :
ℕ → ℕ → ℝ → ℝ → ENNReal
:=
fun m n s sgn =>
  ∫⁻ (p : DPTheory.Paper12.EntropicDomain m),
    ENNReal.ofReal
      (DPTheory.Paper12.entropicGibbsPertWeight m n s sgn p) ∂DPTheory.Paper12.entropicBaseVol m
```

### `DPTheory.Paper12.entropicNeckGibbsPert` (`def`, L16354)

```lean
def DPTheory.Paper12.entropicNeckGibbsPert :
(m : ℕ) → ℕ → ℝ → ℝ → MeasureTheory.Measure (DPTheory.Paper12.EntropicDomain m)
:=
fun m n s sgn =>
  (DPTheory.Paper12.entropicGibbsPertZ m n s sgn)⁻¹ •
    (DPTheory.Paper12.entropicBaseVol m).withDensity fun p =>
      ENNReal.ofReal (DPTheory.Paper12.entropicGibbsPertWeight m n s sgn p)
```

### `DPTheory.Paper12.SatisfiesPoincare` (`def`, L16564)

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

### `DPTheory.Paper12.unitIntervalMeasure` (`def`, L16579)

```lean
def DPTheory.Paper12.unitIntervalMeasure :
MeasureTheory.Measure ℝ
:=
MeasureTheory.volume.restrict (Set.Icc 0 1)
```

### `DPTheory.Paper12.uniformCubeMeasure` (`def`, L16589)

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

### `DPTheory.Paper12.smoothOddClip` (`def`, L17512)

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

### `DPTheory.Paper12.smoothOddClipDeriv` (`def`, L17522)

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

### `DPTheory.Paper12.symmBoolMeasure` (`def`, L18780)

```lean
def DPTheory.Paper12.symmBoolMeasure :
ℝ → MeasureTheory.Measure Bool
:=
fun p =>
  ENNReal.ofReal p • MeasureTheory.Measure.dirac true +
    ENNReal.ofReal (1 - p) • MeasureTheory.Measure.dirac false
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (24)

### `DPTheory.Paper12.thm_unbounded_cyclic_upper` (`theorem`, L2812)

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

### `DPTheory.Paper12.thm_unbounded_cyclic_upper_of_FMTT18` (`theorem`, L2846)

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

### `DPTheory.Paper12.thm_unbounded_cyclic_probZCDP` (`theorem`, L2877)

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

### `DPTheory.Paper12.thm_unbounded_cyclic_probZCDP_worstCase` (`theorem`, L2896)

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

### `DPTheory.Paper12.thm_unbounded_linear_lower_bound` (`theorem`, L3081)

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

### `DPTheory.Paper12.thm_unbounded_linear_chain_lower_bound` (`theorem`, L3098)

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

### `DPTheory.Paper12.thm_unbounded_linear_approxDP_lower_bound` (`theorem`, L3127)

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

### `DPTheory.Paper12.thm_bounded_eps_delta_pair` (`theorem`, L3505)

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

### `DPTheory.Paper12.thm_bounded_eps_delta_probApproxDP` (`theorem`, L3529)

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

### `DPTheory.Paper12.thm_bounded_eps_delta_full` (`theorem`, L3867)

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

### `DPTheory.Paper12.thm_bounded_eps_delta_full_probApproxDP` (`theorem`, L3948)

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

### `DPTheory.Paper12.prop_real_alpha_ge_two` (`theorem`, L5018)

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

### `DPTheory.Paper12.prop_real_alpha_le_two` (`theorem`, L5176)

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

### `DPTheory.Paper12.thm_bounded_rdp_probRDP` (`theorem`, L5262)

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

### `DPTheory.Paper12.thm_bounded_rdp_chain_kl` (`theorem`, L5746)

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

### `DPTheory.Paper12.thm_bounded_rdp_chain` (`theorem`, L5933)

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

### `DPTheory.Paper12.thm_bounded_rdp_chain_probRDP` (`theorem`, L6187)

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

### `DPTheory.Paper12.cor_shuffling_kl_unrestricted` (`theorem`, L7085)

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

### `DPTheory.Paper12.cor_shuffling_rdp_final_block` (`theorem`, L7428)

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

### `DPTheory.Paper12.cor_shuffling_probRDP` (`theorem`, L7477)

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

### `DPTheory.Paper12.thm_double_well_chain_tv_lower_bound` (`theorem`, L9253)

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

### `DPTheory.Paper12.thm_double_well_renyi_separation` (`theorem`, L9278)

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

### `DPTheory.Paper12.thm_double_well_chain_positive_regime` (`theorem`, L9318)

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

### `DPTheory.Paper12.thm_double_well_positive_regime_exists` (`theorem`, L9375)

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

## 3. Compiled Non-Vacuity Witnesses (7)

### `DPTheory.Paper12.witness_repaired_pabi_and_poincare` (`theorem`, L18859)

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

### `DPTheory.Paper12.witness_thm_unbounded_cyclic_and_linear` (`theorem`, L18902)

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

### `DPTheory.Paper12.witness_dobrushin_and_bounded_eps_delta` (`theorem`, L18960)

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

### `DPTheory.Paper12.witness_gibbs1D_exact_and_probPureDP` (`theorem`, L19041)

```lean
theorem DPTheory.Paper12.witness_gibbs1D_exact_and_probPureDP :
DPTheory.ProbPureDP (fun b => DPTheory.Paper12.gibbs1DMeasure 2 (if b = true then -1 else 1))
    (fun x x_1 => True) 2 ∧
  DPTheory.renyiDiv 2 (DPTheory.Paper12.gibbs1DMeasure 2 (-1))
      (DPTheory.Paper12.gibbs1DMeasure 2 1) =
    ENNReal.ofReal (Real.log (Real.sinh 3 / (3 * Real.sinh 1)))
```

### `DPTheory.Paper12.witness_theta_sq_rdp_and_shuffling` (`theorem`, L19057)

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

### `DPTheory.Paper12.witness_doubleWell_and_clockLocked` (`theorem`, L19280)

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

### `DPTheory.Paper12.witness_entropicNeck_complete` (`theorem`, L19372)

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

### `DPTheory.Paper12.negcontrol_no_noise_deterministic_not_probRDP` (`theorem`, L19425)

```lean
theorem DPTheory.Paper12.negcontrol_no_noise_deterministic_not_probRDP :
∀ (α ε : ℝ), ¬DPTheory.ProbRDP (fun b => MeasureTheory.Measure.dirac b) (fun x x_1 => True) α ε
```

### `DPTheory.Paper12.negcontrol_unbounded_linear_exceeds_any_budget` (`theorem`, L19433)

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

### `DPTheory.Paper12.negcontrol_theta_sq_strictly_beats_linear_theta` (`theorem`, L19459)

```lean
theorem DPTheory.Paper12.negcontrol_theta_sq_strictly_beats_linear_theta :
∀ {α θ : ℝ}, 1 ≤ α → 0 < θ → θ < 1 / (96 * α) → 96 * α ^ 2 * θ ^ 2 < α * θ
```

### `DPTheory.Paper12.negcontrol_double_well_exceeds_convex_rate` (`theorem`, L19473)

```lean
theorem DPTheory.Paper12.negcontrol_double_well_exceeds_convex_rate :
∀ {τ α L σ : ℝ},
  0 < τ → 1 < α → 0 < L → 0 < σ → ∃ n, 1 ≤ n ∧ 2 * α * L ^ 2 / (↑n * σ ^ 2) < 2 * τ ^ 2
```

### `DPTheory.Paper12.negcontrol_entropic_neck_exceeds_strongly_convex_by_factor` (`theorem`, L19493)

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

## 5. Index of Remaining Public Declarations (264)

| Line | Kind | Declaration |
|---:|---|---|
| L294 | `theorem` | `DPTheory.Paper12.renyiDiv_eq_ofReal_log_renyiIntegral` |
| L301 | `theorem` | `DPTheory.Paper12.one_le_renyiIntegral` |
| L329 | `theorem` | `DPTheory.Paper12.renyiDiv_le_ofReal_iff` |
| L378 | `theorem` | `DPTheory.Paper12.renyiDiv_mono_order` |
| L481 | `theorem` | `DPTheory.Paper12.klDiv_le_renyiDiv` |
| L606 | `theorem` | `DPTheory.Paper12.renyiDiv_gen_weak_triangle` |
| L795 | `theorem` | `DPTheory.Paper12.renyiDiv_weak_triangle` |
| L807 | `theorem` | `DPTheory.Paper12.epsDeltaClose_of_renyiDiv_le` |
| L880 | `theorem` | `DPTheory.Paper12.probRDP_to_probApproxDP` |
| L895 | `theorem` | `DPTheory.Paper12.epsDeltaClose_of_quadratic_renyi` |
| L942 | `theorem` | `DPTheory.Paper12.probZCDP_to_probApproxDP` |
| L954 | `theorem` | `DPTheory.Paper12.epsDeltaClose_of_tvProb_add` |
| L977 | `theorem` | `DPTheory.Paper12.renyiDiv_two_ge_binary_symm` |
| L1066 | `theorem` | `DPTheory.Paper12.ae_le_of_forall_setLIntegral_le` |
| L1092 | `theorem` | `DPTheory.Paper12.exists_tv_maximal_coupling_decomp` |
| L1234 | `theorem` | `DPTheory.Paper12.bind_convex_comb` |
| L1245 | `theorem` | `DPTheory.Paper12.measure_finset_sum_apply` |
| L1254 | `theorem` | `DPTheory.Paper12.lintegral_finset_sum_meas` |
| L1265 | `theorem` | `DPTheory.Paper12.renyiIntegral_bind_le` |
| L1434 | `theorem` | `DPTheory.Paper12.integrable_finset_sum_real` |
| L1446 | `theorem` | `DPTheory.Paper12.integral_finset_sum_int` |
| L1458 | `theorem` | `DPTheory.Paper12.withDensity_smul_left` |
| L1470 | `theorem` | `DPTheory.Paper12.finAvgMeasure_isProbabilityMeasure` |
| L1479 | `theorem` | `DPTheory.Paper12.finset_rpow_sum_le` |
| L1524 | `theorem` | `DPTheory.Paper12.renyiIntegral_finAvg_le` |
| L1676 | `theorem` | `DPTheory.Paper12.finset_klFun_sum_le` |
| L1743 | `theorem` | `DPTheory.Paper12.klDiv_finAvg_le` |
| L1970 | `theorem` | `DPTheory.Paper12.klDiv_gaussianReal` |
| L2011 | `theorem` | `DPTheory.Paper12.gaussianReal_tail_le_half_exp` |
| L2080 | `theorem` | `DPTheory.Paper12.two_pow_ceil_log2_le` |
| L2145 | `theorem` | `DPTheory.Paper12.isoGaussian_isProbabilityMeasure` |
| L2162 | `theorem` | `DPTheory.Paper12.hasWInfCoupling_self` |
| L2178 | `theorem` | `DPTheory.Paper12.hasWInfCoupling_dirac` |
| L2190 | `theorem` | `DPTheory.Paper12.oneStepNoisyProjKernel_measurable` |
| L2235 | `theorem` | `DPTheory.Paper12.noisyProjChain_1d_linear_pabiChainBound` |
| L2498 | `theorem` | `DPTheory.Paper12.gradStep_oneLipschitz_1d` |
| L2549 | `theorem` | `DPTheory.Paper12.cyclic_visit_count` |
| L2599 | `theorem` | `DPTheory.Paper12.card_fin_Ico` |
| L2615 | `theorem` | `DPTheory.Paper12.cyclicPayoffSchedule_admissible` |
| L2777 | `theorem` | `DPTheory.Paper12.cyclicPayoffSchedule_sum_sq` |
| L2926 | `theorem` | `DPTheory.Paper12.bindChain_isProbabilityMeasure` |
| L2942 | `theorem` | `DPTheory.Paper12.linearSGDStepKernel_measurable` |
| L2947 | `theorem` | `DPTheory.Paper12.gaussianReal_bind_linearSGDStepKernel` |
| L2967 | `theorem` | `DPTheory.Paper12.linearSGDChain_eq_gaussianReal` |
| L2999 | `theorem` | `DPTheory.Paper12.linearSGDVariance_ne_zero` |
| L3018 | `theorem` | `DPTheory.Paper12.linearSGDChain_shuffled_eq_gaussianReal` |
| L3267 | `def` | `DPTheory.Paper12.uniformPayoffSchedule` |
| L3272 | `theorem` | `DPTheory.Paper12.uniformPayoffSchedule_admissible` |
| L3297 | `theorem` | `DPTheory.Paper12.uniformPayoffSchedule_pabiCost` |
| L3305 | `theorem` | `DPTheory.Paper12.dobrushin_one_block` |
| L3334 | `theorem` | `DPTheory.Paper12.tvProb_bind_le_dobrushin` |
| L3430 | `theorem` | `DPTheory.Paper12.dobrushin_k_blocks` |
| L3471 | `theorem` | `DPTheory.Paper12.muEffSq_nonneg` |
| L3475 | `theorem` | `DPTheory.Paper12.muEffSq_le_theta_sq` |
| L3553 | `def` | `DPTheory.Paper12.suffixPayoffSchedule` |
| L3571 | `theorem` | `DPTheory.Paper12.suffixPayoffSchedule_admissible_and_cost` |
| L4010 | `theorem` | `DPTheory.Paper12.gibbs1DDensity_pos` |
| L4020 | `theorem` | `DPTheory.Paper12.integral_exp_mul_Icc_symm` |
| L4044 | `theorem` | `DPTheory.Paper12.gibbs1DMeasure_isProbabilityMeasure` |
| L4068 | `theorem` | `DPTheory.Paper12.gibbs1D_renyiDiv_exact` |
| L4177 | `theorem` | `DPTheory.Paper12.gibbs1D_probPureDP` |
| L4230 | `theorem` | `DPTheory.Paper12.aligned_block_tv_recursion` |
| L4240 | `theorem` | `DPTheory.Paper12.aligned_block_tv_param_bounds` |
| L4288 | `theorem` | `DPTheory.Paper12.abs_sub_pow_le_add_pow` |
| L4301 | `theorem` | `DPTheory.Paper12.choose_mul_factorial_le_pow` |
| L4309 | `theorem` | `DPTheory.Paper12.sum_pow_div_factorial_le_exp_sub_two` |
| L4362 | `theorem` | `DPTheory.Paper12.first_order_tv_cancellation_renyiDiv` |
| L4745 | `theorem` | `DPTheory.Paper12.first_order_tv_cancellation_q4` |
| L5336 | `theorem` | `DPTheory.Paper12.bind_ac_of_forall_ac` |
| L5365 | `def` | `DPTheory.Paper12.alignedBlockPayoff` |
| L5369 | `theorem` | `DPTheory.Paper12.alignedBlock_pabi_tv_le` |
| L5488 | `theorem` | `DPTheory.Paper12.prefixAligned_pabi_tv_le` |
| L5619 | `theorem` | `DPTheory.Paper12.suffixPayoffSchedule_exact_aligned_cost` |
| L5657 | `theorem` | `DPTheory.Paper12.aligned_checkpoint_tv_bound` |
| L6248 | `def` | `DPTheory.Paper12.epochShiftedSchedule` |
| L6261 | `theorem` | `DPTheory.Paper12.epochShiftedSchedule_admissible` |
| L6486 | `theorem` | `DPTheory.Paper12.epochShiftedSchedule_sum_sq` |
| L6531 | `def` | `DPTheory.Paper12.harmonicNumber` |
| L6535 | `theorem` | `DPTheory.Paper12.harmonicNumber_le_one_add_log` |
| L6561 | `theorem` | `DPTheory.Paper12.exp_avg_inv_le_exp` |
| L6604 | `theorem` | `DPTheory.Paper12.epochShifted_pabi_all_B` |
| L6698 | `theorem` | `DPTheory.Paper12.sum_inv_sub_fin` |
| L6711 | `theorem` | `DPTheory.Paper12.finAvgMeasure_bind_right` |
| L6738 | `theorem` | `DPTheory.Paper12.finAvgMeasure_ac_of_forall_ac` |
| L6750 | `theorem` | `DPTheory.Paper12.tvProb_finAvg_le` |
| L6774 | `theorem` | `DPTheory.Paper12.bind_finAvgMeasure` |
| L6795 | `theorem` | `DPTheory.Paper12.perm_finAvg_visit_offset_eq` |
| L6857 | `theorem` | `DPTheory.Paper12.shuffled_prefix_tv_bound` |
| L7983 | `theorem` | `DPTheory.Paper12.doubleWell_hasDerivAt` |
| L8105 | `theorem` | `DPTheory.Paper12.doubleWell_hasDerivAt_deriv` |
| L8199 | `theorem` | `DPTheory.Paper12.doubleWell_smooth` |
| L8210 | `theorem` | `DPTheory.Paper12.doubleWell_dissipative` |
| L8277 | `theorem` | `DPTheory.Paper12.doubleWellGradMap_properties` |
| L8336 | `theorem` | `DPTheory.Paper12.doubleWell_gamma_lower_bound` |
| L8387 | `theorem` | `DPTheory.Paper12.doubleWellDeriv2_continuous` |
| L8417 | `theorem` | `DPTheory.Paper12.doubleWellDeriv_lipschitz` |
| L8437 | `theorem` | `DPTheory.Paper12.stdNormalCDF_nonneg` |
| L8440 | `theorem` | `DPTheory.Paper12.stdNormalCDF_le_one` |
| L8445 | `theorem` | `DPTheory.Paper12.stdNormalCDF_mono` |
| L8450 | `theorem` | `DPTheory.Paper12.erfReal_mono` |
| L8456 | `theorem` | `DPTheory.Paper12.gaussianReal_atom_zero` |
| L8461 | `theorem` | `DPTheory.Paper12.gaussianReal_Ioi_eq_Ici` |
| L8466 | `theorem` | `DPTheory.Paper12.stdNormalCDF_neg` |
| L8478 | `theorem` | `DPTheory.Paper12.stdNormalCDF_zero` |
| L8483 | `theorem` | `DPTheory.Paper12.erfReal_pos` |
| L8511 | `theorem` | `DPTheory.Paper12.gaussianReal_Ici_zero_eq_stdNormal` |
| L8529 | `theorem` | `DPTheory.Paper12.gaussianReal_integral_stdNormalCDF` |
| L8599 | `theorem` | `DPTheory.Paper12.stdNormalCDF_neg_le_half_exp` |
| L8616 | `theorem` | `DPTheory.Paper12.doubleWellGradMap_continuous` |
| L8621 | `theorem` | `DPTheory.Paper12.dwStepKernel_measurable` |
| L8627 | `theorem` | `DPTheory.Paper12.dwStepKernel_isProbabilityMeasure` |
| L8647 | `theorem` | `DPTheory.Paper12.dwCyclicChain_isProbabilityMeasure` |
| L8656 | `theorem` | `DPTheory.Paper12.dwAuxChain_isProbabilityMeasure` |
| L8666 | `theorem` | `DPTheory.Paper12.dwCyclicChain_odd_symm` |
| L8686 | `theorem` | `DPTheory.Paper12.dwCyclicChain_eq_dwAuxChain_of_le` |
| L8726 | `theorem` | `DPTheory.Paper12.lintegral_mono_of_stochDom` |
| L8744 | `theorem` | `DPTheory.Paper12.gaussianReal_upperSet_mono` |
| L8754 | `theorem` | `DPTheory.Paper12.dwAuxChain_stochDom_dwCyclicChain` |
| L8799 | `theorem` | `DPTheory.Paper12.gaussianReal_posOddDom` |
| L8816 | `theorem` | `DPTheory.Paper12.dwAuxChain_posOddDom` |
| L8918 | `theorem` | `DPTheory.Paper12.integral_odd_bounds_of_posOddDom` |
| L8994 | `theorem` | `DPTheory.Paper12.dwCyclicChain_Ioi_symm_and_gap` |
| L9430 | `theorem` | `DPTheory.Paper12.quinticSmoother_properties` |
| L9519 | `theorem` | `DPTheory.Paper12.clockLocked_scalar_sens_ineq` |
| L9579 | `theorem` | `DPTheory.Paper12.clockLocked_gershgorin_3beta` |
| L9604 | `theorem` | `DPTheory.Paper12.clockLocked_one_step_reset` |
| L9617 | `theorem` | `DPTheory.Paper12.exp_two_mul_le_ratio` |
| L9761 | `theorem` | `DPTheory.Paper12.clockWindow_properties` |
| L9850 | `theorem` | `DPTheory.Paper12.clockResetDeltaV_and_tau_bounds` |
| L10030 | `theorem` | `DPTheory.Paper12.clockLocked_allPairs_sensitivity` |
| L10271 | `theorem` | `DPTheory.Paper12.clockLockedDissipativityB_le` |
| L10316 | `theorem` | `DPTheory.Paper12.clockLocked_global_dissipative_explicit` |
| L10599 | `theorem` | `DPTheory.Paper12.clockLocked_global_dissipative` |
| L10761 | `theorem` | `DPTheory.Paper12.quinticSmootherClamped_hasDerivAt` |
| L10784 | `theorem` | `DPTheory.Paper12.quinticSmootherClampedDeriv_hasDerivAt` |
| L10807 | `theorem` | `DPTheory.Paper12.quinticSmootherClampedDeriv2_continuous` |
| L10825 | `theorem` | `DPTheory.Paper12.quinticSmootherIntegral_hasDerivAt` |
| L10855 | `theorem` | `DPTheory.Paper12.quinticSmootherDoubleIntegral_hasDerivAt` |
| L10893 | `theorem` | `DPTheory.Paper12.clockPotential_hasDerivAt` |
| L10955 | `theorem` | `DPTheory.Paper12.clockPotentialDeriv_hasDerivAt` |
| L11013 | `theorem` | `DPTheory.Paper12.clockPotentialDeriv2_continuous` |
| L11046 | `theorem` | `DPTheory.Paper12.clockWindow_hasDerivAt` |
| L11100 | `theorem` | `DPTheory.Paper12.clockWindowDeriv_hasDerivAt` |
| L11160 | `theorem` | `DPTheory.Paper12.clockWindowDeriv2_continuous` |
| L11215 | `theorem` | `DPTheory.Paper12.clockResetDeltaV_hasDerivAt` |
| L11337 | `theorem` | `DPTheory.Paper12.clockResetDeltaVDeriv_hasDerivAt` |
| L11456 | `theorem` | `DPTheory.Paper12.clockResetDeltaVDeriv2_continuous` |
| L11500 | `theorem` | `DPTheory.Paper12.clockTiltTau_hasDerivAt` |
| L11600 | `theorem` | `DPTheory.Paper12.clockTiltTauDeriv_hasDerivAt` |
| L11672 | `theorem` | `DPTheory.Paper12.clockTiltTauDeriv2_continuous` |
| L11744 | `theorem` | `DPTheory.Paper12.clkDomain_inner` |
| L11750 | `theorem` | `DPTheory.Paper12.clkDomain_norm_sq` |
| L11754 | `theorem` | `DPTheory.Paper12.clkDomain_decomp` |
| L11840 | `theorem` | `DPTheory.Paper12.hasFDerivAt_clockLockedBasePotential` |
| L11859 | `theorem` | `DPTheory.Paper12.hasFDerivAt_clockLockedZ1Potential` |
| L11880 | `theorem` | `DPTheory.Paper12.hasFDerivAt_clockLockedGradBaseL2` |
| L11899 | `theorem` | `DPTheory.Paper12.hasFDerivAt_clockLockedGradZ1L2` |
| L11952 | `theorem` | `DPTheory.Paper12.clockLockedBasePotential_contDiff_two` |
| L11980 | `theorem` | `DPTheory.Paper12.clockLockedZ1Potential_contDiff_two` |
| L12076 | `theorem` | `DPTheory.Paper12.clockLocked_Hyy_bound` |
| L12192 | `theorem` | `DPTheory.Paper12.clockPotentialDeriv2_abs_le` |
| L12210 | `theorem` | `DPTheory.Paper12.clockLockedHessBaseL2_opNorm_le` |
| L12236 | `theorem` | `DPTheory.Paper12.clockLockedGradBaseL2_lipschitz` |
| L12249 | `theorem` | `DPTheory.Paper12.clockWindow_deriv2_zero_outside` |
| L12261 | `theorem` | `DPTheory.Paper12.clockLockedHessZ1L2_opNorm_le` |
| L12405 | `theorem` | `DPTheory.Paper12.clockLockedGradZ1L2_lipschitz` |
| L12422 | `def` | `DPTheory.Paper12.radSum` |
| L12434 | `theorem` | `DPTheory.Paper12.bernVecWeight_nonneg` |
| L12438 | `theorem` | `DPTheory.Paper12.sum_bernVecWeight` |
| L12448 | `theorem` | `DPTheory.Paper12.bernVecMeasure_isProbabilityMeasure` |
| L12458 | `theorem` | `DPTheory.Paper12.bernVecMeasure_apply` |
| L12475 | `theorem` | `DPTheory.Paper12.rademacher_moments` |
| L12537 | `theorem` | `DPTheory.Paper12.rademacher_paley_zygmund` |
| L12659 | `theorem` | `DPTheory.Paper12.bernVecMeasure_paley_zygmund_and_lr` |
| L12782 | `theorem` | `DPTheory.Paper12.symmBinaryChannel_degrade` |
| L12806 | `theorem` | `DPTheory.Paper12.clockLocked_uniform_delta0_cal` |
| L12843 | `theorem` | `DPTheory.Paper12.epsDeltaClose_map` |
| L12851 | `theorem` | `DPTheory.Paper12.clockLocked_dp_lower_bound` |
| L12944 | `theorem` | `DPTheory.Paper12.clockLocked_dp_lower_bound_from_bits` |
| L12984 | `theorem` | `DPTheory.Paper12.epsDeltaClose_bind` |
| L13046 | `theorem` | `DPTheory.Paper12.tvProb_bind_le` |
| L13059 | `theorem` | `DPTheory.Paper12.heteroBernVecWeight_nonneg` |
| L13064 | `theorem` | `DPTheory.Paper12.sum_heteroBernVecWeight` |
| L13075 | `theorem` | `DPTheory.Paper12.heteroBernVecMeasure_const` |
| L13078 | `theorem` | `DPTheory.Paper12.heteroBernVecMeasure_isProbabilityMeasure` |
| L13101 | `theorem` | `DPTheory.Paper12.bscProdKernel_isProbabilityMeasure` |
| L13118 | `theorem` | `DPTheory.Paper12.heteroBernVecMeasure_bind_bscProdKernel_eq` |
| L13179 | `theorem` | `DPTheory.Paper12.exists_bscProdKernel_degrade` |
| L13204 | `theorem` | `DPTheory.Paper12.clockLocked_delta0_from_doubleWell` |
| L13252 | `theorem` | `DPTheory.Paper12.clockLocked_dp_lower_bound_from_hetero_bits` |
| L13303 | `theorem` | `DPTheory.Paper12.clockLocked_dp_lower_bound_from_doubleWell_bits` |
| L13360 | `theorem` | `DPTheory.Paper12.clockLocked_dp_lower_bound_from_auxDoubleWell_bits` |
| L13412 | `theorem` | `DPTheory.Paper12.pl_1d_growth_ineq` |
| L13564 | `def` | `DPTheory.Paper12.entropicNeckF1GradX` |
| L13568 | `def` | `DPTheory.Paper12.entropicNeckF1GradY` |
| L13574 | `theorem` | `DPTheory.Paper12.mul_exp_neg_le_exp_neg_one` |
| L13581 | `theorem` | `DPTheory.Paper12.mul_exp_neg_half_le` |
| L13591 | `theorem` | `DPTheory.Paper12.abs_div_cosh_sq_le_half` |
| L13634 | `theorem` | `DPTheory.Paper12.entropicNeckF0_unique_min` |
| L13652 | `theorem` | `DPTheory.Paper12.entropicNeck_hasDerivAt_x` |
| L13736 | `theorem` | `DPTheory.Paper12.entropicNeck_F0_PL_exact` |
| L13808 | `theorem` | `DPTheory.Paper12.entropicNeck_perturbed_PL` |
| L13934 | `theorem` | `DPTheory.Paper12.entropicNeck_smooth_and_dissipative` |
| L14097 | `theorem` | `DPTheory.Paper12.entropicNeck_f1_lipschitz` |
| L14219 | `def` | `DPTheory.Paper12.entropicF1GradL2` |
| L14224 | `theorem` | `DPTheory.Paper12.entropicDomain_inner` |
| L14231 | `theorem` | `DPTheory.Paper12.entropicDomain_norm_sq` |
| L14236 | `def` | `DPTheory.Paper12.projX` |
| L14241 | `def` | `DPTheory.Paper12.projY` |
| L14245 | `def` | `DPTheory.Paper12.injX` |
| L14250 | `def` | `DPTheory.Paper12.injY` |
| L14254 | `theorem` | `DPTheory.Paper12.projX_apply` |
| L14255 | `theorem` | `DPTheory.Paper12.projY_apply` |
| L14256 | `theorem` | `DPTheory.Paper12.injX_apply` |
| L14257 | `theorem` | `DPTheory.Paper12.injY_apply` |
| L14259 | `theorem` | `DPTheory.Paper12.hasFDerivAt_projX` |
| L14263 | `theorem` | `DPTheory.Paper12.hasFDerivAt_projY` |
| L14267 | `theorem` | `DPTheory.Paper12.hasFDerivAt_norm_sq_projY` |
| L14274 | `theorem` | `DPTheory.Paper12.hasFDerivAt_entropicPsi` |
| L14294 | `theorem` | `DPTheory.Paper12.hasFDerivAt_entropicF0` |
| L14343 | `theorem` | `DPTheory.Paper12.hasFDerivAt_entropicF1` |
| L14403 | `theorem` | `DPTheory.Paper12.norm_fderiv_entropicF0` |
| L14407 | `theorem` | `DPTheory.Paper12.norm_fderiv_entropicF1` |
| L14411 | `theorem` | `DPTheory.Paper12.entropicNeck_F0_fderiv_PL` |
| L14427 | `theorem` | `DPTheory.Paper12.entropicNeck_perturbed_fderiv_PL` |
| L14447 | `theorem` | `DPTheory.Paper12.entropicNeck_f1_lipschitz_global` |
| L14466 | `theorem` | `DPTheory.Paper12.entropicNeck_f1_lipschitz_sharp` |
| L14544 | `theorem` | `DPTheory.Paper12.symm_opNorm_le_of_quadratic` |
| L14585 | `theorem` | `DPTheory.Paper12.entropicNeck_F0_inner_dissipative` |
| L14672 | `def` | `DPTheory.Paper12.entropicF0Hess` |
| L14689 | `theorem` | `DPTheory.Paper12.entropicNeck_F0_hessian_opNorm` |
| L14961 | `def` | `DPTheory.Paper12.entropicF1Hess` |
| L14977 | `theorem` | `DPTheory.Paper12.entropicNeck_perturbed_smoothness` |
| L15273 | `theorem` | `DPTheory.Paper12.entropicNeck_neck_energy_bounds` |
| L15368 | `theorem` | `DPTheory.Paper12.entropicNeck_basin_exponent_bound` |
| L15529 | `theorem` | `DPTheory.Paper12.entropicNeck_poincare_lsi_lower_bound` |
| L15595 | `theorem` | `DPTheory.Paper12.entropicNeck_tilt_energy_lower_bound` |
| L15670 | `theorem` | `DPTheory.Paper12.entropicNeck_stationary_D2_separation` |
| L15784 | `theorem` | `DPTheory.Paper12.entropicNeck_beats_strongly_convex_probRDP` |
| L15846 | `theorem` | `DPTheory.Paper12.integral_exp_neg_mul_norm_sq` |
| L15872 | `theorem` | `DPTheory.Paper12.lintegral_exp_neg_mul_norm_sq` |
| L15894 | `theorem` | `DPTheory.Paper12.chiSq_lower_tail_lintegral_le` |
| L16224 | `theorem` | `DPTheory.Paper12.mlr_lower_tail_le` |
| L16298 | `def` | `DPTheory.Paper12.reflectX` |
| L16302 | `theorem` | `DPTheory.Paper12.reflectX_measurable` |
| L16308 | `theorem` | `DPTheory.Paper12.reflectX_involutive` |
| L16311 | `def` | `DPTheory.Paper12.reflectXEquiv` |
| L16319 | `theorem` | `DPTheory.Paper12.entropicBaseVol_measurePreserving_reflectX` |
| L16360 | `theorem` | `DPTheory.Paper12.entropicBaseVol_lintegral_eq` |
| L16367 | `theorem` | `DPTheory.Paper12.entropicBaseVol_setLIntegral_x` |
| L16385 | `theorem` | `DPTheory.Paper12.entropicNeckGibbs_prob_and_symm` |
| L16583 | `theorem` | `DPTheory.Paper12.unitIntervalMeasure_isProbabilityMeasure` |
| L16595 | `theorem` | `DPTheory.Paper12.uniformCubeMeasure_isProbabilityMeasure` |
| L17063 | `theorem` | `DPTheory.Paper12.uniformCubeMeasure_satisfiesPoincare` |
| L17292 | `theorem` | `DPTheory.Paper12.entropicNeckGibbs0_neck_mass_le` |
| L17765 | `theorem` | `DPTheory.Paper12.entropicNeckGibbs0_poincare_lower_bound` |
| L17928 | `theorem` | `DPTheory.Paper12.entropicNeckGibbsPert_neck_avoidance` |
| L18222 | `theorem` | `DPTheory.Paper12.entropicNeckGibbsPert_odds_unconditional` |
| L18704 | `theorem` | `DPTheory.Paper12.entropicNeckGibbsPert_stationary_D2_unconditional` |
| L18730 | `theorem` | `DPTheory.Paper12.entropicNeckGibbsPert_beats_scBench_unconditional` |
| L18785 | `theorem` | `DPTheory.Paper12.symmBoolMeasure_isProbabilityMeasure` |
| L18793 | `theorem` | `DPTheory.Paper12.symmBoolMeasure_apply_true` |
| L18797 | `theorem` | `DPTheory.Paper12.symmBoolMeasure_apply_false` |
| L18801 | `theorem` | `DPTheory.Paper12.gaussian_pabiChainBound_of_sum_le` |
