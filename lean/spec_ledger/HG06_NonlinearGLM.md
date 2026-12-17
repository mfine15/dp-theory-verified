# Kernel SpecAudit Ledger: `HG06_NonlinearGLM.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/HG06_NonlinearGLM.lean` |
| Module | `DPTheory.Papers.HG06_NonlinearGLM` |
| SHA-256 | `86e281424b8855e052013c9a69b8eb89f6b690f90bc47429b335e93c22d81d61` |
| Line Count | 12,619 |
| Total Local Kernel Declarations | 910 |
| User-Visible Declarations | 531 (513 public, 18 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 0 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 142 / 142 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 4 |
| Negative-Control / Anti-Gaming Theorems | 2 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (143)

### `DPTheory.HG06.GLMRow` (`abbrev`, L211)

```lean
abbrev DPTheory.HG06.GLMRow :
ℕ → Type
:=
fun d => (Fin d → ℝ) × ℝ
```

### `DPTheory.HG06.Dataset` (`abbrev`, L214)

```lean
abbrev DPTheory.HG06.Dataset :
ℕ → ℕ → Type
:=
fun n d => Fin n → DPTheory.HG06.GLMRow d
```

### `DPTheory.HG06.RowReplaceAdj` (`def`, L217)

```lean
def DPTheory.HG06.RowReplaceAdj :
{n d : ℕ} → DPTheory.HG06.Dataset n d → DPTheory.HG06.Dataset n d → Prop
:=
fun {n d} D D' => D = D' ∨ ∃ p, ∀ (i : Fin n), i ≠ p → D i = D' i
```

### `DPTheory.HG06.outerProd` (`def`, L264)

```lean
def DPTheory.HG06.outerProd :
{d : ℕ} → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ
:=
fun {d} x => Matrix.vecMulVec x x
```

### `DPTheory.HG06.quadForm` (`def`, L268)

```lean
def DPTheory.HG06.quadForm :
{d : ℕ} → Matrix (Fin d) (Fin d) ℝ → (Fin d → ℝ) → ℝ
:=
fun {d} M v => v ⬝ᵥ M.mulVec v
```

### `DPTheory.HG06.psdLe` (`def`, L272)

```lean
def DPTheory.HG06.psdLe :
{d : ℕ} → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → Prop
:=
fun {d} A B => (B - A).PosSemidef
```

### `DPTheory.HG06.sqNorm` (`def`, L276)

```lean
def DPTheory.HG06.sqNorm :
{d : ℕ} → (Fin d → ℝ) → ℝ
:=
fun {d} v => v ⬝ᵥ v
```

### `DPTheory.HG06.eucNorm` (`def`, L280)

```lean
def DPTheory.HG06.eucNorm :
{d : ℕ} → (Fin d → ℝ) → ℝ
:=
fun {d} v => √(DPTheory.HG06.sqNorm v)
```

### `DPTheory.HG06.gNorm` (`def`, L284)

```lean
def DPTheory.HG06.gNorm :
{d : ℕ} → Matrix (Fin d) (Fin d) ℝ → (Fin d → ℝ) → ℝ
:=
fun {d} G v => √(DPTheory.HG06.quadForm G v)
```

### `DPTheory.HG06.pdSqrt` (`def`, L529)

```lean
def DPTheory.HG06.pdSqrt :
{d : ℕ} → (G : Matrix (Fin d) (Fin d) ℝ) → G.PosDef → Matrix (Fin d) (Fin d) ℝ
:=
fun {d} G hG =>
  have U := ↑⋯.eigenvectorUnitary;
  (U * Matrix.diagonal fun i => √(⋯.eigenvalues i)) * U.transpose
```

### `DPTheory.HG06.pdInvSqrt` (`def`, L535)

```lean
def DPTheory.HG06.pdInvSqrt :
{d : ℕ} → (G : Matrix (Fin d) (Fin d) ℝ) → G.PosDef → Matrix (Fin d) (Fin d) ℝ
:=
fun {d} G hG =>
  have U := ↑⋯.eigenvectorUnitary;
  (U * Matrix.diagonal fun i => (√(⋯.eigenvalues i))⁻¹) * U.transpose
```

### `DPTheory.HG06.nuclearNorm` (`def`, L916)

```lean
def DPTheory.HG06.nuclearNorm :
{d : ℕ} → (E : Matrix (Fin d) (Fin d) ℝ) → E.IsHermitian → ℝ
:=
fun {d} E hE => ∑ i, |hE.eigenvalues i|
```

### `DPTheory.HG06.gramSet` (`def`, L1029)

```lean
def DPTheory.HG06.gramSet :
{n d : ℕ} → DPTheory.HG06.Dataset n d → Finset (Fin n) → Matrix (Fin d) (Fin d) ℝ
:=
fun {n d} D S => ∑ i ∈ S, DPTheory.HG06.outerProd (D i).1
```

### `DPTheory.HG06.leverage` (`def`, L1069)

```lean
def DPTheory.HG06.leverage :
{n d : ℕ} → DPTheory.HG06.Dataset n d → Finset (Fin n) → Fin n → ℝ
:=
fun {n d} D S i => DPTheory.HG06.quadForm (DPTheory.HG06.gramSet D S)⁻¹ (D i).1
```

### `DPTheory.HG06.IsFeasible` (`def`, L1073)

```lean
def DPTheory.HG06.IsFeasible :
{n d : ℕ} → DPTheory.HG06.Dataset n d → ℝ → Finset (Fin n) → Prop
:=
fun {n d} D t S => (DPTheory.HG06.gramSet D S).PosDef ∧ ∀ i ∈ S, DPTheory.HG06.leverage D S i ≤ t
```

### `DPTheory.HG06.greatestFeasible` (`def`, L1100)

```lean
def DPTheory.HG06.greatestFeasible :
{n d : ℕ} → DPTheory.HG06.Dataset n d → ℝ → Finset (Fin n)
:=
fun {n d} D t =>
  have x := Classical.decPred (DPTheory.HG06.IsFeasible D t);
  (Finset.filter (DPTheory.HG06.IsFeasible D t) Finset.univ).biUnion id
```

### `DPTheory.HG06.ValidPeelRule` (`def`, L1160)

```lean
def DPTheory.HG06.ValidPeelRule :
{n d : ℕ} → DPTheory.HG06.Dataset n d → ℝ → (Finset (Fin n) → Option (Fin n)) → Prop
:=
fun {n d} D t rule =>
  ∀ (S : Finset (Fin n)),
    (DPTheory.HG06.gramSet D S).PosDef →
      match rule S with
      | some i => i ∈ S ∧ t < DPTheory.HG06.leverage D S i
      | none => ∀ i ∈ S, DPTheory.HG06.leverage D S i ≤ t
```

### `DPTheory.HG06.peelLoopFuel` (`def`, L1168)

```lean
def DPTheory.HG06.peelLoopFuel :
{n d : ℕ} →
  DPTheory.HG06.Dataset n d →
    (Finset (Fin n) → Option (Fin n)) → ℕ → Finset (Fin n) → Finset (Fin n)
:=
fun {n d} D rule x x_1 =>
  Nat.brecOn (motive := fun x => Finset (Fin n) → Finset (Fin n)) x
    (DPTheory.HG06.peelLoopFuel._f D rule) x_1
```

### `DPTheory.HG06.peelLoop` (`def`, L1180)

```lean
def DPTheory.HG06.peelLoop :
{n d : ℕ} → DPTheory.HG06.Dataset n d → (Finset (Fin n) → Option (Fin n)) → Finset (Fin n)
:=
fun {n d} D rule => DPTheory.HG06.peelLoopFuel D rule n Finset.univ
```

### `DPTheory.HG06.thresh` (`def`, L1241)

```lean
def DPTheory.HG06.thresh :
ℝ → ℕ → ℝ
:=
fun ℓ j => (8 / ℓ - ↑j)⁻¹
```

### `DPTheory.HG06.filterScore` (`def`, L1347)

```lean
def DPTheory.HG06.filterScore :
{n d : ℕ} → DPTheory.HG06.Dataset n d → ℝ → ℕ → ℕ
:=
fun {n d} D ℓ k =>
  min k
    ((Finset.range (k + 1)).inf' ⋯ fun j =>
      j + (n - (DPTheory.HG06.greatestFeasible D (DPTheory.HG06.thresh ℓ j)).card))
```

### `DPTheory.HG06.s1Score` (`def`, L1405)

```lean
def DPTheory.HG06.s1Score :
{n d : ℕ} → DPTheory.HG06.Dataset n d → ℝ → ℕ → ℝ
:=
fun {n d} D ℓ k => (↑k - ↑(DPTheory.HG06.filterScore D ℓ k)) / 2
```

### `DPTheory.HG06.avgWeight` (`def`, L1427)

```lean
def DPTheory.HG06.avgWeight :
{n d : ℕ} → DPTheory.HG06.Dataset n d → ℝ → ℕ → Fin n → ℝ
:=
fun {n d} D ℓ k i =>
  (↑k)⁻¹ *
    ∑ j ∈ Finset.Ico k (2 * k),
      if i ∈ DPTheory.HG06.greatestFeasible D (DPTheory.HG06.thresh ℓ j) then 1 else 0
```

### `DPTheory.HG06.weightedGram` (`def`, L1432)

```lean
def DPTheory.HG06.weightedGram :
{n d : ℕ} → DPTheory.HG06.Dataset n d → ℝ → ℕ → Matrix (Fin d) (Fin d) ℝ
:=
fun {n d} D ℓ k => ∑ i, DPTheory.HG06.avgWeight D ℓ k i • DPTheory.HG06.outerProd (D i).1
```

### `DPTheory.HG06.softMask` (`def`, L2004)

```lean
def DPTheory.HG06.softMask :
ℝ → ℝ → ℝ
:=
fun B t => min 1 (max 0 (4 * (B + 1 / 2 - |t|)))
```

### `DPTheory.HG06.maskedGram` (`def`, L2048)

```lean
def DPTheory.HG06.maskedGram :
{n d : ℕ} → DPTheory.HG06.Dataset n d → ℝ → ℕ → ℝ → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ
:=
fun {n d} D ℓ k B v =>
  ∑ i,
    (DPTheory.HG06.avgWeight D ℓ k i * DPTheory.HG06.softMask B ((D i).1 ⬝ᵥ v)) •
      DPTheory.HG06.outerProd (D i).1
```

### `DPTheory.HG06.rayleighH` (`def`, L2080)

```lean
def DPTheory.HG06.rayleighH :
{n d : ℕ} → DPTheory.HG06.Dataset n d → ℝ → ℕ → ℝ → (Fin d → ℝ) → ℝ
:=
fun {n d} D ℓ k B v =>
  if (DPTheory.HG06.weightedGram D ℓ k).PosDef ∧ 0 < d then
    sInf
      {r |
        ∃ u,
          u ≠ 0 ∧
            r =
              DPTheory.HG06.quadForm (DPTheory.HG06.maskedGram D ℓ k B v) u /
                DPTheory.HG06.quadForm (DPTheory.HG06.weightedGram D ℓ k) u}
  else 0
```

### `DPTheory.HG06.LinkSpec` (`structure`, L2438)

```lean
structure DPTheory.HG06.LinkSpec : (ℝ → ℝ) → ℝ → ℝ → ℝ → Prop where
  .f_zero : ∀ {f : ℝ → ℝ} {B μ M : ℝ}, DPTheory.HG06.LinkSpec f B μ M → f 0 = 0
  .f_mono : ∀ {f : ℝ → ℝ} {B μ M : ℝ}, DPTheory.HG06.LinkSpec f B μ M → Monotone f
  .f_lip : ∀ {f : ℝ → ℝ} {B μ M : ℝ}, DPTheory.HG06.LinkSpec f B μ M → ∀ (s t : ℝ), |f s - f t| ≤ |s - t|
  .B_nonneg : ∀ {f : ℝ → ℝ} {B μ M : ℝ}, DPTheory.HG06.LinkSpec f B μ M → 0 ≤ B
  .μ_pos : ∀ {f : ℝ → ℝ} {B μ M : ℝ}, DPTheory.HG06.LinkSpec f B μ M → 0 < μ
  .μ_le_one : ∀ {f : ℝ → ℝ} {B μ M : ℝ}, DPTheory.HG06.LinkSpec f B μ M → μ ≤ 1
  .secant_lower : ∀ {f : ℝ → ℝ} {B μ M : ℝ},
  DPTheory.HG06.LinkSpec f B μ M →
    ∀ (s t : ℝ), |s| ≤ B + 1 → |t| ≤ B + 1 → s ≤ t → μ * (t - s) ≤ f t - f s
  .M_ge_one : ∀ {f : ℝ → ℝ} {B μ M : ℝ}, DPTheory.HG06.LinkSpec f B μ M → 1 ≤ M
  .M_ge_window : ∀ {f : ℝ → ℝ} {B μ M : ℝ}, DPTheory.HG06.LinkSpec f B μ M → ∀ (t : ℝ), |t| ≤ B + 1 → |f t| ≤ M
```

### `DPTheory.HG06.clip` (`def`, L2452)

```lean
def DPTheory.HG06.clip :
ℝ → ℝ → ℝ
:=
fun M t => max (-M) (min M t)
```

### `DPTheory.HG06.gradF` (`def`, L2515)

```lean
def DPTheory.HG06.gradF :
{n d : ℕ} → DPTheory.HG06.Dataset n d → ℝ → ℕ → ℝ → (ℝ → ℝ) → (Fin d → ℝ) → Fin d → ℝ
:=
fun {n d} D ℓ k M f v =>
  ∑ i,
      (DPTheory.HG06.avgWeight D ℓ k i *
          (DPTheory.HG06.clip M (f ((D i).1 ⬝ᵥ v)) - DPTheory.HG06.clip M (D i).2)) •
        (D i).1 +
    (↑n)⁻¹ • (DPTheory.HG06.weightedGram D ℓ k).mulVec v
```

### `DPTheory.HG06.solverStep` (`def`, L2547)

```lean
def DPTheory.HG06.solverStep :
{n d : ℕ} → DPTheory.HG06.Dataset n d → ℝ → ℕ → ℝ → (ℝ → ℝ) → (Fin d → ℝ) → Fin d → ℝ
:=
fun {n d} D ℓ k M f v =>
  v - (1 / 2) • (DPTheory.HG06.weightedGram D ℓ k)⁻¹.mulVec (DPTheory.HG06.gradF D ℓ k M f v)
```

### `DPTheory.HG06.exactMinimizer` (`def`, L2855)

```lean
def DPTheory.HG06.exactMinimizer :
{n d : ℕ} → DPTheory.HG06.Dataset n d → ℝ → ℕ → ℝ → (ℝ → ℝ) → Fin d → ℝ
:=
fun {n d} D ℓ k M f =>
  if h : ∃ b, DPTheory.HG06.gradF D ℓ k M f b = 0 then Classical.choose h else 0
```

### `DPTheory.HG06.safetyScore` (`def`, L3470)

```lean
def DPTheory.HG06.safetyScore :
{n d : ℕ} → DPTheory.HG06.Dataset n d → ℝ → ℕ → ℝ → ℝ → (DPTheory.HG06.Dataset n d → ℝ) → ℝ
:=
fun {n d} D ℓ k M μ hBar =>
  if DPTheory.HG06.filterScore D ℓ k = k then 0
  else min (DPTheory.HG06.s1Score D ℓ k) (max 0 (hBar D - 1 / 6) / (1024 * M * ℓ / μ))
```

### `DPTheory.HG06.stdGaussian` (`def`, L3626)

```lean
def DPTheory.HG06.stdGaussian :
(d : ℕ) → MeasureTheory.Measure (Fin d → ℝ)
:=
fun d => MeasureTheory.Measure.pi fun x => ProbabilityTheory.gaussianReal 0 1
```

### `DPTheory.HG06.gaussianRelease` (`def`, L4002)

```lean
def DPTheory.HG06.gaussianRelease :
{d : ℕ} →
  (Fin d → ℝ) → (G : Matrix (Fin d) (Fin d) ℝ) → G.PosDef → ℝ → MeasureTheory.Measure (Fin d → ℝ)
:=
fun {d} bBar G hG τ =>
  MeasureTheory.Measure.map (fun z => bBar + τ • (DPTheory.HG06.pdInvSqrt G hG).mulVec z)
    (DPTheory.HG06.stdGaussian d)
```

### `DPTheory.HG06.gateThreshold` (`def`, L4466)

```lean
def DPTheory.HG06.gateThreshold :
ℝ → ℝ → ℝ
:=
fun D_param ε => 1 + 2 * D_param / ε
```

### `DPTheory.HG06.laplaceTailProb` (`def`, L4470)

```lean
def DPTheory.HG06.laplaceTailProb :
ℝ → ℝ → ℝ
:=
fun b x => if x ≤ 0 then 1 / 2 * Real.exp (x / b) else 1 - 1 / 2 * Real.exp (-x / b)
```

### `DPTheory.HG06.gatePassProb` (`def`, L4558)

```lean
def DPTheory.HG06.gatePassProb :
ℝ → ℝ → ℝ → ℝ
:=
fun ε D_param s =>
  if s ≤ 0 then 0
  else DPTheory.HG06.laplaceTailProb (2 / ε) (s - DPTheory.HG06.gateThreshold D_param ε)
```

### `DPTheory.HG06.GLMOutput` (`abbrev`, L4593)

```lean
abbrev DPTheory.HG06.GLMOutput :
ℕ → Type
:=
fun d => Unit ⊕ (Fin d → ℝ)
```

### `DPTheory.HG06.glmMechanism` (`def`, L4597)

```lean
def DPTheory.HG06.glmMechanism :
{n d : ℕ} →
  ℝ →
    ℕ →
      ℝ →
        ℝ →
          ℝ →
            ℝ →
              ℝ →
                (DPTheory.HG06.Dataset n d → Fin d → ℝ) →
                  (DPTheory.HG06.Dataset n d → ℝ) →
                    DPTheory.HG06.Dataset n d → MeasureTheory.Measure (DPTheory.HG06.GLMOutput d)
:=
fun {n d} ℓ k M μ ε D_param τ bBar hBar D =>
  if h :
      (DPTheory.HG06.weightedGram D ℓ k).PosDef ∧ 0 < DPTheory.HG06.safetyScore D ℓ k M μ hBar then
    have p := DPTheory.HG06.gatePassProb ε D_param (DPTheory.HG06.safetyScore D ℓ k M μ hBar);
    ENNReal.ofReal (1 - p) • MeasureTheory.Measure.dirac (Sum.inl ()) +
      ENNReal.ofReal p •
        MeasureTheory.Measure.map Sum.inr
          (DPTheory.HG06.gaussianRelease (bBar D) (DPTheory.HG06.weightedGram D ℓ k) ⋯ τ)
  else MeasureTheory.Measure.dirac (Sum.inl ())
```

### `DPTheory.HG06.solverIter` (`def`, L4910)

```lean
def DPTheory.HG06.solverIter :
{n d : ℕ} → DPTheory.HG06.Dataset n d → ℝ → ℕ → ℝ → (ℝ → ℝ) → ℕ → (Fin d → ℝ) → Fin d → ℝ
:=
fun {n d} D ℓ k M f x x_1 =>
  Nat.brecOn (motive := fun x => (Fin d → ℝ) → Fin d → ℝ) x (DPTheory.HG06.solverIter._f D ℓ k M f)
    x_1
```

### `DPTheory.HG06.transformDataset` (`def`, L5118)

```lean
def DPTheory.HG06.transformDataset :
{n d : ℕ} → Matrix (Fin d) (Fin d) ℝ → DPTheory.HG06.Dataset n d → DPTheory.HG06.Dataset n d
:=
fun {n d} A D i => (A.mulVec (D i).1, (D i).2)
```

### `DPTheory.HG06.GoodDesignEvent` (`structure`, L5553)

```lean
structure DPTheory.HG06.GoodDesignEvent : {n d : ℕ} →
  DPTheory.HG06.Dataset n d →
    Matrix (Fin d) (Fin d) ℝ → (Fin d → ℝ) → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → (ℝ → ℝ) → Prop where
  .gram_lower : ∀ {n d : ℕ} {D : DPTheory.HG06.Dataset n d} {Sig : Matrix (Fin d) (Fin d) ℝ} {θ_star : Fin d → ℝ}
  {B K U q₀ M a ℓ : ℝ} {k : ℕ} {f : ℝ → ℝ},
  DPTheory.HG06.GoodDesignEvent D Sig θ_star B K U q₀ M a ℓ k f →
    DPTheory.HG06.psdLe ((3 / 4) • Sig) ((↑n)⁻¹ • DPTheory.HG06.gramSet D Finset.univ)
  .gram_upper : ∀ {n d : ℕ} {D : DPTheory.HG06.Dataset n d} {Sig : Matrix (Fin d) (Fin d) ℝ} {θ_star : Fin d → ℝ}
  {B K U q₀ M a ℓ : ℝ} {k : ℕ} {f : ℝ → ℝ},
  DPTheory.HG06.GoodDesignEvent D Sig θ_star B K U q₀ M a ℓ k f →
    DPTheory.HG06.psdLe ((↑n)⁻¹ • DPTheory.HG06.gramSet D Finset.univ) ((5 / 4) • Sig)
  .window_gram_lower : ∀ {n d : ℕ} {D : DPTheory.HG06.Dataset n d} {Sig : Matrix (Fin d) (Fin d) ℝ} {θ_star : Fin d → ℝ}
  {B K U q₀ M a ℓ : ℝ} {k : ℕ} {f : ℝ → ℝ},
  DPTheory.HG06.GoodDesignEvent D Sig θ_star B K U q₀ M a ℓ k f →
    DPTheory.HG06.psdLe ((1 / 2) • Sig)
      ((↑n)⁻¹ • DPTheory.HG06.gramSet D {i | |(D i).1 ⬝ᵥ θ_star| ≤ B})
  .subset_gram_upper : ∀ {n d : ℕ} {D : DPTheory.HG06.Dataset n d} {Sig : Matrix (Fin d) (Fin d) ℝ} {θ_star : Fin d → ℝ}
  {B K U q₀ M a ℓ : ℝ} {k : ℕ} {f : ℝ → ℝ},
  DPTheory.HG06.GoodDesignEvent D Sig θ_star B K U q₀ M a ℓ k f →
    ∀ (T : Finset (Fin n)),
      ↑T.card ≤ q₀ * ↑n → DPTheory.HG06.psdLe ((↑n)⁻¹ • DPTheory.HG06.gramSet D T) ((1 / 8) • Sig)
  .max_leverage : ∀ {n d : ℕ} {D : DPTheory.HG06.Dataset n d} {Sig : Matrix (Fin d) (Fin d) ℝ} {θ_star : Fin d → ℝ}
  {B K U q₀ M a ℓ : ℝ} {k : ℕ} {f : ℝ → ℝ},
  DPTheory.HG06.GoodDesignEvent D Sig θ_star B K U q₀ M a ℓ k f →
    ∀ (i : Fin n), DPTheory.HG06.quadForm Sig⁻¹ (D i).1 ≤ 8 * K ^ 2 * U
  .grad_at_truth : ∀ {n d : ℕ} {D : DPTheory.HG06.Dataset n d} {Sig : Matrix (Fin d) (Fin d) ℝ} {θ_star : Fin d → ℝ}
  {B K U q₀ M a ℓ : ℝ} {k : ℕ} {f : ℝ → ℝ},
  DPTheory.HG06.GoodDesignEvent D Sig θ_star B K U q₀ M a ℓ k f →
    DPTheory.HG06.gNorm Sig⁻¹ ((↑n)⁻¹ • DPTheory.HG06.gradF D ℓ k M f θ_star) ≤ a
```

### `DPTheory.HG06.pubD` (`def`, L6241)

```lean
def DPTheory.HG06.pubD :
ℝ → ℝ
:=
fun δ => ↑⌈Real.log (16 / δ) / Real.log 2⌉₊
```

### `DPTheory.HG06.pubH` (`def`, L6245)

```lean
def DPTheory.HG06.pubH :
ℝ → ℝ
:=
fun β => ↑⌈Real.log (64 / β) / Real.log 2⌉₊
```

### `DPTheory.HG06.pubJ` (`def`, L6249)

```lean
def DPTheory.HG06.pubJ :
ℕ → ℝ → ℝ
:=
fun n β => ↑⌈Real.log (64 * ↑n / β) / Real.log 2⌉₊
```

### `DPTheory.HG06.pubV` (`def`, L6253)

```lean
def DPTheory.HG06.pubV :
ℕ → ℝ → ℝ
:=
fun d β => 3 * ↑d + DPTheory.HG06.pubH β
```

### `DPTheory.HG06.pubU` (`def`, L6256)

```lean
def DPTheory.HG06.pubU :
ℕ → ℕ → ℝ → ℝ
:=
fun n d β => 3 * ↑d + DPTheory.HG06.pubJ n β
```

### `DPTheory.HG06.pubK` (`def`, L6259)

```lean
def DPTheory.HG06.pubK :
ℝ → ℝ → ℝ → ℕ
:=
fun ε δ β => ⌈2 + 4 * (DPTheory.HG06.pubD δ + DPTheory.HG06.pubH β) / ε⌉₊
```

### `DPTheory.HG06.pubEll` (`def`, L6263)

```lean
def DPTheory.HG06.pubEll :
ℕ → ℕ → ℝ → ℝ → ℝ
:=
fun n d K β => 128 * K ^ 2 * DPTheory.HG06.pubU n d β / ↑n
```

### `DPTheory.HG06.pubQ0` (`def`, L6267)

```lean
def DPTheory.HG06.pubQ0 :
ℝ → ℝ
:=
fun K => 1 / (65536 * K ^ 4)
```

### `DPTheory.HG06.pubR0` (`def`, L6270)

```lean
def DPTheory.HG06.pubR0 :
ℝ → ℝ
:=
fun K => √(DPTheory.HG06.pubQ0 K) / 5
```

### `DPTheory.HG06.pubA` (`def`, L6273)

```lean
def DPTheory.HG06.pubA :
ℕ → ℕ → ℝ → ℝ → ℝ
:=
fun n d Γ β => 4 * √(DPTheory.HG06.pubV d β / ↑n) + 2 * Γ / ↑n
```

### `DPTheory.HG06.pubTau` (`def`, L6277)

```lean
def DPTheory.HG06.pubTau :
ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
:=
fun n d K μ M ε δ β => 6400 * M * √(DPTheory.HG06.pubEll n d K β * DPTheory.HG06.pubD δ) / (μ * ε)
```

### `DPTheory.HG06.solverSteps` (`def`, L6281)

```lean
def DPTheory.HG06.solverSteps :
ℕ → ℝ → ℕ
:=
fun n M => ⌈2 * ↑n * Real.log (4 * M * ↑n ^ 4)⌉₊
```

### `DPTheory.HG06.concreteBBar` (`def`, L6285)

```lean
def DPTheory.HG06.concreteBBar :
{n d : ℕ} → DPTheory.HG06.Dataset n d → ℝ → ℕ → ℝ → (ℝ → ℝ) → Fin d → ℝ
:=
fun {n d} D ℓ k M f => DPTheory.HG06.solverIter D ℓ k M f (DPTheory.HG06.solverSteps n M) 0
```

### `DPTheory.HG06.concreteHBar` (`def`, L6290)

```lean
def DPTheory.HG06.concreteHBar :
{n d : ℕ} → DPTheory.HG06.Dataset n d → ℝ → ℕ → ℝ → ℝ → (ℝ → ℝ) → ℝ
:=
fun {n d} D ℓ k B M f => DPTheory.HG06.rayleighH D ℓ k B (DPTheory.HG06.concreteBBar D ℓ k M f)
```

### `DPTheory.HG06.PublicChecksPassed` (`def`, L6295)

```lean
def DPTheory.HG06.PublicChecksPassed :
ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop
:=
fun n d B μ M K Γ ε δ β =>
  1 ≤ n ∧
    1 ≤ d ∧
      0 < ε ∧
        ε ≤ 1 ∧
          0 < δ ∧
            δ < 1 ∧
              0 < β ∧
                β ≤ 1 / 4 ∧
                  1 ≤ K ∧
                    0 ≤ Γ ∧
                      0 < μ ∧
                        μ ≤ 1 ∧
                          1 ≤ M ∧
                            (B + 1) / √↑n ≤ M ∧
                              16384 * K ^ 4 * DPTheory.HG06.pubV d β ≤ ↑n ∧
                                DPTheory.HG06.pubA n d Γ β ≤ μ * DPTheory.HG06.pubR0 K / 8 ∧
                                  ↑(DPTheory.HG06.pubK ε δ β) * M * DPTheory.HG06.pubEll n d K β /
                                      μ ≤
                                    1 / 4096
```

### `DPTheory.HG06.wrappedGLMMechanism` (`def`, L6306)

```lean
def DPTheory.HG06.wrappedGLMMechanism :
{n d : ℕ} →
  ℝ →
    ℝ →
      ℝ →
        ℝ →
          ℝ →
            ℝ →
              ℝ →
                ℝ →
                  (ℝ → ℝ) →
                    DPTheory.HG06.Dataset n d → MeasureTheory.Measure (DPTheory.HG06.GLMOutput d)
:=
fun {n d} B μ M K Γ ε δ β f D =>
  if DPTheory.HG06.PublicChecksPassed n d B μ M K Γ ε δ β then
    DPTheory.HG06.glmMechanism (DPTheory.HG06.pubEll n d K β) (DPTheory.HG06.pubK ε δ β) M μ ε
      (DPTheory.HG06.pubD δ) (DPTheory.HG06.pubTau n d K μ M ε δ β)
      (fun X =>
        DPTheory.HG06.concreteBBar X (DPTheory.HG06.pubEll n d K β) (DPTheory.HG06.pubK ε δ β) M f)
      (fun X =>
        DPTheory.HG06.concreteHBar X (DPTheory.HG06.pubEll n d K β) (DPTheory.HG06.pubK ε δ β) B M
          f)
      D
  else MeasureTheory.Measure.dirac (Sum.inl ())
```

### `DPTheory.HG06.sampleConstBase` (`def`, L6851)

```lean
def DPTheory.HG06.sampleConstBase :
ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
:=
fun K M μ Γ B =>
  3 * 10 ^ 10 * K ^ 4 / μ ^ 2 + 40960 * K ^ 2 * Γ / μ + 3 * 10 ^ 7 * K ^ 2 * M / μ + (B + 1) ^ 2
```

### `DPTheory.HG06.headlineLogFactor` (`def`, L6856)

```lean
def DPTheory.HG06.headlineLogFactor :
ℕ → ℝ → ℝ → ℝ → ℝ → ℝ
:=
fun d α ε δ β => max 1 (Real.log (128 * ↑d / (α * ε * δ * β)))
```

### `DPTheory.HG06.effectiveLogFactor` (`def`, L6860)

```lean
def DPTheory.HG06.effectiveLogFactor :
ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
:=
fun d K M μ Γ B α ε δ β =>
  (4 * Real.log (256 * DPTheory.HG06.sampleConstBase K M μ Γ B) + 36) *
    DPTheory.HG06.headlineLogFactor d α ε δ β
```

### `DPTheory.HG06.requiredSampleSize` (`def`, L6864)

```lean
def DPTheory.HG06.requiredSampleSize :
ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ
:=
fun d K M μ Γ B α ε δ β =>
  ⌈DPTheory.HG06.sampleConstBase K M μ Γ B * (↑d / α ^ 2 + ↑d / (α * ε)) *
      DPTheory.HG06.effectiveLogFactor d K M μ Γ B α ε δ β ^ 2⌉₊
```

### `DPTheory.HG06.IsOrthProjector` (`def`, L7210)

```lean
def DPTheory.HG06.IsOrthProjector :
{d : ℕ} → Matrix (Fin d) (Fin d) ℝ → ℕ → Prop
:=
fun {d} P r => P.IsHermitian ∧ P * P = P ∧ P.trace = ↑r
```

### `DPTheory.HG06.spikedCov` (`def`, L7214)

```lean
def DPTheory.HG06.spikedCov :
{d : ℕ} → Matrix (Fin d) (Fin d) ℝ → ℝ → Matrix (Fin d) (Fin d) ℝ
:=
fun {d} P s => 1 + (s - 1) • P
```

### `DPTheory.HG06.topProjector` (`def`, L7351)

```lean
def DPTheory.HG06.topProjector :
{d : ℕ} → (M : Matrix (Fin d) (Fin d) ℝ) → M.PosDef → ℕ → Matrix (Fin d) (Fin d) ℝ
:=
fun {d} M hM r =>
  have e := Fintype.equivOfCardEq ⋯;
  have U := ↑⋯.eigenvectorUnitary;
  have idxTop := Finset.map e.toEmbedding {k | ↑k < r};
  ∑ j ∈ idxTop, DPTheory.HG06.outerProd fun l => U l j
```

### `DPTheory.HG06.PrecondSuccess` (`def`, L7864)

```lean
def DPTheory.HG06.PrecondSuccess :
{d : ℕ} → Matrix (Fin d) (Fin d) ℝ → ℝ → Matrix (Fin d) (Fin d) ℝ → Prop
:=
fun {d} P C T =>
  T.det ≠ 0 ∧
    ∃ a,
      0 < a ∧
        DPTheory.HG06.psdLe ((1 / (a * C)) • 1)
            (T * DPTheory.HG06.spikedCov P (16 * C) * T.transpose) ∧
          DPTheory.HG06.psdLe (T * DPTheory.HG06.spikedCov P (16 * C) * T.transpose) ((1 / a) • 1)
```

### `DPTheory.HG06.IsTopProjector` (`def`, L7872)

```lean
def DPTheory.HG06.IsTopProjector :
{d : ℕ} → (M : Matrix (Fin d) (Fin d) ℝ) → M.PosDef → ℕ → Matrix (Fin d) (Fin d) ℝ → Prop
:=
fun {d} M hM r Q =>
  DPTheory.HG06.IsOrthProjector Q r ∧
    ∀ (h : r - 1 < Fintype.card (Fin d)), DPTheory.HG06.psdLe (⋯.eigenvalues₀ ⟨r - 1, h⟩ • Q) M
```

### `DPTheory.HG06.SpikedGaussianScoreAssumptions` (`structure`, L8079)

```lean
structure DPTheory.HG06.SpikedGaussianScoreAssumptions : {Ω_exp : Type u_1} →
  {X : Type u_2} →
    [inst : MeasurableSpace Ω_exp] →
      MeasureTheory.Measure Ω_exp →
        {d n : ℕ} →
          ℕ →
            ℝ →
              (Ω_exp → Matrix (Fin d) (Fin d) ℝ) →
                (Ω_exp → Fin n → X) →
                  (Ω_exp → Fin n → X) →
                    ((Fin n → X) → MeasureTheory.Measure (Matrix (Fin d) (Fin d) ℝ)) →
                      (Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) →
                        (Fin n → Ω_exp → Matrix (Fin d) (Fin d) ℝ → ℝ) → (Fin n → Ω_exp → ℝ) → Prop where
  .score_meas : ∀ {Ω_exp : Type u_1} {X : Type u_2} [inst : MeasurableSpace Ω_exp]
  {μ_exp : MeasureTheory.Measure Ω_exp} {d n r : ℕ} {C : ℝ}
  {P_rand : Ω_exp → Matrix (Fin d) (Fin d) ℝ} {D_rand X'_rand : Ω_exp → Fin n → X}
  {M : (Fin n → X) → MeasureTheory.Measure (Matrix (Fin d) (Fin d) ℝ)}
  {Q_map : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
  {score : Fin n → Ω_exp → Matrix (Fin d) (Fin d) ℝ → ℝ} {env : Fin n → Ω_exp → ℝ},
  DPTheory.HG06.SpikedGaussianScoreAssumptions μ_exp r C P_rand D_rand X'_rand M Q_map score env →
    ∀ (i : Fin n) (ω : Ω_exp), Measurable fun T => score i ω (Q_map T)
  .env_nonneg : ∀ {Ω_exp : Type u_1} {X : Type u_2} [inst : MeasurableSpace Ω_exp]
  {μ_exp : MeasureTheory.Measure Ω_exp} {d n r : ℕ} {C : ℝ}
  {P_rand : Ω_exp → Matrix (Fin d) (Fin d) ℝ} {D_rand X'_rand : Ω_exp → Fin n → X}
  {M : (Fin n → X) → MeasureTheory.Measure (Matrix (Fin d) (Fin d) ℝ)}
  {Q_map : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
  {score : Fin n → Ω_exp → Matrix (Fin d) (Fin d) ℝ → ℝ} {env : Fin n → Ω_exp → ℝ},
  DPTheory.HG06.SpikedGaussianScoreAssumptions μ_exp r C P_rand D_rand X'_rand M Q_map score env →
    ∀ (i : Fin n) (ω : Ω_exp), 0 ≤ env i ω
  .score_le_env : ∀ {Ω_exp : Type u_1} {X : Type u_2} [inst : MeasurableSpace Ω_exp]
  {μ_exp : MeasureTheory.Measure Ω_exp} {d n r : ℕ} {C : ℝ}
  {P_rand : Ω_exp → Matrix (Fin d) (Fin d) ℝ} {D_rand X'_rand : Ω_exp → Fin n → X}
  {M : (Fin n → X) → MeasureTheory.Measure (Matrix (Fin d) (Fin d) ℝ)}
  {Q_map : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
  {score : Fin n → Ω_exp → Matrix (Fin d) (Fin d) ℝ → ℝ} {env : Fin n → Ω_exp → ℝ},
  DPTheory.HG06.SpikedGaussianScoreAssumptions μ_exp r C P_rand D_rand X'_rand M Q_map score env →
    ∀ (i : Fin n) (ω : Ω_exp) (T : Matrix (Fin d) (Fin d) ℝ), |score i ω (Q_map T)| ≤ env i ω
  .int_score_orig : ∀ {Ω_exp : Type u_1} {X : Type u_2} [inst : MeasurableSpace Ω_exp]
  {μ_exp : MeasureTheory.Measure Ω_exp} {d n r : ℕ} {C : ℝ}
  {P_rand : Ω_exp → Matrix (Fin d) (Fin d) ℝ} {D_rand X'_rand : Ω_exp → Fin n → X}
  {M : (Fin n → X) → MeasureTheory.Measure (Matrix (Fin d) (Fin d) ℝ)}
  {Q_map : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
  {score : Fin n → Ω_exp → Matrix (Fin d) (Fin d) ℝ → ℝ} {env : Fin n → Ω_exp → ℝ},
  DPTheory.HG06.SpikedGaussianScoreAssumptions μ_exp r C P_rand D_rand X'_rand M Q_map score env →
    ∀ (i : Fin n),
      MeasureTheory.Integrable
        (fun ω => ∫ (T : Matrix (Fin d) (Fin d) ℝ), score i ω (Q_map T) ∂M (D_rand ω)) μ_exp
  .int_score_repl : ∀ {Ω_exp : Type u_1} {X : Type u_2} [inst : MeasurableSpace Ω_exp]
  {μ_exp : MeasureTheory.Measure Ω_exp} {d n r : ℕ} {C : ℝ}
  {P_rand : Ω_exp → Matrix (Fin d) (Fin d) ℝ} {D_rand X'_rand : Ω_exp → Fin n → X}
  {M : (Fin n → X) → MeasureTheory.Measure (Matrix (Fin d) (Fin d) ℝ)}
  {Q_map : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
  {score : Fin n → Ω_exp → Matrix (Fin d) (Fin d) ℝ → ℝ} {env : Fin n → Ω_exp → ℝ},
  DPTheory.HG06.SpikedGaussianScoreAssumptions μ_exp r C P_rand D_rand X'_rand M Q_map score env →
    ∀ (i : Fin n),
      MeasureTheory.Integrable
        (fun ω =>
          ∫ (T : Matrix (Fin d) (Fin d) ℝ),
            score i ω (Q_map T) ∂M (Function.update (D_rand ω) i (X'_rand ω i)))
        μ_exp
  .int_abs_repl : ∀ {Ω_exp : Type u_1} {X : Type u_2} [inst : MeasurableSpace Ω_exp]
  {μ_exp : MeasureTheory.Measure Ω_exp} {d n r : ℕ} {C : ℝ}
  {P_rand : Ω_exp → Matrix (Fin d) (Fin d) ℝ} {D_rand X'_rand : Ω_exp → Fin n → X}
  {M : (Fin n → X) → MeasureTheory.Measure (Matrix (Fin d) (Fin d) ℝ)}
  {Q_map : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
  {score : Fin n → Ω_exp → Matrix (Fin d) (Fin d) ℝ → ℝ} {env : Fin n → Ω_exp → ℝ},
  DPTheory.HG06.SpikedGaussianScoreAssumptions μ_exp r C P_rand D_rand X'_rand M Q_map score env →
    ∀ (i : Fin n),
      MeasureTheory.Integrable
        (fun ω =>
          ∫ (T : Matrix (Fin d) (Fin d) ℝ),
            |score i ω (Q_map T)| ∂M (Function.update (D_rand ω) i (X'_rand ω i)))
        μ_exp
  .int_env : ∀ {Ω_exp : Type u_1} {X : Type u_2} [inst : MeasurableSpace Ω_exp]
  {μ_exp : MeasureTheory.Measure Ω_exp} {d n r : ℕ} {C : ℝ}
  {P_rand : Ω_exp → Matrix (Fin d) (Fin d) ℝ} {D_rand X'_rand : Ω_exp → Fin n → X}
  {M : (Fin n → X) → MeasureTheory.Measure (Matrix (Fin d) (Fin d) ℝ)}
  {Q_map : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
  {score : Fin n → Ω_exp → Matrix (Fin d) (Fin d) ℝ → ℝ} {env : Fin n → Ω_exp → ℝ},
  DPTheory.HG06.SpikedGaussianScoreAssumptions μ_exp r C P_rand D_rand X'_rand M Q_map score env →
    ∀ (i : Fin n), MeasureTheory.Integrable (fun ω => env i ω) μ_exp
  .int_overlap : ∀ {Ω_exp : Type u_1} {X : Type u_2} [inst : MeasurableSpace Ω_exp]
  {μ_exp : MeasureTheory.Measure Ω_exp} {d n r : ℕ} {C : ℝ}
  {P_rand : Ω_exp → Matrix (Fin d) (Fin d) ℝ} {D_rand X'_rand : Ω_exp → Fin n → X}
  {M : (Fin n → X) → MeasureTheory.Measure (Matrix (Fin d) (Fin d) ℝ)}
  {Q_map : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
  {score : Fin n → Ω_exp → Matrix (Fin d) (Fin d) ℝ → ℝ} {env : Fin n → Ω_exp → ℝ},
  DPTheory.HG06.SpikedGaussianScoreAssumptions μ_exp r C P_rand D_rand X'_rand M Q_map score env →
    MeasureTheory.Integrable
      (fun ω => ∫ (T : Matrix (Fin d) (Fin d) ℝ), (P_rand ω * Q_map T).trace ∂M (D_rand ω)) μ_exp
  .stein_identity : ∀ {Ω_exp : Type u_1} {X : Type u_2} [inst : MeasurableSpace Ω_exp]
  {μ_exp : MeasureTheory.Measure Ω_exp} {d n r : ℕ} {C : ℝ}
  {P_rand : Ω_exp → Matrix (Fin d) (Fin d) ℝ} {D_rand X'_rand : Ω_exp → Fin n → X}
  {M : (Fin n → X) → MeasureTheory.Measure (Matrix (Fin d) (Fin d) ℝ)}
  {Q_map : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
  {score : Fin n → Ω_exp → Matrix (Fin d) (Fin d) ℝ → ℝ} {env : Fin n → Ω_exp → ℝ},
  DPTheory.HG06.SpikedGaussianScoreAssumptions μ_exp r C P_rand D_rand X'_rand M Q_map score env →
    ↑d *
        (∫ (ω : Ω_exp),
            ∫ (T : Matrix (Fin d) (Fin d) ℝ), (P_rand ω * Q_map T).trace ∂M (D_rand ω) ∂μ_exp -
          ↑r ^ 2 / ↑d) =
      ∑ i, ∫ (ω : Ω_exp), ∫ (T : Matrix (Fin d) (Fin d) ℝ), score i ω (Q_map T) ∂M (D_rand ω) ∂μ_exp
  .repl_mean_zero : ∀ {Ω_exp : Type u_1} {X : Type u_2} [inst : MeasurableSpace Ω_exp]
  {μ_exp : MeasureTheory.Measure Ω_exp} {d n r : ℕ} {C : ℝ}
  {P_rand : Ω_exp → Matrix (Fin d) (Fin d) ℝ} {D_rand X'_rand : Ω_exp → Fin n → X}
  {M : (Fin n → X) → MeasureTheory.Measure (Matrix (Fin d) (Fin d) ℝ)}
  {Q_map : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
  {score : Fin n → Ω_exp → Matrix (Fin d) (Fin d) ℝ → ℝ} {env : Fin n → Ω_exp → ℝ},
  DPTheory.HG06.SpikedGaussianScoreAssumptions μ_exp r C P_rand D_rand X'_rand M Q_map score env →
    ∀ (i : Fin n),
      ∫ (ω : Ω_exp),
          ∫ (T : Matrix (Fin d) (Fin d) ℝ),
            score i ω (Q_map T) ∂M (Function.update (D_rand ω) i (X'_rand ω i)) ∂μ_exp =
        0
  .repl_abs_moment : ∀ {Ω_exp : Type u_1} {X : Type u_2} [inst : MeasurableSpace Ω_exp]
  {μ_exp : MeasureTheory.Measure Ω_exp} {d n r : ℕ} {C : ℝ}
  {P_rand : Ω_exp → Matrix (Fin d) (Fin d) ℝ} {D_rand X'_rand : Ω_exp → Fin n → X}
  {M : (Fin n → X) → MeasureTheory.Measure (Matrix (Fin d) (Fin d) ℝ)}
  {Q_map : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
  {score : Fin n → Ω_exp → Matrix (Fin d) (Fin d) ℝ → ℝ} {env : Fin n → Ω_exp → ℝ},
  DPTheory.HG06.SpikedGaussianScoreAssumptions μ_exp r C P_rand D_rand X'_rand M Q_map score env →
    ∀ (i : Fin n),
      ∫ (ω : Ω_exp),
          ∫ (T : Matrix (Fin d) (Fin d) ℝ),
            |score i ω (Q_map T)| ∂M (Function.update (D_rand ω) i (X'_rand ω i)) ∂μ_exp ≤
        (16 * C - 1) / √(16 * C) * √↑r
  .env_moment : ∀ {Ω_exp : Type u_1} {X : Type u_2} [inst : MeasurableSpace Ω_exp]
  {μ_exp : MeasureTheory.Measure Ω_exp} {d n r : ℕ} {C : ℝ}
  {P_rand : Ω_exp → Matrix (Fin d) (Fin d) ℝ} {D_rand X'_rand : Ω_exp → Fin n → X}
  {M : (Fin n → X) → MeasureTheory.Measure (Matrix (Fin d) (Fin d) ℝ)}
  {Q_map : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
  {score : Fin n → Ω_exp → Matrix (Fin d) (Fin d) ℝ → ℝ} {env : Fin n → Ω_exp → ℝ},
  DPTheory.HG06.SpikedGaussianScoreAssumptions μ_exp r C P_rand D_rand X'_rand M Q_map score env →
    ∀ (i : Fin n), ∫ (ω : Ω_exp), env i ω ∂μ_exp ≤ (16 * C - 1) / √(16 * C) * √(↑d * ↑r)
  .nonprivate_sum_bound : ∀ {Ω_exp : Type u_1} {X : Type u_2} [inst : MeasurableSpace Ω_exp]
  {μ_exp : MeasureTheory.Measure Ω_exp} {d n r : ℕ} {C : ℝ}
  {P_rand : Ω_exp → Matrix (Fin d) (Fin d) ℝ} {D_rand X'_rand : Ω_exp → Fin n → X}
  {M : (Fin n → X) → MeasureTheory.Measure (Matrix (Fin d) (Fin d) ℝ)}
  {Q_map : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
  {score : Fin n → Ω_exp → Matrix (Fin d) (Fin d) ℝ → ℝ} {env : Fin n → Ω_exp → ℝ},
  DPTheory.HG06.SpikedGaussianScoreAssumptions μ_exp r C P_rand D_rand X'_rand M Q_map score env →
    ∑ i, ∫ (ω : Ω_exp), ∫ (T : Matrix (Fin d) (Fin d) ℝ), score i ω (Q_map T) ∂M (D_rand ω) ∂μ_exp ≤
      (16 * C - 1) / √(16 * C) * ↑r * √(↑n * ↑d)
```

### `DPTheory.HG06.RandomProjectorOverlapTail` (`structure`, L8320)

```lean
structure DPTheory.HG06.RandomProjectorOverlapTail : {Ω_exp : Type u_1} →
  [inst : MeasurableSpace Ω_exp] →
    MeasureTheory.Measure Ω_exp → {d : ℕ} → ℕ → (Ω_exp → Matrix (Fin d) (Fin d) ℝ) → Prop where
  .rank_half : ∀ {Ω_exp : Type u_1} [inst : MeasurableSpace Ω_exp] {μ_exp : MeasureTheory.Measure Ω_exp} {d r : ℕ}
  {P_rand : Ω_exp → Matrix (Fin d) (Fin d) ℝ},
  DPTheory.HG06.RandomProjectorOverlapTail μ_exp r P_rand → 2 * r ≤ d
  .P_meas : ∀ {Ω_exp : Type u_1} [inst : MeasurableSpace Ω_exp] {μ_exp : MeasureTheory.Measure Ω_exp} {d r : ℕ}
  {P_rand : Ω_exp → Matrix (Fin d) (Fin d) ℝ},
  DPTheory.HG06.RandomProjectorOverlapTail μ_exp r P_rand → Measurable P_rand
  .indep_tail : ∀ {Ω_exp : Type u_1} [inst : MeasurableSpace Ω_exp] {μ_exp : MeasureTheory.Measure Ω_exp} {d r : ℕ}
  {P_rand : Ω_exp → Matrix (Fin d) (Fin d) ℝ},
  DPTheory.HG06.RandomProjectorOverlapTail μ_exp r P_rand →
    ∀ (Q : Matrix (Fin d) (Fin d) ℝ),
      DPTheory.HG06.IsOrthProjector Q r →
        μ_exp {ω | 15 * ↑r / 16 ≤ (P_rand ω * Q).trace} ≤
          ENNReal.ofReal (Real.exp (-49 * ↑d * ↑r / 1024))
```

### `DPTheory.HG06.logisticLink` (`def`, L8601)

```lean
def DPTheory.HG06.logisticLink :
ℝ → ℝ
:=
fun t => (1 + Real.exp (-t))⁻¹ - 1 / 2
```

### `DPTheory.HG06.BinaryDraw` (`abbrev`, L9124)

```lean
abbrev DPTheory.HG06.BinaryDraw :
Type
:=
Bool × Bool
```

### `DPTheory.HG06.designSign` (`def`, L9126)

```lean
def DPTheory.HG06.designSign :
Bool → ℝ
:=
fun b => if b = true then 1 else -1
```

### `DPTheory.HG06.binaryRow` (`def`, L9128)

```lean
def DPTheory.HG06.binaryRow :
DPTheory.HG06.BinaryDraw → DPTheory.HG06.GLMRow 1
:=
fun w =>
  (fun x => DPTheory.HG06.designSign w.1,
    DPTheory.HG06.designSign w.1 * (DPTheory.HG06.designSign w.2 / 2))
```

### `DPTheory.HG06.binaryData` (`def`, L9131)

```lean
def DPTheory.HG06.binaryData :
{n : ℕ} → (Fin n → DPTheory.HG06.BinaryDraw) → DPTheory.HG06.Dataset n 1
:=
fun {n} w i => DPTheory.HG06.binaryRow (w i)
```

### `DPTheory.HG06.signLaw` (`def`, L9134)

```lean
def DPTheory.HG06.signLaw :
MeasureTheory.Measure Bool
:=
ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, DPTheory.HG06.signLaw._proof_1⟩
```

### `DPTheory.HG06.binaryLaw` (`def`, L9136)

```lean
def DPTheory.HG06.binaryLaw :
↑unitInterval → MeasureTheory.Measure (Bool × Bool)
:=
fun p => DPTheory.HG06.signLaw.prod (ProbabilityTheory.bernoulliMeasure true false p)
```

### `DPTheory.HG06.binaryIID` (`def`, L9145)

```lean
def DPTheory.HG06.binaryIID :
(n : ℕ) → ↑unitInterval → MeasureTheory.Measure (Fin n → Bool × Bool)
:=
fun n p => MeasureTheory.Measure.pi fun x => DPTheory.HG06.binaryLaw p
```

### `DPTheory.HG06.binaryScore` (`def`, L9170)

```lean
def DPTheory.HG06.binaryScore :
↑unitInterval → DPTheory.HG06.BinaryDraw → ℝ
:=
fun p w => ↑p - 1 / 2 - DPTheory.HG06.designSign w.2 / 2
```

### `DPTheory.HG06.binaryGoodSet` (`def`, L9340)

```lean
def DPTheory.HG06.binaryGoodSet :
(n : ℕ) → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → (ℝ → ℝ) → Set (Fin n → DPTheory.HG06.BinaryDraw)
:=
fun n B M Γ ε δ β t f =>
  {w |
    DPTheory.HG06.GoodDesignEvent (DPTheory.HG06.binaryData w) 1 (fun x => t) B 1
      (DPTheory.HG06.pubU n 1 β) (DPTheory.HG06.pubQ0 1) M (DPTheory.HG06.pubA n 1 Γ β)
      (DPTheory.HG06.pubEll n 1 1 β) (DPTheory.HG06.pubK ε δ β) f}
```

### `DPTheory.HG06.scalarFailure` (`def`, L9390)

```lean
def DPTheory.HG06.scalarFailure :
ℝ → ℝ → Set (DPTheory.HG06.GLMOutput 1)
:=
fun t α =>
  {out |
    match out with
    | Sum.inl PUnit.unit => True
    | Sum.inr θ => α < DPTheory.HG06.gNorm 1 (θ - fun x => t)}
```

### `DPTheory.HG06.logisticAgreement` (`def`, L9437)

```lean
def DPTheory.HG06.logisticAgreement :
ℝ → ↑unitInterval
:=
fun t => ⟨(1 + Real.exp (-t))⁻¹, ⋯⟩
```

### `DPTheory.HG06.gaussianLine` (`def`, L9668)

```lean
def DPTheory.HG06.gaussianLine :
{d : ℕ} → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ
:=
fun {d} z =>
  have v := if DPTheory.HG06.sqNorm z = 0 then fun x => 1 else z;
  (DPTheory.HG06.sqNorm v)⁻¹ • DPTheory.HG06.outerProd v
```

### `DPTheory.HG06.lineSamples` (`def`, L9754)

```lean
def DPTheory.HG06.lineSamples :
{d n : ℕ} → ℝ → (Fin d → ℝ) × (Fin n → Fin d → ℝ) → Fin n → Fin d → ℝ
:=
fun {d n} C w i => (1 + (√(16 * C) - 1) • DPTheory.HG06.gaussianLine w.1).mulVec (w.2 i)
```

### `DPTheory.HG06.iidRows` (`def`, L9969)

```lean
def DPTheory.HG06.iidRows :
{Ω : Type} →
  [inst : MeasurableSpace Ω] → MeasureTheory.Measure Ω → (n : ℕ) → MeasureTheory.Measure (Fin n → Ω)
:=
fun {Ω} [MeasurableSpace Ω] ν n => MeasureTheory.Measure.pi fun x => ν
```

### `DPTheory.HG06.modelResidual` (`def`, L10093)

```lean
def DPTheory.HG06.modelResidual :
{d : ℕ} → (Fin d → ℝ) → (ℝ → ℝ) → DPTheory.HG06.GLMRow d → ℝ
:=
fun {d} θ f x => f (x.1 ⬝ᵥ θ) - x.2
```

### `DPTheory.HG06.sampleScore` (`def`, L10096)

```lean
def DPTheory.HG06.sampleScore :
{n d : ℕ} → DPTheory.HG06.Dataset n d → (Fin d → ℝ) → (ℝ → ℝ) → Fin d → ℝ
:=
fun {n d} D θ f => (↑n)⁻¹ • ∑ i, DPTheory.HG06.modelResidual θ f (D i) • (D i).1
```

### `DPTheory.HG06.gramError` (`def`, L10099)

```lean
def DPTheory.HG06.gramError :
{n d : ℕ} → DPTheory.HG06.Dataset n d → Matrix (Fin d) (Fin d) ℝ
:=
fun {n d} D => (↑n)⁻¹ • DPTheory.HG06.gramSet D Finset.univ - 1
```

### `DPTheory.HG06.BoundedIsotropicModel` (`structure`, L10204)

```lean
structure DPTheory.HG06.BoundedIsotropicModel : {Ω : Type} →
  [inst : MeasurableSpace Ω] →
    {d : ℕ} →
      MeasureTheory.Measure Ω →
        (Ω → DPTheory.HG06.GLMRow d) → (Fin d → ℝ) → (ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ → Prop where
  .isotropic : ∀ {Ω : Type} [inst : MeasurableSpace Ω] {d : ℕ} {ν : MeasureTheory.Measure Ω}
  {row : Ω → DPTheory.HG06.GLMRow d} {θ : Fin d → ℝ} {f : ℝ → ℝ} {B M K Γ : ℝ},
  DPTheory.HG06.BoundedIsotropicModel ν row θ f B M K Γ →
    ∀ (u v : Fin d → ℝ), ∫ (w : Ω), u ⬝ᵥ (row w).1 * v ⬝ᵥ (row w).1 ∂ν = u ⬝ᵥ v
  .centered : ∀ {Ω : Type} [inst : MeasurableSpace Ω] {d : ℕ} {ν : MeasureTheory.Measure Ω}
  {row : Ω → DPTheory.HG06.GLMRow d} {θ : Fin d → ℝ} {f : ℝ → ℝ} {B M K Γ : ℝ},
  DPTheory.HG06.BoundedIsotropicModel ν row θ f B M K Γ →
    ∀ (g : (Fin d → ℝ) → ℝ), ∫ (w : Ω), DPTheory.HG06.modelResidual θ f (row w) * g (row w).1 ∂ν = 0
  .bounded : ∀ {Ω : Type} [inst : MeasurableSpace Ω] {d : ℕ} {ν : MeasureTheory.Measure Ω}
  {row : Ω → DPTheory.HG06.GLMRow d} {θ : Fin d → ℝ} {f : ℝ → ℝ} {B M K Γ : ℝ},
  DPTheory.HG06.BoundedIsotropicModel ν row θ f B M K Γ →
    ∀ (w : Ω), DPTheory.HG06.eucNorm (row w).1 ≤ K
  .noise : ∀ {Ω : Type} [inst : MeasurableSpace Ω] {d : ℕ} {ν : MeasureTheory.Measure Ω}
  {row : Ω → DPTheory.HG06.GLMRow d} {θ : Fin d → ℝ} {f : ℝ → ℝ} {B M K Γ : ℝ},
  DPTheory.HG06.BoundedIsotropicModel ν row θ f B M K Γ →
    ∀ (w : Ω), |DPTheory.HG06.modelResidual θ f (row w)| ≤ 1
  .label : ∀ {Ω : Type} [inst : MeasurableSpace Ω] {d : ℕ} {ν : MeasureTheory.Measure Ω}
  {row : Ω → DPTheory.HG06.GLMRow d} {θ : Fin d → ℝ} {f : ℝ → ℝ} {B M K Γ : ℝ},
  DPTheory.HG06.BoundedIsotropicModel ν row θ f B M K Γ → ∀ (w : Ω), |(row w).2| ≤ M
  .window : ∀ {Ω : Type} [inst : MeasurableSpace Ω] {d : ℕ} {ν : MeasureTheory.Measure Ω}
  {row : Ω → DPTheory.HG06.GLMRow d} {θ : Fin d → ℝ} {f : ℝ → ℝ} {B M K Γ : ℝ},
  DPTheory.HG06.BoundedIsotropicModel ν row θ f B M K Γ → ∀ (w : Ω), |(row w).1 ⬝ᵥ θ| ≤ B
  .radius : ∀ {Ω : Type} [inst : MeasurableSpace Ω] {d : ℕ} {ν : MeasureTheory.Measure Ω}
  {row : Ω → DPTheory.HG06.GLMRow d} {θ : Fin d → ℝ} {f : ℝ → ℝ} {B M K Γ : ℝ},
  DPTheory.HG06.BoundedIsotropicModel ν row θ f B M K Γ → DPTheory.HG06.eucNorm θ ≤ Γ
```

### `DPTheory.HG06.boundedGoodSet` (`def`, L10218)

```lean
def DPTheory.HG06.boundedGoodSet :
{Ω : Type} →
  {d : ℕ} →
    (n : ℕ) →
      (Ω → DPTheory.HG06.GLMRow d) →
        (Fin d → ℝ) → (ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Set (Fin n → Ω)
:=
fun {Ω} {d} n row θ f B M K Γ ε δ β =>
  {w |
    DPTheory.HG06.GoodDesignEvent (row ∘ w) 1 θ B K (DPTheory.HG06.pubU n d β)
      (DPTheory.HG06.pubQ0 K) M (DPTheory.HG06.pubA n d Γ β) (DPTheory.HG06.pubEll n d K β)
      (DPTheory.HG06.pubK ε δ β) f}
```

### `DPTheory.HG06.glmFailure` (`def`, L10332)

```lean
def DPTheory.HG06.glmFailure :
{d : ℕ} → (Fin d → ℝ) → ℝ → Set (DPTheory.HG06.GLMOutput d)
:=
fun {d} θ α =>
  {out |
    match out with
    | Sum.inl PUnit.unit => True
    | Sum.inr v => α < DPTheory.HG06.gNorm 1 (v - θ)}
```

### `DPTheory.HG06.BlockDraw` (`abbrev`, L10465)

```lean
abbrev DPTheory.HG06.BlockDraw :
ℕ → ℕ → Type
:=
fun l r => (Fin l → ℝ) × (Fin r → ℝ)
```

### `DPTheory.HG06.BlockIndex` (`abbrev`, L10466)

```lean
abbrev DPTheory.HG06.BlockIndex :
ℕ → ℕ → Type
:=
fun l r => Fin l × Fin r
```

### `DPTheory.HG06.blockLaw` (`def`, L10468)

```lean
def DPTheory.HG06.blockLaw :
(l r : ℕ) → MeasureTheory.Measure ((Fin l → ℝ) × (Fin r → ℝ))
:=
fun l r => (DPTheory.HG06.stdGaussian l).prod (DPTheory.HG06.stdGaussian r)
```

### `DPTheory.HG06.blockEntry` (`def`, L10472)

```lean
def DPTheory.HG06.blockEntry :
{l r : ℕ} → DPTheory.HG06.BlockIndex l r → DPTheory.HG06.BlockDraw l r → ℝ
:=
fun {l r} a z => z.1 a.1 * z.2 a.2
```

### `DPTheory.HG06.blockScore` (`def`, L10534)

```lean
def DPTheory.HG06.blockScore :
{l r : ℕ} → (DPTheory.HG06.BlockIndex l r → ℝ) → DPTheory.HG06.BlockDraw l r → ℝ
:=
fun {l r} c z => ∑ a, c a * DPTheory.HG06.blockEntry a z
```

### `DPTheory.HG06.blockDataset` (`def`, L10559)

```lean
def DPTheory.HG06.blockDataset :
(n l r : ℕ) → MeasureTheory.Measure (Fin n → (Fin l → ℝ) × (Fin r → ℝ))
:=
fun n l r => MeasureTheory.Measure.pi fun x => DPTheory.HG06.blockLaw l r
```

### `DPTheory.HG06.projectorBlock` (`def`, L10685)

```lean
def DPTheory.HG06.projectorBlock :
{l r : ℕ} → Matrix (Fin (l + r)) (Fin (l + r)) ℝ → DPTheory.HG06.BlockIndex l r → ℝ
:=
fun {l r} Q a => Q (finSumFinEquiv (Sum.inl a.1)) (finSumFinEquiv (Sum.inr a.2))
```

### `DPTheory.HG06.Rotation` (`abbrev`, L10755)

```lean
abbrev DPTheory.HG06.Rotation :
(d : ℕ) → Submonoid (Matrix (Fin d) (Fin d) ℝ)
:=
fun d => unitary (Matrix (Fin d) (Fin d) ℝ)
```

### `DPTheory.HG06.rotationSpace` (`def`, L10757)

```lean
def DPTheory.HG06.rotationSpace :
(d : ℕ) → TopologicalSpace.PositiveCompacts ↥(DPTheory.HG06.Rotation d)
:=
fun d => { carrier := Set.univ, isCompact' := ⋯, interior_nonempty' := ⋯ }
```

### `DPTheory.HG06.rotationLaw` (`def`, L10760)

```lean
def DPTheory.HG06.rotationLaw :
(d : ℕ) → MeasureTheory.Measure ↥(DPTheory.HG06.Rotation d)
:=
fun d => MeasureTheory.Measure.haarMeasure (DPTheory.HG06.rotationSpace d)
```

### `DPTheory.HG06.permRot` (`def`, L10769)

```lean
def DPTheory.HG06.permRot :
{d : ℕ} → Equiv.Perm (Fin d) → ↥(DPTheory.HG06.Rotation d)
:=
fun {d} σ => ⟨Equiv.Perm.permMatrix ℝ σ, ⋯⟩
```

### `DPTheory.HG06.rotDiag` (`def`, L10778)

```lean
def DPTheory.HG06.rotDiag :
{d : ℕ} → Matrix (Fin d) (Fin d) ℝ → ↥(DPTheory.HG06.Rotation d) → Fin d → ℝ
:=
fun {d} Q U i => (↑U * Q * (↑U).transpose) i i
```

### `DPTheory.HG06.hitSpace` (`def`, L10795)

```lean
def DPTheory.HG06.hitSpace :
{d : ℕ} → Matrix (Fin d) (Fin d) ℝ → Finset (Fin d) → Set ↥(DPTheory.HG06.Rotation d)
:=
fun {d} Q S => {U | 15 * ↑S.card / 16 ≤ ∑ i ∈ S, DPTheory.HG06.rotDiag Q U i}
```

### `DPTheory.HG06.testMatrix` (`def`, L10935)

```lean
def DPTheory.HG06.testMatrix :
{d : ℕ} → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ
:=
fun {d} Q => (7 / 4) • Q - (3 / 2) • 1
```

### `DPTheory.HG06.haarPlane` (`def`, L11029)

```lean
def DPTheory.HG06.haarPlane :
{d : ℕ} → Finset (Fin d) → ↥(DPTheory.HG06.Rotation d) → Matrix (Fin d) (Fin d) ℝ
:=
fun {d} S U => ((↑U).transpose * Matrix.diagonal fun i => if i ∈ S then 1 else 0) * ↑U
```

### `DPTheory.HG06.spikeFactor` (`def`, L11072)

```lean
def DPTheory.HG06.spikeFactor :
{d : ℕ} → Finset (Fin d) → ℝ → ↥(DPTheory.HG06.Rotation d) → Matrix (Fin d) (Fin d) ℝ
:=
fun {d} S s U => 1 + (√s - 1) • DPTheory.HG06.haarPlane S U
```

### `DPTheory.HG06.spikedExperiment` (`def`, L11085)

```lean
def DPTheory.HG06.spikedExperiment :
(n d : ℕ) → MeasureTheory.Measure (↥(DPTheory.HG06.Rotation d) × (Fin n → Fin d → ℝ))
:=
fun n d =>
  (DPTheory.HG06.rotationLaw d).prod (MeasureTheory.Measure.pi fun x => DPTheory.HG06.stdGaussian d)
```

### `DPTheory.HG06.spikedData` (`def`, L11092)

```lean
def DPTheory.HG06.spikedData :
{d n : ℕ} →
  Finset (Fin d) → ℝ → ↥(DPTheory.HG06.Rotation d) × (Fin n → Fin d → ℝ) → Fin n → Fin d → ℝ
:=
fun {d n} S s w i => (DPTheory.HG06.spikeFactor S s w.1).mulVec (w.2 i)
```

### `DPTheory.HG06.givens` (`def`, L11136)

```lean
def DPTheory.HG06.givens :
{d : ℕ} → Fin d → Fin d → ℝ → Matrix (Fin d) (Fin d) ℝ
:=
fun {d} i j t =>
  Matrix.of fun k l =>
    if k = i then Real.cos t * 1 i l + Real.sin t * 1 j l
    else if k = j then Real.cos t * 1 j l - Real.sin t * 1 i l else 1 k l
```

### `DPTheory.HG06.planeRot` (`def`, L11155)

```lean
def DPTheory.HG06.planeRot :
{d : ℕ} → {i j : Fin d} → i ≠ j → ℝ → ↥(DPTheory.HG06.Rotation d)
:=
fun {d} {i j} h t => ⟨DPTheory.HG06.givens i j t, ⋯⟩
```

### `DPTheory.HG06.rotEntry` (`def`, L11165)

```lean
def DPTheory.HG06.rotEntry :
{d : ℕ} → Matrix (Fin d) (Fin d) ℝ → ↥(DPTheory.HG06.Rotation d) → Fin d → Fin d → ℝ
:=
fun {d} A U i j => (↑U * A * (↑U).transpose) i j
```

### `DPTheory.HG06.tilt` (`def`, L11193)

```lean
def DPTheory.HG06.tilt :
{d : ℕ} → Finset (Fin d) → Matrix (Fin d) (Fin d) ℝ → ↥(DPTheory.HG06.Rotation d) → ℝ
:=
fun {d} S A U => Real.exp ((∑ k ∈ S, DPTheory.HG06.rotDiag A U k) / 2)
```

### `DPTheory.HG06.axisScale` (`def`, L11428)

```lean
def DPTheory.HG06.axisScale :
{d : ℕ} → Finset (Fin d) → ℝ → Fin d → ℝ
:=
fun {d} S b i => if i ∈ S then b else 1
```

### `DPTheory.HG06.spikeDraw` (`def`, L11431)

```lean
def DPTheory.HG06.spikeDraw :
{d : ℕ} → Finset (Fin d) → ℝ → ↥(DPTheory.HG06.Rotation d) → (Fin d → ℝ) → Fin d → ℝ
:=
fun {d} S b U z => (↑U).transpose.mulVec fun i => DPTheory.HG06.axisScale S b i * z i
```

### `DPTheory.HG06.spikeDensity` (`def`, L11434)

```lean
def DPTheory.HG06.spikeDensity :
{d : ℕ} → Finset (Fin d) → ℝ → ↥(DPTheory.HG06.Rotation d) → (Fin d → ℝ) → ℝ
:=
fun {d} S b U x => b⁻¹ ^ S.card * Real.exp (((1 - (b ^ 2)⁻¹) * ∑ i ∈ S, (↑U).mulVec x i ^ 2) / 2)
```

### `DPTheory.HG06.spikeScatter` (`def`, L11472)

```lean
def DPTheory.HG06.spikeScatter :
{d n : ℕ} → ℝ → (Fin n → Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ
:=
fun {d n} b X => (1 - (b ^ 2)⁻¹) • ∑ i, DPTheory.HG06.outerProd (X i)
```

### `DPTheory.HG06.normalRows` (`def`, L11494)

```lean
def DPTheory.HG06.normalRows :
(n d : ℕ) → MeasureTheory.Measure (Fin n → Fin d → ℝ)
:=
fun n d => MeasureTheory.Measure.pi fun x => DPTheory.HG06.stdGaussian d
```

### `DPTheory.HG06.highAxes` (`def`, L11558)

```lean
def DPTheory.HG06.highAxes :
(l r : ℕ) → Finset (Fin (l + r))
:=
fun l r => Finset.map (Function.Embedding.inr.trans finSumFinEquiv.toEmbedding) Finset.univ
```

### `DPTheory.HG06.lowAxes` (`def`, L11561)

```lean
def DPTheory.HG06.lowAxes :
(l r : ℕ) → Finset (Fin (l + r))
:=
fun l r => Finset.map (Function.Embedding.inl.trans finSumFinEquiv.toEmbedding) Finset.univ
```

### `DPTheory.HG06.joinBlock` (`def`, L11571)

```lean
def DPTheory.HG06.joinBlock :
{l r : ℕ} → DPTheory.HG06.BlockDraw l r → Fin (l + r) → ℝ
:=
fun {l r} z => Sum.elim z.1 z.2 ∘ ⇑finSumFinEquiv.symm
```

### `DPTheory.HG06.RawRows` (`abbrev`, L11585)

```lean
abbrev DPTheory.HG06.RawRows :
ℕ → ℕ → Type
:=
fun n d => Fin n → Fin d → ℝ
```

### `DPTheory.HG06.Blocks` (`abbrev`, L11586)

```lean
abbrev DPTheory.HG06.Blocks :
ℕ → ℕ → ℕ → Type
:=
fun n l r => Fin n → DPTheory.HG06.BlockDraw l r
```

### `DPTheory.HG06.MatR` (`abbrev`, L11587)

```lean
abbrev DPTheory.HG06.MatR :
ℕ → Type
:=
fun d => Matrix (Fin d) (Fin d) ℝ
```

### `DPTheory.HG06.decode` (`def`, L11589)

```lean
def DPTheory.HG06.decode :
{n l r : ℕ} →
  ℝ →
    ↥(DPTheory.HG06.Rotation (l + r)) → DPTheory.HG06.Blocks n l r → DPTheory.HG06.RawRows n (l + r)
:=
fun {n l r} b U z i =>
  DPTheory.HG06.spikeDraw (DPTheory.HG06.highAxes l r) b U (DPTheory.HG06.joinBlock (z i))
```

### `DPTheory.HG06.projectorBox` (`def`, L11622)

```lean
def DPTheory.HG06.projectorBox :
(d : ℕ) → ℕ → Set (DPTheory.HG06.MatR d)
:=
fun d r => Set.univ.pi fun x => Set.univ.pi fun x => Set.Icc (-√↑r) √↑r
```

### `DPTheory.HG06.scoreGap` (`def`, L11653)

```lean
def DPTheory.HG06.scoreGap :
{d : ℕ} →
  Finset (Fin d) → DPTheory.HG06.MatR d → ↥(DPTheory.HG06.Rotation d) → DPTheory.HG06.MatR d → ℝ
:=
fun {d} S A U Q =>
  ↑d * (DPTheory.HG06.haarPlane S U * Q).trace - ↑S.card ^ 2 -
    ∑ i ∈ S, ∑ j ∈ Sᶜ, DPTheory.HG06.rotEntry Q U i j * DPTheory.HG06.rotEntry A U i j
```

### `DPTheory.HG06.blockQ` (`def`, L11682)

```lean
def DPTheory.HG06.blockQ :
{l r : ℕ} →
  ↥(DPTheory.HG06.Rotation (l + r)) → DPTheory.HG06.MatR (l + r) → DPTheory.HG06.BlockIndex l r → ℝ
:=
fun {l r} U Q => DPTheory.HG06.projectorBlock (↑U * Q * (↑U).transpose)
```

### `DPTheory.HG06.spikeG` (`def`, L11695)

```lean
def DPTheory.HG06.spikeG :
ℝ → ℝ
:=
fun b => (b ^ 2 - 1) / b
```

### `DPTheory.HG06.FitSpace` (`abbrev`, L11735)

```lean
abbrev DPTheory.HG06.FitSpace :
ℕ → ℕ → ℕ → Type
:=
fun n l r => ↥(DPTheory.HG06.Rotation (l + r)) × DPTheory.HG06.Blocks n l r
```

### `DPTheory.HG06.PairSpace` (`abbrev`, L11736)

```lean
abbrev DPTheory.HG06.PairSpace :
ℕ → ℕ → ℕ → Type
:=
fun n l r => DPTheory.HG06.FitSpace n l r × DPTheory.HG06.Blocks n l r
```

### `DPTheory.HG06.fitLaw` (`def`, L11737)

```lean
def DPTheory.HG06.fitLaw :
(n l r : ℕ) →
  MeasureTheory.Measure (↥(DPTheory.HG06.Rotation (l + r)) × (Fin n → (Fin l → ℝ) × (Fin r → ℝ)))
:=
fun n l r => (DPTheory.HG06.rotationLaw (l + r)).prod (DPTheory.HG06.blockDataset n l r)
```

### `DPTheory.HG06.pairLaw` (`def`, L11738)

```lean
def DPTheory.HG06.pairLaw :
(n l r : ℕ) →
  MeasureTheory.Measure
    ((↥(DPTheory.HG06.Rotation (l + r)) × (Fin n → (Fin l → ℝ) × (Fin r → ℝ))) ×
      (Fin n → (Fin l → ℝ) × (Fin r → ℝ)))
:=
fun n l r => (DPTheory.HG06.fitLaw n l r).prod (DPTheory.HG06.blockDataset n l r)
```

### `DPTheory.HG06.omitRow` (`def`, L11742)

```lean
def DPTheory.HG06.omitRow :
{n l r : ℕ} →
  Fin n → DPTheory.HG06.PairSpace n l r → DPTheory.HG06.FitSpace n l r × DPTheory.HG06.BlockDraw l r
:=
fun {n l r} i w => ((w.1.1, Function.update w.1.2 i (w.2 i)), w.1.2 i)
```

### `DPTheory.HG06.designP` (`def`, L11782)

```lean
def DPTheory.HG06.designP :
{n l r : ℕ} → DPTheory.HG06.FitSpace n l r → Matrix (Fin (l + r)) (Fin (l + r)) ℝ
:=
fun {n l r} w => DPTheory.HG06.haarPlane (DPTheory.HG06.highAxes l r) w.1
```

### `DPTheory.HG06.rowScore` (`def`, L11784)

```lean
def DPTheory.HG06.rowScore :
{n l r : ℕ} → ℝ → Fin n → DPTheory.HG06.FitSpace n l r → DPTheory.HG06.MatR (l + r) → ℝ
:=
fun {n l r} b i w Q =>
  DPTheory.HG06.spikeG b * DPTheory.HG06.blockScore (DPTheory.HG06.blockQ w.1 Q) (w.2 i)
```

### `DPTheory.HG06.rowEnvelope` (`def`, L11787)

```lean
def DPTheory.HG06.rowEnvelope :
{n l r : ℕ} → ℝ → Fin n → DPTheory.HG06.FitSpace n l r → ℝ
:=
fun {n l r} b i w =>
  DPTheory.HG06.spikeG b * (DPTheory.HG06.eucNorm (w.2 i).1 * DPTheory.HG06.eucNorm (w.2 i).2)
```

### `DPTheory.HG06.PreKernel` (`abbrev`, L11815)

```lean
abbrev DPTheory.HG06.PreKernel :
ℕ → ℕ → Type
:=
fun n d => ProbabilityTheory.Kernel (DPTheory.HG06.RawRows n d) (DPTheory.HG06.MatR d)
```

### `DPTheory.HG06.fitData` (`def`, L11820)

```lean
def DPTheory.HG06.fitData :
{n l r : ℕ} → ℝ → DPTheory.HG06.FitSpace n l r → DPTheory.HG06.RawRows n (l + r)
:=
fun {n l r} b w => DPTheory.HG06.decode b w.1 w.2
```

### `DPTheory.HG06.gapMean` (`def`, L11865)

```lean
def DPTheory.HG06.gapMean :
{n l r : ℕ} →
  DPTheory.HG06.PreKernel n (l + r) →
    (DPTheory.HG06.MatR (l + r) → DPTheory.HG06.MatR (l + r)) →
      ℝ → ↥(DPTheory.HG06.Rotation (l + r)) → DPTheory.HG06.RawRows n (l + r) → ℝ
:=
fun {n l r} M Q b U X =>
  ∫ (T : DPTheory.HG06.MatR (l + r)),
    DPTheory.HG06.scoreGap (DPTheory.HG06.highAxes l r) (DPTheory.HG06.spikeScatter b X) U
      (Q T) ∂M X
```

### `DPTheory.HG06.spikeScale` (`def`, L12079)

```lean
def DPTheory.HG06.spikeScale :
ℝ → ℝ
:=
fun C => √(16 * C)
```

### `DPTheory.HG06.Candidate` (`abbrev`, L12253)

```lean
abbrev DPTheory.HG06.Candidate :
ℕ → ℕ → Type
:=
fun d r => ↑unitInterval × ↑(DPTheory.HG06.projectorBox d r)
```

### `DPTheory.HG06.feasibleTop` (`def`, L12255)

```lean
def DPTheory.HG06.feasibleTop :
{d r : ℕ} → DPTheory.HG06.MatR d → DPTheory.HG06.Candidate d r → Prop
:=
fun {d r} M y =>
  DPTheory.HG06.IsOrthProjector (↑y.2) r ∧
    ∀ (v : Fin d → ℝ),
      ↑y.1 * (Matrix.trace M + 1) * DPTheory.HG06.quadForm (↑y.2) v ≤ DPTheory.HG06.quadForm M v
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (363)

### `DPTheory.HG06.rowReplaceAdj_refl` (`theorem`, L221)

```lean
theorem DPTheory.HG06.rowReplaceAdj_refl :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d), DPTheory.HG06.RowReplaceAdj D D
```

### `DPTheory.HG06.rowReplaceAdj_symm` (`theorem`, L224)

```lean
theorem DPTheory.HG06.rowReplaceAdj_symm :
∀ {n d : ℕ} {D D' : DPTheory.HG06.Dataset n d},
  DPTheory.HG06.RowReplaceAdj D D' → DPTheory.HG06.RowReplaceAdj D' D
```

### `DPTheory.HG06.rowReplaceAdj_iff_hammingAdj` (`theorem`, L230)

```lean
theorem DPTheory.HG06.rowReplaceAdj_iff_hammingAdj :
∀ {n d : ℕ} (D D' : DPTheory.HG06.Dataset n d),
  DPTheory.HG06.RowReplaceAdj D D' ↔ DPTheory.HammingAdj D D'
```

### `DPTheory.HG06.sqNorm_nonneg` (`theorem`, L288)

```lean
theorem DPTheory.HG06.sqNorm_nonneg :
∀ {d : ℕ} (v : Fin d → ℝ), 0 ≤ DPTheory.HG06.sqNorm v
```

### `DPTheory.HG06.sqNorm_eq_sum_sq` (`theorem`, L292)

```lean
theorem DPTheory.HG06.sqNorm_eq_sum_sq :
∀ {d : ℕ} (v : Fin d → ℝ), DPTheory.HG06.sqNorm v = ∑ i, v i ^ 2
```

### `DPTheory.HG06.sqNorm_eq_zero_iff` (`theorem`, L296)

```lean
theorem DPTheory.HG06.sqNorm_eq_zero_iff :
∀ {d : ℕ} {v : Fin d → ℝ}, DPTheory.HG06.sqNorm v = 0 ↔ v = 0
```

### `DPTheory.HG06.eucNorm_nonneg` (`theorem`, L307)

```lean
theorem DPTheory.HG06.eucNorm_nonneg :
∀ {d : ℕ} (v : Fin d → ℝ), 0 ≤ DPTheory.HG06.eucNorm v
```

### `DPTheory.HG06.eucNorm_sq` (`theorem`, L310)

```lean
theorem DPTheory.HG06.eucNorm_sq :
∀ {d : ℕ} (v : Fin d → ℝ), DPTheory.HG06.eucNorm v ^ 2 = DPTheory.HG06.sqNorm v
```

### `DPTheory.HG06.eucNorm_zero` (`theorem`, L313)

```lean
theorem DPTheory.HG06.eucNorm_zero :
∀ {d : ℕ}, DPTheory.HG06.eucNorm 0 = 0
```

### `DPTheory.HG06.eucNorm_smul` (`theorem`, L316)

```lean
theorem DPTheory.HG06.eucNorm_smul :
∀ {d : ℕ} (c : ℝ) (v : Fin d → ℝ), DPTheory.HG06.eucNorm (c • v) = |c| * DPTheory.HG06.eucNorm v
```

### `DPTheory.HG06.dotProduct_abs_le_eucNorm` (`theorem`, L322)

```lean
theorem DPTheory.HG06.dotProduct_abs_le_eucNorm :
∀ {d : ℕ} (u v : Fin d → ℝ), |u ⬝ᵥ v| ≤ DPTheory.HG06.eucNorm u * DPTheory.HG06.eucNorm v
```

### `DPTheory.HG06.eucNorm_add_le` (`theorem`, L334)

```lean
theorem DPTheory.HG06.eucNorm_add_le :
∀ {d : ℕ} (u v : Fin d → ℝ),
  DPTheory.HG06.eucNorm (u + v) ≤ DPTheory.HG06.eucNorm u + DPTheory.HG06.eucNorm v
```

### `DPTheory.HG06.eucNorm_sum_le` (`theorem`, L354)

```lean
theorem DPTheory.HG06.eucNorm_sum_le :
∀ {ι : Type u_1} {d : ℕ} (s : Finset ι) (f : ι → Fin d → ℝ),
  DPTheory.HG06.eucNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, DPTheory.HG06.eucNorm (f i)
```

### `DPTheory.HG06.outerProd_apply` (`theorem`, L363)

```lean
theorem DPTheory.HG06.outerProd_apply :
∀ {d : ℕ} (x : Fin d → ℝ) (i j : Fin d), DPTheory.HG06.outerProd x i j = x i * x j
```

### `DPTheory.HG06.outerProd_isHermitian` (`theorem`, L366)

```lean
theorem DPTheory.HG06.outerProd_isHermitian :
∀ {d : ℕ} (x : Fin d → ℝ), (DPTheory.HG06.outerProd x).IsHermitian
```

### `DPTheory.HG06.outerProd_posSemidef` (`theorem`, L370)

```lean
theorem DPTheory.HG06.outerProd_posSemidef :
∀ {d : ℕ} (x : Fin d → ℝ), (DPTheory.HG06.outerProd x).PosSemidef
```

### `DPTheory.HG06.outerProd_mulVec` (`theorem`, L373)

```lean
theorem DPTheory.HG06.outerProd_mulVec :
∀ {d : ℕ} (x v : Fin d → ℝ), (DPTheory.HG06.outerProd x).mulVec v = (x ⬝ᵥ v) • x
```

### `DPTheory.HG06.quadForm_outerProd` (`theorem`, L380)

```lean
theorem DPTheory.HG06.quadForm_outerProd :
∀ {d : ℕ} (x v : Fin d → ℝ), DPTheory.HG06.quadForm (DPTheory.HG06.outerProd x) v = (x ⬝ᵥ v) ^ 2
```

### `DPTheory.HG06.trace_outerProd` (`theorem`, L385)

```lean
theorem DPTheory.HG06.trace_outerProd :
∀ {d : ℕ} (x : Fin d → ℝ), (DPTheory.HG06.outerProd x).trace = DPTheory.HG06.sqNorm x
```

### `DPTheory.HG06.quadForm_add` (`theorem`, L389)

```lean
theorem DPTheory.HG06.quadForm_add :
∀ {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ),
  DPTheory.HG06.quadForm (A + B) v = DPTheory.HG06.quadForm A v + DPTheory.HG06.quadForm B v
```

### `DPTheory.HG06.quadForm_sub` (`theorem`, L393)

```lean
theorem DPTheory.HG06.quadForm_sub :
∀ {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ),
  DPTheory.HG06.quadForm (A - B) v = DPTheory.HG06.quadForm A v - DPTheory.HG06.quadForm B v
```

### `DPTheory.HG06.quadForm_smul` (`theorem`, L397)

```lean
theorem DPTheory.HG06.quadForm_smul :
∀ {d : ℕ} (c : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ),
  DPTheory.HG06.quadForm (c • A) v = c * DPTheory.HG06.quadForm A v
```

### `DPTheory.HG06.quadForm_zero` (`theorem`, L401)

```lean
theorem DPTheory.HG06.quadForm_zero :
∀ {d : ℕ} (v : Fin d → ℝ), DPTheory.HG06.quadForm 0 v = 0
```

### `DPTheory.HG06.quadForm_one` (`theorem`, L405)

```lean
theorem DPTheory.HG06.quadForm_one :
∀ {d : ℕ} (v : Fin d → ℝ), DPTheory.HG06.quadForm 1 v = DPTheory.HG06.sqNorm v
```

### `DPTheory.HG06.quadForm_sum` (`theorem`, L409)

```lean
theorem DPTheory.HG06.quadForm_sum :
∀ {ι : Type u_1} {d : ℕ} (s : Finset ι) (A : ι → Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ),
  DPTheory.HG06.quadForm (∑ i ∈ s, A i) v = ∑ i ∈ s, DPTheory.HG06.quadForm (A i) v
```

### `DPTheory.HG06.quadForm_conj` (`theorem`, L418)

```lean
theorem DPTheory.HG06.quadForm_conj :
∀ {d : ℕ} (C M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ),
  DPTheory.HG06.quadForm (C.transpose * M * C) v = DPTheory.HG06.quadForm M (C.mulVec v)
```

### `DPTheory.HG06.quadForm_mul_outerProd_mul` (`theorem`, L427)

```lean
theorem DPTheory.HG06.quadForm_mul_outerProd_mul :
∀ {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ),
  C * DPTheory.HG06.outerProd x * C.transpose = DPTheory.HG06.outerProd (C.mulVec x)
```

### `DPTheory.HG06.isHermitian_iff_transpose` (`theorem`, L440)

```lean
theorem DPTheory.HG06.isHermitian_iff_transpose :
∀ {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}, A.IsHermitian ↔ A.transpose = A
```

### `DPTheory.HG06.isHermitian_smul` (`theorem`, L444)

```lean
theorem DPTheory.HG06.isHermitian_smul :
∀ {d : ℕ} (c : ℝ) {A : Matrix (Fin d) (Fin d) ℝ}, A.IsHermitian → (c • A).IsHermitian
```

### `DPTheory.HG06.isHermitian_sum` (`theorem`, L449)

```lean
theorem DPTheory.HG06.isHermitian_sum :
∀ {ι : Type u_1} {d : ℕ} (s : Finset ι) (A : ι → Matrix (Fin d) (Fin d) ℝ),
  (∀ i ∈ s, (A i).IsHermitian) → (∑ i ∈ s, A i).IsHermitian
```

### `DPTheory.HG06.posSemidef_iff_quadForm` (`theorem`, L454)

```lean
theorem DPTheory.HG06.posSemidef_iff_quadForm :
∀ {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ},
  A.PosSemidef ↔ A.IsHermitian ∧ ∀ (v : Fin d → ℝ), 0 ≤ DPTheory.HG06.quadForm A v
```

### `DPTheory.HG06.posDef_iff_quadForm` (`theorem`, L459)

```lean
theorem DPTheory.HG06.posDef_iff_quadForm :
∀ {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ},
  A.PosDef ↔ A.IsHermitian ∧ ∀ (v : Fin d → ℝ), v ≠ 0 → 0 < DPTheory.HG06.quadForm A v
```

### `DPTheory.HG06.psdLe_iff_quadForm` (`theorem`, L464)

```lean
theorem DPTheory.HG06.psdLe_iff_quadForm :
∀ {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ},
  A.IsHermitian →
    B.IsHermitian →
      (DPTheory.HG06.psdLe A B ↔
        ∀ (v : Fin d → ℝ), DPTheory.HG06.quadForm A v ≤ DPTheory.HG06.quadForm B v)
```

### `DPTheory.HG06.psdLe_refl` (`theorem`, L479)

```lean
theorem DPTheory.HG06.psdLe_refl :
∀ {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ), DPTheory.HG06.psdLe A A
```

### `DPTheory.HG06.psdLe_trans` (`theorem`, L484)

```lean
theorem DPTheory.HG06.psdLe_trans :
∀ {d : ℕ} {A B C : Matrix (Fin d) (Fin d) ℝ},
  DPTheory.HG06.psdLe A B → DPTheory.HG06.psdLe B C → DPTheory.HG06.psdLe A C
```

### `DPTheory.HG06.psdLe_add` (`theorem`, L491)

```lean
theorem DPTheory.HG06.psdLe_add :
∀ {d : ℕ} {A₁ B₁ A₂ B₂ : Matrix (Fin d) (Fin d) ℝ},
  DPTheory.HG06.psdLe A₁ B₁ → DPTheory.HG06.psdLe A₂ B₂ → DPTheory.HG06.psdLe (A₁ + A₂) (B₁ + B₂)
```

### `DPTheory.HG06.psdLe_smul` (`theorem`, L498)

```lean
theorem DPTheory.HG06.psdLe_smul :
∀ {d : ℕ} {c : ℝ},
  0 ≤ c →
    ∀ {A B : Matrix (Fin d) (Fin d) ℝ},
      DPTheory.HG06.psdLe A B → DPTheory.HG06.psdLe (c • A) (c • B)
```

### `DPTheory.HG06.psdLe_conj` (`theorem`, L504)

```lean
theorem DPTheory.HG06.psdLe_conj :
∀ {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ) {A B : Matrix (Fin d) (Fin d) ℝ},
  DPTheory.HG06.psdLe A B → DPTheory.HG06.psdLe (C.transpose * A * C) (C.transpose * B * C)
```

### `DPTheory.HG06.psdLe_posDef` (`theorem`, L512)

```lean
theorem DPTheory.HG06.psdLe_posDef :
∀ {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ},
  A.PosDef → B.IsHermitian → DPTheory.HG06.psdLe A B → B.PosDef
```

### `DPTheory.HG06.posDef_smul` (`theorem`, L520)

```lean
theorem DPTheory.HG06.posDef_smul :
∀ {d : ℕ} {c : ℝ}, 0 < c → ∀ {A : Matrix (Fin d) (Fin d) ℝ}, A.PosDef → (c • A).PosDef
```

### `DPTheory.HG06.eigenvectorUnitary_mul_transpose` (`theorem`, L541)

```lean
theorem DPTheory.HG06.eigenvectorUnitary_mul_transpose :
∀ {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian),
  ↑hA.eigenvectorUnitary * (↑hA.eigenvectorUnitary).transpose = 1
```

### `DPTheory.HG06.transpose_mul_eigenvectorUnitary` (`theorem`, L547)

```lean
theorem DPTheory.HG06.transpose_mul_eigenvectorUnitary :
∀ {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian),
  (↑hA.eigenvectorUnitary).transpose * ↑hA.eigenvectorUnitary = 1
```

### `DPTheory.HG06.spectral_eq_U_diag_Ut` (`theorem`, L553)

```lean
theorem DPTheory.HG06.spectral_eq_U_diag_Ut :
∀ {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian),
  A = ↑hA.eigenvectorUnitary * Matrix.diagonal hA.eigenvalues * (↑hA.eigenvectorUnitary).transpose
```

### `DPTheory.HG06.pdSqrt_transpose` (`theorem`, L561)

```lean
theorem DPTheory.HG06.pdSqrt_transpose :
∀ {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef),
  (DPTheory.HG06.pdSqrt G hG).transpose = DPTheory.HG06.pdSqrt G hG
```

### `DPTheory.HG06.pdSqrt_isHermitian` (`theorem`, L566)

```lean
theorem DPTheory.HG06.pdSqrt_isHermitian :
∀ {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef), (DPTheory.HG06.pdSqrt G hG).IsHermitian
```

### `DPTheory.HG06.pdInvSqrt_transpose` (`theorem`, L570)

```lean
theorem DPTheory.HG06.pdInvSqrt_transpose :
∀ {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef),
  (DPTheory.HG06.pdInvSqrt G hG).transpose = DPTheory.HG06.pdInvSqrt G hG
```

### `DPTheory.HG06.pdInvSqrt_isHermitian` (`theorem`, L575)

```lean
theorem DPTheory.HG06.pdInvSqrt_isHermitian :
∀ {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef), (DPTheory.HG06.pdInvSqrt G hG).IsHermitian
```

### `DPTheory.HG06.pdSqrt_mul_self` (`theorem`, L579)

```lean
theorem DPTheory.HG06.pdSqrt_mul_self :
∀ {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef),
  DPTheory.HG06.pdSqrt G hG * DPTheory.HG06.pdSqrt G hG = G
```

### `DPTheory.HG06.pdSqrt_mul_pdInvSqrt` (`theorem`, L597)

```lean
theorem DPTheory.HG06.pdSqrt_mul_pdInvSqrt :
∀ {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef),
  DPTheory.HG06.pdSqrt G hG * DPTheory.HG06.pdInvSqrt G hG = 1
```

### `DPTheory.HG06.pdInvSqrt_mul_pdSqrt` (`theorem`, L620)

```lean
theorem DPTheory.HG06.pdInvSqrt_mul_pdSqrt :
∀ {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef),
  DPTheory.HG06.pdInvSqrt G hG * DPTheory.HG06.pdSqrt G hG = 1
```

### `DPTheory.HG06.pdInvSqrt_mul_self` (`theorem`, L626)

```lean
theorem DPTheory.HG06.pdInvSqrt_mul_self :
∀ {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef),
  DPTheory.HG06.pdInvSqrt G hG * DPTheory.HG06.pdInvSqrt G hG = G⁻¹
```

### `DPTheory.HG06.pdInvSqrt_mul_G_mul_pdInvSqrt` (`theorem`, L639)

```lean
theorem DPTheory.HG06.pdInvSqrt_mul_G_mul_pdInvSqrt :
∀ {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef),
  DPTheory.HG06.pdInvSqrt G hG * G * DPTheory.HG06.pdInvSqrt G hG = 1
```

### `DPTheory.HG06.pdSqrt_isUnit` (`theorem`, L647)

```lean
theorem DPTheory.HG06.pdSqrt_isUnit :
∀ {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef), IsUnit (DPTheory.HG06.pdSqrt G hG)
```

### `DPTheory.HG06.pdInvSqrt_isUnit` (`theorem`, L651)

```lean
theorem DPTheory.HG06.pdInvSqrt_isUnit :
∀ {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef), IsUnit (DPTheory.HG06.pdInvSqrt G hG)
```

### `DPTheory.HG06.pdInvSqrt_posDef` (`theorem`, L655)

```lean
theorem DPTheory.HG06.pdInvSqrt_posDef :
∀ {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef), (DPTheory.HG06.pdInvSqrt G hG).PosDef
```

### `DPTheory.HG06.quadForm_pdSqrt_eq_sqNorm` (`theorem`, L688)

```lean
theorem DPTheory.HG06.quadForm_pdSqrt_eq_sqNorm :
∀ {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef) (v : Fin d → ℝ),
  DPTheory.HG06.quadForm G v = DPTheory.HG06.sqNorm ((DPTheory.HG06.pdSqrt G hG).mulVec v)
```

### `DPTheory.HG06.quadForm_inv_eq_sqNorm_pdInvSqrt` (`theorem`, L695)

```lean
theorem DPTheory.HG06.quadForm_inv_eq_sqNorm_pdInvSqrt :
∀ {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef) (v : Fin d → ℝ),
  DPTheory.HG06.quadForm G⁻¹ v = DPTheory.HG06.sqNorm ((DPTheory.HG06.pdInvSqrt G hG).mulVec v)
```

### `DPTheory.HG06.gNorm_eq_eucNorm_pdSqrt` (`theorem`, L702)

```lean
theorem DPTheory.HG06.gNorm_eq_eucNorm_pdSqrt :
∀ {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef) (v : Fin d → ℝ),
  DPTheory.HG06.gNorm G v = DPTheory.HG06.eucNorm ((DPTheory.HG06.pdSqrt G hG).mulVec v)
```

### `DPTheory.HG06.gNorm_inv_eq_eucNorm_pdInvSqrt` (`theorem`, L707)

```lean
theorem DPTheory.HG06.gNorm_inv_eq_eucNorm_pdInvSqrt :
∀ {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef) (v : Fin d → ℝ),
  DPTheory.HG06.gNorm G⁻¹ v = DPTheory.HG06.eucNorm ((DPTheory.HG06.pdInvSqrt G hG).mulVec v)
```

### `DPTheory.HG06.gNorm_nonneg` (`theorem`, L712)

```lean
theorem DPTheory.HG06.gNorm_nonneg :
∀ {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ), 0 ≤ DPTheory.HG06.gNorm G v
```

### `DPTheory.HG06.gNorm_sq` (`theorem`, L715)

```lean
theorem DPTheory.HG06.gNorm_sq :
∀ {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ},
  G.PosSemidef → ∀ (v : Fin d → ℝ), DPTheory.HG06.gNorm G v ^ 2 = DPTheory.HG06.quadForm G v
```

### `DPTheory.HG06.gNorm_add_le` (`theorem`, L719)

```lean
theorem DPTheory.HG06.gNorm_add_le :
∀ {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ},
  G.PosDef →
    ∀ (u v : Fin d → ℝ),
      DPTheory.HG06.gNorm G (u + v) ≤ DPTheory.HG06.gNorm G u + DPTheory.HG06.gNorm G v
```

### `DPTheory.HG06.gNorm_smul` (`theorem`, L725)

```lean
theorem DPTheory.HG06.gNorm_smul :
∀ {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ},
  G.PosDef →
    ∀ (c : ℝ) (v : Fin d → ℝ), DPTheory.HG06.gNorm G (c • v) = |c| * DPTheory.HG06.gNorm G v
```

### `DPTheory.HG06.gNorm_sub_comm` (`theorem`, L729)

```lean
theorem DPTheory.HG06.gNorm_sub_comm :
∀ {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ},
  G.PosDef → ∀ (u v : Fin d → ℝ), DPTheory.HG06.gNorm G (u - v) = DPTheory.HG06.gNorm G (v - u)
```

### `DPTheory.HG06.gNorm_inv_add_le` (`theorem`, L735)

```lean
theorem DPTheory.HG06.gNorm_inv_add_le :
∀ {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ},
  G.PosDef →
    ∀ (u v : Fin d → ℝ),
      DPTheory.HG06.gNorm G⁻¹ (u + v) ≤ DPTheory.HG06.gNorm G⁻¹ u + DPTheory.HG06.gNorm G⁻¹ v
```

### `DPTheory.HG06.gNorm_inv_sum_le` (`theorem`, L739)

```lean
theorem DPTheory.HG06.gNorm_inv_sum_le :
∀ {ι : Type u_1} {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ},
  G.PosDef →
    ∀ (s : Finset ι) (f : ι → Fin d → ℝ),
      DPTheory.HG06.gNorm G⁻¹ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, DPTheory.HG06.gNorm G⁻¹ (f i)
```

### `DPTheory.HG06.abs_dotProduct_le_gNorm_inv_mul_gNorm` (`theorem`, L752)

```lean
theorem DPTheory.HG06.abs_dotProduct_le_gNorm_inv_mul_gNorm :
∀ {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ},
  G.PosDef → ∀ (x v : Fin d → ℝ), |x ⬝ᵥ v| ≤ DPTheory.HG06.gNorm G⁻¹ x * DPTheory.HG06.gNorm G v
```

### `DPTheory.HG06.quadForm_eigenvector_col` (`theorem`, L769)

```lean
theorem DPTheory.HG06.quadForm_eigenvector_col :
∀ {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) (k : Fin d),
  have U := ↑hA.eigenvectorUnitary;
  have u := fun j => U j k;
  DPTheory.HG06.sqNorm u = 1 ∧ DPTheory.HG06.quadForm A u = hA.eigenvalues k
```

### `DPTheory.HG06.psdLe_inv_of_psdLe` (`theorem`, L794)

```lean
theorem DPTheory.HG06.psdLe_inv_of_psdLe :
∀ {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ},
  A.PosDef → B.PosDef → DPTheory.HG06.psdLe A B → DPTheory.HG06.psdLe B⁻¹ A⁻¹
```

### `DPTheory.HG06.outerProd_psdLe_of_leverage` (`theorem`, L882)

```lean
theorem DPTheory.HG06.outerProd_psdLe_of_leverage :
∀ {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ},
  G.PosDef →
    ∀ {x : Fin d → ℝ} {t : ℝ},
      DPTheory.HG06.quadForm G⁻¹ x ≤ t → DPTheory.HG06.psdLe (DPTheory.HG06.outerProd x) (t • G)
```

### `DPTheory.HG06.quadForm_inv_le_of_smul_psdLe` (`theorem`, L899)

```lean
theorem DPTheory.HG06.quadForm_inv_le_of_smul_psdLe :
∀ {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ},
  A.PosDef →
    B.PosDef →
      ∀ {c : ℝ},
        0 < c →
          DPTheory.HG06.psdLe (c • B) A →
            ∀ (x : Fin d → ℝ), DPTheory.HG06.quadForm A⁻¹ x ≤ c⁻¹ * DPTheory.HG06.quadForm B⁻¹ x
```

### `DPTheory.HG06.nuclearNorm_nonneg` (`theorem`, L920)

```lean
theorem DPTheory.HG06.nuclearNorm_nonneg :
∀ {d : ℕ} {E : Matrix (Fin d) (Fin d) ℝ} (hE : E.IsHermitian), 0 ≤ DPTheory.HG06.nuclearNorm E hE
```

### `DPTheory.HG06.nuclearNorm_weighted_outerProd_sum_le` (`theorem`, L924)

```lean
theorem DPTheory.HG06.nuclearNorm_weighted_outerProd_sum_le :
∀ {α : Type u_1} {d : ℕ} (s : Finset α) (c : α → ℝ) (y : α → Fin d → ℝ)
  (hE : (∑ a ∈ s, c a • DPTheory.HG06.outerProd (y a)).IsHermitian),
  DPTheory.HG06.nuclearNorm (∑ a ∈ s, c a • DPTheory.HG06.outerProd (y a)) hE ≤
    ∑ a ∈ s, |c a| * DPTheory.HG06.sqNorm (y a)
```

### `DPTheory.HG06.abs_eigenvalue_le_nuclearNorm` (`theorem`, L965)

```lean
theorem DPTheory.HG06.abs_eigenvalue_le_nuclearNorm :
∀ {d : ℕ} {E : Matrix (Fin d) (Fin d) ℝ} (hE : E.IsHermitian) (i : Fin d),
  |hE.eigenvalues i| ≤ DPTheory.HG06.nuclearNorm E hE
```

### `DPTheory.HG06.abs_quadForm_le_nuclearNorm` (`theorem`, L969)

```lean
theorem DPTheory.HG06.abs_quadForm_le_nuclearNorm :
∀ {d : ℕ} {E : Matrix (Fin d) (Fin d) ℝ} (hE : E.IsHermitian) (v : Fin d → ℝ),
  |DPTheory.HG06.quadForm E v| ≤ DPTheory.HG06.nuclearNorm E hE * DPTheory.HG06.sqNorm v
```

### `DPTheory.HG06.nuclearNorm_congr` (`theorem`, L997)

```lean
theorem DPTheory.HG06.nuclearNorm_congr :
∀ {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ},
  A = B →
    ∀ (hA : A.IsHermitian) (hB : B.IsHermitian),
      DPTheory.HG06.nuclearNorm A hA = DPTheory.HG06.nuclearNorm B hB
```

### `DPTheory.HG06.abs_log_one_add_le` (`theorem`, L1002)

```lean
theorem DPTheory.HG06.abs_log_one_add_le :
∀ {t : ℝ}, |t| ≤ 1 / 2 → |Real.log (1 + t)| ≤ 2 * |t|
```

### `DPTheory.HG06.gramSet_isHermitian` (`theorem`, L1033)

```lean
theorem DPTheory.HG06.gramSet_isHermitian :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) (S : Finset (Fin n)),
  (DPTheory.HG06.gramSet D S).IsHermitian
```

### `DPTheory.HG06.gramSet_posSemidef` (`theorem`, L1037)

```lean
theorem DPTheory.HG06.gramSet_posSemidef :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) (S : Finset (Fin n)),
  (DPTheory.HG06.gramSet D S).PosSemidef
```

### `DPTheory.HG06.gramSet_mono` (`theorem`, L1045)

```lean
theorem DPTheory.HG06.gramSet_mono :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) {S₁ S₂ : Finset (Fin n)},
  S₁ ⊆ S₂ → DPTheory.HG06.psdLe (DPTheory.HG06.gramSet D S₁) (DPTheory.HG06.gramSet D S₂)
```

### `DPTheory.HG06.gramSet_congr` (`theorem`, L1054)

```lean
theorem DPTheory.HG06.gramSet_congr :
∀ {n d : ℕ} {D D' : DPTheory.HG06.Dataset n d} {S : Finset (Fin n)},
  (∀ i ∈ S, (D i).1 = (D' i).1) → DPTheory.HG06.gramSet D S = DPTheory.HG06.gramSet D' S
```

### `DPTheory.HG06.gramSet_insert_of_not_mem` (`theorem`, L1059)

```lean
theorem DPTheory.HG06.gramSet_insert_of_not_mem :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) {S : Finset (Fin n)} {p : Fin n},
  p ∉ S →
    DPTheory.HG06.gramSet D (insert p S) =
      DPTheory.HG06.outerProd (D p).1 + DPTheory.HG06.gramSet D S
```

### `DPTheory.HG06.gramSet_erase_add` (`theorem`, L1064)

```lean
theorem DPTheory.HG06.gramSet_erase_add :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) {S : Finset (Fin n)} {p : Fin n},
  p ∈ S →
    DPTheory.HG06.gramSet D S =
      DPTheory.HG06.outerProd (D p).1 + DPTheory.HG06.gramSet D (S.erase p)
```

### `DPTheory.HG06.leverage_anti_subset` (`theorem`, L1077)

```lean
theorem DPTheory.HG06.leverage_anti_subset :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) {S₁ S₂ : Finset (Fin n)},
  S₁ ⊆ S₂ →
    (DPTheory.HG06.gramSet D S₁).PosDef →
      ∀ (i : Fin n), DPTheory.HG06.leverage D S₂ i ≤ DPTheory.HG06.leverage D S₁ i
```

### `DPTheory.HG06.isFeasible_union` (`theorem`, L1087)

```lean
theorem DPTheory.HG06.isFeasible_union :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) {t : ℝ} {A B : Finset (Fin n)},
  DPTheory.HG06.IsFeasible D t A →
    DPTheory.HG06.IsFeasible D t B → DPTheory.HG06.IsFeasible D t (A ∪ B)
```

### `DPTheory.HG06.isFeasible_mono_thresh` (`theorem`, L1096)

```lean
theorem DPTheory.HG06.isFeasible_mono_thresh :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) {t₁ t₂ : ℝ},
  t₁ ≤ t₂ →
    ∀ {S : Finset (Fin n)}, DPTheory.HG06.IsFeasible D t₁ S → DPTheory.HG06.IsFeasible D t₂ S
```

### `DPTheory.HG06.subset_greatestFeasible` (`theorem`, L1105)

```lean
theorem DPTheory.HG06.subset_greatestFeasible :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) {t : ℝ} {S : Finset (Fin n)},
  DPTheory.HG06.IsFeasible D t S → S ⊆ DPTheory.HG06.greatestFeasible D t
```

### `DPTheory.HG06.greatestFeasible_isFeasible` (`theorem`, L1112)

```lean
theorem DPTheory.HG06.greatestFeasible_isFeasible :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) {t : ℝ},
  (∃ S, DPTheory.HG06.IsFeasible D t S) →
    DPTheory.HG06.IsFeasible D t (DPTheory.HG06.greatestFeasible D t)
```

### `DPTheory.HG06.greatestFeasible_eq_empty_of_not_exists` (`theorem`, L1137)

```lean
theorem DPTheory.HG06.greatestFeasible_eq_empty_of_not_exists :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) {t : ℝ},
  (¬∃ S, DPTheory.HG06.IsFeasible D t S) → DPTheory.HG06.greatestFeasible D t = ∅
```

### `DPTheory.HG06.greatestFeasible_isFeasible_of_nonempty` (`theorem`, L1146)

```lean
theorem DPTheory.HG06.greatestFeasible_isFeasible_of_nonempty :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) {t : ℝ},
  (DPTheory.HG06.greatestFeasible D t).Nonempty →
    DPTheory.HG06.IsFeasible D t (DPTheory.HG06.greatestFeasible D t)
```

### `DPTheory.HG06.greatestFeasible_mono` (`theorem`, L1153)

```lean
theorem DPTheory.HG06.greatestFeasible_mono :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) {t₁ t₂ : ℝ},
  t₁ ≤ t₂ → DPTheory.HG06.greatestFeasible D t₁ ⊆ DPTheory.HG06.greatestFeasible D t₂
```

### `DPTheory.HG06.peelLoopFuel_eq_greatestFeasible` (`theorem`, L1185)

```lean
theorem DPTheory.HG06.peelLoopFuel_eq_greatestFeasible :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) {t : ℝ} {rule : Finset (Fin n) → Option (Fin n)},
  DPTheory.HG06.ValidPeelRule D t rule →
    ∀ (fuel : ℕ) (S : Finset (Fin n)),
      S.card ≤ fuel →
        DPTheory.HG06.greatestFeasible D t ⊆ S →
          DPTheory.HG06.peelLoopFuel D rule fuel S = DPTheory.HG06.greatestFeasible D t
```

### `DPTheory.HG06.peelLoop_eq_greatestFeasible` (`theorem`, L1232)

```lean
theorem DPTheory.HG06.peelLoop_eq_greatestFeasible :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) {t : ℝ} {rule : Finset (Fin n) → Option (Fin n)},
  DPTheory.HG06.ValidPeelRule D t rule →
    DPTheory.HG06.peelLoop D rule = DPTheory.HG06.greatestFeasible D t
```

### `DPTheory.HG06.thresh_pos` (`theorem`, L1245)

```lean
theorem DPTheory.HG06.thresh_pos :
∀ {ℓ : ℝ} {j : ℕ}, 0 < 8 / ℓ - ↑j → 0 < DPTheory.HG06.thresh ℓ j
```

### `DPTheory.HG06.thresh_lt_one` (`theorem`, L1248)

```lean
theorem DPTheory.HG06.thresh_lt_one :
∀ {ℓ : ℝ} {j : ℕ}, 1 < 8 / ℓ - ↑j → DPTheory.HG06.thresh ℓ j < 1
```

### `DPTheory.HG06.thresh_mono` (`theorem`, L1252)

```lean
theorem DPTheory.HG06.thresh_mono :
∀ {ℓ : ℝ} {j₁ j₂ : ℕ},
  j₁ ≤ j₂ → 0 < 8 / ℓ - ↑j₂ → DPTheory.HG06.thresh ℓ j₁ ≤ DPTheory.HG06.thresh ℓ j₂
```

### `DPTheory.HG06.thresh_shift_identity` (`theorem`, L1258)

```lean
theorem DPTheory.HG06.thresh_shift_identity :
∀ {ℓ : ℝ} {j : ℕ},
  1 < 8 / ℓ - ↑j →
    DPTheory.HG06.thresh ℓ j / (1 - DPTheory.HG06.thresh ℓ j) = DPTheory.HG06.thresh ℓ (j + 1)
```

### `DPTheory.HG06.thresh_le_quarter_ell` (`theorem`, L1269)

```lean
theorem DPTheory.HG06.thresh_le_quarter_ell :
∀ {ℓ : ℝ} {k j : ℕ}, 0 < ℓ → ↑k * ℓ ≤ 1 / 4 → j ≤ 2 * k → DPTheory.HG06.thresh ℓ j ≤ ℓ / 4
```

### `DPTheory.HG06.denom_gt_one_of_kl` (`theorem`, L1282)

```lean
theorem DPTheory.HG06.denom_gt_one_of_kl :
∀ {ℓ : ℝ} {k j : ℕ}, 0 < ℓ → ℓ ≤ 1 / 4 → ↑k * ℓ ≤ 1 / 4 → j ≤ 2 * k → 1 < 8 / ℓ - ↑j
```

### `DPTheory.HG06.greatestFeasible_neighbor_subset` (`theorem`, L1291)

```lean
theorem DPTheory.HG06.greatestFeasible_neighbor_subset :
∀ {n d : ℕ} {D D' : DPTheory.HG06.Dataset n d} {p : Fin n},
  (∀ (i : Fin n), i ≠ p → D i = D' i) →
    ∀ {ℓ : ℝ} {j : ℕ},
      1 < 8 / ℓ - ↑j →
        (DPTheory.HG06.greatestFeasible D (DPTheory.HG06.thresh ℓ j)).erase p ⊆
          DPTheory.HG06.greatestFeasible D' (DPTheory.HG06.thresh ℓ (j + 1))
```

### `DPTheory.HG06.filterScore_le_k` (`theorem`, L1352)

```lean
theorem DPTheory.HG06.filterScore_le_k :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) (ℓ : ℝ) (k : ℕ), DPTheory.HG06.filterScore D ℓ k ≤ k
```

### `DPTheory.HG06.filterScore_le_of_le` (`theorem`, L1356)

```lean
theorem DPTheory.HG06.filterScore_le_of_le :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) (ℓ : ℝ) (k j : ℕ),
  j ≤ k →
    DPTheory.HG06.filterScore D ℓ k ≤
      j + (n - (DPTheory.HG06.greatestFeasible D (DPTheory.HG06.thresh ℓ j)).card)
```

### `DPTheory.HG06.filterScore_neighbor_le_add_two` (`theorem`, L1362)

```lean
theorem DPTheory.HG06.filterScore_neighbor_le_add_two :
∀ {n d : ℕ} {D D' : DPTheory.HG06.Dataset n d},
  DPTheory.HG06.RowReplaceAdj D D' →
    ∀ {ℓ : ℝ} {k : ℕ},
      (∀ j ≤ k, 1 < 8 / ℓ - ↑j) →
        DPTheory.HG06.filterScore D' ℓ k ≤ DPTheory.HG06.filterScore D ℓ k + 2
```

### `DPTheory.HG06.filterScore_neighbor_diff_le_two` (`theorem`, L1394)

```lean
theorem DPTheory.HG06.filterScore_neighbor_diff_le_two :
∀ {n d : ℕ} {D D' : DPTheory.HG06.Dataset n d},
  DPTheory.HG06.RowReplaceAdj D D' →
    ∀ {ℓ : ℝ} {k : ℕ},
      (∀ j ≤ k, 1 < 8 / ℓ - ↑j) →
        |↑(DPTheory.HG06.filterScore D ℓ k) - ↑(DPTheory.HG06.filterScore D' ℓ k)| ≤ 2
```

### `DPTheory.HG06.s1Score_nonneg` (`theorem`, L1409)

```lean
theorem DPTheory.HG06.s1Score_nonneg :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) (ℓ : ℝ) (k : ℕ), 0 ≤ DPTheory.HG06.s1Score D ℓ k
```

### `DPTheory.HG06.abs_s1Score_sub_le_one` (`theorem`, L1414)

```lean
theorem DPTheory.HG06.abs_s1Score_sub_le_one :
∀ {n d : ℕ} {D D' : DPTheory.HG06.Dataset n d},
  DPTheory.HG06.RowReplaceAdj D D' →
    ∀ {ℓ : ℝ} {k : ℕ},
      (∀ j ≤ k, 1 < 8 / ℓ - ↑j) → |DPTheory.HG06.s1Score D ℓ k - DPTheory.HG06.s1Score D' ℓ k| ≤ 1
```

### `DPTheory.HG06.avgWeight_nonneg` (`theorem`, L1437)

```lean
theorem DPTheory.HG06.avgWeight_nonneg :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) (ℓ : ℝ) (k : ℕ) (i : Fin n),
  0 ≤ DPTheory.HG06.avgWeight D ℓ k i
```

### `DPTheory.HG06.avgWeight_le_one` (`theorem`, L1443)

```lean
theorem DPTheory.HG06.avgWeight_le_one :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) (ℓ : ℝ) (k : ℕ) (i : Fin n),
  DPTheory.HG06.avgWeight D ℓ k i ≤ 1
```

### `DPTheory.HG06.weightedGram_isHermitian` (`theorem`, L1461)

```lean
theorem DPTheory.HG06.weightedGram_isHermitian :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) (ℓ : ℝ) (k : ℕ),
  (DPTheory.HG06.weightedGram D ℓ k).IsHermitian
```

### `DPTheory.HG06.weightedGram_posSemidef` (`theorem`, L1465)

```lean
theorem DPTheory.HG06.weightedGram_posSemidef :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) (ℓ : ℝ) (k : ℕ),
  (DPTheory.HG06.weightedGram D ℓ k).PosSemidef
```

### `DPTheory.HG06.greatestFeasible_k_feasible_of_score_lt` (`theorem`, L1475)

```lean
theorem DPTheory.HG06.greatestFeasible_k_feasible_of_score_lt :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) {ℓ : ℝ} {k : ℕ},
  1 ≤ k →
    k < n →
      0 < ℓ →
        ℓ ≤ 1 / 4 →
          ↑k * ℓ ≤ 1 / 4 →
            DPTheory.HG06.filterScore D ℓ k < k →
              DPTheory.HG06.IsFeasible D (DPTheory.HG06.thresh ℓ k)
                  (DPTheory.HG06.greatestFeasible D (DPTheory.HG06.thresh ℓ k)) ∧
                n - (DPTheory.HG06.greatestFeasible D (DPTheory.HG06.thresh ℓ k)).card < k
```

### `DPTheory.HG06.avgWeight_eq_one_of_mem_Sk` (`theorem`, L1501)

```lean
theorem DPTheory.HG06.avgWeight_eq_one_of_mem_Sk :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) {ℓ : ℝ} {k : ℕ},
  1 ≤ k →
    0 < ℓ →
      ℓ ≤ 1 / 4 →
        ↑k * ℓ ≤ 1 / 4 →
          ∀ {i : Fin n},
            i ∈ DPTheory.HG06.greatestFeasible D (DPTheory.HG06.thresh ℓ k) →
              DPTheory.HG06.avgWeight D ℓ k i = 1
```

### `DPTheory.HG06.mem_S2k_of_avgWeight_pos` (`theorem`, L1523)

```lean
theorem DPTheory.HG06.mem_S2k_of_avgWeight_pos :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) {ℓ : ℝ} {k : ℕ},
  0 < ℓ →
    ℓ ≤ 1 / 4 →
      ↑k * ℓ ≤ 1 / 4 →
        ∀ {i : Fin n},
          0 < DPTheory.HG06.avgWeight D ℓ k i →
            i ∈ DPTheory.HG06.greatestFeasible D (DPTheory.HG06.thresh ℓ (2 * k))
```

### `DPTheory.HG06.weightedGram_posDef_and_leverage_le_half` (`theorem`, L1552)

```lean
theorem DPTheory.HG06.weightedGram_posDef_and_leverage_le_half :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) {ℓ : ℝ} {k : ℕ},
  1 ≤ k →
    k < n →
      0 < ℓ →
        ℓ ≤ 1 / 4 →
          ↑k * ℓ ≤ 1 / 4 →
            DPTheory.HG06.filterScore D ℓ k < k →
              (DPTheory.HG06.weightedGram D ℓ k).PosDef ∧
                ∀ (i : Fin n),
                  0 < DPTheory.HG06.avgWeight D ℓ k i →
                    DPTheory.HG06.quadForm (DPTheory.HG06.weightedGram D ℓ k)⁻¹ (D i).1 ≤ ℓ / 2
```

### `DPTheory.HG06.avgWeight_neighbor_l1_bounds` (`theorem`, L1632)

```lean
theorem DPTheory.HG06.avgWeight_neighbor_l1_bounds :
∀ {n d : ℕ} {D D' : DPTheory.HG06.Dataset n d} {p : Fin n},
  (∀ (i : Fin n), i ≠ p → D i = D' i) →
    ∀ {ℓ : ℝ} {k : ℕ},
      1 ≤ k →
        k < n →
          0 < ℓ →
            ℓ ≤ 1 / 4 →
              ↑k * ℓ ≤ 1 / 4 →
                DPTheory.HG06.filterScore D ℓ k < k →
                  DPTheory.HG06.filterScore D' ℓ k < k →
                    ∑ i ∈ Finset.univ.erase p,
                          max (DPTheory.HG06.avgWeight D ℓ k i - DPTheory.HG06.avgWeight D' ℓ k i)
                            0 ≤
                        1 ∧
                      ∑ i ∈ Finset.univ.erase p,
                            max (DPTheory.HG06.avgWeight D' ℓ k i - DPTheory.HG06.avgWeight D ℓ k i)
                              0 ≤
                          1 ∧
                        ∑ i ∈ Finset.univ.erase p,
                                |DPTheory.HG06.avgWeight D ℓ k i -
                                    DPTheory.HG06.avgWeight D' ℓ k i| +
                              DPTheory.HG06.avgWeight D ℓ k p +
                            DPTheory.HG06.avgWeight D' ℓ k p ≤
                          4
```

### `DPTheory.HG06.weightedGram_neighbor_psd_and_cross_leverage` (`theorem`, L1740)

```lean
theorem DPTheory.HG06.weightedGram_neighbor_psd_and_cross_leverage :
∀ {n d : ℕ} {D D' : DPTheory.HG06.Dataset n d} {p : Fin n},
  (∀ (i : Fin n), i ≠ p → D i = D' i) →
    ∀ {ℓ : ℝ} {k : ℕ},
      1 ≤ k →
        k < n →
          0 < ℓ →
            ℓ ≤ 1 / 4 →
              ↑k * ℓ ≤ 1 / 4 →
                DPTheory.HG06.filterScore D ℓ k < k →
                  DPTheory.HG06.filterScore D' ℓ k < k →
                    DPTheory.HG06.psdLe ((1 - 2 * ℓ) • DPTheory.HG06.weightedGram D ℓ k)
                        (DPTheory.HG06.weightedGram D' ℓ k) ∧
                      DPTheory.HG06.psdLe ((1 - 2 * ℓ) • DPTheory.HG06.weightedGram D' ℓ k)
                          (DPTheory.HG06.weightedGram D ℓ k) ∧
                        (∀ (i : Fin n),
                            0 < DPTheory.HG06.avgWeight D ℓ k i →
                              DPTheory.HG06.quadForm (DPTheory.HG06.weightedGram D' ℓ k)⁻¹ (D i).1 ≤
                                ℓ) ∧
                          ∀ (i : Fin n),
                            0 < DPTheory.HG06.avgWeight D' ℓ k i →
                              DPTheory.HG06.quadForm (DPTheory.HG06.weightedGram D ℓ k)⁻¹ (D' i).1 ≤
                                ℓ
```

### `DPTheory.HG06.weightedGram_nuclearNorm_le` (`theorem`, L1862)

```lean
theorem DPTheory.HG06.weightedGram_nuclearNorm_le :
∀ {n d : ℕ} {D D' : DPTheory.HG06.Dataset n d} {p : Fin n},
  (∀ (i : Fin n), i ≠ p → D i = D' i) →
    ∀ {ℓ : ℝ} {k : ℕ},
      1 ≤ k →
        k < n →
          0 < ℓ →
            ℓ ≤ 1 / 4 →
              ↑k * ℓ ≤ 1 / 4 →
                DPTheory.HG06.filterScore D ℓ k < k →
                  DPTheory.HG06.filterScore D' ℓ k < k →
                    ∀ (hG : (DPTheory.HG06.weightedGram D ℓ k).PosDef)
                      (hE :
                        (DPTheory.HG06.pdInvSqrt (DPTheory.HG06.weightedGram D ℓ k) hG *
                              (DPTheory.HG06.weightedGram D' ℓ k -
                                DPTheory.HG06.weightedGram D ℓ k) *
                            DPTheory.HG06.pdInvSqrt (DPTheory.HG06.weightedGram D ℓ k)
                              hG).IsHermitian),
                      DPTheory.HG06.nuclearNorm
                          (DPTheory.HG06.pdInvSqrt (DPTheory.HG06.weightedGram D ℓ k) hG *
                              (DPTheory.HG06.weightedGram D' ℓ k -
                                DPTheory.HG06.weightedGram D ℓ k) *
                            DPTheory.HG06.pdInvSqrt (DPTheory.HG06.weightedGram D ℓ k) hG)
                          hE ≤
                        4 * ℓ
```

### `DPTheory.HG06.softMask_nonneg` (`theorem`, L2008)

```lean
theorem DPTheory.HG06.softMask_nonneg :
∀ (B t : ℝ), 0 ≤ DPTheory.HG06.softMask B t
```

### `DPTheory.HG06.softMask_le_one` (`theorem`, L2011)

```lean
theorem DPTheory.HG06.softMask_le_one :
∀ (B t : ℝ), DPTheory.HG06.softMask B t ≤ 1
```

### `DPTheory.HG06.softMask_eq_one_of_abs_le` (`theorem`, L2014)

```lean
theorem DPTheory.HG06.softMask_eq_one_of_abs_le :
∀ {B t : ℝ}, |t| ≤ B + 1 / 4 → DPTheory.HG06.softMask B t = 1
```

### `DPTheory.HG06.abs_lt_of_softMask_pos` (`theorem`, L2019)

```lean
theorem DPTheory.HG06.abs_lt_of_softMask_pos :
∀ {B t : ℝ}, 0 < DPTheory.HG06.softMask B t → |t| < B + 1 / 2
```

### `DPTheory.HG06.softMask_lipschitz` (`theorem`, L2026)

```lean
theorem DPTheory.HG06.softMask_lipschitz :
∀ (B s t : ℝ), |DPTheory.HG06.softMask B s - DPTheory.HG06.softMask B t| ≤ 4 * |s - t|
```

### `DPTheory.HG06.maskedGram_isHermitian` (`theorem`, L2053)

```lean
theorem DPTheory.HG06.maskedGram_isHermitian :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) (ℓ : ℝ) (k : ℕ) (B : ℝ) (v : Fin d → ℝ),
  (DPTheory.HG06.maskedGram D ℓ k B v).IsHermitian
```

### `DPTheory.HG06.maskedGram_posSemidef` (`theorem`, L2057)

```lean
theorem DPTheory.HG06.maskedGram_posSemidef :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) (ℓ : ℝ) (k : ℕ) (B : ℝ) (v : Fin d → ℝ),
  (DPTheory.HG06.maskedGram D ℓ k B v).PosSemidef
```

### `DPTheory.HG06.maskedGram_psdLe_weightedGram` (`theorem`, L2067)

```lean
theorem DPTheory.HG06.maskedGram_psdLe_weightedGram :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) (ℓ : ℝ) (k : ℕ) (B : ℝ) (v : Fin d → ℝ),
  DPTheory.HG06.psdLe (DPTheory.HG06.maskedGram D ℓ k B v) (DPTheory.HG06.weightedGram D ℓ k)
```

### `DPTheory.HG06.rayleighSet_nonempty` (`theorem`, L2088)

```lean
theorem DPTheory.HG06.rayleighSet_nonempty :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) (ℓ : ℝ) (k : ℕ) (B : ℝ) (v : Fin d → ℝ),
  0 < d →
    {r |
        ∃ u,
          u ≠ 0 ∧
            r =
              DPTheory.HG06.quadForm (DPTheory.HG06.maskedGram D ℓ k B v) u /
                DPTheory.HG06.quadForm (DPTheory.HG06.weightedGram D ℓ k) u}.Nonempty
```

### `DPTheory.HG06.rayleighSet_bddBelow` (`theorem`, L2099)

```lean
theorem DPTheory.HG06.rayleighSet_bddBelow :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) (ℓ : ℝ) (k : ℕ) (B : ℝ) (v : Fin d → ℝ),
  (DPTheory.HG06.weightedGram D ℓ k).PosDef →
    BddBelow
      {r |
        ∃ u,
          u ≠ 0 ∧
            r =
              DPTheory.HG06.quadForm (DPTheory.HG06.maskedGram D ℓ k B v) u /
                DPTheory.HG06.quadForm (DPTheory.HG06.weightedGram D ℓ k) u}
```

### `DPTheory.HG06.rayleighH_nonneg` (`theorem`, L2108)

```lean
theorem DPTheory.HG06.rayleighH_nonneg :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) (ℓ : ℝ) (k : ℕ) (B : ℝ) (v : Fin d → ℝ),
  0 ≤ DPTheory.HG06.rayleighH D ℓ k B v
```

### `DPTheory.HG06.rayleighH_le_one` (`theorem`, L2118)

```lean
theorem DPTheory.HG06.rayleighH_le_one :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) (ℓ : ℝ) (k : ℕ) (B : ℝ) (v : Fin d → ℝ),
  DPTheory.HG06.rayleighH D ℓ k B v ≤ 1
```

### `DPTheory.HG06.rayleighH_mul_quadForm_le` (`theorem`, L2130)

```lean
theorem DPTheory.HG06.rayleighH_mul_quadForm_le :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) (ℓ : ℝ) (k : ℕ) (B : ℝ) (v u : Fin d → ℝ),
  (DPTheory.HG06.weightedGram D ℓ k).PosDef →
    0 < d →
      DPTheory.HG06.rayleighH D ℓ k B v *
          DPTheory.HG06.quadForm (DPTheory.HG06.weightedGram D ℓ k) u ≤
        DPTheory.HG06.quadForm (DPTheory.HG06.maskedGram D ℓ k B v) u
```

### `DPTheory.HG06.le_rayleighH_of_forall` (`theorem`, L2143)

```lean
theorem DPTheory.HG06.le_rayleighH_of_forall :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) (ℓ : ℝ) (k : ℕ) (B : ℝ) (v : Fin d → ℝ),
  (DPTheory.HG06.weightedGram D ℓ k).PosDef →
    0 < d →
      ∀ {c : ℝ},
        (∀ (u : Fin d → ℝ),
            c * DPTheory.HG06.quadForm (DPTheory.HG06.weightedGram D ℓ k) u ≤
              DPTheory.HG06.quadForm (DPTheory.HG06.maskedGram D ℓ k B v) u) →
          c ≤ DPTheory.HG06.rayleighH D ℓ k B v
```

### `DPTheory.HG06.maskedGram_neighbor_diff_psdLe` (`theorem`, L2153)

```lean
theorem DPTheory.HG06.maskedGram_neighbor_diff_psdLe :
∀ {n d : ℕ} {D D' : DPTheory.HG06.Dataset n d} {p : Fin n},
  (∀ (i : Fin n), i ≠ p → D i = D' i) →
    ∀ {ℓ : ℝ} {k : ℕ},
      1 ≤ k →
        k < n →
          0 < ℓ →
            ℓ ≤ 1 / 4 →
              ↑k * ℓ ≤ 1 / 4 →
                DPTheory.HG06.filterScore D ℓ k < k →
                  DPTheory.HG06.filterScore D' ℓ k < k →
                    ∀ (B : ℝ) (v u : Fin d → ℝ),
                      |DPTheory.HG06.quadForm (DPTheory.HG06.maskedGram D' ℓ k B v) u -
                            DPTheory.HG06.quadForm (DPTheory.HG06.maskedGram D ℓ k B v) u| ≤
                        4 * ℓ * DPTheory.HG06.quadForm (DPTheory.HG06.weightedGram D ℓ k) u
```

### `DPTheory.HG06.rayleighH_neighbor_diff_le` (`theorem`, L2272)

```lean
theorem DPTheory.HG06.rayleighH_neighbor_diff_le :
∀ {n d : ℕ} {D D' : DPTheory.HG06.Dataset n d} {p : Fin n},
  (∀ (i : Fin n), i ≠ p → D i = D' i) →
    ∀ {ℓ : ℝ} {k : ℕ},
      1 ≤ k →
        k < n →
          0 < d →
            0 < ℓ →
              ℓ ≤ 1 / 4 →
                ↑k * ℓ ≤ 1 / 4 →
                  DPTheory.HG06.filterScore D ℓ k < k →
                    DPTheory.HG06.filterScore D' ℓ k < k →
                      ∀ (B : ℝ) (v : Fin d → ℝ),
                        |DPTheory.HG06.rayleighH D' ℓ k B v - DPTheory.HG06.rayleighH D ℓ k B v| ≤
                          8 * ℓ
```

### `DPTheory.HG06.rayleighH_lipschitz` (`theorem`, L2369)

```lean
theorem DPTheory.HG06.rayleighH_lipschitz :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) {ℓ : ℝ} {k : ℕ},
  1 ≤ k →
    k < n →
      0 < d →
        0 < ℓ →
          ℓ ≤ 1 / 4 →
            ↑k * ℓ ≤ 1 / 4 →
              DPTheory.HG06.filterScore D ℓ k < k →
                ∀ (B : ℝ) (u v : Fin d → ℝ),
                  |DPTheory.HG06.rayleighH D ℓ k B u - DPTheory.HG06.rayleighH D ℓ k B v| ≤
                    4 * √ℓ * DPTheory.HG06.gNorm (DPTheory.HG06.weightedGram D ℓ k) (u - v)
```

### `DPTheory.HG06.abs_clip_le` (`theorem`, L2456)

```lean
theorem DPTheory.HG06.abs_clip_le :
∀ {M : ℝ}, 0 ≤ M → ∀ (t : ℝ), |DPTheory.HG06.clip M t| ≤ M
```

### `DPTheory.HG06.clip_eq_of_abs_le` (`theorem`, L2463)

```lean
theorem DPTheory.HG06.clip_eq_of_abs_le :
∀ {M t : ℝ}, |t| ≤ M → DPTheory.HG06.clip M t = t
```

### `DPTheory.HG06.clip_mono` (`theorem`, L2468)

```lean
theorem DPTheory.HG06.clip_mono :
∀ (M : ℝ), Monotone (DPTheory.HG06.clip M)
```

### `DPTheory.HG06.clip_lip` (`theorem`, L2473)

```lean
theorem DPTheory.HG06.clip_lip :
∀ (M s t : ℝ), |DPTheory.HG06.clip M s - DPTheory.HG06.clip M t| ≤ |s - t|
```

### `DPTheory.HG06.clip_link_secant_nonneg` (`theorem`, L2485)

```lean
theorem DPTheory.HG06.clip_link_secant_nonneg :
∀ {f : ℝ → ℝ} {B μ M : ℝ},
  DPTheory.HG06.LinkSpec f B μ M →
    ∀ (s t : ℝ), 0 ≤ (DPTheory.HG06.clip M (f s) - DPTheory.HG06.clip M (f t)) * (s - t)
```

### `DPTheory.HG06.clip_link_secant_le_sq` (`theorem`, L2492)

```lean
theorem DPTheory.HG06.clip_link_secant_le_sq :
∀ {f : ℝ → ℝ} {B μ M : ℝ},
  DPTheory.HG06.LinkSpec f B μ M →
    ∀ (s t : ℝ), (DPTheory.HG06.clip M (f s) - DPTheory.HG06.clip M (f t)) * (s - t) ≤ (s - t) ^ 2
```

### `DPTheory.HG06.clip_link_secant_ge_mu` (`theorem`, L2503)

```lean
theorem DPTheory.HG06.clip_link_secant_ge_mu :
∀ {f : ℝ → ℝ} {B μ M : ℝ},
  DPTheory.HG06.LinkSpec f B μ M →
    ∀ {s t : ℝ},
      |s| ≤ B + 1 →
        |t| ≤ B + 1 →
          μ * (s - t) ^ 2 ≤ (DPTheory.HG06.clip M (f s) - DPTheory.HG06.clip M (f t)) * (s - t)
```

### `DPTheory.HG06.gradF_eq_sum` (`theorem`, L2522)

```lean
theorem DPTheory.HG06.gradF_eq_sum :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) (ℓ : ℝ) (k : ℕ) (M : ℝ) (f : ℝ → ℝ) (v : Fin d → ℝ),
  DPTheory.HG06.gradF D ℓ k M f v =
    ∑ i,
      (DPTheory.HG06.avgWeight D ℓ k i *
          (DPTheory.HG06.clip M (f ((D i).1 ⬝ᵥ v)) - DPTheory.HG06.clip M (D i).2 +
            (D i).1 ⬝ᵥ v / ↑n)) •
        (D i).1
```

### `DPTheory.HG06.solverStep_contraction` (`theorem`, L2552)

```lean
theorem DPTheory.HG06.solverStep_contraction :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) {ℓ : ℝ} {k : ℕ} {B μ M : ℝ} {f : ℝ → ℝ},
  1 ≤ n →
    DPTheory.HG06.LinkSpec f B μ M →
      (DPTheory.HG06.weightedGram D ℓ k).PosDef →
        ∀ (u v : Fin d → ℝ),
          DPTheory.HG06.gNorm (DPTheory.HG06.weightedGram D ℓ k)
              (DPTheory.HG06.solverStep D ℓ k M f u - DPTheory.HG06.solverStep D ℓ k M f v) ≤
            (1 - 1 / (2 * ↑n)) * DPTheory.HG06.gNorm (DPTheory.HG06.weightedGram D ℓ k) (u - v)
```

### `DPTheory.HG06.exists_unique_gradF_eq_zero` (`theorem`, L2771)

```lean
theorem DPTheory.HG06.exists_unique_gradF_eq_zero :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) {ℓ : ℝ} {k : ℕ} {B μ M : ℝ} {f : ℝ → ℝ},
  1 ≤ n →
    DPTheory.HG06.LinkSpec f B μ M →
      (DPTheory.HG06.weightedGram D ℓ k).PosDef → ∃! b, DPTheory.HG06.gradF D ℓ k M f b = 0
```

### `DPTheory.HG06.gradF_exactMinimizer_eq_zero` (`theorem`, L2861)

```lean
theorem DPTheory.HG06.gradF_exactMinimizer_eq_zero :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) {ℓ : ℝ} {k : ℕ} {B μ M : ℝ} {f : ℝ → ℝ},
  1 ≤ n →
    DPTheory.HG06.LinkSpec f B μ M →
      (DPTheory.HG06.weightedGram D ℓ k).PosDef →
        DPTheory.HG06.gradF D ℓ k M f (DPTheory.HG06.exactMinimizer D ℓ k M f) = 0
```

### `DPTheory.HG06.gradF_strong_monotone_ridge` (`theorem`, L2877)

```lean
theorem DPTheory.HG06.gradF_strong_monotone_ridge :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) {ℓ : ℝ} {k : ℕ} {B μ M : ℝ} {f : ℝ → ℝ},
  DPTheory.HG06.LinkSpec f B μ M →
    ∀ (u v : Fin d → ℝ),
      (↑n)⁻¹ * DPTheory.HG06.quadForm (DPTheory.HG06.weightedGram D ℓ k) (u - v) ≤
        (DPTheory.HG06.gradF D ℓ k M f u - DPTheory.HG06.gradF D ℓ k M f v) ⬝ᵥ (u - v)
```

### `DPTheory.HG06.rayleighH_ge_one_eighth` (`theorem`, L2924)

```lean
theorem DPTheory.HG06.rayleighH_ge_one_eighth :
∀ {hBar h_b ℓ : ℝ}, 1 / 6 < hBar → |hBar - h_b| ≤ 5 * ℓ → ℓ ≤ 1 / 120 → 1 / 8 ≤ h_b
```

### `DPTheory.HG06.self_bounding_gNorm_sq` (`theorem`, L2931)

```lean
theorem DPTheory.HG06.self_bounding_gNorm_sq :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) {ℓ : ℝ} {k : ℕ} {B : ℝ},
  0 ≤ B →
    0 < d →
      (DPTheory.HG06.weightedGram D ℓ k).PosDef →
        ∀ {b : Fin d → ℝ},
          1 / 8 ≤ DPTheory.HG06.rayleighH D ℓ k B b →
            DPTheory.HG06.quadForm (DPTheory.HG06.weightedGram D ℓ k) b / 8 ≤
                DPTheory.HG06.quadForm (DPTheory.HG06.maskedGram D ℓ k B b) b ∧
              DPTheory.HG06.quadForm (DPTheory.HG06.maskedGram D ℓ k B b) b ≤ ↑n * (B + 1) ^ 2
```

### `DPTheory.HG06.gNorm_le_of_self_bounding` (`theorem`, L2973)

```lean
theorem DPTheory.HG06.gNorm_le_of_self_bounding :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) {ℓ : ℝ} {k : ℕ} {B : ℝ},
  0 ≤ B →
    0 < d →
      (DPTheory.HG06.weightedGram D ℓ k).PosDef →
        ∀ {b : Fin d → ℝ},
          1 / 8 ≤ DPTheory.HG06.rayleighH D ℓ k B b →
            DPTheory.HG06.gNorm (DPTheory.HG06.weightedGram D ℓ k) b ≤ √(8 * ↑n) * (B + 1)
```

### `DPTheory.HG06.neighbor_gradF_at_b_le` (`theorem`, L2985)

```lean
theorem DPTheory.HG06.neighbor_gradF_at_b_le :
∀ {n d : ℕ} {D D' : DPTheory.HG06.Dataset n d} {p : Fin n},
  (∀ (i : Fin n), i ≠ p → D i = D' i) →
    ∀ {ℓ : ℝ} {k : ℕ} {B μ M : ℝ} {f : ℝ → ℝ},
      1 ≤ k →
        k < n →
          0 < d →
            0 < ℓ →
              8 * ℓ ≤ 1 →
                ↑k * ℓ ≤ 1 / 4 →
                  DPTheory.HG06.LinkSpec f B μ M →
                    (B + 1) / √↑n ≤ M →
                      DPTheory.HG06.filterScore D ℓ k < k →
                        DPTheory.HG06.filterScore D' ℓ k < k →
                          ∀ {b : Fin d → ℝ},
                            DPTheory.HG06.gradF D ℓ k M f b = 0 →
                              1 / 8 ≤ DPTheory.HG06.rayleighH D ℓ k B b →
                                DPTheory.HG06.gNorm (DPTheory.HG06.weightedGram D ℓ k)⁻¹
                                    (DPTheory.HG06.gradF D' ℓ k M f b) ≤
                                  12 * M * √ℓ
```

### `DPTheory.HG06.neighbor_local_strong_monotone` (`theorem`, L3138)

```lean
theorem DPTheory.HG06.neighbor_local_strong_monotone :
∀ {n d : ℕ} {D D' : DPTheory.HG06.Dataset n d} {p : Fin n},
  (∀ (i : Fin n), i ≠ p → D i = D' i) →
    ∀ {ℓ : ℝ} {k : ℕ} {B μ M : ℝ} {f : ℝ → ℝ},
      1 ≤ k →
        k < n →
          0 < d →
            0 < ℓ →
              ℓ ≤ 1 / 64 →
                ↑k * ℓ ≤ 1 / 4 →
                  DPTheory.HG06.LinkSpec f B μ M →
                    DPTheory.HG06.filterScore D ℓ k < k →
                      DPTheory.HG06.filterScore D' ℓ k < k →
                        ∀ {b v₁ v₂ : Fin d → ℝ},
                          1 / 8 ≤ DPTheory.HG06.rayleighH D ℓ k B b →
                            DPTheory.HG06.gNorm (DPTheory.HG06.weightedGram D ℓ k) (v₁ - b) ≤
                                1 / (4 * √ℓ) →
                              DPTheory.HG06.gNorm (DPTheory.HG06.weightedGram D ℓ k) (v₂ - b) ≤
                                  1 / (4 * √ℓ) →
                                μ / 16 *
                                    DPTheory.HG06.quadForm (DPTheory.HG06.weightedGram D ℓ k)
                                      (v₁ - v₂) ≤
                                  (DPTheory.HG06.gradF D' ℓ k M f v₁ -
                                      DPTheory.HG06.gradF D' ℓ k M f v₂) ⬝ᵥ
                                    (v₁ - v₂)
```

### `DPTheory.HG06.neighbor_minimizer_trapping` (`theorem`, L3249)

```lean
theorem DPTheory.HG06.neighbor_minimizer_trapping :
∀ {n d : ℕ} {D D' : DPTheory.HG06.Dataset n d} {p : Fin n},
  (∀ (i : Fin n), i ≠ p → D i = D' i) →
    ∀ {ℓ : ℝ} {k : ℕ} {B μ M : ℝ} {f : ℝ → ℝ},
      1 ≤ k →
        k < n →
          0 < d →
            0 < ℓ →
              ℓ ≤ 1 / 64 →
                ↑k * ℓ ≤ 1 / 4 →
                  DPTheory.HG06.LinkSpec f B μ M →
                    (B + 1) / √↑n ≤ M →
                      192 * M * ℓ / μ < 1 / 4 →
                        DPTheory.HG06.filterScore D ℓ k < k →
                          DPTheory.HG06.filterScore D' ℓ k < k →
                            ∀ {b b' : Fin d → ℝ},
                              DPTheory.HG06.gradF D ℓ k M f b = 0 →
                                DPTheory.HG06.gradF D' ℓ k M f b' = 0 →
                                  1 / 8 ≤ DPTheory.HG06.rayleighH D ℓ k B b →
                                    DPTheory.HG06.gNorm (DPTheory.HG06.weightedGram D ℓ k)
                                          (b' - b) ≤
                                        192 * M * √ℓ / μ ∧
                                      DPTheory.HG06.gNorm (DPTheory.HG06.weightedGram D ℓ k)
                                          (b' - b) ≤
                                        1 / (4 * √ℓ)
```

### `DPTheory.HG06.neighbor_approx_and_certificate_sensitivity` (`theorem`, L3356)

```lean
theorem DPTheory.HG06.neighbor_approx_and_certificate_sensitivity :
∀ {n d : ℕ} {D D' : DPTheory.HG06.Dataset n d} {p : Fin n},
  (∀ (i : Fin n), i ≠ p → D i = D' i) →
    ∀ {ℓ : ℝ} {k : ℕ} {B μ M : ℝ} {f : ℝ → ℝ},
      1 ≤ k →
        k < n →
          0 < d →
            0 < ℓ →
              ℓ ≤ 1 / 120 →
                ↑k * ℓ ≤ 1 / 4 →
                  DPTheory.HG06.LinkSpec f B μ M →
                    (B + 1) / √↑n ≤ M →
                      (↑n ^ 2)⁻¹ ≤ √ℓ →
                        192 * M * ℓ / μ < 1 / 4 →
                          DPTheory.HG06.filterScore D ℓ k < k →
                            DPTheory.HG06.filterScore D' ℓ k < k →
                              ∀ {b b' bBar bBar' : Fin d → ℝ} {hBar hBar' : ℝ},
                                DPTheory.HG06.gradF D ℓ k M f b = 0 →
                                  DPTheory.HG06.gradF D' ℓ k M f b' = 0 →
                                    DPTheory.HG06.gNorm (DPTheory.HG06.weightedGram D ℓ k)
                                          (bBar - b) ≤
                                        (↑n ^ 2)⁻¹ →
                                      DPTheory.HG06.gNorm (DPTheory.HG06.weightedGram D' ℓ k)
                                            (bBar' - b') ≤
                                          (↑n ^ 2)⁻¹ →
                                        |hBar - DPTheory.HG06.rayleighH D ℓ k B bBar| ≤ ℓ →
                                          |hBar' - DPTheory.HG06.rayleighH D' ℓ k B bBar'| ≤ ℓ →
                                            1 / 6 < hBar →
                                              DPTheory.HG06.gNorm (DPTheory.HG06.weightedGram D ℓ k)
                                                    (bBar' - bBar) ≤
                                                  200 * M * √ℓ / μ ∧
                                                |hBar' - hBar| ≤ 1024 * M * ℓ / μ
```

### `DPTheory.HG06.safetyScore_nonneg` (`theorem`, L3476)

```lean
theorem DPTheory.HG06.safetyScore_nonneg :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) {ℓ : ℝ},
  0 < ℓ →
    ∀ (k : ℕ) {M μ : ℝ},
      0 < M →
        0 < μ →
          ∀ (hBar : DPTheory.HG06.Dataset n d → ℝ), 0 ≤ DPTheory.HG06.safetyScore D ℓ k M μ hBar
```

### `DPTheory.HG06.abs_safetyScore_sub_le_one` (`theorem`, L3484)

```lean
theorem DPTheory.HG06.abs_safetyScore_sub_le_one :
∀ {n d : ℕ} {D D' : DPTheory.HG06.Dataset n d},
  DPTheory.HG06.RowReplaceAdj D D' →
    ∀ {ℓ : ℝ} {k : ℕ} {B μ M : ℝ} {f : ℝ → ℝ},
      1 ≤ k →
        k < n →
          0 < d →
            0 < ℓ →
              ℓ ≤ 1 / 120 →
                ↑k * ℓ ≤ 1 / 4 →
                  DPTheory.HG06.LinkSpec f B μ M →
                    (B + 1) / √↑n ≤ M →
                      (↑n ^ 2)⁻¹ ≤ √ℓ →
                        192 * M * ℓ / μ < 1 / 4 →
                          ∀ (bBar : DPTheory.HG06.Dataset n d → Fin d → ℝ)
                            (hBar : DPTheory.HG06.Dataset n d → ℝ),
                            (∀ (X : DPTheory.HG06.Dataset n d),
                                DPTheory.HG06.filterScore X ℓ k < k →
                                  DPTheory.HG06.gNorm (DPTheory.HG06.weightedGram X ℓ k)
                                      (bBar X - DPTheory.HG06.exactMinimizer X ℓ k M f) ≤
                                    (↑n ^ 2)⁻¹) →
                              (∀ (X : DPTheory.HG06.Dataset n d),
                                  DPTheory.HG06.filterScore X ℓ k < k →
                                    |hBar X - DPTheory.HG06.rayleighH X ℓ k B (bBar X)| ≤ ℓ) →
                                |DPTheory.HG06.safetyScore D ℓ k M μ hBar -
                                      DPTheory.HG06.safetyScore D' ℓ k M μ hBar| ≤
                                  1
```

### `DPTheory.HG06.instIsProbabilityMeasureStdGaussian` (`theorem`, L3630)

```lean
theorem DPTheory.HG06.instIsProbabilityMeasureStdGaussian :
∀ (d : ℕ), MeasureTheory.IsProbabilityMeasure (DPTheory.HG06.stdGaussian d)
```

### `DPTheory.HG06.pi_gaussianReal_eq_withDensity` (`theorem`, L3634)

```lean
theorem DPTheory.HG06.pi_gaussianReal_eq_withDensity :
∀ {d : ℕ} (m : Fin d → ℝ) (v : Fin d → NNReal),
  (∀ (i : Fin d), v i ≠ 0) →
    (MeasureTheory.Measure.pi fun i => ProbabilityTheory.gaussianReal (m i) (v i)) =
      MeasureTheory.volume.withDensity fun z => ∏ i, ProbabilityTheory.gaussianPDF (m i) (v i) (z i)
```

### `DPTheory.HG06.stdGaussian_eq_withDensity` (`theorem`, L3686)

```lean
theorem DPTheory.HG06.stdGaussian_eq_withDensity :
∀ (d : ℕ),
  DPTheory.HG06.stdGaussian d =
    MeasureTheory.volume.withDensity fun z =>
      ENNReal.ofReal ((√(2 * Real.pi))⁻¹ ^ d * Real.exp (-DPTheory.HG06.sqNorm z / 2))
```

### `DPTheory.HG06.stdGaussian_map_orthogonal` (`theorem`, L3702)

```lean
theorem DPTheory.HG06.stdGaussian_map_orthogonal :
∀ {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ},
  Q.transpose * Q = 1 →
    MeasureTheory.Measure.map Q.mulVec (DPTheory.HG06.stdGaussian d) = DPTheory.HG06.stdGaussian d
```

### `DPTheory.HG06.lintegral_exp_quarter_sq_gaussianReal` (`theorem`, L3751)

```lean
theorem DPTheory.HG06.lintegral_exp_quarter_sq_gaussianReal :
∫⁻ (x : ℝ), ENNReal.ofReal (Real.exp (x ^ 2 / 4)) ∂ProbabilityTheory.gaussianReal 0 1 =
  ENNReal.ofReal √2
```

### `DPTheory.HG06.lintegral_exp_mul_gaussianReal` (`theorem`, L3782)

```lean
theorem DPTheory.HG06.lintegral_exp_mul_gaussianReal :
∀ (a : ℝ),
  ∫⁻ (x : ℝ), ENNReal.ofReal (Real.exp (a * x)) ∂ProbabilityTheory.gaussianReal 0 1 =
    ENNReal.ofReal (Real.exp (a ^ 2 / 2))
```

### `DPTheory.HG06.lintegral_exp_linear_stdGaussian` (`theorem`, L3807)

```lean
theorem DPTheory.HG06.lintegral_exp_linear_stdGaussian :
∀ {d : ℕ} (a : Fin d → ℝ),
  ∫⁻ (z : Fin d → ℝ), ENNReal.ofReal (Real.exp (∑ i, a i * z i)) ∂DPTheory.HG06.stdGaussian d =
    ENNReal.ofReal (Real.exp (DPTheory.HG06.sqNorm a / 2))
```

### `DPTheory.HG06.lintegral_exp_quarter_sqNorm_stdGaussian` (`theorem`, L3833)

```lean
theorem DPTheory.HG06.lintegral_exp_quarter_sqNorm_stdGaussian :
∀ (d : ℕ),
  ∫⁻ (z : Fin d → ℝ),
      ENNReal.ofReal (Real.exp (DPTheory.HG06.sqNorm z / 4)) ∂DPTheory.HG06.stdGaussian d =
    ENNReal.ofReal (√2 ^ d)
```

### `DPTheory.HG06.stdGaussian_convex_sq_tail` (`theorem`, L3864)

```lean
theorem DPTheory.HG06.stdGaussian_convex_sq_tail :
∀ {d : ℕ} (w : Fin d → ℝ),
  (∀ (i : Fin d), 0 ≤ w i) →
    ∑ i, w i = 1 →
      ∀ (D_param : ℝ),
        (DPTheory.HG06.stdGaussian d) {z | 4 * D_param < ∑ i, w i * z i ^ 2} ≤
          ENNReal.ofReal (√2 * Real.exp (-D_param))
```

### `DPTheory.HG06.stdGaussian_linear_tail` (`theorem`, L3941)

```lean
theorem DPTheory.HG06.stdGaussian_linear_tail :
∀ {d : ℕ} (a : Fin d → ℝ) {ε D_param : ℝ},
  0 < ε →
    0 < D_param →
      DPTheory.HG06.sqNorm a ≤ ε ^ 2 / (256 * D_param) →
        (DPTheory.HG06.stdGaussian d) {z | ε / 8 < ∑ i, a i * z i} ≤
          ENNReal.ofReal (Real.exp (-2 * D_param))
```

### `DPTheory.HG06.measurable_gaussianRelease_map` (`theorem`, L4007)

```lean
theorem DPTheory.HG06.measurable_gaussianRelease_map :
∀ {d : ℕ} (bBar : Fin d → ℝ) (G : Matrix (Fin d) (Fin d) ℝ) (hG : G.PosDef) (τ : ℝ),
  Measurable fun z => bBar + τ • (DPTheory.HG06.pdInvSqrt G hG).mulVec z
```

### `DPTheory.HG06.instIsProbabilityMeasureGaussianRelease` (`theorem`, L4012)

```lean
theorem DPTheory.HG06.instIsProbabilityMeasureGaussianRelease :
∀ {d : ℕ} (bBar : Fin d → ℝ) (G : Matrix (Fin d) (Fin d) ℝ) (hG : G.PosDef) (τ : ℝ),
  MeasureTheory.IsProbabilityMeasure (DPTheory.HG06.gaussianRelease bBar G hG τ)
```

### `DPTheory.HG06.gaussianRelease_epsDeltaClose` (`theorem`, L4018)

```lean
theorem DPTheory.HG06.gaussianRelease_epsDeltaClose :
∀ {d : ℕ} {bBar bBar' : Fin d → ℝ} {G G' : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef)
  (hG' : G'.PosDef) {τ ℓ ε δ D_param : ℝ},
  0 < τ →
    0 < ℓ →
      4 * ℓ ≤ 1 / 2 →
        0 < ε →
          ε ≤ 1 →
            0 < D_param →
              Real.exp (-D_param) ≤ δ / 16 →
                ∀
                  (hE_herm :
                    (DPTheory.HG06.pdInvSqrt G hG * (G' - G) *
                        DPTheory.HG06.pdInvSqrt G hG).IsHermitian),
                  DPTheory.HG06.nuclearNorm
                        (DPTheory.HG06.pdInvSqrt G hG * (G' - G) * DPTheory.HG06.pdInvSqrt G hG)
                        hE_herm ≤
                      4 * ℓ →
                    DPTheory.HG06.eucNorm
                          (τ⁻¹ • (DPTheory.HG06.pdSqrt G hG).mulVec (bBar - bBar')) ≤
                        ε / (32 * √D_param) →
                      4 * ℓ + 8 * D_param * ℓ + ε / 8 + ε ^ 2 / (1024 * D_param) ≤ ε / 2 →
                        DPTheory.EpsDeltaClose (DPTheory.HG06.gaussianRelease bBar G hG τ)
                          (DPTheory.HG06.gaussianRelease bBar' G' hG' τ) (ε / 2) (δ / 4)
```

### `DPTheory.HG06.laplaceTailProb_bounds` (`theorem`, L4475)

```lean
theorem DPTheory.HG06.laplaceTailProb_bounds :
∀ {b : ℝ},
  0 < b → ∀ (x : ℝ), 0 < DPTheory.HG06.laplaceTailProb b x ∧ DPTheory.HG06.laplaceTailProb b x < 1
```

### `DPTheory.HG06.laplaceTailProb_pureDP` (`theorem`, L4487)

```lean
theorem DPTheory.HG06.laplaceTailProb_pureDP :
∀ {b : ℝ},
  0 < b →
    ∀ {x y : ℝ},
      |x - y| ≤ 1 →
        DPTheory.HG06.laplaceTailProb b x ≤ Real.exp (1 / b) * DPTheory.HG06.laplaceTailProb b y ∧
          1 - DPTheory.HG06.laplaceTailProb b x ≤
            Real.exp (1 / b) * (1 - DPTheory.HG06.laplaceTailProb b y)
```

### `DPTheory.HG06.gatePassProb_bounds` (`theorem`, L4562)

```lean
theorem DPTheory.HG06.gatePassProb_bounds :
∀ {ε : ℝ},
  0 < ε →
    ∀ (D_param s : ℝ),
      0 ≤ DPTheory.HG06.gatePassProb ε D_param s ∧ DPTheory.HG06.gatePassProb ε D_param s ≤ 1
```

### `DPTheory.HG06.gatePassProb_le_of_le_one` (`theorem`, L4570)

```lean
theorem DPTheory.HG06.gatePassProb_le_of_le_one :
∀ {ε δ D_param s : ℝ},
  0 < ε →
    0 < D_param →
      Real.exp (-D_param) ≤ δ / 16 → s ≤ 1 → DPTheory.HG06.gatePassProb ε D_param s ≤ δ / 32
```

### `DPTheory.HG06.glmMechanism_isProbabilityMeasure` (`theorem`, L4612)

```lean
theorem DPTheory.HG06.glmMechanism_isProbabilityMeasure :
∀ {n d : ℕ} (ℓ : ℝ) (k : ℕ) (M μ : ℝ) {ε : ℝ},
  0 < ε →
    ∀ (D_param τ : ℝ) (bBar : DPTheory.HG06.Dataset n d → Fin d → ℝ)
      (hBar : DPTheory.HG06.Dataset n d → ℝ) (D : DPTheory.HG06.Dataset n d),
      MeasureTheory.IsProbabilityMeasure
        (DPTheory.HG06.glmMechanism ℓ k M μ ε D_param τ bBar hBar D)
```

### `DPTheory.HG06.glmMechanism_probApproxDP_quarter` (`theorem`, L4631)

```lean
theorem DPTheory.HG06.glmMechanism_probApproxDP_quarter :
∀ {n d : ℕ} {ℓ : ℝ} {k : ℕ} {B μ M ε δ D_param τ : ℝ} {f : ℝ → ℝ},
  1 ≤ k →
    k < n →
      0 < d →
        0 < ℓ →
          ℓ ≤ 1 / 120 →
            ↑k * ℓ ≤ 1 / 4 →
              DPTheory.HG06.LinkSpec f B μ M →
                (B + 1) / √↑n ≤ M →
                  (↑n ^ 2)⁻¹ ≤ √ℓ →
                    192 * M * ℓ / μ < 1 / 4 →
                      0 < ε →
                        ε ≤ 1 →
                          0 < δ →
                            0 < D_param →
                              Real.exp (-D_param) ≤ δ / 16 →
                                0 < τ →
                                  6400 * M * √(ℓ * D_param) / (μ * ε) ≤ τ →
                                    4 * ℓ + 8 * D_param * ℓ + ε / 8 + ε ^ 2 / (1024 * D_param) ≤
                                        ε / 2 →
                                      ∀ (bBar : DPTheory.HG06.Dataset n d → Fin d → ℝ)
                                        (hBar : DPTheory.HG06.Dataset n d → ℝ),
                                        (∀ (X : DPTheory.HG06.Dataset n d),
                                            DPTheory.HG06.filterScore X ℓ k < k →
                                              DPTheory.HG06.gNorm (DPTheory.HG06.weightedGram X ℓ k)
                                                  (bBar X -
                                                    DPTheory.HG06.exactMinimizer X ℓ k M f) ≤
                                                (↑n ^ 2)⁻¹) →
                                          (∀ (X : DPTheory.HG06.Dataset n d),
                                              DPTheory.HG06.filterScore X ℓ k < k →
                                                |hBar X -
                                                      DPTheory.HG06.rayleighH X ℓ k B (bBar X)| ≤
                                                  ℓ) →
                                            DPTheory.ProbApproxDP
                                              (DPTheory.HG06.glmMechanism ℓ k M μ ε D_param τ bBar
                                                hBar)
                                              DPTheory.HG06.RowReplaceAdj ε (δ / 4)
```

### `DPTheory.HG06.glmMechanism_probApproxDP` (`theorem`, L4880)

```lean
theorem DPTheory.HG06.glmMechanism_probApproxDP :
∀ {n d : ℕ} {ℓ : ℝ} {k : ℕ} {B μ M ε δ D_param τ : ℝ} {f : ℝ → ℝ},
  1 ≤ k →
    k < n →
      0 < d →
        0 < ℓ →
          ℓ ≤ 1 / 120 →
            ↑k * ℓ ≤ 1 / 4 →
              DPTheory.HG06.LinkSpec f B μ M →
                (B + 1) / √↑n ≤ M →
                  (↑n ^ 2)⁻¹ ≤ √ℓ →
                    192 * M * ℓ / μ < 1 / 4 →
                      0 < ε →
                        ε ≤ 1 →
                          0 < δ →
                            0 < D_param →
                              Real.exp (-D_param) ≤ δ / 16 →
                                0 < τ →
                                  6400 * M * √(ℓ * D_param) / (μ * ε) ≤ τ →
                                    4 * ℓ + 8 * D_param * ℓ + ε / 8 + ε ^ 2 / (1024 * D_param) ≤
                                        ε / 2 →
                                      ∀ (bBar : DPTheory.HG06.Dataset n d → Fin d → ℝ)
                                        (hBar : DPTheory.HG06.Dataset n d → ℝ),
                                        (∀ (X : DPTheory.HG06.Dataset n d),
                                            DPTheory.HG06.filterScore X ℓ k < k →
                                              DPTheory.HG06.gNorm (DPTheory.HG06.weightedGram X ℓ k)
                                                  (bBar X -
                                                    DPTheory.HG06.exactMinimizer X ℓ k M f) ≤
                                                (↑n ^ 2)⁻¹) →
                                          (∀ (X : DPTheory.HG06.Dataset n d),
                                              DPTheory.HG06.filterScore X ℓ k < k →
                                                |hBar X -
                                                      DPTheory.HG06.rayleighH X ℓ k B (bBar X)| ≤
                                                  ℓ) →
                                            DPTheory.ProbApproxDP
                                              (DPTheory.HG06.glmMechanism ℓ k M μ ε D_param τ bBar
                                                hBar)
                                              DPTheory.HG06.RowReplaceAdj ε δ
```

### `DPTheory.HG06.solverIter_dist_le` (`theorem`, L4916)

```lean
theorem DPTheory.HG06.solverIter_dist_le :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) {ℓ : ℝ} {k : ℕ} {B μ M : ℝ} {f : ℝ → ℝ},
  1 ≤ n →
    DPTheory.HG06.LinkSpec f B μ M →
      (DPTheory.HG06.weightedGram D ℓ k).PosDef →
        ∀ (m : ℕ) (v₀ : Fin d → ℝ),
          DPTheory.HG06.gNorm (DPTheory.HG06.weightedGram D ℓ k)
              (DPTheory.HG06.solverIter D ℓ k M f m v₀ - DPTheory.HG06.exactMinimizer D ℓ k M f) ≤
            (1 - 1 / (2 * ↑n)) ^ m *
              DPTheory.HG06.gNorm (DPTheory.HG06.weightedGram D ℓ k)
                (v₀ - DPTheory.HG06.exactMinimizer D ℓ k M f)
```

### `DPTheory.HG06.gNorm_inv_weighted_sum_le` (`theorem`, L4948)

```lean
theorem DPTheory.HG06.gNorm_inv_weighted_sum_le :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) {ℓ : ℝ} {k : ℕ},
  (DPTheory.HG06.weightedGram D ℓ k).PosDef →
    ∀ (c : Fin n → ℝ),
      DPTheory.HG06.gNorm (DPTheory.HG06.weightedGram D ℓ k)⁻¹
          (∑ i, (DPTheory.HG06.avgWeight D ℓ k i * c i) • (D i).1) ≤
        √(∑ i, DPTheory.HG06.avgWeight D ℓ k i * c i ^ 2)
```

### `DPTheory.HG06.gNorm_exactMinimizer_le_worst_case` (`theorem`, L5012)

```lean
theorem DPTheory.HG06.gNorm_exactMinimizer_le_worst_case :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) {ℓ : ℝ} {k : ℕ} {B μ M : ℝ} {f : ℝ → ℝ},
  1 ≤ n →
    DPTheory.HG06.LinkSpec f B μ M →
      (DPTheory.HG06.weightedGram D ℓ k).PosDef →
        DPTheory.HG06.gNorm (DPTheory.HG06.weightedGram D ℓ k)
            (DPTheory.HG06.exactMinimizer D ℓ k M f) ≤
          2 * M * ↑n * √↑n
```

### `DPTheory.HG06.solverIter_le_inv_n_sq` (`theorem`, L5068)

```lean
theorem DPTheory.HG06.solverIter_le_inv_n_sq :
∀ {n d : ℕ} (D : DPTheory.HG06.Dataset n d) {ℓ : ℝ} {k : ℕ} {B μ M : ℝ} {f : ℝ → ℝ},
  1 ≤ n →
    DPTheory.HG06.LinkSpec f B μ M →
      (DPTheory.HG06.weightedGram D ℓ k).PosDef →
        ∀ {m : ℕ},
          2 * ↑n * Real.log (4 * M * ↑n ^ 4) ≤ ↑m →
            DPTheory.HG06.gNorm (DPTheory.HG06.weightedGram D ℓ k)
                (DPTheory.HG06.solverIter D ℓ k M f m 0 - DPTheory.HG06.exactMinimizer D ℓ k M f) ≤
              (↑n ^ 2)⁻¹
```

### `DPTheory.HG06.gramSet_transformDataset` (`theorem`, L5122)

```lean
theorem DPTheory.HG06.gramSet_transformDataset :
∀ {n d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (D : DPTheory.HG06.Dataset n d) (S : Finset (Fin n)),
  DPTheory.HG06.gramSet (DPTheory.HG06.transformDataset A D) S =
    A * DPTheory.HG06.gramSet D S * A.transpose
```

### `DPTheory.HG06.posDef_conj_of_det_ne_zero` (`theorem`, L5129)

```lean
theorem DPTheory.HG06.posDef_conj_of_det_ne_zero :
∀ {d : ℕ} {A M : Matrix (Fin d) (Fin d) ℝ}, A.det ≠ 0 → ((A * M * A.transpose).PosDef ↔ M.PosDef)
```

### `DPTheory.HG06.leverage_transformDataset` (`theorem`, L5172)

```lean
theorem DPTheory.HG06.leverage_transformDataset :
∀ {n d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ},
  A.det ≠ 0 →
    ∀ (D : DPTheory.HG06.Dataset n d) (S : Finset (Fin n)),
      (DPTheory.HG06.gramSet D S).PosDef →
        ∀ (i : Fin n),
          DPTheory.HG06.leverage (DPTheory.HG06.transformDataset A D) S i =
            DPTheory.HG06.leverage D S i
```

### `DPTheory.HG06.affine_equivariance` (`theorem`, L5195)

```lean
theorem DPTheory.HG06.affine_equivariance :
∀ {n d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ},
  A.det ≠ 0 →
    ∀ (D : DPTheory.HG06.Dataset n d) (ℓ : ℝ) (k : ℕ) (B : ℝ),
      (∀ (t : ℝ),
          DPTheory.HG06.greatestFeasible (DPTheory.HG06.transformDataset A D) t =
            DPTheory.HG06.greatestFeasible D t) ∧
        DPTheory.HG06.filterScore (DPTheory.HG06.transformDataset A D) ℓ k =
            DPTheory.HG06.filterScore D ℓ k ∧
          DPTheory.HG06.avgWeight (DPTheory.HG06.transformDataset A D) ℓ k =
              DPTheory.HG06.avgWeight D ℓ k ∧
            DPTheory.HG06.weightedGram (DPTheory.HG06.transformDataset A D) ℓ k =
                A * DPTheory.HG06.weightedGram D ℓ k * A.transpose ∧
              ∀ (v : Fin d → ℝ),
                DPTheory.HG06.rayleighH (DPTheory.HG06.transformDataset A D) ℓ k B
                    (A.transpose⁻¹.mulVec v) =
                  DPTheory.HG06.rayleighH D ℓ k B v
```

### `DPTheory.HG06.exactMinimizer_affine_equivariant` (`theorem`, L5302)

```lean
theorem DPTheory.HG06.exactMinimizer_affine_equivariant :
∀ {n d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ},
  A.det ≠ 0 →
    ∀ (D : DPTheory.HG06.Dataset n d) {ℓ : ℝ} {k : ℕ} {B μ M : ℝ} {f : ℝ → ℝ},
      1 ≤ n →
        DPTheory.HG06.LinkSpec f B μ M →
          (DPTheory.HG06.weightedGram D ℓ k).PosDef →
            DPTheory.HG06.exactMinimizer (DPTheory.HG06.transformDataset A D) ℓ k M f =
              A.transpose⁻¹.mulVec (DPTheory.HG06.exactMinimizer D ℓ k M f)
```

### `DPTheory.HG06.predictionNorm_affine_invariant` (`theorem`, L5348)

```lean
theorem DPTheory.HG06.predictionNorm_affine_invariant :
∀ {d : ℕ} {A Sig : Matrix (Fin d) (Fin d) ℝ},
  A.det ≠ 0 →
    ∀ (θ₁ θ₂ : Fin d → ℝ),
      DPTheory.HG06.gNorm (A * Sig * A.transpose)
          (A.transpose⁻¹.mulVec θ₁ - A.transpose⁻¹.mulVec θ₂) =
        DPTheory.HG06.gNorm Sig (θ₁ - θ₂)
```

### `DPTheory.HG06.gradF_transformDataset` (`theorem`, L5363)

```lean
theorem DPTheory.HG06.gradF_transformDataset :
∀ {n d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ},
  A.det ≠ 0 →
    ∀ (D : DPTheory.HG06.Dataset n d) (ℓ : ℝ) (k : ℕ) (M : ℝ) (f : ℝ → ℝ) (v : Fin d → ℝ),
      DPTheory.HG06.gradF (DPTheory.HG06.transformDataset A D) ℓ k M f (A.transpose⁻¹.mulVec v) =
        A.mulVec (DPTheory.HG06.gradF D ℓ k M f v)
```

### `DPTheory.HG06.solverStep_affine_equivariant` (`theorem`, L5396)

```lean
theorem DPTheory.HG06.solverStep_affine_equivariant :
∀ {n d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ},
  A.det ≠ 0 →
    ∀ (D : DPTheory.HG06.Dataset n d) (ℓ : ℝ) (k : ℕ) (M : ℝ) (f : ℝ → ℝ),
      (DPTheory.HG06.weightedGram D ℓ k).PosDef →
        ∀ (v : Fin d → ℝ),
          DPTheory.HG06.solverStep (DPTheory.HG06.transformDataset A D) ℓ k M f
              (A.transpose⁻¹.mulVec v) =
            A.transpose⁻¹.mulVec (DPTheory.HG06.solverStep D ℓ k M f v)
```

### `DPTheory.HG06.solverIter_affine_equivariant` (`theorem`, L5425)

```lean
theorem DPTheory.HG06.solverIter_affine_equivariant :
∀ {n d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ},
  A.det ≠ 0 →
    ∀ (D : DPTheory.HG06.Dataset n d) (ℓ : ℝ) (k : ℕ) (M : ℝ) (f : ℝ → ℝ),
      (DPTheory.HG06.weightedGram D ℓ k).PosDef →
        ∀ (m : ℕ),
          DPTheory.HG06.solverIter (DPTheory.HG06.transformDataset A D) ℓ k M f m 0 =
            A.transpose⁻¹.mulVec (DPTheory.HG06.solverIter D ℓ k M f m 0)
```

### `DPTheory.HG06.gaussianRelease_map_affine` (`theorem`, L5437)

```lean
theorem DPTheory.HG06.gaussianRelease_map_affine :
∀ {d : ℕ} {A G : Matrix (Fin d) (Fin d) ℝ},
  A.det ≠ 0 →
    ∀ (hG : G.PosDef) (hG' : (A * G * A.transpose).PosDef) (bBar : Fin d → ℝ) (τ : ℝ),
      MeasureTheory.Measure.map A.transpose⁻¹.mulVec (DPTheory.HG06.gaussianRelease bBar G hG τ) =
        DPTheory.HG06.gaussianRelease (A.transpose⁻¹.mulVec bBar) (A * G * A.transpose) hG' τ
```

### `DPTheory.HG06.glmMechanism_affine_equivariant` (`theorem`, L5486)

```lean
theorem DPTheory.HG06.glmMechanism_affine_equivariant :
∀ {n d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ},
  A.det ≠ 0 →
    ∀ (ℓ : ℝ) (k : ℕ) (M μ ε D_param τ : ℝ) (bBar : DPTheory.HG06.Dataset n d → Fin d → ℝ)
      (hBar : DPTheory.HG06.Dataset n d → ℝ) (D : DPTheory.HG06.Dataset n d),
      ((DPTheory.HG06.weightedGram D ℓ k).PosDef →
          bBar (DPTheory.HG06.transformDataset A D) = A.transpose⁻¹.mulVec (bBar D)) →
        hBar (DPTheory.HG06.transformDataset A D) = hBar D →
          MeasureTheory.Measure.map (Sum.map id A.transpose⁻¹.mulVec)
              (DPTheory.HG06.glmMechanism ℓ k M μ ε D_param τ bBar hBar D) =
            DPTheory.HG06.glmMechanism ℓ k M μ ε D_param τ bBar hBar
              (DPTheory.HG06.transformDataset A D)
```

### `DPTheory.HG06.stdGaussian_eucNorm_tail` (`theorem`, L5570)

```lean
theorem DPTheory.HG06.stdGaussian_eucNorm_tail :
∀ {d : ℕ} {V H : ℝ},
  3 * ↑d + H ≤ V →
    0 < H →
      (DPTheory.HG06.stdGaussian d) {z | 4 * √V < DPTheory.HG06.eucNorm z} ≤
        ENNReal.ofReal (Real.exp (-H))
```

### `DPTheory.HG06.accuracy_on_good_event` (`theorem`, L5628)

```lean
theorem DPTheory.HG06.accuracy_on_good_event :
∀ {n d : ℕ} {D : DPTheory.HG06.Dataset n d} {Sig : Matrix (Fin d) (Fin d) ℝ},
  Sig.PosDef →
    ∀ {θ_star : Fin d → ℝ} {B K U V q₀ r₀ M a ℓ μ ε D_param H β τ : ℝ} {k : ℕ} {f : ℝ → ℝ},
      1 ≤ n →
        1 ≤ k →
          k < n →
            0 < d →
              DPTheory.HG06.LinkSpec f B μ M →
                1 ≤ K →
                  0 < U →
                    3 * ↑d + H ≤ V →
                      0 < H →
                        Real.exp (-H) ≤ β / 64 →
                          ℓ = 128 * K ^ 2 * U / ↑n →
                            ℓ ≤ 1 / 600 →
                              ↑k * M * ℓ / μ ≤ 1 / 4096 →
                                0 < r₀ →
                                  20 * r₀ ^ 2 ≤ q₀ →
                                    a ≤ μ * r₀ / 8 →
                                      0 < ε →
                                        0 < D_param →
                                          2 + 4 * (D_param + H) / ε ≤ ↑k →
                                            0 < τ →
                                              (↑n ^ 2)⁻¹ ≤ √ℓ →
                                                DPTheory.HG06.GoodDesignEvent D Sig θ_star B K U q₀
                                                    M a ℓ k f →
                                                  ∀ (bBar : DPTheory.HG06.Dataset n d → Fin d → ℝ)
                                                    (hBar : DPTheory.HG06.Dataset n d → ℝ),
                                                    DPTheory.HG06.gNorm
                                                          (DPTheory.HG06.weightedGram D ℓ k)
                                                          (bBar D -
                                                            DPTheory.HG06.exactMinimizer D ℓ k M
                                                              f) ≤
                                                        (↑n ^ 2)⁻¹ →
                                                      |hBar D -
                                                              DPTheory.HG06.rayleighH D ℓ k B
                                                                (bBar D)| ≤
                                                          ℓ →
                                                        DPTheory.HG06.filterScore D ℓ k = 0 ∧
                                                          (∀ (i : Fin n),
                                                              DPTheory.HG06.avgWeight D ℓ k i = 1) ∧
                                                            DPTheory.HG06.safetyScore D ℓ k M μ
                                                                  hBar =
                                                                ↑k / 2 ∧
                                                              (DPTheory.HG06.glmMechanism ℓ k M μ ε
                                                                    D_param τ bBar hBar D)
                                                                  {out |
                                                                    match out with
                                                                    | Sum.inl PUnit.unit => True
                                                                    | Sum.inr θ =>
                                                                      3 * a / μ + 3 / ↑n ^ 2 +
                                                                          8 * τ * √(V / ↑n) <
                                                                        DPTheory.HG06.gNorm Sig
                                                                          (θ - θ_star)} ≤
                                                                ENNReal.ofReal (β / 4)
```

### `DPTheory.HG06.headline_sample_rate` (`theorem`, L6127)

```lean
theorem DPTheory.HG06.headline_sample_rate :
∀ {d : ℕ} {α ε μ K M Γ L D_param V U : ℝ} {n : ℕ},
  1 ≤ d →
    0 < α →
      0 < ε →
        0 < μ →
          1 ≤ K →
            1 ≤ M →
              0 ≤ Γ →
                1 ≤ L →
                  0 < D_param →
                    D_param ≤ L →
                      0 < V →
                        V ≤ 4 * ↑d * L →
                          0 < U →
                            U ≤ 4 * ↑d * L →
                              5200 * ↑d * L / (μ ^ 2 * α ^ 2) ≤ ↑n →
                                36 * Γ / (μ * α) ≤ ↑n →
                                  10 ^ 7 * K * M * ↑d * L ^ 2 / (μ * α * ε) ≤ ↑n →
                                    18 / α ≤ ↑n ^ 2 →
                                      have ℓ := 128 * K ^ 2 * U / ↑n;
                                      have a := 4 * √(V / ↑n) + 2 * Γ / ↑n;
                                      have τ := 6400 * M * √(ℓ * D_param) / (μ * ε);
                                      3 * a / μ + 3 / ↑n ^ 2 + 8 * τ * √(V / ↑n) ≤ α
```

### `DPTheory.HG06.publicChecks_derive_side_conditions` (`theorem`, L6428)

```lean
theorem DPTheory.HG06.publicChecks_derive_side_conditions :
∀ {n d : ℕ} {B μ M K Γ ε δ β : ℝ},
  DPTheory.HG06.PublicChecksPassed n d B μ M K Γ ε δ β →
    1 ≤ DPTheory.HG06.pubK ε δ β ∧
      DPTheory.HG06.pubK ε δ β < n ∧
        0 < DPTheory.HG06.pubEll n d K β ∧
          DPTheory.HG06.pubEll n d K β ≤ 1 / 600 ∧
            ↑(DPTheory.HG06.pubK ε δ β) * DPTheory.HG06.pubEll n d K β ≤ 1 / 4 ∧
              (↑n ^ 2)⁻¹ ≤ √(DPTheory.HG06.pubEll n d K β) ∧
                192 * M * DPTheory.HG06.pubEll n d K β / μ < 1 / 4 ∧
                  0 < DPTheory.HG06.pubD δ ∧
                    Real.exp (-DPTheory.HG06.pubD δ) ≤ δ / 16 ∧
                      0 < DPTheory.HG06.pubH β ∧
                        Real.exp (-DPTheory.HG06.pubH β) ≤ β / 64 ∧
                          0 < DPTheory.HG06.pubTau n d K μ M ε δ β ∧
                            4 * DPTheory.HG06.pubEll n d K β +
                                      8 * DPTheory.HG06.pubD δ * DPTheory.HG06.pubEll n d K β +
                                    ε / 8 +
                                  ε ^ 2 / (1024 * DPTheory.HG06.pubD δ) ≤
                                ε / 2 ∧
                              0 < DPTheory.HG06.pubR0 K ∧
                                20 * DPTheory.HG06.pubR0 K ^ 2 ≤ DPTheory.HG06.pubQ0 K ∧
                                  2 + 4 * (DPTheory.HG06.pubD δ + DPTheory.HG06.pubH β) / ε ≤
                                    ↑(DPTheory.HG06.pubK ε δ β)
```

### `DPTheory.HG06.wrappedGLMMechanism_probApproxDP_quarter` (`theorem`, L6551)

```lean
theorem DPTheory.HG06.wrappedGLMMechanism_probApproxDP_quarter :
∀ {n d : ℕ} {B μ M K Γ ε δ β : ℝ} {f : ℝ → ℝ},
  DPTheory.HG06.LinkSpec f B μ M →
    0 < ε →
      0 < δ →
        DPTheory.ProbApproxDP (DPTheory.HG06.wrappedGLMMechanism B μ M K Γ ε δ β f)
          DPTheory.HG06.RowReplaceAdj ε (δ / 4)
```

### `DPTheory.HG06.wrappedGLMMechanism_probApproxDP` (`theorem`, L6580)

```lean
theorem DPTheory.HG06.wrappedGLMMechanism_probApproxDP :
∀ {n d : ℕ} {B μ M K Γ ε δ β : ℝ} {f : ℝ → ℝ},
  DPTheory.HG06.LinkSpec f B μ M →
    0 < ε →
      0 < δ →
        DPTheory.ProbApproxDP (DPTheory.HG06.wrappedGLMMechanism B μ M K Γ ε δ β f)
          DPTheory.HG06.RowReplaceAdj ε δ
```

### `DPTheory.HG06.wrappedGLMMechanism_affine_equivariant` (`theorem`, L6591)

```lean
theorem DPTheory.HG06.wrappedGLMMechanism_affine_equivariant :
∀ {n d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ},
  A.det ≠ 0 →
    ∀ (B μ M K Γ ε δ β : ℝ) (f : ℝ → ℝ) (D : DPTheory.HG06.Dataset n d),
      MeasureTheory.Measure.map (Sum.map id A.transpose⁻¹.mulVec)
          (DPTheory.HG06.wrappedGLMMechanism B μ M K Γ ε δ β f D) =
        DPTheory.HG06.wrappedGLMMechanism B μ M K Γ ε δ β f (DPTheory.HG06.transformDataset A D)
```

### `DPTheory.HG06.simultaneous_calibration_and_accuracy` (`theorem`, L6631)

```lean
theorem DPTheory.HG06.simultaneous_calibration_and_accuracy :
∀ {n d : ℕ} {B μ M K Γ α ε δ β L : ℝ},
  1 ≤ d →
    0 < α →
      α ≤ 1 →
        0 < ε →
          ε ≤ 1 →
            0 < δ →
              δ < 1 →
                0 < β →
                  β ≤ 1 / 4 →
                    1 ≤ K →
                      0 ≤ Γ →
                        0 ≤ B →
                          0 < μ →
                            μ ≤ 1 →
                              1 ≤ M →
                                1 ≤ L →
                                  DPTheory.HG06.pubD δ ≤ L →
                                    DPTheory.HG06.pubH β ≤ L →
                                      DPTheory.HG06.pubJ n β ≤ L →
                                        3 * 10 ^ 10 * K ^ 4 * ↑d * L / (μ ^ 2 * α ^ 2) ≤ ↑n →
                                          40960 * K ^ 2 * Γ / (μ * α) ≤ ↑n →
                                            3 * 10 ^ 7 * K ^ 2 * M * ↑d * L ^ 2 / (μ * α * ε) ≤ ↑n →
                                              (B + 1) ^ 2 ≤ ↑n →
                                                DPTheory.HG06.PublicChecksPassed n d B μ M K Γ ε δ
                                                    β ∧
                                                  3 * DPTheory.HG06.pubA n d Γ β / μ + 3 / ↑n ^ 2 +
                                                      8 * DPTheory.HG06.pubTau n d K μ M ε δ β *
                                                        √(DPTheory.HG06.pubV d β / ↑n) ≤
                                                    α
```

### `DPTheory.HG06.explicit_sample_size_suffices` (`theorem`, L6871)

```lean
theorem DPTheory.HG06.explicit_sample_size_suffices :
∀ {d : ℕ} {B μ M K Γ α ε δ β : ℝ},
  1 ≤ d →
    0 < α →
      α ≤ 1 →
        0 < ε →
          ε ≤ 1 →
            0 < δ →
              δ < 1 →
                0 < β →
                  β ≤ 1 / 4 →
                    1 ≤ K →
                      0 ≤ Γ →
                        0 ≤ B →
                          0 < μ →
                            μ ≤ 1 →
                              1 ≤ M →
                                have n := DPTheory.HG06.requiredSampleSize d K M μ Γ B α ε δ β;
                                DPTheory.HG06.PublicChecksPassed n d B μ M K Γ ε δ β ∧
                                  3 * DPTheory.HG06.pubA n d Γ β / μ + 3 / ↑n ^ 2 +
                                      8 * DPTheory.HG06.pubTau n d K μ M ε δ β *
                                        √(DPTheory.HG06.pubV d β / ↑n) ≤
                                    α
```

### `DPTheory.HG06.wrappedGLMMechanism_end_to_end_on_good_event` (`theorem`, L7100)

```lean
theorem DPTheory.HG06.wrappedGLMMechanism_end_to_end_on_good_event :
∀ {d : ℕ} {Sig : Matrix (Fin d) (Fin d) ℝ},
  Sig.PosDef →
    ∀ {θ_star : Fin d → ℝ} {B μ M K Γ α ε δ β : ℝ} {f : ℝ → ℝ},
      1 ≤ d →
        0 < α →
          α ≤ 1 →
            0 < ε →
              ε ≤ 1 →
                0 < δ →
                  δ < 1 →
                    0 < β →
                      β ≤ 1 / 4 →
                        1 ≤ K →
                          0 ≤ Γ →
                            DPTheory.HG06.LinkSpec f B μ M →
                              have n := DPTheory.HG06.requiredSampleSize d K M μ Γ B α ε δ β;
                              DPTheory.ProbApproxDP
                                  (DPTheory.HG06.wrappedGLMMechanism B μ M K Γ ε δ β f)
                                  DPTheory.HG06.RowReplaceAdj ε (δ / 4) ∧
                                ∀ (D : DPTheory.HG06.Dataset n d),
                                  DPTheory.HG06.GoodDesignEvent D Sig θ_star B K
                                      (DPTheory.HG06.pubU n d β) (DPTheory.HG06.pubQ0 K) M
                                      (DPTheory.HG06.pubA n d Γ β) (DPTheory.HG06.pubEll n d K β)
                                      (DPTheory.HG06.pubK ε δ β) f →
                                    (DPTheory.HG06.wrappedGLMMechanism B μ M K Γ ε δ β f D)
                                        {out |
                                          match out with
                                          | Sum.inl PUnit.unit => True
                                          | Sum.inr θ => α < DPTheory.HG06.gNorm Sig (θ - θ_star)} ≤
                                      ENNReal.ofReal (β / 4)
```

### `DPTheory.HG06.spikedCov_isHermitian` (`theorem`, L7218)

```lean
theorem DPTheory.HG06.spikedCov_isHermitian :
∀ {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ} {r : ℕ},
  DPTheory.HG06.IsOrthProjector P r → ∀ (s : ℝ), (DPTheory.HG06.spikedCov P s).IsHermitian
```

### `DPTheory.HG06.orthProjector_eigenvalues_zero_or_one` (`theorem`, L7222)

```lean
theorem DPTheory.HG06.orthProjector_eigenvalues_zero_or_one :
∀ {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ} {r : ℕ} (hP : DPTheory.HG06.IsOrthProjector P r)
  (i : Fin d), ⋯.eigenvalues i = 0 ∨ ⋯.eigenvalues i = 1
```

### `DPTheory.HG06.orthProjector_card_ones` (`theorem`, L7260)

```lean
theorem DPTheory.HG06.orthProjector_card_ones :
∀ {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ} {r : ℕ} (hP : DPTheory.HG06.IsOrthProjector P r),
  {i | ⋯.eigenvalues i = 1}.card = r
```

### `DPTheory.HG06.spikedCov_posDef` (`theorem`, L7276)

```lean
theorem DPTheory.HG06.spikedCov_posDef :
∀ {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ} {r : ℕ},
  DPTheory.HG06.IsOrthProjector P r → ∀ {s : ℝ}, 1 ≤ s → (DPTheory.HG06.spikedCov P s).PosDef
```

### `DPTheory.HG06.compl_mul_spikedCov_mul_compl` (`theorem`, L7293)

```lean
theorem DPTheory.HG06.compl_mul_spikedCov_mul_compl :
∀ {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ} {r : ℕ},
  DPTheory.HG06.IsOrthProjector P r →
    ∀ (s : ℝ), (1 - P) * DPTheory.HG06.spikedCov P s * (1 - P) = 1 - P
```

### `DPTheory.HG06.preconditioner_sandwich_iff` (`theorem`, L7305)

```lean
theorem DPTheory.HG06.preconditioner_sandwich_iff :
∀ {d : ℕ} {T Sig : Matrix (Fin d) (Fin d) ℝ},
  T.det ≠ 0 →
    ∀ {a C : ℝ},
      0 < a →
        1 ≤ C →
          (DPTheory.HG06.psdLe ((1 / (a * C)) • 1) (T * Sig * T.transpose) ∧
              DPTheory.HG06.psdLe (T * Sig * T.transpose) ((1 / a) • 1) ↔
            DPTheory.HG06.psdLe (a • Sig) (T⁻¹ * T⁻¹.transpose) ∧
              DPTheory.HG06.psdLe (T⁻¹ * T⁻¹.transpose) ((a * C) • Sig))
```

### `DPTheory.HG06.preconditioner_to_projector_overlap` (`theorem`, L7739)

```lean
theorem DPTheory.HG06.preconditioner_to_projector_overlap :
∀ {d r : ℕ},
  1 ≤ r →
    r ≤ d →
      ∀ {P : Matrix (Fin d) (Fin d) ℝ},
        DPTheory.HG06.IsOrthProjector P r →
          ∀ {T : Matrix (Fin d) (Fin d) ℝ},
            T.det ≠ 0 →
              ∀ {a C : ℝ},
                0 < a →
                  1 ≤ C →
                    DPTheory.HG06.psdLe ((1 / (a * C)) • 1)
                          (T * DPTheory.HG06.spikedCov P (16 * C) * T.transpose) ∧
                        DPTheory.HG06.psdLe (T * DPTheory.HG06.spikedCov P (16 * C) * T.transpose)
                          ((1 / a) • 1) →
                      have M := T⁻¹ * T⁻¹.transpose;
                      ∃ (hM : M.PosDef),
                        have Q := DPTheory.HG06.topProjector M hM r;
                        DPTheory.HG06.IsOrthProjector Q r ∧ 15 * ↑r / 16 ≤ (P * Q).trace
```

### `DPTheory.HG06.precondSuccess_implies_overlap` (`theorem`, L7880)

```lean
theorem DPTheory.HG06.precondSuccess_implies_overlap :
∀ {d r : ℕ},
  1 ≤ r →
    r ≤ d →
      ∀ {P : Matrix (Fin d) (Fin d) ℝ},
        DPTheory.HG06.IsOrthProjector P r →
          ∀ {C : ℝ},
            1 ≤ C →
              ∀ {T Q : Matrix (Fin d) (Fin d) ℝ},
                DPTheory.HG06.PrecondSuccess P C T →
                  (∀ (hM : (T⁻¹ * T⁻¹.transpose).PosDef),
                      DPTheory.HG06.IsTopProjector (T⁻¹ * T⁻¹.transpose) hM r Q) →
                    DPTheory.HG06.IsOrthProjector Q r ∧ 15 * ↑r / 16 ≤ (P * Q).trace
```

### `DPTheory.HG06.trace_mul_orthProjector_nonneg` (`theorem`, L7915)

```lean
theorem DPTheory.HG06.trace_mul_orthProjector_nonneg :
∀ {d r₁ r₂ : ℕ} {P Q : Matrix (Fin d) (Fin d) ℝ},
  DPTheory.HG06.IsOrthProjector P r₁ → DPTheory.HG06.IsOrthProjector Q r₂ → 0 ≤ (P * Q).trace
```

### `DPTheory.HG06.trace_mul_orthProjector_le` (`theorem`, L7931)

```lean
theorem DPTheory.HG06.trace_mul_orthProjector_le :
∀ {d r₁ r₂ : ℕ} {P Q : Matrix (Fin d) (Fin d) ℝ},
  DPTheory.HG06.IsOrthProjector P r₁ → DPTheory.HG06.IsOrthProjector Q r₂ → (P * Q).trace ≤ ↑r₂
```

### `DPTheory.HG06.approxDP_score_bound_uncentered` (`theorem`, L7963)

```lean
theorem DPTheory.HG06.approxDP_score_bound_uncentered :
∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] {P Q : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q] {ε δ L : ℝ},
  0 ≤ ε →
    ε ≤ 1 →
      0 ≤ δ →
        0 ≤ L →
          DPTheory.EpsDeltaClose P Q ε δ →
            DPTheory.EpsDeltaClose Q P ε δ →
              ∀ {Z : Ω → ℝ},
                Measurable Z →
                  (∀ (ω : Ω), |Z ω| ≤ L) →
                    ∫ (ω : Ω), Z ω ∂P ≤ ∫ (ω : Ω), Z ω ∂Q + 2 * ε * ∫ (ω : Ω), |Z ω| ∂Q + 2 * δ * L
```

### `DPTheory.HG06.approxDP_score_bound` (`theorem`, L8060)

```lean
theorem DPTheory.HG06.approxDP_score_bound :
∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] {P Q : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q] {ε δ L : ℝ},
  0 ≤ ε →
    ε ≤ 1 →
      0 ≤ δ →
        0 ≤ L →
          DPTheory.EpsDeltaClose P Q ε δ →
            DPTheory.EpsDeltaClose Q P ε δ →
              ∀ {Z : Ω → ℝ},
                Measurable Z →
                  (∀ (ω : Ω), |Z ω| ≤ L) →
                    ∫ (ω : Ω), Z ω ∂Q = 0 →
                      ∫ (ω : Ω), Z ω ∂P ≤ 2 * ε * ∫ (ω : Ω), |Z ω| ∂Q + 2 * δ * L
```

### `DPTheory.HG06.instBorelSpaceMatrixReal` (`theorem`, L8076)

```lean
theorem DPTheory.HG06.instBorelSpaceMatrixReal :
∀ (d : ℕ), BorelSpace (Matrix (Fin d) (Fin d) ℝ)
```

### `DPTheory.HG06.preconditioner_approxDP_lower_bound` (`theorem`, L8123)

```lean
theorem DPTheory.HG06.preconditioner_approxDP_lower_bound :
∀ {Ω_exp : Type u_1} {X : Type u_2} [inst : DecidableEq X] [inst_1 : MeasurableSpace Ω_exp]
  {μ_exp : MeasureTheory.Measure Ω_exp} [MeasureTheory.IsProbabilityMeasure μ_exp] {d r n : ℕ}
  {C ε δ : ℝ},
  2 ≤ d →
    1 ≤ r →
      2 * r ≤ d →
        1 ≤ C →
          0 < ε →
            ε ≤ 1 →
              0 ≤ δ →
                ∀ (P_rand : Ω_exp → Matrix (Fin d) (Fin d) ℝ),
                  (∀ (ω : Ω_exp), DPTheory.HG06.IsOrthProjector (P_rand ω) r) →
                    ∀ (D_rand X'_rand : Ω_exp → Fin n → X)
                      {M : (Fin n → X) → MeasureTheory.Measure (Matrix (Fin d) (Fin d) ℝ)},
                      DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
                        ∀ (Q_map : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ),
                          Measurable Q_map →
                            (∀ (T : Matrix (Fin d) (Fin d) ℝ),
                                DPTheory.HG06.IsOrthProjector (Q_map T) r) →
                              (∀ (T : Matrix (Fin d) (Fin d) ℝ) (hM : (T⁻¹ * T⁻¹.transpose).PosDef),
                                  DPTheory.HG06.IsTopProjector (T⁻¹ * T⁻¹.transpose) hM r
                                    (Q_map T)) →
                                ∀ (score : Fin n → Ω_exp → Matrix (Fin d) (Fin d) ℝ → ℝ)
                                  (env : Fin n → Ω_exp → ℝ),
                                  MeasureTheory.Integrable
                                      (fun ω =>
                                        ((M (D_rand ω))
                                            {T |
                                              DPTheory.HG06.PrecondSuccess (P_rand ω) C T}).toReal)
                                      μ_exp →
                                    3 / 4 ≤
                                        ∫ (ω : Ω_exp),
                                          ((M (D_rand ω))
                                              {T |
                                                DPTheory.HG06.PrecondSuccess (P_rand ω) C
                                                  T}).toReal ∂μ_exp →
                                      DPTheory.HG06.SpikedGaussianScoreAssumptions μ_exp r C P_rand
                                          D_rand X'_rand M Q_map score env →
                                        have g := (16 * C - 1) / √(16 * C);
                                        max (↑d / (25 * g ^ 2))
                                            (↑d * √↑r / (10 * g * (ε + δ * √↑d))) ≤
                                          ↑n
```

### `DPTheory.HG06.preconditioner_pureDP_lower_bound` (`theorem`, L8332)

```lean
theorem DPTheory.HG06.preconditioner_pureDP_lower_bound :
∀ {Ω_exp : Type u_1} {X : Type u_2} [inst : DecidableEq X] [inst_1 : MeasurableSpace Ω_exp]
  {μ_exp : MeasureTheory.Measure Ω_exp} [MeasureTheory.IsProbabilityMeasure μ_exp] {n d r : ℕ}
  {C ε : ℝ},
  1 ≤ r →
    2 * r ≤ d →
      1 ≤ C →
        ∀ (P_rand : Ω_exp → Matrix (Fin d) (Fin d) ℝ),
          (∀ (ω : Ω_exp), DPTheory.HG06.IsOrthProjector (P_rand ω) r) →
            ∀ (D_rand : Ω_exp → Fin n → X) (D_fixed : Fin n → X)
              {M : (Fin n → X) → MeasureTheory.Measure (Matrix (Fin d) (Fin d) ℝ)},
              DPTheory.ProbPureDP M DPTheory.HammingAdj ε →
                ∀ (Q_map : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ),
                  Measurable Q_map →
                    (∀ (T : Matrix (Fin d) (Fin d) ℝ), DPTheory.HG06.IsOrthProjector (Q_map T) r) →
                      (∀ (T : Matrix (Fin d) (Fin d) ℝ) (hM : (T⁻¹ * T⁻¹.transpose).PosDef),
                          DPTheory.HG06.IsTopProjector (T⁻¹ * T⁻¹.transpose) hM r (Q_map T)) →
                        ENNReal.ofReal (3 / 4) ≤
                            ∫⁻ (ω : Ω_exp),
                              (M (D_rand ω))
                                {T | DPTheory.HG06.PrecondSuccess (P_rand ω) C T} ∂μ_exp →
                          DPTheory.HG06.RandomProjectorOverlapTail μ_exp r P_rand →
                            49 * ↑d * ↑r / 1024 + Real.log (3 / 4) ≤ ↑n * ε
```

### `DPTheory.HG06.logistic_link_satisfies_LinkSpec` (`theorem`, L8604)

```lean
theorem DPTheory.HG06.logistic_link_satisfies_LinkSpec :
∀ {B : ℝ}, 0 ≤ B → DPTheory.HG06.LinkSpec DPTheory.HG06.logisticLink B (Real.exp (-(B + 1)) / 4) 1
```

### `DPTheory.HG06.instIsProbabilityMeasureBoolSignLaw` (`theorem`, L9139)

```lean
theorem DPTheory.HG06.instIsProbabilityMeasureBoolSignLaw :
MeasureTheory.IsProbabilityMeasure DPTheory.HG06.signLaw
```

### `DPTheory.HG06.instIsProbabilityMeasureProdBoolBinaryLaw` (`theorem`, L9141)

```lean
theorem DPTheory.HG06.instIsProbabilityMeasureProdBoolBinaryLaw :
∀ (p : ↑unitInterval), MeasureTheory.IsProbabilityMeasure (DPTheory.HG06.binaryLaw p)
```

### `DPTheory.HG06.instIsProbabilityMeasureForallFinProdBoolBinaryIID` (`theorem`, L9148)

```lean
theorem DPTheory.HG06.instIsProbabilityMeasureForallFinProdBoolBinaryIID :
∀ (n : ℕ) (p : ↑unitInterval), MeasureTheory.IsProbabilityMeasure (DPTheory.HG06.binaryIID n p)
```

### `DPTheory.HG06.binaryData_measurable` (`theorem`, L9152)

```lean
theorem DPTheory.HG06.binaryData_measurable :
∀ (n : ℕ), Measurable DPTheory.HG06.binaryData
```

### `DPTheory.HG06.binary_design_isotropic` (`theorem`, L9155)

```lean
theorem DPTheory.HG06.binary_design_isotropic :
∫ (b : Bool), DPTheory.HG06.designSign b ∂DPTheory.HG06.signLaw = 0 ∧
  ∀ (b : Bool), DPTheory.HG06.designSign b ^ 2 = 1
```

### `DPTheory.HG06.binary_response_mean` (`theorem`, L9163)

```lean
theorem DPTheory.HG06.binary_response_mean :
∀ {f : ℝ → ℝ},
  Function.Odd f →
    ∀ {t : ℝ} {p : ↑unitInterval},
      ↑p = 1 / 2 + f t →
        ∀ (b : Bool),
          ∫ (c : Bool),
              (DPTheory.HG06.binaryRow (b, c)).2 ∂ProbabilityTheory.bernoulliMeasure true false p =
            f (DPTheory.HG06.designSign b * t)
```

### `DPTheory.HG06.binaryScore_mean` (`theorem`, L9173)

```lean
theorem DPTheory.HG06.binaryScore_mean :
∀ (p : ↑unitInterval),
  ∫ (w : Bool × Bool), DPTheory.HG06.binaryScore p w ∂DPTheory.HG06.binaryLaw p = 0
```

### `DPTheory.HG06.binaryScore_tail` (`theorem`, L9181)

```lean
theorem DPTheory.HG06.binaryScore_tail :
∀ {n : ℕ},
  1 ≤ n →
    ∀ (p : ↑unitInterval) {β : ℝ},
      0 < DPTheory.HG06.pubH β →
        Real.exp (-DPTheory.HG06.pubH β) ≤ β / 64 →
          (DPTheory.HG06.binaryIID n p)
              {w |
                4 * √(DPTheory.HG06.pubV 1 β / ↑n) <
                  |(↑n)⁻¹ * ∑ i, DPTheory.HG06.binaryScore p (w i)|} ≤
            ENNReal.ofReal (β / 32)
```

### `DPTheory.HG06.scalarNorm` (`theorem`, L9243)

```lean
theorem DPTheory.HG06.scalarNorm :
∀ (v : Fin 1 → ℝ), DPTheory.HG06.gNorm 1 v = |v 0|
```

### `DPTheory.HG06.binaryGram` (`theorem`, L9246)

```lean
theorem DPTheory.HG06.binaryGram :
∀ {n : ℕ} (w : Fin n → DPTheory.HG06.BinaryDraw) (T : Finset (Fin n)),
  DPTheory.HG06.gramSet (DPTheory.HG06.binaryData w) T = ↑T.card • 1
```

### `DPTheory.HG06.scalarOrder` (`theorem`, L9254)

```lean
theorem DPTheory.HG06.scalarOrder :
∀ {a b : ℝ}, a ≤ b → DPTheory.HG06.psdLe (a • 1) (b • 1)
```

### `DPTheory.HG06.binaryGood` (`theorem`, L9260)

```lean
theorem DPTheory.HG06.binaryGood :
∀ {n : ℕ} {B μ M Γ ε δ β t : ℝ} {f : ℝ → ℝ},
  DPTheory.HG06.PublicChecksPassed n 1 B μ M 1 Γ ε δ β →
    Function.Odd f →
      |t| ≤ B →
        |t| ≤ Γ →
          ∀ {p : ↑unitInterval},
            ↑p = 1 / 2 + f t →
              ∀ (w : Fin n → DPTheory.HG06.BinaryDraw),
                |(↑n)⁻¹ * ∑ i, DPTheory.HG06.binaryScore p (w i)| ≤
                    4 * √(DPTheory.HG06.pubV 1 β / ↑n) →
                  DPTheory.HG06.GoodDesignEvent (DPTheory.HG06.binaryData w) 1 (fun x => t) B 1
                    (DPTheory.HG06.pubU n 1 β) (DPTheory.HG06.pubQ0 1) M
                    (DPTheory.HG06.pubA n 1 Γ β) (DPTheory.HG06.pubEll n 1 1 β)
                    (DPTheory.HG06.pubK ε δ β) f
```

### `DPTheory.HG06.binaryIID_bad_design` (`theorem`, L9344)

```lean
theorem DPTheory.HG06.binaryIID_bad_design :
∀ {n : ℕ} {B μ M Γ ε δ β t : ℝ} {f : ℝ → ℝ},
  DPTheory.HG06.PublicChecksPassed n 1 B μ M 1 Γ ε δ β →
    Function.Odd f →
      |t| ≤ B →
        |t| ≤ Γ →
          ∀ {p : ↑unitInterval},
            ↑p = 1 / 2 + f t →
              (DPTheory.HG06.binaryIID n p) (DPTheory.HG06.binaryGoodSet n B M Γ ε δ β t f)ᶜ ≤
                ENNReal.ofReal (β / 32)
```

### `DPTheory.HG06.bind_failure_bound` (`theorem`, L9356)

```lean
theorem DPTheory.HG06.bind_failure_bound :
∀ {Ω : Type u_1} {Y : Type u_2} [inst : MeasurableSpace Ω] [inst_1 : MeasurableSpace Y]
  {ν : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ν]
  {K : Ω → MeasureTheory.Measure Y},
  AEMeasurable K ν →
    (∀ (w : Ω), MeasureTheory.IsProbabilityMeasure (K w)) →
      ∀ {G : Set Ω},
        MeasurableSet G →
          ∀ {E : Set Y},
            MeasurableSet E →
              ∀ {β : ℝ},
                0 ≤ β →
                  ν Gᶜ ≤ ENNReal.ofReal (3 * β / 4) →
                    (∀ w ∈ G, (K w) E ≤ ENNReal.ofReal (β / 4)) →
                      MeasureTheory.IsProbabilityMeasure (ν.bind K) ∧
                        (ν.bind K) E ≤ ENNReal.ofReal β ∧ 1 - ENNReal.ofReal β ≤ (ν.bind K) Eᶜ
```

### `DPTheory.HG06.scalarFailure_measurable` (`theorem`, L9395)

```lean
theorem DPTheory.HG06.scalarFailure_measurable :
∀ (t α : ℝ), MeasurableSet (DPTheory.HG06.scalarFailure t α)
```

### `DPTheory.HG06.wrappedGLMMechanism_binaryIID` (`theorem`, L9401)

```lean
theorem DPTheory.HG06.wrappedGLMMechanism_binaryIID :
∀ {B μ M Γ α ε δ β t : ℝ} {f : ℝ → ℝ},
  0 < α →
    α ≤ 1 →
      0 < ε →
        ε ≤ 1 →
          0 < δ →
            δ < 1 →
              0 < β →
                β ≤ 1 / 4 →
                  DPTheory.HG06.LinkSpec f B μ M →
                    Function.Odd f →
                      |t| ≤ B →
                        |t| ≤ Γ →
                          ∀ {p : ↑unitInterval},
                            ↑p = 1 / 2 + f t →
                              have n := DPTheory.HG06.requiredSampleSize 1 1 M μ Γ B α ε δ β;
                              have W := DPTheory.HG06.wrappedGLMMechanism B μ M 1 Γ ε δ β f;
                              have law :=
                                (DPTheory.HG06.binaryIID n p).bind (W ∘ DPTheory.HG06.binaryData);
                              DPTheory.ProbApproxDP W DPTheory.HG06.RowReplaceAdj ε (δ / 4) ∧
                                MeasureTheory.IsProbabilityMeasure law ∧
                                  law (DPTheory.HG06.scalarFailure t α) ≤ ENNReal.ofReal β ∧
                                    1 - ENNReal.ofReal β ≤ law (DPTheory.HG06.scalarFailure t α)ᶜ
```

### `DPTheory.HG06.logisticLink_odd` (`theorem`, L9429)

```lean
theorem DPTheory.HG06.logisticLink_odd :
Function.Odd DPTheory.HG06.logisticLink
```

### `DPTheory.HG06.logisticIID_no_constant` (`theorem`, L9458)

```lean
theorem DPTheory.HG06.logisticIID_no_constant :
∀ (ν : MeasureTheory.Measure (DPTheory.HG06.GLMOutput 1)) [MeasureTheory.IsProbabilityMeasure ν],
  ∃ t, |t| ≤ 1 ∧ ENNReal.ofReal (1 / 4) < ν (DPTheory.HG06.scalarFailure t (1 / 4))
```

### `DPTheory.HG06.requiredSampleSize_interpolate` (`theorem`, L9477)

```lean
theorem DPTheory.HG06.requiredSampleSize_interpolate :
∀ {n d : ℕ} {K M μ Γ B α ε δ β : ℝ},
  1 ≤ d →
    0 < α →
      0 < ε →
        0 < δ →
          0 < β →
            1 ≤ K →
              1 ≤ M →
                0 < μ →
                  μ ≤ 1 →
                    0 ≤ Γ →
                      DPTheory.HG06.requiredSampleSize d K M μ Γ B α ε δ β ≤ n →
                        ∃ a,
                          0 < a ∧ a ≤ α ∧ DPTheory.HG06.requiredSampleSize d K M μ Γ B a ε δ β = n
```

### `DPTheory.HG06.binaryIID_above_threshold` (`theorem`, L9523)

```lean
theorem DPTheory.HG06.binaryIID_above_threshold :
∀ {n : ℕ} {B μ M Γ α ε δ β t : ℝ} {f : ℝ → ℝ},
  0 < α →
    α ≤ 1 →
      0 < ε →
        ε ≤ 1 →
          0 < δ →
            δ < 1 →
              0 < β →
                β ≤ 1 / 4 →
                  DPTheory.HG06.LinkSpec f B μ M →
                    Function.Odd f →
                      |t| ≤ B →
                        |t| ≤ Γ →
                          ∀ {p : ↑unitInterval},
                            ↑p = 1 / 2 + f t →
                              DPTheory.HG06.requiredSampleSize 1 1 M μ Γ B α ε δ β ≤ n →
                                have W := DPTheory.HG06.wrappedGLMMechanism B μ M 1 Γ ε δ β f;
                                have law :=
                                  (DPTheory.HG06.binaryIID n p).bind (W ∘ DPTheory.HG06.binaryData);
                                DPTheory.ProbApproxDP W DPTheory.HG06.RowReplaceAdj ε (δ / 4) ∧
                                  1 - ENNReal.ofReal (3 * β / 4) ≤
                                      (DPTheory.HG06.binaryIID n p)
                                        (DPTheory.HG06.binaryGoodSet n B M Γ ε δ β t f) ∧
                                    MeasureTheory.IsProbabilityMeasure law ∧
                                      law (DPTheory.HG06.scalarFailure t α) ≤ ENNReal.ofReal β ∧
                                        1 - ENNReal.ofReal β ≤
                                          law (DPTheory.HG06.scalarFailure t α)ᶜ
```

### `DPTheory.HG06.lintegral_exp_neg_sq_gaussianReal` (`theorem`, L9571)

```lean
theorem DPTheory.HG06.lintegral_exp_neg_sq_gaussianReal :
∫⁻ (x : ℝ), ENNReal.ofReal (Real.exp (-3 * x ^ 2 / 2)) ∂ProbabilityTheory.gaussianReal 0 1 =
  ENNReal.ofReal (1 / 2)
```

### `DPTheory.HG06.gaussianProjector_moment` (`theorem`, L9595)

```lean
theorem DPTheory.HG06.gaussianProjector_moment :
∀ {d r : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ},
  DPTheory.HG06.IsOrthProjector Q r →
    ∫⁻ (z : Fin d → ℝ),
        ENNReal.ofReal
          (Real.exp
            (7 / 4 * DPTheory.HG06.quadForm Q z -
              3 / 2 * DPTheory.HG06.sqNorm z)) ∂DPTheory.HG06.stdGaussian d =
      ENNReal.ofReal (√2 ^ r * (1 / 2) ^ (d - r))
```

### `DPTheory.HG06.gaussianLine_projector` (`theorem`, L9674)

```lean
theorem DPTheory.HG06.gaussianLine_projector :
∀ {d : ℕ}, 2 ≤ d → ∀ (z : Fin d → ℝ), DPTheory.HG06.IsOrthProjector (DPTheory.HG06.gaussianLine z) 1
```

### `DPTheory.HG06.gaussianLine_measurable` (`theorem`, L9694)

```lean
theorem DPTheory.HG06.gaussianLine_measurable :
∀ (d : ℕ), Measurable DPTheory.HG06.gaussianLine
```

### `DPTheory.HG06.gaussianLine_trace` (`theorem`, L9707)

```lean
theorem DPTheory.HG06.gaussianLine_trace :
∀ {d : ℕ} (z : Fin d → ℝ) (Q : Matrix (Fin d) (Fin d) ℝ),
  DPTheory.HG06.sqNorm z * (DPTheory.HG06.gaussianLine z * Q).trace = DPTheory.HG06.quadForm Q z
```

### `DPTheory.HG06.gaussianLine_overlap_tail` (`theorem`, L9721)

```lean
theorem DPTheory.HG06.gaussianLine_overlap_tail :
∀ {d : ℕ},
  2 ≤ d →
    DPTheory.HG06.RandomProjectorOverlapTail (DPTheory.HG06.stdGaussian d) 1
      DPTheory.HG06.gaussianLine
```

### `DPTheory.HG06.lineSamples_covariance_factor` (`theorem`, L9760)

```lean
theorem DPTheory.HG06.lineSamples_covariance_factor :
∀ {d : ℕ},
  2 ≤ d →
    ∀ {C : ℝ},
      1 ≤ C →
        ∀ (z : Fin d → ℝ),
          have A := 1 + (√(16 * C) - 1) • DPTheory.HG06.gaussianLine z;
          A * A.transpose = DPTheory.HG06.spikedCov (DPTheory.HG06.gaussianLine z) (16 * C)
```

### `DPTheory.HG06.preconditioner_pureDP_gaussianLine` (`theorem`, L9773)

```lean
theorem DPTheory.HG06.preconditioner_pureDP_gaussianLine :
∀ {n d : ℕ} {C ε : ℝ},
  2 ≤ d →
    1 ≤ C →
      ∀ {M : (Fin n → Fin d → ℝ) → MeasureTheory.Measure (Matrix (Fin d) (Fin d) ℝ)},
        DPTheory.ProbPureDP M DPTheory.HammingAdj ε →
          ∀ (Q_map : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ),
            Measurable Q_map →
              (∀ (T : Matrix (Fin d) (Fin d) ℝ), DPTheory.HG06.IsOrthProjector (Q_map T) 1) →
                (∀ (T : Matrix (Fin d) (Fin d) ℝ) (hM : (T⁻¹ * T⁻¹.transpose).PosDef),
                    DPTheory.HG06.IsTopProjector (T⁻¹ * T⁻¹.transpose) hM 1 (Q_map T)) →
                  ENNReal.ofReal (3 / 4) ≤
                      ∫⁻ (w : (Fin d → ℝ) × (Fin n → Fin d → ℝ)),
                        (M (DPTheory.HG06.lineSamples C w))
                          {T |
                            DPTheory.HG06.PrecondSuccess (DPTheory.HG06.gaussianLine w.1) C
                              T} ∂(DPTheory.HG06.stdGaussian d).prod
                          (MeasureTheory.Measure.pi fun x => DPTheory.HG06.stdGaussian d) →
                    49 * ↑d / 1024 + Real.log (3 / 4) ≤ ↑n * ε
```

### `DPTheory.HG06.eucNorm_neg` (`theorem`, L9809)

```lean
theorem DPTheory.HG06.eucNorm_neg :
∀ {d : ℕ} (x : Fin d → ℝ), DPTheory.HG06.eucNorm (-x) = DPTheory.HG06.eucNorm x
```

### `DPTheory.HG06.packing_quarter_separated_le` (`theorem`, L9813)

```lean
theorem DPTheory.HG06.packing_quarter_separated_le :
∀ {k : ℕ} (S : Finset (Fin k → ℝ)),
  (∀ x ∈ S, DPTheory.HG06.eucNorm x ≤ 1) →
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 / 4 < DPTheory.HG06.eucNorm (x - y)) → S.card ≤ 9 ^ k
```

### `DPTheory.HG06.exists_quarter_net` (`theorem`, L9910)

```lean
theorem DPTheory.HG06.exists_quarter_net :
∀ (k : ℕ),
  ∃ N,
    N.card ≤ 9 ^ k ∧
      (∀ x ∈ N, DPTheory.HG06.eucNorm x = 1) ∧
        ∀ (u : Fin k → ℝ),
          DPTheory.HG06.eucNorm u = 1 → ∃ x ∈ N, DPTheory.HG06.eucNorm (u - x) ≤ 1 / 4
```

### `DPTheory.HG06.instIsProbabilityMeasureForallFinIidRows` (`theorem`, L9972)

```lean
theorem DPTheory.HG06.instIsProbabilityMeasureForallFinIidRows :
∀ {Ω : Type} [inst : MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure ν] {n : ℕ},
  MeasureTheory.IsProbabilityMeasure (DPTheory.HG06.iidRows ν n)
```

### `DPTheory.HG06.iidDataset_measurable` (`theorem`, L9974)

```lean
theorem DPTheory.HG06.iidDataset_measurable :
∀ {Ω : Type} [Finite Ω] [inst : MeasurableSpace Ω] [MeasurableSingletonClass Ω] {d : ℕ} (n : ℕ)
  (row : Ω → DPTheory.HG06.GLMRow d), Measurable fun w => row ∘ w
```

### `DPTheory.HG06.iid_bernstein_side` (`theorem`, L9977)

```lean
theorem DPTheory.HG06.iid_bernstein_side :
∀ {Ω : Type} [Finite Ω] [inst : MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {ν : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ν] {n : ℕ} {g : Ω → ℝ} {t : ℝ},
  0 < t →
    (∀ (x : Ω), |t * g x| ≤ 1) →
      ∫ (x : Ω), g x ∂ν = 0 →
        ∫ (x : Ω), g x ^ 2 ∂ν ≤ 1 →
          1 ≤ n →
            (DPTheory.HG06.iidRows ν n).real {w | 3 * t ≤ (↑n)⁻¹ * ∑ i, g (w i)} ≤
              Real.exp (-2 * ↑n * t ^ 2)
```

### `DPTheory.HG06.iid_bernstein_net` (`theorem`, L10017)

```lean
theorem DPTheory.HG06.iid_bernstein_net :
∀ {Ω : Type} [Finite Ω] [inst : MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {ν : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ν] {n d : ℕ} {ι : Type}
  (S : Finset ι) (g : ι → Ω → ℝ) {t β : ℝ},
  0 < t →
    1 ≤ n →
      ↑n * t ^ 2 = DPTheory.HG06.pubV d β →
        Real.exp (-DPTheory.HG06.pubH β) ≤ β / 64 →
          0 ≤ DPTheory.HG06.pubH β →
            S.card ≤ 9 ^ (2 * d) →
              (∀ i ∈ S, ∀ (x : Ω), |t * g i x| ≤ 1) →
                (∀ i ∈ S, ∫ (x : Ω), g i x ∂ν = 0) →
                  (∀ i ∈ S, ∫ (x : Ω), g i x ^ 2 ∂ν ≤ 1) →
                    (DPTheory.HG06.iidRows ν n).real
                        {w | ∃ i ∈ S, 3 * t < |(↑n)⁻¹ * ∑ j, g i (w j)|} ≤
                      β / 32
```

### `DPTheory.HG06.eucNorm_of_net` (`theorem`, L10059)

```lean
theorem DPTheory.HG06.eucNorm_of_net :
∀ {d : ℕ} {N : Finset (Fin d → ℝ)},
  (∀ (u : Fin d → ℝ),
      DPTheory.HG06.eucNorm u = 1 → ∃ x ∈ N, DPTheory.HG06.eucNorm (u - x) ≤ 1 / 4) →
    ∀ {v : Fin d → ℝ} {a : ℝ}, 0 ≤ a → (∀ x ∈ N, |x ⬝ᵥ v| ≤ a) → DPTheory.HG06.eucNorm v ≤ 4 / 3 * a
```

### `DPTheory.HG06.matrix_bound_of_net` (`theorem`, L10079)

```lean
theorem DPTheory.HG06.matrix_bound_of_net :
∀ {d : ℕ} {N : Finset (Fin d → ℝ)},
  (∀ (u : Fin d → ℝ),
      DPTheory.HG06.eucNorm u = 1 → ∃ x ∈ N, DPTheory.HG06.eucNorm (u - x) ≤ 1 / 4) →
    ∀ {A : Matrix (Fin d) (Fin d) ℝ},
      A.IsHermitian →
        (∀ x ∈ N, ∀ y ∈ N, |x ⬝ᵥ A.mulVec y| ≤ 1 / 8) →
          ∀ (v : Fin d → ℝ), DPTheory.HG06.eucNorm (A.mulVec v) ≤ 1 / 4 * DPTheory.HG06.eucNorm v
```

### `DPTheory.HG06.goodDesign_of_bounded` (`theorem`, L10103)

```lean
theorem DPTheory.HG06.goodDesign_of_bounded :
∀ {n d : ℕ} {B μ M K Γ ε δ β : ℝ} {f : ℝ → ℝ} {θ : Fin d → ℝ},
  DPTheory.HG06.PublicChecksPassed n d B μ M K Γ ε δ β →
    DPTheory.HG06.LinkSpec f B μ M →
      DPTheory.HG06.eucNorm θ ≤ Γ →
        ∀ (D : DPTheory.HG06.Dataset n d),
          (∀ (i : Fin n), DPTheory.HG06.eucNorm (D i).1 ≤ K) →
            (∀ (i : Fin n), |(D i).2| ≤ M) →
              (∀ (i : Fin n), |(D i).1 ⬝ᵥ θ| ≤ B) →
                (∀ (v : Fin d → ℝ),
                    DPTheory.HG06.eucNorm ((DPTheory.HG06.gramError D).mulVec v) ≤
                      1 / 4 * DPTheory.HG06.eucNorm v) →
                  DPTheory.HG06.eucNorm (DPTheory.HG06.sampleScore D θ f) ≤
                      4 * √(DPTheory.HG06.pubV d β / ↑n) →
                    DPTheory.HG06.GoodDesignEvent D 1 θ B K (DPTheory.HG06.pubU n d β)
                      (DPTheory.HG06.pubQ0 K) M (DPTheory.HG06.pubA n d Γ β)
                      (DPTheory.HG06.pubEll n d K β) (DPTheory.HG06.pubK ε δ β) f
```

### `DPTheory.HG06.boundedIID_bad_design` (`theorem`, L10224)

```lean
theorem DPTheory.HG06.boundedIID_bad_design :
∀ {Ω : Type} [Finite Ω] [inst : MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {ν : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ν] {n d : ℕ}
  {B μ M K Γ ε δ β : ℝ} {f : ℝ → ℝ} {θ : Fin d → ℝ} {row : Ω → DPTheory.HG06.GLMRow d},
  DPTheory.HG06.BoundedIsotropicModel ν row θ f B M K Γ →
    DPTheory.HG06.PublicChecksPassed n d B μ M K Γ ε δ β →
      DPTheory.HG06.LinkSpec f B μ M →
        (DPTheory.HG06.iidRows ν n) (DPTheory.HG06.boundedGoodSet n row θ f B M K Γ ε δ β)ᶜ ≤
          ENNReal.ofReal (β / 16)
```

### `DPTheory.HG06.glmFailure_measurable` (`theorem`, L10337)

```lean
theorem DPTheory.HG06.glmFailure_measurable :
∀ {d : ℕ} (θ : Fin d → ℝ) (α : ℝ), MeasurableSet (DPTheory.HG06.glmFailure θ α)
```

### `DPTheory.HG06.wrappedGLMMechanism_boundedIID` (`theorem`, L10345)

```lean
theorem DPTheory.HG06.wrappedGLMMechanism_boundedIID :
∀ {Ω : Type} [Finite Ω] [inst : MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {ν : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ν] {n d : ℕ}
  {B μ M K Γ α ε δ β : ℝ} {f : ℝ → ℝ} {θ : Fin d → ℝ} {row : Ω → DPTheory.HG06.GLMRow d},
  DPTheory.HG06.BoundedIsotropicModel ν row θ f B M K Γ →
    1 ≤ d →
      0 < α →
        α ≤ 1 →
          0 < ε →
            ε ≤ 1 →
              0 < δ →
                δ < 1 →
                  0 < β →
                    β ≤ 1 / 4 →
                      1 ≤ K →
                        DPTheory.HG06.LinkSpec f B μ M →
                          DPTheory.HG06.requiredSampleSize d K M μ Γ B α ε δ β ≤ n →
                            have W := DPTheory.HG06.wrappedGLMMechanism B μ M K Γ ε δ β f;
                            have law := (DPTheory.HG06.iidRows ν n).bind fun w => W (row ∘ w);
                            DPTheory.ProbApproxDP W DPTheory.HG06.RowReplaceAdj ε (δ / 4) ∧
                              DPTheory.ProbApproxDP W DPTheory.HG06.RowReplaceAdj ε δ ∧
                                1 - ENNReal.ofReal (3 * β / 4) ≤
                                    (DPTheory.HG06.iidRows ν n)
                                      (DPTheory.HG06.boundedGoodSet n row θ f B M K Γ ε δ β) ∧
                                  MeasureTheory.IsProbabilityMeasure law ∧
                                    law (DPTheory.HG06.glmFailure θ α) ≤ ENNReal.ofReal β ∧
                                      1 - ENNReal.ofReal β ≤ law (DPTheory.HG06.glmFailure θ α)ᶜ
```

### `DPTheory.HG06.gaussianReal_stein` (`theorem`, L10390)

```lean
theorem DPTheory.HG06.gaussianReal_stein :
∀ {f f' : ℝ → ℝ},
  (∀ (x : ℝ), HasDerivAt f (f' x) x) →
    MeasureTheory.Integrable f (ProbabilityTheory.gaussianReal 0 1) →
      MeasureTheory.Integrable f' (ProbabilityTheory.gaussianReal 0 1) →
        MeasureTheory.Integrable (fun x => x * f x) (ProbabilityTheory.gaussianReal 0 1) →
          ∫ (x : ℝ), x * f x ∂ProbabilityTheory.gaussianReal 0 1 =
            ∫ (x : ℝ), f' x ∂ProbabilityTheory.gaussianReal 0 1
```

### `DPTheory.HG06.gaussianReal_second` (`theorem`, L10426)

```lean
theorem DPTheory.HG06.gaussianReal_second :
MeasureTheory.Integrable (fun x => x * x) (ProbabilityTheory.gaussianReal 0 1) ∧
  ∫ (x : ℝ), x * x ∂ProbabilityTheory.gaussianReal 0 1 = 1
```

### `DPTheory.HG06.iid_coord_moments` (`theorem`, L10437)

```lean
theorem DPTheory.HG06.iid_coord_moments :
∀ {n : ℕ} {A : Type} [inst : MeasurableSpace A] {ν : MeasureTheory.Measure A}
  [MeasureTheory.IsProbabilityMeasure ν] {g : A → ℝ},
  MeasureTheory.Integrable g ν →
    ∫ (x : A), g x ∂ν = 0 →
      MeasureTheory.Integrable (fun x => g x * g x) ν →
        ∫ (x : A), g x * g x ∂ν = 1 →
          ∀ (i j : Fin n),
            have μ := MeasureTheory.Measure.pi fun x => ν;
            MeasureTheory.Integrable (fun w => g (w i)) μ ∧
              ∫ (w : Fin n → A), g (w i) ∂μ = 0 ∧
                MeasureTheory.Integrable (fun w => g (w i) * g (w j)) μ ∧
                  ∫ (w : Fin n → A), g (w i) * g (w j) ∂μ = if i = j then 1 else 0
```

### `DPTheory.HG06.instIsProbabilityMeasureProdForallFinRealBlockLaw` (`theorem`, L10470)

```lean
theorem DPTheory.HG06.instIsProbabilityMeasureProdForallFinRealBlockLaw :
∀ {l r : ℕ}, MeasureTheory.IsProbabilityMeasure (DPTheory.HG06.blockLaw l r)
```

### `DPTheory.HG06.blockEntry_moments` (`theorem`, L10474)

```lean
theorem DPTheory.HG06.blockEntry_moments :
∀ {l r : ℕ} (a b : DPTheory.HG06.BlockIndex l r),
  MeasureTheory.Integrable (DPTheory.HG06.blockEntry a) (DPTheory.HG06.blockLaw l r) ∧
    ∫ (z : (Fin l → ℝ) × (Fin r → ℝ)), DPTheory.HG06.blockEntry a z ∂DPTheory.HG06.blockLaw l r =
        0 ∧
      MeasureTheory.Integrable
          (fun z => DPTheory.HG06.blockEntry a z * DPTheory.HG06.blockEntry b z)
          (DPTheory.HG06.blockLaw l r) ∧
        ∫ (z : (Fin l → ℝ) × (Fin r → ℝ)),
            DPTheory.HG06.blockEntry a z *
              DPTheory.HG06.blockEntry b z ∂DPTheory.HG06.blockLaw l r =
          if a = b then 1 else 0
```

### `DPTheory.HG06.sum_square_orthogonal` (`theorem`, L10498)

```lean
theorem DPTheory.HG06.sum_square_orthogonal :
∀ {Ω ι : Type} [inst : MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω} [inst_1 : Fintype ι]
  [inst_2 : DecidableEq ι] (X : ι → Ω → ℝ),
  (∀ (a b : ι), MeasureTheory.Integrable (fun z => X a z * X b z) ν) →
    (∀ (a b : ι), ∫ (z : Ω), X a z * X b z ∂ν = if a = b then 1 else 0) →
      ∀ (c : ι → ℝ),
        MeasureTheory.Integrable (fun z => (∑ a, c a * X a z) ^ 2) ν ∧
          ∫ (z : Ω), (∑ a, c a * X a z) ^ 2 ∂ν = ∑ a, c a ^ 2
```

### `DPTheory.HG06.abs_integral_bound_of_square` (`theorem`, L10521)

```lean
theorem DPTheory.HG06.abs_integral_bound_of_square :
∀ {Ω : Type} [inst : MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure ν] {f : Ω → ℝ},
  MeasureTheory.Integrable f ν →
    MeasureTheory.Integrable (fun z => f z ^ 2) ν →
      (∫ (z : Ω), |f z| ∂ν) ^ 2 ≤ ∫ (z : Ω), f z ^ 2 ∂ν
```

### `DPTheory.HG06.gaussian_replacement_moments` (`theorem`, L10537)

```lean
theorem DPTheory.HG06.gaussian_replacement_moments :
∀ {l r : ℕ} (c : DPTheory.HG06.BlockIndex l r → ℝ),
  ∑ a, c a ^ 2 ≤ ↑r →
    MeasureTheory.Integrable (DPTheory.HG06.blockScore c) (DPTheory.HG06.blockLaw l r) ∧
      ∫ (z : (Fin l → ℝ) × (Fin r → ℝ)), DPTheory.HG06.blockScore c z ∂DPTheory.HG06.blockLaw l r =
          0 ∧
        ∫ (z : (Fin l → ℝ) × (Fin r → ℝ)),
              DPTheory.HG06.blockScore c z ^ 2 ∂DPTheory.HG06.blockLaw l r =
            ∑ a, c a ^ 2 ∧
          ∫ (z : (Fin l → ℝ) × (Fin r → ℝ)),
              |DPTheory.HG06.blockScore c z| ∂DPTheory.HG06.blockLaw l r ≤
            √↑r
```

### `DPTheory.HG06.instIsProbabilityMeasureForallFinProdForallRealBlockDataset` (`theorem`, L10562)

```lean
theorem DPTheory.HG06.instIsProbabilityMeasureForallFinProdForallRealBlockDataset :
∀ {l r n : ℕ}, MeasureTheory.IsProbabilityMeasure (DPTheory.HG06.blockDataset n l r)
```

### `DPTheory.HG06.gaussian_block_energy` (`theorem`, L10564)

```lean
theorem DPTheory.HG06.gaussian_block_energy :
∀ (n l r : ℕ),
  have E := fun w => ∑ a, (∑ i, DPTheory.HG06.blockEntry a (w i)) ^ 2;
  MeasureTheory.Integrable E (DPTheory.HG06.blockDataset n l r) ∧
    ∫ (w : Fin n → (Fin l → ℝ) × (Fin r → ℝ)), E w ∂DPTheory.HG06.blockDataset n l r = ↑n * ↑l * ↑r
```

### `DPTheory.HG06.integral_abs_of_sq_le` (`theorem`, L10588)

```lean
theorem DPTheory.HG06.integral_abs_of_sq_le :
∀ {Ω : Type} [inst : MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure ν] {f g : Ω → ℝ},
  Measurable f →
    MeasureTheory.Integrable g ν →
      (∀ (z : Ω), f z ^ 2 ≤ g z) →
        MeasureTheory.Integrable f ν ∧ ∫ (z : Ω), |f z| ∂ν ≤ √(∫ (z : Ω), g z ∂ν)
```

### `DPTheory.HG06.gaussian_block_envelope` (`theorem`, L10601)

```lean
theorem DPTheory.HG06.gaussian_block_envelope :
∀ (l r : ℕ),
  MeasureTheory.Integrable (fun z => DPTheory.HG06.eucNorm z.1 * DPTheory.HG06.eucNorm z.2)
      (DPTheory.HG06.blockLaw l r) ∧
    ∫ (z : (Fin l → ℝ) × (Fin r → ℝ)),
        DPTheory.HG06.eucNorm z.1 * DPTheory.HG06.eucNorm z.2 ∂DPTheory.HG06.blockLaw l r ≤
      √(↑l * ↑r)
```

### `DPTheory.HG06.gaussian_nonprivate_sum` (`theorem`, L10627)

```lean
theorem DPTheory.HG06.gaussian_nonprivate_sum :
∀ {l r n : ℕ} (c : (Fin n → DPTheory.HG06.BlockDraw l r) → DPTheory.HG06.BlockIndex l r → ℝ),
  Measurable c →
    (∀ (w : Fin n → DPTheory.HG06.BlockDraw l r), ∑ a, c w a ^ 2 ≤ ↑r) →
      MeasureTheory.Integrable (fun w => ∑ i, DPTheory.HG06.blockScore (c w) (w i))
          (DPTheory.HG06.blockDataset n l r) ∧
        ∫ (w : Fin n → (Fin l → ℝ) × (Fin r → ℝ)),
            |∑ i, DPTheory.HG06.blockScore (c w) (w i)| ∂DPTheory.HG06.blockDataset n l r ≤
          ↑r * √(↑n * ↑l)
```

### `DPTheory.HG06.gaussian_independent_replacement` (`theorem`, L10654)

```lean
theorem DPTheory.HG06.gaussian_independent_replacement :
∀ {A : Type} [inst : MeasurableSpace A] (ν : MeasureTheory.Measure A)
  [MeasureTheory.IsProbabilityMeasure ν] {l r : ℕ} (c : A → DPTheory.HG06.BlockIndex l r → ℝ),
  Measurable c →
    (∀ (a : A), ∑ j, c a j ^ 2 ≤ ↑r) →
      have S := fun p => DPTheory.HG06.blockScore (c p.1) p.2;
      have μ := ν.prod (DPTheory.HG06.blockLaw l r);
      MeasureTheory.Integrable S μ ∧
        ∫ (p : A × (Fin l → ℝ) × (Fin r → ℝ)), S p ∂μ = 0 ∧
          ∫ (p : A × (Fin l → ℝ) × (Fin r → ℝ)), |S p| ∂μ ≤ √↑r
```

### `DPTheory.HG06.sum_split_block` (`theorem`, L10691)

```lean
theorem DPTheory.HG06.sum_split_block :
∀ {l r : ℕ} (f : Fin (l + r) → ℝ),
  ∑ i, f i = ∑ i, f (finSumFinEquiv (Sum.inl i)) + ∑ j, f (finSumFinEquiv (Sum.inr j))
```

### `DPTheory.HG06.projectorBlock_frobenius` (`theorem`, L10696)

```lean
theorem DPTheory.HG06.projectorBlock_frobenius :
∀ {l r : ℕ} {Q : Matrix (Fin (l + r)) (Fin (l + r)) ℝ},
  DPTheory.HG06.IsOrthProjector Q r → ∑ a, DPTheory.HG06.projectorBlock Q a ^ 2 ≤ ↑r
```

### `DPTheory.HG06.projectorBlock_envelope` (`theorem`, L10709)

```lean
theorem DPTheory.HG06.projectorBlock_envelope :
∀ {l r : ℕ} {Q : Matrix (Fin (l + r)) (Fin (l + r)) ℝ},
  DPTheory.HG06.IsOrthProjector Q r →
    ∀ (z : DPTheory.HG06.BlockDraw l r),
      |DPTheory.HG06.blockScore (DPTheory.HG06.projectorBlock Q) z| ≤
        DPTheory.HG06.eucNorm z.1 * DPTheory.HG06.eucNorm z.2
```

### `DPTheory.HG06.instIsProbabilityMeasureSubtypeMatrixFinRealMemSubmonoidRotationRotationLaw` (`theorem`, L10762)

```lean
theorem DPTheory.HG06.instIsProbabilityMeasureSubtypeMatrixFinRealMemSubmonoidRotationRotationLaw :
∀ (d : ℕ), MeasureTheory.IsProbabilityMeasure (DPTheory.HG06.rotationLaw d)
```

### `DPTheory.HG06.instIsMulLeftInvariantSubtypeMatrixFinRealMemSubmonoidRotationRotationLaw` (`theorem`, L10765)

```lean
theorem DPTheory.HG06.instIsMulLeftInvariantSubtypeMatrixFinRealMemSubmonoidRotationRotationLaw :
∀ (d : ℕ), (DPTheory.HG06.rotationLaw d).IsMulLeftInvariant
```

### `DPTheory.HG06.rot_transpose` (`theorem`, L10773)

```lean
theorem DPTheory.HG06.rot_transpose :
∀ {d : ℕ} (U : ↥(DPTheory.HG06.Rotation d)), ↑U * (↑U).transpose = 1 ∧ (↑U).transpose * ↑U = 1
```

### `DPTheory.HG06.rotDiag_perm` (`theorem`, L10781)

```lean
theorem DPTheory.HG06.rotDiag_perm :
∀ {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (σ : Equiv.Perm (Fin d)) (U : ↥(DPTheory.HG06.Rotation d))
  (i : Fin d),
  DPTheory.HG06.rotDiag Q (DPTheory.HG06.permRot σ * U) i = DPTheory.HG06.rotDiag Q U (σ i)
```

### `DPTheory.HG06.rotDiag_cont` (`theorem`, L10798)

```lean
theorem DPTheory.HG06.rotDiag_cont :
∀ {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d),
  Continuous fun U => DPTheory.HG06.rotDiag Q U i
```

### `DPTheory.HG06.hitSpace_meas` (`theorem`, L10803)

```lean
theorem DPTheory.HG06.hitSpace_meas :
∀ {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (S : Finset (Fin d)),
  MeasurableSet (DPTheory.HG06.hitSpace Q S)
```

### `DPTheory.HG06.hitSpace_perm` (`theorem`, L10807)

```lean
theorem DPTheory.HG06.hitSpace_perm :
∀ {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (S : Finset (Fin d)) (σ : Equiv.Perm (Fin d))
  (U : ↥(DPTheory.HG06.Rotation d)),
  DPTheory.HG06.permRot σ * U ∈ DPTheory.HG06.hitSpace Q S ↔
    U ∈ DPTheory.HG06.hitSpace Q (Finset.map (Equiv.toEmbedding σ) S)
```

### `DPTheory.HG06.hitSpace_eq_prob` (`theorem`, L10812)

```lean
theorem DPTheory.HG06.hitSpace_eq_prob :
∀ {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) {S T : Finset (Fin d)},
  S.card = T.card →
    (DPTheory.HG06.rotationLaw d) (DPTheory.HG06.hitSpace Q S) =
      (DPTheory.HG06.rotationLaw d) (DPTheory.HG06.hitSpace Q T)
```

### `DPTheory.HG06.hitSpace_eq_integral` (`theorem`, L10822)

```lean
theorem DPTheory.HG06.hitSpace_eq_integral :
∀ {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (S : Finset (Fin d)) {i j : Fin d},
  i ∈ S →
    j ∈ S →
      ∫ (U : ↥(DPTheory.HG06.Rotation d)) in DPTheory.HG06.hitSpace Q S,
          DPTheory.HG06.rotDiag Q U i ∂DPTheory.HG06.rotationLaw d =
        ∫ (U : ↥(DPTheory.HG06.Rotation d)) in DPTheory.HG06.hitSpace Q S,
          DPTheory.HG06.rotDiag Q U j ∂DPTheory.HG06.rotationLaw d
```

### `DPTheory.HG06.hitSpace_tangent` (`theorem`, L10846)

```lean
theorem DPTheory.HG06.hitSpace_tangent :
∀ {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (S : Finset (Fin d)) (a : Fin d → ℝ),
  (∀ (i : Fin d), 0 ≤ a i) →
    (∀ (i : Fin d), a i ≠ 0 → i ∈ S) →
      (DPTheory.HG06.rotationLaw d) (DPTheory.HG06.hitSpace Q S) ≤
        ∫⁻ (U : ↥(DPTheory.HG06.Rotation d)),
          ENNReal.ofReal
            (Real.exp
              (∑ i,
                a i * (7 / 4 * DPTheory.HG06.rotDiag Q U i - 3 / 2))) ∂DPTheory.HG06.rotationLaw d
```

### `DPTheory.HG06.gaussianSample_spectral` (`theorem`, L10896)

```lean
theorem DPTheory.HG06.gaussianSample_spectral :
∀ {d r : ℕ} (X : Fin r → Fin d → ℝ),
  r ≤ d →
    ∃ V a S,
      S.card = r ∧
        (∀ (i : Fin d), 0 ≤ a i) ∧
          (∀ (i : Fin d), a i ≠ 0 → i ∈ S) ∧
            ∀ (B : Matrix (Fin d) (Fin d) ℝ),
              ∑ j, DPTheory.HG06.quadForm B (X j) = ∑ i, a i * DPTheory.HG06.rotDiag B V⁻¹ i
```

### `DPTheory.HG06.rotDiag_test` (`theorem`, L10937)

```lean
theorem DPTheory.HG06.rotDiag_test :
∀ {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (U : ↥(DPTheory.HG06.Rotation d)) (i : Fin d),
  DPTheory.HG06.rotDiag (DPTheory.HG06.testMatrix Q) U i =
    7 / 4 * DPTheory.HG06.rotDiag Q U i - 3 / 2
```

### `DPTheory.HG06.hitSpace_le_mgf` (`theorem`, L10944)

```lean
theorem DPTheory.HG06.hitSpace_le_mgf :
∀ {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (S : Finset (Fin d)) (X : Fin S.card → Fin d → ℝ),
  (DPTheory.HG06.rotationLaw d) (DPTheory.HG06.hitSpace Q S) ≤
    ∫⁻ (U : ↥(DPTheory.HG06.Rotation d)),
      ENNReal.ofReal
        (Real.exp
          (∑ j,
            DPTheory.HG06.quadForm (DPTheory.HG06.testMatrix Q)
              ((↑U).transpose.mulVec (X j)))) ∂DPTheory.HG06.rotationLaw d
```

### `DPTheory.HG06.sampleTest_integral` (`theorem`, L10960)

```lean
theorem DPTheory.HG06.sampleTest_integral :
∀ {d r : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ},
  DPTheory.HG06.IsOrthProjector Q r →
    ∀ (m : ℕ) (U : ↥(DPTheory.HG06.Rotation d)),
      (∫⁻ (X : Fin m → Fin d → ℝ),
          ENNReal.ofReal
            (Real.exp
              (∑ j,
                DPTheory.HG06.quadForm (DPTheory.HG06.testMatrix Q)
                  ((↑U).transpose.mulVec
                    (X j)))) ∂MeasureTheory.Measure.pi fun x => DPTheory.HG06.stdGaussian d) =
        ENNReal.ofReal ((√2 ^ r * (1 / 2) ^ (d - r)) ^ m)
```

### `DPTheory.HG06.haar_hitSpace_bound` (`theorem`, L10994)

```lean
theorem DPTheory.HG06.haar_hitSpace_bound :
∀ {d r : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ},
  DPTheory.HG06.IsOrthProjector Q r →
    2 * r ≤ d →
      ∀ (S : Finset (Fin d)),
        S.card = r →
          (DPTheory.HG06.rotationLaw d) (DPTheory.HG06.hitSpace Q S) ≤
            ENNReal.ofReal (Real.exp (-49 * ↑d * ↑r / 1024))
```

### `DPTheory.HG06.haarPlane_measurable` (`theorem`, L11033)

```lean
theorem DPTheory.HG06.haarPlane_measurable :
∀ {d : ℕ} (S : Finset (Fin d)), Measurable (DPTheory.HG06.haarPlane S)
```

### `DPTheory.HG06.haarPlane_trace` (`theorem`, L11038)

```lean
theorem DPTheory.HG06.haarPlane_trace :
∀ {d : ℕ} (S : Finset (Fin d)) (U : ↥(DPTheory.HG06.Rotation d)) (Q : Matrix (Fin d) (Fin d) ℝ),
  (DPTheory.HG06.haarPlane S U * Q).trace = ∑ i ∈ S, DPTheory.HG06.rotDiag Q U i
```

### `DPTheory.HG06.haarPlane_projector` (`theorem`, L11045)

```lean
theorem DPTheory.HG06.haarPlane_projector :
∀ {d : ℕ} (S : Finset (Fin d)) (U : ↥(DPTheory.HG06.Rotation d)),
  DPTheory.HG06.IsOrthProjector (DPTheory.HG06.haarPlane S U) S.card
```

### `DPTheory.HG06.haarPlane_overlap_tail` (`theorem`, L11065)

```lean
theorem DPTheory.HG06.haarPlane_overlap_tail :
∀ {d : ℕ} (S : Finset (Fin d)),
  2 * S.card ≤ d →
    DPTheory.HG06.RandomProjectorOverlapTail (DPTheory.HG06.rotationLaw d) S.card
      (DPTheory.HG06.haarPlane S)
```

### `DPTheory.HG06.spikeFactor_covariance` (`theorem`, L11075)

```lean
theorem DPTheory.HG06.spikeFactor_covariance :
∀ {d : ℕ} (S : Finset (Fin d)) {s : ℝ},
  0 ≤ s →
    ∀ (U : ↥(DPTheory.HG06.Rotation d)),
      DPTheory.HG06.spikeFactor S s U * (DPTheory.HG06.spikeFactor S s U).transpose =
        DPTheory.HG06.spikedCov (DPTheory.HG06.haarPlane S U) s
```

### `DPTheory.HG06.instIsProbabilityMeasureProdSubtypeMatrixFinRealMemSubmonoidRotationForallForallSpikedExperiment` (`theorem`, L11088)

```lean
theorem DPTheory.HG06.instIsProbabilityMeasureProdSubtypeMatrixFinRealMemSubmonoidRotationForallForallSpikedExperiment :
∀ (n d : ℕ), MeasureTheory.IsProbabilityMeasure (DPTheory.HG06.spikedExperiment n d)
```

### `DPTheory.HG06.spikedData_measurable` (`theorem`, L11096)

```lean
theorem DPTheory.HG06.spikedData_measurable :
∀ {d : ℕ} (n : ℕ) (S : Finset (Fin d)) (s : ℝ), Measurable (DPTheory.HG06.spikedData S s)
```

### `DPTheory.HG06.preconditioner_pureDP_haar` (`theorem`, L11102)

```lean
theorem DPTheory.HG06.preconditioner_pureDP_haar :
∀ {d n : ℕ} {C ε : ℝ} (S : Finset (Fin d)),
  1 ≤ S.card →
    2 * S.card ≤ d →
      1 ≤ C →
        ∀ {M : (Fin n → Fin d → ℝ) → MeasureTheory.Measure (Matrix (Fin d) (Fin d) ℝ)},
          DPTheory.ProbPureDP M DPTheory.HammingAdj ε →
            ∀ (Q_map : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ),
              Measurable Q_map →
                (∀ (T : Matrix (Fin d) (Fin d) ℝ), DPTheory.HG06.IsOrthProjector (Q_map T) S.card) →
                  (∀ (T : Matrix (Fin d) (Fin d) ℝ) (hM : (T⁻¹ * T⁻¹.transpose).PosDef),
                      DPTheory.HG06.IsTopProjector (T⁻¹ * T⁻¹.transpose) hM S.card (Q_map T)) →
                    ENNReal.ofReal (3 / 4) ≤
                        ∫⁻ (w : ↥(DPTheory.HG06.Rotation d) × (Fin n → Fin d → ℝ)),
                          (M (DPTheory.HG06.spikedData S (16 * C) w))
                            {T |
                              DPTheory.HG06.PrecondSuccess (DPTheory.HG06.haarPlane S w.1) C
                                T} ∂DPTheory.HG06.spikedExperiment n d →
                      49 * ↑d * ↑S.card / 1024 + Real.log (3 / 4) ≤ ↑n * ε
```

### `DPTheory.HG06.givens_mul` (`theorem`, L11142)

```lean
theorem DPTheory.HG06.givens_mul :
∀ {d : ℕ} {i j : Fin d},
  i ≠ j →
    ∀ (t : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) (k l : Fin d),
      (DPTheory.HG06.givens i j t * A) k l =
        if k = i then Real.cos t * A i l + Real.sin t * A j l
        else if k = j then Real.cos t * A j l - Real.sin t * A i l else A k l
```

### `DPTheory.HG06.rotEntry_symm` (`theorem`, L11168)

```lean
theorem DPTheory.HG06.rotEntry_symm :
∀ {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ},
  A.IsHermitian →
    ∀ (U : ↥(DPTheory.HG06.Rotation d)) (i j : Fin d),
      DPTheory.HG06.rotEntry A U j i = DPTheory.HG06.rotEntry A U i j
```

### `DPTheory.HG06.rotEntry_shift` (`theorem`, L11175)

```lean
theorem DPTheory.HG06.rotEntry_shift :
∀ {d : ℕ} {i j : Fin d} (h : i ≠ j) (t : ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
  (U : ↥(DPTheory.HG06.Rotation d)) (k l : Fin d),
  DPTheory.HG06.rotEntry A (DPTheory.HG06.planeRot h t * U) k l =
    (DPTheory.HG06.givens i j t * (↑U * A * (↑U).transpose) *
        (DPTheory.HG06.givens i j t).transpose)
      k l
```

### `DPTheory.HG06.mul_givens` (`theorem`, L11183)

```lean
theorem DPTheory.HG06.mul_givens :
∀ {d : ℕ} {i j : Fin d},
  i ≠ j →
    ∀ (t : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) (k l : Fin d),
      (A * (DPTheory.HG06.givens i j t).transpose) k l =
        if l = i then Real.cos t * A k i + Real.sin t * A k j
        else if l = j then Real.cos t * A k j - Real.sin t * A k i else A k l
```

### `DPTheory.HG06.rotated_tilt` (`theorem`, L11196)

```lean
theorem DPTheory.HG06.rotated_tilt :
∀ {d : ℕ} {i j : Fin d} {S : Finset (Fin d)},
  i ∈ S →
    j ∉ S →
      ∀ (h : i ≠ j) (t : ℝ) {A : Matrix (Fin d) (Fin d) ℝ},
        A.IsHermitian →
          ∀ (U : ↥(DPTheory.HG06.Rotation d)),
            DPTheory.HG06.tilt S A (DPTheory.HG06.planeRot h t * U) =
              DPTheory.HG06.tilt S A U *
                Real.exp
                  (Real.sin t ^ 2 / 2 *
                      (DPTheory.HG06.rotDiag A U j - DPTheory.HG06.rotDiag A U i) +
                    Real.cos t * Real.sin t * DPTheory.HG06.rotEntry A U i j)
```

### `DPTheory.HG06.rotated_entry` (`theorem`, L11221)

```lean
theorem DPTheory.HG06.rotated_entry :
∀ {d : ℕ} {i j : Fin d} (h : i ≠ j) (t : ℝ) {Q : Matrix (Fin d) (Fin d) ℝ},
  Q.IsHermitian →
    ∀ (U : ↥(DPTheory.HG06.Rotation d)),
      DPTheory.HG06.rotEntry Q (DPTheory.HG06.planeRot h t * U) i j =
        (Real.cos t ^ 2 - Real.sin t ^ 2) * DPTheory.HG06.rotEntry Q U i j +
          Real.cos t * Real.sin t * (DPTheory.HG06.rotDiag Q U j - DPTheory.HG06.rotDiag Q U i)
```

### `DPTheory.HG06.compact_haar_derivative` (`theorem`, L11233)

```lean
theorem DPTheory.HG06.compact_haar_derivative :
∀ {d : ℕ} (F F' : ℝ → ↥(DPTheory.HG06.Rotation d) → ℝ),
  (∀ (t : ℝ), Continuous (F t)) →
    Continuous (Function.uncurry F') →
      (∀ (t : ℝ) (U : ↥(DPTheory.HG06.Rotation d)), HasDerivAt (fun x => F x U) (F' t U) t) →
        (∀ (t : ℝ),
            ∫ (U : ↥(DPTheory.HG06.Rotation d)), F t U ∂DPTheory.HG06.rotationLaw d =
              ∫ (U : ↥(DPTheory.HG06.Rotation d)), F 0 U ∂DPTheory.HG06.rotationLaw d) →
          ∫ (U : ↥(DPTheory.HG06.Rotation d)), F' 0 U ∂DPTheory.HG06.rotationLaw d = 0
```

### `DPTheory.HG06.tilt_cont` (`theorem`, L11253)

```lean
theorem DPTheory.HG06.tilt_cont :
∀ {d : ℕ} (S : Finset (Fin d)) (A : Matrix (Fin d) (Fin d) ℝ), Continuous (DPTheory.HG06.tilt S A)
```

### `DPTheory.HG06.haar_cross_derivative` (`theorem`, L11259)

```lean
theorem DPTheory.HG06.haar_cross_derivative :
∀ {d : ℕ} {S : Finset (Fin d)} {i j : Fin d},
  i ∈ S →
    j ∉ S →
      ∀ {A Q : Matrix (Fin d) (Fin d) ℝ},
        A.IsHermitian →
          Q.IsHermitian →
            ∫ (U : ↥(DPTheory.HG06.Rotation d)),
                (DPTheory.HG06.rotDiag Q U j - DPTheory.HG06.rotDiag Q U i +
                    DPTheory.HG06.rotEntry Q U i j * DPTheory.HG06.rotEntry A U i j) *
                  DPTheory.HG06.tilt S A U ∂DPTheory.HG06.rotationLaw d =
              0
```

### `DPTheory.HG06.haar_rotation_stein` (`theorem`, L11308)

```lean
theorem DPTheory.HG06.haar_rotation_stein :
∀ {d : ℕ} (S : Finset (Fin d)) {A Q : Matrix (Fin d) (Fin d) ℝ},
  A.IsHermitian →
    DPTheory.HG06.IsOrthProjector Q S.card →
      ∫ (U : ↥(DPTheory.HG06.Rotation d)),
          (↑d * (DPTheory.HG06.haarPlane S U * Q).trace - ↑S.card ^ 2) *
            DPTheory.HG06.tilt S A U ∂DPTheory.HG06.rotationLaw d =
        ∫ (U : ↥(DPTheory.HG06.Rotation d)),
          (∑ i ∈ S, ∑ j ∈ Sᶜ, DPTheory.HG06.rotEntry Q U i j * DPTheory.HG06.rotEntry A U i j) *
            DPTheory.HG06.tilt S A U ∂DPTheory.HG06.rotationLaw d
```

### `DPTheory.HG06.pi_density` (`theorem`, L11361)

```lean
theorem DPTheory.HG06.pi_density :
∀ {n : ℕ} {A : Type} [inst : MeasurableSpace A] (μ : MeasureTheory.Measure A)
  [MeasureTheory.IsProbabilityMeasure μ] (ν : Fin n → MeasureTheory.Measure A)
  [∀ (i : Fin n), MeasureTheory.IsProbabilityMeasure (ν i)] (f : Fin n → A → ℝ),
  (∀ (i : Fin n), Measurable (f i)) →
    (∀ (i : Fin n) (x : A), 0 ≤ f i x) →
      (∀ (i : Fin n), ν i = μ.withDensity fun x => ENNReal.ofReal (f i x)) →
        MeasureTheory.Measure.pi ν =
          (MeasureTheory.Measure.pi fun x => μ).withDensity fun z => ENNReal.ofReal (∏ i, f i (z i))
```

### `DPTheory.HG06.scalar_scale_density` (`theorem`, L11399)

```lean
theorem DPTheory.HG06.scalar_scale_density :
∀ {b : ℝ},
  0 < b →
    MeasureTheory.Measure.map (fun x => b * x) (ProbabilityTheory.gaussianReal 0 1) =
      (ProbabilityTheory.gaussianReal 0 1).withDensity fun x =>
        ENNReal.ofReal (b⁻¹ * Real.exp ((1 - (b ^ 2)⁻¹) * x ^ 2 / 2))
```

### `DPTheory.HG06.map_tilt` (`theorem`, L11418)

```lean
theorem DPTheory.HG06.map_tilt :
∀ {A B : Type} [inst : MeasurableSpace A] [inst_1 : MeasurableSpace B] {μ : MeasureTheory.Measure A}
  {ν : MeasureTheory.Measure B} {f : A → B},
  MeasureTheory.MeasurePreserving f μ ν →
    ∀ {g : B → ENNReal},
      Measurable g → MeasureTheory.Measure.map f (μ.withDensity (g ∘ f)) = ν.withDensity g
```

### `DPTheory.HG06.spikeDraw_map` (`theorem`, L11438)

```lean
theorem DPTheory.HG06.spikeDraw_map :
∀ {d : ℕ} (S : Finset (Fin d)) {b : ℝ},
  0 < b →
    ∀ (U : ↥(DPTheory.HG06.Rotation d)),
      MeasureTheory.Measure.map (DPTheory.HG06.spikeDraw S b U) (DPTheory.HG06.stdGaussian d) =
        (DPTheory.HG06.stdGaussian d).withDensity fun x =>
          ENNReal.ofReal (DPTheory.HG06.spikeDensity S b U x)
```

### `DPTheory.HG06.spikeScatter_entry` (`theorem`, L11475)

```lean
theorem DPTheory.HG06.spikeScatter_entry :
∀ {d n : ℕ} (b : ℝ) (X : Fin n → Fin d → ℝ) (U : ↥(DPTheory.HG06.Rotation d)) (i j : Fin d),
  DPTheory.HG06.rotEntry (DPTheory.HG06.spikeScatter b X) U i j =
    (1 - (b ^ 2)⁻¹) * ∑ k, (↑U).mulVec (X k) i * (↑U).mulVec (X k) j
```

### `DPTheory.HG06.spikeDensity_dataset` (`theorem`, L11483)

```lean
theorem DPTheory.HG06.spikeDensity_dataset :
∀ {d n : ℕ} (S : Finset (Fin d)) (b : ℝ) (U : ↥(DPTheory.HG06.Rotation d)) (X : Fin n → Fin d → ℝ),
  ∏ i, DPTheory.HG06.spikeDensity S b U (X i) =
    (b⁻¹ ^ S.card) ^ n * DPTheory.HG06.tilt S (DPTheory.HG06.spikeScatter b X) U
```

### `DPTheory.HG06.instIsProbabilityMeasureForallFinForallRealNormalRows` (`theorem`, L11495)

```lean
theorem DPTheory.HG06.instIsProbabilityMeasureForallFinForallRealNormalRows :
∀ {d n : ℕ}, MeasureTheory.IsProbabilityMeasure (DPTheory.HG06.normalRows n d)
```

### `DPTheory.HG06.spikeRows_map` (`theorem`, L11497)

```lean
theorem DPTheory.HG06.spikeRows_map :
∀ {d : ℕ} (S : Finset (Fin d)) {b : ℝ},
  0 < b →
    ∀ (U : ↥(DPTheory.HG06.Rotation d)) (n : ℕ),
      MeasureTheory.Measure.map (fun w i => DPTheory.HG06.spikeDraw S b U (w i))
          (DPTheory.HG06.normalRows n d) =
        (DPTheory.HG06.normalRows n d).withDensity fun X =>
          ENNReal.ofReal
            ((b⁻¹ ^ S.card) ^ n * DPTheory.HG06.tilt S (DPTheory.HG06.spikeScatter b X) U)
```

### `DPTheory.HG06.joint_tilt_map` (`theorem`, L11509)

```lean
theorem DPTheory.HG06.joint_tilt_map :
∀ {A B C : Type} [inst : MeasurableSpace A] [inst_1 : MeasurableSpace B]
  [inst_2 : MeasurableSpace C] {μ : MeasureTheory.Measure A} {ν : MeasureTheory.Measure B}
  {ρ : MeasureTheory.Measure C} [MeasureTheory.IsProbabilityMeasure ν]
  [MeasureTheory.IsProbabilityMeasure ρ] {f : A → B → C},
  Measurable (Function.uncurry f) →
    ∀ {L : A → C → ℝ},
      Measurable (Function.uncurry L) →
        (∀ (a : A),
            MeasureTheory.Measure.map (f a) ν = ρ.withDensity fun x => ENNReal.ofReal (L a x)) →
          MeasureTheory.Measure.map (fun w => (w.1, f w.1 w.2)) (μ.prod ν) =
            (μ.prod ρ).withDensity fun w => ENNReal.ofReal (L w.1 w.2)
```

### `DPTheory.HG06.integral_tilt_zero` (`theorem`, L11531)

```lean
theorem DPTheory.HG06.integral_tilt_zero :
∀ {A B C : Type} [inst : MeasurableSpace A] [inst_1 : MeasurableSpace B]
  [inst_2 : MeasurableSpace C] {μ : MeasureTheory.Measure A} {ν : MeasureTheory.Measure B}
  {ρ : MeasureTheory.Measure C} [MeasureTheory.IsProbabilityMeasure μ]
  [MeasureTheory.IsProbabilityMeasure ν] [MeasureTheory.IsProbabilityMeasure ρ] {f : A → B → C},
  Measurable (Function.uncurry f) →
    ∀ {L : A → C → ℝ},
      Measurable (Function.uncurry L) →
        (∀ (a : A) (x : C), 0 ≤ L a x) →
          (∀ (a : A),
              MeasureTheory.Measure.map (f a) ν = ρ.withDensity fun x => ENNReal.ofReal (L a x)) →
            ∀ (g : A → C → ℝ),
              Measurable (Function.uncurry g) →
                MeasureTheory.Integrable (fun w => g w.1 (f w.1 w.2)) (μ.prod ν) →
                  (∀ (x : C), ∫ (a : A), L a x * g a x ∂μ = 0) →
                    ∫ (w : A × B), g w.1 (f w.1 w.2) ∂μ.prod ν = 0
```

### `DPTheory.HG06.highAxes_card` (`theorem`, L11564)

```lean
theorem DPTheory.HG06.highAxes_card :
∀ (l r : ℕ), (DPTheory.HG06.highAxes l r).card = r
```

### `DPTheory.HG06.highAxes_compl` (`theorem`, L11566)

```lean
theorem DPTheory.HG06.highAxes_compl :
∀ (l r : ℕ), (DPTheory.HG06.highAxes l r)ᶜ = DPTheory.HG06.lowAxes l r
```

### `DPTheory.HG06.joinBlock_preserving` (`theorem`, L11574)

```lean
theorem DPTheory.HG06.joinBlock_preserving :
∀ (l r : ℕ),
  MeasureTheory.MeasurePreserving DPTheory.HG06.joinBlock (DPTheory.HG06.blockLaw l r)
    (DPTheory.HG06.stdGaussian (l + r))
```

### `DPTheory.HG06.decode_cont` (`theorem`, L11592)

```lean
theorem DPTheory.HG06.decode_cont :
∀ {n l r : ℕ} (b : ℝ), Continuous (Function.uncurry (DPTheory.HG06.decode b))
```

### `DPTheory.HG06.decode_map` (`theorem`, L11608)

```lean
theorem DPTheory.HG06.decode_map :
∀ {l r : ℕ} {b : ℝ},
  0 < b →
    ∀ (U : ↥(DPTheory.HG06.Rotation (l + r))) (n : ℕ),
      MeasureTheory.Measure.map (DPTheory.HG06.decode b U) (DPTheory.HG06.blockDataset n l r) =
        (DPTheory.HG06.normalRows n (l + r)).withDensity fun X =>
          ENNReal.ofReal
            ((b⁻¹ ^ (DPTheory.HG06.highAxes l r).card) ^ n *
              DPTheory.HG06.tilt (DPTheory.HG06.highAxes l r) (DPTheory.HG06.spikeScatter b X) U)
```

### `DPTheory.HG06.matrixSecondCountable` (`theorem`, L11619)

```lean
theorem DPTheory.HG06.matrixSecondCountable :
∀ (d : ℕ), SecondCountableTopology (DPTheory.HG06.MatR d)
```

### `DPTheory.HG06.projector_mem_box` (`theorem`, L11626)

```lean
theorem DPTheory.HG06.projector_mem_box :
∀ {d r : ℕ} {Q : DPTheory.HG06.MatR d},
  DPTheory.HG06.IsOrthProjector Q r → Q ∈ DPTheory.HG06.projectorBox d r
```

### `DPTheory.HG06.projector_integrable` (`theorem`, L11640)

```lean
theorem DPTheory.HG06.projector_integrable :
∀ {d r : ℕ} {A : Type} [inst : MeasurableSpace A] {ν : MeasureTheory.Measure A}
  [MeasureTheory.IsFiniteMeasure ν] {U : A → ↥(DPTheory.HG06.Rotation d)}
  {Q : A → DPTheory.HG06.MatR d},
  Measurable U →
    Measurable Q →
      (∀ (a : A), DPTheory.HG06.IsOrthProjector (Q a) r) →
        ∀ {F : ↥(DPTheory.HG06.Rotation d) × DPTheory.HG06.MatR d → ℝ},
          Continuous F → MeasureTheory.Integrable (fun a => F (U a, Q a)) ν
```

### `DPTheory.HG06.averaged_stein` (`theorem`, L11657)

```lean
theorem DPTheory.HG06.averaged_stein :
∀ {d : ℕ} (S : Finset (Fin d)) {A : DPTheory.HG06.MatR d},
  Matrix.IsHermitian A →
    ∀ (ν : MeasureTheory.Measure (DPTheory.HG06.MatR d)) [MeasureTheory.IsProbabilityMeasure ν]
      {Q : DPTheory.HG06.MatR d → DPTheory.HG06.MatR d},
      Measurable Q →
        (∀ (T : DPTheory.HG06.MatR d), DPTheory.HG06.IsOrthProjector (Q T) S.card) →
          ∫ (U : ↥(DPTheory.HG06.Rotation d)),
              DPTheory.HG06.tilt S A U *
                ∫ (T : DPTheory.HG06.MatR d),
                  DPTheory.HG06.scoreGap S A U (Q T) ∂ν ∂DPTheory.HG06.rotationLaw d =
            0
```

### `DPTheory.HG06.rot_projector` (`theorem`, L11685)

```lean
theorem DPTheory.HG06.rot_projector :
∀ {d r : ℕ} {Q : DPTheory.HG06.MatR d},
  DPTheory.HG06.IsOrthProjector Q r →
    ∀ (U : ↥(DPTheory.HG06.Rotation d)), DPTheory.HG06.IsOrthProjector (↑U * Q * (↑U).transpose) r
```

### `DPTheory.HG06.scatter_cross` (`theorem`, L11697)

```lean
theorem DPTheory.HG06.scatter_cross :
∀ {n l r : ℕ} {b : ℝ},
  0 < b →
    ∀ (U : ↥(DPTheory.HG06.Rotation (l + r))) (w : DPTheory.HG06.Blocks n l r) (i : Fin r)
      (j : Fin l),
      DPTheory.HG06.rotEntry (DPTheory.HG06.spikeScatter b (DPTheory.HG06.decode b U w)) U
          (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j)) =
        DPTheory.HG06.spikeG b * ∑ k, DPTheory.HG06.blockEntry (j, i) (w k)
```

### `DPTheory.HG06.scoreGap_decode` (`theorem`, L11714)

```lean
theorem DPTheory.HG06.scoreGap_decode :
∀ {n l r : ℕ} {b : ℝ},
  0 < b →
    ∀ (U : ↥(DPTheory.HG06.Rotation (l + r))) (w : DPTheory.HG06.Blocks n l r)
      {Q : DPTheory.HG06.MatR (l + r)},
      DPTheory.HG06.IsOrthProjector Q r →
        DPTheory.HG06.scoreGap (DPTheory.HG06.highAxes l r)
            (DPTheory.HG06.spikeScatter b (DPTheory.HG06.decode b U w)) U Q =
          ↑(l + r) * (DPTheory.HG06.haarPlane (DPTheory.HG06.highAxes l r) U * Q).trace - ↑r ^ 2 -
            ∑ k, DPTheory.HG06.spikeG b * DPTheory.HG06.blockScore (DPTheory.HG06.blockQ U Q) (w k)
```

### `DPTheory.HG06.instIsProbabilityMeasureProdSubtypeMatrixFinHAddNatRealMemSubmonoidRotationForallForallFitLaw` (`theorem`, L11739)

```lean
theorem DPTheory.HG06.instIsProbabilityMeasureProdSubtypeMatrixFinHAddNatRealMemSubmonoidRotationForallForallFitLaw :
∀ {n l r : ℕ}, MeasureTheory.IsProbabilityMeasure (DPTheory.HG06.fitLaw n l r)
```

### `DPTheory.HG06.instIsProbabilityMeasureProdSubtypeMatrixFinHAddNatRealMemSubmonoidRotationForallForallPairLaw` (`theorem`, L11740)

```lean
theorem DPTheory.HG06.instIsProbabilityMeasureProdSubtypeMatrixFinHAddNatRealMemSubmonoidRotationForallForallPairLaw :
∀ {n l r : ℕ}, MeasureTheory.IsProbabilityMeasure (DPTheory.HG06.pairLaw n l r)
```

### `DPTheory.HG06.omitRow_preserving` (`theorem`, L11745)

```lean
theorem DPTheory.HG06.omitRow_preserving :
∀ {n l r : ℕ} (i : Fin n),
  MeasureTheory.MeasurePreserving (DPTheory.HG06.omitRow i) (DPTheory.HG06.pairLaw n l r)
    ((DPTheory.HG06.fitLaw n l r).prod (DPTheory.HG06.blockLaw l r))
```

### `DPTheory.HG06.preserving_integral` (`theorem`, L11769)

```lean
theorem DPTheory.HG06.preserving_integral :
∀ {A B : Type} [inst : MeasurableSpace A] [inst_1 : MeasurableSpace B] {μ : MeasureTheory.Measure A}
  {ν : MeasureTheory.Measure B} {f : A → B},
  MeasureTheory.MeasurePreserving f μ ν →
    ∀ {g : B → ℝ}, MeasureTheory.Integrable g ν → ∫ (a : A), g (f a) ∂μ = ∫ (b : B), g b ∂ν
```

### `DPTheory.HG06.score_kernel_meas` (`theorem`, L11775)

```lean
theorem DPTheory.HG06.score_kernel_meas :
∀ {A B C : Type} [inst : MeasurableSpace A] [inst_1 : MeasurableSpace B]
  [inst_2 : MeasurableSpace C] {M : ProbabilityTheory.Kernel B C}
  [ProbabilityTheory.IsMarkovKernel M] {D : A → B},
  Measurable D →
    ∀ {F : A → C → ℝ},
      Measurable (Function.uncurry F) → Measurable fun a => ∫ (T : C), F a T ∂M (D a)
```

### `DPTheory.HG06.designP_proj` (`theorem`, L11790)

```lean
theorem DPTheory.HG06.designP_proj :
∀ {n l r : ℕ} (w : DPTheory.HG06.FitSpace n l r),
  DPTheory.HG06.IsOrthProjector (DPTheory.HG06.designP w) r
```

### `DPTheory.HG06.rowScore_le` (`theorem`, L11793)

```lean
theorem DPTheory.HG06.rowScore_le :
∀ {n l r : ℕ} {b : ℝ},
  0 ≤ DPTheory.HG06.spikeG b →
    ∀ (i : Fin n) (w : DPTheory.HG06.FitSpace n l r) {Q : DPTheory.HG06.MatR (l + r)},
      DPTheory.HG06.IsOrthProjector Q r →
        |DPTheory.HG06.rowScore b i w Q| ≤ DPTheory.HG06.rowEnvelope b i w
```

### `DPTheory.HG06.rowEnvelope_moment` (`theorem`, L11799)

```lean
theorem DPTheory.HG06.rowEnvelope_moment :
∀ {n l r : ℕ} {b : ℝ},
  0 ≤ DPTheory.HG06.spikeG b →
    ∀ (i : Fin n),
      MeasureTheory.Integrable (DPTheory.HG06.rowEnvelope b i) (DPTheory.HG06.fitLaw n l r) ∧
        ∫ (w : ↥(DPTheory.HG06.Rotation (l + r)) × (Fin n → (Fin l → ℝ) × (Fin r → ℝ))),
            DPTheory.HG06.rowEnvelope b i w ∂DPTheory.HG06.fitLaw n l r ≤
          DPTheory.HG06.spikeG b * √(↑(l + r) * ↑r)
```

### `DPTheory.HG06.compose_second_meas` (`theorem`, L11810)

```lean
theorem DPTheory.HG06.compose_second_meas :
∀ {A B C : Type} [inst : MeasurableSpace A] [inst_1 : MeasurableSpace B]
  [inst_2 : MeasurableSpace C] (F : A → B → ℝ),
  Measurable (Function.uncurry F) →
    ∀ {Q : C → B}, Measurable Q → Measurable (Function.uncurry fun a c => F a (Q c))
```

### `DPTheory.HG06.fitData_meas` (`theorem`, L11822)

```lean
theorem DPTheory.HG06.fitData_meas :
∀ {n l r : ℕ} (b : ℝ), Measurable (DPTheory.HG06.fitData b)
```

### `DPTheory.HG06.rowScore_measurable` (`theorem`, L11824)

```lean
theorem DPTheory.HG06.rowScore_measurable :
∀ {n l r : ℕ} {Q : DPTheory.HG06.MatR (l + r) → DPTheory.HG06.MatR (l + r)} (b : ℝ) (i : Fin n),
  Measurable Q → Measurable (Function.uncurry fun w T => DPTheory.HG06.rowScore b i w (Q T))
```

### `DPTheory.HG06.score_orig_int` (`theorem`, L11831)

```lean
theorem DPTheory.HG06.score_orig_int :
∀ {n l r : ℕ} {Q : DPTheory.HG06.MatR (l + r) → DPTheory.HG06.MatR (l + r)} {b : ℝ}
  (M : DPTheory.HG06.PreKernel n (l + r)) [ProbabilityTheory.IsMarkovKernel M],
  Measurable Q →
    (∀ (T : DPTheory.HG06.MatR (l + r)), DPTheory.HG06.IsOrthProjector (Q T) r) →
      0 ≤ DPTheory.HG06.spikeG b →
        ∀ (i : Fin n),
          MeasureTheory.Integrable
            (fun w =>
              ∫ (T : DPTheory.HG06.MatR (l + r)),
                DPTheory.HG06.rowScore b i w (Q T) ∂M (DPTheory.HG06.fitData b w))
            (DPTheory.HG06.fitLaw n l r)
```

### `DPTheory.HG06.score_one_int` (`theorem`, L11842)

```lean
theorem DPTheory.HG06.score_one_int :
∀ {n l r : ℕ} {Q : DPTheory.HG06.MatR (l + r) → DPTheory.HG06.MatR (l + r)} {b : ℝ}
  (ν : MeasureTheory.Measure (DPTheory.HG06.MatR (l + r))) [MeasureTheory.IsProbabilityMeasure ν],
  Measurable Q →
    (∀ (T : DPTheory.HG06.MatR (l + r)), DPTheory.HG06.IsOrthProjector (Q T) r) →
      0 ≤ DPTheory.HG06.spikeG b →
        ∀ (i : Fin n) (w : DPTheory.HG06.FitSpace n l r),
          MeasureTheory.Integrable (fun T => DPTheory.HG06.rowScore b i w (Q T)) ν
```

### `DPTheory.HG06.overlap_int` (`theorem`, L11850)

```lean
theorem DPTheory.HG06.overlap_int :
∀ {n l r : ℕ} {Q : DPTheory.HG06.MatR (l + r) → DPTheory.HG06.MatR (l + r)}
  (M : DPTheory.HG06.PreKernel n (l + r)) [ProbabilityTheory.IsMarkovKernel M],
  Measurable Q →
    (∀ (T : DPTheory.HG06.MatR (l + r)), DPTheory.HG06.IsOrthProjector (Q T) r) →
      ∀ (b : ℝ),
        MeasureTheory.Integrable
          (fun w =>
            ∫ (T : DPTheory.HG06.MatR (l + r)),
              (DPTheory.HG06.designP w * Q T).trace ∂M (DPTheory.HG06.fitData b w))
          (DPTheory.HG06.fitLaw n l r)
```

### `DPTheory.HG06.gapMean_meas` (`theorem`, L11869)

```lean
theorem DPTheory.HG06.gapMean_meas :
∀ {n l r : ℕ} {Q : DPTheory.HG06.MatR (l + r) → DPTheory.HG06.MatR (l + r)}
  (M : DPTheory.HG06.PreKernel n (l + r)) [ProbabilityTheory.IsMarkovKernel M],
  Measurable Q → ∀ (b : ℝ), Measurable (Function.uncurry (DPTheory.HG06.gapMean M Q b))
```

### `DPTheory.HG06.gapMean_zero` (`theorem`, L11879)

```lean
theorem DPTheory.HG06.gapMean_zero :
∀ {n l r : ℕ} {Q : DPTheory.HG06.MatR (l + r) → DPTheory.HG06.MatR (l + r)}
  (M : DPTheory.HG06.PreKernel n (l + r)) [ProbabilityTheory.IsMarkovKernel M],
  Measurable Q →
    (∀ (T : DPTheory.HG06.MatR (l + r)), DPTheory.HG06.IsOrthProjector (Q T) r) →
      ∀ (b : ℝ) (X : DPTheory.HG06.RawRows n (l + r)),
        ∫ (U : ↥(DPTheory.HG06.Rotation (l + r))),
            (b⁻¹ ^ (DPTheory.HG06.highAxes l r).card) ^ n *
                DPTheory.HG06.tilt (DPTheory.HG06.highAxes l r) (DPTheory.HG06.spikeScatter b X) U *
              DPTheory.HG06.gapMean M Q b U X ∂DPTheory.HG06.rotationLaw (l + r) =
          0
```

### `DPTheory.HG06.spiked_score_identity` (`theorem`, L11893)

```lean
theorem DPTheory.HG06.spiked_score_identity :
∀ {n l r : ℕ} {Q : DPTheory.HG06.MatR (l + r) → DPTheory.HG06.MatR (l + r)} {b : ℝ}
  (M : DPTheory.HG06.PreKernel n (l + r)) [ProbabilityTheory.IsMarkovKernel M],
  Measurable Q →
    (∀ (T : DPTheory.HG06.MatR (l + r)), DPTheory.HG06.IsOrthProjector (Q T) r) →
      0 < b →
        0 ≤ DPTheory.HG06.spikeG b →
          ↑(l + r) *
                ∫ (w : ↥(DPTheory.HG06.Rotation (l + r)) × (Fin n → (Fin l → ℝ) × (Fin r → ℝ))),
                  ∫ (T : DPTheory.HG06.MatR (l + r)),
                    (DPTheory.HG06.designP w *
                        Q T).trace ∂M (DPTheory.HG06.fitData b w) ∂DPTheory.HG06.fitLaw n l r -
              ↑r ^ 2 =
            ∑ i,
              ∫ (w : ↥(DPTheory.HG06.Rotation (l + r)) × (Fin n → (Fin l → ℝ) × (Fin r → ℝ))),
                ∫ (T : DPTheory.HG06.MatR (l + r)),
                  DPTheory.HG06.rowScore b i w
                    (Q T) ∂M (DPTheory.HG06.fitData b w) ∂DPTheory.HG06.fitLaw n l r
```

### `DPTheory.HG06.replaced_moments` (`theorem`, L11941)

```lean
theorem DPTheory.HG06.replaced_moments :
∀ {n l r : ℕ} {Q : DPTheory.HG06.MatR (l + r) → DPTheory.HG06.MatR (l + r)} {b : ℝ}
  (M : DPTheory.HG06.PreKernel n (l + r)) [ProbabilityTheory.IsMarkovKernel M],
  Measurable Q →
    (∀ (T : DPTheory.HG06.MatR (l + r)), DPTheory.HG06.IsOrthProjector (Q T) r) →
      0 ≤ DPTheory.HG06.spikeG b →
        ∀ (i : Fin n),
          have D' := fun w =>
            Function.update (DPTheory.HG06.fitData b w.1) i (DPTheory.HG06.decode b w.1.1 w.2 i);
          have Z := fun w =>
            ∫ (T : DPTheory.HG06.MatR (l + r)), DPTheory.HG06.rowScore b i w.1 (Q T) ∂M (D' w);
          have R := fun w =>
            ∫ (T : DPTheory.HG06.MatR (l + r)), |DPTheory.HG06.rowScore b i w.1 (Q T)| ∂M (D' w);
          MeasureTheory.Integrable Z (DPTheory.HG06.pairLaw n l r) ∧
            MeasureTheory.Integrable R (DPTheory.HG06.pairLaw n l r) ∧
              ∫ (w :
                    (↥(DPTheory.HG06.Rotation (l + r)) × (Fin n → (Fin l → ℝ) × (Fin r → ℝ))) ×
                      (Fin n → (Fin l → ℝ) × (Fin r → ℝ))),
                    Z w ∂DPTheory.HG06.pairLaw n l r =
                  0 ∧
                ∫ (w :
                    (↥(DPTheory.HG06.Rotation (l + r)) × (Fin n → (Fin l → ℝ) × (Fin r → ℝ))) ×
                      (Fin n → (Fin l → ℝ) × (Fin r → ℝ))),
                    R w ∂DPTheory.HG06.pairLaw n l r ≤
                  DPTheory.HG06.spikeG b * √↑r
```

### `DPTheory.HG06.spiked_nonprivate_bound` (`theorem`, L12023)

```lean
theorem DPTheory.HG06.spiked_nonprivate_bound :
∀ {n l r : ℕ} {Q : DPTheory.HG06.MatR (l + r) → DPTheory.HG06.MatR (l + r)} {b : ℝ}
  (M : DPTheory.HG06.PreKernel n (l + r)) [ProbabilityTheory.IsMarkovKernel M],
  Measurable Q →
    (∀ (T : DPTheory.HG06.MatR (l + r)), DPTheory.HG06.IsOrthProjector (Q T) r) →
      0 ≤ DPTheory.HG06.spikeG b →
        ∑ i,
            ∫ (w : ↥(DPTheory.HG06.Rotation (l + r)) × (Fin n → (Fin l → ℝ) × (Fin r → ℝ))),
              ∫ (T : DPTheory.HG06.MatR (l + r)),
                DPTheory.HG06.rowScore b i w
                  (Q T) ∂M (DPTheory.HG06.fitData b w) ∂DPTheory.HG06.fitLaw n l r ≤
          DPTheory.HG06.spikeG b * ↑r * √(↑n * ↑(l + r))
```

### `DPTheory.HG06.fixed_score_meas` (`theorem`, L12073)

```lean
theorem DPTheory.HG06.fixed_score_meas :
∀ {n l r : ℕ} {Q : DPTheory.HG06.MatR (l + r) → DPTheory.HG06.MatR (l + r)} (b : ℝ) (i : Fin n),
  Measurable Q →
    ∀ (w : DPTheory.HG06.FitSpace n l r), Measurable fun T => DPTheory.HG06.rowScore b i w (Q T)
```

### `DPTheory.HG06.spikeScale_spec` (`theorem`, L12081)

```lean
theorem DPTheory.HG06.spikeScale_spec :
∀ {C : ℝ},
  1 ≤ C →
    0 < DPTheory.HG06.spikeScale C ∧
      0 ≤ DPTheory.HG06.spikeG (DPTheory.HG06.spikeScale C) ∧
        DPTheory.HG06.spikeG (DPTheory.HG06.spikeScale C) = (16 * C - 1) / √(16 * C)
```

### `DPTheory.HG06.spikedGaussianScore_verified` (`theorem`, L12090)

```lean
theorem DPTheory.HG06.spikedGaussianScore_verified :
∀ {n l r : ℕ} {Q : DPTheory.HG06.MatR (l + r) → DPTheory.HG06.MatR (l + r)}
  (M : DPTheory.HG06.PreKernel n (l + r)) [ProbabilityTheory.IsMarkovKernel M],
  Measurable Q →
    (∀ (T : DPTheory.HG06.MatR (l + r)), DPTheory.HG06.IsOrthProjector (Q T) r) →
      ∀ {C : ℝ},
        1 ≤ C →
          1 ≤ l + r →
            have a := DPTheory.HG06.spikeScale C;
            DPTheory.HG06.SpikedGaussianScoreAssumptions (DPTheory.HG06.pairLaw n l r) r C
              (fun w => DPTheory.HG06.designP w.1) (fun w => DPTheory.HG06.fitData a w.1)
              (fun w => DPTheory.HG06.decode a w.1.1 w.2) (⇑M) Q
              (fun i w => DPTheory.HG06.rowScore a i w.1) fun i w =>
              DPTheory.HG06.rowEnvelope a i w.1
```

### `DPTheory.HG06.preconditioner_approxDP_haar` (`theorem`, L12132)

```lean
theorem DPTheory.HG06.preconditioner_approxDP_haar :
∀ {n l r : ℕ} {Q : DPTheory.HG06.MatR (l + r) → DPTheory.HG06.MatR (l + r)}
  (M : DPTheory.HG06.PreKernel n (l + r)) [ProbabilityTheory.IsMarkovKernel M] {C ε δ : ℝ},
  1 ≤ r →
    r ≤ l →
      1 ≤ C →
        0 < ε →
          ε ≤ 1 →
            0 ≤ δ →
              DPTheory.ProbApproxDP (⇑M) DPTheory.HammingAdj ε δ →
                Measurable Q →
                  (∀ (T : DPTheory.HG06.MatR (l + r)), DPTheory.HG06.IsOrthProjector (Q T) r) →
                    (∀ (T : Matrix (Fin (l + r)) (Fin (l + r)) ℝ)
                        (h : (T⁻¹ * T⁻¹.transpose).PosDef),
                        DPTheory.HG06.IsTopProjector (T⁻¹ * T⁻¹.transpose) h r (Q T)) →
                      3 / 4 ≤
                          ∫ (w :
                            ↥(DPTheory.HG06.Rotation (l + r)) ×
                              (Fin n → (Fin l → ℝ) × (Fin r → ℝ))),
                            ((M (DPTheory.HG06.fitData (DPTheory.HG06.spikeScale C) w))
                                {T |
                                  DPTheory.HG06.PrecondSuccess (DPTheory.HG06.designP w) C
                                    T}).toReal ∂DPTheory.HG06.fitLaw n l r →
                        have d := l + r;
                        have g := (16 * C - 1) / √(16 * C);
                        max (↑d / (25 * g ^ 2)) (↑d * √↑r / (10 * g * (ε + δ * √↑d))) ≤ ↑n
```

### `DPTheory.HG06.decode_covariance_factor` (`theorem`, L12166)

```lean
theorem DPTheory.HG06.decode_covariance_factor :
∀ {n l r : ℕ} (C : ℝ),
  1 ≤ C →
    ∀ (U : ↥(DPTheory.HG06.Rotation (l + r))),
      have S := DPTheory.HG06.highAxes l r;
      have A :=
        (↑U).transpose * Matrix.diagonal (DPTheory.HG06.axisScale S (DPTheory.HG06.spikeScale C));
      (∀ (z : DPTheory.HG06.Blocks n l r) (i : Fin n),
          DPTheory.HG06.decode (DPTheory.HG06.spikeScale C) U z i =
            A.mulVec (DPTheory.HG06.joinBlock (z i))) ∧
        A * A.transpose = DPTheory.HG06.spikedCov (DPTheory.HG06.haarPlane S U) (16 * C)
```

### `DPTheory.HG06.measurable_fiber_max` (`theorem`, L12205)

```lean
theorem DPTheory.HG06.measurable_fiber_max :
∀ {X A Y : Type} [inst : MeasurableSpace X] [inst_1 : TopologicalSpace A]
  [inst_2 : MeasurableSpace A] [BorelSpace A] [inst_4 : TopologicalSpace Y] [CompactSpace Y]
  (R : A → Y → Prop),
  IsClosed {z | R z.1 z.2} →
    ∀ {f : X → A},
      Measurable f →
        (∀ (x : X), ∃ y, R (f x) y) →
          ∀ {g : Y → ℝ},
            Continuous g →
              ∃ b,
                Measurable b ∧
                  (∀ (x : X), ∃ y, R (f x) y ∧ g y = b x) ∧ ∀ (x : X) (y : Y), R (f x) y → g y ≤ b x
```

### `DPTheory.HG06.select_coords` (`theorem`, L12228)

```lean
theorem DPTheory.HG06.select_coords :
∀ {X Y ι : Type} [inst : MeasurableSpace X] [inst_1 : TopologicalSpace Y] [CompactSpace Y]
  (g : ι → Y → ℝ),
  (∀ (i : ι), Continuous (g i)) →
    ∀ (S : Finset ι) {A : Type} [inst_3 : TopologicalSpace A] [inst_4 : MeasurableSpace A]
      [BorelSpace A] [SecondCountableTopology A] (R : A → Y → Prop),
      IsClosed {z | R z.1 z.2} →
        ∀ {f : X → A},
          Measurable f →
            (∀ (x : X), ∃ y, R (f x) y) →
              ∃ y, (∀ (x : X), R (f x) (y x)) ∧ ∀ i ∈ S, Measurable (g i ∘ y)
```

### `DPTheory.HG06.closed_feasibleTop` (`theorem`, L12258)

```lean
theorem DPTheory.HG06.closed_feasibleTop :
∀ (d r : ℕ), IsClosed {z | DPTheory.HG06.feasibleTop z.1 z.2}
```

### `DPTheory.HG06.invGram_measurable` (`theorem`, L12274)

```lean
theorem DPTheory.HG06.invGram_measurable :
∀ (d : ℕ), Measurable fun T => T⁻¹ * T⁻¹.transpose
```

### `DPTheory.HG06.invGram_psd` (`theorem`, L12283)

```lean
theorem DPTheory.HG06.invGram_psd :
∀ {d : ℕ} (T : DPTheory.HG06.MatR d), (T⁻¹ * T⁻¹.transpose).PosSemidef
```

### `DPTheory.HG06.topProjector_domination` (`theorem`, L12287)

```lean
theorem DPTheory.HG06.topProjector_domination :
∀ {d r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d) {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) {t : ℝ},
  t ≤ ⋯.eigenvalues₀ ⟨r - 1, ⋯⟩ →
    ∃ Q, DPTheory.HG06.IsOrthProjector Q r ∧ DPTheory.HG06.psdLe (t • Q) M
```

### `DPTheory.HG06.optimal_feasible_top` (`theorem`, L12339)

```lean
theorem DPTheory.HG06.optimal_feasible_top :
∀ {d r : ℕ} {M : DPTheory.HG06.MatR d} (hM : Matrix.PosDef M),
  1 ≤ r →
    r ≤ d →
      ∀ {y : DPTheory.HG06.Candidate d r},
        DPTheory.HG06.feasibleTop M y →
          (∀ (z : DPTheory.HG06.Candidate d r), DPTheory.HG06.feasibleTop M z → ↑z.1 ≤ ↑y.1) →
            DPTheory.HG06.IsTopProjector M hM r ↑y.2
```

### `DPTheory.HG06.measurable_top_projector` (`theorem`, L12373)

```lean
theorem DPTheory.HG06.measurable_top_projector :
∀ {d r : ℕ},
  1 ≤ r →
    r ≤ d →
      ∃ Q,
        Measurable Q ∧
          (∀ (T : DPTheory.HG06.MatR d), DPTheory.HG06.IsOrthProjector (Q T) r) ∧
            ∀ (T : Matrix (Fin d) (Fin d) ℝ) (h : (T⁻¹ * T⁻¹.transpose).PosDef),
              DPTheory.HG06.IsTopProjector (T⁻¹ * T⁻¹.transpose) h r (Q T)
```

### `DPTheory.HG06.preconditioner_approxDP_spiked` (`theorem`, L12407)

```lean
theorem DPTheory.HG06.preconditioner_approxDP_spiked :
∀ {n l r : ℕ} (M : DPTheory.HG06.PreKernel n (l + r)) [ProbabilityTheory.IsMarkovKernel M]
  {C ε δ : ℝ},
  1 ≤ r →
    r ≤ l →
      1 ≤ C →
        0 < ε →
          ε ≤ 1 →
            0 ≤ δ →
              DPTheory.ProbApproxDP (⇑M) DPTheory.HammingAdj ε δ →
                3 / 4 ≤
                    ∫ (w : ↥(DPTheory.HG06.Rotation (l + r)) × (Fin n → (Fin l → ℝ) × (Fin r → ℝ))),
                      ((M (DPTheory.HG06.fitData (DPTheory.HG06.spikeScale C) w))
                          {T |
                            DPTheory.HG06.PrecondSuccess (DPTheory.HG06.designP w) C
                              T}).toReal ∂DPTheory.HG06.fitLaw n l r →
                  have d := l + r;
                  have g := (16 * C - 1) / √(16 * C);
                  max (↑d / (25 * g ^ 2)) (↑d * √↑r / (10 * g * (ε + δ * √↑d))) ≤ ↑n
```

### `DPTheory.HG06.preconditioner_pureDP_spiked` (`theorem`, L12421)

```lean
theorem DPTheory.HG06.preconditioner_pureDP_spiked :
∀ {n d : ℕ} {C ε : ℝ} (S : Finset (Fin d)),
  1 ≤ S.card →
    2 * S.card ≤ d →
      1 ≤ C →
        ∀ {M : (Fin n → Fin d → ℝ) → MeasureTheory.Measure (DPTheory.HG06.MatR d)},
          DPTheory.ProbPureDP M DPTheory.HammingAdj ε →
            ENNReal.ofReal (3 / 4) ≤
                ∫⁻ (w : ↥(DPTheory.HG06.Rotation d) × (Fin n → Fin d → ℝ)),
                  (M (DPTheory.HG06.spikedData S (16 * C) w))
                    {T |
                      DPTheory.HG06.PrecondSuccess (DPTheory.HG06.haarPlane S w.1) C
                        T} ∂DPTheory.HG06.spikedExperiment n d →
              49 * ↑d * ↑S.card / 1024 + Real.log (3 / 4) ≤ ↑n * ε
```

## 3. Compiled Non-Vacuity Witnesses (4)

### `DPTheory.HG06.large_condition_number_outlier_witness` (`theorem`, L8773)

```lean
theorem DPTheory.HG06.large_condition_number_outlier_witness :
have A := Matrix.diagonal ![1, 1000];
have Sig := A * 1 * A.transpose;
have D := fun i =>
  if ↑i < 8 then (![1, 0], 0) else if ↑i < 16 then (![0, 1], 0) else (![10 ^ 9, 0], 0);
have p_out := ⟨16, DPTheory.HG06.large_condition_number_outlier_witness._proof_2⟩;
have S_clean := Finset.univ.erase p_out;
A.det = 1000 ∧
  Sig 0 0 = 1 ∧
    Sig 1 1 = 10 ^ 6 ∧
      DPTheory.HG06.greatestFeasible D (1 / 4) = S_clean ∧
        DPTheory.HG06.greatestFeasible (DPTheory.HG06.transformDataset A D) (1 / 4) = S_clean ∧
          (∀ (θ θ_star : Fin 2 → ℝ),
              DPTheory.HG06.gNorm Sig (A.transpose⁻¹.mulVec θ - A.transpose⁻¹.mulVec θ_star) =
                DPTheory.HG06.gNorm 1 (θ - θ_star)) ∧
            DPTheory.HG06.thresh (1 / 4) 0 / (1 - DPTheory.HG06.thresh (1 / 4) 0) =
                DPTheory.HG06.thresh (1 / 4) 1 ∧
              DPTheory.HG06.thresh (1 / 4) 1 = 1 / 31
```

### `DPTheory.HG06.end_to_end_mechanism_witness` (`theorem`, L9030)

```lean
theorem DPTheory.HG06.end_to_end_mechanism_witness :
have ℓ := 1 / 1000000;
have k := 40;
have B := 0;
have μ := 1 / 12;
have M := 1;
have ε := 1;
have δ := 1 / 10;
have D_param := 8;
have τ := 6400 * M * √(ℓ * D_param) / (μ * ε);
have bBar := fun D => DPTheory.HG06.exactMinimizer D ℓ k M DPTheory.HG06.logisticLink;
have hBar := fun D => DPTheory.HG06.rayleighH D ℓ k B (bBar D);
have D_clean := fun i => (if ↑i < 10000000 then ![1, 0] else ![0, 1], 0);
(∀ (D : DPTheory.HG06.Dataset (2 * 10000000) 2),
    MeasureTheory.IsProbabilityMeasure
      (DPTheory.HG06.glmMechanism ℓ k M μ ε D_param τ bBar hBar D)) ∧
  DPTheory.ProbApproxDP (DPTheory.HG06.glmMechanism ℓ k M μ ε D_param τ bBar hBar)
      DPTheory.HG06.RowReplaceAdj ε δ ∧
    DPTheory.HG06.safetyScore D_clean ℓ k M μ hBar = 20 ∧
      1 / 2 < DPTheory.HG06.gatePassProb ε D_param (DPTheory.HG06.safetyScore D_clean ℓ k M μ hBar)
```

### `DPTheory.HG06.preconditioner_reduction_witness` (`theorem`, L9057)

```lean
theorem DPTheory.HG06.preconditioner_reduction_witness :
have P := Matrix.diagonal ![1, 0];
have T := !![1 / 5, 1 / 5; 0, 1];
T.transpose ≠ T ∧
  ∃ (hM : (T⁻¹ * T⁻¹.transpose).PosDef),
    DPTheory.HG06.IsOrthProjector (DPTheory.HG06.topProjector (T⁻¹ * T⁻¹.transpose) hM 1) 1 ∧
      15 / 16 ≤ (P * DPTheory.HG06.topProjector (T⁻¹ * T⁻¹.transpose) hM 1).trace
```

### `DPTheory.HG06.logisticIID_witness` (`theorem`, L9443)

```lean
theorem DPTheory.HG06.logisticIID_witness :
∀ (t : ℝ),
  |t| ≤ 1 →
    have μ := Real.exp (-(1 + 1)) / 4;
    have n := DPTheory.HG06.requiredSampleSize 1 1 1 μ 1 1 (1 / 4) 1 (1 / 1000) (1 / 4);
    have W :=
      DPTheory.HG06.wrappedGLMMechanism 1 μ 1 1 1 1 (1 / 1000) (1 / 4) DPTheory.HG06.logisticLink;
    have law :=
      (DPTheory.HG06.binaryIID n (DPTheory.HG06.logisticAgreement t)).bind
        (W ∘ DPTheory.HG06.binaryData);
    DPTheory.ProbApproxDP W DPTheory.HG06.RowReplaceAdj 1 (1 / 1000 / 4) ∧
      MeasureTheory.IsProbabilityMeasure law ∧
        law (DPTheory.HG06.scalarFailure t (1 / 4)) ≤ ENNReal.ofReal (1 / 4) ∧
          1 - ENNReal.ofReal (1 / 4) ≤ law (DPTheory.HG06.scalarFailure t (1 / 4))ᶜ
```

## 4. Negative-Control / Anti-Gaming Theorems (2)

### `DPTheory.HG06.zero_measure_not_probApproxDP` (`theorem`, L8478)

```lean
theorem DPTheory.HG06.zero_measure_not_probApproxDP :
∀ {n d : ℕ} (ε δ : ℝ), ¬DPTheory.ProbApproxDP (fun x => 0) DPTheory.HG06.RowReplaceAdj ε δ
```

### `DPTheory.HG06.unnoised_mle_not_probApproxDP` (`theorem`, L8490)

```lean
theorem DPTheory.HG06.unnoised_mle_not_probApproxDP :
∀ (ε δ : ℝ),
  δ < 1 →
    ¬DPTheory.ProbApproxDP
        (fun D => MeasureTheory.Measure.dirac (DPTheory.HG06.exactMinimizer D (1 / 4) 1 2 id))
        DPTheory.HG06.RowReplaceAdj ε δ
```

## 5. Index of Remaining Public Declarations (1)

| Line | Kind | Declaration |
|---:|---|---|
| L8072 | `def` | `DPTheory.HG06.instMeasurableSpaceMatrixReal` |
