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
| Headline Transitive Local Defs Included | 102 / 102 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 4 |
| Negative-Control / Anti-Gaming Theorems | 2 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (114)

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

### `DPTheory.HG06.pdInvSqrt` (`def`, L535)

```lean
def DPTheory.HG06.pdInvSqrt :
{d : ℕ} → (G : Matrix (Fin d) (Fin d) ℝ) → G.PosDef → Matrix (Fin d) (Fin d) ℝ
:=
fun {d} G hG =>
  have U := ↑⋯.eigenvectorUnitary;
  (U * Matrix.diagonal fun i => (√(⋯.eigenvalues i))⁻¹) * U.transpose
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

### `DPTheory.HG06.blockLaw` (`def`, L10468)

```lean
def DPTheory.HG06.blockLaw :
(l r : ℕ) → MeasureTheory.Measure ((Fin l → ℝ) × (Fin r → ℝ))
:=
fun l r => (DPTheory.HG06.stdGaussian l).prod (DPTheory.HG06.stdGaussian r)
```

### `DPTheory.HG06.blockDataset` (`def`, L10559)

```lean
def DPTheory.HG06.blockDataset :
(n l r : ℕ) → MeasureTheory.Measure (Fin n → (Fin l → ℝ) × (Fin r → ℝ))
:=
fun n l r => MeasureTheory.Measure.pi fun x => DPTheory.HG06.blockLaw l r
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

### `DPTheory.HG06.FitSpace` (`abbrev`, L11735)

```lean
abbrev DPTheory.HG06.FitSpace :
ℕ → ℕ → ℕ → Type
:=
fun n l r => ↥(DPTheory.HG06.Rotation (l + r)) × DPTheory.HG06.Blocks n l r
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

### `DPTheory.HG06.designP` (`def`, L11782)

```lean
def DPTheory.HG06.designP :
{n l r : ℕ} → DPTheory.HG06.FitSpace n l r → Matrix (Fin (l + r)) (Fin (l + r)) ℝ
:=
fun {n l r} w => DPTheory.HG06.haarPlane (DPTheory.HG06.highAxes l r) w.1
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

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (20)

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

## 5. Index of Remaining Public Declarations (373)

| Line | Kind | Declaration |
|---:|---|---|
| L221 | `theorem` | `DPTheory.HG06.rowReplaceAdj_refl` |
| L224 | `theorem` | `DPTheory.HG06.rowReplaceAdj_symm` |
| L230 | `theorem` | `DPTheory.HG06.rowReplaceAdj_iff_hammingAdj` |
| L288 | `theorem` | `DPTheory.HG06.sqNorm_nonneg` |
| L292 | `theorem` | `DPTheory.HG06.sqNorm_eq_sum_sq` |
| L296 | `theorem` | `DPTheory.HG06.sqNorm_eq_zero_iff` |
| L307 | `theorem` | `DPTheory.HG06.eucNorm_nonneg` |
| L310 | `theorem` | `DPTheory.HG06.eucNorm_sq` |
| L313 | `theorem` | `DPTheory.HG06.eucNorm_zero` |
| L316 | `theorem` | `DPTheory.HG06.eucNorm_smul` |
| L322 | `theorem` | `DPTheory.HG06.dotProduct_abs_le_eucNorm` |
| L334 | `theorem` | `DPTheory.HG06.eucNorm_add_le` |
| L354 | `theorem` | `DPTheory.HG06.eucNorm_sum_le` |
| L363 | `theorem` | `DPTheory.HG06.outerProd_apply` |
| L366 | `theorem` | `DPTheory.HG06.outerProd_isHermitian` |
| L370 | `theorem` | `DPTheory.HG06.outerProd_posSemidef` |
| L373 | `theorem` | `DPTheory.HG06.outerProd_mulVec` |
| L380 | `theorem` | `DPTheory.HG06.quadForm_outerProd` |
| L385 | `theorem` | `DPTheory.HG06.trace_outerProd` |
| L389 | `theorem` | `DPTheory.HG06.quadForm_add` |
| L393 | `theorem` | `DPTheory.HG06.quadForm_sub` |
| L397 | `theorem` | `DPTheory.HG06.quadForm_smul` |
| L401 | `theorem` | `DPTheory.HG06.quadForm_zero` |
| L405 | `theorem` | `DPTheory.HG06.quadForm_one` |
| L409 | `theorem` | `DPTheory.HG06.quadForm_sum` |
| L418 | `theorem` | `DPTheory.HG06.quadForm_conj` |
| L427 | `theorem` | `DPTheory.HG06.quadForm_mul_outerProd_mul` |
| L440 | `theorem` | `DPTheory.HG06.isHermitian_iff_transpose` |
| L444 | `theorem` | `DPTheory.HG06.isHermitian_smul` |
| L449 | `theorem` | `DPTheory.HG06.isHermitian_sum` |
| L454 | `theorem` | `DPTheory.HG06.posSemidef_iff_quadForm` |
| L459 | `theorem` | `DPTheory.HG06.posDef_iff_quadForm` |
| L464 | `theorem` | `DPTheory.HG06.psdLe_iff_quadForm` |
| L479 | `theorem` | `DPTheory.HG06.psdLe_refl` |
| L484 | `theorem` | `DPTheory.HG06.psdLe_trans` |
| L491 | `theorem` | `DPTheory.HG06.psdLe_add` |
| L498 | `theorem` | `DPTheory.HG06.psdLe_smul` |
| L504 | `theorem` | `DPTheory.HG06.psdLe_conj` |
| L512 | `theorem` | `DPTheory.HG06.psdLe_posDef` |
| L520 | `theorem` | `DPTheory.HG06.posDef_smul` |
| L529 | `def` | `DPTheory.HG06.pdSqrt` |
| L541 | `theorem` | `DPTheory.HG06.eigenvectorUnitary_mul_transpose` |
| L547 | `theorem` | `DPTheory.HG06.transpose_mul_eigenvectorUnitary` |
| L553 | `theorem` | `DPTheory.HG06.spectral_eq_U_diag_Ut` |
| L561 | `theorem` | `DPTheory.HG06.pdSqrt_transpose` |
| L566 | `theorem` | `DPTheory.HG06.pdSqrt_isHermitian` |
| L570 | `theorem` | `DPTheory.HG06.pdInvSqrt_transpose` |
| L575 | `theorem` | `DPTheory.HG06.pdInvSqrt_isHermitian` |
| L579 | `theorem` | `DPTheory.HG06.pdSqrt_mul_self` |
| L597 | `theorem` | `DPTheory.HG06.pdSqrt_mul_pdInvSqrt` |
| L620 | `theorem` | `DPTheory.HG06.pdInvSqrt_mul_pdSqrt` |
| L626 | `theorem` | `DPTheory.HG06.pdInvSqrt_mul_self` |
| L639 | `theorem` | `DPTheory.HG06.pdInvSqrt_mul_G_mul_pdInvSqrt` |
| L647 | `theorem` | `DPTheory.HG06.pdSqrt_isUnit` |
| L651 | `theorem` | `DPTheory.HG06.pdInvSqrt_isUnit` |
| L655 | `theorem` | `DPTheory.HG06.pdInvSqrt_posDef` |
| L688 | `theorem` | `DPTheory.HG06.quadForm_pdSqrt_eq_sqNorm` |
| L695 | `theorem` | `DPTheory.HG06.quadForm_inv_eq_sqNorm_pdInvSqrt` |
| L702 | `theorem` | `DPTheory.HG06.gNorm_eq_eucNorm_pdSqrt` |
| L707 | `theorem` | `DPTheory.HG06.gNorm_inv_eq_eucNorm_pdInvSqrt` |
| L712 | `theorem` | `DPTheory.HG06.gNorm_nonneg` |
| L715 | `theorem` | `DPTheory.HG06.gNorm_sq` |
| L719 | `theorem` | `DPTheory.HG06.gNorm_add_le` |
| L725 | `theorem` | `DPTheory.HG06.gNorm_smul` |
| L729 | `theorem` | `DPTheory.HG06.gNorm_sub_comm` |
| L735 | `theorem` | `DPTheory.HG06.gNorm_inv_add_le` |
| L739 | `theorem` | `DPTheory.HG06.gNorm_inv_sum_le` |
| L752 | `theorem` | `DPTheory.HG06.abs_dotProduct_le_gNorm_inv_mul_gNorm` |
| L769 | `theorem` | `DPTheory.HG06.quadForm_eigenvector_col` |
| L794 | `theorem` | `DPTheory.HG06.psdLe_inv_of_psdLe` |
| L882 | `theorem` | `DPTheory.HG06.outerProd_psdLe_of_leverage` |
| L899 | `theorem` | `DPTheory.HG06.quadForm_inv_le_of_smul_psdLe` |
| L916 | `def` | `DPTheory.HG06.nuclearNorm` |
| L920 | `theorem` | `DPTheory.HG06.nuclearNorm_nonneg` |
| L924 | `theorem` | `DPTheory.HG06.nuclearNorm_weighted_outerProd_sum_le` |
| L965 | `theorem` | `DPTheory.HG06.abs_eigenvalue_le_nuclearNorm` |
| L969 | `theorem` | `DPTheory.HG06.abs_quadForm_le_nuclearNorm` |
| L997 | `theorem` | `DPTheory.HG06.nuclearNorm_congr` |
| L1002 | `theorem` | `DPTheory.HG06.abs_log_one_add_le` |
| L1033 | `theorem` | `DPTheory.HG06.gramSet_isHermitian` |
| L1037 | `theorem` | `DPTheory.HG06.gramSet_posSemidef` |
| L1045 | `theorem` | `DPTheory.HG06.gramSet_mono` |
| L1054 | `theorem` | `DPTheory.HG06.gramSet_congr` |
| L1059 | `theorem` | `DPTheory.HG06.gramSet_insert_of_not_mem` |
| L1064 | `theorem` | `DPTheory.HG06.gramSet_erase_add` |
| L1077 | `theorem` | `DPTheory.HG06.leverage_anti_subset` |
| L1087 | `theorem` | `DPTheory.HG06.isFeasible_union` |
| L1096 | `theorem` | `DPTheory.HG06.isFeasible_mono_thresh` |
| L1105 | `theorem` | `DPTheory.HG06.subset_greatestFeasible` |
| L1112 | `theorem` | `DPTheory.HG06.greatestFeasible_isFeasible` |
| L1137 | `theorem` | `DPTheory.HG06.greatestFeasible_eq_empty_of_not_exists` |
| L1146 | `theorem` | `DPTheory.HG06.greatestFeasible_isFeasible_of_nonempty` |
| L1153 | `theorem` | `DPTheory.HG06.greatestFeasible_mono` |
| L1168 | `def` | `DPTheory.HG06.peelLoopFuel` |
| L1180 | `def` | `DPTheory.HG06.peelLoop` |
| L1185 | `theorem` | `DPTheory.HG06.peelLoopFuel_eq_greatestFeasible` |
| L1232 | `theorem` | `DPTheory.HG06.peelLoop_eq_greatestFeasible` |
| L1245 | `theorem` | `DPTheory.HG06.thresh_pos` |
| L1248 | `theorem` | `DPTheory.HG06.thresh_lt_one` |
| L1252 | `theorem` | `DPTheory.HG06.thresh_mono` |
| L1258 | `theorem` | `DPTheory.HG06.thresh_shift_identity` |
| L1269 | `theorem` | `DPTheory.HG06.thresh_le_quarter_ell` |
| L1282 | `theorem` | `DPTheory.HG06.denom_gt_one_of_kl` |
| L1291 | `theorem` | `DPTheory.HG06.greatestFeasible_neighbor_subset` |
| L1352 | `theorem` | `DPTheory.HG06.filterScore_le_k` |
| L1356 | `theorem` | `DPTheory.HG06.filterScore_le_of_le` |
| L1362 | `theorem` | `DPTheory.HG06.filterScore_neighbor_le_add_two` |
| L1394 | `theorem` | `DPTheory.HG06.filterScore_neighbor_diff_le_two` |
| L1409 | `theorem` | `DPTheory.HG06.s1Score_nonneg` |
| L1414 | `theorem` | `DPTheory.HG06.abs_s1Score_sub_le_one` |
| L1437 | `theorem` | `DPTheory.HG06.avgWeight_nonneg` |
| L1443 | `theorem` | `DPTheory.HG06.avgWeight_le_one` |
| L1461 | `theorem` | `DPTheory.HG06.weightedGram_isHermitian` |
| L1465 | `theorem` | `DPTheory.HG06.weightedGram_posSemidef` |
| L1475 | `theorem` | `DPTheory.HG06.greatestFeasible_k_feasible_of_score_lt` |
| L1501 | `theorem` | `DPTheory.HG06.avgWeight_eq_one_of_mem_Sk` |
| L1523 | `theorem` | `DPTheory.HG06.mem_S2k_of_avgWeight_pos` |
| L1552 | `theorem` | `DPTheory.HG06.weightedGram_posDef_and_leverage_le_half` |
| L1632 | `theorem` | `DPTheory.HG06.avgWeight_neighbor_l1_bounds` |
| L1740 | `theorem` | `DPTheory.HG06.weightedGram_neighbor_psd_and_cross_leverage` |
| L1862 | `theorem` | `DPTheory.HG06.weightedGram_nuclearNorm_le` |
| L2008 | `theorem` | `DPTheory.HG06.softMask_nonneg` |
| L2011 | `theorem` | `DPTheory.HG06.softMask_le_one` |
| L2014 | `theorem` | `DPTheory.HG06.softMask_eq_one_of_abs_le` |
| L2019 | `theorem` | `DPTheory.HG06.abs_lt_of_softMask_pos` |
| L2026 | `theorem` | `DPTheory.HG06.softMask_lipschitz` |
| L2053 | `theorem` | `DPTheory.HG06.maskedGram_isHermitian` |
| L2057 | `theorem` | `DPTheory.HG06.maskedGram_posSemidef` |
| L2067 | `theorem` | `DPTheory.HG06.maskedGram_psdLe_weightedGram` |
| L2088 | `theorem` | `DPTheory.HG06.rayleighSet_nonempty` |
| L2099 | `theorem` | `DPTheory.HG06.rayleighSet_bddBelow` |
| L2108 | `theorem` | `DPTheory.HG06.rayleighH_nonneg` |
| L2118 | `theorem` | `DPTheory.HG06.rayleighH_le_one` |
| L2130 | `theorem` | `DPTheory.HG06.rayleighH_mul_quadForm_le` |
| L2143 | `theorem` | `DPTheory.HG06.le_rayleighH_of_forall` |
| L2153 | `theorem` | `DPTheory.HG06.maskedGram_neighbor_diff_psdLe` |
| L2272 | `theorem` | `DPTheory.HG06.rayleighH_neighbor_diff_le` |
| L2369 | `theorem` | `DPTheory.HG06.rayleighH_lipschitz` |
| L2456 | `theorem` | `DPTheory.HG06.abs_clip_le` |
| L2463 | `theorem` | `DPTheory.HG06.clip_eq_of_abs_le` |
| L2468 | `theorem` | `DPTheory.HG06.clip_mono` |
| L2473 | `theorem` | `DPTheory.HG06.clip_lip` |
| L2485 | `theorem` | `DPTheory.HG06.clip_link_secant_nonneg` |
| L2492 | `theorem` | `DPTheory.HG06.clip_link_secant_le_sq` |
| L2503 | `theorem` | `DPTheory.HG06.clip_link_secant_ge_mu` |
| L2522 | `theorem` | `DPTheory.HG06.gradF_eq_sum` |
| L2771 | `theorem` | `DPTheory.HG06.exists_unique_gradF_eq_zero` |
| L2861 | `theorem` | `DPTheory.HG06.gradF_exactMinimizer_eq_zero` |
| L2877 | `theorem` | `DPTheory.HG06.gradF_strong_monotone_ridge` |
| L2924 | `theorem` | `DPTheory.HG06.rayleighH_ge_one_eighth` |
| L2931 | `theorem` | `DPTheory.HG06.self_bounding_gNorm_sq` |
| L2973 | `theorem` | `DPTheory.HG06.gNorm_le_of_self_bounding` |
| L2985 | `theorem` | `DPTheory.HG06.neighbor_gradF_at_b_le` |
| L3138 | `theorem` | `DPTheory.HG06.neighbor_local_strong_monotone` |
| L3249 | `theorem` | `DPTheory.HG06.neighbor_minimizer_trapping` |
| L3356 | `theorem` | `DPTheory.HG06.neighbor_approx_and_certificate_sensitivity` |
| L3476 | `theorem` | `DPTheory.HG06.safetyScore_nonneg` |
| L3484 | `theorem` | `DPTheory.HG06.abs_safetyScore_sub_le_one` |
| L3630 | `theorem` | `DPTheory.HG06.instIsProbabilityMeasureStdGaussian` |
| L3634 | `theorem` | `DPTheory.HG06.pi_gaussianReal_eq_withDensity` |
| L3686 | `theorem` | `DPTheory.HG06.stdGaussian_eq_withDensity` |
| L3702 | `theorem` | `DPTheory.HG06.stdGaussian_map_orthogonal` |
| L3751 | `theorem` | `DPTheory.HG06.lintegral_exp_quarter_sq_gaussianReal` |
| L3782 | `theorem` | `DPTheory.HG06.lintegral_exp_mul_gaussianReal` |
| L3807 | `theorem` | `DPTheory.HG06.lintegral_exp_linear_stdGaussian` |
| L3833 | `theorem` | `DPTheory.HG06.lintegral_exp_quarter_sqNorm_stdGaussian` |
| L3864 | `theorem` | `DPTheory.HG06.stdGaussian_convex_sq_tail` |
| L3941 | `theorem` | `DPTheory.HG06.stdGaussian_linear_tail` |
| L4007 | `theorem` | `DPTheory.HG06.measurable_gaussianRelease_map` |
| L4012 | `theorem` | `DPTheory.HG06.instIsProbabilityMeasureGaussianRelease` |
| L4018 | `theorem` | `DPTheory.HG06.gaussianRelease_epsDeltaClose` |
| L4475 | `theorem` | `DPTheory.HG06.laplaceTailProb_bounds` |
| L4487 | `theorem` | `DPTheory.HG06.laplaceTailProb_pureDP` |
| L4562 | `theorem` | `DPTheory.HG06.gatePassProb_bounds` |
| L4570 | `theorem` | `DPTheory.HG06.gatePassProb_le_of_le_one` |
| L4612 | `theorem` | `DPTheory.HG06.glmMechanism_isProbabilityMeasure` |
| L4916 | `theorem` | `DPTheory.HG06.solverIter_dist_le` |
| L4948 | `theorem` | `DPTheory.HG06.gNorm_inv_weighted_sum_le` |
| L5012 | `theorem` | `DPTheory.HG06.gNorm_exactMinimizer_le_worst_case` |
| L5068 | `theorem` | `DPTheory.HG06.solverIter_le_inv_n_sq` |
| L5122 | `theorem` | `DPTheory.HG06.gramSet_transformDataset` |
| L5129 | `theorem` | `DPTheory.HG06.posDef_conj_of_det_ne_zero` |
| L5172 | `theorem` | `DPTheory.HG06.leverage_transformDataset` |
| L5195 | `theorem` | `DPTheory.HG06.affine_equivariance` |
| L5302 | `theorem` | `DPTheory.HG06.exactMinimizer_affine_equivariant` |
| L5348 | `theorem` | `DPTheory.HG06.predictionNorm_affine_invariant` |
| L5363 | `theorem` | `DPTheory.HG06.gradF_transformDataset` |
| L5396 | `theorem` | `DPTheory.HG06.solverStep_affine_equivariant` |
| L5425 | `theorem` | `DPTheory.HG06.solverIter_affine_equivariant` |
| L5437 | `theorem` | `DPTheory.HG06.gaussianRelease_map_affine` |
| L5486 | `theorem` | `DPTheory.HG06.glmMechanism_affine_equivariant` |
| L5570 | `theorem` | `DPTheory.HG06.stdGaussian_eucNorm_tail` |
| L6127 | `theorem` | `DPTheory.HG06.headline_sample_rate` |
| L6428 | `theorem` | `DPTheory.HG06.publicChecks_derive_side_conditions` |
| L6591 | `theorem` | `DPTheory.HG06.wrappedGLMMechanism_affine_equivariant` |
| L7218 | `theorem` | `DPTheory.HG06.spikedCov_isHermitian` |
| L7222 | `theorem` | `DPTheory.HG06.orthProjector_eigenvalues_zero_or_one` |
| L7260 | `theorem` | `DPTheory.HG06.orthProjector_card_ones` |
| L7276 | `theorem` | `DPTheory.HG06.spikedCov_posDef` |
| L7293 | `theorem` | `DPTheory.HG06.compl_mul_spikedCov_mul_compl` |
| L7305 | `theorem` | `DPTheory.HG06.preconditioner_sandwich_iff` |
| L7739 | `theorem` | `DPTheory.HG06.preconditioner_to_projector_overlap` |
| L7880 | `theorem` | `DPTheory.HG06.precondSuccess_implies_overlap` |
| L7915 | `theorem` | `DPTheory.HG06.trace_mul_orthProjector_nonneg` |
| L7931 | `theorem` | `DPTheory.HG06.trace_mul_orthProjector_le` |
| L8072 | `def` | `DPTheory.HG06.instMeasurableSpaceMatrixReal` |
| L8076 | `theorem` | `DPTheory.HG06.instBorelSpaceMatrixReal` |
| L8604 | `theorem` | `DPTheory.HG06.logistic_link_satisfies_LinkSpec` |
| L9139 | `theorem` | `DPTheory.HG06.instIsProbabilityMeasureBoolSignLaw` |
| L9141 | `theorem` | `DPTheory.HG06.instIsProbabilityMeasureProdBoolBinaryLaw` |
| L9148 | `theorem` | `DPTheory.HG06.instIsProbabilityMeasureForallFinProdBoolBinaryIID` |
| L9152 | `theorem` | `DPTheory.HG06.binaryData_measurable` |
| L9155 | `theorem` | `DPTheory.HG06.binary_design_isotropic` |
| L9163 | `theorem` | `DPTheory.HG06.binary_response_mean` |
| L9170 | `def` | `DPTheory.HG06.binaryScore` |
| L9173 | `theorem` | `DPTheory.HG06.binaryScore_mean` |
| L9181 | `theorem` | `DPTheory.HG06.binaryScore_tail` |
| L9243 | `theorem` | `DPTheory.HG06.scalarNorm` |
| L9246 | `theorem` | `DPTheory.HG06.binaryGram` |
| L9254 | `theorem` | `DPTheory.HG06.scalarOrder` |
| L9260 | `theorem` | `DPTheory.HG06.binaryGood` |
| L9340 | `def` | `DPTheory.HG06.binaryGoodSet` |
| L9344 | `theorem` | `DPTheory.HG06.binaryIID_bad_design` |
| L9356 | `theorem` | `DPTheory.HG06.bind_failure_bound` |
| L9395 | `theorem` | `DPTheory.HG06.scalarFailure_measurable` |
| L9429 | `theorem` | `DPTheory.HG06.logisticLink_odd` |
| L9458 | `theorem` | `DPTheory.HG06.logisticIID_no_constant` |
| L9477 | `theorem` | `DPTheory.HG06.requiredSampleSize_interpolate` |
| L9523 | `theorem` | `DPTheory.HG06.binaryIID_above_threshold` |
| L9571 | `theorem` | `DPTheory.HG06.lintegral_exp_neg_sq_gaussianReal` |
| L9595 | `theorem` | `DPTheory.HG06.gaussianProjector_moment` |
| L9674 | `theorem` | `DPTheory.HG06.gaussianLine_projector` |
| L9694 | `theorem` | `DPTheory.HG06.gaussianLine_measurable` |
| L9707 | `theorem` | `DPTheory.HG06.gaussianLine_trace` |
| L9721 | `theorem` | `DPTheory.HG06.gaussianLine_overlap_tail` |
| L9760 | `theorem` | `DPTheory.HG06.lineSamples_covariance_factor` |
| L9809 | `theorem` | `DPTheory.HG06.eucNorm_neg` |
| L9813 | `theorem` | `DPTheory.HG06.packing_quarter_separated_le` |
| L9910 | `theorem` | `DPTheory.HG06.exists_quarter_net` |
| L9972 | `theorem` | `DPTheory.HG06.instIsProbabilityMeasureForallFinIidRows` |
| L9974 | `theorem` | `DPTheory.HG06.iidDataset_measurable` |
| L9977 | `theorem` | `DPTheory.HG06.iid_bernstein_side` |
| L10017 | `theorem` | `DPTheory.HG06.iid_bernstein_net` |
| L10059 | `theorem` | `DPTheory.HG06.eucNorm_of_net` |
| L10079 | `theorem` | `DPTheory.HG06.matrix_bound_of_net` |
| L10096 | `def` | `DPTheory.HG06.sampleScore` |
| L10103 | `theorem` | `DPTheory.HG06.goodDesign_of_bounded` |
| L10224 | `theorem` | `DPTheory.HG06.boundedIID_bad_design` |
| L10337 | `theorem` | `DPTheory.HG06.glmFailure_measurable` |
| L10390 | `theorem` | `DPTheory.HG06.gaussianReal_stein` |
| L10426 | `theorem` | `DPTheory.HG06.gaussianReal_second` |
| L10437 | `theorem` | `DPTheory.HG06.iid_coord_moments` |
| L10466 | `abbrev` | `DPTheory.HG06.BlockIndex` |
| L10470 | `theorem` | `DPTheory.HG06.instIsProbabilityMeasureProdForallFinRealBlockLaw` |
| L10472 | `def` | `DPTheory.HG06.blockEntry` |
| L10474 | `theorem` | `DPTheory.HG06.blockEntry_moments` |
| L10498 | `theorem` | `DPTheory.HG06.sum_square_orthogonal` |
| L10521 | `theorem` | `DPTheory.HG06.abs_integral_bound_of_square` |
| L10534 | `def` | `DPTheory.HG06.blockScore` |
| L10537 | `theorem` | `DPTheory.HG06.gaussian_replacement_moments` |
| L10562 | `theorem` | `DPTheory.HG06.instIsProbabilityMeasureForallFinProdForallRealBlockDataset` |
| L10564 | `theorem` | `DPTheory.HG06.gaussian_block_energy` |
| L10588 | `theorem` | `DPTheory.HG06.integral_abs_of_sq_le` |
| L10601 | `theorem` | `DPTheory.HG06.gaussian_block_envelope` |
| L10627 | `theorem` | `DPTheory.HG06.gaussian_nonprivate_sum` |
| L10654 | `theorem` | `DPTheory.HG06.gaussian_independent_replacement` |
| L10685 | `def` | `DPTheory.HG06.projectorBlock` |
| L10691 | `theorem` | `DPTheory.HG06.sum_split_block` |
| L10696 | `theorem` | `DPTheory.HG06.projectorBlock_frobenius` |
| L10709 | `theorem` | `DPTheory.HG06.projectorBlock_envelope` |
| L10762 | `theorem` | `DPTheory.HG06.instIsProbabilityMeasureSubtypeMatrixFinRealMemSubmonoidRotationRotationLaw` |
| L10765 | `theorem` | `DPTheory.HG06.instIsMulLeftInvariantSubtypeMatrixFinRealMemSubmonoidRotationRotationLaw` |
| L10769 | `def` | `DPTheory.HG06.permRot` |
| L10773 | `theorem` | `DPTheory.HG06.rot_transpose` |
| L10778 | `def` | `DPTheory.HG06.rotDiag` |
| L10781 | `theorem` | `DPTheory.HG06.rotDiag_perm` |
| L10795 | `def` | `DPTheory.HG06.hitSpace` |
| L10798 | `theorem` | `DPTheory.HG06.rotDiag_cont` |
| L10803 | `theorem` | `DPTheory.HG06.hitSpace_meas` |
| L10807 | `theorem` | `DPTheory.HG06.hitSpace_perm` |
| L10812 | `theorem` | `DPTheory.HG06.hitSpace_eq_prob` |
| L10822 | `theorem` | `DPTheory.HG06.hitSpace_eq_integral` |
| L10846 | `theorem` | `DPTheory.HG06.hitSpace_tangent` |
| L10896 | `theorem` | `DPTheory.HG06.gaussianSample_spectral` |
| L10937 | `theorem` | `DPTheory.HG06.rotDiag_test` |
| L10944 | `theorem` | `DPTheory.HG06.hitSpace_le_mgf` |
| L10960 | `theorem` | `DPTheory.HG06.sampleTest_integral` |
| L10994 | `theorem` | `DPTheory.HG06.haar_hitSpace_bound` |
| L11033 | `theorem` | `DPTheory.HG06.haarPlane_measurable` |
| L11038 | `theorem` | `DPTheory.HG06.haarPlane_trace` |
| L11045 | `theorem` | `DPTheory.HG06.haarPlane_projector` |
| L11065 | `theorem` | `DPTheory.HG06.haarPlane_overlap_tail` |
| L11075 | `theorem` | `DPTheory.HG06.spikeFactor_covariance` |
| L11088 | `theorem` | `DPTheory.HG06.instIsProbabilityMeasureProdSubtypeMatrixFinRealMemSubmonoidRotationForallForallSpikedExperiment` |
| L11096 | `theorem` | `DPTheory.HG06.spikedData_measurable` |
| L11136 | `def` | `DPTheory.HG06.givens` |
| L11142 | `theorem` | `DPTheory.HG06.givens_mul` |
| L11155 | `def` | `DPTheory.HG06.planeRot` |
| L11165 | `def` | `DPTheory.HG06.rotEntry` |
| L11168 | `theorem` | `DPTheory.HG06.rotEntry_symm` |
| L11175 | `theorem` | `DPTheory.HG06.rotEntry_shift` |
| L11183 | `theorem` | `DPTheory.HG06.mul_givens` |
| L11193 | `def` | `DPTheory.HG06.tilt` |
| L11196 | `theorem` | `DPTheory.HG06.rotated_tilt` |
| L11221 | `theorem` | `DPTheory.HG06.rotated_entry` |
| L11233 | `theorem` | `DPTheory.HG06.compact_haar_derivative` |
| L11253 | `theorem` | `DPTheory.HG06.tilt_cont` |
| L11259 | `theorem` | `DPTheory.HG06.haar_cross_derivative` |
| L11308 | `theorem` | `DPTheory.HG06.haar_rotation_stein` |
| L11361 | `theorem` | `DPTheory.HG06.pi_density` |
| L11399 | `theorem` | `DPTheory.HG06.scalar_scale_density` |
| L11418 | `theorem` | `DPTheory.HG06.map_tilt` |
| L11434 | `def` | `DPTheory.HG06.spikeDensity` |
| L11438 | `theorem` | `DPTheory.HG06.spikeDraw_map` |
| L11472 | `def` | `DPTheory.HG06.spikeScatter` |
| L11475 | `theorem` | `DPTheory.HG06.spikeScatter_entry` |
| L11483 | `theorem` | `DPTheory.HG06.spikeDensity_dataset` |
| L11495 | `theorem` | `DPTheory.HG06.instIsProbabilityMeasureForallFinForallRealNormalRows` |
| L11497 | `theorem` | `DPTheory.HG06.spikeRows_map` |
| L11509 | `theorem` | `DPTheory.HG06.joint_tilt_map` |
| L11531 | `theorem` | `DPTheory.HG06.integral_tilt_zero` |
| L11561 | `def` | `DPTheory.HG06.lowAxes` |
| L11564 | `theorem` | `DPTheory.HG06.highAxes_card` |
| L11566 | `theorem` | `DPTheory.HG06.highAxes_compl` |
| L11574 | `theorem` | `DPTheory.HG06.joinBlock_preserving` |
| L11592 | `theorem` | `DPTheory.HG06.decode_cont` |
| L11608 | `theorem` | `DPTheory.HG06.decode_map` |
| L11619 | `theorem` | `DPTheory.HG06.matrixSecondCountable` |
| L11626 | `theorem` | `DPTheory.HG06.projector_mem_box` |
| L11640 | `theorem` | `DPTheory.HG06.projector_integrable` |
| L11653 | `def` | `DPTheory.HG06.scoreGap` |
| L11657 | `theorem` | `DPTheory.HG06.averaged_stein` |
| L11682 | `def` | `DPTheory.HG06.blockQ` |
| L11685 | `theorem` | `DPTheory.HG06.rot_projector` |
| L11695 | `def` | `DPTheory.HG06.spikeG` |
| L11697 | `theorem` | `DPTheory.HG06.scatter_cross` |
| L11714 | `theorem` | `DPTheory.HG06.scoreGap_decode` |
| L11736 | `abbrev` | `DPTheory.HG06.PairSpace` |
| L11739 | `theorem` | `DPTheory.HG06.instIsProbabilityMeasureProdSubtypeMatrixFinHAddNatRealMemSubmonoidRotationForallForallFitLaw` |
| L11740 | `theorem` | `DPTheory.HG06.instIsProbabilityMeasureProdSubtypeMatrixFinHAddNatRealMemSubmonoidRotationForallForallPairLaw` |
| L11742 | `def` | `DPTheory.HG06.omitRow` |
| L11745 | `theorem` | `DPTheory.HG06.omitRow_preserving` |
| L11769 | `theorem` | `DPTheory.HG06.preserving_integral` |
| L11775 | `theorem` | `DPTheory.HG06.score_kernel_meas` |
| L11784 | `def` | `DPTheory.HG06.rowScore` |
| L11787 | `def` | `DPTheory.HG06.rowEnvelope` |
| L11790 | `theorem` | `DPTheory.HG06.designP_proj` |
| L11793 | `theorem` | `DPTheory.HG06.rowScore_le` |
| L11799 | `theorem` | `DPTheory.HG06.rowEnvelope_moment` |
| L11810 | `theorem` | `DPTheory.HG06.compose_second_meas` |
| L11822 | `theorem` | `DPTheory.HG06.fitData_meas` |
| L11824 | `theorem` | `DPTheory.HG06.rowScore_measurable` |
| L11831 | `theorem` | `DPTheory.HG06.score_orig_int` |
| L11842 | `theorem` | `DPTheory.HG06.score_one_int` |
| L11850 | `theorem` | `DPTheory.HG06.overlap_int` |
| L11865 | `def` | `DPTheory.HG06.gapMean` |
| L11869 | `theorem` | `DPTheory.HG06.gapMean_meas` |
| L11879 | `theorem` | `DPTheory.HG06.gapMean_zero` |
| L11893 | `theorem` | `DPTheory.HG06.spiked_score_identity` |
| L11941 | `theorem` | `DPTheory.HG06.replaced_moments` |
| L12023 | `theorem` | `DPTheory.HG06.spiked_nonprivate_bound` |
| L12073 | `theorem` | `DPTheory.HG06.fixed_score_meas` |
| L12081 | `theorem` | `DPTheory.HG06.spikeScale_spec` |
| L12090 | `theorem` | `DPTheory.HG06.spikedGaussianScore_verified` |
| L12166 | `theorem` | `DPTheory.HG06.decode_covariance_factor` |
| L12205 | `theorem` | `DPTheory.HG06.measurable_fiber_max` |
| L12228 | `theorem` | `DPTheory.HG06.select_coords` |
| L12258 | `theorem` | `DPTheory.HG06.closed_feasibleTop` |
| L12274 | `theorem` | `DPTheory.HG06.invGram_measurable` |
| L12283 | `theorem` | `DPTheory.HG06.invGram_psd` |
| L12287 | `theorem` | `DPTheory.HG06.topProjector_domination` |
| L12339 | `theorem` | `DPTheory.HG06.optimal_feasible_top` |
| L12373 | `theorem` | `DPTheory.HG06.measurable_top_projector` |
