# Kernel SpecAudit Ledger: `HG06_NonlinearGLM.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/HG06_NonlinearGLM.lean` |
| Module | `DPTheory.Papers.HG06_NonlinearGLM` |
| SHA-256 | `e5860971fb88e9049051bd3cb2b97689fdca271320489c8b34fd8acace9a32b9` |
| Line Count | 9,196 |
| Total Local Kernel Declarations | 561 |
| User-Visible Declarations | 311 (293 public, 18 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 0 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 66 / 66 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 3 |
| Negative-Control / Anti-Gaming Theorems | 2 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (69)

### `DPTheory.HG06.GLMRow` (`abbrev`, L179)

```lean
abbrev DPTheory.HG06.GLMRow :
ℕ → Type
:=
fun d => (Fin d → ℝ) × ℝ
```

### `DPTheory.HG06.Dataset` (`abbrev`, L182)

```lean
abbrev DPTheory.HG06.Dataset :
ℕ → ℕ → Type
:=
fun n d => Fin n → DPTheory.HG06.GLMRow d
```

### `DPTheory.HG06.RowReplaceAdj` (`def`, L185)

```lean
def DPTheory.HG06.RowReplaceAdj :
{n d : ℕ} → DPTheory.HG06.Dataset n d → DPTheory.HG06.Dataset n d → Prop
:=
fun {n d} D D' => D = D' ∨ ∃ p, ∀ (i : Fin n), i ≠ p → D i = D' i
```

### `DPTheory.HG06.outerProd` (`def`, L232)

```lean
def DPTheory.HG06.outerProd :
{d : ℕ} → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ
:=
fun {d} x => Matrix.vecMulVec x x
```

### `DPTheory.HG06.quadForm` (`def`, L236)

```lean
def DPTheory.HG06.quadForm :
{d : ℕ} → Matrix (Fin d) (Fin d) ℝ → (Fin d → ℝ) → ℝ
:=
fun {d} M v => v ⬝ᵥ M *ᵥ v
```

### `DPTheory.HG06.psdLe` (`def`, L240)

```lean
def DPTheory.HG06.psdLe :
{d : ℕ} → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → Prop
:=
fun {d} A B => (B - A).PosSemidef
```

### `DPTheory.HG06.sqNorm` (`def`, L244)

```lean
def DPTheory.HG06.sqNorm :
{d : ℕ} → (Fin d → ℝ) → ℝ
:=
fun {d} v => v ⬝ᵥ v
```

### `DPTheory.HG06.eucNorm` (`def`, L248)

```lean
def DPTheory.HG06.eucNorm :
{d : ℕ} → (Fin d → ℝ) → ℝ
:=
fun {d} v => √(DPTheory.HG06.sqNorm v)
```

### `DPTheory.HG06.gNorm` (`def`, L252)

```lean
def DPTheory.HG06.gNorm :
{d : ℕ} → Matrix (Fin d) (Fin d) ℝ → (Fin d → ℝ) → ℝ
:=
fun {d} G v => √(DPTheory.HG06.quadForm G v)
```

### `DPTheory.HG06.pdSqrt` (`def`, L497)

```lean
def DPTheory.HG06.pdSqrt :
{d : ℕ} → (G : Matrix (Fin d) (Fin d) ℝ) → G.PosDef → Matrix (Fin d) (Fin d) ℝ
:=
fun {d} G hG =>
  have U := ↑⋯.eigenvectorUnitary;
  (U * Matrix.diagonal fun i => √(⋯.eigenvalues i)) * Uᵀ
```

### `DPTheory.HG06.pdInvSqrt` (`def`, L503)

```lean
def DPTheory.HG06.pdInvSqrt :
{d : ℕ} → (G : Matrix (Fin d) (Fin d) ℝ) → G.PosDef → Matrix (Fin d) (Fin d) ℝ
:=
fun {d} G hG =>
  have U := ↑⋯.eigenvectorUnitary;
  (U * Matrix.diagonal fun i => (√(⋯.eigenvalues i))⁻¹) * Uᵀ
```

### `DPTheory.HG06.nuclearNorm` (`def`, L884)

```lean
def DPTheory.HG06.nuclearNorm :
{d : ℕ} → (E : Matrix (Fin d) (Fin d) ℝ) → E.IsHermitian → ℝ
:=
fun {d} E hE => ∑ i, |hE.eigenvalues i|
```

### `DPTheory.HG06.gramSet` (`def`, L997)

```lean
def DPTheory.HG06.gramSet :
{n d : ℕ} → DPTheory.HG06.Dataset n d → Finset (Fin n) → Matrix (Fin d) (Fin d) ℝ
:=
fun {n d} D S => ∑ i ∈ S, DPTheory.HG06.outerProd (D i).1
```

### `DPTheory.HG06.leverage` (`def`, L1037)

```lean
def DPTheory.HG06.leverage :
{n d : ℕ} → DPTheory.HG06.Dataset n d → Finset (Fin n) → Fin n → ℝ
:=
fun {n d} D S i => DPTheory.HG06.quadForm (DPTheory.HG06.gramSet D S)⁻¹ (D i).1
```

### `DPTheory.HG06.IsFeasible` (`def`, L1041)

```lean
def DPTheory.HG06.IsFeasible :
{n d : ℕ} → DPTheory.HG06.Dataset n d → ℝ → Finset (Fin n) → Prop
:=
fun {n d} D t S => (DPTheory.HG06.gramSet D S).PosDef ∧ ∀ i ∈ S, DPTheory.HG06.leverage D S i ≤ t
```

### `DPTheory.HG06.greatestFeasible` (`def`, L1068)

```lean
def DPTheory.HG06.greatestFeasible :
{n d : ℕ} → DPTheory.HG06.Dataset n d → ℝ → Finset (Fin n)
:=
fun {n d} D t =>
  have x := Classical.decPred (DPTheory.HG06.IsFeasible D t);
  (Finset.filter (DPTheory.HG06.IsFeasible D t) Finset.univ).biUnion id
```

### `DPTheory.HG06.ValidPeelRule` (`def`, L1128)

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

### `DPTheory.HG06.thresh` (`def`, L1209)

```lean
def DPTheory.HG06.thresh :
ℝ → ℕ → ℝ
:=
fun ℓ j => (8 / ℓ - ↑j)⁻¹
```

### `DPTheory.HG06.filterScore` (`def`, L1315)

```lean
def DPTheory.HG06.filterScore :
{n d : ℕ} → DPTheory.HG06.Dataset n d → ℝ → ℕ → ℕ
:=
fun {n d} D ℓ k =>
  min k
    ((Finset.range (k + 1)).inf' ⋯ fun j =>
      j + (n - #(DPTheory.HG06.greatestFeasible D (DPTheory.HG06.thresh ℓ j))))
```

### `DPTheory.HG06.s1Score` (`def`, L1373)

```lean
def DPTheory.HG06.s1Score :
{n d : ℕ} → DPTheory.HG06.Dataset n d → ℝ → ℕ → ℝ
:=
fun {n d} D ℓ k => (↑k - ↑(DPTheory.HG06.filterScore D ℓ k)) / 2
```

### `DPTheory.HG06.avgWeight` (`def`, L1395)

```lean
def DPTheory.HG06.avgWeight :
{n d : ℕ} → DPTheory.HG06.Dataset n d → ℝ → ℕ → Fin n → ℝ
:=
fun {n d} D ℓ k i =>
  (↑k)⁻¹ *
    ∑ j ∈ Finset.Ico k (2 * k),
      if i ∈ DPTheory.HG06.greatestFeasible D (DPTheory.HG06.thresh ℓ j) then 1 else 0
```

### `DPTheory.HG06.weightedGram` (`def`, L1400)

```lean
def DPTheory.HG06.weightedGram :
{n d : ℕ} → DPTheory.HG06.Dataset n d → ℝ → ℕ → Matrix (Fin d) (Fin d) ℝ
:=
fun {n d} D ℓ k => ∑ i, DPTheory.HG06.avgWeight D ℓ k i • DPTheory.HG06.outerProd (D i).1
```

### `DPTheory.HG06.softMask` (`def`, L1972)

```lean
def DPTheory.HG06.softMask :
ℝ → ℝ → ℝ
:=
fun B t => min 1 (max 0 (4 * (B + 1 / 2 - |t|)))
```

### `DPTheory.HG06.maskedGram` (`def`, L2016)

```lean
def DPTheory.HG06.maskedGram :
{n d : ℕ} → DPTheory.HG06.Dataset n d → ℝ → ℕ → ℝ → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ
:=
fun {n d} D ℓ k B v =>
  ∑ i,
    (DPTheory.HG06.avgWeight D ℓ k i * DPTheory.HG06.softMask B ((D i).1 ⬝ᵥ v)) •
      DPTheory.HG06.outerProd (D i).1
```

### `DPTheory.HG06.rayleighH` (`def`, L2048)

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

### `DPTheory.HG06.LinkSpec` (`structure`, L2406)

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

### `DPTheory.HG06.clip` (`def`, L2420)

```lean
def DPTheory.HG06.clip :
ℝ → ℝ → ℝ
:=
fun M t => max (-M) (min M t)
```

### `DPTheory.HG06.gradF` (`def`, L2483)

```lean
def DPTheory.HG06.gradF :
{n d : ℕ} → DPTheory.HG06.Dataset n d → ℝ → ℕ → ℝ → (ℝ → ℝ) → (Fin d → ℝ) → Fin d → ℝ
:=
fun {n d} D ℓ k M f v =>
  ∑ i,
      (DPTheory.HG06.avgWeight D ℓ k i *
          (DPTheory.HG06.clip M (f ((D i).1 ⬝ᵥ v)) - DPTheory.HG06.clip M (D i).2)) •
        (D i).1 +
    (↑n)⁻¹ • DPTheory.HG06.weightedGram D ℓ k *ᵥ v
```

### `DPTheory.HG06.solverStep` (`def`, L2515)

```lean
def DPTheory.HG06.solverStep :
{n d : ℕ} → DPTheory.HG06.Dataset n d → ℝ → ℕ → ℝ → (ℝ → ℝ) → (Fin d → ℝ) → Fin d → ℝ
:=
fun {n d} D ℓ k M f v =>
  v - (1 / 2) • (DPTheory.HG06.weightedGram D ℓ k)⁻¹ *ᵥ DPTheory.HG06.gradF D ℓ k M f v
```

### `DPTheory.HG06.exactMinimizer` (`def`, L2823)

```lean
def DPTheory.HG06.exactMinimizer :
{n d : ℕ} → DPTheory.HG06.Dataset n d → ℝ → ℕ → ℝ → (ℝ → ℝ) → Fin d → ℝ
:=
fun {n d} D ℓ k M f =>
  if h : ∃ b, DPTheory.HG06.gradF D ℓ k M f b = 0 then Classical.choose h else 0
```

### `DPTheory.HG06.safetyScore` (`def`, L3438)

```lean
def DPTheory.HG06.safetyScore :
{n d : ℕ} → DPTheory.HG06.Dataset n d → ℝ → ℕ → ℝ → ℝ → (DPTheory.HG06.Dataset n d → ℝ) → ℝ
:=
fun {n d} D ℓ k M μ hBar =>
  if DPTheory.HG06.filterScore D ℓ k = k then 0
  else min (DPTheory.HG06.s1Score D ℓ k) (max 0 (hBar D - 1 / 6) / (1024 * M * ℓ / μ))
```

### `DPTheory.HG06.stdGaussian` (`def`, L3594)

```lean
def DPTheory.HG06.stdGaussian :
(d : ℕ) → MeasureTheory.Measure (Fin d → ℝ)
:=
fun d => MeasureTheory.Measure.pi fun x => ProbabilityTheory.gaussianReal 0 1
```

### `DPTheory.HG06.gaussianRelease` (`def`, L3970)

```lean
def DPTheory.HG06.gaussianRelease :
{d : ℕ} →
  (Fin d → ℝ) → (G : Matrix (Fin d) (Fin d) ℝ) → G.PosDef → ℝ → MeasureTheory.Measure (Fin d → ℝ)
:=
fun {d} bBar G hG τ =>
  MeasureTheory.Measure.map (fun z => bBar + τ • DPTheory.HG06.pdInvSqrt G hG *ᵥ z)
    (DPTheory.HG06.stdGaussian d)
```

### `DPTheory.HG06.gateThreshold` (`def`, L4434)

```lean
def DPTheory.HG06.gateThreshold :
ℝ → ℝ → ℝ
:=
fun D_param ε => 1 + 2 * D_param / ε
```

### `DPTheory.HG06.laplaceTailProb` (`def`, L4438)

```lean
def DPTheory.HG06.laplaceTailProb :
ℝ → ℝ → ℝ
:=
fun b x => if x ≤ 0 then 1 / 2 * Real.exp (x / b) else 1 - 1 / 2 * Real.exp (-x / b)
```

### `DPTheory.HG06.gatePassProb` (`def`, L4526)

```lean
def DPTheory.HG06.gatePassProb :
ℝ → ℝ → ℝ → ℝ
:=
fun ε D_param s =>
  if s ≤ 0 then 0
  else DPTheory.HG06.laplaceTailProb (2 / ε) (s - DPTheory.HG06.gateThreshold D_param ε)
```

### `DPTheory.HG06.GLMOutput` (`abbrev`, L4561)

```lean
abbrev DPTheory.HG06.GLMOutput :
ℕ → Type
:=
fun d => Unit ⊕ (Fin d → ℝ)
```

### `DPTheory.HG06.glmMechanism` (`def`, L4565)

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

### `DPTheory.HG06.solverIter` (`def`, L4878)

```lean
def DPTheory.HG06.solverIter :
{n d : ℕ} → DPTheory.HG06.Dataset n d → ℝ → ℕ → ℝ → (ℝ → ℝ) → ℕ → (Fin d → ℝ) → Fin d → ℝ
:=
fun {n d} D ℓ k M f x x_1 =>
  Nat.brecOn (motive := fun x => (Fin d → ℝ) → Fin d → ℝ) x (DPTheory.HG06.solverIter._f D ℓ k M f)
    x_1
```

### `DPTheory.HG06.transformDataset` (`def`, L5086)

```lean
def DPTheory.HG06.transformDataset :
{n d : ℕ} → Matrix (Fin d) (Fin d) ℝ → DPTheory.HG06.Dataset n d → DPTheory.HG06.Dataset n d
:=
fun {n d} A D i => (A *ᵥ (D i).1, (D i).2)
```

### `DPTheory.HG06.GoodDesignEvent` (`structure`, L5521)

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
      ↑(#T) ≤ q₀ * ↑n → DPTheory.HG06.psdLe ((↑n)⁻¹ • DPTheory.HG06.gramSet D T) ((1 / 8) • Sig)
  .max_leverage : ∀ {n d : ℕ} {D : DPTheory.HG06.Dataset n d} {Sig : Matrix (Fin d) (Fin d) ℝ} {θ_star : Fin d → ℝ}
  {B K U q₀ M a ℓ : ℝ} {k : ℕ} {f : ℝ → ℝ},
  DPTheory.HG06.GoodDesignEvent D Sig θ_star B K U q₀ M a ℓ k f →
    ∀ (i : Fin n), DPTheory.HG06.quadForm Sig⁻¹ (D i).1 ≤ 8 * K ^ 2 * U
  .grad_at_truth : ∀ {n d : ℕ} {D : DPTheory.HG06.Dataset n d} {Sig : Matrix (Fin d) (Fin d) ℝ} {θ_star : Fin d → ℝ}
  {B K U q₀ M a ℓ : ℝ} {k : ℕ} {f : ℝ → ℝ},
  DPTheory.HG06.GoodDesignEvent D Sig θ_star B K U q₀ M a ℓ k f →
    DPTheory.HG06.gNorm Sig⁻¹ ((↑n)⁻¹ • DPTheory.HG06.gradF D ℓ k M f θ_star) ≤ a
```

### `DPTheory.HG06.pubD` (`def`, L6209)

```lean
def DPTheory.HG06.pubD :
ℝ → ℝ
:=
fun δ => ↑⌈Real.log (16 / δ) / Real.log 2⌉₊
```

### `DPTheory.HG06.pubH` (`def`, L6213)

```lean
def DPTheory.HG06.pubH :
ℝ → ℝ
:=
fun β => ↑⌈Real.log (64 / β) / Real.log 2⌉₊
```

### `DPTheory.HG06.pubJ` (`def`, L6217)

```lean
def DPTheory.HG06.pubJ :
ℕ → ℝ → ℝ
:=
fun n β => ↑⌈Real.log (64 * ↑n / β) / Real.log 2⌉₊
```

### `DPTheory.HG06.pubV` (`def`, L6221)

```lean
def DPTheory.HG06.pubV :
ℕ → ℝ → ℝ
:=
fun d β => 3 * ↑d + DPTheory.HG06.pubH β
```

### `DPTheory.HG06.pubU` (`def`, L6224)

```lean
def DPTheory.HG06.pubU :
ℕ → ℕ → ℝ → ℝ
:=
fun n d β => 3 * ↑d + DPTheory.HG06.pubJ n β
```

### `DPTheory.HG06.pubK` (`def`, L6227)

```lean
def DPTheory.HG06.pubK :
ℝ → ℝ → ℝ → ℕ
:=
fun ε δ β => ⌈2 + 4 * (DPTheory.HG06.pubD δ + DPTheory.HG06.pubH β) / ε⌉₊
```

### `DPTheory.HG06.pubEll` (`def`, L6231)

```lean
def DPTheory.HG06.pubEll :
ℕ → ℕ → ℝ → ℝ → ℝ
:=
fun n d K β => 128 * K ^ 2 * DPTheory.HG06.pubU n d β / ↑n
```

### `DPTheory.HG06.pubQ0` (`def`, L6235)

```lean
def DPTheory.HG06.pubQ0 :
ℝ → ℝ
:=
fun K => 1 / (65536 * K ^ 4)
```

### `DPTheory.HG06.pubR0` (`def`, L6238)

```lean
def DPTheory.HG06.pubR0 :
ℝ → ℝ
:=
fun K => √(DPTheory.HG06.pubQ0 K) / 5
```

### `DPTheory.HG06.pubA` (`def`, L6241)

```lean
def DPTheory.HG06.pubA :
ℕ → ℕ → ℝ → ℝ → ℝ
:=
fun n d Γ β => 4 * √(DPTheory.HG06.pubV d β / ↑n) + 2 * Γ / ↑n
```

### `DPTheory.HG06.pubTau` (`def`, L6245)

```lean
def DPTheory.HG06.pubTau :
ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
:=
fun n d K μ M ε δ β => 6400 * M * √(DPTheory.HG06.pubEll n d K β * DPTheory.HG06.pubD δ) / (μ * ε)
```

### `DPTheory.HG06.solverSteps` (`def`, L6249)

```lean
def DPTheory.HG06.solverSteps :
ℕ → ℝ → ℕ
:=
fun n M => ⌈2 * ↑n * Real.log (4 * M * ↑n ^ 4)⌉₊
```

### `DPTheory.HG06.concreteBBar` (`def`, L6253)

```lean
def DPTheory.HG06.concreteBBar :
{n d : ℕ} → DPTheory.HG06.Dataset n d → ℝ → ℕ → ℝ → (ℝ → ℝ) → Fin d → ℝ
:=
fun {n d} D ℓ k M f => DPTheory.HG06.solverIter D ℓ k M f (DPTheory.HG06.solverSteps n M) 0
```

### `DPTheory.HG06.concreteHBar` (`def`, L6258)

```lean
def DPTheory.HG06.concreteHBar :
{n d : ℕ} → DPTheory.HG06.Dataset n d → ℝ → ℕ → ℝ → ℝ → (ℝ → ℝ) → ℝ
:=
fun {n d} D ℓ k B M f => DPTheory.HG06.rayleighH D ℓ k B (DPTheory.HG06.concreteBBar D ℓ k M f)
```

### `DPTheory.HG06.PublicChecksPassed` (`def`, L6263)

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

### `DPTheory.HG06.wrappedGLMMechanism` (`def`, L6274)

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

### `DPTheory.HG06.sampleConstBase` (`def`, L6819)

```lean
def DPTheory.HG06.sampleConstBase :
ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
:=
fun K M μ Γ B =>
  3 * 10 ^ 10 * K ^ 4 / μ ^ 2 + 40960 * K ^ 2 * Γ / μ + 3 * 10 ^ 7 * K ^ 2 * M / μ + (B + 1) ^ 2
```

### `DPTheory.HG06.headlineLogFactor` (`def`, L6824)

```lean
def DPTheory.HG06.headlineLogFactor :
ℕ → ℝ → ℝ → ℝ → ℝ → ℝ
:=
fun d α ε δ β => max 1 (Real.log (128 * ↑d / (α * ε * δ * β)))
```

### `DPTheory.HG06.effectiveLogFactor` (`def`, L6828)

```lean
def DPTheory.HG06.effectiveLogFactor :
ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
:=
fun d K M μ Γ B α ε δ β =>
  (4 * Real.log (256 * DPTheory.HG06.sampleConstBase K M μ Γ B) + 36) *
    DPTheory.HG06.headlineLogFactor d α ε δ β
```

### `DPTheory.HG06.requiredSampleSize` (`def`, L6832)

```lean
def DPTheory.HG06.requiredSampleSize :
ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ
:=
fun d K M μ Γ B α ε δ β =>
  ⌈DPTheory.HG06.sampleConstBase K M μ Γ B * (↑d / α ^ 2 + ↑d / (α * ε)) *
      DPTheory.HG06.effectiveLogFactor d K M μ Γ B α ε δ β ^ 2⌉₊
```

### `DPTheory.HG06.IsOrthProjector` (`def`, L7178)

```lean
def DPTheory.HG06.IsOrthProjector :
{d : ℕ} → Matrix (Fin d) (Fin d) ℝ → ℕ → Prop
:=
fun {d} P r => P.IsHermitian ∧ P * P = P ∧ P.trace = ↑r
```

### `DPTheory.HG06.spikedCov` (`def`, L7182)

```lean
def DPTheory.HG06.spikedCov :
{d : ℕ} → Matrix (Fin d) (Fin d) ℝ → ℝ → Matrix (Fin d) (Fin d) ℝ
:=
fun {d} P s => 1 + (s - 1) • P
```

### `DPTheory.HG06.topProjector` (`def`, L7319)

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

### `DPTheory.HG06.PrecondSuccess` (`def`, L7831)

```lean
def DPTheory.HG06.PrecondSuccess :
{d : ℕ} → Matrix (Fin d) (Fin d) ℝ → ℝ → Matrix (Fin d) (Fin d) ℝ → Prop
:=
fun {d} P C T =>
  T.det ≠ 0 ∧
    ∃ a,
      0 < a ∧
        DPTheory.HG06.psdLe ((1 / (a * C)) • 1) (T * DPTheory.HG06.spikedCov P (16 * C) * Tᵀ) ∧
          DPTheory.HG06.psdLe (T * DPTheory.HG06.spikedCov P (16 * C) * Tᵀ) ((1 / a) • 1)
```

### `DPTheory.HG06.IsTopProjector` (`def`, L7839)

```lean
def DPTheory.HG06.IsTopProjector :
{d : ℕ} → (M : Matrix (Fin d) (Fin d) ℝ) → M.PosDef → ℕ → Matrix (Fin d) (Fin d) ℝ → Prop
:=
fun {d} M hM r Q =>
  DPTheory.HG06.IsOrthProjector Q r ∧
    ∀ (h : r - 1 < Fintype.card (Fin d)), DPTheory.HG06.psdLe (⋯.eigenvalues₀ ⟨r - 1, h⟩ • Q) M
```

### `DPTheory.HG06.SpikedGaussianScoreAssumptions` (`structure`, L8046)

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

### `DPTheory.HG06.RandomProjectorOverlapTail` (`structure`, L8287)

```lean
structure DPTheory.HG06.RandomProjectorOverlapTail : {Ω_exp : Type u_1} →
  [inst : MeasurableSpace Ω_exp] →
    MeasureTheory.Measure Ω_exp → {d : ℕ} → ℕ → (Ω_exp → Matrix (Fin d) (Fin d) ℝ) → Prop where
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

### `DPTheory.HG06.logisticLink` (`def`, L8566)

```lean
def DPTheory.HG06.logisticLink :
ℝ → ℝ
:=
fun t => (1 + Real.exp (-t))⁻¹ - 1 / 2
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (20)

### `DPTheory.HG06.rowReplaceAdj_iff_hammingAdj` (`theorem`, L198)

```lean
theorem DPTheory.HG06.rowReplaceAdj_iff_hammingAdj :
∀ {n d : ℕ} (D D' : DPTheory.HG06.Dataset n d),
  DPTheory.HG06.RowReplaceAdj D D' ↔ DPTheory.HammingAdj D D'
```

### `DPTheory.HG06.solverStep_contraction` (`theorem`, L2520)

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

### `DPTheory.HG06.neighbor_approx_and_certificate_sensitivity` (`theorem`, L3324)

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

### `DPTheory.HG06.abs_safetyScore_sub_le_one` (`theorem`, L3452)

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

### `DPTheory.HG06.gaussianRelease_epsDeltaClose` (`theorem`, L3986)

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
                    DPTheory.HG06.eucNorm (τ⁻¹ • DPTheory.HG06.pdSqrt G hG *ᵥ (bBar - bBar')) ≤
                        ε / (32 * √D_param) →
                      4 * ℓ + 8 * D_param * ℓ + ε / 8 + ε ^ 2 / (1024 * D_param) ≤ ε / 2 →
                        DPTheory.EpsDeltaClose (DPTheory.HG06.gaussianRelease bBar G hG τ)
                          (DPTheory.HG06.gaussianRelease bBar' G' hG' τ) (ε / 2) (δ / 4)
```

### `DPTheory.HG06.laplaceTailProb_pureDP` (`theorem`, L4455)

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

### `DPTheory.HG06.glmMechanism_probApproxDP_quarter` (`theorem`, L4599)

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

### `DPTheory.HG06.glmMechanism_probApproxDP` (`theorem`, L4848)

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

### `DPTheory.HG06.accuracy_on_good_event` (`theorem`, L5596)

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

### `DPTheory.HG06.publicChecks_derive_side_conditions` (`theorem`, L6396)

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

### `DPTheory.HG06.wrappedGLMMechanism_probApproxDP_quarter` (`theorem`, L6519)

```lean
theorem DPTheory.HG06.wrappedGLMMechanism_probApproxDP_quarter :
∀ {n d : ℕ} {B μ M K Γ ε δ β : ℝ} {f : ℝ → ℝ},
  DPTheory.HG06.LinkSpec f B μ M →
    0 < ε →
      0 < δ →
        DPTheory.ProbApproxDP (DPTheory.HG06.wrappedGLMMechanism B μ M K Γ ε δ β f)
          DPTheory.HG06.RowReplaceAdj ε (δ / 4)
```

### `DPTheory.HG06.wrappedGLMMechanism_probApproxDP` (`theorem`, L6548)

```lean
theorem DPTheory.HG06.wrappedGLMMechanism_probApproxDP :
∀ {n d : ℕ} {B μ M K Γ ε δ β : ℝ} {f : ℝ → ℝ},
  DPTheory.HG06.LinkSpec f B μ M →
    0 < ε →
      0 < δ →
        DPTheory.ProbApproxDP (DPTheory.HG06.wrappedGLMMechanism B μ M K Γ ε δ β f)
          DPTheory.HG06.RowReplaceAdj ε δ
```

### `DPTheory.HG06.wrappedGLMMechanism_affine_equivariant` (`theorem`, L6559)

```lean
theorem DPTheory.HG06.wrappedGLMMechanism_affine_equivariant :
∀ {n d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ},
  A.det ≠ 0 →
    ∀ (B μ M K Γ ε δ β : ℝ) (f : ℝ → ℝ) (D : DPTheory.HG06.Dataset n d),
      MeasureTheory.Measure.map (Sum.map id Aᵀ⁻¹.mulVec)
          (DPTheory.HG06.wrappedGLMMechanism B μ M K Γ ε δ β f D) =
        DPTheory.HG06.wrappedGLMMechanism B μ M K Γ ε δ β f (DPTheory.HG06.transformDataset A D)
```

### `DPTheory.HG06.simultaneous_calibration_and_accuracy` (`theorem`, L6599)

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

### `DPTheory.HG06.explicit_sample_size_suffices` (`theorem`, L6839)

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

### `DPTheory.HG06.wrappedGLMMechanism_end_to_end_on_good_event` (`theorem`, L7068)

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

### `DPTheory.HG06.approxDP_score_bound_uncentered` (`theorem`, L7930)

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

### `DPTheory.HG06.approxDP_score_bound` (`theorem`, L8027)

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

### `DPTheory.HG06.preconditioner_approxDP_lower_bound` (`theorem`, L8090)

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
                              (∀ (T : Matrix (Fin d) (Fin d) ℝ) (hM : (T⁻¹ * T⁻¹ᵀ).PosDef),
                                  DPTheory.HG06.IsTopProjector (T⁻¹ * T⁻¹ᵀ) hM r (Q_map T)) →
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

### `DPTheory.HG06.preconditioner_pureDP_lower_bound` (`theorem`, L8298)

```lean
theorem DPTheory.HG06.preconditioner_pureDP_lower_bound :
∀ {Ω_exp : Type u_1} {X : Type u_2} [inst : DecidableEq X] [inst_1 : MeasurableSpace Ω_exp]
  {μ_exp : MeasureTheory.Measure Ω_exp} [MeasureTheory.IsProbabilityMeasure μ_exp] {n d r : ℕ}
  {C ε : ℝ},
  1 ≤ r →
    r ≤ d →
      1 ≤ C →
        ∀ (P_rand : Ω_exp → Matrix (Fin d) (Fin d) ℝ),
          (∀ (ω : Ω_exp), DPTheory.HG06.IsOrthProjector (P_rand ω) r) →
            ∀ (D_rand : Ω_exp → Fin n → X) (D_fixed : Fin n → X)
              {M : (Fin n → X) → MeasureTheory.Measure (Matrix (Fin d) (Fin d) ℝ)},
              DPTheory.ProbPureDP M DPTheory.HammingAdj ε →
                ∀ (Q_map : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ),
                  Measurable Q_map →
                    (∀ (T : Matrix (Fin d) (Fin d) ℝ), DPTheory.HG06.IsOrthProjector (Q_map T) r) →
                      (∀ (T : Matrix (Fin d) (Fin d) ℝ) (hM : (T⁻¹ * T⁻¹ᵀ).PosDef),
                          DPTheory.HG06.IsTopProjector (T⁻¹ * T⁻¹ᵀ) hM r (Q_map T)) →
                        ENNReal.ofReal (3 / 4) ≤
                            ∫⁻ (ω : Ω_exp),
                              (M (D_rand ω))
                                {T | DPTheory.HG06.PrecondSuccess (P_rand ω) C T} ∂μ_exp →
                          DPTheory.HG06.RandomProjectorOverlapTail μ_exp r P_rand →
                            49 * ↑d * ↑r / 1024 + Real.log (3 / 4) ≤ ↑n * ε
```

## 3. Compiled Non-Vacuity Witnesses (3)

### `DPTheory.HG06.large_condition_number_outlier_witness` (`theorem`, L8738)

```lean
theorem DPTheory.HG06.large_condition_number_outlier_witness :
have A := Matrix.diagonal ![1, 1000];
have Sig := A * 1 * Aᵀ;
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
              DPTheory.HG06.gNorm Sig (Aᵀ⁻¹ *ᵥ θ - Aᵀ⁻¹ *ᵥ θ_star) =
                DPTheory.HG06.gNorm 1 (θ - θ_star)) ∧
            DPTheory.HG06.thresh (1 / 4) 0 / (1 - DPTheory.HG06.thresh (1 / 4) 0) =
                DPTheory.HG06.thresh (1 / 4) 1 ∧
              DPTheory.HG06.thresh (1 / 4) 1 = 1 / 31
```

### `DPTheory.HG06.end_to_end_mechanism_witness` (`theorem`, L8995)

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

### `DPTheory.HG06.preconditioner_reduction_witness` (`theorem`, L9022)

```lean
theorem DPTheory.HG06.preconditioner_reduction_witness :
have P := Matrix.diagonal ![1, 0];
have T := !![1 / 5, 1 / 5; 0, 1];
Tᵀ ≠ T ∧
  ∃ (hM : (T⁻¹ * T⁻¹ᵀ).PosDef),
    DPTheory.HG06.IsOrthProjector (DPTheory.HG06.topProjector (T⁻¹ * T⁻¹ᵀ) hM 1) 1 ∧
      15 / 16 ≤ (P * DPTheory.HG06.topProjector (T⁻¹ * T⁻¹ᵀ) hM 1).trace
```

## 4. Negative-Control / Anti-Gaming Theorems (2)

### `DPTheory.HG06.zero_measure_not_probApproxDP` (`theorem`, L8443)

```lean
theorem DPTheory.HG06.zero_measure_not_probApproxDP :
∀ {n d : ℕ} (ε δ : ℝ), ¬DPTheory.ProbApproxDP (fun x => 0) DPTheory.HG06.RowReplaceAdj ε δ
```

### `DPTheory.HG06.unnoised_mle_not_probApproxDP` (`theorem`, L8455)

```lean
theorem DPTheory.HG06.unnoised_mle_not_probApproxDP :
∀ (ε δ : ℝ),
  δ < 1 →
    ¬DPTheory.ProbApproxDP
        (fun D => MeasureTheory.Measure.dirac (DPTheory.HG06.exactMinimizer D (1 / 4) 1 2 id))
        DPTheory.HG06.RowReplaceAdj ε δ
```

## 5. Index of Remaining Public Declarations (199)

| Line | Kind | Declaration |
|---:|---|---|
| L189 | `theorem` | `DPTheory.HG06.rowReplaceAdj_refl` |
| L192 | `theorem` | `DPTheory.HG06.rowReplaceAdj_symm` |
| L256 | `theorem` | `DPTheory.HG06.sqNorm_nonneg` |
| L260 | `theorem` | `DPTheory.HG06.sqNorm_eq_sum_sq` |
| L264 | `theorem` | `DPTheory.HG06.sqNorm_eq_zero_iff` |
| L275 | `theorem` | `DPTheory.HG06.eucNorm_nonneg` |
| L278 | `theorem` | `DPTheory.HG06.eucNorm_sq` |
| L281 | `theorem` | `DPTheory.HG06.eucNorm_zero` |
| L284 | `theorem` | `DPTheory.HG06.eucNorm_smul` |
| L290 | `theorem` | `DPTheory.HG06.dotProduct_abs_le_eucNorm` |
| L302 | `theorem` | `DPTheory.HG06.eucNorm_add_le` |
| L322 | `theorem` | `DPTheory.HG06.eucNorm_sum_le` |
| L331 | `theorem` | `DPTheory.HG06.outerProd_apply` |
| L334 | `theorem` | `DPTheory.HG06.outerProd_isHermitian` |
| L338 | `theorem` | `DPTheory.HG06.outerProd_posSemidef` |
| L341 | `theorem` | `DPTheory.HG06.outerProd_mulVec` |
| L348 | `theorem` | `DPTheory.HG06.quadForm_outerProd` |
| L353 | `theorem` | `DPTheory.HG06.trace_outerProd` |
| L357 | `theorem` | `DPTheory.HG06.quadForm_add` |
| L361 | `theorem` | `DPTheory.HG06.quadForm_sub` |
| L365 | `theorem` | `DPTheory.HG06.quadForm_smul` |
| L369 | `theorem` | `DPTheory.HG06.quadForm_zero` |
| L373 | `theorem` | `DPTheory.HG06.quadForm_one` |
| L377 | `theorem` | `DPTheory.HG06.quadForm_sum` |
| L386 | `theorem` | `DPTheory.HG06.quadForm_conj` |
| L395 | `theorem` | `DPTheory.HG06.quadForm_mul_outerProd_mul` |
| L408 | `theorem` | `DPTheory.HG06.isHermitian_iff_transpose` |
| L412 | `theorem` | `DPTheory.HG06.isHermitian_smul` |
| L417 | `theorem` | `DPTheory.HG06.isHermitian_sum` |
| L422 | `theorem` | `DPTheory.HG06.posSemidef_iff_quadForm` |
| L427 | `theorem` | `DPTheory.HG06.posDef_iff_quadForm` |
| L432 | `theorem` | `DPTheory.HG06.psdLe_iff_quadForm` |
| L447 | `theorem` | `DPTheory.HG06.psdLe_refl` |
| L452 | `theorem` | `DPTheory.HG06.psdLe_trans` |
| L459 | `theorem` | `DPTheory.HG06.psdLe_add` |
| L466 | `theorem` | `DPTheory.HG06.psdLe_smul` |
| L472 | `theorem` | `DPTheory.HG06.psdLe_conj` |
| L480 | `theorem` | `DPTheory.HG06.psdLe_posDef` |
| L488 | `theorem` | `DPTheory.HG06.posDef_smul` |
| L509 | `theorem` | `DPTheory.HG06.eigenvectorUnitary_mul_transpose` |
| L515 | `theorem` | `DPTheory.HG06.transpose_mul_eigenvectorUnitary` |
| L521 | `theorem` | `DPTheory.HG06.spectral_eq_U_diag_Ut` |
| L529 | `theorem` | `DPTheory.HG06.pdSqrt_transpose` |
| L534 | `theorem` | `DPTheory.HG06.pdSqrt_isHermitian` |
| L538 | `theorem` | `DPTheory.HG06.pdInvSqrt_transpose` |
| L543 | `theorem` | `DPTheory.HG06.pdInvSqrt_isHermitian` |
| L547 | `theorem` | `DPTheory.HG06.pdSqrt_mul_self` |
| L565 | `theorem` | `DPTheory.HG06.pdSqrt_mul_pdInvSqrt` |
| L588 | `theorem` | `DPTheory.HG06.pdInvSqrt_mul_pdSqrt` |
| L594 | `theorem` | `DPTheory.HG06.pdInvSqrt_mul_self` |
| L607 | `theorem` | `DPTheory.HG06.pdInvSqrt_mul_G_mul_pdInvSqrt` |
| L615 | `theorem` | `DPTheory.HG06.pdSqrt_isUnit` |
| L619 | `theorem` | `DPTheory.HG06.pdInvSqrt_isUnit` |
| L623 | `theorem` | `DPTheory.HG06.pdInvSqrt_posDef` |
| L656 | `theorem` | `DPTheory.HG06.quadForm_pdSqrt_eq_sqNorm` |
| L663 | `theorem` | `DPTheory.HG06.quadForm_inv_eq_sqNorm_pdInvSqrt` |
| L670 | `theorem` | `DPTheory.HG06.gNorm_eq_eucNorm_pdSqrt` |
| L675 | `theorem` | `DPTheory.HG06.gNorm_inv_eq_eucNorm_pdInvSqrt` |
| L680 | `theorem` | `DPTheory.HG06.gNorm_nonneg` |
| L683 | `theorem` | `DPTheory.HG06.gNorm_sq` |
| L687 | `theorem` | `DPTheory.HG06.gNorm_add_le` |
| L693 | `theorem` | `DPTheory.HG06.gNorm_smul` |
| L697 | `theorem` | `DPTheory.HG06.gNorm_sub_comm` |
| L703 | `theorem` | `DPTheory.HG06.gNorm_inv_add_le` |
| L707 | `theorem` | `DPTheory.HG06.gNorm_inv_sum_le` |
| L720 | `theorem` | `DPTheory.HG06.abs_dotProduct_le_gNorm_inv_mul_gNorm` |
| L737 | `theorem` | `DPTheory.HG06.quadForm_eigenvector_col` |
| L762 | `theorem` | `DPTheory.HG06.psdLe_inv_of_psdLe` |
| L850 | `theorem` | `DPTheory.HG06.outerProd_psdLe_of_leverage` |
| L867 | `theorem` | `DPTheory.HG06.quadForm_inv_le_of_smul_psdLe` |
| L888 | `theorem` | `DPTheory.HG06.nuclearNorm_nonneg` |
| L892 | `theorem` | `DPTheory.HG06.nuclearNorm_weighted_outerProd_sum_le` |
| L933 | `theorem` | `DPTheory.HG06.abs_eigenvalue_le_nuclearNorm` |
| L937 | `theorem` | `DPTheory.HG06.abs_quadForm_le_nuclearNorm` |
| L965 | `theorem` | `DPTheory.HG06.nuclearNorm_congr` |
| L970 | `theorem` | `DPTheory.HG06.abs_log_one_add_le` |
| L1001 | `theorem` | `DPTheory.HG06.gramSet_isHermitian` |
| L1005 | `theorem` | `DPTheory.HG06.gramSet_posSemidef` |
| L1013 | `theorem` | `DPTheory.HG06.gramSet_mono` |
| L1022 | `theorem` | `DPTheory.HG06.gramSet_congr` |
| L1027 | `theorem` | `DPTheory.HG06.gramSet_insert_of_not_mem` |
| L1032 | `theorem` | `DPTheory.HG06.gramSet_erase_add` |
| L1045 | `theorem` | `DPTheory.HG06.leverage_anti_subset` |
| L1055 | `theorem` | `DPTheory.HG06.isFeasible_union` |
| L1064 | `theorem` | `DPTheory.HG06.isFeasible_mono_thresh` |
| L1073 | `theorem` | `DPTheory.HG06.subset_greatestFeasible` |
| L1080 | `theorem` | `DPTheory.HG06.greatestFeasible_isFeasible` |
| L1105 | `theorem` | `DPTheory.HG06.greatestFeasible_eq_empty_of_not_exists` |
| L1114 | `theorem` | `DPTheory.HG06.greatestFeasible_isFeasible_of_nonempty` |
| L1121 | `theorem` | `DPTheory.HG06.greatestFeasible_mono` |
| L1136 | `def` | `DPTheory.HG06.peelLoopFuel` |
| L1148 | `def` | `DPTheory.HG06.peelLoop` |
| L1153 | `theorem` | `DPTheory.HG06.peelLoopFuel_eq_greatestFeasible` |
| L1200 | `theorem` | `DPTheory.HG06.peelLoop_eq_greatestFeasible` |
| L1213 | `theorem` | `DPTheory.HG06.thresh_pos` |
| L1216 | `theorem` | `DPTheory.HG06.thresh_lt_one` |
| L1220 | `theorem` | `DPTheory.HG06.thresh_mono` |
| L1226 | `theorem` | `DPTheory.HG06.thresh_shift_identity` |
| L1237 | `theorem` | `DPTheory.HG06.thresh_le_quarter_ell` |
| L1250 | `theorem` | `DPTheory.HG06.denom_gt_one_of_kl` |
| L1259 | `theorem` | `DPTheory.HG06.greatestFeasible_neighbor_subset` |
| L1320 | `theorem` | `DPTheory.HG06.filterScore_le_k` |
| L1324 | `theorem` | `DPTheory.HG06.filterScore_le_of_le` |
| L1330 | `theorem` | `DPTheory.HG06.filterScore_neighbor_le_add_two` |
| L1362 | `theorem` | `DPTheory.HG06.filterScore_neighbor_diff_le_two` |
| L1377 | `theorem` | `DPTheory.HG06.s1Score_nonneg` |
| L1382 | `theorem` | `DPTheory.HG06.abs_s1Score_sub_le_one` |
| L1405 | `theorem` | `DPTheory.HG06.avgWeight_nonneg` |
| L1411 | `theorem` | `DPTheory.HG06.avgWeight_le_one` |
| L1429 | `theorem` | `DPTheory.HG06.weightedGram_isHermitian` |
| L1433 | `theorem` | `DPTheory.HG06.weightedGram_posSemidef` |
| L1443 | `theorem` | `DPTheory.HG06.greatestFeasible_k_feasible_of_score_lt` |
| L1469 | `theorem` | `DPTheory.HG06.avgWeight_eq_one_of_mem_Sk` |
| L1491 | `theorem` | `DPTheory.HG06.mem_S2k_of_avgWeight_pos` |
| L1520 | `theorem` | `DPTheory.HG06.weightedGram_posDef_and_leverage_le_half` |
| L1600 | `theorem` | `DPTheory.HG06.avgWeight_neighbor_l1_bounds` |
| L1708 | `theorem` | `DPTheory.HG06.weightedGram_neighbor_psd_and_cross_leverage` |
| L1830 | `theorem` | `DPTheory.HG06.weightedGram_nuclearNorm_le` |
| L1976 | `theorem` | `DPTheory.HG06.softMask_nonneg` |
| L1979 | `theorem` | `DPTheory.HG06.softMask_le_one` |
| L1982 | `theorem` | `DPTheory.HG06.softMask_eq_one_of_abs_le` |
| L1987 | `theorem` | `DPTheory.HG06.abs_lt_of_softMask_pos` |
| L1994 | `theorem` | `DPTheory.HG06.softMask_lipschitz` |
| L2021 | `theorem` | `DPTheory.HG06.maskedGram_isHermitian` |
| L2025 | `theorem` | `DPTheory.HG06.maskedGram_posSemidef` |
| L2035 | `theorem` | `DPTheory.HG06.maskedGram_psdLe_weightedGram` |
| L2056 | `theorem` | `DPTheory.HG06.rayleighSet_nonempty` |
| L2067 | `theorem` | `DPTheory.HG06.rayleighSet_bddBelow` |
| L2076 | `theorem` | `DPTheory.HG06.rayleighH_nonneg` |
| L2086 | `theorem` | `DPTheory.HG06.rayleighH_le_one` |
| L2098 | `theorem` | `DPTheory.HG06.rayleighH_mul_quadForm_le` |
| L2111 | `theorem` | `DPTheory.HG06.le_rayleighH_of_forall` |
| L2121 | `theorem` | `DPTheory.HG06.maskedGram_neighbor_diff_psdLe` |
| L2240 | `theorem` | `DPTheory.HG06.rayleighH_neighbor_diff_le` |
| L2337 | `theorem` | `DPTheory.HG06.rayleighH_lipschitz` |
| L2424 | `theorem` | `DPTheory.HG06.abs_clip_le` |
| L2431 | `theorem` | `DPTheory.HG06.clip_eq_of_abs_le` |
| L2436 | `theorem` | `DPTheory.HG06.clip_mono` |
| L2441 | `theorem` | `DPTheory.HG06.clip_lip` |
| L2453 | `theorem` | `DPTheory.HG06.clip_link_secant_nonneg` |
| L2460 | `theorem` | `DPTheory.HG06.clip_link_secant_le_sq` |
| L2471 | `theorem` | `DPTheory.HG06.clip_link_secant_ge_mu` |
| L2490 | `theorem` | `DPTheory.HG06.gradF_eq_sum` |
| L2739 | `theorem` | `DPTheory.HG06.exists_unique_gradF_eq_zero` |
| L2829 | `theorem` | `DPTheory.HG06.gradF_exactMinimizer_eq_zero` |
| L2845 | `theorem` | `DPTheory.HG06.gradF_strong_monotone_ridge` |
| L2892 | `theorem` | `DPTheory.HG06.rayleighH_ge_one_eighth` |
| L2899 | `theorem` | `DPTheory.HG06.self_bounding_gNorm_sq` |
| L2941 | `theorem` | `DPTheory.HG06.gNorm_le_of_self_bounding` |
| L2953 | `theorem` | `DPTheory.HG06.neighbor_gradF_at_b_le` |
| L3106 | `theorem` | `DPTheory.HG06.neighbor_local_strong_monotone` |
| L3217 | `theorem` | `DPTheory.HG06.neighbor_minimizer_trapping` |
| L3444 | `theorem` | `DPTheory.HG06.safetyScore_nonneg` |
| L3598 | `theorem` | `DPTheory.HG06.instIsProbabilityMeasureStdGaussian` |
| L3602 | `theorem` | `DPTheory.HG06.pi_gaussianReal_eq_withDensity` |
| L3654 | `theorem` | `DPTheory.HG06.stdGaussian_eq_withDensity` |
| L3670 | `theorem` | `DPTheory.HG06.stdGaussian_map_orthogonal` |
| L3719 | `theorem` | `DPTheory.HG06.lintegral_exp_quarter_sq_gaussianReal` |
| L3750 | `theorem` | `DPTheory.HG06.lintegral_exp_mul_gaussianReal` |
| L3775 | `theorem` | `DPTheory.HG06.lintegral_exp_linear_stdGaussian` |
| L3801 | `theorem` | `DPTheory.HG06.lintegral_exp_quarter_sqNorm_stdGaussian` |
| L3832 | `theorem` | `DPTheory.HG06.stdGaussian_convex_sq_tail` |
| L3909 | `theorem` | `DPTheory.HG06.stdGaussian_linear_tail` |
| L3975 | `theorem` | `DPTheory.HG06.measurable_gaussianRelease_map` |
| L3980 | `theorem` | `DPTheory.HG06.instIsProbabilityMeasureGaussianRelease` |
| L4443 | `theorem` | `DPTheory.HG06.laplaceTailProb_bounds` |
| L4530 | `theorem` | `DPTheory.HG06.gatePassProb_bounds` |
| L4538 | `theorem` | `DPTheory.HG06.gatePassProb_le_of_le_one` |
| L4580 | `theorem` | `DPTheory.HG06.glmMechanism_isProbabilityMeasure` |
| L4884 | `theorem` | `DPTheory.HG06.solverIter_dist_le` |
| L4916 | `theorem` | `DPTheory.HG06.gNorm_inv_weighted_sum_le` |
| L4980 | `theorem` | `DPTheory.HG06.gNorm_exactMinimizer_le_worst_case` |
| L5036 | `theorem` | `DPTheory.HG06.solverIter_le_inv_n_sq` |
| L5090 | `theorem` | `DPTheory.HG06.gramSet_transformDataset` |
| L5097 | `theorem` | `DPTheory.HG06.posDef_conj_of_det_ne_zero` |
| L5140 | `theorem` | `DPTheory.HG06.leverage_transformDataset` |
| L5163 | `theorem` | `DPTheory.HG06.affine_equivariance` |
| L5270 | `theorem` | `DPTheory.HG06.exactMinimizer_affine_equivariant` |
| L5316 | `theorem` | `DPTheory.HG06.predictionNorm_affine_invariant` |
| L5331 | `theorem` | `DPTheory.HG06.gradF_transformDataset` |
| L5364 | `theorem` | `DPTheory.HG06.solverStep_affine_equivariant` |
| L5393 | `theorem` | `DPTheory.HG06.solverIter_affine_equivariant` |
| L5405 | `theorem` | `DPTheory.HG06.gaussianRelease_map_affine` |
| L5454 | `theorem` | `DPTheory.HG06.glmMechanism_affine_equivariant` |
| L5538 | `theorem` | `DPTheory.HG06.stdGaussian_eucNorm_tail` |
| L6095 | `theorem` | `DPTheory.HG06.headline_sample_rate` |
| L7186 | `theorem` | `DPTheory.HG06.spikedCov_isHermitian` |
| L7190 | `theorem` | `DPTheory.HG06.orthProjector_eigenvalues_zero_or_one` |
| L7228 | `theorem` | `DPTheory.HG06.orthProjector_card_ones` |
| L7244 | `theorem` | `DPTheory.HG06.spikedCov_posDef` |
| L7261 | `theorem` | `DPTheory.HG06.compl_mul_spikedCov_mul_compl` |
| L7273 | `theorem` | `DPTheory.HG06.preconditioner_sandwich_iff` |
| L7706 | `theorem` | `DPTheory.HG06.preconditioner_to_projector_overlap` |
| L7847 | `theorem` | `DPTheory.HG06.precondSuccess_implies_overlap` |
| L7882 | `theorem` | `DPTheory.HG06.trace_mul_orthProjector_nonneg` |
| L7898 | `theorem` | `DPTheory.HG06.trace_mul_orthProjector_le` |
| L8039 | `def` | `DPTheory.HG06.instMeasurableSpaceMatrixReal` |
| L8043 | `theorem` | `DPTheory.HG06.instBorelSpaceMatrixReal` |
| L8569 | `theorem` | `DPTheory.HG06.logistic_link_satisfies_LinkSpec` |
