# Kernel SpecAudit Ledger: `PureDPNonEuclideanSCO.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/PureDPNonEuclideanSCO.lean` |
| Module | `DPTheory.Papers.PureDPNonEuclideanSCO` |
| SHA-256 | `6455eb6e29232482f37321fd60c8b5f6608442ea6a40e7135a0f95463148946b` |
| Line Count | 5,716 |
| Total Local Kernel Declarations | 499 |
| User-Visible Declarations | 280 (279 public, 1 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 0 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 88 / 88 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 7 |
| Negative-Control / Anti-Gaming Theorems | 3 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (93)

### `DPTheory.PureDPNonEuclideanSCO.scoRisk` (`def`, L146)

```lean
def DPTheory.PureDPNonEuclideanSCO.scoRisk :
{Z : Type u_1} →
  {E : Type u_2} →
    [inst : MeasurableSpace Z] →
      [inst_1 : MeasurableSpace E] →
        {n : ℕ} →
          (Z → E → ℝ) → ((Fin n → Z) → MeasureTheory.Measure E) → MeasureTheory.Measure Z → E → ℝ
:=
fun {Z} {E} [MeasurableSpace Z] [MeasurableSpace E] {n} loss M D u =>
  ∫ (S : Fin n → Z),
    ∫ (z : Z), ∫ (x : E), loss z x ∂M S ∂D -
      ∫ (z : Z), loss z u ∂D ∂MeasureTheory.Measure.pi fun x => D
```

### `DPTheory.PureDPNonEuclideanSCO.regPower` (`def`, L161)

```lean
def DPTheory.PureDPNonEuclideanSCO.regPower :
ℝ → ℕ → ℕ → ℝ
:=
fun p m n => if m ≤ n then 2 else p
```

### `DPTheory.PureDPNonEuclideanSCO.pureBound` (`def`, L164)

```lean
def DPTheory.PureDPNonEuclideanSCO.pureBound :
ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
:=
fun p m D n ε => 4 * D / (n * ε) + 5 * DPTheory.HG08.statRate p m n
```

### `DPTheory.PureDPNonEuclideanSCO.vectorGibbs` (`def`, L167)

```lean
def DPTheory.PureDPNonEuclideanSCO.vectorGibbs :
{Z : Type u_1} →
  {m n : ℕ} → ℝ → ℝ → (Z → (Fin m → ℝ) → ℝ) → (Fin n → Z) → MeasureTheory.Measure (Fin m → ℝ)
:=
fun {Z} {m n} p ε loss S =>
  have l := DPTheory.PureDPNonEuclideanSCO.regPower p m n;
  have R := ↑m ^ (1 / l - 1 / p);
  have N := R * ↑n ^ (-(1 / l));
  have V := fun x =>
    if x ∈ DPTheory.HG08.lpUnitBall m p then
      (∑ i, loss (S i) x) / ↑n + N * DPTheory.HG08.lpNormPow l x / R ^ l
    else 0;
  DPTheory.HG08.gibbsMeasure (DPTheory.HG08.lpBallMeasure m p) (↑n * ε / 4) V
```

### `DPTheory.PureDPNonEuclideanSCO.vectorPure` (`def`, L176)

```lean
def DPTheory.PureDPNonEuclideanSCO.vectorPure :
{Z : Type u_1} →
  {m n : ℕ} → ℝ → ℝ → (Z → (Fin m → ℝ) → ℝ) → (Fin n → Z) → MeasureTheory.Measure (Fin m → ℝ)
:=
fun {Z} {m n} p ε loss S =>
  if DPTheory.PureDPNonEuclideanSCO.pureBound p (↑m) (↑m) (↑n) ε ≤ 1 then
    DPTheory.PureDPNonEuclideanSCO.vectorGibbs p ε loss S
  else MeasureTheory.Measure.dirac 0
```

### `DPTheory.PureDPNonEuclideanSCO.schattenGibbs` (`def`, L222)

```lean
def DPTheory.PureDPNonEuclideanSCO.schattenGibbs :
{Z : Type u_1} →
  {m b n : ℕ} →
    ℝ →
      ℝ →
        (Z → Matrix (Fin m) (Fin b) ℝ → ℝ) →
          (Fin n → Z) → MeasureTheory.Measure (Matrix (Fin m) (Fin b) ℝ)
:=
fun {Z} {m b n} p ε loss S =>
  have l := DPTheory.PureDPNonEuclideanSCO.regPower p m n;
  have R := ↑m ^ (1 / l - 1 / p);
  have N := R * ↑n ^ (-(1 / l));
  have V := fun x =>
    if x ∈ DPTheory.HG08.matUnitBallVec m b p then
      (∑ i, loss (S i) (DPTheory.HG08.vecToMat x)) / ↑n +
        N * DPTheory.HG08.schattenNormPow l (DPTheory.HG08.vecToMat x) / R ^ l
    else 0;
  DPTheory.HG08.matGibbsMeasure m b p (↑n * ε / 4) V
```

### `DPTheory.PureDPNonEuclideanSCO.schattenPure` (`def`, L231)

```lean
def DPTheory.PureDPNonEuclideanSCO.schattenPure :
{Z : Type u_1} →
  {m b n : ℕ} →
    ℝ →
      ℝ →
        (Z → Matrix (Fin m) (Fin b) ℝ → ℝ) →
          (Fin n → Z) → MeasureTheory.Measure (Matrix (Fin m) (Fin b) ℝ)
:=
fun {Z} {m b n} p ε loss S =>
  if DPTheory.PureDPNonEuclideanSCO.pureBound p (↑m) (↑(m * b)) (↑n) ε ≤ 1 then
    DPTheory.PureDPNonEuclideanSCO.schattenGibbs p ε loss S
  else MeasureTheory.Measure.dirac 0
```

### `DPTheory.PureDPNonEuclideanSCO.pureRate` (`def`, L292)

```lean
def DPTheory.PureDPNonEuclideanSCO.pureRate :
ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
:=
fun p m D n ε => min 1 (DPTheory.HG08.statRate p m n + min 1 (D / (n * ε)))
```

### `DPTheory.PureDPNonEuclideanSCO.divergence` (`def`, L416)

```lean
def DPTheory.PureDPNonEuclideanSCO.divergence :
{E : Type u_1} → (E → ℝ) → (E → ℝ) → E → E → ℝ
:=
fun {E} φ a x y => φ x - φ y - (a x - a y)
```

### `DPTheory.PureDPNonEuclideanSCO.PowerMidpoint` (`def`, L420)

```lean
def DPTheory.PureDPNonEuclideanSCO.PowerMidpoint :
{E : Type u_1} → [inst : AddCommGroup E] → [Module ℝ E] → ℝ → (E → ℝ) → (E → ℝ) → Prop
:=
fun {E} [AddCommGroup E] [Module ℝ E] p ρ φ =>
  ∀ (x y : E), φ ((1 / 2) • (x + y)) ≤ (φ x + φ y) / 2 - (ρ (x - y) / 2) ^ p / p
```

### `DPTheory.PureDPNonEuclideanSCO.vertexScore` (`def`, L509)

```lean
def DPTheory.PureDPNonEuclideanSCO.vertexScore :
{Z : Type u_1} → {d n : ℕ} → (Fin d → Z → ℝ) → (Fin n → Z) → Fin d → ℝ
:=
fun {Z} {d n} f S j => -∑ i, f j (S i)
```

### `DPTheory.PureDPNonEuclideanSCO.vertexGibbs` (`def`, L514)

```lean
def DPTheory.PureDPNonEuclideanSCO.vertexGibbs :
{Z : Type u_1} →
  {d n : ℕ} → [NeZero d] → ℝ → (Fin d → Z → ℝ) → (Fin n → Z) → MeasureTheory.Measure (Fin d)
:=
fun {Z} {d n} [NeZero d] ε f S =>
  (DPTheory.expMechPMF (DPTheory.PureDPNonEuclideanSCO.vertexScore f) 2 ε S).toMeasure
```

### `DPTheory.PureDPNonEuclideanSCO.vertexRisk` (`def`, L608)

```lean
def DPTheory.PureDPNonEuclideanSCO.vertexRisk :
{Z : Type u_1} →
  {d : ℕ} →
    [NeZero d] →
      [inst : MeasurableSpace Z] → ℝ → (Fin d → Z → ℝ) → MeasureTheory.Measure Z → Fin d → ℕ → ℝ
:=
fun {Z} {d} [NeZero d] [MeasurableSpace Z] ε f D u n =>
  ∫ (S : Fin n → Z),
    ∫ (j : Fin d),
      ∫ (z : Z),
        f j z -
          f u
            z ∂D ∂DPTheory.PureDPNonEuclideanSCO.vertexGibbs ε f
        S ∂MeasureTheory.Measure.pi fun x => D
```

### `DPTheory.PureDPNonEuclideanSCO.endpoint` (`def`, L755)

```lean
def DPTheory.PureDPNonEuclideanSCO.endpoint :
Bool → ℝ
:=
fun b => if b = true then 1 else -1
```

### `DPTheory.PureDPNonEuclideanSCO.signFeature` (`def`, L793)

```lean
def DPTheory.PureDPNonEuclideanSCO.signFeature :
Bool → Fin 4 → ℝ
:=
fun b => DPTheory.PureDPNonEuclideanSCO.endpoint b • DPTheory.HG08.stdBasisVec 4 0
```

### `DPTheory.PureDPNonEuclideanSCO.signLoss` (`def`, L794)

```lean
def DPTheory.PureDPNonEuclideanSCO.signLoss :
Bool → (Fin 4 → ℝ) → ℝ
:=
fun b => DPTheory.HG08.linLoss (DPTheory.PureDPNonEuclideanSCO.signFeature b)
```

### `DPTheory.PureDPNonEuclideanSCO.activeCount` (`def`, L904)

```lean
def DPTheory.PureDPNonEuclideanSCO.activeCount :
{n : ℕ} → (Fin n → Bool) → ℝ
:=
fun {n} S => ∑ i, if S i = true then 1 else 0
```

### `DPTheory.PureDPNonEuclideanSCO.activation` (`def`, L907)

```lean
def DPTheory.PureDPNonEuclideanSCO.activation :
↑(Set.Icc 0 1) → (n : ℕ) → MeasureTheory.Measure (Fin n → Bool)
:=
fun γ n => MeasureTheory.Measure.pi fun x => ProbabilityTheory.bernoulliMeasure true false γ
```

### `DPTheory.PureDPNonEuclideanSCO.activeData` (`def`, L928)

```lean
def DPTheory.PureDPNonEuclideanSCO.activeData :
{E : Type u_1} → {n : ℕ} → E → (Fin n → Bool) → Fin n → Option E
:=
fun {E} {n} v S i => if S i = true then some v else none
```

### `DPTheory.PureDPNonEuclideanSCO.rareRisk` (`def`, L972)

```lean
def DPTheory.PureDPNonEuclideanSCO.rareRisk :
{E : Type u_1} →
  [NormedAddCommGroup E] →
    [inst : MeasurableSpace E] →
      {n : ℕ} → ((Fin n → Option E) → MeasureTheory.Measure E) → ↑(Set.Icc 0 1) → E → ℝ
:=
fun {E} [NormedAddCommGroup E] [MeasurableSpace E] {n} M γ v =>
  ∫ (S : Fin n → Bool),
    ∫ (x : E),
      ↑γ *
        dist x
          v ∂M
        (DPTheory.PureDPNonEuclideanSCO.activeData v
          S) ∂DPTheory.PureDPNonEuclideanSCO.activation γ n
```

### `DPTheory.PureDPNonEuclideanSCO.Taxicab` (`abbrev`, L1052)

```lean
abbrev DPTheory.PureDPNonEuclideanSCO.Taxicab :
ℕ → Type
:=
fun m => PiLp 1 fun x => ℝ
```

### `DPTheory.PureDPNonEuclideanSCO.Faces` (`abbrev`, L1053)

```lean
abbrev DPTheory.PureDPNonEuclideanSCO.Faces :
ℕ → ℕ → Type
:=
fun m r => Fin m ⊕ Fin m ⊕ Fin r
```

### `DPTheory.PureDPNonEuclideanSCO.simplex` (`def`, L1057)

```lean
def DPTheory.PureDPNonEuclideanSCO.simplex :
(m r : ℕ) → Set (DPTheory.PureDPNonEuclideanSCO.Faces m r → ℝ)
:=
fun m r => {x | (∀ (i : DPTheory.PureDPNonEuclideanSCO.Faces m r), 0 ≤ x i) ∧ ∑ i, x i = 1}
```

### `DPTheory.PureDPNonEuclideanSCO.signedProjection` (`def`, L1060)

```lean
def DPTheory.PureDPNonEuclideanSCO.signedProjection :
{m r : ℕ} →
  (DPTheory.PureDPNonEuclideanSCO.Faces m r → ℝ) → DPTheory.PureDPNonEuclideanSCO.Taxicab m
:=
fun {m r} x => WithLp.toLp 1 fun i => x (Sum.inl i) - x (Sum.inr (Sum.inl i))
```

### `DPTheory.PureDPNonEuclideanSCO.projectedLoss` (`def`, L1110)

```lean
def DPTheory.PureDPNonEuclideanSCO.projectedLoss :
{m r : ℕ} →
  DPTheory.PureDPNonEuclideanSCO.Taxicab m → (DPTheory.PureDPNonEuclideanSCO.Faces m r → ℝ) → ℝ
:=
fun {m r} v x => dist (DPTheory.PureDPNonEuclideanSCO.signedProjection x) v
```

### `DPTheory.PureDPNonEuclideanSCO.BodyGibbs.Body` (`structure`, L1174)

```lean
structure DPTheory.PureDPNonEuclideanSCO.BodyGibbs.Body : ℕ → Type where
  .K : {d : ℕ} → DPTheory.PureDPNonEuclideanSCO.BodyGibbs.Body d → Set (Fin d → ℝ)
  .compact : ∀ {d : ℕ} (self : DPTheory.PureDPNonEuclideanSCO.BodyGibbs.Body d), IsCompact self.K
  .convex : ∀ {d : ℕ} (self : DPTheory.PureDPNonEuclideanSCO.BodyGibbs.Body d), Convex ℝ self.K
  .zero : ∀ {d : ℕ} (self : DPTheory.PureDPNonEuclideanSCO.BodyGibbs.Body d), 0 ∈ self.K
  .vol : ∀ {d : ℕ} (self : DPTheory.PureDPNonEuclideanSCO.BodyGibbs.Body d), MeasureTheory.volume self.K ≠ 0
  .box : ∀ {d : ℕ} (self : DPTheory.PureDPNonEuclideanSCO.BodyGibbs.Body d),
  ∀ x ∈ self.K, ∀ (i : Fin d), |x i| ≤ 1
  .ρ : {d : ℕ} → DPTheory.PureDPNonEuclideanSCO.BodyGibbs.Body d → (Fin d → ℝ) → ℝ
  .nn : ∀ {d : ℕ} (self : DPTheory.PureDPNonEuclideanSCO.BodyGibbs.Body d) (x : Fin d → ℝ), 0 ≤ self.ρ x
  .radius : ∀ {d : ℕ} (self : DPTheory.PureDPNonEuclideanSCO.BodyGibbs.Body d), ∀ x ∈ self.K, self.ρ x ≤ 2
```

### `DPTheory.PureDPNonEuclideanSCO.BodyGibbs.base` (`def`, L1187)

```lean
def DPTheory.PureDPNonEuclideanSCO.BodyGibbs.base :
{d : ℕ} → DPTheory.PureDPNonEuclideanSCO.BodyGibbs.Body d → MeasureTheory.Measure (Fin d → ℝ)
:=
fun {d} body => MeasureTheory.volume.restrict body.K
```

### `DPTheory.PureDPNonEuclideanSCO.BodyGibbs.moment` (`def`, L1404)

```lean
def DPTheory.PureDPNonEuclideanSCO.BodyGibbs.moment :
{d : ℕ} → DPTheory.PureDPNonEuclideanSCO.BodyGibbs.Body d → ℝ → ℝ → ℝ → ((Fin d → ℝ) → ℝ) → Prop
:=
fun {d} body k s κ V =>
  have π := DPTheory.HG08.gibbsMeasure (DPTheory.PureDPNonEuclideanSCO.BodyGibbs.base body) k V;
  ∀ (g : (Fin d → ℝ) → ℝ),
    Measurable g →
      (∀ (x y : Fin d → ℝ), x ∈ body.K → y ∈ body.K → |g x - g y| ≤ body.ρ (x - y)) →
        ∀ (t : ℝ),
          Real.log (∫ (x : Fin d → ℝ), Real.exp (t * (g x - ∫ (y : Fin d → ℝ), g y ∂π)) ∂π) ≤
            |t| ^ DPTheory.HG08.dualExp s /
              (DPTheory.HG08.dualExp s * (2 * s * κ) ^ (DPTheory.HG08.dualExp s - 1))
```

### `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.entropy` (`def`, L2260)

```lean
def DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.entropy :
{d : ℕ} → (Fin d → ℝ) → ℝ
:=
fun {d} x => Real.log ↑d + ∑ i, x i * Real.log (x i)
```

### `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.chart` (`def`, L2290)

```lean
def DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.chart :
(d : ℕ) → Set (Fin d → ℝ)
:=
fun d => {x | (∀ (i : Fin d), 0 ≤ x i) ∧ ∑ i, x i ≤ 1}
```

### `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.complete` (`def`, L2292)

```lean
def DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.complete :
{d : ℕ} → (Fin d → ℝ) → Fin (d + 1) → ℝ
:=
fun {d} x => Fin.cons (1 - ∑ i, x i) x
```

### `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.gauge` (`def`, L2303)

```lean
def DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.gauge :
{d : ℕ} → (Fin d → ℝ) → ℝ
:=
fun {d} x => |∑ i, x i| + ∑ i, |x i|
```

### `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.simplexBody` (`def`, L2346)

```lean
def DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.simplexBody :
(d : ℕ) → DPTheory.PureDPNonEuclideanSCO.BodyGibbs.Body d
:=
fun d =>
  { K := DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.chart d, compact := ⋯, convex := ⋯,
    zero := ⋯, vol := ⋯, box := ⋯, ρ := DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.gauge,
    nn := ⋯, radius := ⋯ }
```

### `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.budget` (`def`, L2389)

```lean
def DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.budget :
ℕ → ℕ → ℝ
:=
fun d n => 2 * √2 * √(Real.log ↑(d + 1) / ↑n)
```

### `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.penalty` (`def`, L2391)

```lean
def DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.penalty :
(d : ℕ) → ℕ → (Fin d → ℝ) → ℝ
:=
fun d n x =>
  DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.budget d n / Real.log ↑(d + 1) *
    DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.entropy
      (DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.complete x)
```

### `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.entropyGibbs` (`def`, L2431)

```lean
def DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.entropyGibbs :
{d : ℕ} →
  {Z : Type u_1} →
    {n : ℕ} → ℝ → (Z → (Fin d → ℝ) → ℝ) → (Fin n → Z) → MeasureTheory.Measure (Fin d → ℝ)
:=
fun {d} {Z} {n} ε loss S =>
  if 4 * ↑d / (↑n * ε) + 2 * DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.budget d n ≤ 2 then
    DPTheory.HG08.gibbsMeasure
      (DPTheory.PureDPNonEuclideanSCO.BodyGibbs.base
        (DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.simplexBody d))
      (↑n * ε / 4) fun x =>
      if x ∈ (DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.simplexBody d).K then
        (∑ i, loss (S i) x) / ↑n + DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.penalty d n x
      else 0
  else MeasureTheory.Measure.dirac 0
```

### `DPTheory.PureDPNonEuclideanSCO.Spectral.gauge` (`def`, L2505)

```lean
def DPTheory.PureDPNonEuclideanSCO.Spectral.gauge :
{m : ℕ} → ℝ → (Fin m → ℝ) → ℝ
:=
fun {m} p x => if p = 0 then DPTheory.HG08.linfNorm x else DPTheory.HG08.lpNorm p x
```

### `DPTheory.PureDPNonEuclideanSCO.Spectral.Valid` (`def`, L2510)

```lean
def DPTheory.PureDPNonEuclideanSCO.Spectral.Valid :
ℝ → Prop
:=
fun p => p = 0 ∨ 1 ≤ p
```

### `DPTheory.PureDPNonEuclideanSCO.Spectral.inflation` (`def`, L2517)

```lean
def DPTheory.PureDPNonEuclideanSCO.Spectral.inflation :
ℕ → ℝ → ℝ → ℝ
:=
fun m p r => ↑m ^ max (1 / p - 1 / r) 0
```

### `DPTheory.PureDPNonEuclideanSCO.Spectral.Geometry` (`structure`, L2553)

```lean
structure DPTheory.PureDPNonEuclideanSCO.Spectral.Geometry : ℕ → ℕ → Type where
  .σ : {d m : ℕ} → DPTheory.PureDPNonEuclideanSCO.Spectral.Geometry d m → (Fin d → ℝ) → Fin m → ℝ
  .cont : ∀ {d m : ℕ} (self : DPTheory.PureDPNonEuclideanSCO.Spectral.Geometry d m) (p : ℝ),
  DPTheory.PureDPNonEuclideanSCO.Spectral.Valid p →
    Continuous fun x => DPTheory.PureDPNonEuclideanSCO.Spectral.gauge p (self.σ x)
  .zero : ∀ {d m : ℕ} (self : DPTheory.PureDPNonEuclideanSCO.Spectral.Geometry d m) (p : ℝ),
  DPTheory.PureDPNonEuclideanSCO.Spectral.Valid p →
    DPTheory.PureDPNonEuclideanSCO.Spectral.gauge p (self.σ 0) = 0
  .coord : ∀ {d m : ℕ} (self : DPTheory.PureDPNonEuclideanSCO.Spectral.Geometry d m) (x : Fin d → ℝ)
  (i : Fin d), |x i| ≤ DPTheory.HG08.linfNorm (self.σ x)
  .add : ∀ {d m : ℕ} (self : DPTheory.PureDPNonEuclideanSCO.Spectral.Geometry d m) (p : ℝ),
  DPTheory.PureDPNonEuclideanSCO.Spectral.Valid p →
    ∀ (x y : Fin d → ℝ),
      DPTheory.PureDPNonEuclideanSCO.Spectral.gauge p (self.σ (x + y)) ≤
        DPTheory.PureDPNonEuclideanSCO.Spectral.gauge p (self.σ x) +
          DPTheory.PureDPNonEuclideanSCO.Spectral.gauge p (self.σ y)
  .scale : ∀ {d m : ℕ} (self : DPTheory.PureDPNonEuclideanSCO.Spectral.Geometry d m) (p : ℝ),
  DPTheory.PureDPNonEuclideanSCO.Spectral.Valid p →
    ∀ (a : ℝ) (x : Fin d → ℝ),
      DPTheory.PureDPNonEuclideanSCO.Spectral.gauge p (self.σ (a • x)) =
        |a| * DPTheory.PureDPNonEuclideanSCO.Spectral.gauge p (self.σ x)
  .power : ∀ {d m : ℕ} (self : DPTheory.PureDPNonEuclideanSCO.Spectral.Geometry d m) (p : ℝ),
  2 ≤ p →
    ∀ (x y : Fin d → ℝ),
      let h := fun z => DPTheory.PureDPNonEuclideanSCO.Spectral.gauge p (self.σ z) ^ p;
      h ((1 / 2) • (x + y)) ≤ (h x + h y) / 2 - 1 / 2 ^ p * h (x - y)
  .mid : ∀ {d m : ℕ} (self : DPTheory.PureDPNonEuclideanSCO.Spectral.Geometry d m) (v : ℕ),
  Even v →
    2 ≤ v →
      ∀ (x y : Fin d → ℝ),
        let h := fun z => DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp ↑v) (self.σ z) ^ 2;
        h ((1 / 2) • (x + y)) + 1 / (4 * (↑v - 1)) * h (x - y) ≤ (h x + h y) / 2
```

### `DPTheory.PureDPNonEuclideanSCO.Spectral.vector` (`def`, L2569)

```lean
def DPTheory.PureDPNonEuclideanSCO.Spectral.vector :
(m : ℕ) → DPTheory.PureDPNonEuclideanSCO.Spectral.Geometry m m
:=
fun m => { σ := id, cont := ⋯, zero := ⋯, coord := ⋯, add := ⋯, scale := ⋯, power := ⋯, mid := ⋯ }
```

### `DPTheory.PureDPNonEuclideanSCO.Spectral.rectangular` (`def`, L2634)

```lean
def DPTheory.PureDPNonEuclideanSCO.Spectral.rectangular :
(m b : ℕ) → DPTheory.PureDPNonEuclideanSCO.Spectral.Geometry (m * b) m
:=
fun m b =>
  { σ := fun x => DPTheory.HG08.singularVal (DPTheory.HG08.vecToMat x), cont := ⋯, zero := ⋯,
    coord := ⋯, add := ⋯, scale := ⋯, power := ⋯, mid := ⋯ }
```

### `DPTheory.PureDPNonEuclideanSCO.Spectral.ball` (`def`, L2696)

```lean
def DPTheory.PureDPNonEuclideanSCO.Spectral.ball :
{d m : ℕ} →
  DPTheory.PureDPNonEuclideanSCO.Spectral.Geometry d m →
    {p : ℝ} →
      DPTheory.PureDPNonEuclideanSCO.Spectral.Valid p →
        DPTheory.PureDPNonEuclideanSCO.BodyGibbs.Body d
:=
fun {d m} G {p} hp =>
  { K := {x | DPTheory.PureDPNonEuclideanSCO.Spectral.gauge p (G.σ x) ≤ 1}, compact := ⋯,
    convex := ⋯, zero := ⋯, vol := ⋯, box := ⋯,
    ρ := fun x => DPTheory.PureDPNonEuclideanSCO.Spectral.gauge p (G.σ x), nn := ⋯, radius := ⋯ }
```

### `DPTheory.PureDPNonEuclideanSCO.Spectral.quadCost` (`def`, L2730)

```lean
def DPTheory.PureDPNonEuclideanSCO.Spectral.quadCost :
ℕ → ℕ → ℕ → ℝ → ℝ
:=
fun m n v p =>
  2 * DPTheory.PureDPNonEuclideanSCO.Spectral.inflation m p (DPTheory.HG08.dualExp ↑v) *
      DPTheory.PureDPNonEuclideanSCO.Spectral.inflation m (DPTheory.HG08.dualExp ↑v) p *
    √((↑v - 1) / ↑n)
```

### `DPTheory.PureDPNonEuclideanSCO.Spectral.quadratic` (`def`, L2734)

```lean
def DPTheory.PureDPNonEuclideanSCO.Spectral.quadratic :
{d m : ℕ} → DPTheory.PureDPNonEuclideanSCO.Spectral.Geometry d m → ℕ → ℕ → ℝ → (Fin d → ℝ) → ℝ
:=
fun {d m} G n v p x =>
  DPTheory.PureDPNonEuclideanSCO.Spectral.quadCost m n v p /
      DPTheory.PureDPNonEuclideanSCO.Spectral.inflation m (DPTheory.HG08.dualExp ↑v) p ^ 2 *
    DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp ↑v) (G.σ x) ^ 2
```

### `DPTheory.PureDPNonEuclideanSCO.Spectral.powerCost` (`def`, L2807)

```lean
def DPTheory.PureDPNonEuclideanSCO.Spectral.powerCost :
ℕ → ℝ → ℝ
:=
fun n p => 2 * ↑n ^ (-(1 / p))
```

### `DPTheory.PureDPNonEuclideanSCO.Spectral.Guarantee` (`def`, L2855)

```lean
def DPTheory.PureDPNonEuclideanSCO.Spectral.Guarantee :
{d : ℕ} →
  {Z : Type u_1} →
    [MeasurableSpace Z] →
      [DecidableEq Z] →
        DPTheory.PureDPNonEuclideanSCO.BodyGibbs.Body d → ℕ → ℝ → ℝ → (Z → (Fin d → ℝ) → ℝ) → Prop
:=
fun {d} {Z} [MeasurableSpace Z] [DecidableEq Z] B n ε cost loss =>
  ∃ M,
    DPTheory.ProbPureDP M DPTheory.HammingAdj ε ∧
      (∀ (S : Fin n → Z), ∀ᵐ (x : Fin d → ℝ) ∂M S, x ∈ B.K) ∧
        ∀ (D : MeasureTheory.Measure Z),
          MeasureTheory.IsProbabilityMeasure D →
            ∀ u ∈ B.K,
              DPTheory.PureDPNonEuclideanSCO.scoRisk loss M D u ≤
                min 1 (4 * ↑d / (↑n * ε) + 2 * cost)
```

### `DPTheory.PureDPNonEuclideanSCO.Spectral.Admissible` (`def`, L2861)

```lean
def DPTheory.PureDPNonEuclideanSCO.Spectral.Admissible :
{d : ℕ} →
  {Z : Type u_1} →
    [MeasurableSpace Z] →
      DPTheory.PureDPNonEuclideanSCO.BodyGibbs.Body d → (Z → (Fin d → ℝ) → ℝ) → Prop
:=
fun {d} {Z} [MeasurableSpace Z] B loss =>
  Measurable (Function.uncurry loss) ∧
    (∀ (z : Z), loss z 0 = 0) ∧
      (∀ (z : Z), ConvexOn ℝ B.K (loss z)) ∧
        ∀ (z : Z) (x y : Fin d → ℝ), x ∈ B.K → y ∈ B.K → |loss z x - loss z y| ≤ B.ρ (x - y)
```

### `DPTheory.PureDPNonEuclideanSCO.Signs.fair` (`def`, L2956)

```lean
def DPTheory.PureDPNonEuclideanSCO.Signs.fair :
↑(Set.Icc 0 1)
:=
⟨1 / 2, DPTheory.PureDPNonEuclideanSCO.Signs.fair._proof_1⟩
```

### `DPTheory.PureDPNonEuclideanSCO.Signs.coin` (`def`, L2958)

```lean
def DPTheory.PureDPNonEuclideanSCO.Signs.coin :
↑(Set.Icc 0 1) → MeasureTheory.Measure Bool
:=
fun p => ProbabilityTheory.bernoulliMeasure true false p
```

### `DPTheory.PureDPNonEuclideanSCO.Signs.Row` (`abbrev`, L2962)

```lean
abbrev DPTheory.PureDPNonEuclideanSCO.Signs.Row :
ℕ → Type
:=
fun m => Fin m → Bool
```

### `DPTheory.PureDPNonEuclideanSCO.Signs.bias` (`def`, L2964)

```lean
def DPTheory.PureDPNonEuclideanSCO.Signs.bias :
ℕ → ℕ → ℝ
:=
fun m n => min (1 / 2) √(Real.log ↑m / (2 * ↑n))
```

### `DPTheory.PureDPNonEuclideanSCO.Signs.coins` (`def`, L2968)

```lean
def DPTheory.PureDPNonEuclideanSCO.Signs.coins :
{m : ℕ} → ℕ → Fin m → Fin m → ↑(Set.Icc 0 1)
:=
fun {m} n j i =>
  if i = j then ⟨(1 + DPTheory.PureDPNonEuclideanSCO.Signs.bias m n) / 2, ⋯⟩
  else DPTheory.PureDPNonEuclideanSCO.Signs.fair
```

### `DPTheory.PureDPNonEuclideanSCO.Signs.pop` (`def`, L2973)

```lean
def DPTheory.PureDPNonEuclideanSCO.Signs.pop :
{m : ℕ} → ℕ → Fin m → MeasureTheory.Measure (DPTheory.PureDPNonEuclideanSCO.Signs.Row m)
:=
fun {m} n j =>
  MeasureTheory.Measure.pi fun i =>
    DPTheory.PureDPNonEuclideanSCO.Signs.coin (DPTheory.PureDPNonEuclideanSCO.Signs.coins n j i)
```

### `DPTheory.PureDPNonEuclideanSCO.Signs.nullPop` (`def`, L2975)

```lean
def DPTheory.PureDPNonEuclideanSCO.Signs.nullPop :
(m : ℕ) → MeasureTheory.Measure (DPTheory.PureDPNonEuclideanSCO.Signs.Row m)
:=
fun m =>
  MeasureTheory.Measure.pi fun x =>
    DPTheory.PureDPNonEuclideanSCO.Signs.coin DPTheory.PureDPNonEuclideanSCO.Signs.fair
```

### `DPTheory.PureDPNonEuclideanSCO.Signs.ratio` (`def`, L2996)

```lean
def DPTheory.PureDPNonEuclideanSCO.Signs.ratio :
{m : ℕ} → ℕ → Fin m → DPTheory.PureDPNonEuclideanSCO.Signs.Row m → ℝ
:=
fun {m} n j z =>
  1 + DPTheory.PureDPNonEuclideanSCO.Signs.bias m n * DPTheory.PureDPNonEuclideanSCO.endpoint (z j)
```

### `DPTheory.PureDPNonEuclideanSCO.Signs.likelihood` (`def`, L3024)

```lean
def DPTheory.PureDPNonEuclideanSCO.Signs.likelihood :
{m n : ℕ} → Fin m → (Fin n → DPTheory.PureDPNonEuclideanSCO.Signs.Row m) → ℝ
:=
fun {m n} j S => ∏ i, DPTheory.PureDPNonEuclideanSCO.Signs.ratio n j (S i)
```

### `DPTheory.PureDPNonEuclideanSCO.Signs.iid` (`def`, L3026)

```lean
def DPTheory.PureDPNonEuclideanSCO.Signs.iid :
{m : ℕ} →
  (n : ℕ) →
    MeasureTheory.Measure (DPTheory.PureDPNonEuclideanSCO.Signs.Row m) →
      MeasureTheory.Measure (Fin n → DPTheory.PureDPNonEuclideanSCO.Signs.Row m)
:=
fun {m} n D => MeasureTheory.Measure.pi fun x => D
```

### `DPTheory.PureDPNonEuclideanSCO.Signs.score` (`def`, L3063)

```lean
def DPTheory.PureDPNonEuclideanSCO.Signs.score :
{m : ℕ} → {E : Type u_1} → (E → Fin m → ℝ) → DPTheory.PureDPNonEuclideanSCO.Signs.Row m → E → ℝ
:=
fun {m} {E} π z x => -∑ i, DPTheory.PureDPNonEuclideanSCO.endpoint (z i) * π x i
```

### `DPTheory.PureDPNonEuclideanSCO.Signs.restrictCoords` (`def`, L3173)

```lean
def DPTheory.PureDPNonEuclideanSCO.Signs.restrictCoords :
{m d : ℕ} → (Fin m ↪ Fin d) → (Fin d → ℝ) → Fin m → ℝ
:=
fun {m d} e x i => x (e i)
```

### `DPTheory.PureDPNonEuclideanSCO.Signs.factor` (`def`, L3182)

```lean
def DPTheory.PureDPNonEuclideanSCO.Signs.factor :
ℕ → ℝ → ℝ
:=
fun m p => (↑m ^ (1 - 1 / p))⁻¹
```

### `DPTheory.PureDPNonEuclideanSCO.Signs.scaledScore` (`def`, L3184)

```lean
def DPTheory.PureDPNonEuclideanSCO.Signs.scaledScore :
{m : ℕ} → {E : Type u_1} → ℝ → (E → Fin m → ℝ) → DPTheory.PureDPNonEuclideanSCO.Signs.Row m → E → ℝ
:=
fun {m} {E} p π z x =>
  DPTheory.PureDPNonEuclideanSCO.Signs.factor m p * DPTheory.PureDPNonEuclideanSCO.Signs.score π z x
```

### `DPTheory.PureDPNonEuclideanSCO.SmallPower.cost` (`def`, L3422)

```lean
def DPTheory.PureDPNonEuclideanSCO.SmallPower.cost :
ℕ → ℕ → ℝ → ℝ → ℝ
:=
fun d n p r => 4 * ↑d ^ (1 / p - 1 / r) / √(↑n * r * (r - 1))
```

### `DPTheory.PureDPNonEuclideanSCO.PrivateMirror.transcriptScore` (`def`, L3486)

```lean
def DPTheory.PureDPNonEuclideanSCO.PrivateMirror.transcriptScore :
{Z : Type u_1} → {n k : ℕ} → (Z → Fin k → ℝ) → (Fin n → Z) → (Fin n → Fin k) → ℝ
:=
fun {Z} {n k} s S I => ∑ i, s (S i) (I i)
```

### `DPTheory.PureDPNonEuclideanSCO.PrivateMirror.transcript` (`def`, L3491)

```lean
def DPTheory.PureDPNonEuclideanSCO.PrivateMirror.transcript :
{Z : Type u_1} →
  {n k : ℕ} → [NeZero k] → ℝ → (Z → Fin k → ℝ) → (Fin n → Z) → MeasureTheory.Measure (Fin n → Fin k)
:=
fun {Z} {n k} [NeZero k] ε s S =>
  (DPTheory.expMechPMF (DPTheory.PureDPNonEuclideanSCO.PrivateMirror.transcriptScore s) 2 ε
      S).toMeasure
```

### `DPTheory.PureDPNonEuclideanSCO.PrivateMirror.stepObjective` (`def`, L3517)

```lean
def DPTheory.PureDPNonEuclideanSCO.PrivateMirror.stepObjective :
{E : Type u_2} → {k : ℕ} → ℝ → (E → ℝ) → (E → E → ℝ) → (Fin k → E → ℝ) → E → Fin k → E → ℝ
:=
fun {E} {k} η φ a g x i y => η * g i y + DPTheory.PureDPNonEuclideanSCO.divergence φ (a x) y x
```

### `DPTheory.PureDPNonEuclideanSCO.PrivateMirror.step` (`def`, L3521)

```lean
def DPTheory.PureDPNonEuclideanSCO.PrivateMirror.step :
{E : Type u_2} →
  {k : ℕ} →
    [inst : TopologicalSpace E] →
      (K : Set E) →
        IsCompact K →
          K.Nonempty →
            ℝ →
              (φ : E → ℝ) →
                (a : E → E → ℝ) →
                  (g : Fin k → E → ℝ) →
                    Continuous φ →
                      (∀ (x : E), Continuous (a x)) →
                        (∀ (i : Fin k), Continuous (g i)) → E → Fin k → E
:=
fun {E} {k} [TopologicalSpace E] K hc hne η φ a g hφ ha hg x i => ⋯.choose
```

### `DPTheory.PureDPNonEuclideanSCO.PrivateMirror.release` (`def`, L3544)

```lean
def DPTheory.PureDPNonEuclideanSCO.PrivateMirror.release :
{Z : Type u_1} →
  {E : Type u_2} →
    {n k : ℕ} →
      [NeZero k] →
        [inst : MeasurableSpace E] →
          ℝ → (Z → Fin k → ℝ) → (E → Fin k → E) → E → (Fin n → Z) → MeasureTheory.Measure E
:=
fun {Z} {E} {n k} [NeZero k] [MeasurableSpace E] ε s update x S =>
  MeasureTheory.Measure.map (fun I => List.foldl update x (List.ofFn I))
    (DPTheory.PureDPNonEuclideanSCO.PrivateMirror.transcript ε s S)
```

### `DPTheory.PureDPNonEuclideanSCO.SmallPower.slope` (`def`, L3738)

```lean
def DPTheory.PureDPNonEuclideanSCO.SmallPower.slope :
ℝ → ℝ → ℝ
:=
fun p y => (p * if 0 ≤ y then 1 else -1) * |y| ^ (p - 1)
```

### `DPTheory.PureDPNonEuclideanSCO.SmallPower.frame` (`def`, L3772)

```lean
def DPTheory.PureDPNonEuclideanSCO.SmallPower.frame :
{d : ℕ} → {A : Matrix (Fin d) (Fin d) ℝ} → A.IsHermitian → Matrix (Fin d) (Fin d) ℝ
:=
fun {d} {A} h => ↑h.eigenvectorUnitary
```

### `DPTheory.PureDPNonEuclideanSCO.SmallPower.spectral` (`def`, L3782)

```lean
def DPTheory.PureDPNonEuclideanSCO.SmallPower.spectral :
{d : ℕ} → {A : Matrix (Fin d) (Fin d) ℝ} → A.IsHermitian → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ
:=
fun {d} {A} h v =>
  DPTheory.PureDPNonEuclideanSCO.SmallPower.frame h * Matrix.diagonal v *
    (DPTheory.PureDPNonEuclideanSCO.SmallPower.frame h).transpose
```

### `DPTheory.PureDPNonEuclideanSCO.SmallPower.overlap` (`def`, L3790)

```lean
def DPTheory.PureDPNonEuclideanSCO.SmallPower.overlap :
{d : ℕ} →
  {A B : Matrix (Fin d) (Fin d) ℝ} → A.IsHermitian → B.IsHermitian → Matrix (Fin d) (Fin d) ℝ
:=
fun {d} {A B} h g =>
  (DPTheory.PureDPNonEuclideanSCO.SmallPower.frame h).transpose *
    DPTheory.PureDPNonEuclideanSCO.SmallPower.frame g
```

### `DPTheory.PureDPNonEuclideanSCO.SmallPower.rot` (`def`, L3791)

```lean
def DPTheory.PureDPNonEuclideanSCO.SmallPower.rot :
{d : ℕ} →
  {A B : Matrix (Fin d) (Fin d) ℝ} →
    A.IsHermitian → B.IsHermitian → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ
:=
fun {d} {A B} h g X =>
  (DPTheory.PureDPNonEuclideanSCO.SmallPower.frame h).transpose * X *
    DPTheory.PureDPNonEuclideanSCO.SmallPower.frame g
```

### `DPTheory.PureDPNonEuclideanSCO.SmallPower.mass` (`def`, L3843)

```lean
def DPTheory.PureDPNonEuclideanSCO.SmallPower.mass :
{d : ℕ} → {A : Matrix (Fin d) (Fin d) ℝ} → A.IsHermitian → ℝ → ℝ
:=
fun {d} {A} h p => ∑ i, |h.eigenvalues i| ^ p
```

### `DPTheory.PureDPNonEuclideanSCO.SmallPower.W` (`def`, L3928)

```lean
def DPTheory.PureDPNonEuclideanSCO.SmallPower.W :
{d : ℕ} → {A B : Matrix (Fin d) (Fin d) ℝ} → ℝ → A.IsHermitian → B.IsHermitian → ℝ
:=
fun {d} {A B} p h g =>
  ∑ i,
    ∑ j,
      DPTheory.PureDPNonEuclideanSCO.SmallPower.rot h g (A - B) i j ^ 2 *
        max |h.eigenvalues i| |g.eigenvalues j| ^ (p - 2)
```

### `DPTheory.PureDPNonEuclideanSCO.SmallPower.matrixCost` (`def`, L4026)

```lean
def DPTheory.PureDPNonEuclideanSCO.SmallPower.matrixCost :
ℕ → ℕ → ℝ → ℝ → ℝ
:=
fun m n p r => √32 * ↑m ^ (1 / p - 1 / r) / √(↑n * r * (r - 1))
```

### `DPTheory.PureDPNonEuclideanSCO.SmallPower.kappa` (`def`, L4159)

```lean
def DPTheory.PureDPNonEuclideanSCO.SmallPower.kappa :
ℝ → ℕ → ℝ
:=
fun p m => if p = 1 then Real.log (2 * ↑m) else min (DPTheory.HG08.dualExp p) (Real.log (2 * ↑m))
```

### `DPTheory.PureDPNonEuclideanSCO.Endpoint.sampling` (`def`, L4339)

```lean
def DPTheory.PureDPNonEuclideanSCO.Endpoint.sampling :
ℕ → ℕ → ℝ
:=
fun m n => min 1 (√↑m / √↑n)
```

### `DPTheory.PureDPNonEuclideanSCO.linearPrivacy` (`def`, L4564)

```lean
def DPTheory.PureDPNonEuclideanSCO.linearPrivacy :
ℝ → ℝ → ℝ → ℝ → ℝ
:=
fun p m b E => min 1 (min ((m * b / E ^ 2) ^ (1 / p)) (m ^ (1 - 1 / p) * √b / E))
```

### `DPTheory.PureDPNonEuclideanSCO.binarySimplex` (`def`, L4612)

```lean
def DPTheory.PureDPNonEuclideanSCO.binarySimplex :
Fin 2 → Bool → ℝ
:=
fun i z =>
  if i = 0 then DPTheory.PureDPNonEuclideanSCO.endpoint z
  else -DPTheory.PureDPNonEuclideanSCO.endpoint z
```

### `DPTheory.PureDPNonEuclideanSCO.matrixFeature` (`def`, L4641)

```lean
def DPTheory.PureDPNonEuclideanSCO.matrixFeature :
Bool → Matrix (Fin 4) (Fin 5) ℝ
:=
fun z =>
  DPTheory.HG08.diagMat DPTheory.PureDPNonEuclideanSCO.matrixFeature._proof_1
    (DPTheory.PureDPNonEuclideanSCO.signFeature z)
```

### `DPTheory.PureDPNonEuclideanSCO.matrixSignLoss` (`def`, L4642)

```lean
def DPTheory.PureDPNonEuclideanSCO.matrixSignLoss :
Bool → Matrix (Fin 4) (Fin 5) ℝ → ℝ
:=
fun z => DPTheory.HG08.matLinLoss (DPTheory.PureDPNonEuclideanSCO.matrixFeature z)
```

### `DPTheory.PureDPNonEuclideanSCO.Threshold.soft` (`def`, L4745)

```lean
def DPTheory.PureDPNonEuclideanSCO.Threshold.soft :
ℝ → ℝ → ℝ
:=
fun t x => if 0 ≤ x then max 0 (x - t) else -max 0 (-x - t)
```

### `DPTheory.PureDPNonEuclideanSCO.Threshold.shrink` (`def`, L4779)

```lean
def DPTheory.PureDPNonEuclideanSCO.Threshold.shrink :
{m b : ℕ} → ℝ → Matrix (Fin m) (Fin b) ℝ → Matrix (Fin m) (Fin b) ℝ
:=
fun {m b} t G => G - DPTheory.HG08.spectralClip t G
```

### `DPTheory.PureDPNonEuclideanSCO.Descent.Vec` (`abbrev`, L4883)

```lean
abbrev DPTheory.PureDPNonEuclideanSCO.Descent.Vec :
ℕ → Type
:=
fun d => Fin d → ℝ
```

### `DPTheory.PureDPNonEuclideanSCO.Descent.Form` (`abbrev`, L4884)

```lean
abbrev DPTheory.PureDPNonEuclideanSCO.Descent.Form :
ℕ → Type
:=
fun d => DPTheory.PureDPNonEuclideanSCO.Descent.Vec d →ₗ[ℝ] ℝ
```

### `DPTheory.PureDPNonEuclideanSCO.Descent.radius` (`def`, L4886)

```lean
def DPTheory.PureDPNonEuclideanSCO.Descent.radius :
{d m : ℕ} →
  DPTheory.PureDPNonEuclideanSCO.Spectral.Geometry d m →
    ℝ → DPTheory.PureDPNonEuclideanSCO.Descent.Vec d → ℝ
:=
fun {d m} G p x => DPTheory.PureDPNonEuclideanSCO.Spectral.gauge p (G.σ x)
```

### `DPTheory.PureDPNonEuclideanSCO.Descent.potential` (`def`, L4887)

```lean
def DPTheory.PureDPNonEuclideanSCO.Descent.potential :
{d m : ℕ} →
  DPTheory.PureDPNonEuclideanSCO.Spectral.Geometry d m →
    ℝ → DPTheory.PureDPNonEuclideanSCO.Descent.Vec d → ℝ
:=
fun {d m} G p x => DPTheory.PureDPNonEuclideanSCO.Descent.radius G p x ^ p / p
```

### `DPTheory.PureDPNonEuclideanSCO.Minimax.privacyRisk` (`def`, L5079)

```lean
def DPTheory.PureDPNonEuclideanSCO.Minimax.privacyRisk :
{m n d : ℕ} →
  DPTheory.PureDPNonEuclideanSCO.Spectral.Geometry d m →
    ℝ →
      ((Fin n → Option (Fin d → ℝ)) → MeasureTheory.Measure (Fin d → ℝ)) →
        (Fin d → ℝ) → ↑(Set.Icc 0 1) → ℝ
:=
fun {m n d} G p M v γ =>
  ∫ (S : Fin n → Bool),
    ∫ (x : Fin d → ℝ),
      ↑γ *
        DPTheory.PureDPNonEuclideanSCO.Spectral.gauge p
          (G.σ
            (x -
              v)) ∂M
        (DPTheory.PureDPNonEuclideanSCO.activeData v
          S) ∂DPTheory.PureDPNonEuclideanSCO.activation γ n
```

### `DPTheory.PureDPNonEuclideanSCO.excess` (`def`, L5368)

```lean
def DPTheory.PureDPNonEuclideanSCO.excess :
{Z : Type u_1} →
  {E : Type u_2} →
    [inst : MeasurableSpace Z] →
      [inst_1 : MeasurableSpace E] →
        {n : ℕ} →
          (Z → E → ℝ) → ((Fin n → Z) → MeasureTheory.Measure E) → MeasureTheory.Measure Z → E → ℝ
:=
fun {Z} {E} [MeasurableSpace Z] [MeasurableSpace E] {n} loss M D u =>
  ∫ (S : Fin n → Z),
    ∫ (z : Z), ∫ (x : E), loss z x - loss z u ∂M S ∂D ∂MeasureTheory.Measure.pi fun x => D
```

### `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.vertex` (`def`, L5403)

```lean
def DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.vertex :
{d : ℕ} → Fin (d + 1) → Fin d → ℝ
:=
fun {d} i j => if i = j.succ then 1 else 0
```

### `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.offset` (`def`, L5410)

```lean
def DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.offset :
{d : ℕ} → {Z : Type u_1} → (Z → (Fin d → ℝ) → ℝ) → Z → ℝ
:=
fun {d} {Z} loss z => (⨆ i, loss z (DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.vertex i)) - 1
```

### `DPTheory.PureDPNonEuclideanSCO.Spectral.budget` (`def`, L5521)

```lean
def DPTheory.PureDPNonEuclideanSCO.Spectral.budget :
ℝ → ℕ → ℕ → ℝ
:=
fun p m n =>
  if p = 0 then 2 * (√↑m / √↑n)
  else
    if 2 ≤ p then 2 * DPTheory.HG08.statRate p ↑m ↑n
    else 8 * Real.exp 1 * √(DPTheory.PureDPNonEuclideanSCO.SmallPower.kappa p m / ↑n)
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (176)

### `DPTheory.PureDPNonEuclideanSCO.orthogonal_diagonal_pinching` (`theorem`, L114)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.orthogonal_diagonal_pinching :
∀ {m b : ℕ} (hmb : m ≤ b) {p : ℝ},
  1 ≤ p →
    ∀ (X : Matrix (Fin m) (Fin b) ℝ),
      ((1 / 2 ^ (m + 1)) •
            ∑ st,
              (Matrix.diagonal fun r => DPTheory.HG08.matSgnVal (st.1 r)) * X *
                Matrix.diagonal fun c =>
                  if hc : ↑c < m then DPTheory.HG08.matSgnVal (st.1 ⟨↑c, hc⟩)
                  else DPTheory.HG08.matSgnVal st.2) =
          DPTheory.HG08.diagMat hmb (DPTheory.HG08.matDiag hmb X) ∧
        DPTheory.HG08.schattenNorm p (DPTheory.HG08.diagMat hmb (DPTheory.HG08.matDiag hmb X)) =
            DPTheory.HG08.lpNorm p (DPTheory.HG08.matDiag hmb X) ∧
          DPTheory.HG08.lpNorm p (DPTheory.HG08.matDiag hmb X) ≤ DPTheory.HG08.schattenNorm p X ∧
            ∀ (g : Fin m → ℝ),
              DPTheory.HG08.matLinLoss (DPTheory.HG08.diagMat hmb g) X =
                DPTheory.HG08.linLoss g (DPTheory.HG08.matDiag hmb X)
```

### `DPTheory.PureDPNonEuclideanSCO.boundary_subgradients_unbounded` (`theorem`, L130)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.boundary_subgradients_unbounded :
∀ (B : ℝ), ∃ g, B < |g| ∧ ∀ x ∈ Set.Icc (-1) 1, 0 + g * (x - 1) ≤ 0
```

### `DPTheory.PureDPNonEuclideanSCO.fixed_private` (`theorem`, L138)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.fixed_private :
∀ {Z : Type u_1} {E : Type u_2} [inst : DecidableEq Z] [inst_1 : MeasurableSpace E] {n : ℕ} {ε : ℝ},
  0 ≤ ε →
    ∀ (x : E), DPTheory.ProbPureDP (fun x_1 => MeasureTheory.Measure.dirac x) DPTheory.HammingAdj ε
```

### `DPTheory.PureDPNonEuclideanSCO.fixed_risk` (`theorem`, L151)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.fixed_risk :
∀ {Z : Type u_1} {E : Type u_2} [inst : MeasurableSpace Z] [inst_1 : MeasurableSpace E]
  [MeasurableSingletonClass E] [inst_3 : Zero E] {n : ℕ} (loss : Z → E → ℝ),
  (∀ (z : Z), loss z 0 = 0) →
    ∀ (D : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure D] (u : E),
      (∀ (z : Z), |loss z u| ≤ 1) →
        DPTheory.PureDPNonEuclideanSCO.scoRisk loss (fun x => MeasureTheory.Measure.dirac 0) D u ≤ 1
```

### `DPTheory.PureDPNonEuclideanSCO.vector_pure_upper` (`theorem`, L180)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.vector_pure_upper :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] [inst_1 : DecidableEq Z] {m n : ℕ} {p ε : ℝ},
  1 ≤ m →
    1 ≤ n →
      2 ≤ p →
        0 < ε →
          ∀ (loss : Z → (Fin m → ℝ) → ℝ),
            Measurable (Function.uncurry loss) →
              (∀ (z : Z) (x y : Fin m → ℝ),
                  DPTheory.HG08.lpNorm p x ≤ 1 →
                    DPTheory.HG08.lpNorm p y ≤ 1 →
                      |loss z x - loss z y| ≤ DPTheory.HG08.lpNorm p (x - y)) →
                (∀ (z : Z), ConvexOn ℝ (DPTheory.HG08.lpUnitBall m p) (loss z)) →
                  (∀ (z : Z), loss z 0 = 0) →
                    have M := DPTheory.PureDPNonEuclideanSCO.vectorPure p ε loss;
                    DPTheory.ProbPureDP M DPTheory.HammingAdj ε ∧
                      (∀ (S : Fin n → Z), ∀ᵐ (x : Fin m → ℝ) ∂M S, DPTheory.HG08.lpNorm p x ≤ 1) ∧
                        ∀ (D : MeasureTheory.Measure Z),
                          MeasureTheory.IsProbabilityMeasure D →
                            ∀ (u : Fin m → ℝ),
                              DPTheory.HG08.lpNorm p u ≤ 1 →
                                DPTheory.PureDPNonEuclideanSCO.scoRisk loss M D u ≤
                                  min 1
                                    (DPTheory.PureDPNonEuclideanSCO.pureBound p (↑m) (↑m) (↑n) ε)
```

### `DPTheory.PureDPNonEuclideanSCO.schatten_pure_upper` (`theorem`, L235)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.schatten_pure_upper :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] [inst_1 : DecidableEq Z] {m b n : ℕ} {p ε : ℝ},
  1 ≤ m →
    m ≤ b →
      1 ≤ n →
        2 ≤ p →
          0 < ε →
            ∀ (loss : Z → Matrix (Fin m) (Fin b) ℝ → ℝ),
              Measurable (Function.uncurry loss) →
                (∀ (z : Z) (x y : Matrix (Fin m) (Fin b) ℝ),
                    DPTheory.HG08.schattenNorm p x ≤ 1 →
                      DPTheory.HG08.schattenNorm p y ≤ 1 →
                        |loss z x - loss z y| ≤ DPTheory.HG08.schattenNorm p (x - y)) →
                  (∀ (z : Z), ConvexOn ℝ (DPTheory.HG08.matUnitBall m b p) (loss z)) →
                    (∀ (z : Z), loss z 0 = 0) →
                      have M := DPTheory.PureDPNonEuclideanSCO.schattenPure p ε loss;
                      DPTheory.ProbPureDP M DPTheory.HammingAdj ε ∧
                        (∀ (S : Fin n → Z),
                            ∀ᵐ (x : Matrix (Fin m) (Fin b) ℝ) ∂M S,
                              DPTheory.HG08.schattenNorm p x ≤ 1) ∧
                          ∀ (D : MeasureTheory.Measure Z),
                            MeasureTheory.IsProbabilityMeasure D →
                              ∀ (u : Matrix (Fin m) (Fin b) ℝ),
                                DPTheory.HG08.schattenNorm p u ≤ 1 →
                                  DPTheory.PureDPNonEuclideanSCO.scoRisk loss M D u ≤
                                    min 1
                                      (DPTheory.PureDPNonEuclideanSCO.pureBound p (↑m) (↑(m * b))
                                        (↑n) ε)
```

### `DPTheory.PureDPNonEuclideanSCO.saturation_delta` (`theorem`, L276)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.saturation_delta :
∀ {D n : ℝ}, 0 ≤ D → 0 < n → ∃ δ, 0 < δ ∧ δ ≤ 1 / (400 * n) ∧ DPTheory.HG08.HMinus D n δ = D
```

### `DPTheory.PureDPNonEuclideanSCO.saturated_rate` (`theorem`, L287)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.saturated_rate :
∀ {m b p E : ℝ},
  1 ≤ m → 1 ≤ b → 2 ≤ p → 0 < E → DPTheory.HG08.minimaxPrivRate p m b E (m * b) = min 1 (m * b / E)
```

### `DPTheory.PureDPNonEuclideanSCO.vector_pure_lower` (`theorem`, L295)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.vector_pure_lower :
∀ {m n : ℕ} {p ε : ℝ},
  1 ≤ m →
    1 ≤ n →
      2 ≤ p →
        0 < ε →
          ε ≤ 1 →
            ∀ (M : (Fin n → Fin m → ℝ) → MeasureTheory.Measure (Fin m → ℝ)),
              DPTheory.ProbPureDP M DPTheory.HammingAdj ε →
                (∀ (S : Fin n → Fin m → ℝ), ∀ᵐ (x : Fin m → ℝ) ∂M S, DPTheory.HG08.lpNorm p x ≤ 1) →
                  ∃ D,
                    ∃ (_ : MeasureTheory.IsProbabilityMeasure D),
                      ∃ u,
                        (∀ᵐ (z : Fin m → ℝ) ∂D,
                            DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp p) z ≤ 1) ∧
                          DPTheory.HG08.lpNorm p u ≤ 1 ∧
                            10 ^ (-74) / 2 *
                                DPTheory.PureDPNonEuclideanSCO.pureRate p (↑m) (↑m) (↑n) ε ≤
                              ∫ (S : Fin n → Fin m → ℝ),
                                ∫ (x : Fin m → ℝ),
                                  ∫ (z : Fin m → ℝ),
                                    DPTheory.HG08.linLoss z x -
                                      DPTheory.HG08.linLoss z
                                        u ∂D ∂M S ∂MeasureTheory.Measure.pi fun x => D
```

### `DPTheory.PureDPNonEuclideanSCO.vector_linear_private` (`theorem`, L315)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.vector_linear_private :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] [inst_1 : DecidableEq Z] {m n : ℕ} {p ε δ : ℝ},
  1 ≤ m →
    1 ≤ n →
      2 < p →
        0 < ε →
          ε ≤ 1 →
            0 < δ →
              δ < 1 / 2 →
                ∀ (g : Z → Fin m → ℝ),
                  Measurable g →
                    (∀ (z : Z), DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp p) (g z) ≤ 1) →
                      ∃ M,
                        DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ ∧
                          (∀ (S : Fin n → Z),
                              ∀ᵐ (x : Fin m → ℝ) ∂M S, DPTheory.HG08.lpNorm p x ≤ 1) ∧
                            ∀ (D : MeasureTheory.Measure Z),
                              MeasureTheory.IsProbabilityMeasure D →
                                ∀ (u : Fin m → ℝ),
                                  DPTheory.HG08.lpNorm p u ≤ 1 →
                                    (∫ (S : Fin n → Z),
                                        ∫ (x : Fin m → ℝ),
                                            ∫ (z : Z), DPTheory.HG08.linLoss (g z) x ∂D ∂M S -
                                          ∫ (z : Z),
                                            DPTheory.HG08.linLoss (g z)
                                              u ∂D ∂MeasureTheory.Measure.pi fun x => D) ≤
                                      min 1
                                        (810000000000 *
                                          (DPTheory.HG08.statRate p ↑m ↑n +
                                            p ^ 2 *
                                              DPTheory.HG08.minimaxPrivRate p (↑m) 1 (↑n * ε)
                                                (min (↑m) (Real.log (1 / (δ / 2))))))
```

### `DPTheory.PureDPNonEuclideanSCO.schatten_pure_lower` (`theorem`, L353)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.schatten_pure_lower :
∀ {m b n : ℕ} {p ε : ℝ},
  1 ≤ m →
    m ≤ b →
      1 ≤ n →
        2 ≤ p →
          0 < ε →
            ε ≤ 1 →
              ∀
                (M :
                  (Fin n → Matrix (Fin m) (Fin b) ℝ) →
                    MeasureTheory.Measure (Matrix (Fin m) (Fin b) ℝ)),
                DPTheory.ProbPureDP M DPTheory.HammingAdj ε →
                  (∀ (S : Fin n → Matrix (Fin m) (Fin b) ℝ),
                      ∀ᵐ (x : Matrix (Fin m) (Fin b) ℝ) ∂M S, DPTheory.HG08.schattenNorm p x ≤ 1) →
                    ∃ D,
                      ∃ (_ : MeasureTheory.IsProbabilityMeasure D),
                        ∃ u,
                          (∀ᵐ (z : Matrix (Fin m) (Fin b) ℝ) ∂D,
                              DPTheory.HG08.schattenNorm (DPTheory.HG08.dualExp p) z ≤ 1) ∧
                            DPTheory.HG08.schattenNorm p u ≤ 1 ∧
                              10 ^ (-122) / 2 *
                                  DPTheory.PureDPNonEuclideanSCO.pureRate p (↑m) (↑m * ↑b) (↑n) ε ≤
                                ∫ (S : Fin n → Matrix (Fin m) (Fin b) ℝ),
                                  ∫ (x : Matrix (Fin m) (Fin b) ℝ),
                                    ∫ (z : Matrix (Fin m) (Fin b) ℝ),
                                      DPTheory.HG08.matLinLoss z x -
                                        DPTheory.HG08.matLinLoss z
                                          u ∂D ∂M S ∂MeasureTheory.Measure.pi fun x => D
```

### `DPTheory.PureDPNonEuclideanSCO.schatten_linear_private` (`theorem`, L372)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.schatten_linear_private :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] [inst_1 : DecidableEq Z] {m b n : ℕ} {p ε δ : ℝ},
  1 ≤ m →
    m ≤ b →
      1 ≤ n →
        2 < p →
          0 < ε →
            ε ≤ 1 →
              0 < δ →
                δ < 1 / 2 →
                  ∀ (g : Z → Matrix (Fin m) (Fin b) ℝ),
                    Measurable g →
                      (∀ (z : Z), DPTheory.HG08.schattenNorm (DPTheory.HG08.dualExp p) (g z) ≤ 1) →
                        ∃ M,
                          DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ ∧
                            (∀ (S : Fin n → Z),
                                ∀ᵐ (x : Matrix (Fin m) (Fin b) ℝ) ∂M S,
                                  DPTheory.HG08.schattenNorm p x ≤ 1) ∧
                              ∀ (D : MeasureTheory.Measure Z),
                                MeasureTheory.IsProbabilityMeasure D →
                                  ∀ (u : Matrix (Fin m) (Fin b) ℝ),
                                    DPTheory.HG08.schattenNorm p u ≤ 1 →
                                      (∫ (S : Fin n → Z),
                                          ∫ (x : Matrix (Fin m) (Fin b) ℝ),
                                              ∫ (z : Z), DPTheory.HG08.matLinLoss (g z) x ∂D ∂M S -
                                            ∫ (z : Z),
                                              DPTheory.HG08.matLinLoss (g z)
                                                u ∂D ∂MeasureTheory.Measure.pi fun x => D) ≤
                                        min 1
                                          (1620000000000 *
                                            (DPTheory.HG08.statRate p ↑m ↑n +
                                              p ^ 2 *
                                                DPTheory.HG08.minimaxPrivRate p (↑m) (↑b) (↑n * ε)
                                                  (min (↑(m * b)) (Real.log (1 / (δ / 2))))))
```

### `DPTheory.PureDPNonEuclideanSCO.vector_power_midpoint` (`theorem`, L424)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.vector_power_midpoint :
∀ {m : ℕ} {p : ℝ},
  2 ≤ p →
    DPTheory.PureDPNonEuclideanSCO.PowerMidpoint p (DPTheory.HG08.lpNorm p) fun x =>
      DPTheory.HG08.lpNormPow p x / p
```

### `DPTheory.PureDPNonEuclideanSCO.schatten_power_midpoint` (`theorem`, L432)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.schatten_power_midpoint :
∀ {m b : ℕ} {p : ℝ},
  2 ≤ p →
    DPTheory.PureDPNonEuclideanSCO.PowerMidpoint p (DPTheory.HG08.schattenNorm p) fun x =>
      DPTheory.HG08.schattenNormPow p x / p
```

### `DPTheory.PureDPNonEuclideanSCO.bregman_lower` (`theorem`, L441)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.bregman_lower :
∀ {E : Type u_1} [inst : AddCommGroup E] [inst_1 : Module ℝ E] {p : ℝ} {ρ φ a : E → ℝ} {x y : E},
  DPTheory.PureDPNonEuclideanSCO.PowerMidpoint p ρ φ →
    φ y + (a x - a y) / 2 ≤ φ ((1 / 2) • (x + y)) →
      2 * ((ρ (x - y) / 2) ^ p / p) ≤ DPTheory.PureDPNonEuclideanSCO.divergence φ a x y
```

### `DPTheory.PureDPNonEuclideanSCO.minimizer_stability` (`theorem`, L448)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.minimizer_stability :
∀ {E : Type u_1} [inst : AddCommGroup E] [inst_1 : Module ℝ E] {p c L : ℝ} {ρ φ f g : E → ℝ}
  {x y : E},
  1 < p →
    0 < c →
      0 ≤ L →
        0 ≤ ρ (x - y) →
          φ x + f x ≤ φ ((1 / 2) • (x + y)) + f ((1 / 2) • (x + y)) →
            φ y + g y ≤ φ ((1 / 2) • (x + y)) + g ((1 / 2) • (x + y)) →
              φ ((1 / 2) • (x + y)) ≤ (φ x + φ y) / 2 - c * ρ (x - y) ^ p →
                f ((1 / 2) • (x + y)) ≤ (f x + f y) / 2 →
                  g ((1 / 2) • (x + y)) ≤ (g x + g y) / 2 →
                    f y - g y - (f x - g x) ≤ L * ρ (x - y) →
                      ρ (x - y) ≤ (L / (4 * c)) ^ (1 / (p - 1))
```

### `DPTheory.PureDPNonEuclideanSCO.mirror_regret` (`theorem`, L471)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.mirror_regret :
∀ {E : Type u_1} [inst : AddCommGroup E] [inst_1 : Module ℝ E] {T : ℕ} {p η L : ℝ},
  2 ≤ p →
    0 ≤ η →
      0 ≤ L →
        ∀ {ρ φ : E → ℝ},
          DPTheory.PureDPNonEuclideanSCO.PowerMidpoint p ρ φ →
            (∀ (x : E), 0 ≤ ρ x) →
              ∀ (x : ℕ → E) (a g : ℕ → E → ℝ) (u : E),
                (∀ (t : ℕ) (y : E), φ (x t) + (a t y - a t (x t)) / 2 ≤ φ ((1 / 2) • (y + x t))) →
                  (∀ t < T, g t (x t) - g t (x (t + 1)) ≤ L * ρ (x (t + 1) - x t)) →
                    (∀ t < T,
                        η * (g t (x (t + 1)) - g t u) ≤
                          a (t + 1) u - a (t + 1) (x (t + 1)) - (a t u - a t (x (t + 1)))) →
                      η * ∑ t ∈ Finset.range T, (g t (x t) - g t u) ≤
                        DPTheory.PureDPNonEuclideanSCO.divergence φ (a 0) u (x 0) +
                          ↑T * (2 * ((η * L) ^ DPTheory.HG08.dualExp p / DPTheory.HG08.dualExp p))
```

### `DPTheory.PureDPNonEuclideanSCO.vertex_privacy` (`theorem`, L517)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.vertex_privacy :
∀ {Z : Type u_1} {d n : ℕ} [inst : NeZero d] [inst_1 : DecidableEq Z] {ε : ℝ},
  0 ≤ ε →
    ∀ (f : Fin d → Z → ℝ),
      (∀ (j : Fin d) (z : Z), |f j z| ≤ 1) →
        DPTheory.ProbPureDP (DPTheory.PureDPNonEuclideanSCO.vertexGibbs ε f) DPTheory.HammingAdj ε
```

### `DPTheory.PureDPNonEuclideanSCO.vertex_empirical` (`theorem`, L538)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.vertex_empirical :
∀ {Z : Type u_1} {d n : ℕ} [inst : NeZero d] {ε : ℝ},
  0 < ε →
    ∀ (f : Fin d → Z → ℝ) (S : Fin n → Z) (u : Fin d),
      ∫ (j : Fin d),
          DPTheory.PureDPNonEuclideanSCO.vertexScore f S u -
            DPTheory.PureDPNonEuclideanSCO.vertexScore f S
              j ∂DPTheory.PureDPNonEuclideanSCO.vertexGibbs ε f S ≤
        4 * Real.log ↑d / ε
```

### `DPTheory.PureDPNonEuclideanSCO.paired_mgf` (`theorem`, L582)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.paired_mgf :
∀ {Z : Type u_1} {n : ℕ} [inst : MeasurableSpace Z] (D : MeasureTheory.Measure Z)
  [MeasureTheory.IsProbabilityMeasure D] (g : Z → ℝ),
  Measurable g →
    (∀ (z : Z), |g z| ≤ 2) →
      ∀ (t : ℝ),
        have F := fun S => Real.exp (t * (↑n * ∫ (z : Z), g z ∂D - ∑ i, g (S i)));
        have P := MeasureTheory.Measure.pi fun x => D;
        MeasureTheory.Integrable F P ∧ ∫ (S : Fin n → Z), F S ∂P ≤ Real.exp (↑n * (2 * t ^ 2))
```

### `DPTheory.PureDPNonEuclideanSCO.vertex_integrable` (`theorem`, L612)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.vertex_integrable :
∀ {Z : Type u_1} {d n : ℕ} [inst : NeZero d] [inst_1 : MeasurableSpace Z] {ε : ℝ}
  (f : Fin d → Z → ℝ),
  (∀ (j : Fin d), Measurable (f j)) →
    ∀ (D : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure D] (u : Fin d),
      (∀ (j : Fin d) (z : Z), |f j z| ≤ 1) →
        have a := fun j => ∫ (z : Z), f j z - f u z ∂D;
        have R := fun S => ∫ (j : Fin d), a j ∂DPTheory.PureDPNonEuclideanSCO.vertexGibbs ε f S;
        MeasureTheory.Integrable R (MeasureTheory.Measure.pi fun x => D) ∧
          ∀ (S : Fin n → Z), |R S| ≤ 2
```

### `DPTheory.PureDPNonEuclideanSCO.vertex_population` (`theorem`, L643)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.vertex_population :
∀ {Z : Type u_1} {d n : ℕ} [inst : NeZero d] [inst_1 : MeasurableSpace Z] {ε : ℝ},
  0 < ε →
    2 ≤ d →
      1 ≤ n →
        ∀ (f : Fin d → Z → ℝ),
          (∀ (j : Fin d), Measurable (f j)) →
            (∀ (j : Fin d) (z : Z), |f j z| ≤ 1) →
              ∀ (D : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure D] (u : Fin d),
                DPTheory.PureDPNonEuclideanSCO.vertexRisk ε f D u n ≤
                  3 * √(Real.log ↑d / ↑n) + 4 * Real.log ↑d / (↑n * ε)
```

### `DPTheory.PureDPNonEuclideanSCO.simplex_linear_upper` (`theorem`, L724)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.simplex_linear_upper :
∀ {Z : Type u_1} {d n : ℕ} [inst : NeZero d] [inst_1 : MeasurableSpace Z] [inst_2 : DecidableEq Z]
  {ε : ℝ},
  0 < ε →
    2 ≤ d →
      1 ≤ n →
        ∀ (f : Fin d → Z → ℝ),
          (∀ (j : Fin d), Measurable (f j)) →
            (∀ (j : Fin d) (z : Z), |f j z| ≤ 1) →
              DPTheory.ProbPureDP (DPTheory.PureDPNonEuclideanSCO.vertexGibbs ε f)
                  DPTheory.HammingAdj ε ∧
                ∀ (D : MeasureTheory.Measure Z),
                  MeasureTheory.IsProbabilityMeasure D →
                    ∀ (u : Fin d),
                      DPTheory.PureDPNonEuclideanSCO.vertexRisk ε f D u n ≤
                        min 2 (4 * √2 * √(Real.log ↑d / ↑n) + 4 * (↑d - 1) / (↑n * ε))
```

### `DPTheory.PureDPNonEuclideanSCO.small_ball_center` (`theorem`, L855)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.small_ball_center :
∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  [inst_2 : MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : MeasureTheory.Measure E)
  [MeasureTheory.IsProbabilityMeasure μ],
  ∃ v ∈ Metric.closedBall 0 1,
    μ.real (Metric.closedBall v (1 / 16)) ≤ 2 * (1 / 16) ^ Module.finrank ℝ E
```

### `DPTheory.PureDPNonEuclideanSCO.expected_active` (`theorem`, L910)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.expected_active :
∀ (γ : ↑(Set.Icc 0 1)) (n : ℕ),
  ∫ (S : Fin n → Bool),
      DPTheory.PureDPNonEuclideanSCO.activeCount S ∂DPTheory.PureDPNonEuclideanSCO.activation γ n =
    ↑n * ↑γ
```

### `DPTheory.PureDPNonEuclideanSCO.active_distance` (`theorem`, L931)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.active_distance :
∀ {E : Type u_2} [inst : DecidableEq E] {n : ℕ} (v : E) (S : Fin n → Bool),
  ↑(DPTheory.HammingDist (DPTheory.PureDPNonEuclideanSCO.activeData v S) fun x => none) =
    DPTheory.PureDPNonEuclideanSCO.activeCount S
```

### `DPTheory.PureDPNonEuclideanSCO.active_success` (`theorem`, L940)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.active_success :
∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : MeasurableSpace E] [BorelSpace E]
  [inst_3 : DecidableEq E] {n : ℕ} {ε : ℝ} (M : (Fin n → Option E) → MeasureTheory.Measure E),
  DPTheory.ProbPureDP M DPTheory.HammingAdj ε →
    ∀ (v : E) {D : ℕ},
      1 ≤ D →
        (M fun x => none).real (Metric.closedBall v (1 / 16)) ≤ 2 * (1 / 16) ^ D →
          ∀ (S : Fin n → Bool),
            (M (DPTheory.PureDPNonEuclideanSCO.activeData v S)).real
                (Metric.closedBall v (1 / 16)) ≤
              1 / 2 + DPTheory.PureDPNonEuclideanSCO.activeCount S * ε / ↑D
```

### `DPTheory.PureDPNonEuclideanSCO.norm_ball_pure_lower` (`theorem`, L979)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.norm_ball_pure_lower :
∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  [inst_2 : MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [inst_5 : DecidableEq E]
  {n : ℕ} {ε : ℝ},
  1 ≤ n →
    0 < ε →
      1 ≤ Module.finrank ℝ E →
        ∀ (M : (Fin n → Option E) → MeasureTheory.Measure E),
          DPTheory.ProbPureDP M DPTheory.HammingAdj ε →
            (∀ (S : Fin n → Option E), ∀ᵐ (x : E) ∂M S, ‖x‖ ≤ 1) →
              ∃ v γ,
                ‖v‖ ≤ 1 ∧
                  min 1 (↑(Module.finrank ℝ E) / (↑n * ε)) / 256 ≤
                    DPTheory.PureDPNonEuclideanSCO.rareRisk M γ v
```

### `DPTheory.PureDPNonEuclideanSCO.projection_measurable` (`theorem`, L1063)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.projection_measurable :
∀ {m r : ℕ}, Measurable DPTheory.PureDPNonEuclideanSCO.signedProjection
```

### `DPTheory.PureDPNonEuclideanSCO.projection_contracts` (`theorem`, L1068)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.projection_contracts :
∀ {m r : ℕ} (x : DPTheory.PureDPNonEuclideanSCO.Faces m r → ℝ),
  ‖DPTheory.PureDPNonEuclideanSCO.signedProjection x‖ ≤ ∑ i, |x i|
```

### `DPTheory.PureDPNonEuclideanSCO.projection_feasible` (`theorem`, L1076)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.projection_feasible :
∀ {m r : ℕ} {x : DPTheory.PureDPNonEuclideanSCO.Faces m r → ℝ},
  x ∈ DPTheory.PureDPNonEuclideanSCO.simplex m r →
    ‖DPTheory.PureDPNonEuclideanSCO.signedProjection x‖ ≤ 1
```

### `DPTheory.PureDPNonEuclideanSCO.projection_onto` (`theorem`, L1082)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.projection_onto :
∀ {m r : ℕ},
  1 ≤ m →
    ∀ {v : DPTheory.PureDPNonEuclideanSCO.Taxicab m},
      ‖v‖ ≤ 1 →
        ∃ x ∈ DPTheory.PureDPNonEuclideanSCO.simplex m r,
          DPTheory.PureDPNonEuclideanSCO.signedProjection x = v
```

### `DPTheory.PureDPNonEuclideanSCO.projected_loss_lipschitz` (`theorem`, L1112)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.projected_loss_lipschitz :
∀ {m r : ℕ} (v : DPTheory.PureDPNonEuclideanSCO.Taxicab m)
  (x y : DPTheory.PureDPNonEuclideanSCO.Faces m r → ℝ),
  |DPTheory.PureDPNonEuclideanSCO.projectedLoss v x -
        DPTheory.PureDPNonEuclideanSCO.projectedLoss v y| ≤
    ∑ i, |x i - y i|
```

### `DPTheory.PureDPNonEuclideanSCO.projected_loss_convex` (`theorem`, L1122)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.projected_loss_convex :
∀ {m r : ℕ} (v : DPTheory.PureDPNonEuclideanSCO.Taxicab m),
  ConvexOn ℝ Set.univ (DPTheory.PureDPNonEuclideanSCO.projectedLoss v)
```

### `DPTheory.PureDPNonEuclideanSCO.simplex_pure_lower` (`theorem`, L1134)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.simplex_pure_lower :
∀ {m r n : ℕ} [inst : DecidableEq (DPTheory.PureDPNonEuclideanSCO.Taxicab m)] {ε : ℝ},
  1 ≤ m →
    1 ≤ n →
      0 < ε →
        ∀
          (M :
            (Fin n → Option (DPTheory.PureDPNonEuclideanSCO.Taxicab m)) →
              MeasureTheory.Measure (DPTheory.PureDPNonEuclideanSCO.Faces m r → ℝ)),
          DPTheory.ProbPureDP M DPTheory.HammingAdj ε →
            (∀ (S : Fin n → Option (DPTheory.PureDPNonEuclideanSCO.Taxicab m)),
                ∀ᵐ (x : DPTheory.PureDPNonEuclideanSCO.Faces m r → ℝ) ∂M S,
                  x ∈ DPTheory.PureDPNonEuclideanSCO.simplex m r) →
              ∃ v γ u,
                ‖v‖ ≤ 1 ∧
                  u ∈ DPTheory.PureDPNonEuclideanSCO.simplex m r ∧
                    DPTheory.PureDPNonEuclideanSCO.projectedLoss v u = 0 ∧
                      min 1 (↑m / (↑n * ε)) / 256 ≤
                        ∫ (S : Fin n → Bool),
                          ∫ (x : DPTheory.PureDPNonEuclideanSCO.Faces m r → ℝ),
                            ↑γ *
                              DPTheory.PureDPNonEuclideanSCO.projectedLoss v
                                x ∂M
                              (DPTheory.PureDPNonEuclideanSCO.activeData v
                                S) ∂DPTheory.PureDPNonEuclideanSCO.activation γ n
```

### `DPTheory.PureDPNonEuclideanSCO.BodyGibbs.finite` (`theorem`, L1189)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.BodyGibbs.finite :
∀ {d : ℕ} (body : DPTheory.PureDPNonEuclideanSCO.BodyGibbs.Body d),
  MeasureTheory.IsFiniteMeasure (DPTheory.PureDPNonEuclideanSCO.BodyGibbs.base body)
```

### `DPTheory.PureDPNonEuclideanSCO.BodyGibbs.positive` (`theorem`, L1192)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.BodyGibbs.positive :
∀ {d : ℕ} (body : DPTheory.PureDPNonEuclideanSCO.BodyGibbs.Body d),
  (DPTheory.PureDPNonEuclideanSCO.BodyGibbs.base body) Set.univ ≠ 0
```

### `DPTheory.PureDPNonEuclideanSCO.BodyGibbs.supported` (`theorem`, L1198)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.BodyGibbs.supported :
∀ {d : ℕ} (body : DPTheory.PureDPNonEuclideanSCO.BodyGibbs.Body d) {k : ℝ} (V : (Fin d → ℝ) → ℝ),
  ∀ᵐ (x :
    Fin d → ℝ) ∂DPTheory.HG08.gibbsMeasure (DPTheory.PureDPNonEuclideanSCO.BodyGibbs.base body) k V,
    x ∈ body.K
```

### `DPTheory.PureDPNonEuclideanSCO.BodyGibbs.contract` (`theorem`, L1208)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.BodyGibbs.contract :
∀ {d : ℕ} (body : DPTheory.PureDPNonEuclideanSCO.BodyGibbs.Body d) {k : ℝ},
  0 < k →
    ∀ {V : (Fin d → ℝ) → ℝ},
      Measurable V →
        ∀ {B : ℝ},
          (∀ (x : Fin d → ℝ), |V x| ≤ B) →
            ConvexOn ℝ body.K V →
              ∀ {x₀ : Fin d → ℝ},
                x₀ ∈ body.K →
                  V x₀ = 0 →
                    (∀ x ∈ body.K, 0 ≤ V x) →
                      ∀ (t : ℝ),
                        0 < t →
                          t < 1 →
                            t ^ ↑d *
                                DPTheory.HG08.gibbsPartition
                                  (DPTheory.PureDPNonEuclideanSCO.BodyGibbs.base body) (k * t) V ≤
                              DPTheory.HG08.gibbsPartition
                                (DPTheory.PureDPNonEuclideanSCO.BodyGibbs.base body) k V
```

### `DPTheory.PureDPNonEuclideanSCO.BodyGibbs.utility` (`theorem`, L1320)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.BodyGibbs.utility :
∀ {d : ℕ} (body : DPTheory.PureDPNonEuclideanSCO.BodyGibbs.Body d) {k : ℝ},
  0 < k →
    ∀ {V : (Fin d → ℝ) → ℝ},
      Measurable V →
        ContinuousOn V body.K →
          ConvexOn ℝ body.K V →
            ∀ {xstar : Fin d → ℝ},
              xstar ∈ body.K →
                have π :=
                  DPTheory.HG08.gibbsMeasure (DPTheory.PureDPNonEuclideanSCO.BodyGibbs.base body) k
                    V;
                MeasureTheory.Integrable (fun x => V x - V xstar) π ∧
                  ∫ (x : Fin d → ℝ), V x - V xstar ∂π ≤ ↑d / k
```

### `DPTheory.PureDPNonEuclideanSCO.BodyGibbs.concentration` (`theorem`, L1413)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.BodyGibbs.concentration :
∀ {d : ℕ} (body : DPTheory.PureDPNonEuclideanSCO.BodyGibbs.Body d) {k s κ : ℝ},
  1 < s →
    0 < k →
      0 < κ →
        ∀ {V : (Fin d → ℝ) → ℝ},
          Measurable V →
            ∀ {BV : ℝ},
              (∀ (x : Fin d → ℝ), |V x| ≤ BV) →
                (∀ (x y : Fin d → ℝ),
                    x ∈ body.K →
                      y ∈ body.K →
                        k * V ((1 / 2) • (x + y)) ≤
                          (k * V x + k * V y) / 2 - κ * body.ρ (x - y) ^ s) →
                  DPTheory.PureDPNonEuclideanSCO.BodyGibbs.moment body k s κ V
```

### `DPTheory.PureDPNonEuclideanSCO.BodyGibbs.stability` (`theorem`, L1653)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.BodyGibbs.stability :
∀ {d : ℕ} (body : DPTheory.PureDPNonEuclideanSCO.BodyGibbs.Body d) {l n k N : ℝ},
  1 < l →
    0 < n →
      0 < k →
        0 < N →
          ∀ {V V' : (Fin d → ℝ) → ℝ},
            Measurable V →
              Measurable V' →
                ∀ {BV BV' : ℝ},
                  (∀ (x : Fin d → ℝ), |V x| ≤ BV) →
                    (∀ (x : Fin d → ℝ), |V' x| ≤ BV') →
                      (∀ (x y : Fin d → ℝ),
                          x ∈ body.K →
                            y ∈ body.K →
                              |n / 2 * (V' x - V x) - n / 2 * (V' y - V y)| ≤ body.ρ (x - y)) →
                        have κ := k / (n * N ^ (l - 1));
                        DPTheory.PureDPNonEuclideanSCO.BodyGibbs.moment body k l κ V →
                          DPTheory.PureDPNonEuclideanSCO.BodyGibbs.moment body k l κ V' →
                            ∀ (f : (Fin d → ℝ) → ℝ),
                              Measurable f →
                                (∀ (x y : Fin d → ℝ),
                                    x ∈ body.K → y ∈ body.K → |f x - f y| ≤ body.ρ (x - y)) →
                                  |∫ (x : Fin d → ℝ),
                                          f
                                            x ∂DPTheory.HG08.gibbsMeasure
                                            (DPTheory.PureDPNonEuclideanSCO.BodyGibbs.base body) k
                                            V -
                                        ∫ (x : Fin d → ℝ),
                                          f
                                            x ∂DPTheory.HG08.gibbsMeasure
                                            (DPTheory.PureDPNonEuclideanSCO.BodyGibbs.base body) k
                                            V'| ≤
                                    N
```

### `DPTheory.PureDPNonEuclideanSCO.BodyGibbs.regularized_sco` (`theorem`, L1880)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.BodyGibbs.regularized_sco :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] [inst_1 : DecidableEq Z] {d n : ℕ}
  (body : DPTheory.PureDPNonEuclideanSCO.BodyGibbs.Body d) {l ε Nreg : ℝ},
  1 ≤ n →
    1 < l →
      0 < ε →
        0 < Nreg →
          ∀ (r : (Fin d → ℝ) → ℝ),
            Continuous r →
              ConvexOn ℝ body.K r →
                (∀ x ∈ body.K, 0 ≤ r x ∧ r x ≤ Nreg) →
                  (∀ x ∈ body.K,
                      ∀ y ∈ body.K,
                        r ((1 / 2) • (x + y)) ≤
                          (r x + r y) / 2 - 1 / (↑n * Nreg ^ (l - 1)) * body.ρ (x - y) ^ l) →
                    ∀ (loss : Z → (Fin d → ℝ) → ℝ),
                      Measurable (Function.uncurry loss) →
                        (∀ (z : Z) (x y : Fin d → ℝ),
                            x ∈ body.K → y ∈ body.K → |loss z x - loss z y| ≤ body.ρ (x - y)) →
                          (∀ (z : Z), ConvexOn ℝ body.K (loss z)) →
                            (∀ (z : Z), ContinuousOn (loss z) body.K) →
                              (∀ (z : Z), ∀ x ∈ body.K, |loss z x| ≤ 1) →
                                have k := ↑n * ε / 4;
                                have V := fun S x =>
                                  if x ∈ body.K then (∑ i, loss (S i) x) / ↑n + r x else 0;
                                have M := fun S =>
                                  DPTheory.HG08.gibbsMeasure
                                    (DPTheory.PureDPNonEuclideanSCO.BodyGibbs.base body) k (V S);
                                DPTheory.ProbPureDP M DPTheory.HammingAdj ε ∧
                                  (∀ (δ : ℝ),
                                      0 ≤ δ → DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ) ∧
                                    (∀ (S : Fin n → Z), ∀ᵐ (x : Fin d → ℝ) ∂M S, x ∈ body.K) ∧
                                      (∀ (S : Fin n → Z),
                                          ∀ xstar ∈ body.K,
                                            MeasureTheory.Integrable
                                                (fun x =>
                                                  (∑ i, loss (S i) x) / ↑n -
                                                    (∑ i, loss (S i) xstar) / ↑n)
                                                (M S) ∧
                                              ∫ (x : Fin d → ℝ),
                                                  (∑ i, loss (S i) x) / ↑n -
                                                    (∑ i, loss (S i) xstar) / ↑n ∂M S ≤
                                                4 * ↑d / (↑n * ε) + Nreg) ∧
                                        ∀ (D : MeasureTheory.Measure Z)
                                          [MeasureTheory.IsProbabilityMeasure D],
                                          ∀ xstar ∈ body.K,
                                            have Pn := MeasureTheory.Measure.pi fun x => D;
                                            ∫ (S : Fin n → Z),
                                                ∫ (z : Z), ∫ (x : Fin d → ℝ), loss z x ∂M S ∂D -
                                                  ∫ (z : Z), loss z xstar ∂D ∂Pn ≤
                                              4 * ↑d / (↑n * ε) + 2 * Nreg
```

### `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.entropy_tangent` (`theorem`, L2222)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.entropy_tangent :
∀ {a m : ℝ}, 0 ≤ a → 0 < m → ∀ (t : ℝ), a * (Real.log m + 1 + t) - m * Real.exp t ≤ a * Real.log a
```

### `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.entropy_pair` (`theorem`, L2231)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.entropy_pair :
∀ {x y : ℝ},
  0 ≤ x →
    0 ≤ y →
      ∀ (t : ℝ),
        have m := (x + y) / 2;
        2 * (m * Real.log m) + t * |x - y| - (x + y) * (t ^ 2 / 2) ≤ x * Real.log x + y * Real.log y
```

### `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.entropy_midpoint` (`theorem`, L2262)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.entropy_midpoint :
∀ {d : ℕ} (x y : Fin d → ℝ),
  (∀ (i : Fin d), 0 ≤ x i) →
    (∀ (i : Fin d), 0 ≤ y i) →
      ∑ i, x i = 1 →
        ∑ i, y i = 1 →
          (DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.entropy fun i => (x i + y i) / 2) ≤
            (DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.entropy x +
                  DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.entropy y) /
                2 -
              (∑ i, |x i - y i|) ^ 2 / 8
```

### `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.entropy_range` (`theorem`, L2275)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.entropy_range :
∀ {d : ℕ} [NeZero d] (x : Fin d → ℝ),
  (∀ (i : Fin d), 0 ≤ x i) →
    ∑ i, x i = 1 →
      0 ≤ DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.entropy x ∧
        DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.entropy x ≤ Real.log ↑d
```

### `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.complete_nonneg` (`theorem`, L2294)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.complete_nonneg :
∀ {d : ℕ} {x : Fin d → ℝ},
  x ∈ DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.chart d →
    ∀ (i : Fin (d + 1)), 0 ≤ DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.complete x i
```

### `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.complete_sum` (`theorem`, L2300)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.complete_sum :
∀ {d : ℕ} (x : Fin d → ℝ), ∑ i, DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.complete x i = 1
```

### `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.chart_distance` (`theorem`, L2305)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.chart_distance :
∀ {d : ℕ} (x y : Fin d → ℝ),
  ∑ i,
      |DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.complete x i -
          DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.complete y i| =
    DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.gauge (x - y)
```

### `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.chart_coord` (`theorem`, L2309)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.chart_coord :
∀ {d : ℕ} {x : Fin d → ℝ},
  x ∈ DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.chart d → ∀ (i : Fin d), |x i| ≤ 1
```

### `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.chart_convex` (`theorem`, L2313)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.chart_convex :
∀ (d : ℕ), Convex ℝ (DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.chart d)
```

### `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.chart_compact` (`theorem`, L2322)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.chart_compact :
∀ (d : ℕ), IsCompact (DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.chart d)
```

### `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.chart_positive` (`theorem`, L2331)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.chart_positive :
∀ (d : ℕ), MeasureTheory.volume (DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.chart d) ≠ 0
```

### `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.complete_affine` (`theorem`, L2362)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.complete_affine :
∀ {d : ℕ} (x y : Fin d → ℝ) {a b : ℝ},
  a + b = 1 →
    ∀ (i : Fin (d + 1)),
      DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.complete (a • x + b • y) i =
        a * DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.complete x i +
          b * DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.complete y i
```

### `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.entropy_convex` (`theorem`, L2370)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.entropy_convex :
∀ (d : ℕ),
  ConvexOn ℝ (DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.chart d) fun x =>
    DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.entropy
      (DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.complete x)
```

### `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.entropy_cont` (`theorem`, L2380)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.entropy_cont :
∀ (d : ℕ),
  Continuous fun x =>
    DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.entropy
      (DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.complete x)
```

### `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.penalty_spec` (`theorem`, L2394)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.penalty_spec :
∀ {d n : ℕ},
  1 ≤ d →
    1 ≤ n →
      0 < DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.budget d n ∧
        Continuous (DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.penalty d n) ∧
          ConvexOn ℝ (DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.chart d)
              (DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.penalty d n) ∧
            (∀ x ∈ DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.chart d,
                0 ≤ DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.penalty d n x ∧
                  DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.penalty d n x ≤
                    DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.budget d n) ∧
              ∀ x ∈ DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.chart d,
                ∀ y ∈ DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.chart d,
                  DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.penalty d n ((1 / 2) • (x + y)) ≤
                    (DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.penalty d n x +
                          DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.penalty d n y) /
                        2 -
                      1 /
                          (↑n *
                            DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.budget d n ^ (2 - 1)) *
                        DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.gauge (x - y) ^ 2
```

### `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.simplex_pure_upper` (`theorem`, L2443)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.simplex_pure_upper :
∀ {d : ℕ} {Z : Type u_1} [inst : MeasurableSpace Z] [inst_1 : DecidableEq Z] {n : ℕ} {ε : ℝ},
  1 ≤ d →
    1 ≤ n →
      0 < ε →
        ∀ (loss : Z → (Fin d → ℝ) → ℝ),
          Measurable (Function.uncurry loss) →
            (∀ (z : Z) (x y : Fin d → ℝ),
                x ∈ DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.chart d →
                  y ∈ DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.chart d →
                    |loss z x - loss z y| ≤
                      ∑ i,
                        |DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.complete x i -
                            DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.complete y i|) →
              (∀ (z : Z),
                  ConvexOn ℝ (DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.chart d) (loss z)) →
                (∀ (z : Z),
                    ∀ x ∈ DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.chart d, |loss z x| ≤ 1) →
                  have M := DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.entropyGibbs ε loss;
                  DPTheory.ProbPureDP M DPTheory.HammingAdj ε ∧
                    (∀ (S : Fin n → Z),
                        ∀ᵐ (x : Fin d → ℝ) ∂M S,
                          x ∈ DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.chart d) ∧
                      ∀ (D : MeasureTheory.Measure Z),
                        MeasureTheory.IsProbabilityMeasure D →
                          ∀ u ∈ DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.chart d,
                            DPTheory.PureDPNonEuclideanSCO.scoRisk loss M D u ≤
                              min 2 (4 * √2 * √(Real.log ↑(d + 1) / ↑n) + 4 * ↑d / (↑n * ε))
```

### `DPTheory.PureDPNonEuclideanSCO.Spectral.infinite_gauge` (`theorem`, L2512)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Spectral.infinite_gauge :
∀ {m : ℕ} (x : Fin m → ℝ),
  DPTheory.PureDPNonEuclideanSCO.Spectral.gauge 0 x = DPTheory.HG08.linfNorm x
```

### `DPTheory.PureDPNonEuclideanSCO.Spectral.finite_gauge` (`theorem`, L2514)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Spectral.finite_gauge :
∀ {m : ℕ} {p : ℝ},
  0 < p →
    ∀ (x : Fin m → ℝ), DPTheory.PureDPNonEuclideanSCO.Spectral.gauge p x = DPTheory.HG08.lpNorm p x
```

### `DPTheory.PureDPNonEuclideanSCO.Spectral.gauge_compare` (`theorem`, L2519)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Spectral.gauge_compare :
∀ {m : ℕ} {p r : ℝ},
  DPTheory.PureDPNonEuclideanSCO.Spectral.Valid p →
    DPTheory.PureDPNonEuclideanSCO.Spectral.Valid r →
      ∀ (x : Fin m → ℝ),
        DPTheory.PureDPNonEuclideanSCO.Spectral.gauge p x ≤
          DPTheory.PureDPNonEuclideanSCO.Spectral.inflation m p r *
            DPTheory.PureDPNonEuclideanSCO.Spectral.gauge r x
```

### `DPTheory.PureDPNonEuclideanSCO.Spectral.even_schatten_midpoint` (`theorem`, L2605)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Spectral.even_schatten_midpoint :
∀ {m b v : ℕ},
  Even v →
    2 ≤ v →
      ∀ (X Y : Matrix (Fin m) (Fin b) ℝ),
        DPTheory.HG08.schattenNorm (DPTheory.HG08.dualExp ↑v) ((1 / 2) • (X + Y)) ^ 2 +
            1 / (4 * (↑v - 1)) * DPTheory.HG08.schattenNorm (DPTheory.HG08.dualExp ↑v) (X - Y) ^ 2 ≤
          (DPTheory.HG08.schattenNorm (DPTheory.HG08.dualExp ↑v) X ^ 2 +
              DPTheory.HG08.schattenNorm (DPTheory.HG08.dualExp ↑v) Y ^ 2) /
            2
```

### `DPTheory.PureDPNonEuclideanSCO.Spectral.gauge_nn` (`theorem`, L2684)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Spectral.gauge_nn :
∀ {m : ℕ} (p : ℝ) (x : Fin m → ℝ), 0 ≤ DPTheory.PureDPNonEuclideanSCO.Spectral.gauge p x
```

### `DPTheory.PureDPNonEuclideanSCO.Spectral.gauge_convex` (`theorem`, L2690)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Spectral.gauge_convex :
∀ {d m : ℕ} (G : DPTheory.PureDPNonEuclideanSCO.Spectral.Geometry d m) {p : ℝ},
  DPTheory.PureDPNonEuclideanSCO.Spectral.Valid p →
    ∀ (x y : Fin d → ℝ) {a b : ℝ},
      0 ≤ a →
        0 ≤ b →
          DPTheory.PureDPNonEuclideanSCO.Spectral.gauge p (G.σ (a • x + b • y)) ≤
            a * DPTheory.PureDPNonEuclideanSCO.Spectral.gauge p (G.σ x) +
              b * DPTheory.PureDPNonEuclideanSCO.Spectral.gauge p (G.σ y)
```

### `DPTheory.PureDPNonEuclideanSCO.Spectral.quadratic_spec` (`theorem`, L2738)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Spectral.quadratic_spec :
∀ {d m : ℕ} (G : DPTheory.PureDPNonEuclideanSCO.Spectral.Geometry d m) {n v : ℕ} {p : ℝ},
  1 ≤ m →
    1 ≤ n →
      ∀ (hp : DPTheory.PureDPNonEuclideanSCO.Spectral.Valid p),
        Even v →
          2 ≤ v →
            have B := DPTheory.PureDPNonEuclideanSCO.Spectral.ball G hp;
            have N := DPTheory.PureDPNonEuclideanSCO.Spectral.quadCost m n v p;
            have r := DPTheory.PureDPNonEuclideanSCO.Spectral.quadratic G n v p;
            0 < N ∧
              Continuous r ∧
                ConvexOn ℝ B.K r ∧
                  (∀ x ∈ B.K, 0 ≤ r x ∧ r x ≤ N) ∧
                    ∀ x ∈ B.K,
                      ∀ y ∈ B.K,
                        r ((1 / 2) • (x + y)) ≤
                          (r x + r y) / 2 - 1 / (↑n * N ^ (2 - 1)) * B.ρ (x - y) ^ 2
```

### `DPTheory.PureDPNonEuclideanSCO.Spectral.power_spec` (`theorem`, L2810)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Spectral.power_spec :
∀ {d m : ℕ} (G : DPTheory.PureDPNonEuclideanSCO.Spectral.Geometry d m) {n : ℕ} {p : ℝ},
  1 ≤ n →
    ∀ (hp : 2 ≤ p),
      have B := DPTheory.PureDPNonEuclideanSCO.Spectral.ball G ⋯;
      have N := DPTheory.PureDPNonEuclideanSCO.Spectral.powerCost n p;
      have r := fun x => N * B.ρ x ^ p;
      0 < N ∧
        Continuous r ∧
          ConvexOn ℝ B.K r ∧
            (∀ x ∈ B.K, 0 ≤ r x ∧ r x ≤ N) ∧
              ∀ x ∈ B.K,
                ∀ y ∈ B.K,
                  r ((1 / 2) • (x + y)) ≤ (r x + r y) / 2 - 1 / (↑n * N ^ (p - 1)) * B.ρ (x - y) ^ p
```

### `DPTheory.PureDPNonEuclideanSCO.Spectral.capped` (`theorem`, L2866)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Spectral.capped :
∀ {d m : ℕ} {Z : Type u_1} [inst : MeasurableSpace Z] [inst_1 : DecidableEq Z] {n : ℕ}
  {G : DPTheory.PureDPNonEuclideanSCO.Spectral.Geometry d m} {p ε : ℝ}
  {hp : DPTheory.PureDPNonEuclideanSCO.Spectral.Valid p},
  1 ≤ n →
    0 < ε →
      ∀ {loss : Z → (Fin d → ℝ) → ℝ},
        DPTheory.PureDPNonEuclideanSCO.Spectral.Admissible
            (DPTheory.PureDPNonEuclideanSCO.Spectral.ball G hp) loss →
          ∀ {l N : ℝ},
            1 < l →
              ∀ {r : (Fin d → ℝ) → ℝ},
                (0 < N ∧
                    Continuous r ∧
                      ConvexOn ℝ (DPTheory.PureDPNonEuclideanSCO.Spectral.ball G hp).K r ∧
                        (∀ x ∈ (DPTheory.PureDPNonEuclideanSCO.Spectral.ball G hp).K,
                            0 ≤ r x ∧ r x ≤ N) ∧
                          ∀ x ∈ (DPTheory.PureDPNonEuclideanSCO.Spectral.ball G hp).K,
                            ∀ y ∈ (DPTheory.PureDPNonEuclideanSCO.Spectral.ball G hp).K,
                              r ((1 / 2) • (x + y)) ≤
                                (r x + r y) / 2 -
                                  1 / (↑n * N ^ (l - 1)) *
                                    (DPTheory.PureDPNonEuclideanSCO.Spectral.ball G hp).ρ (x - y) ^
                                      l) →
                  DPTheory.PureDPNonEuclideanSCO.Spectral.Guarantee
                    (DPTheory.PureDPNonEuclideanSCO.Spectral.ball G hp) n ε N loss
```

### `DPTheory.PureDPNonEuclideanSCO.Spectral.quadratic_upper` (`theorem`, L2908)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Spectral.quadratic_upper :
∀ {d m : ℕ} {Z : Type u_1} [inst : MeasurableSpace Z] [inst_1 : DecidableEq Z] {n : ℕ}
  (G : DPTheory.PureDPNonEuclideanSCO.Spectral.Geometry d m) {p ε : ℝ}
  (hp : DPTheory.PureDPNonEuclideanSCO.Spectral.Valid p),
  1 ≤ m →
    1 ≤ n →
      0 < ε →
        ∀ {v : ℕ},
          Even v →
            2 ≤ v →
              ∀ {loss : Z → (Fin d → ℝ) → ℝ},
                DPTheory.PureDPNonEuclideanSCO.Spectral.Admissible
                    (DPTheory.PureDPNonEuclideanSCO.Spectral.ball G hp) loss →
                  DPTheory.PureDPNonEuclideanSCO.Spectral.Guarantee
                    (DPTheory.PureDPNonEuclideanSCO.Spectral.ball G hp) n ε
                    (DPTheory.PureDPNonEuclideanSCO.Spectral.quadCost m n v p) loss
```

### `DPTheory.PureDPNonEuclideanSCO.Spectral.sharp_upper` (`theorem`, L2914)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Spectral.sharp_upper :
∀ {d m : ℕ} {Z : Type u_1} [inst : MeasurableSpace Z] [inst_1 : DecidableEq Z] {n : ℕ}
  (G : DPTheory.PureDPNonEuclideanSCO.Spectral.Geometry d m) {p ε : ℝ} (hp : 2 ≤ p),
  1 ≤ m →
    1 ≤ n →
      0 < ε →
        ∀ {loss : Z → (Fin d → ℝ) → ℝ},
          DPTheory.PureDPNonEuclideanSCO.Spectral.Admissible
              (DPTheory.PureDPNonEuclideanSCO.Spectral.ball G ⋯) loss →
            DPTheory.PureDPNonEuclideanSCO.Spectral.Guarantee
              (DPTheory.PureDPNonEuclideanSCO.Spectral.ball G ⋯) n ε
              (2 * DPTheory.HG08.statRate p ↑m ↑n) loss
```

### `DPTheory.PureDPNonEuclideanSCO.Spectral.infinity_upper` (`theorem`, L2935)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Spectral.infinity_upper :
∀ {d m : ℕ} {Z : Type u_1} [inst : MeasurableSpace Z] [inst_1 : DecidableEq Z] {n : ℕ}
  (G : DPTheory.PureDPNonEuclideanSCO.Spectral.Geometry d m) {ε : ℝ},
  1 ≤ m →
    1 ≤ n →
      0 < ε →
        ∀ {loss : Z → (Fin d → ℝ) → ℝ},
          DPTheory.PureDPNonEuclideanSCO.Spectral.Admissible
              (DPTheory.PureDPNonEuclideanSCO.Spectral.ball G ⋯) loss →
            DPTheory.PureDPNonEuclideanSCO.Spectral.Guarantee
              (DPTheory.PureDPNonEuclideanSCO.Spectral.ball G ⋯) n ε (2 * (√↑m / √↑n)) loss
```

### `DPTheory.PureDPNonEuclideanSCO.Signs.instIsProbabilityMeasureBoolCoin` (`theorem`, L2960)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Signs.instIsProbabilityMeasureBoolCoin :
∀ (p : ↑(Set.Icc 0 1)),
  MeasureTheory.IsProbabilityMeasure (DPTheory.PureDPNonEuclideanSCO.Signs.coin p)
```

### `DPTheory.PureDPNonEuclideanSCO.Signs.bias_nn` (`theorem`, L2966)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Signs.bias_nn :
∀ (m n : ℕ), 0 ≤ DPTheory.PureDPNonEuclideanSCO.Signs.bias m n
```

### `DPTheory.PureDPNonEuclideanSCO.Signs.instIsProbabilityMeasureRowPop` (`theorem`, L2977)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Signs.instIsProbabilityMeasureRowPop :
∀ {m : ℕ} (n : ℕ) (j : Fin m),
  MeasureTheory.IsProbabilityMeasure (DPTheory.PureDPNonEuclideanSCO.Signs.pop n j)
```

### `DPTheory.PureDPNonEuclideanSCO.Signs.instIsProbabilityMeasureRowNullPop` (`theorem`, L2978)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Signs.instIsProbabilityMeasureRowNullPop :
∀ (m : ℕ), MeasureTheory.IsProbabilityMeasure (DPTheory.PureDPNonEuclideanSCO.Signs.nullPop m)
```

### `DPTheory.PureDPNonEuclideanSCO.Signs.eval_integral` (`theorem`, L2980)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Signs.eval_integral :
∀ {m : ℕ} (p : Fin m → ↑(Set.Icc 0 1)) (j : Fin m) (f : Bool → ℝ),
  (∫ (z : DPTheory.PureDPNonEuclideanSCO.Signs.Row m),
      f (z j) ∂MeasureTheory.Measure.pi fun i => DPTheory.PureDPNonEuclideanSCO.Signs.coin (p i)) =
    ↑(p j) * f true + (1 - ↑(p j)) * f false
```

### `DPTheory.PureDPNonEuclideanSCO.Signs.biased_mean` (`theorem`, L2990)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Signs.biased_mean :
∀ {m : ℕ} (n : ℕ) (j i : Fin m),
  ∫ (z : DPTheory.PureDPNonEuclideanSCO.Signs.Row m),
      DPTheory.PureDPNonEuclideanSCO.endpoint (z i) ∂DPTheory.PureDPNonEuclideanSCO.Signs.pop n j =
    if i = j then DPTheory.PureDPNonEuclideanSCO.Signs.bias m n else 0
```

### `DPTheory.PureDPNonEuclideanSCO.Signs.ratio_sq` (`theorem`, L2998)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Signs.ratio_sq :
∀ {m : ℕ} (n : ℕ) (j : Fin m),
  ∫ (z : DPTheory.PureDPNonEuclideanSCO.Signs.Row m),
      DPTheory.PureDPNonEuclideanSCO.Signs.ratio n j z ^
        2 ∂DPTheory.PureDPNonEuclideanSCO.Signs.nullPop m =
    1 + DPTheory.PureDPNonEuclideanSCO.Signs.bias m n ^ 2
```

### `DPTheory.PureDPNonEuclideanSCO.Signs.coin_mass` (`theorem`, L3005)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Signs.coin_mass :
∀ (p : ↑(Set.Icc 0 1)) (b : Bool),
  (DPTheory.PureDPNonEuclideanSCO.Signs.coin p).real {b} = if b = true then ↑p else 1 - ↑p
```

### `DPTheory.PureDPNonEuclideanSCO.Signs.pop_mass` (`theorem`, L3010)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Signs.pop_mass :
∀ {m : ℕ} (n : ℕ) (j : Fin m) (z : DPTheory.PureDPNonEuclideanSCO.Signs.Row m),
  (DPTheory.PureDPNonEuclideanSCO.Signs.pop n j).real {z} =
    (DPTheory.PureDPNonEuclideanSCO.Signs.nullPop m).real {z} *
      DPTheory.PureDPNonEuclideanSCO.Signs.ratio n j z
```

### `DPTheory.PureDPNonEuclideanSCO.Signs.instIsProbabilityMeasureForallFinRowIid` (`theorem`, L3027)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Signs.instIsProbabilityMeasureForallFinRowIid :
∀ {m n : ℕ} (D : MeasureTheory.Measure (DPTheory.PureDPNonEuclideanSCO.Signs.Row m))
  [MeasureTheory.IsProbabilityMeasure D],
  MeasureTheory.IsProbabilityMeasure (DPTheory.PureDPNonEuclideanSCO.Signs.iid n D)
```

### `DPTheory.PureDPNonEuclideanSCO.Signs.change_law` (`theorem`, L3030)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Signs.change_law :
∀ {m n : ℕ} (j : Fin m) (f : (Fin n → DPTheory.PureDPNonEuclideanSCO.Signs.Row m) → ℝ),
  ∫ (S : Fin n → DPTheory.PureDPNonEuclideanSCO.Signs.Row m),
      f
        S ∂DPTheory.PureDPNonEuclideanSCO.Signs.iid n
        (DPTheory.PureDPNonEuclideanSCO.Signs.pop n j) =
    ∫ (S : Fin n → DPTheory.PureDPNonEuclideanSCO.Signs.Row m),
      DPTheory.PureDPNonEuclideanSCO.Signs.likelihood j S *
        f
          S ∂DPTheory.PureDPNonEuclideanSCO.Signs.iid n
        (DPTheory.PureDPNonEuclideanSCO.Signs.nullPop m)
```

### `DPTheory.PureDPNonEuclideanSCO.Signs.likelihood_moment` (`theorem`, L3038)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Signs.likelihood_moment :
∀ {m n : ℕ},
  2 ≤ m →
    1 ≤ n →
      ∀ (j : Fin m),
        ∫ (S : Fin n → DPTheory.PureDPNonEuclideanSCO.Signs.Row m),
            DPTheory.PureDPNonEuclideanSCO.Signs.likelihood j S ^
              2 ∂DPTheory.PureDPNonEuclideanSCO.Signs.iid n
              (DPTheory.PureDPNonEuclideanSCO.Signs.nullPop m) ≤
          3 * ↑m / 4
```

### `DPTheory.PureDPNonEuclideanSCO.Signs.score_mean` (`theorem`, L3066)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Signs.score_mean :
∀ {m : ℕ} {E : Type u_1} (π : E → Fin m → ℝ) (x : E) (j : Fin m) (n : ℕ),
  ∫ (z : DPTheory.PureDPNonEuclideanSCO.Signs.Row m),
      DPTheory.PureDPNonEuclideanSCO.Signs.score π z
        x ∂DPTheory.PureDPNonEuclideanSCO.Signs.pop n j =
    -(DPTheory.PureDPNonEuclideanSCO.Signs.bias m n * π x j)
```

### `DPTheory.PureDPNonEuclideanSCO.Signs.sign_lower` (`theorem`, L3076)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Signs.sign_lower :
∀ {m n : ℕ} {E : Type u_1} [inst : MeasurableSpace E],
  2 ≤ m →
    1 ≤ n →
      ∀ (π : E → Fin m → ℝ),
        Measurable π →
          ∀ (u : Fin m → E),
            (∀ (i : Fin m), π (u i) i = 1) →
              ∀
                (M :
                  (Fin n → DPTheory.PureDPNonEuclideanSCO.Signs.Row m) → MeasureTheory.Measure E),
                (∀ (S : Fin n → DPTheory.PureDPNonEuclideanSCO.Signs.Row m),
                    MeasureTheory.IsProbabilityMeasure (M S)) →
                  (∀ (S : Fin n → DPTheory.PureDPNonEuclideanSCO.Signs.Row m),
                      ∀ᵐ (x : E) ∂M S, ∑ i, π x i ^ 2 ≤ 1) →
                    ∃ j,
                      DPTheory.PureDPNonEuclideanSCO.Signs.bias m n / 8 ≤
                        ∫ (S : Fin n → DPTheory.PureDPNonEuclideanSCO.Signs.Row m),
                          ∫ (x : E),
                            ∫ (z : DPTheory.PureDPNonEuclideanSCO.Signs.Row m),
                              DPTheory.PureDPNonEuclideanSCO.Signs.score π z x -
                                DPTheory.PureDPNonEuclideanSCO.Signs.score π z
                                  (u
                                    j) ∂DPTheory.PureDPNonEuclideanSCO.Signs.pop n
                                j ∂M
                              S ∂DPTheory.PureDPNonEuclideanSCO.Signs.iid n
                            (DPTheory.PureDPNonEuclideanSCO.Signs.pop n j)
```

### `DPTheory.PureDPNonEuclideanSCO.Signs.simplex_statistical_lower` (`theorem`, L3153)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Signs.simplex_statistical_lower :
∀ {m n : ℕ},
  2 ≤ m →
    1 ≤ n →
      ∀
        (M :
          (Fin n → DPTheory.PureDPNonEuclideanSCO.Signs.Row m) → MeasureTheory.Measure (Fin m → ℝ)),
        (∀ (S : Fin n → DPTheory.PureDPNonEuclideanSCO.Signs.Row m),
            MeasureTheory.IsProbabilityMeasure (M S)) →
          (∀ (S : Fin n → DPTheory.PureDPNonEuclideanSCO.Signs.Row m),
              ∀ᵐ (x : Fin m → ℝ) ∂M S, (∀ (i : Fin m), 0 ≤ x i) ∧ ∑ i, x i = 1) →
            ∃ j,
              DPTheory.PureDPNonEuclideanSCO.Signs.bias m n / 8 ≤
                ∫ (S : Fin n → DPTheory.PureDPNonEuclideanSCO.Signs.Row m),
                  ∫ (x : Fin m → ℝ),
                    ∫ (z : DPTheory.PureDPNonEuclideanSCO.Signs.Row m),
                      DPTheory.PureDPNonEuclideanSCO.Signs.score id z x -
                        DPTheory.PureDPNonEuclideanSCO.Signs.score id z
                          (DPTheory.HG08.stdBasisVec m
                            j) ∂DPTheory.PureDPNonEuclideanSCO.Signs.pop n
                        j ∂M
                      S ∂DPTheory.PureDPNonEuclideanSCO.Signs.iid n
                    (DPTheory.PureDPNonEuclideanSCO.Signs.pop n j)
```

### `DPTheory.PureDPNonEuclideanSCO.Signs.restrict_contracts` (`theorem`, L3175)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Signs.restrict_contracts :
∀ {m d : ℕ} {p : ℝ} (e : Fin m ↪ Fin d),
  0 < p →
    ∀ (x : Fin d → ℝ),
      DPTheory.HG08.lpNorm p (DPTheory.PureDPNonEuclideanSCO.Signs.restrictCoords e x) ≤
        DPTheory.HG08.lpNorm p x
```

### `DPTheory.PureDPNonEuclideanSCO.Signs.sign_lipschitz` (`theorem`, L3187)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Signs.sign_lipschitz :
∀ {m d : ℕ} {p : ℝ},
  2 ≤ m →
    1 ≤ p →
      ∀ (e : Fin m ↪ Fin d) (z : DPTheory.PureDPNonEuclideanSCO.Signs.Row m) (x y : Fin d → ℝ),
        |DPTheory.PureDPNonEuclideanSCO.Signs.scaledScore p
                (DPTheory.PureDPNonEuclideanSCO.Signs.restrictCoords e) z x -
              DPTheory.PureDPNonEuclideanSCO.Signs.scaledScore p
                (DPTheory.PureDPNonEuclideanSCO.Signs.restrictCoords e) z y| ≤
          DPTheory.HG08.lpNorm p (x - y)
```

### `DPTheory.PureDPNonEuclideanSCO.Signs.scaled_lower` (`theorem`, L3209)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Signs.scaled_lower :
∀ {m n : ℕ} {E : Type u_1} [inst : MeasurableSpace E],
  2 ≤ m →
    1 ≤ n →
      ∀ (π : E → Fin m → ℝ),
        Measurable π →
          ∀ (u : Fin m → E),
            (∀ (i : Fin m), π (u i) i = 1) →
              ∀
                (M :
                  (Fin n → DPTheory.PureDPNonEuclideanSCO.Signs.Row m) → MeasureTheory.Measure E),
                (∀ (S : Fin n → DPTheory.PureDPNonEuclideanSCO.Signs.Row m),
                    MeasureTheory.IsProbabilityMeasure (M S)) →
                  (∀ (S : Fin n → DPTheory.PureDPNonEuclideanSCO.Signs.Row m),
                      ∀ᵐ (x : E) ∂M S, ∑ i, π x i ^ 2 ≤ 1) →
                    ∀ (p : ℝ),
                      ∃ j,
                        DPTheory.PureDPNonEuclideanSCO.Signs.factor m p *
                            (DPTheory.PureDPNonEuclideanSCO.Signs.bias m n / 8) ≤
                          ∫ (S : Fin n → DPTheory.PureDPNonEuclideanSCO.Signs.Row m),
                            ∫ (x : E),
                              ∫ (z : DPTheory.PureDPNonEuclideanSCO.Signs.Row m),
                                DPTheory.PureDPNonEuclideanSCO.Signs.scaledScore p π z x -
                                  DPTheory.PureDPNonEuclideanSCO.Signs.scaledScore p π z
                                    (u
                                      j) ∂DPTheory.PureDPNonEuclideanSCO.Signs.pop n
                                  j ∂M
                                S ∂DPTheory.PureDPNonEuclideanSCO.Signs.iid n
                              (DPTheory.PureDPNonEuclideanSCO.Signs.pop n j)
```

### `DPTheory.PureDPNonEuclideanSCO.Signs.restricted_sq` (`theorem`, L3221)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Signs.restricted_sq :
∀ {m d : ℕ} {p : ℝ} (e : Fin m ↪ Fin d),
  1 ≤ p →
    p ≤ 2 →
      ∀ {x : Fin d → ℝ},
        DPTheory.HG08.lpNorm p x ≤ 1 →
          ∑ i, DPTheory.PureDPNonEuclideanSCO.Signs.restrictCoords e x i ^ 2 ≤ 1
```

### `DPTheory.PureDPNonEuclideanSCO.Signs.vector_statistical_lower` (`theorem`, L3229)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Signs.vector_statistical_lower :
∀ {m d n : ℕ} {p : ℝ},
  2 ≤ m →
    1 ≤ n →
      1 ≤ p →
        p ≤ 2 →
          ∀ (e : Fin m ↪ Fin d)
            (M :
              (Fin n → DPTheory.PureDPNonEuclideanSCO.Signs.Row m) →
                MeasureTheory.Measure (Fin d → ℝ)),
            (∀ (S : Fin n → DPTheory.PureDPNonEuclideanSCO.Signs.Row m),
                MeasureTheory.IsProbabilityMeasure (M S)) →
              (∀ (S : Fin n → DPTheory.PureDPNonEuclideanSCO.Signs.Row m),
                  ∀ᵐ (x : Fin d → ℝ) ∂M S, DPTheory.HG08.lpNorm p x ≤ 1) →
                ∃ j,
                  DPTheory.HG08.lpNorm p (DPTheory.HG08.stdBasisVec d (e j)) ≤ 1 ∧
                    DPTheory.PureDPNonEuclideanSCO.Signs.factor m p *
                        (DPTheory.PureDPNonEuclideanSCO.Signs.bias m n / 8) ≤
                      ∫ (S : Fin n → DPTheory.PureDPNonEuclideanSCO.Signs.Row m),
                        ∫ (x : Fin d → ℝ),
                          ∫ (z : DPTheory.PureDPNonEuclideanSCO.Signs.Row m),
                            DPTheory.PureDPNonEuclideanSCO.Signs.scaledScore p
                                (DPTheory.PureDPNonEuclideanSCO.Signs.restrictCoords e) z x -
                              DPTheory.PureDPNonEuclideanSCO.Signs.scaledScore p
                                (DPTheory.PureDPNonEuclideanSCO.Signs.restrictCoords e) z
                                (DPTheory.HG08.stdBasisVec d
                                  (e
                                    j)) ∂DPTheory.PureDPNonEuclideanSCO.Signs.pop n
                              j ∂M
                            S ∂DPTheory.PureDPNonEuclideanSCO.Signs.iid n
                          (DPTheory.PureDPNonEuclideanSCO.Signs.pop n j)
```

### `DPTheory.PureDPNonEuclideanSCO.Signs.schatten_statistical_lower` (`theorem`, L3243)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Signs.schatten_statistical_lower :
∀ {m d n b : ℕ} {p : ℝ},
  2 ≤ m →
    1 ≤ n →
      1 ≤ p →
        p ≤ 2 →
          ∀ (hdb : d ≤ b) (e : Fin m ↪ Fin d)
            (M :
              (Fin n → DPTheory.PureDPNonEuclideanSCO.Signs.Row m) →
                MeasureTheory.Measure (Matrix (Fin d) (Fin b) ℝ)),
            (∀ (S : Fin n → DPTheory.PureDPNonEuclideanSCO.Signs.Row m),
                MeasureTheory.IsProbabilityMeasure (M S)) →
              (∀ (S : Fin n → DPTheory.PureDPNonEuclideanSCO.Signs.Row m),
                  ∀ᵐ (x : Matrix (Fin d) (Fin b) ℝ) ∂M S, DPTheory.HG08.schattenNorm p x ≤ 1) →
                have π :=
                  DPTheory.PureDPNonEuclideanSCO.Signs.restrictCoords e ∘ DPTheory.HG08.matDiag hdb;
                ∃ j,
                  DPTheory.HG08.schattenNorm p
                        (DPTheory.HG08.diagMat hdb (DPTheory.HG08.stdBasisVec d (e j))) ≤
                      1 ∧
                    DPTheory.PureDPNonEuclideanSCO.Signs.factor m p *
                        (DPTheory.PureDPNonEuclideanSCO.Signs.bias m n / 8) ≤
                      ∫ (S : Fin n → DPTheory.PureDPNonEuclideanSCO.Signs.Row m),
                        ∫ (x : Matrix (Fin d) (Fin b) ℝ),
                          ∫ (z : DPTheory.PureDPNonEuclideanSCO.Signs.Row m),
                            DPTheory.PureDPNonEuclideanSCO.Signs.scaledScore p π z x -
                              DPTheory.PureDPNonEuclideanSCO.Signs.scaledScore p π z
                                (DPTheory.HG08.diagMat hdb
                                  (DPTheory.HG08.stdBasisVec d
                                    (e
                                      j))) ∂DPTheory.PureDPNonEuclideanSCO.Signs.pop n
                              j ∂M
                            S ∂DPTheory.PureDPNonEuclideanSCO.Signs.iid n
                          (DPTheory.PureDPNonEuclideanSCO.Signs.pop n j)
```

### `DPTheory.PureDPNonEuclideanSCO.SmallPower.scalar_curvature` (`theorem`, L3270)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.SmallPower.scalar_curvature :
∀ {p : ℝ},
  1 < p →
    p ≤ 2 →
      ∀ {M : ℝ},
        0 < M →
          have c := p * (p - 1) / 2 * M ^ (p - 2);
          have f := fun t => t ^ p - c * t ^ 2;
          ConvexOn ℝ (Set.Icc 0 M) f ∧ MonotoneOn f (Set.Icc 0 M)
```

### `DPTheory.PureDPNonEuclideanSCO.SmallPower.scalar_deficit` (`theorem`, L3313)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.SmallPower.scalar_deficit :
∀ {p : ℝ},
  1 < p →
    p ≤ 2 →
      ∀ (x y : ℝ),
        |(x + y) / 2| ^ p + p * (p - 1) / 8 * ((x - y) ^ 2 * max |x| |y| ^ (p - 2)) ≤
          (|x| ^ p + |y| ^ p) / 2
```

### `DPTheory.PureDPNonEuclideanSCO.SmallPower.weighted_term` (`theorem`, L3336)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.SmallPower.weighted_term :
∀ {p : ℝ},
  1 < p →
    p ≤ 2 →
      ∀ (a M : ℝ),
        0 ≤ a →
          0 ≤ M → (M = 0 → a = 0) → a ^ p ≤ p / 2 * (a ^ 2 * M ^ (p - 2)) + (1 - p / 2) * M ^ p
```

### `DPTheory.PureDPNonEuclideanSCO.SmallPower.weighted_sum` (`theorem`, L3353)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.SmallPower.weighted_sum :
∀ {p : ℝ} {d : ℕ},
  1 < p →
    p ≤ 2 →
      ∀ (x y : Fin d → ℝ),
        DPTheory.HG08.lpNorm p x ≤ 1 →
          DPTheory.HG08.lpNorm p y ≤ 1 →
            DPTheory.HG08.lpNorm p (x - y) ^ 2 / 2 ≤
              ∑ i, (x i - y i) ^ 2 * max |x i| |y i| ^ (p - 2)
```

### `DPTheory.PureDPNonEuclideanSCO.SmallPower.ball_midpoint` (`theorem`, L3408)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.SmallPower.ball_midpoint :
∀ {p : ℝ} {d : ℕ},
  1 < p →
    p ≤ 2 →
      ∀ (x y : Fin d → ℝ),
        DPTheory.HG08.lpNorm p x ≤ 1 →
          DPTheory.HG08.lpNorm p y ≤ 1 →
            DPTheory.HG08.lpNormPow p ((1 / 2) • (x + y)) ≤
              (DPTheory.HG08.lpNormPow p x + DPTheory.HG08.lpNormPow p y) / 2 -
                p * (p - 1) / 16 * DPTheory.HG08.lpNorm p (x - y) ^ 2
```

### `DPTheory.PureDPNonEuclideanSCO.SmallPower.vector_small_upper` (`theorem`, L3426)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.SmallPower.vector_small_upper :
∀ {p : ℝ} {d : ℕ} {Z : Type u_1} [inst : MeasurableSpace Z] [inst_1 : DecidableEq Z] {n : ℕ}
  {r ε : ℝ},
  1 ≤ d →
    1 ≤ n →
      ∀ (hp : 1 ≤ p),
        p ≤ r →
          1 < r →
            r ≤ 2 →
              0 < ε →
                ∀ {loss : Z → (Fin d → ℝ) → ℝ},
                  DPTheory.PureDPNonEuclideanSCO.Spectral.Admissible
                      (DPTheory.PureDPNonEuclideanSCO.Spectral.ball
                        (DPTheory.PureDPNonEuclideanSCO.Spectral.vector d) ⋯)
                      loss →
                    DPTheory.PureDPNonEuclideanSCO.Spectral.Guarantee
                      (DPTheory.PureDPNonEuclideanSCO.Spectral.ball
                        (DPTheory.PureDPNonEuclideanSCO.Spectral.vector d) ⋯)
                      n ε (DPTheory.PureDPNonEuclideanSCO.SmallPower.cost d n p r) loss
```

### `DPTheory.PureDPNonEuclideanSCO.PrivateMirror.transcript_private` (`theorem`, L3494)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.PrivateMirror.transcript_private :
∀ {Z : Type u_1} {n k : ℕ} [inst : NeZero k] [inst_1 : DecidableEq Z] {ε : ℝ},
  0 ≤ ε →
    ∀ (s : Z → Fin k → ℝ),
      (∀ (z : Z) (i : Fin k), |s z i| ≤ 1) →
        DPTheory.ProbPureDP (DPTheory.PureDPNonEuclideanSCO.PrivateMirror.transcript ε s)
          DPTheory.HammingAdj ε
```

### `DPTheory.PureDPNonEuclideanSCO.PrivateMirror.step_spec` (`theorem`, L3532)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.PrivateMirror.step_spec :
∀ {E : Type u_2} {k : ℕ} [inst : TopologicalSpace E] (K : Set E) (hc : IsCompact K)
  (hne : K.Nonempty) (η : ℝ) (φ : E → ℝ) (a : E → E → ℝ) (g : Fin k → E → ℝ) (hφ : Continuous φ)
  (ha : ∀ (x : E), Continuous (a x)) (hg : ∀ (i : Fin k), Continuous (g i)) (x : E) (i : Fin k),
  have y := DPTheory.PureDPNonEuclideanSCO.PrivateMirror.step K hc hne η φ a g hφ ha hg x i;
  y ∈ K ∧ IsMinOn (DPTheory.PureDPNonEuclideanSCO.PrivateMirror.stepObjective η φ a g x i) K y
```

### `DPTheory.PureDPNonEuclideanSCO.PrivateMirror.private_mirror_descent` (`theorem`, L3548)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.PrivateMirror.private_mirror_descent :
∀ {Z : Type u_1} {E : Type u_2} {n k : ℕ} [inst : NeZero k] [inst_1 : TopologicalSpace E]
  [inst_2 : MeasurableSpace E] [BorelSpace E] [T2Space E] [inst_5 : DecidableEq Z] {ε : ℝ},
  0 ≤ ε →
    ∀ (s : Z → Fin k → ℝ),
      (∀ (z : Z) (i : Fin k), |s z i| ≤ 1) →
        ∀ (K : Set E) (hc : IsCompact K) (x : E) (hx : x ∈ K) (η : ℝ) (φ : E → ℝ) (a : E → E → ℝ)
          (g : Fin k → E → ℝ) (hφ : Continuous φ) (ha : ∀ (y : E), Continuous (a y))
          (hg : ∀ (i : Fin k), Continuous (g i)),
          have update := DPTheory.PureDPNonEuclideanSCO.PrivateMirror.step K hc ⋯ η φ a g hφ ha hg;
          have M := DPTheory.PureDPNonEuclideanSCO.PrivateMirror.release ε s update x;
          DPTheory.ProbPureDP M DPTheory.HammingAdj ε ∧ ∀ (S : Fin n → Z), ∀ᵐ (y : E) ∂M S, y ∈ K
```

### `DPTheory.PureDPNonEuclideanSCO.infinity_pinching` (`theorem`, L3577)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.infinity_pinching :
∀ {m b : ℕ} (hmb : m ≤ b) (X : Matrix (Fin m) (Fin b) ℝ),
  DPTheory.HG08.linfNorm (DPTheory.HG08.matDiag hmb X) ≤ DPTheory.HG08.schattenInfNorm X
```

### `DPTheory.PureDPNonEuclideanSCO.Spectral.Guarantee.mono` (`theorem`, L3587)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Spectral.Guarantee.mono :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] [inst_1 : DecidableEq Z] {n d : ℕ}
  {B : DPTheory.PureDPNonEuclideanSCO.BodyGibbs.Body d} {ε a b : ℝ} {loss : Z → (Fin d → ℝ) → ℝ},
  DPTheory.PureDPNonEuclideanSCO.Spectral.Guarantee B n ε a loss →
    a ≤ b → DPTheory.PureDPNonEuclideanSCO.Spectral.Guarantee B n ε b loss
```

### `DPTheory.PureDPNonEuclideanSCO.Spectral.one_upper` (`theorem`, L3593)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Spectral.one_upper :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] [inst_1 : DecidableEq Z] {m n d : ℕ}
  (G : DPTheory.PureDPNonEuclideanSCO.Spectral.Geometry d m) {ε : ℝ},
  1 ≤ m →
    1 ≤ n →
      0 < ε →
        ∀ {loss : Z → (Fin d → ℝ) → ℝ},
          DPTheory.PureDPNonEuclideanSCO.Spectral.Admissible
              (DPTheory.PureDPNonEuclideanSCO.Spectral.ball G ⋯) loss →
            DPTheory.PureDPNonEuclideanSCO.Spectral.Guarantee
              (DPTheory.PureDPNonEuclideanSCO.Spectral.ball G ⋯) n ε
              (2 * Real.exp 1 * √((max 2 (Real.log ↑m) + 1) / ↑n)) loss
```

### `DPTheory.PureDPNonEuclideanSCO.Spectral.conjugate_even_upper` (`theorem`, L3627)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Spectral.conjugate_even_upper :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] [inst_1 : DecidableEq Z] {m n d : ℕ}
  (G : DPTheory.PureDPNonEuclideanSCO.Spectral.Geometry d m) {ε : ℝ},
  1 ≤ m →
    1 ≤ n →
      0 < ε →
        ∀ {v : ℕ},
          Even v →
            ∀ (hv2 : 2 ≤ v) {loss : Z → (Fin d → ℝ) → ℝ},
              DPTheory.PureDPNonEuclideanSCO.Spectral.Admissible
                  (DPTheory.PureDPNonEuclideanSCO.Spectral.ball G ⋯) loss →
                DPTheory.PureDPNonEuclideanSCO.Spectral.Guarantee
                  (DPTheory.PureDPNonEuclideanSCO.Spectral.ball G ⋯) n ε (2 * √((↑v - 1) / ↑n)) loss
```

### `DPTheory.PureDPNonEuclideanSCO.linear_rate_comparison` (`theorem`, L3641)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.linear_rate_comparison :
∀ {p m b E H : ℝ},
  2 ≤ p →
    1 ≤ m →
      1 ≤ b →
        0 < E →
          1 ≤ H →
            have a := (m * b / E ^ 2) ^ (1 / p);
            have c := m ^ (1 - 1 / p) * √b / E;
            min 1 (min a c) ≤ DPTheory.HG08.minimaxPrivRate p m b E H ∧
              DPTheory.HG08.minimaxPrivRate p m b E H ≤ √H * min 1 (min a c)
```

### `DPTheory.PureDPNonEuclideanSCO.SmallPower.dilation_mass` (`theorem`, L3696)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.SmallPower.dilation_mass :
∀ {p : ℝ} {m b : ℕ},
  0 < p →
    ∀ (X : Matrix (Fin m) (Fin b) ℝ),
      ∑ i, |⋯.eigenvalues i| ^ p = 2 * DPTheory.HG08.schattenNorm p X ^ p
```

### `DPTheory.PureDPNonEuclideanSCO.SmallPower.below_tangent` (`theorem`, L3740)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.SmallPower.below_tangent :
∀ {p : ℝ},
  1 < p →
    ∀ (x y : ℝ), |y| ^ p + DPTheory.PureDPNonEuclideanSCO.SmallPower.slope p y * (x - y) ≤ |x| ^ p
```

### `DPTheory.PureDPNonEuclideanSCO.SmallPower.tangent_gap` (`theorem`, L3765)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.SmallPower.tangent_gap :
∀ {p : ℝ},
  1 < p →
    p ≤ 2 →
      ∀ (x y : ℝ),
        |y| ^ p + DPTheory.PureDPNonEuclideanSCO.SmallPower.slope p y * (x - y) +
            p * (p - 1) / 4 * ((x - y) ^ 2 * max |x| |y| ^ (p - 2)) ≤
          |x| ^ p
```

### `DPTheory.PureDPNonEuclideanSCO.SmallPower.left_orth` (`theorem`, L3774)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.SmallPower.left_orth :
∀ {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (h : A.IsHermitian),
  (DPTheory.PureDPNonEuclideanSCO.SmallPower.frame h).transpose *
      DPTheory.PureDPNonEuclideanSCO.SmallPower.frame h =
    1
```

### `DPTheory.PureDPNonEuclideanSCO.SmallPower.right_orth` (`theorem`, L3778)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.SmallPower.right_orth :
∀ {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (h : A.IsHermitian),
  DPTheory.PureDPNonEuclideanSCO.SmallPower.frame h *
      (DPTheory.PureDPNonEuclideanSCO.SmallPower.frame h).transpose =
    1
```

### `DPTheory.PureDPNonEuclideanSCO.SmallPower.decomp` (`theorem`, L3785)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.SmallPower.decomp :
∀ {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (h : A.IsHermitian),
  DPTheory.PureDPNonEuclideanSCO.SmallPower.spectral h h.eigenvalues = A
```

### `DPTheory.PureDPNonEuclideanSCO.SmallPower.row_sum` (`theorem`, L3793)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.SmallPower.row_sum :
∀ {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ} (h : A.IsHermitian) (g : B.IsHermitian) (i : Fin d),
  ∑ j, DPTheory.PureDPNonEuclideanSCO.SmallPower.overlap h g i j ^ 2 = 1
```

### `DPTheory.PureDPNonEuclideanSCO.SmallPower.swap` (`theorem`, L3801)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.SmallPower.swap :
∀ {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ} (h : A.IsHermitian) (g : B.IsHermitian) (i j : Fin d),
  DPTheory.PureDPNonEuclideanSCO.SmallPower.overlap h g i j =
    DPTheory.PureDPNonEuclideanSCO.SmallPower.overlap g h j i
```

### `DPTheory.PureDPNonEuclideanSCO.SmallPower.rows` (`theorem`, L3807)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.SmallPower.rows :
∀ {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ} (h : A.IsHermitian) (g : B.IsHermitian) (f : Fin d → ℝ),
  ∑ i, ∑ j, f i * DPTheory.PureDPNonEuclideanSCO.SmallPower.overlap h g i j ^ 2 = ∑ i, f i
```

### `DPTheory.PureDPNonEuclideanSCO.SmallPower.cols` (`theorem`, L3811)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.SmallPower.cols :
∀ {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ} (h : A.IsHermitian) (g : B.IsHermitian) (f : Fin d → ℝ),
  ∑ i, ∑ j, f j * DPTheory.PureDPNonEuclideanSCO.SmallPower.overlap h g i j ^ 2 = ∑ j, f j
```

### `DPTheory.PureDPNonEuclideanSCO.SmallPower.rot_ip` (`theorem`, L3817)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.SmallPower.rot_ip :
∀ {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ} (h : A.IsHermitian) (g : B.IsHermitian)
  (X Y : Matrix (Fin d) (Fin d) ℝ),
  DPTheory.HG08.matIP (DPTheory.PureDPNonEuclideanSCO.SmallPower.rot h g X)
      (DPTheory.PureDPNonEuclideanSCO.SmallPower.rot h g Y) =
    DPTheory.HG08.matIP X Y
```

### `DPTheory.PureDPNonEuclideanSCO.SmallPower.rot_right` (`theorem`, L3826)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.SmallPower.rot_right :
∀ {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ} (h : A.IsHermitian) (g : B.IsHermitian) (v : Fin d → ℝ)
  (i j : Fin d),
  DPTheory.PureDPNonEuclideanSCO.SmallPower.rot h g
      (DPTheory.PureDPNonEuclideanSCO.SmallPower.spectral g v) i j =
    v j * DPTheory.PureDPNonEuclideanSCO.SmallPower.overlap h g i j
```

### `DPTheory.PureDPNonEuclideanSCO.SmallPower.rot_diff` (`theorem`, L3832)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.SmallPower.rot_diff :
∀ {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ} (h : A.IsHermitian) (g : B.IsHermitian) (i j : Fin d),
  DPTheory.PureDPNonEuclideanSCO.SmallPower.rot h g (A - B) i j =
    (h.eigenvalues i - g.eigenvalues j) * DPTheory.PureDPNonEuclideanSCO.SmallPower.overlap h g i j
```

### `DPTheory.PureDPNonEuclideanSCO.SmallPower.rot_row_sq` (`theorem`, L3845)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.SmallPower.rot_row_sq :
∀ {d : ℕ} {A B C : Matrix (Fin d) (Fin d) ℝ} (h : A.IsHermitian) (g : B.IsHermitian)
  (k : C.IsHermitian) (i : Fin d),
  ∑ j, DPTheory.PureDPNonEuclideanSCO.SmallPower.rot h g C i j ^ 2 =
    ∑ j, k.eigenvalues j ^ 2 * DPTheory.PureDPNonEuclideanSCO.SmallPower.overlap h k i j ^ 2
```

### `DPTheory.PureDPNonEuclideanSCO.SmallPower.weighted_young` (`theorem`, L3864)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.SmallPower.weighted_young :
∀ {p : ℝ},
  1 < p →
    p ≤ 2 →
      ∀ (x z : ℝ),
        |x| ^ (2 - p) * z ^ 2 ≤
          (2 - p) / p * |x| ^ p + 2 * (p - 1) / p * |z| ^ DPTheory.HG08.dualExp p
```

### `DPTheory.PureDPNonEuclideanSCO.SmallPower.weight_rows` (`theorem`, L3875)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.SmallPower.weight_rows :
∀ {p : ℝ} {d : ℕ} {A B C : Matrix (Fin d) (Fin d) ℝ},
  1 < p →
    p ≤ 2 →
      ∀ (h : A.IsHermitian) (g : B.IsHermitian) (k : C.IsHermitian),
        DPTheory.PureDPNonEuclideanSCO.SmallPower.mass h p ≤ 2 →
          DPTheory.PureDPNonEuclideanSCO.SmallPower.mass k (DPTheory.HG08.dualExp p) ≤ 2 →
            ∑ i,
                ∑ j,
                  |h.eigenvalues i| ^ (2 - p) *
                    DPTheory.PureDPNonEuclideanSCO.SmallPower.rot h g C i j ^ 2 ≤
              2
```

### `DPTheory.PureDPNonEuclideanSCO.SmallPower.weight_sum` (`theorem`, L3896)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.SmallPower.weight_sum :
∀ {p : ℝ} {d : ℕ} {A B C : Matrix (Fin d) (Fin d) ℝ},
  1 < p →
    p ≤ 2 →
      ∀ (h : A.IsHermitian) (g : B.IsHermitian) (k : C.IsHermitian),
        DPTheory.PureDPNonEuclideanSCO.SmallPower.mass h p ≤ 2 →
          DPTheory.PureDPNonEuclideanSCO.SmallPower.mass g p ≤ 2 →
            DPTheory.PureDPNonEuclideanSCO.SmallPower.mass k (DPTheory.HG08.dualExp p) ≤ 2 →
              ∑ i,
                  ∑ j,
                    max |h.eigenvalues i| |g.eigenvalues j| ^ (2 - p) *
                      DPTheory.PureDPNonEuclideanSCO.SmallPower.rot h g C i j ^ 2 ≤
                4
```

### `DPTheory.PureDPNonEuclideanSCO.SmallPower.cross_term` (`theorem`, L3918)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.SmallPower.cross_term :
∀ (p t u v w : ℝ),
  0 ≤ w →
    (w = 0 → u = 0) →
      2 * t * (u * v) ≤ 4 * (u ^ 2 * w ^ (p - 2)) + t ^ 2 / 4 * (w ^ (2 - p) * v ^ 2)
```

### `DPTheory.PureDPNonEuclideanSCO.SmallPower.weighted_dual` (`theorem`, L3931)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.SmallPower.weighted_dual :
∀ {p : ℝ} {d : ℕ} {A B C : Matrix (Fin d) (Fin d) ℝ},
  1 < p →
    p ≤ 2 →
      ∀ (h : A.IsHermitian) (g : B.IsHermitian) (k : C.IsHermitian),
        DPTheory.PureDPNonEuclideanSCO.SmallPower.mass h p ≤ 2 →
          DPTheory.PureDPNonEuclideanSCO.SmallPower.mass g p ≤ 2 →
            DPTheory.PureDPNonEuclideanSCO.SmallPower.mass k (DPTheory.HG08.dualExp p) ≤ 2 →
              DPTheory.HG08.matIP (A - B) C ^ 2 ≤
                4 * DPTheory.PureDPNonEuclideanSCO.SmallPower.W p h g
```

### `DPTheory.PureDPNonEuclideanSCO.SmallPower.matrix_tangent` (`theorem`, L3950)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.SmallPower.matrix_tangent :
∀ {p : ℝ} {d : ℕ} {A B C : Matrix (Fin d) (Fin d) ℝ},
  1 < p →
    p ≤ 2 →
      ∀ (h : A.IsHermitian) (g : B.IsHermitian) (k : C.IsHermitian),
        DPTheory.PureDPNonEuclideanSCO.SmallPower.mass h p ≤ 2 →
          DPTheory.PureDPNonEuclideanSCO.SmallPower.mass g p ≤ 2 →
            DPTheory.PureDPNonEuclideanSCO.SmallPower.mass k (DPTheory.HG08.dualExp p) ≤ 2 →
              DPTheory.PureDPNonEuclideanSCO.SmallPower.mass g p +
                    DPTheory.HG08.matIP (A - B)
                      (DPTheory.PureDPNonEuclideanSCO.SmallPower.spectral g
                        (DPTheory.PureDPNonEuclideanSCO.SmallPower.slope p ∘ g.eigenvalues)) +
                  p * (p - 1) / 16 * DPTheory.HG08.matIP (A - B) C ^ 2 ≤
                DPTheory.PureDPNonEuclideanSCO.SmallPower.mass h p
```

### `DPTheory.PureDPNonEuclideanSCO.SmallPower.dilation_ip` (`theorem`, L3973)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.SmallPower.dilation_ip :
∀ {m b : ℕ} (X Z : Matrix (Fin m) (Fin b) ℝ),
  DPTheory.HG08.matIP (DPTheory.HG08.matDilate X) (DPTheory.HG08.matDilate Z) =
    2 * DPTheory.HG08.matIP X Z
```

### `DPTheory.PureDPNonEuclideanSCO.SmallPower.dilation_le` (`theorem`, L3986)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.SmallPower.dilation_le :
∀ {p : ℝ} {m b : ℕ},
  0 < p →
    ∀ {X : Matrix (Fin m) (Fin b) ℝ},
      DPTheory.HG08.schattenNorm p X ≤ 1 → DPTheory.PureDPNonEuclideanSCO.SmallPower.mass ⋯ p ≤ 2
```

### `DPTheory.PureDPNonEuclideanSCO.SmallPower.schatten_ball_midpoint` (`theorem`, L3994)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.SmallPower.schatten_ball_midpoint :
∀ {p : ℝ} {m b : ℕ},
  1 < p →
    p ≤ 2 →
      ∀ (X Y : Matrix (Fin m) (Fin b) ℝ),
        DPTheory.HG08.schattenNorm p X ≤ 1 →
          DPTheory.HG08.schattenNorm p Y ≤ 1 →
            DPTheory.HG08.schattenNorm p ((1 / 2) • (X + Y)) ^ p ≤
              (DPTheory.HG08.schattenNorm p X ^ p + DPTheory.HG08.schattenNorm p Y ^ p) / 2 -
                p * (p - 1) / 32 * DPTheory.HG08.schattenNorm p (X - Y) ^ 2
```

### `DPTheory.PureDPNonEuclideanSCO.SmallPower.schatten_small_upper` (`theorem`, L4030)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.SmallPower.schatten_small_upper :
∀ {p : ℝ} {m b : ℕ} {Z : Type u_1} [inst : MeasurableSpace Z] [inst_1 : DecidableEq Z] {n : ℕ}
  {r ε : ℝ},
  1 ≤ m →
    1 ≤ n →
      ∀ (hp : 1 ≤ p),
        p ≤ r →
          1 < r →
            r ≤ 2 →
              0 < ε →
                ∀ {loss : Z → (Fin (m * b) → ℝ) → ℝ},
                  DPTheory.PureDPNonEuclideanSCO.Spectral.Admissible
                      (DPTheory.PureDPNonEuclideanSCO.Spectral.ball
                        (DPTheory.PureDPNonEuclideanSCO.Spectral.rectangular m b) ⋯)
                      loss →
                    DPTheory.PureDPNonEuclideanSCO.Spectral.Guarantee
                      (DPTheory.PureDPNonEuclideanSCO.Spectral.ball
                        (DPTheory.PureDPNonEuclideanSCO.Spectral.rectangular m b) ⋯)
                      n ε (DPTheory.PureDPNonEuclideanSCO.SmallPower.matrixCost m n p r) loss
```

### `DPTheory.PureDPNonEuclideanSCO.Spectral.norm_topology` (`theorem`, L4100)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Spectral.norm_topology :
∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E],
  inferInstance = moduleTopology ℝ E
```

### `DPTheory.PureDPNonEuclideanSCO.Spectral.privacy_lower` (`theorem`, L4104)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Spectral.privacy_lower :
∀ {d m n : ℕ} (G : DPTheory.PureDPNonEuclideanSCO.Spectral.Geometry d m) {p ε : ℝ},
  DPTheory.PureDPNonEuclideanSCO.Spectral.Valid p →
    1 ≤ d →
      1 ≤ n →
        0 < ε →
          ∀ (M : (Fin n → Option (Fin d → ℝ)) → MeasureTheory.Measure (Fin d → ℝ)),
            DPTheory.ProbPureDP M DPTheory.HammingAdj ε →
              (∀ (S : Fin n → Option (Fin d → ℝ)),
                  ∀ᵐ (x : Fin d → ℝ) ∂M S,
                    DPTheory.PureDPNonEuclideanSCO.Spectral.gauge p (G.σ x) ≤ 1) →
                ∃ v γ,
                  DPTheory.PureDPNonEuclideanSCO.Spectral.gauge p (G.σ v) ≤ 1 ∧
                    min 1 (↑d / (↑n * ε)) / 256 ≤
                      ∫ (S : Fin n → Bool),
                        ∫ (x : Fin d → ℝ),
                          ↑γ *
                            DPTheory.PureDPNonEuclideanSCO.Spectral.gauge p
                              (G.σ
                                (x -
                                  v)) ∂M
                            (DPTheory.PureDPNonEuclideanSCO.activeData v
                              S) ∂DPTheory.PureDPNonEuclideanSCO.activation γ n
```

### `DPTheory.PureDPNonEuclideanSCO.SmallPower.kappa_bounds` (`theorem`, L4162)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.SmallPower.kappa_bounds :
∀ {m : ℕ} {p : ℝ},
  1 ≤ p →
    p ≤ 2 →
      1 ≤ m →
        1 / 2 ≤ DPTheory.PureDPNonEuclideanSCO.SmallPower.kappa p m ∧
          DPTheory.PureDPNonEuclideanSCO.SmallPower.kappa p m ≤ Real.log (2 * ↑m) ∧
            DPTheory.PureDPNonEuclideanSCO.SmallPower.kappa p m * (1 - 1 / p) ≤ 1
```

### `DPTheory.PureDPNonEuclideanSCO.SmallPower.tune` (`theorem`, L4178)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.SmallPower.tune :
∀ {m : ℕ} {p : ℝ},
  1 ≤ p →
    p ≤ 2 →
      1 ≤ m →
        ∃ r,
          p ≤ r ∧
            1 < r ∧
              r ≤ 2 ∧
                ↑m ^ (1 / p - 1 / r) ≤ Real.exp 1 ∧
                  1 ≤ 2 * DPTheory.PureDPNonEuclideanSCO.SmallPower.kappa p m * (r - 1)
```

### `DPTheory.PureDPNonEuclideanSCO.SmallPower.tuned_cost` (`theorem`, L4216)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.SmallPower.tuned_cost :
∀ {m n : ℕ} {p : ℝ},
  1 ≤ p →
    p ≤ 2 →
      1 ≤ m →
        1 ≤ n →
          ∃ r,
            p ≤ r ∧
              1 < r ∧
                r ≤ 2 ∧
                  DPTheory.PureDPNonEuclideanSCO.SmallPower.cost m n p r ≤
                      8 * Real.exp 1 * √(DPTheory.PureDPNonEuclideanSCO.SmallPower.kappa p m / ↑n) ∧
                    DPTheory.PureDPNonEuclideanSCO.SmallPower.matrixCost m n p r ≤
                      8 * Real.exp 1 * √(DPTheory.PureDPNonEuclideanSCO.SmallPower.kappa p m / ↑n)
```

### `DPTheory.PureDPNonEuclideanSCO.SmallPower.vector_kappa_upper` (`theorem`, L4244)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.SmallPower.vector_kappa_upper :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] [inst_1 : DecidableEq Z] {m n : ℕ} {p ε : ℝ}
  (hp : 1 ≤ p),
  p ≤ 2 →
    1 ≤ m →
      1 ≤ n →
        0 < ε →
          ∀ {loss : Z → (Fin m → ℝ) → ℝ},
            DPTheory.PureDPNonEuclideanSCO.Spectral.Admissible
                (DPTheory.PureDPNonEuclideanSCO.Spectral.ball
                  (DPTheory.PureDPNonEuclideanSCO.Spectral.vector m) ⋯)
                loss →
              DPTheory.PureDPNonEuclideanSCO.Spectral.Guarantee
                (DPTheory.PureDPNonEuclideanSCO.Spectral.ball
                  (DPTheory.PureDPNonEuclideanSCO.Spectral.vector m) ⋯)
                n ε (8 * Real.exp 1 * √(DPTheory.PureDPNonEuclideanSCO.SmallPower.kappa p m / ↑n))
                loss
```

### `DPTheory.PureDPNonEuclideanSCO.SmallPower.schatten_kappa_upper` (`theorem`, L4252)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.SmallPower.schatten_kappa_upper :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] [inst_1 : DecidableEq Z] {m b n : ℕ} {p ε : ℝ}
  (hp : 1 ≤ p),
  p ≤ 2 →
    1 ≤ m →
      1 ≤ n →
        0 < ε →
          ∀ {loss : Z → (Fin (m * b) → ℝ) → ℝ},
            DPTheory.PureDPNonEuclideanSCO.Spectral.Admissible
                (DPTheory.PureDPNonEuclideanSCO.Spectral.ball
                  (DPTheory.PureDPNonEuclideanSCO.Spectral.rectangular m b) ⋯)
                loss →
              DPTheory.PureDPNonEuclideanSCO.Spectral.Guarantee
                (DPTheory.PureDPNonEuclideanSCO.Spectral.ball
                  (DPTheory.PureDPNonEuclideanSCO.Spectral.rectangular m b) ⋯)
                n ε (8 * Real.exp 1 * √(DPTheory.PureDPNonEuclideanSCO.SmallPower.kappa p m / ↑n))
                loss
```

### `DPTheory.PureDPNonEuclideanSCO.Signs.statistical_calibration` (`theorem`, L4268)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Signs.statistical_calibration :
∀ {d n : ℕ} {p : ℝ},
  2 ≤ d →
    1 ≤ n →
      1 ≤ p →
        p ≤ 2 →
          ∃ m,
            2 ≤ m ∧
              m ≤ d ∧
                Real.exp (-2) / 16 *
                    min 1 √(DPTheory.PureDPNonEuclideanSCO.SmallPower.kappa p d / ↑n) ≤
                  DPTheory.PureDPNonEuclideanSCO.Signs.factor m p *
                    (DPTheory.PureDPNonEuclideanSCO.Signs.bias m n / 8)
```

### `DPTheory.PureDPNonEuclideanSCO.Endpoint.near_infty` (`theorem`, L4341)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Endpoint.near_infty :
∀ {m n : ℕ},
  1 ≤ m →
    1 ≤ n →
      ∃ p,
        2 ≤ p ∧
          ↑m ^ (1 / p) ≤ 1 + DPTheory.PureDPNonEuclideanSCO.Endpoint.sampling m n / 100 ∧
            DPTheory.PureDPNonEuclideanSCO.Endpoint.sampling m n / 2 ≤
              DPTheory.HG08.statRate p ↑m ↑n
```

### `DPTheory.PureDPNonEuclideanSCO.Endpoint.shift` (`theorem`, L4374)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Endpoint.shift :
∀ {E : Type u_1} [inst : MeasurableSpace E] {n : ℕ} (loss : E → E → ℝ),
  Measurable (Function.uncurry loss) →
    ∀ (f : E → E),
      Measurable f →
        ∀ (M : (Fin n → E) → MeasureTheory.Measure E),
          (∀ (S : Fin n → E), MeasureTheory.IsProbabilityMeasure (M S)) →
            ∀ (D : MeasureTheory.Measure E) [MeasureTheory.IsProbabilityMeasure D] (u : E),
              (∀ (S : Fin n → E), ∀ᵐ (x : E) ∂M S, ∀ᵐ (z : E) ∂D, |loss z (f x)| ≤ 1) →
                (∀ᵐ (z : E) ∂D, |loss z u| ≤ 1) →
                  ∀ {t : ℝ},
                    0 < t →
                      (∀ᵐ (z : E) ∂D, |loss z u - loss z (f u)| ≤ t / 100) →
                        (t / 40 ≤
                            ∫ (S : Fin n → E),
                              ∫ (x : E),
                                ∫ (z : E),
                                  loss z x -
                                    loss z
                                      u ∂D ∂MeasureTheory.Measure.map f
                                  (M S) ∂MeasureTheory.Measure.pi fun x => D) →
                          t / 100 ≤
                            ∫ (S : Fin n → E),
                              ∫ (x : E),
                                ∫ (z : E),
                                  loss z (f x) -
                                    loss z (f u) ∂D ∂M S ∂MeasureTheory.Measure.pi fun x => D
```

### `DPTheory.PureDPNonEuclideanSCO.Endpoint.vector_infinity_lower` (`theorem`, L4436)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Endpoint.vector_infinity_lower :
∀ {m n : ℕ},
  1 ≤ m →
    1 ≤ n →
      ∀ (M : (Fin n → Fin m → ℝ) → MeasureTheory.Measure (Fin m → ℝ)),
        (∀ (S : Fin n → Fin m → ℝ), MeasureTheory.IsProbabilityMeasure (M S)) →
          (∀ (S : Fin n → Fin m → ℝ), ∀ᵐ (x : Fin m → ℝ) ∂M S, DPTheory.HG08.linfNorm x ≤ 1) →
            ∃ D,
              ∃ (_ : MeasureTheory.IsProbabilityMeasure D),
                ∃ u c,
                  0 < c ∧
                    (∀ᵐ (z : Fin m → ℝ) ∂D, DPTheory.HG08.lpNorm 1 (c • z) ≤ 1) ∧
                      DPTheory.HG08.linfNorm u ≤ 1 ∧
                        DPTheory.PureDPNonEuclideanSCO.Endpoint.sampling m n / 100 ≤
                          ∫ (S : Fin n → Fin m → ℝ),
                            ∫ (x : Fin m → ℝ),
                              ∫ (z : Fin m → ℝ),
                                DPTheory.HG08.linLoss (c • z) x -
                                  DPTheory.HG08.linLoss (c • z)
                                    u ∂D ∂M S ∂MeasureTheory.Measure.pi fun x => D
```

### `DPTheory.PureDPNonEuclideanSCO.Endpoint.matIP_scale` (`theorem`, L4495)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Endpoint.matIP_scale :
∀ {m b : ℕ} (c : ℝ) (Z X : Matrix (Fin m) (Fin b) ℝ),
  DPTheory.HG08.matIP (c • Z) X = c * DPTheory.HG08.matIP Z X
```

### `DPTheory.PureDPNonEuclideanSCO.Endpoint.matIP_scale'` (`theorem`, L4499)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Endpoint.matIP_scale' :
∀ {m b : ℕ} (c : ℝ) (Z X : Matrix (Fin m) (Fin b) ℝ),
  DPTheory.HG08.matIP Z (c • X) = c * DPTheory.HG08.matIP Z X
```

### `DPTheory.PureDPNonEuclideanSCO.Endpoint.schatten_infinity_lower` (`theorem`, L4503)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Endpoint.schatten_infinity_lower :
∀ {m b n : ℕ},
  1 ≤ m →
    m ≤ b →
      1 ≤ n →
        ∀
          (M :
            (Fin n → Matrix (Fin m) (Fin b) ℝ) → MeasureTheory.Measure (Matrix (Fin m) (Fin b) ℝ)),
          (∀ (S : Fin n → Matrix (Fin m) (Fin b) ℝ), MeasureTheory.IsProbabilityMeasure (M S)) →
            (∀ (S : Fin n → Matrix (Fin m) (Fin b) ℝ),
                ∀ᵐ (x : Matrix (Fin m) (Fin b) ℝ) ∂M S, DPTheory.HG08.schattenInfNorm x ≤ 1) →
              ∃ D,
                ∃ (_ : MeasureTheory.IsProbabilityMeasure D),
                  ∃ u c,
                    0 < c ∧
                      (∀ᵐ (z : Matrix (Fin m) (Fin b) ℝ) ∂D,
                          DPTheory.HG08.schattenNorm 1 (c • z) ≤ 1) ∧
                        DPTheory.HG08.schattenInfNorm u ≤ 1 ∧
                          DPTheory.PureDPNonEuclideanSCO.Endpoint.sampling m n / 100 ≤
                            ∫ (S : Fin n → Matrix (Fin m) (Fin b) ℝ),
                              ∫ (x : Matrix (Fin m) (Fin b) ℝ),
                                ∫ (z : Matrix (Fin m) (Fin b) ℝ),
                                  DPTheory.HG08.matLinLoss (c • z) x -
                                    DPTheory.HG08.matLinLoss (c • z)
                                      u ∂D ∂M S ∂MeasureTheory.Measure.pi fun x => D
```

### `DPTheory.PureDPNonEuclideanSCO.vector_linear_lower` (`theorem`, L4568)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.vector_linear_lower :
∀ {m n : ℕ} {p ε δ : ℝ},
  1 ≤ m →
    1 ≤ n →
      2 < p →
        0 < ε →
          ε ≤ 1 →
            0 < δ →
              δ ≤ 1 / (400 * ↑n) →
                ∀ (M : (Fin n → Fin m → ℝ) → MeasureTheory.Measure (Fin m → ℝ)),
                  DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
                    (∀ (S : Fin n → Fin m → ℝ),
                        ∀ᵐ (x : Fin m → ℝ) ∂M S, DPTheory.HG08.lpNorm p x ≤ 1) →
                      ∃ D,
                        ∃ (_ : MeasureTheory.IsProbabilityMeasure D),
                          ∃ u,
                            (∀ᵐ (z : Fin m → ℝ) ∂D,
                                DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp p) z ≤ 1) ∧
                              DPTheory.HG08.lpNorm p u ≤ 1 ∧
                                10 ^ (-74) / 2 *
                                    min 1
                                      (DPTheory.HG08.statRate p ↑m ↑n +
                                        DPTheory.PureDPNonEuclideanSCO.linearPrivacy p (↑m) 1
                                          (↑n * ε)) ≤
                                  ∫ (S : Fin n → Fin m → ℝ),
                                    ∫ (x : Fin m → ℝ),
                                      ∫ (z : Fin m → ℝ),
                                        DPTheory.HG08.linLoss z x -
                                          DPTheory.HG08.linLoss z
                                            u ∂D ∂M S ∂MeasureTheory.Measure.pi fun x => D
```

### `DPTheory.PureDPNonEuclideanSCO.schatten_linear_lower` (`theorem`, L4588)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.schatten_linear_lower :
∀ {m b n : ℕ} {p ε δ : ℝ},
  1 ≤ m →
    m ≤ b →
      1 ≤ n →
        2 < p →
          0 < ε →
            ε ≤ 1 →
              0 < δ →
                δ ≤ 1 / (400 * ↑n) →
                  ∀
                    (M :
                      (Fin n → Matrix (Fin m) (Fin b) ℝ) →
                        MeasureTheory.Measure (Matrix (Fin m) (Fin b) ℝ)),
                    DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
                      (∀ (S : Fin n → Matrix (Fin m) (Fin b) ℝ),
                          ∀ᵐ (x : Matrix (Fin m) (Fin b) ℝ) ∂M S,
                            DPTheory.HG08.schattenNorm p x ≤ 1) →
                        ∃ D,
                          ∃ (_ : MeasureTheory.IsProbabilityMeasure D),
                            ∃ u,
                              (∀ᵐ (z : Matrix (Fin m) (Fin b) ℝ) ∂D,
                                  DPTheory.HG08.schattenNorm (DPTheory.HG08.dualExp p) z ≤ 1) ∧
                                DPTheory.HG08.schattenNorm p u ≤ 1 ∧
                                  10 ^ (-122) / 2 *
                                      min 1
                                        (DPTheory.HG08.statRate p ↑m ↑n +
                                          DPTheory.PureDPNonEuclideanSCO.linearPrivacy p (↑m) (↑b)
                                            (↑n * ε)) ≤
                                    ∫ (S : Fin n → Matrix (Fin m) (Fin b) ℝ),
                                      ∫ (x : Matrix (Fin m) (Fin b) ℝ),
                                        ∫ (z : Matrix (Fin m) (Fin b) ℝ),
                                          DPTheory.HG08.matLinLoss z x -
                                            DPTheory.HG08.matLinLoss z
                                              u ∂D ∂M S ∂MeasureTheory.Measure.pi fun x => D
```

### `DPTheory.PureDPNonEuclideanSCO.Endpoint.singleton` (`theorem`, L4707)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Endpoint.singleton :
∀ {p : ℝ}, 1 ≤ p → ∀ (x : Fin 1 → ℝ), DPTheory.HG08.lpNorm p x = DPTheory.HG08.linfNorm x
```

### `DPTheory.PureDPNonEuclideanSCO.Endpoint.vector_singleton_lower` (`theorem`, L4714)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Endpoint.vector_singleton_lower :
∀ {n : ℕ} {p : ℝ},
  1 ≤ p →
    1 ≤ n →
      ∀ (M : (Fin n → Fin 1 → ℝ) → MeasureTheory.Measure (Fin 1 → ℝ)),
        (∀ (S : Fin n → Fin 1 → ℝ), MeasureTheory.IsProbabilityMeasure (M S)) →
          (∀ (S : Fin n → Fin 1 → ℝ), ∀ᵐ (x : Fin 1 → ℝ) ∂M S, DPTheory.HG08.lpNorm p x ≤ 1) →
            ∃ D,
              ∃ (_ : MeasureTheory.IsProbabilityMeasure D),
                ∃ u c,
                  0 < c ∧
                    (∀ᵐ (z : Fin 1 → ℝ) ∂D, DPTheory.HG08.lpNorm 1 (c • z) ≤ 1) ∧
                      DPTheory.HG08.lpNorm p u ≤ 1 ∧
                        DPTheory.PureDPNonEuclideanSCO.Endpoint.sampling 1 n / 100 ≤
                          ∫ (S : Fin n → Fin 1 → ℝ),
                            ∫ (x : Fin 1 → ℝ),
                              ∫ (z : Fin 1 → ℝ),
                                DPTheory.HG08.linLoss (c • z) x -
                                  DPTheory.HG08.linLoss (c • z)
                                    u ∂D ∂M S ∂MeasureTheory.Measure.pi fun x => D
```

### `DPTheory.PureDPNonEuclideanSCO.Endpoint.schatten_singleton_lower` (`theorem`, L4725)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Endpoint.schatten_singleton_lower :
∀ {b n : ℕ} {p : ℝ},
  1 ≤ p →
    1 ≤ b →
      1 ≤ n →
        ∀
          (M :
            (Fin n → Matrix (Fin 1) (Fin b) ℝ) → MeasureTheory.Measure (Matrix (Fin 1) (Fin b) ℝ)),
          (∀ (S : Fin n → Matrix (Fin 1) (Fin b) ℝ), MeasureTheory.IsProbabilityMeasure (M S)) →
            (∀ (S : Fin n → Matrix (Fin 1) (Fin b) ℝ),
                ∀ᵐ (x : Matrix (Fin 1) (Fin b) ℝ) ∂M S, DPTheory.HG08.schattenNorm p x ≤ 1) →
              ∃ D,
                ∃ (_ : MeasureTheory.IsProbabilityMeasure D),
                  ∃ u c,
                    0 < c ∧
                      (∀ᵐ (z : Matrix (Fin 1) (Fin b) ℝ) ∂D,
                          DPTheory.HG08.schattenNorm 1 (c • z) ≤ 1) ∧
                        DPTheory.HG08.schattenNorm p u ≤ 1 ∧
                          DPTheory.PureDPNonEuclideanSCO.Endpoint.sampling 1 n / 100 ≤
                            ∫ (S : Fin n → Matrix (Fin 1) (Fin b) ℝ),
                              ∫ (x : Matrix (Fin 1) (Fin b) ℝ),
                                ∫ (z : Matrix (Fin 1) (Fin b) ℝ),
                                  DPTheory.HG08.matLinLoss (c • z) x -
                                    DPTheory.HG08.matLinLoss (c • z)
                                      u ∂D ∂M S ∂MeasureTheory.Measure.pi fun x => D
```

### `DPTheory.PureDPNonEuclideanSCO.Threshold.soft_error` (`theorem`, L4747)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Threshold.soft_error :
∀ {t : ℝ} (a e : ℝ),
  |e| ≤ t / 2 →
    |DPTheory.PureDPNonEuclideanSCO.Threshold.soft t (a + e) - a| ≤ 2 * t ∧
      |DPTheory.PureDPNonEuclideanSCO.Threshold.soft t (a + e) - a| ≤ |a|
```

### `DPTheory.PureDPNonEuclideanSCO.Threshold.interpolate` (`theorem`, L4755)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Threshold.interpolate :
∀ {m : ℕ} {t q : ℝ},
  1 < q →
    ∀ (x : Fin m → ℝ),
      DPTheory.HG08.linfNorm x ≤ 2 * t →
        DPTheory.HG08.lpNorm q x ^ q ≤ (2 * t) ^ (q - 1) * DPTheory.HG08.lpNorm 1 x
```

### `DPTheory.PureDPNonEuclideanSCO.Threshold.vector_soft_threshold` (`theorem`, L4768)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Threshold.vector_soft_threshold :
∀ {m : ℕ} {t q : ℝ},
  1 < q →
    ∀ (A E : Fin m → ℝ),
      DPTheory.HG08.linfNorm E ≤ t / 2 →
        DPTheory.HG08.lpNorm q
              ((fun i => DPTheory.PureDPNonEuclideanSCO.Threshold.soft t (A i + E i)) - A) ^
            q ≤
          4 * (2 * t) ^ (q - 1) * DPTheory.HG08.lpNorm 1 A
```

### `DPTheory.PureDPNonEuclideanSCO.Threshold.pairing` (`theorem`, L4782)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Threshold.pairing :
∀ {m b : ℕ} {t : ℝ},
  0 ≤ t →
    ∀ (G : Matrix (Fin m) (Fin b) ℝ),
      DPTheory.HG08.matIP (DPTheory.PureDPNonEuclideanSCO.Threshold.shrink t G)
          (DPTheory.HG08.spectralClip t G) =
        t * DPTheory.HG08.schattenNorm 1 (DPTheory.PureDPNonEuclideanSCO.Threshold.shrink t G)
```

### `DPTheory.PureDPNonEuclideanSCO.Threshold.schatten_soft_threshold` (`theorem`, L4833)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Threshold.schatten_soft_threshold :
∀ {m b : ℕ} {t q : ℝ},
  1 < q →
    ∀ (A E : Matrix (Fin m) (Fin b) ℝ),
      DPTheory.HG08.schattenInfNorm E ≤ t / 2 →
        DPTheory.HG08.schattenNorm q
              (DPTheory.PureDPNonEuclideanSCO.Threshold.shrink t (A + E) - A) ^
            q ≤
          4 * (2 * t) ^ (q - 1) * DPTheory.HG08.schattenNorm 1 A
```

### `DPTheory.PureDPNonEuclideanSCO.Descent.maximize` (`theorem`, L4889)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Descent.maximize :
∀ {d m : ℕ} {p : ℝ} (G : DPTheory.PureDPNonEuclideanSCO.Spectral.Geometry d m),
  2 ≤ p →
    ∀ (w : DPTheory.PureDPNonEuclideanSCO.Descent.Form d),
      ∃ x a,
        DPTheory.PureDPNonEuclideanSCO.Descent.radius G p x ≤ 1 ∧
          (∀ (y : DPTheory.PureDPNonEuclideanSCO.Descent.Vec d),
              DPTheory.PureDPNonEuclideanSCO.Descent.potential G p x + (a y - a x) ≤
                DPTheory.PureDPNonEuclideanSCO.Descent.potential G p y) ∧
            ∀ (y : DPTheory.PureDPNonEuclideanSCO.Descent.Vec d),
              DPTheory.PureDPNonEuclideanSCO.Descent.radius G p y ≤ 1 → w y - w x ≤ a y - a x
```

### `DPTheory.PureDPNonEuclideanSCO.Descent.constrained_mirror_regret` (`theorem`, L4969)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Descent.constrained_mirror_regret :
∀ {d m T : ℕ} {p η L : ℝ} (G : DPTheory.PureDPNonEuclideanSCO.Spectral.Geometry d m),
  2 ≤ p →
    0 ≤ η →
      0 ≤ L →
        ∀ (g : ℕ → DPTheory.PureDPNonEuclideanSCO.Descent.Form d),
          (∀ t < T,
              ∀ (x : DPTheory.PureDPNonEuclideanSCO.Descent.Vec d),
                |(g t) x| ≤ L * DPTheory.PureDPNonEuclideanSCO.Descent.radius G p x) →
            ∃ x a,
              x 0 = 0 ∧
                (∀ (t : ℕ), DPTheory.PureDPNonEuclideanSCO.Descent.radius G p (x t) ≤ 1) ∧
                  (∀ (t : ℕ) (y : DPTheory.PureDPNonEuclideanSCO.Descent.Vec d),
                      DPTheory.PureDPNonEuclideanSCO.Descent.potential G p (x t) +
                          ((a t) y - (a t) (x t)) ≤
                        DPTheory.PureDPNonEuclideanSCO.Descent.potential G p y) ∧
                    (∀ (t : ℕ),
                        IsMinOn
                          (fun y =>
                            η * (g t) y +
                              DPTheory.PureDPNonEuclideanSCO.divergence
                                (DPTheory.PureDPNonEuclideanSCO.Descent.potential G p) (⇑(a t)) y
                                (x t))
                          {y | DPTheory.PureDPNonEuclideanSCO.Descent.radius G p y ≤ 1}
                          (x (t + 1))) ∧
                      ∀ (u : DPTheory.PureDPNonEuclideanSCO.Descent.Vec d),
                        DPTheory.PureDPNonEuclideanSCO.Descent.radius G p u ≤ 1 →
                          η * ∑ t ∈ Finset.range T, ((g t) (x t) - (g t) u) ≤
                            1 / p +
                              ↑T *
                                (2 * ((η * L) ^ DPTheory.HG08.dualExp p / DPTheory.HG08.dualExp p))
```

### `DPTheory.PureDPNonEuclideanSCO.Descent.private_trajectory` (`theorem`, L5038)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Descent.private_trajectory :
∀ {d m T : ℕ} {p η L : ℝ} {Z : Type u_1} [inst : DecidableEq Z] {k : ℕ} [inst_1 : NeZero k]
  (G : DPTheory.PureDPNonEuclideanSCO.Spectral.Geometry d m),
  2 ≤ p →
    ∀ {ε : ℝ},
      0 ≤ ε →
        ∀ (s : Z → Fin k → ℝ),
          (∀ (z : Z) (i : Fin k), |s z i| ≤ 1) →
            0 ≤ η →
              0 ≤ L →
                ∀ (g : Fin k → DPTheory.PureDPNonEuclideanSCO.Descent.Form d),
                  (∀ (i : Fin k) (x : DPTheory.PureDPNonEuclideanSCO.Descent.Vec d),
                      |(g i) x| ≤ L * DPTheory.PureDPNonEuclideanSCO.Descent.radius G p x) →
                    ∃ x a,
                      DPTheory.ProbPureDP
                          (fun S =>
                            MeasureTheory.Measure.map x
                              (DPTheory.PureDPNonEuclideanSCO.PrivateMirror.transcript ε s S))
                          DPTheory.HammingAdj ε ∧
                        ∀ (I : Fin T → Fin k),
                          x I 0 = 0 ∧
                            (∀ (t : ℕ),
                                DPTheory.PureDPNonEuclideanSCO.Descent.radius G p (x I t) ≤ 1) ∧
                              (∀ (t : ℕ) (y : DPTheory.PureDPNonEuclideanSCO.Descent.Vec d),
                                  DPTheory.PureDPNonEuclideanSCO.Descent.potential G p (x I t) +
                                      ((a I t) y - (a I t) (x I t)) ≤
                                    DPTheory.PureDPNonEuclideanSCO.Descent.potential G p y) ∧
                                (∀ (t : ℕ) (ht : t < T),
                                    IsMinOn
                                      (fun y =>
                                        η * (g (I ⟨t, ht⟩)) y +
                                          DPTheory.PureDPNonEuclideanSCO.divergence
                                            (DPTheory.PureDPNonEuclideanSCO.Descent.potential G p)
                                            (⇑(a I t)) y (x I t))
                                      {y | DPTheory.PureDPNonEuclideanSCO.Descent.radius G p y ≤ 1}
                                      (x I (t + 1))) ∧
                                  ∀ (u : DPTheory.PureDPNonEuclideanSCO.Descent.Vec d),
                                    DPTheory.PureDPNonEuclideanSCO.Descent.radius G p u ≤ 1 →
                                      η * ∑ i, ((g (I i)) (x I ↑i) - (g (I i)) u) ≤
                                        1 / p +
                                          ↑T *
                                            (2 *
                                              ((η * L) ^ DPTheory.HG08.dualExp p /
                                                DPTheory.HG08.dualExp p))
```

### `DPTheory.PureDPNonEuclideanSCO.Minimax.combine` (`theorem`, L5084)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Minimax.combine :
∀ {a b x y : ℝ},
  0 ≤ a → 0 ≤ b → min 1 a / 256 ≤ x → min 1 b / 256 ≤ y → min 1 (a + b) / 512 ≤ max x y
```

### `DPTheory.PureDPNonEuclideanSCO.Minimax.signs_constant` (`theorem`, L5101)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Minimax.signs_constant :
∀ {x : ℝ}, 0 ≤ x → x / 256 ≤ Real.exp (-2) / 16 * x
```

### `DPTheory.PureDPNonEuclideanSCO.Minimax.vector_small_lower` (`theorem`, L5111)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Minimax.vector_small_lower :
∀ {m n : ℕ} {p ε : ℝ},
  2 ≤ m →
    1 ≤ n →
      1 ≤ p →
        p ≤ 2 →
          0 < ε →
            ∃ k e,
              2 ≤ k ∧
                ∀ (M : (Fin n → Option (Fin m → ℝ)) → MeasureTheory.Measure (Fin m → ℝ))
                  (N :
                    (Fin n → DPTheory.PureDPNonEuclideanSCO.Signs.Row k) →
                      MeasureTheory.Measure (Fin m → ℝ)),
                  DPTheory.ProbPureDP M DPTheory.HammingAdj ε →
                    (∀ (S : Fin n → Option (Fin m → ℝ)),
                        ∀ᵐ (x : Fin m → ℝ) ∂M S,
                          DPTheory.PureDPNonEuclideanSCO.Spectral.gauge p
                              ((DPTheory.PureDPNonEuclideanSCO.Spectral.vector m).σ x) ≤
                            1) →
                      (∀ (S : Fin n → DPTheory.PureDPNonEuclideanSCO.Signs.Row k),
                          MeasureTheory.IsProbabilityMeasure (N S)) →
                        (∀ (S : Fin n → DPTheory.PureDPNonEuclideanSCO.Signs.Row k),
                            ∀ᵐ (x : Fin m → ℝ) ∂N S, DPTheory.HG08.lpNorm p x ≤ 1) →
                          ∃ v γ j,
                            DPTheory.PureDPNonEuclideanSCO.Spectral.gauge p
                                  ((DPTheory.PureDPNonEuclideanSCO.Spectral.vector m).σ v) ≤
                                1 ∧
                              DPTheory.HG08.lpNorm p (DPTheory.HG08.stdBasisVec m (e j)) ≤ 1 ∧
                                min 1
                                      (√(DPTheory.PureDPNonEuclideanSCO.SmallPower.kappa p m / ↑n) +
                                        ↑m / (↑n * ε)) /
                                    512 ≤
                                  max
                                    (DPTheory.PureDPNonEuclideanSCO.Minimax.privacyRisk
                                      (DPTheory.PureDPNonEuclideanSCO.Spectral.vector m) p M v γ)
                                    (∫ (S : Fin n → DPTheory.PureDPNonEuclideanSCO.Signs.Row k),
                                      ∫ (x : Fin m → ℝ),
                                        ∫ (z : DPTheory.PureDPNonEuclideanSCO.Signs.Row k),
                                          DPTheory.PureDPNonEuclideanSCO.Signs.scaledScore p
                                              (DPTheory.PureDPNonEuclideanSCO.Signs.restrictCoords
                                                e)
                                              z x -
                                            DPTheory.PureDPNonEuclideanSCO.Signs.scaledScore p
                                              (DPTheory.PureDPNonEuclideanSCO.Signs.restrictCoords
                                                e)
                                              z
                                              (DPTheory.HG08.stdBasisVec m
                                                (e
                                                  j)) ∂DPTheory.PureDPNonEuclideanSCO.Signs.pop n
                                            j ∂N
                                          S ∂DPTheory.PureDPNonEuclideanSCO.Signs.iid n
                                        (DPTheory.PureDPNonEuclideanSCO.Signs.pop n j))
```

### `DPTheory.PureDPNonEuclideanSCO.Minimax.schatten_small_lower` (`theorem`, L5139)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Minimax.schatten_small_lower :
∀ {m b n : ℕ} {p ε : ℝ},
  2 ≤ m →
    ∀ (hmb : m ≤ b),
      1 ≤ n →
        1 ≤ p →
          p ≤ 2 →
            0 < ε →
              ∃ k e,
                2 ≤ k ∧
                  ∀
                    (M :
                      (Fin n → Option (Fin (m * b) → ℝ)) → MeasureTheory.Measure (Fin (m * b) → ℝ))
                    (N :
                      (Fin n → DPTheory.PureDPNonEuclideanSCO.Signs.Row k) →
                        MeasureTheory.Measure (Matrix (Fin m) (Fin b) ℝ)),
                    DPTheory.ProbPureDP M DPTheory.HammingAdj ε →
                      (∀ (S : Fin n → Option (Fin (m * b) → ℝ)),
                          ∀ᵐ (x : Fin (m * b) → ℝ) ∂M S,
                            DPTheory.PureDPNonEuclideanSCO.Spectral.gauge p
                                ((DPTheory.PureDPNonEuclideanSCO.Spectral.rectangular m b).σ x) ≤
                              1) →
                        (∀ (S : Fin n → DPTheory.PureDPNonEuclideanSCO.Signs.Row k),
                            MeasureTheory.IsProbabilityMeasure (N S)) →
                          (∀ (S : Fin n → DPTheory.PureDPNonEuclideanSCO.Signs.Row k),
                              ∀ᵐ (x : Matrix (Fin m) (Fin b) ℝ) ∂N S,
                                DPTheory.HG08.schattenNorm p x ≤ 1) →
                            ∃ v γ j,
                              DPTheory.PureDPNonEuclideanSCO.Spectral.gauge p
                                    ((DPTheory.PureDPNonEuclideanSCO.Spectral.rectangular m b).σ
                                      v) ≤
                                  1 ∧
                                DPTheory.HG08.schattenNorm p
                                      (DPTheory.HG08.diagMat hmb
                                        (DPTheory.HG08.stdBasisVec m (e j))) ≤
                                    1 ∧
                                  min 1
                                        (√(DPTheory.PureDPNonEuclideanSCO.SmallPower.kappa p m /
                                              ↑n) +
                                          ↑(m * b) / (↑n * ε)) /
                                      512 ≤
                                    max
                                      (DPTheory.PureDPNonEuclideanSCO.Minimax.privacyRisk
                                        (DPTheory.PureDPNonEuclideanSCO.Spectral.rectangular m b) p
                                        M v γ)
                                      (∫ (S : Fin n → DPTheory.PureDPNonEuclideanSCO.Signs.Row k),
                                        ∫ (x : Matrix (Fin m) (Fin b) ℝ),
                                          ∫ (z : DPTheory.PureDPNonEuclideanSCO.Signs.Row k),
                                            DPTheory.PureDPNonEuclideanSCO.Signs.scaledScore p
                                                (DPTheory.PureDPNonEuclideanSCO.Signs.restrictCoords
                                                    e ∘
                                                  DPTheory.HG08.matDiag hmb)
                                                z x -
                                              DPTheory.PureDPNonEuclideanSCO.Signs.scaledScore p
                                                (DPTheory.PureDPNonEuclideanSCO.Signs.restrictCoords
                                                    e ∘
                                                  DPTheory.HG08.matDiag hmb)
                                                z
                                                (DPTheory.HG08.diagMat hmb
                                                  (DPTheory.HG08.stdBasisVec m
                                                    (e
                                                      j))) ∂DPTheory.PureDPNonEuclideanSCO.Signs.pop
                                              n
                                              j ∂N
                                            S ∂DPTheory.PureDPNonEuclideanSCO.Signs.iid n
                                          (DPTheory.PureDPNonEuclideanSCO.Signs.pop n j))
```

### `DPTheory.PureDPNonEuclideanSCO.Minimax.vector_large_lower` (`theorem`, L5167)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Minimax.vector_large_lower :
∀ {m n : ℕ} {p ε : ℝ},
  1 ≤ m →
    1 ≤ n →
      2 ≤ p →
        0 < ε →
          ∀ (M : (Fin n → Option (Fin m → ℝ)) → MeasureTheory.Measure (Fin m → ℝ))
            (N : (Fin n → Fin m → ℝ) → MeasureTheory.Measure (Fin m → ℝ)),
            DPTheory.ProbPureDP M DPTheory.HammingAdj ε →
              (∀ (S : Fin n → Option (Fin m → ℝ)),
                  ∀ᵐ (x : Fin m → ℝ) ∂M S,
                    DPTheory.PureDPNonEuclideanSCO.Spectral.gauge p
                        ((DPTheory.PureDPNonEuclideanSCO.Spectral.vector m).σ x) ≤
                      1) →
                (∀ (S : Fin n → Fin m → ℝ), MeasureTheory.IsProbabilityMeasure (N S)) →
                  (∀ (S : Fin n → Fin m → ℝ),
                      ∀ᵐ (x : Fin m → ℝ) ∂N S, DPTheory.HG08.lpNorm p x ≤ 1) →
                    ∃ v γ D,
                      ∃ (_ : MeasureTheory.IsProbabilityMeasure D),
                        ∃ u,
                          DPTheory.PureDPNonEuclideanSCO.Spectral.gauge p
                                ((DPTheory.PureDPNonEuclideanSCO.Spectral.vector m).σ v) ≤
                              1 ∧
                            (∀ᵐ (z : Fin m → ℝ) ∂D,
                                DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp p) z ≤ 1) ∧
                              DPTheory.HG08.lpNorm p u ≤ 1 ∧
                                min 1 (DPTheory.HG08.statRate p ↑m ↑n + ↑m / (↑n * ε)) / 512 ≤
                                  max
                                    (DPTheory.PureDPNonEuclideanSCO.Minimax.privacyRisk
                                      (DPTheory.PureDPNonEuclideanSCO.Spectral.vector m) p M v γ)
                                    (∫ (S : Fin n → Fin m → ℝ),
                                      ∫ (x : Fin m → ℝ),
                                        ∫ (z : Fin m → ℝ),
                                          DPTheory.HG08.linLoss z x -
                                            DPTheory.HG08.linLoss z
                                              u ∂D ∂N S ∂MeasureTheory.Measure.pi fun x => D)
```

### `DPTheory.PureDPNonEuclideanSCO.Minimax.schatten_large_lower` (`theorem`, L5193)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Minimax.schatten_large_lower :
∀ {m b n : ℕ} {p ε : ℝ},
  1 ≤ m →
    m ≤ b →
      1 ≤ n →
        2 ≤ p →
          0 < ε →
            ∀ (M : (Fin n → Option (Fin (m * b) → ℝ)) → MeasureTheory.Measure (Fin (m * b) → ℝ))
              (N :
                (Fin n → Matrix (Fin m) (Fin b) ℝ) →
                  MeasureTheory.Measure (Matrix (Fin m) (Fin b) ℝ)),
              DPTheory.ProbPureDP M DPTheory.HammingAdj ε →
                (∀ (S : Fin n → Option (Fin (m * b) → ℝ)),
                    ∀ᵐ (x : Fin (m * b) → ℝ) ∂M S,
                      DPTheory.PureDPNonEuclideanSCO.Spectral.gauge p
                          ((DPTheory.PureDPNonEuclideanSCO.Spectral.rectangular m b).σ x) ≤
                        1) →
                  (∀ (S : Fin n → Matrix (Fin m) (Fin b) ℝ),
                      MeasureTheory.IsProbabilityMeasure (N S)) →
                    (∀ (S : Fin n → Matrix (Fin m) (Fin b) ℝ),
                        ∀ᵐ (x : Matrix (Fin m) (Fin b) ℝ) ∂N S,
                          DPTheory.HG08.schattenNorm p x ≤ 1) →
                      ∃ v γ D,
                        ∃ (_ : MeasureTheory.IsProbabilityMeasure D),
                          ∃ u,
                            DPTheory.PureDPNonEuclideanSCO.Spectral.gauge p
                                  ((DPTheory.PureDPNonEuclideanSCO.Spectral.rectangular m b).σ v) ≤
                                1 ∧
                              (∀ᵐ (z : Matrix (Fin m) (Fin b) ℝ) ∂D,
                                  DPTheory.HG08.schattenNorm (DPTheory.HG08.dualExp p) z ≤ 1) ∧
                                DPTheory.HG08.schattenNorm p u ≤ 1 ∧
                                  min 1 (DPTheory.HG08.statRate p ↑m ↑n + ↑(m * b) / (↑n * ε)) /
                                      512 ≤
                                    max
                                      (DPTheory.PureDPNonEuclideanSCO.Minimax.privacyRisk
                                        (DPTheory.PureDPNonEuclideanSCO.Spectral.rectangular m b) p
                                        M v γ)
                                      (∫ (S : Fin n → Matrix (Fin m) (Fin b) ℝ),
                                        ∫ (x : Matrix (Fin m) (Fin b) ℝ),
                                          ∫ (z : Matrix (Fin m) (Fin b) ℝ),
                                            DPTheory.HG08.matLinLoss z x -
                                              DPTheory.HG08.matLinLoss z
                                                u ∂D ∂N S ∂MeasureTheory.Measure.pi fun x => D)
```

### `DPTheory.PureDPNonEuclideanSCO.Minimax.vector_infinity_lower` (`theorem`, L5219)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Minimax.vector_infinity_lower :
∀ {m n : ℕ} {ε : ℝ},
  1 ≤ m →
    1 ≤ n →
      0 < ε →
        ∀ (M : (Fin n → Option (Fin m → ℝ)) → MeasureTheory.Measure (Fin m → ℝ))
          (N : (Fin n → Fin m → ℝ) → MeasureTheory.Measure (Fin m → ℝ)),
          DPTheory.ProbPureDP M DPTheory.HammingAdj ε →
            (∀ (S : Fin n → Option (Fin m → ℝ)),
                ∀ᵐ (x : Fin m → ℝ) ∂M S,
                  DPTheory.PureDPNonEuclideanSCO.Spectral.gauge 0
                      ((DPTheory.PureDPNonEuclideanSCO.Spectral.vector m).σ x) ≤
                    1) →
              (∀ (S : Fin n → Fin m → ℝ), MeasureTheory.IsProbabilityMeasure (N S)) →
                (∀ (S : Fin n → Fin m → ℝ), ∀ᵐ (x : Fin m → ℝ) ∂N S, DPTheory.HG08.linfNorm x ≤ 1) →
                  ∃ v γ D,
                    ∃ (_ : MeasureTheory.IsProbabilityMeasure D),
                      ∃ u c,
                        DPTheory.PureDPNonEuclideanSCO.Spectral.gauge 0
                              ((DPTheory.PureDPNonEuclideanSCO.Spectral.vector m).σ v) ≤
                            1 ∧
                          0 < c ∧
                            (∀ᵐ (z : Fin m → ℝ) ∂D, DPTheory.HG08.lpNorm 1 (c • z) ≤ 1) ∧
                              DPTheory.HG08.linfNorm u ≤ 1 ∧
                                min 1
                                      (DPTheory.PureDPNonEuclideanSCO.Endpoint.sampling m n +
                                        ↑m / (↑n * ε)) /
                                    512 ≤
                                  max
                                    (DPTheory.PureDPNonEuclideanSCO.Minimax.privacyRisk
                                      (DPTheory.PureDPNonEuclideanSCO.Spectral.vector m) 0 M v γ)
                                    (∫ (S : Fin n → Fin m → ℝ),
                                      ∫ (x : Fin m → ℝ),
                                        ∫ (z : Fin m → ℝ),
                                          DPTheory.HG08.linLoss (c • z) x -
                                            DPTheory.HG08.linLoss (c • z)
                                              u ∂D ∂N S ∂MeasureTheory.Measure.pi fun x => D)
```

### `DPTheory.PureDPNonEuclideanSCO.Minimax.schatten_infinity_lower` (`theorem`, L5245)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Minimax.schatten_infinity_lower :
∀ {m b n : ℕ} {ε : ℝ},
  1 ≤ m →
    m ≤ b →
      1 ≤ n →
        0 < ε →
          ∀ (M : (Fin n → Option (Fin (m * b) → ℝ)) → MeasureTheory.Measure (Fin (m * b) → ℝ))
            (N :
              (Fin n → Matrix (Fin m) (Fin b) ℝ) →
                MeasureTheory.Measure (Matrix (Fin m) (Fin b) ℝ)),
            DPTheory.ProbPureDP M DPTheory.HammingAdj ε →
              (∀ (S : Fin n → Option (Fin (m * b) → ℝ)),
                  ∀ᵐ (x : Fin (m * b) → ℝ) ∂M S,
                    DPTheory.PureDPNonEuclideanSCO.Spectral.gauge 0
                        ((DPTheory.PureDPNonEuclideanSCO.Spectral.rectangular m b).σ x) ≤
                      1) →
                (∀ (S : Fin n → Matrix (Fin m) (Fin b) ℝ),
                    MeasureTheory.IsProbabilityMeasure (N S)) →
                  (∀ (S : Fin n → Matrix (Fin m) (Fin b) ℝ),
                      ∀ᵐ (x : Matrix (Fin m) (Fin b) ℝ) ∂N S, DPTheory.HG08.schattenInfNorm x ≤ 1) →
                    ∃ v γ D,
                      ∃ (_ : MeasureTheory.IsProbabilityMeasure D),
                        ∃ u c,
                          DPTheory.PureDPNonEuclideanSCO.Spectral.gauge 0
                                ((DPTheory.PureDPNonEuclideanSCO.Spectral.rectangular m b).σ v) ≤
                              1 ∧
                            0 < c ∧
                              (∀ᵐ (z : Matrix (Fin m) (Fin b) ℝ) ∂D,
                                  DPTheory.HG08.schattenNorm 1 (c • z) ≤ 1) ∧
                                DPTheory.HG08.schattenInfNorm u ≤ 1 ∧
                                  min 1
                                        (DPTheory.PureDPNonEuclideanSCO.Endpoint.sampling m n +
                                          ↑(m * b) / (↑n * ε)) /
                                      512 ≤
                                    max
                                      (DPTheory.PureDPNonEuclideanSCO.Minimax.privacyRisk
                                        (DPTheory.PureDPNonEuclideanSCO.Spectral.rectangular m b) 0
                                        M v γ)
                                      (∫ (S : Fin n → Matrix (Fin m) (Fin b) ℝ),
                                        ∫ (x : Matrix (Fin m) (Fin b) ℝ),
                                          ∫ (z : Matrix (Fin m) (Fin b) ℝ),
                                            DPTheory.HG08.matLinLoss (c • z) x -
                                              DPTheory.HG08.matLinLoss (c • z)
                                                u ∂D ∂N S ∂MeasureTheory.Measure.pi fun x => D)
```

### `DPTheory.PureDPNonEuclideanSCO.Minimax.vector_singleton_lower` (`theorem`, L5271)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Minimax.vector_singleton_lower :
∀ {n : ℕ} {p ε : ℝ},
  1 ≤ n →
    1 ≤ p →
      0 < ε →
        ∀ (M : (Fin n → Option (Fin 1 → ℝ)) → MeasureTheory.Measure (Fin 1 → ℝ))
          (N : (Fin n → Fin 1 → ℝ) → MeasureTheory.Measure (Fin 1 → ℝ)),
          DPTheory.ProbPureDP M DPTheory.HammingAdj ε →
            (∀ (S : Fin n → Option (Fin 1 → ℝ)),
                ∀ᵐ (x : Fin 1 → ℝ) ∂M S,
                  DPTheory.PureDPNonEuclideanSCO.Spectral.gauge p
                      ((DPTheory.PureDPNonEuclideanSCO.Spectral.vector 1).σ x) ≤
                    1) →
              (∀ (S : Fin n → Fin 1 → ℝ), MeasureTheory.IsProbabilityMeasure (N S)) →
                (∀ (S : Fin n → Fin 1 → ℝ), ∀ᵐ (x : Fin 1 → ℝ) ∂N S, DPTheory.HG08.lpNorm p x ≤ 1) →
                  ∃ v γ D,
                    ∃ (_ : MeasureTheory.IsProbabilityMeasure D),
                      ∃ u c,
                        DPTheory.PureDPNonEuclideanSCO.Spectral.gauge p
                              ((DPTheory.PureDPNonEuclideanSCO.Spectral.vector 1).σ v) ≤
                            1 ∧
                          0 < c ∧
                            (∀ᵐ (z : Fin 1 → ℝ) ∂D, DPTheory.HG08.lpNorm 1 (c • z) ≤ 1) ∧
                              DPTheory.HG08.lpNorm p u ≤ 1 ∧
                                min 1
                                      (DPTheory.PureDPNonEuclideanSCO.Endpoint.sampling 1 n +
                                        ↑1 / (↑n * ε)) /
                                    512 ≤
                                  max
                                    (DPTheory.PureDPNonEuclideanSCO.Minimax.privacyRisk
                                      (DPTheory.PureDPNonEuclideanSCO.Spectral.vector 1) p M v γ)
                                    (∫ (S : Fin n → Fin 1 → ℝ),
                                      ∫ (x : Fin 1 → ℝ),
                                        ∫ (z : Fin 1 → ℝ),
                                          DPTheory.HG08.linLoss (c • z) x -
                                            DPTheory.HG08.linLoss (c • z)
                                              u ∂D ∂N S ∂MeasureTheory.Measure.pi fun x => D)
```

### `DPTheory.PureDPNonEuclideanSCO.Minimax.schatten_singleton_lower` (`theorem`, L5297)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Minimax.schatten_singleton_lower :
∀ {b n : ℕ} {p ε : ℝ},
  1 ≤ b →
    1 ≤ n →
      1 ≤ p →
        0 < ε →
          ∀ (M : (Fin n → Option (Fin (1 * b) → ℝ)) → MeasureTheory.Measure (Fin (1 * b) → ℝ))
            (N :
              (Fin n → Matrix (Fin 1) (Fin b) ℝ) →
                MeasureTheory.Measure (Matrix (Fin 1) (Fin b) ℝ)),
            DPTheory.ProbPureDP M DPTheory.HammingAdj ε →
              (∀ (S : Fin n → Option (Fin (1 * b) → ℝ)),
                  ∀ᵐ (x : Fin (1 * b) → ℝ) ∂M S,
                    DPTheory.PureDPNonEuclideanSCO.Spectral.gauge p
                        ((DPTheory.PureDPNonEuclideanSCO.Spectral.rectangular 1 b).σ x) ≤
                      1) →
                (∀ (S : Fin n → Matrix (Fin 1) (Fin b) ℝ),
                    MeasureTheory.IsProbabilityMeasure (N S)) →
                  (∀ (S : Fin n → Matrix (Fin 1) (Fin b) ℝ),
                      ∀ᵐ (x : Matrix (Fin 1) (Fin b) ℝ) ∂N S, DPTheory.HG08.schattenNorm p x ≤ 1) →
                    ∃ v γ D,
                      ∃ (_ : MeasureTheory.IsProbabilityMeasure D),
                        ∃ u c,
                          DPTheory.PureDPNonEuclideanSCO.Spectral.gauge p
                                ((DPTheory.PureDPNonEuclideanSCO.Spectral.rectangular 1 b).σ v) ≤
                              1 ∧
                            0 < c ∧
                              (∀ᵐ (z : Matrix (Fin 1) (Fin b) ℝ) ∂D,
                                  DPTheory.HG08.schattenNorm 1 (c • z) ≤ 1) ∧
                                DPTheory.HG08.schattenNorm p u ≤ 1 ∧
                                  min 1
                                        (DPTheory.PureDPNonEuclideanSCO.Endpoint.sampling 1 n +
                                          ↑(1 * b) / (↑n * ε)) /
                                      512 ≤
                                    max
                                      (DPTheory.PureDPNonEuclideanSCO.Minimax.privacyRisk
                                        (DPTheory.PureDPNonEuclideanSCO.Spectral.rectangular 1 b) p
                                        M v γ)
                                      (∫ (S : Fin n → Matrix (Fin 1) (Fin b) ℝ),
                                        ∫ (x : Matrix (Fin 1) (Fin b) ℝ),
                                          ∫ (z : Matrix (Fin 1) (Fin b) ℝ),
                                            DPTheory.HG08.matLinLoss (c • z) x -
                                              DPTheory.HG08.matLinLoss (c • z)
                                                u ∂D ∂N S ∂MeasureTheory.Measure.pi fun x => D)
```

### `DPTheory.PureDPNonEuclideanSCO.Minimax.simplex_lower` (`theorem`, L5323)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Minimax.simplex_lower :
∀ {m n : ℕ} {ε : ℝ} {r : ℕ},
  1 ≤ m →
    r ≤ 1 →
      1 ≤ n →
        0 < ε →
          ∀ [inst : DecidableEq (DPTheory.PureDPNonEuclideanSCO.Taxicab m)]
            (M :
              (Fin n → Option (DPTheory.PureDPNonEuclideanSCO.Taxicab m)) →
                MeasureTheory.Measure (DPTheory.PureDPNonEuclideanSCO.Faces m r → ℝ))
            (N :
              (Fin n → DPTheory.PureDPNonEuclideanSCO.Signs.Row (2 * m + r)) →
                MeasureTheory.Measure (Fin (2 * m + r) → ℝ)),
            DPTheory.ProbPureDP M DPTheory.HammingAdj ε →
              (∀ (S : Fin n → Option (DPTheory.PureDPNonEuclideanSCO.Taxicab m)),
                  ∀ᵐ (x : DPTheory.PureDPNonEuclideanSCO.Faces m r → ℝ) ∂M S,
                    x ∈ DPTheory.PureDPNonEuclideanSCO.simplex m r) →
                (∀ (S : Fin n → DPTheory.PureDPNonEuclideanSCO.Signs.Row (2 * m + r)),
                    MeasureTheory.IsProbabilityMeasure (N S)) →
                  (∀ (S : Fin n → DPTheory.PureDPNonEuclideanSCO.Signs.Row (2 * m + r)),
                      ∀ᵐ (x : Fin (2 * m + r) → ℝ) ∂N S,
                        (∀ (i : Fin (2 * m + r)), 0 ≤ x i) ∧ ∑ i, x i = 1) →
                    ∃ v γ u j,
                      ‖v‖ ≤ 1 ∧
                        u ∈ DPTheory.PureDPNonEuclideanSCO.simplex m r ∧
                          DPTheory.PureDPNonEuclideanSCO.projectedLoss v u = 0 ∧
                            min 1 (√(Real.log ↑(2 * m + r) / ↑n) + ↑(2 * m + r) / (↑n * ε)) / 1536 ≤
                              max
                                (∫ (S : Fin n → Bool),
                                  ∫ (x : DPTheory.PureDPNonEuclideanSCO.Faces m r → ℝ),
                                    ↑γ *
                                      DPTheory.PureDPNonEuclideanSCO.projectedLoss v
                                        x ∂M
                                      (DPTheory.PureDPNonEuclideanSCO.activeData v
                                        S) ∂DPTheory.PureDPNonEuclideanSCO.activation γ n)
                                (∫ (S :
                                  Fin n → DPTheory.PureDPNonEuclideanSCO.Signs.Row (2 * m + r)),
                                  ∫ (x : Fin (2 * m + r) → ℝ),
                                    ∫ (z : DPTheory.PureDPNonEuclideanSCO.Signs.Row (2 * m + r)),
                                      DPTheory.PureDPNonEuclideanSCO.Signs.score id z x -
                                        DPTheory.PureDPNonEuclideanSCO.Signs.score id z
                                          (DPTheory.HG08.stdBasisVec (2 * m + r)
                                            j) ∂DPTheory.PureDPNonEuclideanSCO.Signs.pop n
                                        j ∂N
                                      S ∂DPTheory.PureDPNonEuclideanSCO.Signs.iid n
                                    (DPTheory.PureDPNonEuclideanSCO.Signs.pop n j))
```

### `DPTheory.PureDPNonEuclideanSCO.excess_center` (`theorem`, L5372)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.excess_center :
∀ {Z : Type u_1} {E : Type u_2} [inst : MeasurableSpace Z] [inst_1 : MeasurableSpace E] {n : ℕ}
  (loss : Z → E → ℝ) (c : Z → ℝ) (M : (Fin n → Z) → MeasureTheory.Measure E),
  (∀ (S : Fin n → Z), MeasureTheory.IsProbabilityMeasure (M S)) →
    ∀ (D : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure D] {K : Set E},
      (∀ (S : Fin n → Z), ∀ᵐ (x : E) ∂M S, x ∈ K) →
        ∀ {u : E},
          u ∈ K →
            Measurable (Function.uncurry fun z x => loss z x - c z) →
              (∀ (z : Z), ∀ x ∈ K, |loss z x - c z| ≤ 1) →
                DPTheory.PureDPNonEuclideanSCO.excess loss M D u =
                  DPTheory.PureDPNonEuclideanSCO.scoRisk (fun z x => loss z x - c z) M D u
```

### `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.vertex_feasible` (`theorem`, L5405)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.vertex_feasible :
∀ {d : ℕ} (i : Fin (d + 1)),
  DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.vertex i ∈
    DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.chart d
```

### `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.offset_measurable` (`theorem`, L5412)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.offset_measurable :
∀ {d : ℕ} {Z : Type u_1} [inst : MeasurableSpace Z] (loss : Z → (Fin d → ℝ) → ℝ),
  Measurable (Function.uncurry loss) →
    Measurable (DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.offset loss)
```

### `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.offset_bound` (`theorem`, L5418)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.offset_bound :
∀ {d : ℕ} {Z : Type u_1} (loss : Z → (Fin d → ℝ) → ℝ),
  (∀ (z : Z) (x y : Fin d → ℝ),
      x ∈ DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.chart d →
        y ∈ DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.chart d →
          |loss z x - loss z y| ≤
            ∑ i,
              |DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.complete x i -
                  DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.complete y i|) →
    (∀ (z : Z), ConvexOn ℝ (DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.chart d) (loss z)) →
      ∀ (z : Z),
        ∀ x ∈ DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.chart d,
          |loss z x - DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.offset loss z| ≤ 1
```

### `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.simplex_unrestricted_upper` (`theorem`, L5448)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.simplex_unrestricted_upper :
∀ {d n : ℕ} {Z : Type u_1} [inst : MeasurableSpace Z] [inst_1 : DecidableEq Z] {ε : ℝ},
  1 ≤ d →
    1 ≤ n →
      0 < ε →
        ∀ (loss : Z → (Fin d → ℝ) → ℝ),
          Measurable (Function.uncurry loss) →
            (∀ (z : Z) (x y : Fin d → ℝ),
                x ∈ DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.chart d →
                  y ∈ DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.chart d →
                    |loss z x - loss z y| ≤
                      ∑ i,
                        |DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.complete x i -
                            DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.complete y i|) →
              (∀ (z : Z),
                  ConvexOn ℝ (DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.chart d) (loss z)) →
                have M :=
                  DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.entropyGibbs ε fun z x =>
                    loss z x - DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.offset loss z;
                DPTheory.ProbPureDP M DPTheory.HammingAdj ε ∧
                  (∀ (S : Fin n → Z),
                      ∀ᵐ (x : Fin d → ℝ) ∂M S,
                        x ∈ DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.chart d) ∧
                    ∀ (D : MeasureTheory.Measure Z),
                      MeasureTheory.IsProbabilityMeasure D →
                        ∀ u ∈ DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.chart d,
                          DPTheory.PureDPNonEuclideanSCO.excess loss M D u ≤
                            min 2 (4 * √2 * √(Real.log ↑(d + 1) / ↑n) + 4 * ↑d / (↑n * ε))
```

### `DPTheory.PureDPNonEuclideanSCO.Spectral.remove_offset` (`theorem`, L5482)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Spectral.remove_offset :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] [inst_1 : DecidableEq Z] {d m n : ℕ}
  (G : DPTheory.PureDPNonEuclideanSCO.Spectral.Geometry d m) {p : ℝ}
  (hp : DPTheory.PureDPNonEuclideanSCO.Spectral.Valid p) {ε cost : ℝ},
  (∀ (f : Z → (Fin d → ℝ) → ℝ),
      DPTheory.PureDPNonEuclideanSCO.Spectral.Admissible
          (DPTheory.PureDPNonEuclideanSCO.Spectral.ball G hp) f →
        DPTheory.PureDPNonEuclideanSCO.Spectral.Guarantee
          (DPTheory.PureDPNonEuclideanSCO.Spectral.ball G hp) n ε cost f) →
    ∀ (loss : Z → (Fin d → ℝ) → ℝ),
      Measurable (Function.uncurry loss) →
        (∀ (z : Z), ConvexOn ℝ (DPTheory.PureDPNonEuclideanSCO.Spectral.ball G hp).K (loss z)) →
          (∀ (z : Z) (x y : Fin d → ℝ),
              x ∈ (DPTheory.PureDPNonEuclideanSCO.Spectral.ball G hp).K →
                y ∈ (DPTheory.PureDPNonEuclideanSCO.Spectral.ball G hp).K →
                  |loss z x - loss z y| ≤
                    (DPTheory.PureDPNonEuclideanSCO.Spectral.ball G hp).ρ (x - y)) →
            ∃ M,
              DPTheory.ProbPureDP M DPTheory.HammingAdj ε ∧
                (∀ (S : Fin n → Z),
                    ∀ᵐ (x : Fin d → ℝ) ∂M S,
                      x ∈ (DPTheory.PureDPNonEuclideanSCO.Spectral.ball G hp).K) ∧
                  ∀ (D : MeasureTheory.Measure Z),
                    MeasureTheory.IsProbabilityMeasure D →
                      ∀ u ∈ (DPTheory.PureDPNonEuclideanSCO.Spectral.ball G hp).K,
                        DPTheory.PureDPNonEuclideanSCO.excess loss M D u ≤
                          min 1 (4 * ↑d / (↑n * ε) + 2 * cost)
```

### `DPTheory.PureDPNonEuclideanSCO.Spectral.vector_all_upper` (`theorem`, L5526)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Spectral.vector_all_upper :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] [inst_1 : DecidableEq Z] {m n : ℕ} {p ε : ℝ},
  1 ≤ m →
    1 ≤ n →
      ∀ (hp : DPTheory.PureDPNonEuclideanSCO.Spectral.Valid p),
        0 < ε →
          ∀ (loss : Z → (Fin m → ℝ) → ℝ),
            Measurable (Function.uncurry loss) →
              (∀ (z : Z),
                  ConvexOn ℝ
                    (DPTheory.PureDPNonEuclideanSCO.Spectral.ball
                        (DPTheory.PureDPNonEuclideanSCO.Spectral.vector m) hp).K
                    (loss z)) →
                (∀ (z : Z) (x y : Fin m → ℝ),
                    x ∈
                        (DPTheory.PureDPNonEuclideanSCO.Spectral.ball
                            (DPTheory.PureDPNonEuclideanSCO.Spectral.vector m) hp).K →
                      y ∈
                          (DPTheory.PureDPNonEuclideanSCO.Spectral.ball
                              (DPTheory.PureDPNonEuclideanSCO.Spectral.vector m) hp).K →
                        |loss z x - loss z y| ≤
                          (DPTheory.PureDPNonEuclideanSCO.Spectral.ball
                                (DPTheory.PureDPNonEuclideanSCO.Spectral.vector m) hp).ρ
                            (x - y)) →
                  ∃ M,
                    DPTheory.ProbPureDP M DPTheory.HammingAdj ε ∧
                      (∀ (S : Fin n → Z),
                          ∀ᵐ (x : Fin m → ℝ) ∂M S,
                            x ∈
                              (DPTheory.PureDPNonEuclideanSCO.Spectral.ball
                                  (DPTheory.PureDPNonEuclideanSCO.Spectral.vector m) hp).K) ∧
                        ∀ (D : MeasureTheory.Measure Z),
                          MeasureTheory.IsProbabilityMeasure D →
                            ∀
                              u ∈
                                (DPTheory.PureDPNonEuclideanSCO.Spectral.ball
                                    (DPTheory.PureDPNonEuclideanSCO.Spectral.vector m) hp).K,
                              DPTheory.PureDPNonEuclideanSCO.excess loss M D u ≤
                                min 1
                                  (4 * ↑m / (↑n * ε) +
                                    2 * DPTheory.PureDPNonEuclideanSCO.Spectral.budget p m n)
```

### `DPTheory.PureDPNonEuclideanSCO.Spectral.schatten_all_upper` (`theorem`, L5545)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.Spectral.schatten_all_upper :
∀ {Z : Type u_1} [inst : MeasurableSpace Z] [inst_1 : DecidableEq Z] {m b n : ℕ} {p ε : ℝ},
  1 ≤ m →
    1 ≤ n →
      ∀ (hp : DPTheory.PureDPNonEuclideanSCO.Spectral.Valid p),
        0 < ε →
          ∀ (loss : Z → (Fin (m * b) → ℝ) → ℝ),
            Measurable (Function.uncurry loss) →
              (∀ (z : Z),
                  ConvexOn ℝ
                    (DPTheory.PureDPNonEuclideanSCO.Spectral.ball
                        (DPTheory.PureDPNonEuclideanSCO.Spectral.rectangular m b) hp).K
                    (loss z)) →
                (∀ (z : Z) (x y : Fin (m * b) → ℝ),
                    x ∈
                        (DPTheory.PureDPNonEuclideanSCO.Spectral.ball
                            (DPTheory.PureDPNonEuclideanSCO.Spectral.rectangular m b) hp).K →
                      y ∈
                          (DPTheory.PureDPNonEuclideanSCO.Spectral.ball
                              (DPTheory.PureDPNonEuclideanSCO.Spectral.rectangular m b) hp).K →
                        |loss z x - loss z y| ≤
                          (DPTheory.PureDPNonEuclideanSCO.Spectral.ball
                                (DPTheory.PureDPNonEuclideanSCO.Spectral.rectangular m b) hp).ρ
                            (x - y)) →
                  ∃ M,
                    DPTheory.ProbPureDP M DPTheory.HammingAdj ε ∧
                      (∀ (S : Fin n → Z),
                          ∀ᵐ (x : Fin (m * b) → ℝ) ∂M S,
                            x ∈
                              (DPTheory.PureDPNonEuclideanSCO.Spectral.ball
                                  (DPTheory.PureDPNonEuclideanSCO.Spectral.rectangular m b) hp).K) ∧
                        ∀ (D : MeasureTheory.Measure Z),
                          MeasureTheory.IsProbabilityMeasure D →
                            ∀
                              u ∈
                                (DPTheory.PureDPNonEuclideanSCO.Spectral.ball
                                    (DPTheory.PureDPNonEuclideanSCO.Spectral.rectangular m b) hp).K,
                              DPTheory.PureDPNonEuclideanSCO.excess loss M D u ≤
                                min 1
                                  (4 * ↑(m * b) / (↑n * ε) +
                                    2 * DPTheory.PureDPNonEuclideanSCO.Spectral.budget p m n)
```

## 3. Compiled Non-Vacuity Witnesses (7)

### `DPTheory.PureDPNonEuclideanSCO.witness_bound` (`theorem`, L796)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.witness_bound :
DPTheory.PureDPNonEuclideanSCO.pureBound 4 4 4 400 1 < 1
```

### `DPTheory.PureDPNonEuclideanSCO.strict_upper_witness` (`theorem`, L808)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.strict_upper_witness :
have M := DPTheory.PureDPNonEuclideanSCO.vectorPure 4 1 DPTheory.PureDPNonEuclideanSCO.signLoss;
DPTheory.ProbPureDP M DPTheory.HammingAdj 1 ∧
  (∀ (S : Fin 400 → Bool), ∀ᵐ (x : Fin 4 → ℝ) ∂M S, DPTheory.HG08.lpNorm 4 x ≤ 1) ∧
    ∀ (D : MeasureTheory.Measure Bool),
      MeasureTheory.IsProbabilityMeasure D →
        ∀ (u : Fin 4 → ℝ),
          DPTheory.HG08.lpNorm 4 u ≤ 1 →
            DPTheory.PureDPNonEuclideanSCO.scoRisk DPTheory.PureDPNonEuclideanSCO.signLoss M D u < 1
```

### `DPTheory.PureDPNonEuclideanSCO.strict_lower_witness` (`theorem`, L830)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.strict_lower_witness :
∀ (M : (Fin 400 → Fin 4 → ℝ) → MeasureTheory.Measure (Fin 4 → ℝ)),
  DPTheory.ProbPureDP M DPTheory.HammingAdj 1 →
    (∀ (S : Fin 400 → Fin 4 → ℝ), ∀ᵐ (x : Fin 4 → ℝ) ∂M S, DPTheory.HG08.lpNorm 4 x ≤ 1) →
      ∃ D,
        ∃ (_ : MeasureTheory.IsProbabilityMeasure D),
          ∃ u,
            (∀ᵐ (z : Fin 4 → ℝ) ∂D, DPTheory.HG08.lpNorm (DPTheory.HG08.dualExp 4) z ≤ 1) ∧
              DPTheory.HG08.lpNorm 4 u ≤ 1 ∧
                0 < 10 ^ (-74) / 2 * DPTheory.PureDPNonEuclideanSCO.pureRate 4 4 4 400 1 ∧
                  10 ^ (-74) / 2 * DPTheory.PureDPNonEuclideanSCO.pureRate 4 4 4 400 1 ≤
                    ∫ (S : Fin 400 → Fin 4 → ℝ),
                      ∫ (x : Fin 4 → ℝ),
                        ∫ (z : Fin 4 → ℝ),
                          DPTheory.HG08.linLoss z x -
                            DPTheory.HG08.linLoss z u ∂D ∂M S ∂MeasureTheory.Measure.pi fun x => D
```

### `DPTheory.PureDPNonEuclideanSCO.simplex_strict_upper_witness` (`theorem`, L4615)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.simplex_strict_upper_witness :
DPTheory.ProbPureDP
    (DPTheory.PureDPNonEuclideanSCO.vertexGibbs 1 DPTheory.PureDPNonEuclideanSCO.binarySimplex)
    DPTheory.HammingAdj 1 ∧
  ∀ (D : MeasureTheory.Measure Bool),
    MeasureTheory.IsProbabilityMeasure D →
      ∀ (u : Fin 2),
        DPTheory.PureDPNonEuclideanSCO.vertexRisk 1 DPTheory.PureDPNonEuclideanSCO.binarySimplex D u
            400 <
          1
```

### `DPTheory.PureDPNonEuclideanSCO.simplex_strict_lower_witness` (`theorem`, L4630)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.simplex_strict_lower_witness :
∀ [inst : DecidableEq (DPTheory.PureDPNonEuclideanSCO.Taxicab 1)]
  (M :
    (Fin 400 → Option (DPTheory.PureDPNonEuclideanSCO.Taxicab 1)) →
      MeasureTheory.Measure (DPTheory.PureDPNonEuclideanSCO.Faces 1 0 → ℝ)),
  DPTheory.ProbPureDP M DPTheory.HammingAdj 1 →
    (∀ (S : Fin 400 → Option (DPTheory.PureDPNonEuclideanSCO.Taxicab 1)),
        ∀ᵐ (x : DPTheory.PureDPNonEuclideanSCO.Faces 1 0 → ℝ) ∂M S,
          x ∈ DPTheory.PureDPNonEuclideanSCO.simplex 1 0) →
      ∃ v γ u,
        ‖v‖ ≤ 1 ∧
          u ∈ DPTheory.PureDPNonEuclideanSCO.simplex 1 0 ∧
            DPTheory.PureDPNonEuclideanSCO.projectedLoss v u = 0 ∧
              1 / 102400 ≤
                ∫ (S : Fin 400 → Bool),
                  ∫ (x : DPTheory.PureDPNonEuclideanSCO.Faces 1 0 → ℝ),
                    ↑γ *
                      DPTheory.PureDPNonEuclideanSCO.projectedLoss v
                        x ∂M
                      (DPTheory.PureDPNonEuclideanSCO.activeData v
                        S) ∂DPTheory.PureDPNonEuclideanSCO.activation γ 400
```

### `DPTheory.PureDPNonEuclideanSCO.schatten_strict_upper_witness` (`theorem`, L4644)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.schatten_strict_upper_witness :
have M :=
  DPTheory.PureDPNonEuclideanSCO.schattenPure 4 1 DPTheory.PureDPNonEuclideanSCO.matrixSignLoss;
DPTheory.ProbPureDP M DPTheory.HammingAdj 1 ∧
  (∀ (S : Fin 400 → Bool),
      ∀ᵐ (X : Matrix (Fin 4) (Fin 5) ℝ) ∂M S, DPTheory.HG08.schattenNorm 4 X ≤ 1) ∧
    ∀ (D : MeasureTheory.Measure Bool),
      MeasureTheory.IsProbabilityMeasure D →
        ∀ (U : Matrix (Fin 4) (Fin 5) ℝ),
          DPTheory.HG08.schattenNorm 4 U ≤ 1 →
            DPTheory.PureDPNonEuclideanSCO.scoRisk DPTheory.PureDPNonEuclideanSCO.matrixSignLoss M D
                U <
              1
```

### `DPTheory.PureDPNonEuclideanSCO.schatten_strict_lower_witness` (`theorem`, L4686)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.schatten_strict_lower_witness :
∀ (M : (Fin 400 → Matrix (Fin 4) (Fin 5) ℝ) → MeasureTheory.Measure (Matrix (Fin 4) (Fin 5) ℝ)),
  DPTheory.ProbPureDP M DPTheory.HammingAdj 1 →
    (∀ (S : Fin 400 → Matrix (Fin 4) (Fin 5) ℝ),
        ∀ᵐ (X : Matrix (Fin 4) (Fin 5) ℝ) ∂M S, DPTheory.HG08.schattenNorm 4 X ≤ 1) →
      ∃ D,
        ∃ (_ : MeasureTheory.IsProbabilityMeasure D),
          ∃ U,
            (∀ᵐ (Z : Matrix (Fin 4) (Fin 5) ℝ) ∂D,
                DPTheory.HG08.schattenNorm (DPTheory.HG08.dualExp 4) Z ≤ 1) ∧
              DPTheory.HG08.schattenNorm 4 U ≤ 1 ∧
                0 <
                  ∫ (S : Fin 400 → Matrix (Fin 4) (Fin 5) ℝ),
                    ∫ (X : Matrix (Fin 4) (Fin 5) ℝ),
                      ∫ (Z : Matrix (Fin 4) (Fin 5) ℝ),
                        DPTheory.HG08.matLinLoss Z X -
                          DPTheory.HG08.matLinLoss Z U ∂D ∂M S ∂MeasureTheory.Measure.pi fun x => D
```

## 4. Negative-Control / Anti-Gaming Theorems (3)

### `DPTheory.PureDPNonEuclideanSCO.zero_measure_rejected` (`theorem`, L749)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.zero_measure_rejected :
∀ (ε δ : ℝ), ¬DPTheory.ProbApproxDP (fun x => 0) DPTheory.HammingAdj ε δ
```

### `DPTheory.PureDPNonEuclideanSCO.deterministic_erm_rejected` (`theorem`, L757)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.deterministic_erm_rejected :
∀ (ε : ℝ) {δ : ℝ},
  δ < 1 →
    (∀ (b : Bool),
        |DPTheory.PureDPNonEuclideanSCO.endpoint b| ≤ 1 ∧
          ∀ (x : ℝ),
            |x| ≤ 1 →
              -DPTheory.PureDPNonEuclideanSCO.endpoint b *
                  DPTheory.PureDPNonEuclideanSCO.endpoint b ≤
                -DPTheory.PureDPNonEuclideanSCO.endpoint b * x) ∧
      ¬DPTheory.ProbApproxDP
          (fun S => MeasureTheory.Measure.dirac (DPTheory.PureDPNonEuclideanSCO.endpoint (S 0)))
          DPTheory.HammingAdj ε δ
```

### `DPTheory.PureDPNonEuclideanSCO.input_independent_fails` (`theorem`, L777)

```lean
theorem DPTheory.PureDPNonEuclideanSCO.input_independent_fails :
∀ (μ : MeasureTheory.Measure (Fin 4 → ℝ)) [MeasureTheory.IsProbabilityMeasure μ],
  (∀ᵐ (x : Fin 4 → ℝ) ∂μ, DPTheory.HG08.lpNorm 4 x ≤ 1) →
    1 ≤ ∫ (x : Fin 4 → ℝ), 1 - x 0 ∂μ ∨ 1 ≤ ∫ (x : Fin 4 → ℝ), 1 + x 0 ∂μ
```

## 5. Index of Remaining Public Declarations (0)

_None._
