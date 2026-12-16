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
| Headline Transitive Local Defs Included | 41 / 41 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 7 |
| Negative-Control / Anti-Gaming Theorems | 3 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (78)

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

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (20)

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

## 5. Index of Remaining Public Declarations (171)

| Line | Kind | Declaration |
|---:|---|---|
| L114 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.orthogonal_diagonal_pinching` |
| L130 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.boundary_subgradients_unbounded` |
| L138 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.fixed_private` |
| L151 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.fixed_risk` |
| L180 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.vector_pure_upper` |
| L235 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.schatten_pure_upper` |
| L276 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.saturation_delta` |
| L287 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.saturated_rate` |
| L295 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.vector_pure_lower` |
| L353 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.schatten_pure_lower` |
| L424 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.vector_power_midpoint` |
| L432 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.schatten_power_midpoint` |
| L441 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.bregman_lower` |
| L448 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.minimizer_stability` |
| L471 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.mirror_regret` |
| L517 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.vertex_privacy` |
| L538 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.vertex_empirical` |
| L582 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.paired_mgf` |
| L612 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.vertex_integrable` |
| L643 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.vertex_population` |
| L724 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.simplex_linear_upper` |
| L855 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.small_ball_center` |
| L910 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.expected_active` |
| L931 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.active_distance` |
| L940 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.active_success` |
| L979 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.norm_ball_pure_lower` |
| L1063 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.projection_measurable` |
| L1068 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.projection_contracts` |
| L1076 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.projection_feasible` |
| L1082 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.projection_onto` |
| L1112 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.projected_loss_lipschitz` |
| L1122 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.projected_loss_convex` |
| L1134 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.simplex_pure_lower` |
| L1189 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.BodyGibbs.finite` |
| L1192 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.BodyGibbs.positive` |
| L1198 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.BodyGibbs.supported` |
| L1208 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.BodyGibbs.contract` |
| L1320 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.BodyGibbs.utility` |
| L1413 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.BodyGibbs.concentration` |
| L2222 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.entropy_tangent` |
| L2231 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.entropy_pair` |
| L2262 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.entropy_midpoint` |
| L2275 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.entropy_range` |
| L2294 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.complete_nonneg` |
| L2300 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.complete_sum` |
| L2305 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.chart_distance` |
| L2309 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.chart_coord` |
| L2313 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.chart_convex` |
| L2322 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.chart_compact` |
| L2331 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.chart_positive` |
| L2362 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.complete_affine` |
| L2370 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.entropy_convex` |
| L2380 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.entropy_cont` |
| L2394 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.penalty_spec` |
| L2443 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.simplex_pure_upper` |
| L2512 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Spectral.infinite_gauge` |
| L2514 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Spectral.finite_gauge` |
| L2519 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Spectral.gauge_compare` |
| L2605 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Spectral.even_schatten_midpoint` |
| L2684 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Spectral.gauge_nn` |
| L2690 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Spectral.gauge_convex` |
| L2738 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Spectral.quadratic_spec` |
| L2807 | `def` | `DPTheory.PureDPNonEuclideanSCO.Spectral.powerCost` |
| L2810 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Spectral.power_spec` |
| L2866 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Spectral.capped` |
| L2908 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Spectral.quadratic_upper` |
| L2914 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Spectral.sharp_upper` |
| L2935 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Spectral.infinity_upper` |
| L2960 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Signs.instIsProbabilityMeasureBoolCoin` |
| L2966 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Signs.bias_nn` |
| L2977 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Signs.instIsProbabilityMeasureRowPop` |
| L2978 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Signs.instIsProbabilityMeasureRowNullPop` |
| L2980 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Signs.eval_integral` |
| L2990 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Signs.biased_mean` |
| L2998 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Signs.ratio_sq` |
| L3005 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Signs.coin_mass` |
| L3010 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Signs.pop_mass` |
| L3027 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Signs.instIsProbabilityMeasureForallFinRowIid` |
| L3030 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Signs.change_law` |
| L3038 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Signs.likelihood_moment` |
| L3066 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Signs.score_mean` |
| L3076 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Signs.sign_lower` |
| L3153 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Signs.simplex_statistical_lower` |
| L3175 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Signs.restrict_contracts` |
| L3187 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Signs.sign_lipschitz` |
| L3209 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Signs.scaled_lower` |
| L3221 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Signs.restricted_sq` |
| L3270 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.SmallPower.scalar_curvature` |
| L3313 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.SmallPower.scalar_deficit` |
| L3336 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.SmallPower.weighted_term` |
| L3353 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.SmallPower.weighted_sum` |
| L3408 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.SmallPower.ball_midpoint` |
| L3422 | `def` | `DPTheory.PureDPNonEuclideanSCO.SmallPower.cost` |
| L3426 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.SmallPower.vector_small_upper` |
| L3494 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.PrivateMirror.transcript_private` |
| L3517 | `def` | `DPTheory.PureDPNonEuclideanSCO.PrivateMirror.stepObjective` |
| L3521 | `def` | `DPTheory.PureDPNonEuclideanSCO.PrivateMirror.step` |
| L3532 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.PrivateMirror.step_spec` |
| L3548 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.PrivateMirror.private_mirror_descent` |
| L3577 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.infinity_pinching` |
| L3587 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Spectral.Guarantee.mono` |
| L3593 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Spectral.one_upper` |
| L3627 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Spectral.conjugate_even_upper` |
| L3641 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.linear_rate_comparison` |
| L3696 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.SmallPower.dilation_mass` |
| L3738 | `def` | `DPTheory.PureDPNonEuclideanSCO.SmallPower.slope` |
| L3740 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.SmallPower.below_tangent` |
| L3765 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.SmallPower.tangent_gap` |
| L3772 | `def` | `DPTheory.PureDPNonEuclideanSCO.SmallPower.frame` |
| L3774 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.SmallPower.left_orth` |
| L3778 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.SmallPower.right_orth` |
| L3782 | `def` | `DPTheory.PureDPNonEuclideanSCO.SmallPower.spectral` |
| L3785 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.SmallPower.decomp` |
| L3790 | `def` | `DPTheory.PureDPNonEuclideanSCO.SmallPower.overlap` |
| L3791 | `def` | `DPTheory.PureDPNonEuclideanSCO.SmallPower.rot` |
| L3793 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.SmallPower.row_sum` |
| L3801 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.SmallPower.swap` |
| L3807 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.SmallPower.rows` |
| L3811 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.SmallPower.cols` |
| L3817 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.SmallPower.rot_ip` |
| L3826 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.SmallPower.rot_right` |
| L3832 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.SmallPower.rot_diff` |
| L3843 | `def` | `DPTheory.PureDPNonEuclideanSCO.SmallPower.mass` |
| L3845 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.SmallPower.rot_row_sq` |
| L3864 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.SmallPower.weighted_young` |
| L3875 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.SmallPower.weight_rows` |
| L3896 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.SmallPower.weight_sum` |
| L3918 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.SmallPower.cross_term` |
| L3928 | `def` | `DPTheory.PureDPNonEuclideanSCO.SmallPower.W` |
| L3931 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.SmallPower.weighted_dual` |
| L3950 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.SmallPower.matrix_tangent` |
| L3973 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.SmallPower.dilation_ip` |
| L3986 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.SmallPower.dilation_le` |
| L3994 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.SmallPower.schatten_ball_midpoint` |
| L4030 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.SmallPower.schatten_small_upper` |
| L4100 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Spectral.norm_topology` |
| L4104 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Spectral.privacy_lower` |
| L4162 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.SmallPower.kappa_bounds` |
| L4178 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.SmallPower.tune` |
| L4216 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.SmallPower.tuned_cost` |
| L4244 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.SmallPower.vector_kappa_upper` |
| L4252 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.SmallPower.schatten_kappa_upper` |
| L4268 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Signs.statistical_calibration` |
| L4341 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Endpoint.near_infty` |
| L4374 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Endpoint.shift` |
| L4436 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Endpoint.vector_infinity_lower` |
| L4495 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Endpoint.matIP_scale` |
| L4499 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Endpoint.matIP_scale'` |
| L4503 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Endpoint.schatten_infinity_lower` |
| L4568 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.vector_linear_lower` |
| L4707 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Endpoint.singleton` |
| L4714 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Endpoint.vector_singleton_lower` |
| L4725 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Endpoint.schatten_singleton_lower` |
| L4745 | `def` | `DPTheory.PureDPNonEuclideanSCO.Threshold.soft` |
| L4747 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Threshold.soft_error` |
| L4755 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Threshold.interpolate` |
| L4768 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Threshold.vector_soft_threshold` |
| L4779 | `def` | `DPTheory.PureDPNonEuclideanSCO.Threshold.shrink` |
| L4782 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Threshold.pairing` |
| L4833 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Threshold.schatten_soft_threshold` |
| L4889 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Descent.maximize` |
| L5084 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Minimax.combine` |
| L5101 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Minimax.signs_constant` |
| L5372 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.excess_center` |
| L5403 | `def` | `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.vertex` |
| L5405 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.vertex_feasible` |
| L5410 | `def` | `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.offset` |
| L5412 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.offset_measurable` |
| L5418 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.offset_bound` |
| L5448 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.simplex_unrestricted_upper` |
| L5482 | `theorem` | `DPTheory.PureDPNonEuclideanSCO.Spectral.remove_offset` |
