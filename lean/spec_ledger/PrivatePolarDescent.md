# Kernel SpecAudit Ledger: `PrivatePolarDescent.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/PrivatePolarDescent.lean` |
| Module | `DPTheory.Papers.PrivatePolarDescent` |
| SHA-256 | `dd1c79f5776926f8255ce0eccda2e325c7fbf3c42713ee450eb64ef0bdbd27df` |
| Line Count | 2,225 |
| Total Local Kernel Declarations | 191 |
| User-Visible Declarations | 109 (95 public, 14 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 0 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 21 / 21 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 1 |
| Negative-Control / Anti-Gaming Theorems | 2 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (21)

### `DPTheory.PrivatePolarDescent.cubic` (`def`, L33)

```lean
def DPTheory.PrivatePolarDescent.cubic :
ℝ → ℝ
:=
fun x => x * (3 - x ^ 2) / 2
```

### `DPTheory.PrivatePolarDescent.Mat` (`abbrev`, L108)

```lean
abbrev DPTheory.PrivatePolarDescent.Mat :
ℕ → ℕ → Type
:=
fun m d => Matrix (Fin m) (Fin d) ℝ
```

### `DPTheory.PrivatePolarDescent.Vec` (`abbrev`, L109)

```lean
abbrev DPTheory.PrivatePolarDescent.Vec :
ℕ → Type
:=
fun d => Fin d → ℝ
```

### `DPTheory.PrivatePolarDescent.L` (`abbrev`, L110)

```lean
abbrev DPTheory.PrivatePolarDescent.L :
{m d : ℕ} → DPTheory.PrivatePolarDescent.Mat m d → Matrix (Fin m) (Fin m) ℝ
:=
fun {m d} A => DPTheory.HG08.gramEigenvectorMat A
```

### `DPTheory.PrivatePolarDescent.V` (`abbrev`, L111)

```lean
abbrev DPTheory.PrivatePolarDescent.V :
{m d : ℕ} → DPTheory.PrivatePolarDescent.Mat m d → Matrix (Fin m) (Fin d) ℝ
:=
fun {m d} A => DPTheory.HG08.matrixThinSVD_V A
```

### `DPTheory.PrivatePolarDescent.spectral` (`def`, L113)

```lean
def DPTheory.PrivatePolarDescent.spectral :
{m d : ℕ} →
  DPTheory.PrivatePolarDescent.Mat m d →
    DPTheory.PrivatePolarDescent.Vec m → DPTheory.PrivatePolarDescent.Mat m d
:=
fun {m d} A p =>
  DPTheory.PrivatePolarDescent.L A * Matrix.diagonal p * DPTheory.PrivatePolarDescent.V A
```

### `DPTheory.PrivatePolarDescent.mode` (`def`, L275)

```lean
def DPTheory.PrivatePolarDescent.mode :
{m d : ℕ} → DPTheory.PrivatePolarDescent.Mat m d → DPTheory.PrivatePolarDescent.Mat m d → Fin m → ℝ
:=
fun {m d} A P i =>
  DPTheory.HG08.singularVal A i *
    (1 -
      (DPTheory.PrivatePolarDescent.L A).col i ⬝ᵥ
        Matrix.mulVec P ((DPTheory.PrivatePolarDescent.V A).row i))
```

### `DPTheory.PrivatePolarDescent.coeff` (`def`, L317)

```lean
def DPTheory.PrivatePolarDescent.coeff :
Option ℕ → ℝ → ℝ → ℝ
:=
fun K a s =>
  match K with
  | none => 1
  | some k => DPTheory.PrivatePolarDescent.cubic^[k] (s / a)
```

### `DPTheory.PrivatePolarDescent.charge` (`def`, L322)

```lean
def DPTheory.PrivatePolarDescent.charge :
Option ℕ → ℝ → ℝ
:=
fun K a =>
  match K with
  | none => 0
  | some k => a * (8 / 11) ^ k
```

### `DPTheory.PrivatePolarDescent.polar` (`def`, L327)

```lean
def DPTheory.PrivatePolarDescent.polar :
{m d : ℕ} →
  DPTheory.PrivatePolarDescent.Mat m d →
    optParam (Option ℕ) none → optParam ℝ 0 → DPTheory.PrivatePolarDescent.Mat m d
:=
fun {m d} Y K a =>
  DPTheory.PrivatePolarDescent.spectral Y fun i =>
    DPTheory.PrivatePolarDescent.coeff K a (DPTheory.HG08.singularVal Y i)
```

### `DPTheory.PrivatePolarDescent.lambda` (`def`, L570)

```lean
def DPTheory.PrivatePolarDescent.lambda :
ℝ → ℝ
:=
fun δ => √(2 * Real.log (1.25 / δ))
```

### `DPTheory.PrivatePolarDescent.noise` (`abbrev`, L614)

```lean
abbrev DPTheory.PrivatePolarDescent.noise :
(m d : ℕ) → MeasureTheory.Measure (Fin (m * d) → ℝ)
:=
fun m d => MeasureTheory.Measure.pi fun x => ProbabilityTheory.gaussianReal 0 1
```

### `DPTheory.PrivatePolarDescent.excess` (`def`, L645)

```lean
def DPTheory.PrivatePolarDescent.excess :
{m d : ℕ} → DPTheory.PrivatePolarDescent.Mat m d → DPTheory.PrivatePolarDescent.Mat m d → ℝ
:=
fun {m d} A W => DPTheory.HG08.schattenNorm 1 A - DPTheory.HG08.matIP A W
```

### `DPTheory.PrivatePolarDescent.noisy` (`def`, L647)

```lean
def DPTheory.PrivatePolarDescent.noisy :
{m d : ℕ} →
  DPTheory.PrivatePolarDescent.Mat m d →
    ℝ → DPTheory.PrivatePolarDescent.Vec (m * d) → DPTheory.PrivatePolarDescent.Mat m d
:=
fun {m d} A σ z => A + σ • DPTheory.HG08.vecToMat z
```

### `DPTheory.PrivatePolarDescent.tail` (`def`, L649)

```lean
def DPTheory.PrivatePolarDescent.tail :
{m d : ℕ} → DPTheory.PrivatePolarDescent.Mat m d → ℝ → ℝ
:=
fun {m d} A s => ∑ i, min (DPTheory.HG08.singularVal A i) s
```

### `DPTheory.PrivatePolarDescent.avg` (`def`, L719)

```lean
def DPTheory.PrivatePolarDescent.avg :
{m d n : ℕ} → (Fin n → DPTheory.PrivatePolarDescent.Mat m d) → DPTheory.PrivatePolarDescent.Mat m d
:=
fun {m d n} X => (1 / ↑n) • ∑ i, X i
```

### `DPTheory.PrivatePolarDescent.Record` (`def`, L721)

```lean
def DPTheory.PrivatePolarDescent.Record :
ℕ → ℕ → ℕ → ℝ → Type
:=
fun m d r B =>
  { X // DPTheory.HG08.schattenNorm 1 X ≤ B ∧ DPTheory.HG08.schattenNorm 2 X ≤ B / √↑r }
```

### `DPTheory.PrivatePolarDescent.mean` (`def`, L724)

```lean
def DPTheory.PrivatePolarDescent.mean :
{m d n r : ℕ} →
  {B : ℝ} →
    (Fin n → DPTheory.PrivatePolarDescent.Record m d r B) → DPTheory.PrivatePolarDescent.Mat m d
:=
fun {m d n r} {B} X => DPTheory.PrivatePolarDescent.avg fun i => ↑(X i)
```

### `DPTheory.PrivatePolarDescent.output` (`def`, L763)

```lean
def DPTheory.PrivatePolarDescent.output :
{m d : ℕ} →
  DPTheory.PrivatePolarDescent.Mat m d →
    ℝ → MeasureTheory.Measure (DPTheory.PrivatePolarDescent.Mat m d)
:=
fun {m d} A σ =>
  MeasureTheory.Measure.map
    (fun z => DPTheory.PrivatePolarDescent.polar (DPTheory.PrivatePolarDescent.noisy A σ z))
    (DPTheory.PrivatePolarDescent.noise m d)
```

### `DPTheory.PrivatePolarDescent.scale` (`def`, L787)

```lean
def DPTheory.PrivatePolarDescent.scale :
ℝ → ℝ → ℝ → ℕ → ℕ → ℝ
:=
fun B ε δ n r => 2 * B / (↑n * √↑r) * (DPTheory.PrivatePolarDescent.lambda δ / ε)
```

### `DPTheory.PrivatePolarDescent.q` (`def`, L1618)

```lean
def DPTheory.PrivatePolarDescent.q :
ℕ → ℕ → ℕ → ℕ → ℝ → ℝ
:=
fun k d r n ε => ↑k * √(↑d / ↑r) / (↑n * ε)
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (70)

### `DPTheory.PrivatePolarDescent.cubic_error` (`theorem`, L35)

```lean
theorem DPTheory.PrivatePolarDescent.cubic_error :
∀ (x : ℝ), 1 - DPTheory.PrivatePolarDescent.cubic x = (1 - x) ^ 2 * (2 + x) / 2
```

### `DPTheory.PrivatePolarDescent.cubic_range` (`theorem`, L39)

```lean
theorem DPTheory.PrivatePolarDescent.cubic_range :
∀ {x : ℝ},
  x ∈ Set.Icc 0 1 →
    x ≤ DPTheory.PrivatePolarDescent.cubic x ∧ DPTheory.PrivatePolarDescent.cubic x ∈ Set.Icc 0 1
```

### `DPTheory.PrivatePolarDescent.cubic_growth` (`theorem`, L47)

```lean
theorem DPTheory.PrivatePolarDescent.cubic_growth :
∀ {x : ℝ}, x ∈ Set.Icc 0 (1 / 2) → 11 / 8 * x ≤ DPTheory.PrivatePolarDescent.cubic x
```

### `DPTheory.PrivatePolarDescent.iter_range` (`theorem`, L53)

```lean
theorem DPTheory.PrivatePolarDescent.iter_range :
∀ {x : ℝ},
  x ∈ Set.Icc 0 1 →
    ∀ (k : ℕ),
      x ≤ DPTheory.PrivatePolarDescent.cubic^[k] x ∧
        DPTheory.PrivatePolarDescent.cubic^[k] x ∈ Set.Icc 0 1
```

### `DPTheory.PrivatePolarDescent.warmup` (`theorem`, L61)

```lean
theorem DPTheory.PrivatePolarDescent.warmup :
∀ {x : ℝ},
  x ∈ Set.Icc 0 1 →
    ∀ (h : ℕ), 1 / 2 ≤ (11 / 8) ^ h * x → 1 / 2 ≤ DPTheory.PrivatePolarDescent.cubic^[h] x
```

### `DPTheory.PrivatePolarDescent.quadratic` (`theorem`, L73)

```lean
theorem DPTheory.PrivatePolarDescent.quadratic :
∀ {x : ℝ},
  x ∈ Set.Icc 0 1 →
    ∀ (h j : ℕ),
      1 / 2 ≤ (11 / 8) ^ h * x →
        1 - DPTheory.PrivatePolarDescent.cubic^[h + j] x ≤ 2 / 3 * (3 / 4) ^ 2 ^ j
```

### `DPTheory.PrivatePolarDescent.gap_free` (`theorem`, L84)

```lean
theorem DPTheory.PrivatePolarDescent.gap_free :
∀ {x : ℝ},
  x ∈ Set.Icc 0 1 → ∀ (k : ℕ), x * (1 - DPTheory.PrivatePolarDescent.cubic^[k] x) ≤ (8 / 11) ^ k
```

### `DPTheory.PrivatePolarDescent.pairing` (`theorem`, L116)

```lean
theorem DPTheory.PrivatePolarDescent.pairing :
∀ {m d : ℕ} (A : DPTheory.PrivatePolarDescent.Mat m d) (u : DPTheory.PrivatePolarDescent.Vec m)
  (v : DPTheory.PrivatePolarDescent.Vec d), u ⬝ᵥ Matrix.mulVec A v = DPTheory.HG08.matBilin A u v
```

### `DPTheory.PrivatePolarDescent.adj` (`theorem`, L120)

```lean
theorem DPTheory.PrivatePolarDescent.adj :
∀ {m d : ℕ} (A : DPTheory.PrivatePolarDescent.Mat m d) (u : DPTheory.PrivatePolarDescent.Vec m)
  (v : DPTheory.PrivatePolarDescent.Vec d),
  u ⬝ᵥ Matrix.mulVec A v = (Matrix.transpose A).mulVec u ⬝ᵥ v
```

### `DPTheory.PrivatePolarDescent.dot_sq` (`theorem`, L124)

```lean
theorem DPTheory.PrivatePolarDescent.dot_sq :
∀ {d : ℕ} (v : DPTheory.PrivatePolarDescent.Vec d), v ⬝ᵥ v = DPTheory.HG08.lpNorm 2 v ^ 2
```

### `DPTheory.PrivatePolarDescent.op_apply` (`theorem`, L128)

```lean
theorem DPTheory.PrivatePolarDescent.op_apply :
∀ {m d : ℕ} (A : DPTheory.PrivatePolarDescent.Mat m d) (v : DPTheory.PrivatePolarDescent.Vec d),
  DPTheory.HG08.lpNorm 2 (Matrix.mulVec A v) ≤
    DPTheory.HG08.schattenInfNorm A * DPTheory.HG08.lpNorm 2 v
```

### `DPTheory.PrivatePolarDescent.op_adj` (`theorem`, L134)

```lean
theorem DPTheory.PrivatePolarDescent.op_adj :
∀ {m d : ℕ} (A : DPTheory.PrivatePolarDescent.Mat m d) (u : DPTheory.PrivatePolarDescent.Vec m),
  DPTheory.HG08.lpNorm 2 ((Matrix.transpose A).mulVec u) ≤
    DPTheory.HG08.schattenInfNorm A * DPTheory.HG08.lpNorm 2 u
```

### `DPTheory.PrivatePolarDescent.left_iso` (`theorem`, L140)

```lean
theorem DPTheory.PrivatePolarDescent.left_iso :
∀ {m d : ℕ} (A : DPTheory.PrivatePolarDescent.Mat m d) (u : DPTheory.PrivatePolarDescent.Vec m),
  (DPTheory.PrivatePolarDescent.L A).transpose.mulVec u ⬝ᵥ
      (DPTheory.PrivatePolarDescent.L A).transpose.mulVec u =
    u ⬝ᵥ u
```

### `DPTheory.PrivatePolarDescent.right_short` (`theorem`, L144)

```lean
theorem DPTheory.PrivatePolarDescent.right_short :
∀ {m d : ℕ} (A : DPTheory.PrivatePolarDescent.Mat m d) (v : DPTheory.PrivatePolarDescent.Vec d),
  (DPTheory.PrivatePolarDescent.V A).mulVec v ⬝ᵥ (DPTheory.PrivatePolarDescent.V A).mulVec v ≤
    v ⬝ᵥ v
```

### `DPTheory.PrivatePolarDescent.spec_dot` (`theorem`, L159)

```lean
theorem DPTheory.PrivatePolarDescent.spec_dot :
∀ {m d : ℕ} (A : DPTheory.PrivatePolarDescent.Mat m d) (p u : DPTheory.PrivatePolarDescent.Vec m)
  (v : DPTheory.PrivatePolarDescent.Vec d),
  u ⬝ᵥ Matrix.mulVec (DPTheory.PrivatePolarDescent.spectral A p) v =
    ∑ i,
      (DPTheory.PrivatePolarDescent.L A).transpose.mulVec u i *
        (p i * (DPTheory.PrivatePolarDescent.V A).mulVec v i)
```

### `DPTheory.PrivatePolarDescent.spectral_norm` (`theorem`, L164)

```lean
theorem DPTheory.PrivatePolarDescent.spectral_norm :
∀ {m d : ℕ} (A : DPTheory.PrivatePolarDescent.Mat m d) (p : DPTheory.PrivatePolarDescent.Vec m)
  {b : ℝ},
  0 ≤ b →
    (∀ (i : Fin m), |p i| ≤ b) →
      DPTheory.HG08.schattenInfNorm (DPTheory.PrivatePolarDescent.spectral A p) ≤ b
```

### `DPTheory.PrivatePolarDescent.svd_left` (`theorem`, L188)

```lean
theorem DPTheory.PrivatePolarDescent.svd_left :
∀ {m d : ℕ} (A : DPTheory.PrivatePolarDescent.Mat m d),
  (DPTheory.PrivatePolarDescent.L A).transpose * A =
    Matrix.diagonal (DPTheory.HG08.singularVal A) * DPTheory.PrivatePolarDescent.V A
```

### `DPTheory.PrivatePolarDescent.svd_right` (`theorem`, L194)

```lean
theorem DPTheory.PrivatePolarDescent.svd_right :
∀ {m d : ℕ} (A : DPTheory.PrivatePolarDescent.Mat m d),
  A * (DPTheory.PrivatePolarDescent.V A).transpose =
    DPTheory.PrivatePolarDescent.L A * Matrix.diagonal (DPTheory.HG08.singularVal A)
```

### `DPTheory.PrivatePolarDescent.residual` (`theorem`, L205)

```lean
theorem DPTheory.PrivatePolarDescent.residual :
∀ {m d : ℕ} (Y : DPTheory.PrivatePolarDescent.Mat m d) (p : DPTheory.PrivatePolarDescent.Vec m)
  {c : ℝ},
  0 ≤ c →
    (∀ (i : Fin m), DPTheory.HG08.singularVal Y i * (1 - p i) ≤ c) →
      ∀ (u : DPTheory.PrivatePolarDescent.Vec m) (v : DPTheory.PrivatePolarDescent.Vec d),
        DPTheory.HG08.lpNorm 2 u = 1 →
          DPTheory.HG08.lpNorm 2 v = 1 →
            have P := DPTheory.PrivatePolarDescent.spectral Y p;
            2 * u ⬝ᵥ Matrix.mulVec Y v ≤
              (Matrix.transpose P).mulVec u ⬝ᵥ (Matrix.transpose Y).mulVec u +
                  Matrix.mulVec P v ⬝ᵥ Matrix.mulVec Y v +
                2 * c
```

### `DPTheory.PrivatePolarDescent.unit_bilin` (`theorem`, L241)

```lean
theorem DPTheory.PrivatePolarDescent.unit_bilin :
∀ {m d : ℕ} (A : DPTheory.PrivatePolarDescent.Mat m d) {u : DPTheory.PrivatePolarDescent.Vec m}
  {v : DPTheory.PrivatePolarDescent.Vec d},
  DPTheory.HG08.lpNorm 2 u ≤ 1 →
    DPTheory.HG08.lpNorm 2 v ≤ 1 → |u ⬝ᵥ Matrix.mulVec A v| ≤ DPTheory.HG08.schattenInfNorm A
```

### `DPTheory.PrivatePolarDescent.singular_direction` (`theorem`, L250)

```lean
theorem DPTheory.PrivatePolarDescent.singular_direction :
∀ {m d : ℕ} (A Y : DPTheory.PrivatePolarDescent.Mat m d) (p : DPTheory.PrivatePolarDescent.Vec m)
  {c : ℝ},
  0 ≤ c →
    (∀ (i : Fin m), DPTheory.HG08.singularVal Y i * (1 - p i) ≤ c) →
      (∀ (i : Fin m), |p i| ≤ 1) →
        ∀ (u : DPTheory.PrivatePolarDescent.Vec m) (v : DPTheory.PrivatePolarDescent.Vec d),
          DPTheory.HG08.lpNorm 2 u = 1 →
            DPTheory.HG08.lpNorm 2 v = 1 →
              ∀ {t : ℝ},
                0 ≤ t →
                  Matrix.mulVec A v = t • u →
                    (Matrix.transpose A).mulVec u = t • v →
                      have P := DPTheory.PrivatePolarDescent.spectral Y p;
                      t * (1 - u ⬝ᵥ Matrix.mulVec P v) ≤
                        min (2 * t) (2 * DPTheory.HG08.schattenInfNorm (Y - A) + c)
```

### `DPTheory.PrivatePolarDescent.excess_sum` (`theorem`, L278)

```lean
theorem DPTheory.PrivatePolarDescent.excess_sum :
∀ {m d : ℕ} (A P : DPTheory.PrivatePolarDescent.Mat m d),
  DPTheory.HG08.schattenNorm 1 A - DPTheory.HG08.matIP A P =
    ∑ i, DPTheory.PrivatePolarDescent.mode A P i
```

### `DPTheory.PrivatePolarDescent.frame` (`theorem`, L293)

```lean
theorem DPTheory.PrivatePolarDescent.frame :
∀ {m d : ℕ} (A : DPTheory.PrivatePolarDescent.Mat m d) (i : Fin m),
  DPTheory.HG08.singularVal A i ≠ 0 →
    DPTheory.HG08.lpNorm 2 ((DPTheory.PrivatePolarDescent.L A).col i) = 1 ∧
      DPTheory.HG08.lpNorm 2 ((DPTheory.PrivatePolarDescent.V A).row i) = 1 ∧
        Matrix.mulVec A ((DPTheory.PrivatePolarDescent.V A).row i) =
            DPTheory.HG08.singularVal A i • (DPTheory.PrivatePolarDescent.L A).col i ∧
          (Matrix.transpose A).mulVec ((DPTheory.PrivatePolarDescent.L A).col i) =
            DPTheory.HG08.singularVal A i • (DPTheory.PrivatePolarDescent.V A).row i
```

### `DPTheory.PrivatePolarDescent.coeff_bounds` (`theorem`, L330)

```lean
theorem DPTheory.PrivatePolarDescent.coeff_bounds :
∀ (K : Option ℕ) {a s : ℝ},
  0 ≤ s →
    s ≤ a →
      |DPTheory.PrivatePolarDescent.coeff K a s| ≤ 1 ∧
        s * (1 - DPTheory.PrivatePolarDescent.coeff K a s) ≤ DPTheory.PrivatePolarDescent.charge K a
```

### `DPTheory.PrivatePolarDescent.feasible` (`theorem`, L346)

```lean
theorem DPTheory.PrivatePolarDescent.feasible :
∀ {m d : ℕ} (Y : DPTheory.PrivatePolarDescent.Mat m d) (K : Option ℕ) {a : ℝ},
  DPTheory.HG08.schattenInfNorm Y ≤ a →
    DPTheory.HG08.schattenInfNorm (DPTheory.PrivatePolarDescent.polar Y K a) ≤ 1
```

### `DPTheory.PrivatePolarDescent.mode_bound` (`theorem`, L351)

```lean
theorem DPTheory.PrivatePolarDescent.mode_bound :
∀ {m d : ℕ} (A Y : DPTheory.PrivatePolarDescent.Mat m d) (K : Option ℕ) {a : ℝ},
  DPTheory.HG08.schattenInfNorm Y ≤ a →
    ∀ (i : Fin m),
      DPTheory.PrivatePolarDescent.mode A (DPTheory.PrivatePolarDescent.polar Y K a) i ≤
        min (2 * DPTheory.HG08.singularVal A i)
          (2 * DPTheory.HG08.schattenInfNorm (Y - A) + DPTheory.PrivatePolarDescent.charge K a)
```

### `DPTheory.PrivatePolarDescent.directional_loss` (`theorem`, L365)

```lean
theorem DPTheory.PrivatePolarDescent.directional_loss :
∀ {m d : ℕ} (A Y : DPTheory.PrivatePolarDescent.Mat m d) (K : Option ℕ) {a : ℝ},
  DPTheory.HG08.schattenInfNorm Y ≤ a →
    0 ≤
        DPTheory.HG08.schattenNorm 1 A -
          DPTheory.HG08.matIP A (DPTheory.PrivatePolarDescent.polar Y K a) ∧
      DPTheory.HG08.schattenNorm 1 A -
          DPTheory.HG08.matIP A (DPTheory.PrivatePolarDescent.polar Y K a) ≤
        ∑ i,
          min (2 * DPTheory.HG08.singularVal A i)
            (2 * DPTheory.HG08.schattenInfNorm (Y - A) + DPTheory.PrivatePolarDescent.charge K a)
```

### `DPTheory.PrivatePolarDescent.exact_polar` (`theorem`, L377)

```lean
theorem DPTheory.PrivatePolarDescent.exact_polar :
∀ {m d : ℕ} (A : DPTheory.PrivatePolarDescent.Mat m d),
  DPTheory.HG08.schattenInfNorm (DPTheory.PrivatePolarDescent.polar A) ≤ 1 ∧
    DPTheory.HG08.matIP A (DPTheory.PrivatePolarDescent.polar A) = DPTheory.HG08.schattenNorm 1 A
```

### `DPTheory.PrivatePolarDescent.polar_start` (`theorem`, L389)

```lean
theorem DPTheory.PrivatePolarDescent.polar_start :
∀ {m d : ℕ} (A : DPTheory.PrivatePolarDescent.Mat m d) (a : ℝ),
  DPTheory.PrivatePolarDescent.polar A (some 0) a = a⁻¹ • A
```

### `DPTheory.PrivatePolarDescent.polar_step` (`theorem`, L396)

```lean
theorem DPTheory.PrivatePolarDescent.polar_step :
∀ {m d : ℕ} (A : DPTheory.PrivatePolarDescent.Mat m d) (a : ℝ) (k : ℕ),
  have P := DPTheory.PrivatePolarDescent.polar A (some k) a;
  DPTheory.PrivatePolarDescent.polar A (some (k + 1)) a =
    (1 / 2) • (3 • P - P * Matrix.transpose P * P)
```

### `DPTheory.PrivatePolarDescent.polar_limit` (`theorem`, L435)

```lean
theorem DPTheory.PrivatePolarDescent.polar_limit :
∀ {m d : ℕ} (Y : DPTheory.PrivatePolarDescent.Mat m d),
  Filter.Tendsto
    (fun k => DPTheory.PrivatePolarDescent.polar Y (some k) (DPTheory.HG08.schattenInfNorm Y))
    Filter.atTop (nhds (DPTheory.PrivatePolarDescent.polar Y))
```

### `DPTheory.PrivatePolarDescent.measurable_polar` (`theorem`, L464)

```lean
theorem DPTheory.PrivatePolarDescent.measurable_polar :
∀ {m d : ℕ}, Measurable fun A => DPTheory.PrivatePolarDescent.polar A
```

### `DPTheory.PrivatePolarDescent.gaussian_op_sq` (`theorem`, L477)

```lean
theorem DPTheory.PrivatePolarDescent.gaussian_op_sq :
∀ {m b : ℕ},
  1 ≤ m →
    m ≤ b →
      have μG := MeasureTheory.Measure.pi fun x => ProbabilityTheory.gaussianReal 0 1;
      MeasureTheory.Integrable
          (fun ω => DPTheory.HG08.schattenInfNorm (DPTheory.HG08.vecToMat ω) ^ 2) μG ∧
        ∫ (ω : Fin (m * b) → ℝ), DPTheory.HG08.schattenInfNorm (DPTheory.HG08.vecToMat ω) ^ 2 ∂μG ≤
          72 * ↑b
```

### `DPTheory.PrivatePolarDescent.profile` (`theorem`, L548)

```lean
theorem DPTheory.PrivatePolarDescent.profile :
∀ {X Y : Type} [inst : MeasurableSpace Y] {M : X → MeasureTheory.Measure Y} {Adj : X → X → Prop}
  {ε μ : ℝ},
  0 ≤ ε →
    0 < μ →
      DPTheory.ProbFDP M Adj (DPTheory.Paper17.gaussianTradeoff μ) →
        DPTheory.ProbApproxDP M Adj ε (DPTheory.ExactContinualCountingConstants.analyticDelta μ ε)
```

### `DPTheory.PrivatePolarDescent.adaptive_accounting` (`theorem`, L560)

```lean
theorem DPTheory.PrivatePolarDescent.adaptive_accounting :
∀ {X : Type} {Adj : X → X → Prop} {ε μ : ℝ},
  0 ≤ ε →
    0 < μ →
      ∀ (T : ℕ) (q : (t : Fin T) → X → (Fin ↑t → ℝ) → ℝ),
        (∀ (t : Fin T) (x : X), Measurable (q t x)) →
          (∀ (x y : X),
              Adj x y → ∀ (z : Fin T → ℝ), DPTheory.Paper17.adaptiveQuadVar 1 T q x y z ≤ μ ^ 2) →
            DPTheory.ProbApproxDP (DPTheory.Paper17.adaptiveGaussKernel 1 T q) Adj ε
              (DPTheory.ExactContinualCountingConstants.analyticDelta μ ε)
```

### `DPTheory.PrivatePolarDescent.lambda_one` (`theorem`, L572)

```lean
theorem DPTheory.PrivatePolarDescent.lambda_one :
∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 100 → 1 ≤ DPTheory.PrivatePolarDescent.lambda δ
```

### `DPTheory.PrivatePolarDescent.calibration` (`theorem`, L577)

```lean
theorem DPTheory.PrivatePolarDescent.calibration :
∀ {ε δ : ℝ},
  0 < ε →
    ε ≤ 1 →
      0 < δ →
        δ ≤ 1 / 100 →
          DPTheory.ExactContinualCountingConstants.analyticDelta
              (ε / DPTheory.PrivatePolarDescent.lambda δ) ε ≤
            δ
```

### `DPTheory.PrivatePolarDescent.gaussian_op` (`theorem`, L616)

```lean
theorem DPTheory.PrivatePolarDescent.gaussian_op :
∀ {m d : ℕ},
  1 ≤ m →
    m ≤ d →
      MeasureTheory.Integrable (fun z => DPTheory.HG08.schattenInfNorm (DPTheory.HG08.vecToMat z))
          (DPTheory.PrivatePolarDescent.noise m d) ∧
        ∫ (z : Fin (m * d) → ℝ),
            DPTheory.HG08.schattenInfNorm
              (DPTheory.HG08.vecToMat z) ∂DPTheory.PrivatePolarDescent.noise m d ≤
          9 * √↑d
```

### `DPTheory.PrivatePolarDescent.spectral_tail` (`theorem`, L651)

```lean
theorem DPTheory.PrivatePolarDescent.spectral_tail :
∀ {m d : ℕ},
  1 ≤ m →
    m ≤ d →
      ∀ (A : DPTheory.PrivatePolarDescent.Mat m d) {σ : ℝ},
        0 ≤ σ →
          ∫ (z : Fin (m * d) → ℝ),
              DPTheory.PrivatePolarDescent.excess A
                (DPTheory.PrivatePolarDescent.polar
                  (DPTheory.PrivatePolarDescent.noisy A σ
                    z)) ∂DPTheory.PrivatePolarDescent.noise m d ≤
            18 * DPTheory.PrivatePolarDescent.tail A (σ * √↑d)
```

### `DPTheory.PrivatePolarDescent.support_le_rank` (`theorem`, L683)

```lean
theorem DPTheory.PrivatePolarDescent.support_le_rank :
∀ {m d : ℕ} (A : DPTheory.PrivatePolarDescent.Mat m d),
  {i | DPTheory.HG08.singularVal A i ≠ 0}.card ≤ Matrix.rank A
```

### `DPTheory.PrivatePolarDescent.tail_rank` (`theorem`, L694)

```lean
theorem DPTheory.PrivatePolarDescent.tail_rank :
∀ {m d : ℕ} (A : DPTheory.PrivatePolarDescent.Mat m d) {k : ℕ},
  Matrix.rank A ≤ k → ∀ {s : ℝ}, 0 ≤ s → DPTheory.PrivatePolarDescent.tail A s ≤ ↑k * s
```

### `DPTheory.PrivatePolarDescent.rank_upper` (`theorem`, L710)

```lean
theorem DPTheory.PrivatePolarDescent.rank_upper :
∀ {m d : ℕ},
  1 ≤ m →
    m ≤ d →
      ∀ (A : DPTheory.PrivatePolarDescent.Mat m d) {k : ℕ},
        Matrix.rank A ≤ k →
          ∀ {σ : ℝ},
            0 ≤ σ →
              ∫ (z : Fin (m * d) → ℝ),
                  DPTheory.PrivatePolarDescent.excess A
                    (DPTheory.PrivatePolarDescent.polar
                      (DPTheory.PrivatePolarDescent.noisy A σ
                        z)) ∂DPTheory.PrivatePolarDescent.noise m d ≤
                18 * ↑k * σ * √↑d
```

### `DPTheory.PrivatePolarDescent.mean_budget` (`theorem`, L726)

```lean
theorem DPTheory.PrivatePolarDescent.mean_budget :
∀ {m d n r : ℕ} {B : ℝ},
  0 < n →
    ∀ (X : Fin n → DPTheory.PrivatePolarDescent.Record m d r B),
      DPTheory.HG08.schattenNorm 1 (DPTheory.PrivatePolarDescent.mean X) ≤ B
```

### `DPTheory.PrivatePolarDescent.sensitivity` (`theorem`, L734)

```lean
theorem DPTheory.PrivatePolarDescent.sensitivity :
∀ {m d n r : ℕ} {B : ℝ},
  0 < B →
    ∀ (X Y : Fin n → DPTheory.PrivatePolarDescent.Record m d r B)
      [inst : DecidableEq (DPTheory.PrivatePolarDescent.Record m d r B)],
      DPTheory.HammingAdj X Y →
        DPTheory.Paper17.l2Norm
            (DPTheory.HG08.matToVec (DPTheory.PrivatePolarDescent.mean Y) -
              DPTheory.HG08.matToVec (DPTheory.PrivatePolarDescent.mean X)) ≤
          2 * B / (↑n * √↑r)
```

### `DPTheory.PrivatePolarDescent.post_eq` (`theorem`, L765)

```lean
theorem DPTheory.PrivatePolarDescent.post_eq :
∀ {m d : ℕ} (F : DPTheory.PrivatePolarDescent.Mat m d → DPTheory.PrivatePolarDescent.Mat m d),
  Measurable F →
    ∀ (A : DPTheory.PrivatePolarDescent.Mat m d) (σ : ℝ),
      MeasureTheory.Measure.map (fun z => F (DPTheory.PrivatePolarDescent.noisy A σ z))
          (DPTheory.PrivatePolarDescent.noise m d) =
        MeasureTheory.Measure.map (fun z => F (DPTheory.HG08.vecToMat z))
          (DPTheory.Paper17.gaussianVecMeasure (DPTheory.HG08.matToVec A) (DPTheory.Paper17.nnSq σ))
```

### `DPTheory.PrivatePolarDescent.private_post` (`theorem`, L789)

```lean
theorem DPTheory.PrivatePolarDescent.private_post :
∀ {m d n r : ℕ} {B ε δ : ℝ},
  0 < B →
    0 < n →
      0 < r →
        0 < ε →
          ε ≤ 1 →
            0 < δ →
              δ ≤ 1 / 100 →
                ∀ [inst : DecidableEq (DPTheory.PrivatePolarDescent.Record m d r B)]
                  {F : DPTheory.PrivatePolarDescent.Mat m d → DPTheory.PrivatePolarDescent.Mat m d},
                  Measurable F →
                    DPTheory.ProbApproxDP
                      (fun X =>
                        MeasureTheory.Measure.map
                          (fun z =>
                            F
                              (DPTheory.PrivatePolarDescent.noisy
                                (DPTheory.PrivatePolarDescent.mean X)
                                (DPTheory.PrivatePolarDescent.scale B ε δ n r) z))
                          (DPTheory.PrivatePolarDescent.noise m d))
                      DPTheory.HammingAdj ε δ
```

### `DPTheory.PrivatePolarDescent.private_polar` (`theorem`, L809)

```lean
theorem DPTheory.PrivatePolarDescent.private_polar :
∀ {m d n r : ℕ} {B ε δ : ℝ},
  0 < B →
    0 < n →
      0 < r →
        0 < ε →
          ε ≤ 1 →
            0 < δ →
              δ ≤ 1 / 100 →
                ∀ [inst : DecidableEq (DPTheory.PrivatePolarDescent.Record m d r B)],
                  DPTheory.ProbApproxDP
                    (fun X =>
                      DPTheory.PrivatePolarDescent.output (DPTheory.PrivatePolarDescent.mean X)
                        (DPTheory.PrivatePolarDescent.scale B ε δ n r))
                    DPTheory.HammingAdj ε δ
```

### `DPTheory.PrivatePolarDescent.excess_meas` (`theorem`, L817)

```lean
theorem DPTheory.PrivatePolarDescent.excess_meas :
∀ {m d : ℕ} (A : DPTheory.PrivatePolarDescent.Mat m d),
  Measurable (DPTheory.PrivatePolarDescent.excess A)
```

### `DPTheory.PrivatePolarDescent.upper` (`theorem`, L821)

```lean
theorem DPTheory.PrivatePolarDescent.upper :
∀ {m d n k r : ℕ} {B ε δ : ℝ},
  0 < B →
    0 < n →
      0 < r →
        1 ≤ m →
          m ≤ d →
            0 < ε →
              ε ≤ 1 →
                0 < δ →
                  δ ≤ 1 / 100 →
                    ∀ [inst : DecidableEq (DPTheory.PrivatePolarDescent.Record m d r B)],
                      ∃ M,
                        DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ ∧
                          (∀ (X : Fin n → DPTheory.PrivatePolarDescent.Record m d r B),
                              ∀ᵐ (W : Matrix (Fin m) (Fin d) ℝ) ∂M X,
                                DPTheory.HG08.schattenInfNorm W ≤ 1) ∧
                            ∀ (X : Fin n → DPTheory.PrivatePolarDescent.Record m d r B),
                              Matrix.rank (DPTheory.PrivatePolarDescent.mean X) ≤ k →
                                ∫ (W : DPTheory.PrivatePolarDescent.Mat m d),
                                    DPTheory.PrivatePolarDescent.excess
                                      (DPTheory.PrivatePolarDescent.mean X) W ∂M X ≤
                                  B *
                                    min 1
                                      (36 * DPTheory.PrivatePolarDescent.lambda δ * ↑k *
                                          √(↑d / ↑r) /
                                        (↑n * ε))
```

### `DPTheory.PrivatePolarDescent.op_to_p` (`theorem`, L1373)

```lean
theorem DPTheory.PrivatePolarDescent.op_to_p :
∀ {m d : ℕ} {p : ℝ},
  0 < p →
    ∀ (A : DPTheory.PrivatePolarDescent.Mat m d),
      DPTheory.HG08.schattenInfNorm A ≤ 1 → DPTheory.HG08.schattenNorm p A ≤ ↑m ^ (1 / p)
```

### `DPTheory.PrivatePolarDescent.ip_smul` (`theorem`, L1383)

```lean
theorem DPTheory.PrivatePolarDescent.ip_smul :
∀ {m d : ℕ} (A W : DPTheory.PrivatePolarDescent.Mat m d) (t : ℝ),
  DPTheory.HG08.matIP (t • A) W = t * DPTheory.HG08.matIP A W
```

### `DPTheory.PrivatePolarDescent.empirical` (`theorem`, L1386)

```lean
theorem DPTheory.PrivatePolarDescent.empirical :
∀ {m d n : ℕ} (S : Fin n → DPTheory.PrivatePolarDescent.Mat m d)
  (W Z : DPTheory.PrivatePolarDescent.Mat m d),
  1 / ↑n * ∑ i, (DPTheory.HG08.matLinLoss (S i) W - DPTheory.HG08.matLinLoss (S i) Z) =
    DPTheory.HG08.matIP (DPTheory.PrivatePolarDescent.avg S) Z -
      DPTheory.HG08.matIP (DPTheory.PrivatePolarDescent.avg S) W
```

### `DPTheory.PrivatePolarDescent.ip_le` (`theorem`, L1397)

```lean
theorem DPTheory.PrivatePolarDescent.ip_le :
∀ {m d : ℕ} (A W : DPTheory.PrivatePolarDescent.Mat m d),
  DPTheory.HG08.schattenInfNorm W ≤ 1 → |DPTheory.HG08.matIP A W| ≤ DPTheory.HG08.schattenNorm 1 A
```

### `DPTheory.PrivatePolarDescent.int_ip` (`theorem`, L1401)

```lean
theorem DPTheory.PrivatePolarDescent.int_ip :
∀ {m d : ℕ} (A : DPTheory.PrivatePolarDescent.Mat m d)
  {μ : MeasureTheory.Measure (DPTheory.PrivatePolarDescent.Mat m d)}
  [MeasureTheory.IsProbabilityMeasure μ],
  (∀ᵐ (W : Matrix (Fin m) (Fin d) ℝ) ∂μ, DPTheory.HG08.schattenInfNorm W ≤ 1) →
    MeasureTheory.Integrable (DPTheory.HG08.matIP A) μ
```

### `DPTheory.PrivatePolarDescent.known_block_lower` (`theorem`, L1620)

```lean
theorem DPTheory.PrivatePolarDescent.known_block_lower :
∀ {d n k r : ℕ} {ε δ : ℝ},
  1 ≤ k →
    k ≤ d →
      1 ≤ r →
        r ≤ k →
          0 < n →
            0 < ε →
              ε ≤ 1 →
                0 < δ →
                  δ ≤ 1 / (100 * ↑n) →
                    ∀
                      (M :
                        (Fin n → DPTheory.PrivatePolarDescent.Record k d r 1) →
                          MeasureTheory.Measure (DPTheory.PrivatePolarDescent.Mat k d)),
                      DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ →
                        (∀ (S : Fin n → DPTheory.PrivatePolarDescent.Record k d r 1),
                            ∀ᵐ (W : Matrix (Fin k) (Fin d) ℝ) ∂M S,
                              DPTheory.HG08.schattenInfNorm W ≤ 1) →
                          ∃ S,
                            10 ^ (-80) * min 1 (DPTheory.PrivatePolarDescent.q k d r n ε) ≤
                              ∫ (W : DPTheory.PrivatePolarDescent.Mat k d),
                                DPTheory.PrivatePolarDescent.excess
                                  (DPTheory.PrivatePolarDescent.mean S) W ∂M S
```

### `DPTheory.PrivatePolarDescent.rank_sub` (`theorem`, L1702)

```lean
theorem DPTheory.PrivatePolarDescent.rank_sub :
∀ {m d : ℕ} (A B : DPTheory.PrivatePolarDescent.Mat m d),
  Matrix.rank (A - B) ≤ Matrix.rank A + Matrix.rank B
```

### `DPTheory.PrivatePolarDescent.op_neg` (`theorem`, L1710)

```lean
theorem DPTheory.PrivatePolarDescent.op_neg :
∀ {m d : ℕ} (A : DPTheory.PrivatePolarDescent.Mat m d),
  DPTheory.HG08.schattenInfNorm (-A) = DPTheory.HG08.schattenInfNorm A
```

### `DPTheory.PrivatePolarDescent.measurable_fit` (`theorem`, L1713)

```lean
theorem DPTheory.PrivatePolarDescent.measurable_fit :
∀ (m d k : ℕ) {τ : ℝ},
  0 < τ →
    ∃ F,
      Measurable F ∧
        (∀ (Y : DPTheory.PrivatePolarDescent.Mat m d), Matrix.rank (F Y) ≤ k) ∧
          ∀ (Y A : DPTheory.PrivatePolarDescent.Mat m d),
            Matrix.rank A ≤ k →
              DPTheory.HG08.schattenInfNorm (Y - F Y) ≤ DPTheory.HG08.schattenInfNorm (Y - A) + τ
```

### `DPTheory.PrivatePolarDescent.mean_estimation` (`theorem`, L1745)

```lean
theorem DPTheory.PrivatePolarDescent.mean_estimation :
∀ {m d : ℕ},
  1 ≤ m →
    m ≤ d →
      ∀ (k : ℕ) {σ : ℝ},
        0 < σ →
          ∃ F,
            Measurable F ∧
              ∀ (A : DPTheory.PrivatePolarDescent.Mat m d),
                Matrix.rank A ≤ k →
                  ∫ (z : Fin (m * d) → ℝ),
                      DPTheory.HG08.schattenNorm 1
                        (F (DPTheory.PrivatePolarDescent.noisy A σ z) -
                          A) ∂DPTheory.PrivatePolarDescent.noise m d ≤
                    38 * ↑k * σ * √↑d
```

### `DPTheory.PrivatePolarDescent.polar_quadratic` (`theorem`, L1782)

```lean
theorem DPTheory.PrivatePolarDescent.polar_quadratic :
∀ {m d : ℕ} (Y : DPTheory.PrivatePolarDescent.Mat m d) {a : ℝ},
  DPTheory.HG08.schattenInfNorm Y ≤ a →
    ∀ (h j : ℕ),
      (∀ (i : Fin m),
          DPTheory.HG08.singularVal Y i ≠ 0 →
            1 / 2 ≤ (11 / 8) ^ h * (DPTheory.HG08.singularVal Y i / a)) →
        DPTheory.HG08.schattenInfNorm
            (DPTheory.PrivatePolarDescent.polar Y (some (h + j)) a -
              DPTheory.PrivatePolarDescent.polar Y) ≤
          2 / 3 * (3 / 4) ^ 2 ^ j
```

### `DPTheory.PrivatePolarDescent.round_accounting` (`theorem`, L1814)

```lean
theorem DPTheory.PrivatePolarDescent.round_accounting :
∀ {T N : ℕ} {X : Type} {Adj : X → X → Prop} {ε : ℝ},
  0 ≤ ε →
    ∀ (round : Fin N → Fin T) (s σ : DPTheory.PrivatePolarDescent.Vec T),
      (∀ (t : Fin T), 0 < σ t) →
        ∀ (f : (i : Fin N) → X → (Fin ↑i → ℝ) → ℝ),
          (∀ (i : Fin N) (x : X), Measurable (f i x)) →
            (∀ (x y : X),
                Adj x y →
                  ∀ (z : DPTheory.PrivatePolarDescent.Vec N) (t : Fin T),
                    ∑ i with round i = t,
                        (f i x (DPTheory.Paper17.prefixHist i z) -
                            f i y (DPTheory.Paper17.prefixHist i z)) ^
                          2 ≤
                      s t ^ 2) →
              0 < ∑ t, s t ^ 2 / σ t ^ 2 →
                DPTheory.ProbApproxDP
                  (DPTheory.Paper17.adaptiveGaussKernel 1 N fun i x z => f i x z / σ (round i)) Adj
                  ε
                  (DPTheory.ExactContinualCountingConstants.analyticDelta
                    (√(∑ t, s t ^ 2 / σ t ^ 2)) ε)
```

### `DPTheory.PrivatePolarDescent.fixed_shifts` (`theorem`, L1838)

```lean
theorem DPTheory.PrivatePolarDescent.fixed_shifts :
∀ {N : ℕ} (u v : DPTheory.PrivatePolarDescent.Vec N) {ε δ : ℝ},
  0 ≤ δ →
    0 < DPTheory.Paper17.l2Norm (u - v) →
      (DPTheory.ExactContinualCountingConstants.analyticDelta (DPTheory.Paper17.l2Norm (u - v)) ε ≤
          δ ↔
        ∀ (S : Set (Fin N → ℝ)),
          MeasurableSet S →
            (DPTheory.Paper17.gaussianVecMeasure v 1) S ≤
              ENNReal.ofReal (Real.exp ε) * (DPTheory.Paper17.gaussianVecMeasure u 1) S +
                ENNReal.ofReal δ)
```

### `DPTheory.PrivatePolarDescent.logarithmic_warmup` (`theorem`, L1853)

```lean
theorem DPTheory.PrivatePolarDescent.logarithmic_warmup :
∀ {a s : ℝ},
  0 < s → s ≤ a → 1 / 2 ≤ (11 / 8) ^ ⌈Real.log (a / (2 * s)) / Real.log (11 / 8)⌉₊ * (s / a)
```

### `DPTheory.PrivatePolarDescent.rank_one_loss` (`theorem`, L1910)

```lean
theorem DPTheory.PrivatePolarDescent.rank_one_loss :
∀ {m d : ℕ} (A Y : DPTheory.PrivatePolarDescent.Mat m d),
  Matrix.rank A ≤ 1 →
    DPTheory.PrivatePolarDescent.excess A (DPTheory.PrivatePolarDescent.polar Y) ≤
      2 * DPTheory.HG08.schattenInfNorm (Y - A)
```

### `DPTheory.PrivatePolarDescent.controls` (`theorem`, L1948)

```lean
theorem DPTheory.PrivatePolarDescent.controls :
have σ := DPTheory.PrivatePolarDescent.scale 1 1 (1 / 100000000) 32768 1;
0 < σ ∧
  18 * σ * √4096 < 4096 * σ ∧
    18 * σ * √4096 < min 1 (18 * 4096 * σ * √4096) ∧
      DPTheory.PrivatePolarDescent.q 4096 4096 1 32768 1 = 8 ∧
        DPTheory.PrivatePolarDescent.q 1 4096 1 32768 1 = 1 / 512
```

### `DPTheory.PrivatePolarDescent.directional_pairing` (`theorem`, L1960)

```lean
theorem DPTheory.PrivatePolarDescent.directional_pairing :
∀ {m d : ℕ} (A E : DPTheory.PrivatePolarDescent.Mat m d) (K : Option ℕ) {a : ℝ},
  DPTheory.HG08.schattenInfNorm (A + E) ≤ a →
    DPTheory.HG08.matIP A
        (DPTheory.PrivatePolarDescent.polar A - DPTheory.PrivatePolarDescent.polar (A + E) K a) ≤
      ∑ i,
        min (2 * DPTheory.HG08.singularVal A i)
          (2 * DPTheory.HG08.schattenInfNorm E + DPTheory.PrivatePolarDescent.charge K a)
```

### `DPTheory.PrivatePolarDescent.private_estimator` (`theorem`, L1968)

```lean
theorem DPTheory.PrivatePolarDescent.private_estimator :
∀ {m d n r : ℕ} {B ε δ : ℝ},
  0 < B →
    0 < n →
      0 < r →
        1 ≤ m →
          m ≤ d →
            0 < ε →
              ε ≤ 1 →
                0 < δ →
                  δ ≤ 1 / 100 →
                    ∀ (k : ℕ),
                      ∃ M,
                        DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ ∧
                          ∀ (X : Fin n → DPTheory.PrivatePolarDescent.Record m d r B),
                            Matrix.rank (DPTheory.PrivatePolarDescent.mean X) ≤ k →
                              ∫ (W : DPTheory.PrivatePolarDescent.Mat m d),
                                  DPTheory.HG08.schattenNorm 1
                                    (W - DPTheory.PrivatePolarDescent.mean X) ∂M X ≤
                                76 * B * DPTheory.PrivatePolarDescent.lambda δ *
                                  DPTheory.PrivatePolarDescent.q k d r n ε
```

### `DPTheory.PrivatePolarDescent.profile_lower` (`theorem`, L1997)

```lean
theorem DPTheory.PrivatePolarDescent.profile_lower :
∀ {μ : ℝ},
  0 < μ →
    ∀ (ε z : ℝ),
      DPTheory.Paper03.stdNormalCDF (μ - z) - Real.exp ε * DPTheory.Paper03.stdNormalCDF (-z) ≤
        DPTheory.ExactContinualCountingConstants.analyticDelta μ ε
```

### `DPTheory.PrivatePolarDescent.profile_strict` (`theorem`, L2010)

```lean
theorem DPTheory.PrivatePolarDescent.profile_strict :
∀ (ε : ℝ),
  StrictMonoOn (fun μ => DPTheory.ExactContinualCountingConstants.analyticDelta μ ε) (Set.Ioi 0)
```

### `DPTheory.PrivatePolarDescent.exact_budget` (`theorem`, L2020)

```lean
theorem DPTheory.PrivatePolarDescent.exact_budget :
∀ {ε δ : ℝ},
  0 < ε →
    ε ≤ 1 →
      0 < δ →
        δ ≤ 1 / 100 →
          ∃! μ,
            0 < μ ∧
              DPTheory.ExactContinualCountingConstants.analyticDelta μ ε = δ ∧
                1 / μ ≤ DPTheory.PrivatePolarDescent.lambda δ / ε
```

## 3. Compiled Non-Vacuity Witnesses (1)

### `DPTheory.PrivatePolarDescent.witness` (`theorem`, L1921)

```lean
theorem DPTheory.PrivatePolarDescent.witness :
∃ X M,
  Matrix.rank (DPTheory.PrivatePolarDescent.mean X) ≤ 1 ∧
    DPTheory.HG08.schattenNorm 1 (DPTheory.PrivatePolarDescent.mean X) = 1 ∧
      DPTheory.ProbApproxDP M DPTheory.HammingAdj 1 (1 / 100000000) ∧
        (∀ (Z : Fin 32768 → DPTheory.PrivatePolarDescent.Record 4096 4096 1 1),
            ∀ᵐ (W : Matrix (Fin 4096) (Fin 4096) ℝ) ∂M Z, DPTheory.HG08.schattenInfNorm W ≤ 1) ∧
          ∫ (W : DPTheory.PrivatePolarDescent.Mat 4096 4096),
                DPTheory.PrivatePolarDescent.excess (DPTheory.PrivatePolarDescent.mean X) W ∂M X ≤
              9 / 16 ∧
            ∀ (Y : DPTheory.PrivatePolarDescent.Mat 4096 4096),
              DPTheory.PrivatePolarDescent.excess (DPTheory.PrivatePolarDescent.mean X)
                  (DPTheory.PrivatePolarDescent.polar Y) ≤
                2 * DPTheory.HG08.schattenInfNorm (Y - DPTheory.PrivatePolarDescent.mean X)
```

## 4. Negative-Control / Anti-Gaming Theorems (2)

### `DPTheory.PrivatePolarDescent.neg_control_noiseless_not_dp` (`theorem`, L2099)

```lean
theorem DPTheory.PrivatePolarDescent.neg_control_noiseless_not_dp :
∀ {m d n r : ℕ} {B ε δ : ℝ},
  0 < B →
    0 < n →
      0 < r →
        0 < m →
          0 < d →
            δ < 1 →
              ¬DPTheory.ProbApproxDP
                  (fun X =>
                    DPTheory.PrivatePolarDescent.output (DPTheory.PrivatePolarDescent.mean X) 0)
                  DPTheory.HammingAdj ε δ
```

### `DPTheory.PrivatePolarDescent.neg_control_unrestricted_rank_fails_rank_k_bound` (`theorem`, L2167)

```lean
theorem DPTheory.PrivatePolarDescent.neg_control_unrestricted_rank_fails_rank_k_bound :
∀ {d k : ℕ},
  k < d →
    (∀ (A Y : DPTheory.PrivatePolarDescent.Mat d d),
        Matrix.rank A ≤ k →
          DPTheory.PrivatePolarDescent.excess A (DPTheory.PrivatePolarDescent.polar Y) ≤
            2 * ↑k * DPTheory.HG08.schattenInfNorm (Y - A)) ∧
      ¬∀ (A Y : DPTheory.PrivatePolarDescent.Mat d d),
          DPTheory.PrivatePolarDescent.excess A (DPTheory.PrivatePolarDescent.polar Y) ≤
            2 * ↑k * DPTheory.HG08.schattenInfNorm (Y - A)
```

## 5. Index of Remaining Public Declarations (1)

| Line | Kind | Declaration |
|---:|---|---|
| L1409 | `def` | `DPTheory.PrivatePolarDescent.zeroRec` |
