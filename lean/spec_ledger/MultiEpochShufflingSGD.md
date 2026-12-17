# Kernel SpecAudit Ledger: `MultiEpochShufflingSGD.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/MultiEpochShufflingSGD.lean` |
| Module | `DPTheory.Papers.MultiEpochShufflingSGD` |
| SHA-256 | `3de2718f0fb9bc3eb9b9e147ff387e133b14a3ca248a621b66eb63417badb953` |
| Line Count | 2,381 |
| Total Local Kernel Declarations | 318 |
| User-Visible Declarations | 142 (142 public, 0 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 0 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 40 / 40 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 2 |
| Negative-Control / Anti-Gaming Theorems | 3 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (42)

### `DPTheory.MultiEpoch.W` (`def`, L75)

```lean
def DPTheory.MultiEpoch.W :
ℝ → ℝ → ℝ
:=
fun u z => Real.exp (u * z - u ^ 2 / 2)
```

### `DPTheory.MultiEpoch.target` (`def`, L93)

```lean
def DPTheory.MultiEpoch.target :
ℝ → ℕ → ℝ → ℝ
:=
fun w n z => Real.exp (w * z + w ^ 2 / 2) / ↑n
```

### `DPTheory.MultiEpoch.J` (`def`, L96)

```lean
def DPTheory.MultiEpoch.J :
ℝ → ℕ → ℝ → ℝ
:=
fun w n a =>
  ∫ (z : ℝ), DPTheory.MultiEpoch.target w n z ^ (a - 1) ∂ProbabilityTheory.gaussianReal 0 1
```

### `DPTheory.MultiEpoch.base` (`def`, L127)

```lean
def DPTheory.MultiEpoch.base :
(n : ℕ) → MeasureTheory.Measure (Fin n → ℝ)
:=
fun n => MeasureTheory.Measure.pi fun x => ProbabilityTheory.gaussianReal 0 1
```

### `DPTheory.MultiEpoch.likelihood` (`def`, L131)

```lean
def DPTheory.MultiEpoch.likelihood :
{n : ℕ} → ℝ → (Fin n → ℝ) → ℝ
:=
fun {n} w z => (∑ i, DPTheory.MultiEpoch.W w (z i)) / ↑n
```

### `DPTheory.MultiEpoch.reference` (`def`, L195)

```lean
def DPTheory.MultiEpoch.reference :
(n E : ℕ) → MeasureTheory.Measure (Fin E → Fin n → ℝ)
:=
fun n E => MeasureTheory.Measure.pi fun x => DPTheory.MultiEpoch.base n
```

### `DPTheory.MultiEpoch.ratio` (`def`, L202)

```lean
def DPTheory.MultiEpoch.ratio :
{n E : ℕ} → ℝ → (Fin E → Fin n → ℝ) → ℝ
:=
fun {n E} w z => ∏ e, DPTheory.MultiEpoch.likelihood w (z e)
```

### `DPTheory.MultiEpoch.shifted` (`def`, L211)

```lean
def DPTheory.MultiEpoch.shifted :
(n E : ℕ) → ℝ → MeasureTheory.Measure (Fin E → Fin n → ℝ)
:=
fun n E w =>
  (DPTheory.MultiEpoch.reference n E).withDensity fun z =>
    ENNReal.ofReal (DPTheory.MultiEpoch.ratio w z)
```

### `DPTheory.MultiEpoch.cost` (`def`, L223)

```lean
def DPTheory.MultiEpoch.cost :
ℝ → ℕ → ℕ → ℝ
:=
fun w n E => ↑E * Real.log (1 + (Real.exp (w ^ 2) - 1) / ↑n)
```

### `DPTheory.MultiEpoch.inverseCost` (`def`, L270)

```lean
def DPTheory.MultiEpoch.inverseCost :
ℝ → ℕ → ℕ → ℝ
:=
fun w n E => ↑E * (w ^ 2 / 2 + w ^ 2 / (2 * ↑n))
```

### `DPTheory.MultiEpoch.envelope` (`def`, L272)

```lean
def DPTheory.MultiEpoch.envelope :
{n : ℕ} → ℝ → (Fin n → ℝ) → ℝ
:=
fun {n} w z => ∏ i, Real.exp (-w / ↑n * z i + w ^ 2 / (2 * ↑n))
```

### `DPTheory.MultiEpoch.singleTarget` (`def`, L354)

```lean
def DPTheory.MultiEpoch.singleTarget :
(n E : ℕ) → ℝ → (Fin n → Bool) → MeasureTheory.Measure (Fin E → Fin n → ℝ)
:=
fun n E w x =>
  if ∃ i, ↑i = 0 ∧ x i = true then DPTheory.MultiEpoch.shifted n E w
  else DPTheory.MultiEpoch.reference n E
```

### `DPTheory.MultiEpoch.budget` (`def`, L359)

```lean
def DPTheory.MultiEpoch.budget :
ℝ → ℕ → ℕ → ℝ
:=
fun w n E => max (DPTheory.MultiEpoch.cost w n E) (DPTheory.MultiEpoch.inverseCost w n E)
```

### `DPTheory.MultiEpoch.Policy` (`structure`, L461)

```lean
structure DPTheory.MultiEpoch.Policy : Type → ℝ → Type where
  .query : {X : Type} → {u : ℝ} → DPTheory.MultiEpoch.Policy X u → (j : ℕ) → (Fin j → ℝ) → X → ℝ
  .measurable : ∀ {X : Type} {u : ℝ} (self : DPTheory.MultiEpoch.Policy X u) (j : ℕ) (x : X),
  Measurable fun h => self.query j h x
  .clipped : ∀ {X : Type} {u : ℝ} (self : DPTheory.MultiEpoch.Policy X u) (j : ℕ) (h : Fin j → ℝ) (x : X),
  |self.query j h x| ≤ u
```

### `DPTheory.MultiEpoch.Schedule` (`abbrev`, L467)

```lean
abbrev DPTheory.MultiEpoch.Schedule :
ℕ → ℕ → ℕ → Type
:=
fun n b E => Fin E → Equiv.Perm (Fin (n * b))
```

### `DPTheory.MultiEpoch.batchMean` (`def`, L469)

```lean
def DPTheory.MultiEpoch.batchMean :
{n E : ℕ} →
  {X : Type} →
    {b : ℕ} →
      {u : ℝ} →
        DPTheory.MultiEpoch.Policy X u →
          DPTheory.MultiEpoch.Schedule n b E → (j : ℕ) → (Fin (n * b) → X) → (Fin j → ℝ) → ℝ
:=
fun {n E} {X} {b} {u} g perm j x h =>
  if hj : j < E * n then
    have a := finProdFinEquiv.symm ⟨j, hj⟩;
    ∑ k, g.query j h (x ((perm a.1) (finProdFinEquiv (a.2, k))))
  else 0
```

### `DPTheory.MultiEpoch.step` (`def`, L476)

```lean
def DPTheory.MultiEpoch.step :
{n E : ℕ} →
  {X : Type} →
    {b : ℕ} →
      {u : ℝ} →
        DPTheory.MultiEpoch.Policy X u →
          DPTheory.MultiEpoch.Schedule n b E →
            (j : ℕ) → (Fin (n * b) → X) → ProbabilityTheory.Kernel (Fin j → ℝ) ℝ
:=
fun {n E} {X} {b} {u} g perm j x =>
  { toFun := fun h => ProbabilityTheory.gaussianReal (DPTheory.MultiEpoch.batchMean g perm j x h) 1,
    measurable' := ⋯ }
```

### `DPTheory.MultiEpoch.transcript` (`def`, L490)

```lean
def DPTheory.MultiEpoch.transcript :
{X : Type} →
  {u : ℝ} →
    DPTheory.MultiEpoch.Policy X u →
      (n b E : ℕ) → (Fin (n * b) → X) → MeasureTheory.Measure (Fin (E * n) → ℝ)
:=
fun {X} {u} g n b E x =>
  (↑(Fintype.card (DPTheory.MultiEpoch.Schedule n b E)))⁻¹ •
    ∑ perm, DPTheory.adaptivePi (DPTheory.MultiEpoch.step g perm) (E * n) x
```

### `DPTheory.MultiEpoch.charge` (`def`, L501)

```lean
def DPTheory.MultiEpoch.charge :
{n E b : ℕ} → DPTheory.MultiEpoch.Schedule n b E → Fin (n * b) → ℝ → ℕ → ℝ
:=
fun {n E b} perm i v j =>
  if hj : j < E * n then
    have a := finProdFinEquiv.symm ⟨j, hj⟩;
    if a.2 = (finProdFinEquiv.symm ((Equiv.symm (perm a.1)) i)).1 then v else 0
  else 0
```

### `DPTheory.MultiEpoch.payoff` (`def`, L606)

```lean
def DPTheory.MultiEpoch.payoff :
{n : ℕ} → (ℝ → ℝ) → ℝ → ℝ → ℝ → (Fin n → ℝ) → ℝ
:=
fun {n} f q L c z =>
  if ∀ (i : Fin n), c < f (z i) then max 0 (1 - Real.exp (∑ i, (q * L - f (z i)))) else 0
```

### `DPTheory.MultiEpoch.jump` (`def`, L609)

```lean
def DPTheory.MultiEpoch.jump :
ℕ → (ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ
:=
fun k f q L c => ∫ (z : Fin k → ℝ), DPTheory.MultiEpoch.payoff f q L c z ∂DPTheory.MultiEpoch.base k
```

### `DPTheory.MultiEpoch.test` (`def`, L686)

```lean
def DPTheory.MultiEpoch.test :
{n : ℕ} → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ
:=
fun {n} v d z => Real.exp (∑ i, (v i * z i + d i))
```

### `DPTheory.MultiEpoch.ell` (`def`, L803)

```lean
def DPTheory.MultiEpoch.ell :
ℕ → ℝ
:=
fun n => Real.log ↑n
```

### `DPTheory.MultiEpoch.JumpLaw` (`def`, L808)

```lean
def DPTheory.MultiEpoch.JumpLaw :
ℕ → (ℝ → ℝ → ℝ) → ℝ → ℝ → Prop
:=
fun k f q rate =>
  ∀ (c : ℕ → ℝ),
    (∀ᶠ (n : ℕ) in Filter.atTop, 0 ≤ c n) →
      Filter.Tendsto (fun n => c n / DPTheory.MultiEpoch.ell n) Filter.atTop (nhds 0) →
        Filter.Tendsto
            (fun n =>
              -Real.log
                    (DPTheory.MultiEpoch.jump k (f (DPTheory.MultiEpoch.ell n)) q
                      (DPTheory.MultiEpoch.ell n) (c n)) /
                DPTheory.MultiEpoch.ell n ^ 2)
            Filter.atTop (nhds rate) ∧
          Filter.Tendsto
            (fun n =>
              DPTheory.MultiEpoch.jump k (f (DPTheory.MultiEpoch.ell n)) q
                  (DPTheory.MultiEpoch.ell n) (c n) /
                DPTheory.MultiEpoch.jump k (f (DPTheory.MultiEpoch.ell n)) q
                  (DPTheory.MultiEpoch.ell n) 0)
            Filter.atTop (nhds 1)
```

### `DPTheory.MultiEpoch.logTarget` (`def`, L908)

```lean
def DPTheory.MultiEpoch.logTarget :
ℝ → ℝ → ℝ → ℝ
:=
fun w L z => w * z + w ^ 2 / 2 - L
```

### `DPTheory.MultiEpoch.logForward` (`def`, L910)

```lean
def DPTheory.MultiEpoch.logForward :
ℝ → ℝ → ℝ → ℝ
:=
fun u L z => 2 * u * z + 2 * u ^ 2 - Real.log (Real.exp L - 1 + Real.exp (u * z + 3 * u ^ 2 / 2))
```

### `DPTheory.MultiEpoch.forwardMoment` (`def`, L1064)

```lean
def DPTheory.MultiEpoch.forwardMoment :
ℝ → ℝ → ℝ → ℝ
:=
fun u c L =>
  ∫ (z : ℝ),
    Real.exp
      ((c * L - 1) * DPTheory.MultiEpoch.logForward u L z) ∂ProbabilityTheory.gaussianReal 0 1
```

### `DPTheory.MultiEpoch.forwardRate` (`def`, L1141)

```lean
def DPTheory.MultiEpoch.forwardRate :
ℝ → ℝ → ℝ
:=
fun u c =>
  if 2 * u ^ 2 * c ≤ 1 then 2 * u ^ 2 * c ^ 2 - c
  else if u ^ 2 * c ≤ 1 then c - 1 / (2 * u ^ 2) else u ^ 2 * c ^ 2 / 2
```

### `DPTheory.MultiEpoch.Dual` (`def`, L1186)

```lean
def DPTheory.MultiEpoch.Dual :
{Ω : Type} →
  [inst : MeasurableSpace Ω] →
    ℝ → ℝ → ENNReal → MeasureTheory.Measure Ω → MeasureTheory.Measure Ω → Prop
:=
fun {Ω} [MeasurableSpace Ω] p q M P Q =>
  ∀ (f : Ω → ENNReal), Measurable f → ∫⁻ (x : Ω), f x ∂P ≤ M ^ p⁻¹ * (∫⁻ (x : Ω), f x ^ q ∂Q) ^ q⁻¹
```

### `DPTheory.MultiEpoch.slotMixture` (`def`, L1445)

```lean
def DPTheory.MultiEpoch.slotMixture :
(n : ℕ) → ℝ → MeasureTheory.Measure (Fin n → ℝ)
:=
fun n w =>
  (↑n)⁻¹ •
    ∑ i, MeasureTheory.Measure.pi fun j => ProbabilityTheory.gaussianReal (if j = i then w else 0) 1
```

### `DPTheory.MultiEpoch.critLo` (`def`, L1564)

```lean
def DPTheory.MultiEpoch.critLo :
ℝ → ℝ → ℝ
:=
fun u R => Real.log (√(2 * Real.pi))⁻¹ - (R / u + 1) ^ 2 / 2 - 1 / (2 * u ^ 2)
```

### `DPTheory.MultiEpoch.critHi` (`def`, L1565)

```lean
def DPTheory.MultiEpoch.critHi :
ℝ → ℝ → ℝ
:=
fun u R => (R / u) ^ 2 / 2 + 1 / u ^ 2 + R / u ^ 2 * (u ^ 2 / 2 + Real.log 4 + Real.log R - R)
```

### `DPTheory.MultiEpoch.normalVector` (`def`, L1720)

```lean
def DPTheory.MultiEpoch.normalVector :
{d : ℕ} → (Fin d → ℝ) → MeasureTheory.Measure (Fin d → ℝ)
:=
fun {d} v => MeasureTheory.Measure.map (fun z => z + v) (DPTheory.MultiEpoch.base d)
```

### `DPTheory.MultiEpoch.VectorPolicy` (`structure`, L1769)

```lean
structure DPTheory.MultiEpoch.VectorPolicy : Type → ℕ → ℝ → Type where
  .query : {X : Type} →
  {d : ℕ} →
    {u : ℝ} → DPTheory.MultiEpoch.VectorPolicy X d u → (j : ℕ) → (Fin j → Fin d → ℝ) → X → Fin d → ℝ
  .measurable : ∀ {X : Type} {d : ℕ} {u : ℝ} (self : DPTheory.MultiEpoch.VectorPolicy X d u) (j : ℕ) (x : X),
  Measurable fun h => self.query j h x
  .clipped : ∀ {X : Type} {d : ℕ} {u : ℝ} (self : DPTheory.MultiEpoch.VectorPolicy X d u) (j : ℕ)
  (h : Fin j → Fin d → ℝ) (x : X), ∑ i, self.query j h x i ^ 2 ≤ u ^ 2
```

### `DPTheory.MultiEpoch.vectorMean` (`def`, L1774)

```lean
def DPTheory.MultiEpoch.vectorMean :
{n E : ℕ} →
  {X : Type} →
    {b : ℕ} →
      {u : ℝ} →
        {d : ℕ} →
          DPTheory.MultiEpoch.VectorPolicy X d u →
            DPTheory.MultiEpoch.Schedule n b E →
              (j : ℕ) → (Fin (n * b) → X) → (Fin j → Fin d → ℝ) → Fin d → ℝ
:=
fun {n E} {X} {b} {u} {d} g perm j x h =>
  if hj : j < E * n then
    have a := finProdFinEquiv.symm ⟨j, hj⟩;
    ∑ k, g.query j h (x ((perm a.1) (finProdFinEquiv (a.2, k))))
  else 0
```

### `DPTheory.MultiEpoch.vectorStep` (`def`, L1781)

```lean
def DPTheory.MultiEpoch.vectorStep :
{n E : ℕ} →
  {X : Type} →
    {b : ℕ} →
      {u : ℝ} →
        {d : ℕ} →
          DPTheory.MultiEpoch.VectorPolicy X d u →
            DPTheory.MultiEpoch.Schedule n b E →
              (j : ℕ) → (Fin (n * b) → X) → ProbabilityTheory.Kernel (Fin j → Fin d → ℝ) (Fin d → ℝ)
:=
fun {n E} {X} {b} {u} {d} g perm j x =>
  {
    toFun := fun h =>
      DPTheory.MultiEpoch.normalVector (DPTheory.MultiEpoch.vectorMean g perm j x h),
    measurable' := ⋯ }
```

### `DPTheory.MultiEpoch.vectorTranscript` (`def`, L1808)

```lean
def DPTheory.MultiEpoch.vectorTranscript :
{X : Type} →
  {u : ℝ} →
    {d : ℕ} →
      DPTheory.MultiEpoch.VectorPolicy X d u →
        (n b E : ℕ) → (Fin (n * b) → X) → MeasureTheory.Measure (Fin (E * n) → Fin d → ℝ)
:=
fun {X} {u} {d} g n b E x =>
  (↑(Fintype.card (DPTheory.MultiEpoch.Schedule n b E)))⁻¹ •
    ∑ perm, DPTheory.adaptivePi (DPTheory.MultiEpoch.vectorStep g perm) (E * n) x
```

### `DPTheory.MultiEpoch.randomized` (`def`, L1936)

```lean
def DPTheory.MultiEpoch.randomized :
{X : Type} →
  {u : ℝ} →
    {d : ℕ} →
      {ι : Type} →
        [Fintype ι] →
          (ι → DPTheory.MultiEpoch.VectorPolicy X d u) →
            (n b E : ℕ) → (Fin (n * b) → X) → MeasureTheory.Measure (Fin (E * n) → Fin d → ℝ)
:=
fun {X} {u} {d} {ι} [Fintype ι] g n b E x =>
  (↑(Fintype.card ι))⁻¹ • ∑ i, DPTheory.MultiEpoch.vectorTranscript (g i) n b E x
```

### `DPTheory.MultiEpoch.boxFailure` (`def`, L1988)

```lean
def DPTheory.MultiEpoch.boxFailure :
(n : ℕ) → Set (Fin n → ℝ)
:=
fun n => {z | ∃ i, 8 * DPTheory.MultiEpoch.ell n - 1 < |z i|}
```

### `DPTheory.MultiEpoch.thresholdDelta` (`def`, L1990)

```lean
def DPTheory.MultiEpoch.thresholdDelta :
ℕ → ℝ
:=
fun n => 2 * ↑n * Real.exp (-(8 * DPTheory.MultiEpoch.ell n - 2) ^ 2 / 2)
```

### `DPTheory.MultiEpoch.signPolicy` (`def`, L2225)

```lean
def DPTheory.MultiEpoch.signPolicy :
DPTheory.MultiEpoch.Policy Bool 1
:=
{
  query := fun j h x =>
    if ∑ i, h i ≤ 0 then if x = true then 1 else -1 else if x = true then -1 else 1,
  measurable := DPTheory.MultiEpoch.signPolicy._proof_3, clipped := ⋯ }
```

### `DPTheory.MultiEpoch.raw` (`def`, L2248)

```lean
def DPTheory.MultiEpoch.raw :
(Fin 1 → Bool) → ℝ
:=
fun x => if x 0 = true then 1 else -1
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (95)

### `DPTheory.MultiEpoch.normal_exp` (`theorem`, L77)

```lean
theorem DPTheory.MultiEpoch.normal_exp :
∀ (t c : ℝ),
  ∫ (z : ℝ), Real.exp (t * z + c) ∂ProbabilityTheory.gaussianReal 0 1 = Real.exp (t ^ 2 / 2 + c)
```

### `DPTheory.MultiEpoch.fourthMoment` (`theorem`, L84)

```lean
theorem DPTheory.MultiEpoch.fourthMoment :
∀ (u : ℝ) (n : ℕ),
  ∫ (z : ℝ), (DPTheory.MultiEpoch.W u z / ↑n) ^ 4 ∂ProbabilityTheory.gaussianReal 0 1 =
    Real.exp (6 * u ^ 2) / ↑n ^ 4
```

### `DPTheory.MultiEpoch.J_exact` (`theorem`, L99)

```lean
theorem DPTheory.MultiEpoch.J_exact :
∀ (w a : ℝ) {n : ℕ},
  0 < n → DPTheory.MultiEpoch.J w n a = Real.exp ((a - 1) * (a * w ^ 2 / 2 - Real.log ↑n))
```

### `DPTheory.MultiEpoch.J_rate` (`theorem`, L113)

```lean
theorem DPTheory.MultiEpoch.J_rate :
∀ (w c : ℝ),
  Filter.Tendsto (fun n => Real.log (DPTheory.MultiEpoch.J w n (c * Real.log ↑n)) / Real.log ↑n ^ 2)
    Filter.atTop (nhds (w ^ 2 * c ^ 2 / 2 - c))
```

### `DPTheory.MultiEpoch.base_prob` (`theorem`, L129)

```lean
theorem DPTheory.MultiEpoch.base_prob :
∀ (n : ℕ), MeasureTheory.IsProbabilityMeasure (DPTheory.MultiEpoch.base n)
```

### `DPTheory.MultiEpoch.likelihood_pos` (`theorem`, L133)

```lean
theorem DPTheory.MultiEpoch.likelihood_pos :
∀ {n : ℕ} (w : ℝ), 0 < n → ∀ (z : Fin n → ℝ), 0 < DPTheory.MultiEpoch.likelihood w z
```

### `DPTheory.MultiEpoch.tiltIntegral` (`theorem`, L138)

```lean
theorem DPTheory.MultiEpoch.tiltIntegral :
∀ {n : ℕ} (v : Fin n → ℝ),
  ∫ (z : Fin n → ℝ), ∏ i, DPTheory.MultiEpoch.W (v i) (z i) ∂DPTheory.MultiEpoch.base n = 1
```

### `DPTheory.MultiEpoch.slotIntegral` (`theorem`, L144)

```lean
theorem DPTheory.MultiEpoch.slotIntegral :
∀ {n : ℕ} (w : ℝ) (i : Fin n),
  ∫ (z : Fin n → ℝ), DPTheory.MultiEpoch.W w (z i) ∂DPTheory.MultiEpoch.base n = 1
```

### `DPTheory.MultiEpoch.slotPair` (`theorem`, L151)

```lean
theorem DPTheory.MultiEpoch.slotPair :
∀ {n : ℕ} (w : ℝ) (i j : Fin n),
  ∫ (z : Fin n → ℝ),
      DPTheory.MultiEpoch.W w (z i) * DPTheory.MultiEpoch.W w (z j) ∂DPTheory.MultiEpoch.base n =
    if i = j then Real.exp (w ^ 2) else 1
```

### `DPTheory.MultiEpoch.intOfNe` (`theorem`, L172)

```lean
theorem DPTheory.MultiEpoch.intOfNe :
∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} {f : Ω → ℝ},
  ∫ (x : Ω), f x ∂μ ≠ 0 → MeasureTheory.Integrable f μ
```

### `DPTheory.MultiEpoch.likelihood_mean` (`theorem`, L177)

```lean
theorem DPTheory.MultiEpoch.likelihood_mean :
∀ {n : ℕ} (w : ℝ),
  0 < n → ∫ (z : Fin n → ℝ), DPTheory.MultiEpoch.likelihood w z ∂DPTheory.MultiEpoch.base n = 1
```

### `DPTheory.MultiEpoch.likelihood_second` (`theorem`, L183)

```lean
theorem DPTheory.MultiEpoch.likelihood_second :
∀ {n : ℕ} (w : ℝ),
  0 < n →
    ∫ (z : Fin n → ℝ), DPTheory.MultiEpoch.likelihood w z ^ 2 ∂DPTheory.MultiEpoch.base n =
      1 + (Real.exp (w ^ 2) - 1) / ↑n
```

### `DPTheory.MultiEpoch.reference_prob` (`theorem`, L198)

```lean
theorem DPTheory.MultiEpoch.reference_prob :
∀ (n E : ℕ), MeasureTheory.IsProbabilityMeasure (DPTheory.MultiEpoch.reference n E)
```

### `DPTheory.MultiEpoch.ratio_pos` (`theorem`, L204)

```lean
theorem DPTheory.MultiEpoch.ratio_pos :
∀ {n E : ℕ} (w : ℝ), 0 < n → ∀ (z : Fin E → Fin n → ℝ), 0 < DPTheory.MultiEpoch.ratio w z
```

### `DPTheory.MultiEpoch.ratio_meas` (`theorem`, L207)

```lean
theorem DPTheory.MultiEpoch.ratio_meas :
∀ {n E : ℕ} (w : ℝ), Measurable fun z => ENNReal.ofReal (DPTheory.MultiEpoch.ratio w z)
```

### `DPTheory.MultiEpoch.shifted_prob` (`theorem`, L214)

```lean
theorem DPTheory.MultiEpoch.shifted_prob :
∀ {n : ℕ} (w : ℝ),
  0 < n → ∀ (E : ℕ), MeasureTheory.IsProbabilityMeasure (DPTheory.MultiEpoch.shifted n E w)
```

### `DPTheory.MultiEpoch.cost_nonneg` (`theorem`, L225)

```lean
theorem DPTheory.MultiEpoch.cost_nonneg :
∀ (w : ℝ) (n E : ℕ), 0 ≤ DPTheory.MultiEpoch.cost w n E
```

### `DPTheory.MultiEpoch.exact_shuffled_R2` (`theorem`, L230)

```lean
theorem DPTheory.MultiEpoch.exact_shuffled_R2 :
∀ {n : ℕ} (w : ℝ),
  0 < n →
    ∀ (E : ℕ),
      DPTheory.renyiDiv 2 (DPTheory.MultiEpoch.shifted n E w) (DPTheory.MultiEpoch.reference n E) =
        ENNReal.ofReal (DPTheory.MultiEpoch.cost w n E)
```

### `DPTheory.MultiEpoch.uniform_R2` (`theorem`, L251)

```lean
theorem DPTheory.MultiEpoch.uniform_R2 :
∀ (w : ℝ),
  w ≠ 0 →
    ∀ (epochs : ℕ → ℕ),
      (∀ (k : ℕ), 0 < epochs k) →
        Filter.Tendsto
          (fun k =>
            (DPTheory.renyiDiv 2 (DPTheory.MultiEpoch.shifted k (epochs k) w)
                  (DPTheory.MultiEpoch.reference k (epochs k))).toReal /
              (↑(epochs k) * ((Real.exp (w ^ 2) - 1) / ↑k)))
          Filter.atTop (nhds 1)
```

### `DPTheory.MultiEpoch.envelope_mean` (`theorem`, L274)

```lean
theorem DPTheory.MultiEpoch.envelope_mean :
∀ {n : ℕ} (w : ℝ),
  0 < n →
    ∫ (z : Fin n → ℝ), DPTheory.MultiEpoch.envelope w z ∂DPTheory.MultiEpoch.base n =
      Real.exp (w ^ 2 / 2 + w ^ 2 / (2 * ↑n))
```

### `DPTheory.MultiEpoch.inverse_bound` (`theorem`, L283)

```lean
theorem DPTheory.MultiEpoch.inverse_bound :
∀ {n : ℕ} (w : ℝ),
  0 < n →
    ∀ (z : Fin n → ℝ), (DPTheory.MultiEpoch.likelihood w z)⁻¹ ≤ DPTheory.MultiEpoch.envelope w z
```

### `DPTheory.MultiEpoch.reverse_R2` (`theorem`, L311)

```lean
theorem DPTheory.MultiEpoch.reverse_R2 :
∀ {n : ℕ} (w : ℝ),
  0 < n →
    ∀ (E : ℕ),
      DPTheory.renyiDiv 2 (DPTheory.MultiEpoch.reference n E) (DPTheory.MultiEpoch.shifted n E w) ≤
        ENNReal.ofReal (DPTheory.MultiEpoch.inverseCost w n E)
```

### `DPTheory.MultiEpoch.singleTarget_RDP` (`theorem`, L361)

```lean
theorem DPTheory.MultiEpoch.singleTarget_RDP :
∀ {n : ℕ} (w : ℝ),
  0 < n →
    ∀ (E : ℕ),
      DPTheory.ProbRDP (DPTheory.MultiEpoch.singleTarget n E w) DPTheory.HammingAdj 2
        (DPTheory.MultiEpoch.budget w n E)
```

### `DPTheory.MultiEpoch.amplification` (`theorem`, L376)

```lean
theorem DPTheory.MultiEpoch.amplification :
∀ {n E : ℕ} {w : ℝ}, w ≠ 0 → 1 < n → 0 < E → DPTheory.MultiEpoch.budget w n E < ↑E * w ^ 2
```

### `DPTheory.MultiEpoch.tails` (`theorem`, L392)

```lean
theorem DPTheory.MultiEpoch.tails :
∀ (μ : ℝ) {t : ℝ},
  0 ≤ t → (ProbabilityTheory.gaussianReal μ 1).real {x | t < |x - μ|} ≤ 2 * Real.exp (-t ^ 2 / 2)
```

### `DPTheory.MultiEpoch.overflow` (`theorem`, L409)

```lean
theorem DPTheory.MultiEpoch.overflow :
∀ {d : ℕ} (μ : Fin d → ℝ) {B M : ℝ},
  M ≤ B →
    (∀ (i : Fin d), |μ i| ≤ M) →
      (MeasureTheory.Measure.pi fun i => ProbabilityTheory.gaussianReal (μ i) 1).real
          {x | ∃ i, B < |x i|} ≤
        2 * ↑d * Real.exp (-(B - M) ^ 2 / 2)
```

### `DPTheory.MultiEpoch.gaussian_event` (`theorem`, L429)

```lean
theorem DPTheory.MultiEpoch.gaussian_event :
∀ {μ ν t D : ℝ},
  0 ≤ t →
    |μ - ν| ≤ D →
      DPTheory.EpsDeltaClose (ProbabilityTheory.gaussianReal μ 1)
        (ProbabilityTheory.gaussianReal ν 1) (D * t + D ^ 2 / 2) (2 * Real.exp (-t ^ 2 / 2))
```

### `DPTheory.MultiEpoch.step_markov` (`theorem`, L486)

```lean
theorem DPTheory.MultiEpoch.step_markov :
∀ {n E : ℕ} {X : Type} {b : ℕ} {u : ℝ} (g : DPTheory.MultiEpoch.Policy X u)
  (perm : DPTheory.MultiEpoch.Schedule n b E) (j : ℕ) (x : Fin (n * b) → X),
  ProbabilityTheory.IsMarkovKernel (DPTheory.MultiEpoch.step g perm j x)
```

### `DPTheory.MultiEpoch.transcript_prob` (`theorem`, L495)

```lean
theorem DPTheory.MultiEpoch.transcript_prob :
∀ {X : Type} {u : ℝ} (g : DPTheory.MultiEpoch.Policy X u) (n b E : ℕ) (x : Fin (n * b) → X),
  MeasureTheory.IsProbabilityMeasure (DPTheory.MultiEpoch.transcript g n b E x)
```

### `DPTheory.MultiEpoch.total_charge` (`theorem`, L508)

```lean
theorem DPTheory.MultiEpoch.total_charge :
∀ {n E b : ℕ} (perm : DPTheory.MultiEpoch.Schedule n b E) (i : Fin (n * b)) (v : ℝ),
  ∑ j, DPTheory.MultiEpoch.charge perm i v ↑j = ↑E * v
```

### `DPTheory.MultiEpoch.batch_compare` (`theorem`, L514)

```lean
theorem DPTheory.MultiEpoch.batch_compare :
∀ {n E : ℕ} {X : Type} {b : ℕ} {u : ℝ} (g : DPTheory.MultiEpoch.Policy X u)
  (perm : DPTheory.MultiEpoch.Schedule n b E) {x y : Fin (n * b) → X} (i : Fin (n * b)),
  (∀ (l : Fin (n * b)), l ≠ i → x l = y l) →
    ∀ (j : ℕ) (h : Fin j → ℝ) (R : MeasureTheory.Measure ℝ → MeasureTheory.Measure ℝ → ℝ → ℝ → Prop)
      (v w : ℝ),
      (∀ (μ : ℝ), R (ProbabilityTheory.gaussianReal μ 1) (ProbabilityTheory.gaussianReal μ 1) 0 0) →
        (∀ (μ ν : ℝ),
            |μ - ν| ≤ 2 * u →
              R (ProbabilityTheory.gaussianReal μ 1) (ProbabilityTheory.gaussianReal ν 1) v w) →
          R ((DPTheory.MultiEpoch.step g perm j x) h) ((DPTheory.MultiEpoch.step g perm j y) h)
            (DPTheory.MultiEpoch.charge perm i v j) (DPTheory.MultiEpoch.charge perm i w j)
```

### `DPTheory.MultiEpoch.batch_private` (`theorem`, L550)

```lean
theorem DPTheory.MultiEpoch.batch_private :
∀ {n E : ℕ} {X : Type} {b : ℕ} {u : ℝ} (g : DPTheory.MultiEpoch.Policy X u)
  (perm : DPTheory.MultiEpoch.Schedule n b E) {x y : Fin (n * b) → X} (i : Fin (n * b)),
  (∀ (l : Fin (n * b)), l ≠ i → x l = y l) →
    ∀ {t : ℝ},
      0 ≤ t →
        ∀ (j : ℕ) (h : Fin j → ℝ),
          DPTheory.EpsDeltaClose ((DPTheory.MultiEpoch.step g perm j x) h)
            ((DPTheory.MultiEpoch.step g perm j y) h)
            (DPTheory.MultiEpoch.charge perm i (2 * u * t + (2 * u) ^ 2 / 2) j)
            (DPTheory.MultiEpoch.charge perm i (2 * Real.exp (-t ^ 2 / 2)) j)
```

### `DPTheory.MultiEpoch.adaptive_approxDP` (`theorem`, L558)

```lean
theorem DPTheory.MultiEpoch.adaptive_approxDP :
∀ {X : Type} {u : ℝ} [inst : DecidableEq X] (g : DPTheory.MultiEpoch.Policy X u),
  0 ≤ u →
    ∀ (n b E : ℕ) {t : ℝ},
      0 ≤ t →
        DPTheory.ProbApproxDP (DPTheory.MultiEpoch.transcript g n b E) DPTheory.HammingAdj
          (↑E * (2 * u * t + (2 * u) ^ 2 / 2)) (↑E * (2 * Real.exp (-t ^ 2 / 2)))
```

### `DPTheory.MultiEpoch.payoff_range` (`theorem`, L612)

```lean
theorem DPTheory.MultiEpoch.payoff_range :
∀ {n : ℕ} (f : ℝ → ℝ) (q L c : ℝ) (z : Fin n → ℝ),
  DPTheory.MultiEpoch.payoff f q L c z ∈ Set.Icc 0 1
```

### `DPTheory.MultiEpoch.payoff_int` (`theorem`, L619)

```lean
theorem DPTheory.MultiEpoch.payoff_int :
∀ {f : ℝ → ℝ},
  Measurable f →
    ∀ (q L c : ℝ) (k : ℕ),
      MeasureTheory.Integrable (DPTheory.MultiEpoch.payoff f q L c) (DPTheory.MultiEpoch.base k)
```

### `DPTheory.MultiEpoch.interval_lower` (`theorem`, L633)

```lean
theorem DPTheory.MultiEpoch.interval_lower :
∀ {x : ℝ},
  0 ≤ x →
    Real.exp (Real.log (√(2 * Real.pi))⁻¹ - (x + 1) ^ 2 / 2) ≤
      (ProbabilityTheory.gaussianReal 0 1).real (Set.Icc x (x + 1))
```

### `DPTheory.MultiEpoch.jump_lower` (`theorem`, L650)

```lean
theorem DPTheory.MultiEpoch.jump_lower :
∀ {k : ℕ},
  0 < k →
    ∀ {f : ℝ → ℝ},
      Measurable f →
        ∀ {q L c x : ℝ},
          0 ≤ x →
            c ≤ q * L →
              (∀ (y : ℝ), x ≤ y → q * L + 1 ≤ f y) →
                Real.exp
                    (Real.log (1 - Real.exp (-1)) +
                      ↑k * (Real.log (√(2 * Real.pi))⁻¹ - (x + 1) ^ 2 / 2)) ≤
                  DPTheory.MultiEpoch.jump k f q L c
```

### `DPTheory.MultiEpoch.test_mean` (`theorem`, L689)

```lean
theorem DPTheory.MultiEpoch.test_mean :
∀ {n : ℕ} (v d : Fin n → ℝ),
  ∫ (z : Fin n → ℝ), DPTheory.MultiEpoch.test v d z ∂DPTheory.MultiEpoch.base n =
    Real.exp (∑ i, (v i ^ 2 / 2 + d i))
```

### `DPTheory.MultiEpoch.test_int` (`theorem`, L695)

```lean
theorem DPTheory.MultiEpoch.test_int :
∀ {n : ℕ} (v d : Fin n → ℝ),
  MeasureTheory.Integrable (DPTheory.MultiEpoch.test v d) (DPTheory.MultiEpoch.base n)
```

### `DPTheory.MultiEpoch.jump_upper` (`theorem`, L698)

```lean
theorem DPTheory.MultiEpoch.jump_upper :
∀ {f : ℝ → ℝ} {a s q L C : ℝ},
  0 < a →
    0 < s →
      0 ≤ L →
        (∀ (y : ℝ), f y ≤ q * L + a * (y - s * L) + C) →
          ∀ (k : ℕ) (c : ℝ),
            DPTheory.MultiEpoch.jump k f q L c ≤ Real.exp (↑k * (-(s * L) ^ 2 / 2 + s * L / a * C))
```

### `DPTheory.MultiEpoch.cutoff_loss` (`theorem`, L730)

```lean
theorem DPTheory.MultiEpoch.cutoff_loss :
∀ {f : ℝ → ℝ},
  Measurable f →
    ∀ {a s q L C c : ℝ},
      0 < a →
        0 < q →
          q ≤ a * s →
            0 ≤ L →
              0 ≤ C →
                0 ≤ c →
                  c ≤ q * L / 2 →
                    (∀ (y : ℝ), f y ≤ q * L + a * (y - s * L) + C) →
                      ∀ (k : ℕ),
                        DPTheory.MultiEpoch.jump k f q L 0 - DPTheory.MultiEpoch.jump k f q L c ≤
                          ↑k *
                            Real.exp
                              (↑k * (-(s * L) ^ 2 / 2 + s * L / a * C) - (q / (2 * a) * L) ^ 2 / 2)
```

### `DPTheory.MultiEpoch.ell_top` (`theorem`, L805)

```lean
theorem DPTheory.MultiEpoch.ell_top :
Filter.Tendsto DPTheory.MultiEpoch.ell Filter.atTop Filter.atTop
```

### `DPTheory.MultiEpoch.quadratic_limit` (`theorem`, L815)

```lean
theorem DPTheory.MultiEpoch.quadratic_limit :
∀ (a b c : ℝ),
  Filter.Tendsto
    (fun n =>
      (a * DPTheory.MultiEpoch.ell n ^ 2 + b * DPTheory.MultiEpoch.ell n + c) /
        DPTheory.MultiEpoch.ell n ^ 2)
    Filter.atTop (nhds a)
```

### `DPTheory.MultiEpoch.jump_law` (`theorem`, L825)

```lean
theorem DPTheory.MultiEpoch.jump_law :
∀ {k : ℕ},
  0 < k →
    ∀ {f : ℝ → ℝ → ℝ} {a s q C B : ℝ},
      0 < a →
        0 < s →
          0 < q →
            q ≤ a * s →
              0 ≤ C →
                0 ≤ B →
                  (∀ (L : ℝ), Measurable (f L)) →
                    (∀ (L : ℝ), 1 ≤ L → ∀ (y : ℝ), f L y ≤ q * L + a * (y - s * L) + C) →
                      (∀ (L : ℝ), 1 ≤ L → ∀ (y : ℝ), s * L + B ≤ y → q * L + 1 ≤ f L y) →
                        DPTheory.MultiEpoch.JumpLaw k f q (↑k * s ^ 2 / 2)
```

### `DPTheory.MultiEpoch.target_jump` (`theorem`, L913)

```lean
theorem DPTheory.MultiEpoch.target_jump :
∀ {k : ℕ},
  0 < k →
    ∀ {w q : ℝ},
      0 < w →
        0 < q →
          DPTheory.MultiEpoch.JumpLaw k (DPTheory.MultiEpoch.logTarget w) q
            (↑k * ((1 + q) / w) ^ 2 / 2)
```

### `DPTheory.MultiEpoch.forward_bounds` (`theorem`, L929)

```lean
theorem DPTheory.MultiEpoch.forward_bounds :
∀ (u : ℝ) {L : ℝ},
  1 ≤ L →
    ∀ (y : ℝ),
      DPTheory.MultiEpoch.logForward u L y ≤ 2 * u * y - L + (2 * u ^ 2 + Real.log 2) ∧
        DPTheory.MultiEpoch.logForward u L y ≤ u * y + (2 * u ^ 2 + Real.log 2) ∧
          min (2 * u * y - L) (u * y) - Real.log 2 ≤ DPTheory.MultiEpoch.logForward u L y
```

### `DPTheory.MultiEpoch.forward_jump` (`theorem`, L952)

```lean
theorem DPTheory.MultiEpoch.forward_jump :
∀ {u : ℝ} {k : ℕ},
  0 < k →
    ∀ {q : ℝ},
      0 < u →
        0 < q →
          DPTheory.MultiEpoch.JumpLaw k (DPTheory.MultiEpoch.logForward u) q
            (↑k * max ((1 + q) / (2 * u)) (q / u) ^ 2 / 2)
```

### `DPTheory.MultiEpoch.canonical_cut` (`theorem`, L985)

```lean
theorem DPTheory.MultiEpoch.canonical_cut :
∀ (k : ℕ) (f : ℝ → ℝ → ℝ) (q rate : ℝ),
  DPTheory.MultiEpoch.JumpLaw k f q rate →
    Filter.Tendsto
      (fun n =>
        DPTheory.MultiEpoch.jump k (f (DPTheory.MultiEpoch.ell n)) q (DPTheory.MultiEpoch.ell n)
            (3 * DPTheory.MultiEpoch.ell n ^ (3 / 4) / 2) /
          DPTheory.MultiEpoch.jump k (f (DPTheory.MultiEpoch.ell n)) q (DPTheory.MultiEpoch.ell n)
            0)
      Filter.atTop (nhds 1)
```

### `DPTheory.MultiEpoch.gaussian_cdf` (`theorem`, L999)

```lean
theorem DPTheory.MultiEpoch.gaussian_cdf :
∀ (μ x : ℝ),
  (ProbabilityTheory.gaussianReal μ 1) (Set.Iic x) =
    (ProbabilityTheory.gaussianReal 0 1) (Set.Iic (x - μ))
```

### `DPTheory.MultiEpoch.ordered_tv` (`theorem`, L1008)

```lean
theorem DPTheory.MultiEpoch.ordered_tv :
∀ {μ ν : ℝ},
  ν ≤ μ →
    DPTheory.tvProb (ProbabilityTheory.gaussianReal μ 1) (ProbabilityTheory.gaussianReal ν 1) ≤
      (μ - ν) / √(2 * Real.pi)
```

### `DPTheory.MultiEpoch.gaussian_tv` (`theorem`, L1044)

```lean
theorem DPTheory.MultiEpoch.gaussian_tv :
∀ (μ ν : ℝ),
  DPTheory.tvProb (ProbabilityTheory.gaussianReal μ 1) (ProbabilityTheory.gaussianReal ν 1) ≤
    |μ - ν| / √(2 * Real.pi)
```

### `DPTheory.MultiEpoch.hockey_event_tv` (`theorem`, L1052)

```lean
theorem DPTheory.MultiEpoch.hockey_event_tv :
∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] (P Q P' Q' : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q]
  [MeasureTheory.IsProbabilityMeasure P'] [MeasureTheory.IsProbabilityMeasure Q'] {t : ℝ},
  0 ≤ t →
    ∀ {A : Set Ω},
      MeasurableSet A →
        |P.real A - t * Q.real A - (P'.real A - t * Q'.real A)| ≤
          DPTheory.tvProb P P' + t * DPTheory.tvProb Q Q'
```

### `DPTheory.MultiEpoch.forward_saddle` (`theorem`, L1067)

```lean
theorem DPTheory.MultiEpoch.forward_saddle :
∀ {u c a s p : ℝ},
  0 < u →
    0 < c →
      0 < s →
        c * a = s →
          p ≤ 2 * u * s - 1 →
            p ≤ u * s →
              (∀ (L y : ℝ), 1 ≤ L → min (2 * u * y - L) (u * y) ≤ p * L + a * (y - s * L)) →
                Filter.Tendsto
                  (fun n =>
                    Real.log (DPTheory.MultiEpoch.forwardMoment u c (DPTheory.MultiEpoch.ell n)) /
                      DPTheory.MultiEpoch.ell n ^ 2)
                  Filter.atTop (nhds (c * p - s ^ 2 / 2))
```

### `DPTheory.MultiEpoch.forward_rate` (`theorem`, L1145)

```lean
theorem DPTheory.MultiEpoch.forward_rate :
∀ {u c : ℝ},
  0 < u →
    0 < c →
      Filter.Tendsto
        (fun n =>
          Real.log (DPTheory.MultiEpoch.forwardMoment u c (DPTheory.MultiEpoch.ell n)) /
            DPTheory.MultiEpoch.ell n ^ 2)
        Filter.atTop (nhds (DPTheory.MultiEpoch.forwardRate u c))
```

### `DPTheory.MultiEpoch.dual_of_moment` (`theorem`, L1191)

```lean
theorem DPTheory.MultiEpoch.dual_of_moment :
∀ {Ω : Type} [inst : MeasurableSpace Ω] {P Q : MeasureTheory.Measure Ω} {p q : ℝ} {M : ENNReal}
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q],
  p.HolderConjugate q →
    P.AbsolutelyContinuous Q →
      ∫⁻ (x : Ω), P.rnDeriv Q x ^ p ∂Q ≤ M → DPTheory.MultiEpoch.Dual p q M P Q
```

### `DPTheory.MultiEpoch.dual_ac` (`theorem`, L1201)

```lean
theorem DPTheory.MultiEpoch.dual_ac :
∀ {Ω : Type} [inst : MeasurableSpace Ω] {P Q : MeasureTheory.Measure Ω} {p q : ℝ} {M : ENNReal},
  p.HolderConjugate q → DPTheory.MultiEpoch.Dual p q M P Q → P.AbsolutelyContinuous Q
```

### `DPTheory.MultiEpoch.dual_moment` (`theorem`, L1212)

```lean
theorem DPTheory.MultiEpoch.dual_moment :
∀ {Ω : Type} [inst : MeasurableSpace Ω] {P Q : MeasureTheory.Measure Ω} {p q : ℝ} {M : ENNReal}
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q],
  p.HolderConjugate q → DPTheory.MultiEpoch.Dual p q M P Q → ∫⁻ (x : Ω), P.rnDeriv Q x ^ p ∂Q ≤ M
```

### `DPTheory.MultiEpoch.dual_map` (`theorem`, L1262)

```lean
theorem DPTheory.MultiEpoch.dual_map :
∀ {Ω Γ : Type} [inst : MeasurableSpace Ω] [inst_1 : MeasurableSpace Γ]
  {P Q : MeasureTheory.Measure Ω} {p q : ℝ} {M : ENNReal},
  DPTheory.MultiEpoch.Dual p q M P Q →
    ∀ {g : Ω → Γ},
      Measurable g →
        DPTheory.MultiEpoch.Dual p q M (MeasureTheory.Measure.map g P)
          (MeasureTheory.Measure.map g Q)
```

### `DPTheory.MultiEpoch.dual_comp` (`theorem`, L1268)

```lean
theorem DPTheory.MultiEpoch.dual_comp :
∀ {Ω Γ : Type} [inst : MeasurableSpace Ω] [inst_1 : MeasurableSpace Γ]
  {P Q : MeasureTheory.Measure Ω} {p q : ℝ} {M N : ENNReal} [MeasureTheory.IsProbabilityMeasure P]
  [MeasureTheory.IsProbabilityMeasure Q] {κ η : ProbabilityTheory.Kernel Ω Γ}
  [ProbabilityTheory.IsMarkovKernel κ] [ProbabilityTheory.IsMarkovKernel η],
  p.HolderConjugate q →
    DPTheory.MultiEpoch.Dual p q M P Q →
      (∀ (x : Ω), DPTheory.MultiEpoch.Dual p q N (κ x) (η x)) →
        DPTheory.MultiEpoch.Dual p q (M * N) (P.compProd κ) (Q.compProd η)
```

### `DPTheory.MultiEpoch.dual_uniform` (`theorem`, L1289)

```lean
theorem DPTheory.MultiEpoch.dual_uniform :
∀ {Ω : Type} [inst : MeasurableSpace Ω] {p q : ℝ} {M : ENNReal} {ι : Type} [inst_1 : Fintype ι]
  [Nonempty ι] {μ ν : ι → MeasureTheory.Measure Ω},
  p.HolderConjugate q →
    (∀ (i : ι), DPTheory.MultiEpoch.Dual p q M (μ i) (ν i)) →
      DPTheory.MultiEpoch.Dual p q M ((↑(Fintype.card ι))⁻¹ • ∑ i, μ i)
        ((↑(Fintype.card ι))⁻¹ • ∑ i, ν i)
```

### `DPTheory.MultiEpoch.dual_from_renyi` (`theorem`, L1316)

```lean
theorem DPTheory.MultiEpoch.dual_from_renyi :
∀ {Ω : Type} [inst : MeasurableSpace Ω] {P Q : MeasureTheory.Measure Ω} {p q : ℝ}
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q],
  p.HolderConjugate q →
    ∀ {ε : ℝ},
      0 ≤ ε →
        DPTheory.renyiDiv p P Q ≤ ENNReal.ofReal ε →
          DPTheory.MultiEpoch.Dual p q (ENNReal.ofReal (Real.exp ((p - 1) * ε))) P Q
```

### `DPTheory.MultiEpoch.dual_to_renyi` (`theorem`, L1337)

```lean
theorem DPTheory.MultiEpoch.dual_to_renyi :
∀ {Ω : Type} [inst : MeasurableSpace Ω] {P Q : MeasureTheory.Measure Ω} {p q : ℝ}
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q],
  p.HolderConjugate q →
    ∀ {ε : ℝ},
      0 ≤ ε →
        DPTheory.MultiEpoch.Dual p q (ENNReal.ofReal (Real.exp ((p - 1) * ε))) P Q →
          DPTheory.renyiDiv p P Q ≤ ENNReal.ofReal ε
```

### `DPTheory.MultiEpoch.adaptive_dual` (`theorem`, L1353)

```lean
theorem DPTheory.MultiEpoch.adaptive_dual :
∀ {X Y : Type} [inst : MeasurableSpace Y] {p q : ℝ},
  p.HolderConjugate q →
    ∀ (κ : (j : ℕ) → X → ProbabilityTheory.Kernel (Fin j → Y) Y)
      [∀ (j : ℕ) (x : X), ProbabilityTheory.IsMarkovKernel (κ j x)] (x y : X) (v : ℕ → ℝ),
      (∀ (j : ℕ), 0 ≤ v j) →
        (∀ (j : ℕ) (hist : Fin j → Y),
            DPTheory.renyiDiv p ((κ j x) hist) ((κ j y) hist) ≤ ENNReal.ofReal (v j)) →
          ∀ (k : ℕ),
            DPTheory.MultiEpoch.Dual p q (ENNReal.ofReal (Real.exp ((p - 1) * ∑ j, v ↑j)))
              (DPTheory.adaptivePi κ k x) (DPTheory.adaptivePi κ k y)
```

### `DPTheory.MultiEpoch.adaptive_RDP` (`theorem`, L1370)

```lean
theorem DPTheory.MultiEpoch.adaptive_RDP :
∀ {X : Type} {u : ℝ} [inst : DecidableEq X] (g : DPTheory.MultiEpoch.Policy X u) (n b E : ℕ)
  {p : ℝ},
  1 < p →
    DPTheory.ProbRDP (DPTheory.MultiEpoch.transcript g n b E) DPTheory.HammingAdj p
      (↑E * (p * (2 * u) ^ 2 / 2))
```

### `DPTheory.MultiEpoch.pi_tilt` (`theorem`, L1410)

```lean
theorem DPTheory.MultiEpoch.pi_tilt :
∀ {n : ℕ} {Ω : Type} [inst : MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure μ] (f : Fin n → Ω → ℝ),
  (∀ (i : Fin n) (x : Ω), 0 ≤ f i x) →
    (∀ (i : Fin n), ∫ (x : Ω), f i x ∂μ = 1) →
      (MeasureTheory.Measure.pi fun i => μ.withDensity fun x => ENNReal.ofReal (f i x)) =
        (MeasureTheory.Measure.pi fun x => μ).withDensity fun z => ENNReal.ofReal (∏ i, f i (z i))
```

### `DPTheory.MultiEpoch.gaussian_tilt` (`theorem`, L1434)

```lean
theorem DPTheory.MultiEpoch.gaussian_tilt :
∀ (w : ℝ),
  ((ProbabilityTheory.gaussianReal 0 1).withDensity fun z =>
      ENNReal.ofReal (DPTheory.MultiEpoch.W w z)) =
    ProbabilityTheory.gaussianReal w 1
```

### `DPTheory.MultiEpoch.slot_mixture_eq` (`theorem`, L1448)

```lean
theorem DPTheory.MultiEpoch.slot_mixture_eq :
∀ {n : ℕ},
  0 < n →
    ∀ (w : ℝ),
      DPTheory.MultiEpoch.slotMixture n w =
        (DPTheory.MultiEpoch.base n).withDensity fun z =>
          ENNReal.ofReal (DPTheory.MultiEpoch.likelihood w z)
```

### `DPTheory.MultiEpoch.shifted_as_shuffling` (`theorem`, L1477)

```lean
theorem DPTheory.MultiEpoch.shifted_as_shuffling :
∀ {n : ℕ},
  0 < n →
    ∀ (w : ℝ) (E : ℕ),
      DPTheory.MultiEpoch.shifted n E w =
        MeasureTheory.Measure.pi fun x => DPTheory.MultiEpoch.slotMixture n w
```

### `DPTheory.MultiEpoch.tilt_identity` (`theorem`, L1487)

```lean
theorem DPTheory.MultiEpoch.tilt_identity :
∀ (u α : ℝ) {n : ℕ},
  0 < n →
    ∫ (z : ℝ),
        Real.exp
          ((α - 1) *
            DPTheory.MultiEpoch.logForward u (DPTheory.MultiEpoch.ell n)
              z) ∂ProbabilityTheory.gaussianReal 0 1 =
      DPTheory.MultiEpoch.J (2 * u) n α *
        ∫ (z : ℝ),
          Real.exp
            ((1 - α) *
              Real.log
                (1 - 1 / ↑n +
                  Real.exp
                    (u * z + 2 * u ^ 2 * α - u ^ 2 / 2 -
                      DPTheory.MultiEpoch.ell n))) ∂ProbabilityTheory.gaussianReal 0 1
```

### `DPTheory.MultiEpoch.critical_identity` (`theorem`, L1524)

```lean
theorem DPTheory.MultiEpoch.critical_identity :
∀ {n : ℕ} {u : ℝ},
  0 < u →
    0 < n →
      DPTheory.MultiEpoch.J (2 * u) n (DPTheory.MultiEpoch.ell n / (2 * u ^ 2)) = 1 ∧
        DPTheory.MultiEpoch.forwardMoment u (1 / (2 * u ^ 2)) (DPTheory.MultiEpoch.ell n) =
          ∫ (z : ℝ),
            Real.exp
              ((1 - DPTheory.MultiEpoch.ell n / (2 * u ^ 2)) *
                Real.log
                  (1 - 1 / ↑n + Real.exp (u * z - u ^ 2 / 2))) ∂ProbabilityTheory.gaussianReal 0 1
```

### `DPTheory.MultiEpoch.log_mix_lower` (`theorem`, L1541)

```lean
theorem DPTheory.MultiEpoch.log_mix_lower :
∀ {x r b : ℝ},
  0 ≤ b → b ≤ 1 / 2 → 0 < r → r ≤ 1 → r * (x - Real.log r) - 2 * b ≤ Real.log (1 - b + Real.exp x)
```

### `DPTheory.MultiEpoch.critical_bounds` (`theorem`, L1567)

```lean
theorem DPTheory.MultiEpoch.critical_bounds :
∀ {n : ℕ} {u : ℝ},
  0 < u →
    2 ≤ n →
      4 * u ^ 2 ≤ DPTheory.MultiEpoch.ell n →
        0 < Real.log (DPTheory.MultiEpoch.ell n) →
          4 * Real.log (DPTheory.MultiEpoch.ell n) ≤ DPTheory.MultiEpoch.ell n →
            Real.exp (DPTheory.MultiEpoch.critLo u (Real.log (DPTheory.MultiEpoch.ell n))) ≤
                DPTheory.MultiEpoch.forwardMoment u (1 / (2 * u ^ 2)) (DPTheory.MultiEpoch.ell n) ∧
              DPTheory.MultiEpoch.forwardMoment u (1 / (2 * u ^ 2)) (DPTheory.MultiEpoch.ell n) ≤
                Real.exp (DPTheory.MultiEpoch.critHi u (Real.log (DPTheory.MultiEpoch.ell n)))
```

### `DPTheory.MultiEpoch.critical_separation` (`theorem`, L1667)

```lean
theorem DPTheory.MultiEpoch.critical_separation :
∀ {u : ℝ},
  0 < u →
    Filter.Tendsto
      (fun n =>
        Real.log
            (DPTheory.MultiEpoch.forwardMoment u (1 / (2 * u ^ 2)) (DPTheory.MultiEpoch.ell n)) /
          Real.log (DPTheory.MultiEpoch.ell n) ^ 2)
      Filter.atTop (nhds (-1 / (2 * u ^ 2)))
```

### `DPTheory.MultiEpoch.normalVector_prob` (`theorem`, L1722)

```lean
theorem DPTheory.MultiEpoch.normalVector_prob :
∀ {d : ℕ} (v : Fin d → ℝ), MeasureTheory.IsProbabilityMeasure (DPTheory.MultiEpoch.normalVector v)
```

### `DPTheory.MultiEpoch.normalVector_pi` (`theorem`, L1725)

```lean
theorem DPTheory.MultiEpoch.normalVector_pi :
∀ {d : ℕ} (v : Fin d → ℝ),
  DPTheory.MultiEpoch.normalVector v =
    MeasureTheory.Measure.pi fun i => ProbabilityTheory.gaussianReal (v i) 1
```

### `DPTheory.MultiEpoch.vector_dual_zero` (`theorem`, L1735)

```lean
theorem DPTheory.MultiEpoch.vector_dual_zero :
∀ {d : ℕ} {p q : ℝ},
  p.HolderConjugate q →
    ∀ (v : Fin d → ℝ),
      DPTheory.MultiEpoch.Dual p q (ENNReal.ofReal (Real.exp ((p - 1) * ((p * ∑ i, v i ^ 2) / 2))))
        (DPTheory.MultiEpoch.normalVector v) (DPTheory.MultiEpoch.base d)
```

### `DPTheory.MultiEpoch.vector_dual` (`theorem`, L1761)

```lean
theorem DPTheory.MultiEpoch.vector_dual :
∀ {d : ℕ} {p q : ℝ},
  p.HolderConjugate q →
    ∀ (v w : Fin d → ℝ),
      DPTheory.MultiEpoch.Dual p q
        (ENNReal.ofReal (Real.exp ((p - 1) * ((p * ∑ i, (v i - w i) ^ 2) / 2))))
        (DPTheory.MultiEpoch.normalVector v) (DPTheory.MultiEpoch.normalVector w)
```

### `DPTheory.MultiEpoch.vectorStep_markov` (`theorem`, L1802)

```lean
theorem DPTheory.MultiEpoch.vectorStep_markov :
∀ {n E : ℕ} {X : Type} {b : ℕ} {u : ℝ} {d : ℕ} (g : DPTheory.MultiEpoch.VectorPolicy X d u)
  (perm : DPTheory.MultiEpoch.Schedule n b E) (j : ℕ) (x : Fin (n * b) → X),
  ProbabilityTheory.IsMarkovKernel (DPTheory.MultiEpoch.vectorStep g perm j x)
```

### `DPTheory.MultiEpoch.vectorTranscript_prob` (`theorem`, L1812)

```lean
theorem DPTheory.MultiEpoch.vectorTranscript_prob :
∀ {X : Type} {u : ℝ} {d : ℕ} (g : DPTheory.MultiEpoch.VectorPolicy X d u) (n b E : ℕ)
  (x : Fin (n * b) → X),
  MeasureTheory.IsProbabilityMeasure (DPTheory.MultiEpoch.vectorTranscript g n b E x)
```

### `DPTheory.MultiEpoch.vector_step_RDP` (`theorem`, L1817)

```lean
theorem DPTheory.MultiEpoch.vector_step_RDP :
∀ {n E : ℕ} {X : Type} {b : ℕ} {u : ℝ} {d : ℕ} (g : DPTheory.MultiEpoch.VectorPolicy X d u)
  (perm : DPTheory.MultiEpoch.Schedule n b E) {x y : Fin (n * b) → X} (i : Fin (n * b)),
  (∀ (l : Fin (n * b)), l ≠ i → x l = y l) →
    ∀ {p : ℝ},
      1 < p →
        ∀ (j : ℕ) (h : Fin j → Fin d → ℝ),
          DPTheory.renyiDiv p ((DPTheory.MultiEpoch.vectorStep g perm j x) h)
              ((DPTheory.MultiEpoch.vectorStep g perm j y) h) ≤
            ENNReal.ofReal (DPTheory.MultiEpoch.charge perm i (p * (2 * u) ^ 2 / 2) j)
```

### `DPTheory.MultiEpoch.vector_RDP` (`theorem`, L1867)

```lean
theorem DPTheory.MultiEpoch.vector_RDP :
∀ {X : Type} {u : ℝ} {d : ℕ} [inst : DecidableEq X] (g : DPTheory.MultiEpoch.VectorPolicy X d u)
  (n b E : ℕ) {p : ℝ},
  1 < p →
    DPTheory.ProbRDP (DPTheory.MultiEpoch.vectorTranscript g n b E) DPTheory.HammingAdj p
      (↑E * (p * (2 * u) ^ 2 / 2))
```

### `DPTheory.MultiEpoch.rdp_two_approx` (`theorem`, L1900)

```lean
theorem DPTheory.MultiEpoch.rdp_two_approx :
∀ {Ω Γ : Type} [inst : MeasurableSpace Γ] {M : Ω → MeasureTheory.Measure Γ} {Adj : Ω → Ω → Prop}
  {v ε : ℝ}, DPTheory.ProbRDP M Adj 2 v → 0 ≤ ε → DPTheory.ProbApproxDP M Adj ε (Real.exp (v - ε))
```

### `DPTheory.MultiEpoch.vector_approxDP` (`theorem`, L1923)

```lean
theorem DPTheory.MultiEpoch.vector_approxDP :
∀ {X : Type} {u : ℝ} {d : ℕ} [inst : DecidableEq X] (g : DPTheory.MultiEpoch.VectorPolicy X d u)
  (n b E : ℕ) {ε : ℝ},
  0 ≤ ε →
    DPTheory.ProbApproxDP (DPTheory.MultiEpoch.vectorTranscript g n b E) DPTheory.HammingAdj ε
      (Real.exp (↑E * (2 * u) ^ 2 - ε))
```

### `DPTheory.MultiEpoch.singleTarget_approxDP` (`theorem`, L1930)

```lean
theorem DPTheory.MultiEpoch.singleTarget_approxDP :
∀ {n : ℕ} (w : ℝ),
  0 < n →
    ∀ (E : ℕ) {ε : ℝ},
      0 ≤ ε →
        DPTheory.ProbApproxDP (DPTheory.MultiEpoch.singleTarget n E w) DPTheory.HammingAdj ε
          (Real.exp (DPTheory.MultiEpoch.budget w n E - ε))
```

### `DPTheory.MultiEpoch.randomized_RDP` (`theorem`, L1941)

```lean
theorem DPTheory.MultiEpoch.randomized_RDP :
∀ {X : Type} {u : ℝ} {d : ℕ} [inst : DecidableEq X] {ι : Type} [inst_1 : Fintype ι] [Nonempty ι]
  (g : ι → DPTheory.MultiEpoch.VectorPolicy X d u) (n b E : ℕ) {p : ℝ},
  1 < p →
    DPTheory.ProbRDP (DPTheory.MultiEpoch.randomized g n b E) DPTheory.HammingAdj p
      (↑E * (p * (2 * u) ^ 2 / 2))
```

### `DPTheory.MultiEpoch.zeroOut_variance` (`theorem`, L1956)

```lean
theorem DPTheory.MultiEpoch.zeroOut_variance :
∀ (u : ℝ),
  ∫ (z : ℝ),
      (DPTheory.MultiEpoch.W (2 * u) z - DPTheory.MultiEpoch.W u z) ^
        2 ∂ProbabilityTheory.gaussianReal 0 1 =
    Real.exp (4 * u ^ 2) + Real.exp (u ^ 2) - 2 * Real.exp (2 * u ^ 2)
```

### `DPTheory.MultiEpoch.box_meas` (`theorem`, L1992)

```lean
theorem DPTheory.MultiEpoch.box_meas :
∀ (n : ℕ), MeasurableSet (DPTheory.MultiEpoch.boxFailure n)
```

### `DPTheory.MultiEpoch.box_prob` (`theorem`, L1997)

```lean
theorem DPTheory.MultiEpoch.box_prob :
∀ {n : ℕ},
  1 ≤ DPTheory.MultiEpoch.ell n →
    ∀ (v : Fin n → ℝ),
      (∀ (i : Fin n), |v i| ≤ 1) →
        (MeasureTheory.Measure.pi fun i => ProbabilityTheory.gaussianReal (v i) 1)
            (DPTheory.MultiEpoch.boxFailure n) ≤
          ENNReal.ofReal (DPTheory.MultiEpoch.thresholdDelta n)
```

### `DPTheory.MultiEpoch.mixture_prob` (`theorem`, L2004)

```lean
theorem DPTheory.MultiEpoch.mixture_prob :
∀ {n : ℕ},
  0 < n → ∀ (w : ℝ), MeasureTheory.IsProbabilityMeasure (DPTheory.MultiEpoch.slotMixture n w)
```

### `DPTheory.MultiEpoch.mixture_box` (`theorem`, L2008)

```lean
theorem DPTheory.MultiEpoch.mixture_box :
∀ {n : ℕ},
  0 < n →
    1 ≤ DPTheory.MultiEpoch.ell n →
      (DPTheory.MultiEpoch.slotMixture n 1) (DPTheory.MultiEpoch.boxFailure n) ≤
        ENNReal.ofReal (DPTheory.MultiEpoch.thresholdDelta n)
```

### `DPTheory.MultiEpoch.one_pass_close` (`theorem`, L2016)

```lean
theorem DPTheory.MultiEpoch.one_pass_close :
∀ {n : ℕ},
  0 < n →
    1 ≤ DPTheory.MultiEpoch.ell n →
      DPTheory.EpsDeltaClose (DPTheory.MultiEpoch.shifted n 1 1) (DPTheory.MultiEpoch.reference n 1)
          (8 * DPTheory.MultiEpoch.ell n) (DPTheory.MultiEpoch.thresholdDelta n) ∧
        DPTheory.EpsDeltaClose (DPTheory.MultiEpoch.reference n 1)
          (DPTheory.MultiEpoch.shifted n 1 1) (8 * DPTheory.MultiEpoch.ell n)
          (DPTheory.MultiEpoch.thresholdDelta n)
```

### `DPTheory.MultiEpoch.two_pass_disclosure` (`theorem`, L2073)

```lean
theorem DPTheory.MultiEpoch.two_pass_disclosure :
∀ {n : ℕ},
  0 < n →
    20 ≤ DPTheory.MultiEpoch.ell n →
      -DPTheory.MultiEpoch.ell n ≤ Real.log (√(2 * Real.pi))⁻¹ →
        ¬DPTheory.EpsDeltaClose (DPTheory.MultiEpoch.shifted n 2 1)
            (DPTheory.MultiEpoch.reference n 2) (8 * DPTheory.MultiEpoch.ell n)
            (DPTheory.MultiEpoch.thresholdDelta n)
```

### `DPTheory.MultiEpoch.epoch_threshold` (`theorem`, L2133)

```lean
theorem DPTheory.MultiEpoch.epoch_threshold :
∀ᶠ (n : ℕ) in Filter.atTop,
  0 < DPTheory.MultiEpoch.thresholdDelta n ∧
    DPTheory.MultiEpoch.thresholdDelta n < 1 ∧
      DPTheory.ProbApproxDP (DPTheory.MultiEpoch.singleTarget n 1 1) DPTheory.HammingAdj
          (8 * DPTheory.MultiEpoch.ell n) (DPTheory.MultiEpoch.thresholdDelta n) ∧
        ¬DPTheory.ProbApproxDP (DPTheory.MultiEpoch.singleTarget n 2 1) DPTheory.HammingAdj
            (8 * DPTheory.MultiEpoch.ell n) (DPTheory.MultiEpoch.thresholdDelta n)
```

### `DPTheory.MultiEpoch.renyi_window` (`theorem`, L2200)

```lean
theorem DPTheory.MultiEpoch.renyi_window :
Filter.Tendsto
    (fun n =>
      Real.log (DPTheory.MultiEpoch.forwardMoment 1 1 (DPTheory.MultiEpoch.ell n)) /
        DPTheory.MultiEpoch.ell n ^ 2)
    Filter.atTop (nhds (1 / 2)) ∧
  Filter.Tendsto (fun n => Real.log (DPTheory.MultiEpoch.J 1 n (1 * Real.log ↑n)) / Real.log ↑n ^ 2)
      Filter.atTop (nhds (-1 / 2)) ∧
    Filter.Tendsto
      (fun n => Real.log (DPTheory.MultiEpoch.J 2 n (1 * Real.log ↑n)) / Real.log ↑n ^ 2)
      Filter.atTop (nhds 1)
```

### `DPTheory.MultiEpoch.jump_splitting` (`theorem`, L2213)

```lean
theorem DPTheory.MultiEpoch.jump_splitting :
DPTheory.MultiEpoch.JumpLaw 1 (DPTheory.MultiEpoch.logForward 1) 2 2 ∧
  DPTheory.MultiEpoch.JumpLaw 2 (DPTheory.MultiEpoch.logForward 1) 1 1 ∧
    DPTheory.MultiEpoch.JumpLaw 1 (DPTheory.MultiEpoch.logTarget 1) 2 (9 / 2)
```

## 3. Compiled Non-Vacuity Witnesses (2)

### `DPTheory.MultiEpoch.amplified_example` (`theorem`, L2182)

```lean
theorem DPTheory.MultiEpoch.amplified_example :
DPTheory.ProbRDP (DPTheory.MultiEpoch.singleTarget 2 2 1) DPTheory.HammingAdj 2
    (DPTheory.MultiEpoch.budget 1 2 2) ∧
  DPTheory.MultiEpoch.budget 1 2 2 < 2 ∧
    ∃ x y,
      DPTheory.HammingAdj x y ∧
        0 <
          DPTheory.renyiDiv 2 (DPTheory.MultiEpoch.singleTarget 2 2 1 x)
            (DPTheory.MultiEpoch.singleTarget 2 2 1 y)
```

### `DPTheory.MultiEpoch.adaptive_example` (`theorem`, L2231)

```lean
theorem DPTheory.MultiEpoch.adaptive_example :
DPTheory.ProbRDP (DPTheory.MultiEpoch.transcript DPTheory.MultiEpoch.signPolicy 2 2 2)
    DPTheory.HammingAdj 2 8 ∧
  DPTheory.ProbApproxDP (DPTheory.MultiEpoch.transcript DPTheory.MultiEpoch.signPolicy 2 2 2)
      DPTheory.HammingAdj 16 (4 * Real.exp (-9 / 2)) ∧
    4 * Real.exp (-9 / 2) < 1
```

## 4. Negative-Control / Anti-Gaming Theorems (3)

### `DPTheory.MultiEpoch.zero_rejected` (`theorem`, L2243)

```lean
theorem DPTheory.MultiEpoch.zero_rejected :
∀ (p ε δ : ℝ),
  ¬DPTheory.ProbRDP (fun x => 0) DPTheory.HammingAdj p ε ∧
    ¬DPTheory.ProbApproxDP (fun x => 0) DPTheory.HammingAdj ε δ
```

### `DPTheory.MultiEpoch.unnoised_rejected` (`theorem`, L2250)

```lean
theorem DPTheory.MultiEpoch.unnoised_rejected :
∀ (p ε : ℝ) {δ : ℝ},
  δ < 1 →
    ¬DPTheory.ProbRDP (fun x => ProbabilityTheory.gaussianReal (DPTheory.MultiEpoch.raw x) 0)
          DPTheory.HammingAdj p ε ∧
      ¬DPTheory.ProbApproxDP (fun x => ProbabilityTheory.gaussianReal (DPTheory.MultiEpoch.raw x) 0)
          DPTheory.HammingAdj ε δ
```

### `DPTheory.MultiEpoch.identity_rejected` (`theorem`, L2259)

```lean
theorem DPTheory.MultiEpoch.identity_rejected :
∀ (ε : ℝ) {δ : ℝ},
  δ < 1 → ¬DPTheory.ProbApproxDP (fun x => MeasureTheory.Measure.dirac x) DPTheory.HammingAdj ε δ
```

## 5. Index of Remaining Public Declarations (0)

_None._
