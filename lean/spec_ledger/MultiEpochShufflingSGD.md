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
| Headline Transitive Local Defs Included | 27 / 27 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 2 |
| Negative-Control / Anti-Gaming Theorems | 3 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (33)

### `DPTheory.MultiEpoch.W` (`def`, L75)

```lean
def DPTheory.MultiEpoch.W :
ℝ → ℝ → ℝ
:=
fun u z => Real.exp (u * z - u ^ 2 / 2)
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

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (20)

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

### `DPTheory.MultiEpoch.reverse_R2` (`theorem`, L311)

```lean
theorem DPTheory.MultiEpoch.reverse_R2 :
∀ {n : ℕ} (w : ℝ),
  0 < n →
    ∀ (E : ℕ),
      DPTheory.renyiDiv 2 (DPTheory.MultiEpoch.reference n E) (DPTheory.MultiEpoch.shifted n E w) ≤
        ENNReal.ofReal (DPTheory.MultiEpoch.inverseCost w n E)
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

## 5. Index of Remaining Public Declarations (84)

| Line | Kind | Declaration |
|---:|---|---|
| L77 | `theorem` | `DPTheory.MultiEpoch.normal_exp` |
| L84 | `theorem` | `DPTheory.MultiEpoch.fourthMoment` |
| L93 | `def` | `DPTheory.MultiEpoch.target` |
| L96 | `def` | `DPTheory.MultiEpoch.J` |
| L99 | `theorem` | `DPTheory.MultiEpoch.J_exact` |
| L113 | `theorem` | `DPTheory.MultiEpoch.J_rate` |
| L129 | `theorem` | `DPTheory.MultiEpoch.base_prob` |
| L133 | `theorem` | `DPTheory.MultiEpoch.likelihood_pos` |
| L138 | `theorem` | `DPTheory.MultiEpoch.tiltIntegral` |
| L144 | `theorem` | `DPTheory.MultiEpoch.slotIntegral` |
| L151 | `theorem` | `DPTheory.MultiEpoch.slotPair` |
| L172 | `theorem` | `DPTheory.MultiEpoch.intOfNe` |
| L177 | `theorem` | `DPTheory.MultiEpoch.likelihood_mean` |
| L183 | `theorem` | `DPTheory.MultiEpoch.likelihood_second` |
| L198 | `theorem` | `DPTheory.MultiEpoch.reference_prob` |
| L204 | `theorem` | `DPTheory.MultiEpoch.ratio_pos` |
| L207 | `theorem` | `DPTheory.MultiEpoch.ratio_meas` |
| L214 | `theorem` | `DPTheory.MultiEpoch.shifted_prob` |
| L225 | `theorem` | `DPTheory.MultiEpoch.cost_nonneg` |
| L272 | `def` | `DPTheory.MultiEpoch.envelope` |
| L274 | `theorem` | `DPTheory.MultiEpoch.envelope_mean` |
| L283 | `theorem` | `DPTheory.MultiEpoch.inverse_bound` |
| L361 | `theorem` | `DPTheory.MultiEpoch.singleTarget_RDP` |
| L376 | `theorem` | `DPTheory.MultiEpoch.amplification` |
| L392 | `theorem` | `DPTheory.MultiEpoch.tails` |
| L409 | `theorem` | `DPTheory.MultiEpoch.overflow` |
| L486 | `theorem` | `DPTheory.MultiEpoch.step_markov` |
| L495 | `theorem` | `DPTheory.MultiEpoch.transcript_prob` |
| L508 | `theorem` | `DPTheory.MultiEpoch.total_charge` |
| L514 | `theorem` | `DPTheory.MultiEpoch.batch_compare` |
| L612 | `theorem` | `DPTheory.MultiEpoch.payoff_range` |
| L619 | `theorem` | `DPTheory.MultiEpoch.payoff_int` |
| L633 | `theorem` | `DPTheory.MultiEpoch.interval_lower` |
| L650 | `theorem` | `DPTheory.MultiEpoch.jump_lower` |
| L686 | `def` | `DPTheory.MultiEpoch.test` |
| L689 | `theorem` | `DPTheory.MultiEpoch.test_mean` |
| L695 | `theorem` | `DPTheory.MultiEpoch.test_int` |
| L698 | `theorem` | `DPTheory.MultiEpoch.jump_upper` |
| L730 | `theorem` | `DPTheory.MultiEpoch.cutoff_loss` |
| L805 | `theorem` | `DPTheory.MultiEpoch.ell_top` |
| L815 | `theorem` | `DPTheory.MultiEpoch.quadratic_limit` |
| L825 | `theorem` | `DPTheory.MultiEpoch.jump_law` |
| L908 | `def` | `DPTheory.MultiEpoch.logTarget` |
| L913 | `theorem` | `DPTheory.MultiEpoch.target_jump` |
| L929 | `theorem` | `DPTheory.MultiEpoch.forward_bounds` |
| L952 | `theorem` | `DPTheory.MultiEpoch.forward_jump` |
| L985 | `theorem` | `DPTheory.MultiEpoch.canonical_cut` |
| L999 | `theorem` | `DPTheory.MultiEpoch.gaussian_cdf` |
| L1008 | `theorem` | `DPTheory.MultiEpoch.ordered_tv` |
| L1044 | `theorem` | `DPTheory.MultiEpoch.gaussian_tv` |
| L1067 | `theorem` | `DPTheory.MultiEpoch.forward_saddle` |
| L1141 | `def` | `DPTheory.MultiEpoch.forwardRate` |
| L1145 | `theorem` | `DPTheory.MultiEpoch.forward_rate` |
| L1191 | `theorem` | `DPTheory.MultiEpoch.dual_of_moment` |
| L1201 | `theorem` | `DPTheory.MultiEpoch.dual_ac` |
| L1212 | `theorem` | `DPTheory.MultiEpoch.dual_moment` |
| L1262 | `theorem` | `DPTheory.MultiEpoch.dual_map` |
| L1268 | `theorem` | `DPTheory.MultiEpoch.dual_comp` |
| L1289 | `theorem` | `DPTheory.MultiEpoch.dual_uniform` |
| L1410 | `theorem` | `DPTheory.MultiEpoch.pi_tilt` |
| L1434 | `theorem` | `DPTheory.MultiEpoch.gaussian_tilt` |
| L1448 | `theorem` | `DPTheory.MultiEpoch.slot_mixture_eq` |
| L1477 | `theorem` | `DPTheory.MultiEpoch.shifted_as_shuffling` |
| L1487 | `theorem` | `DPTheory.MultiEpoch.tilt_identity` |
| L1524 | `theorem` | `DPTheory.MultiEpoch.critical_identity` |
| L1541 | `theorem` | `DPTheory.MultiEpoch.log_mix_lower` |
| L1564 | `def` | `DPTheory.MultiEpoch.critLo` |
| L1565 | `def` | `DPTheory.MultiEpoch.critHi` |
| L1567 | `theorem` | `DPTheory.MultiEpoch.critical_bounds` |
| L1722 | `theorem` | `DPTheory.MultiEpoch.normalVector_prob` |
| L1725 | `theorem` | `DPTheory.MultiEpoch.normalVector_pi` |
| L1735 | `theorem` | `DPTheory.MultiEpoch.vector_dual_zero` |
| L1761 | `theorem` | `DPTheory.MultiEpoch.vector_dual` |
| L1802 | `theorem` | `DPTheory.MultiEpoch.vectorStep_markov` |
| L1812 | `theorem` | `DPTheory.MultiEpoch.vectorTranscript_prob` |
| L1900 | `theorem` | `DPTheory.MultiEpoch.rdp_two_approx` |
| L1956 | `theorem` | `DPTheory.MultiEpoch.zeroOut_variance` |
| L1988 | `def` | `DPTheory.MultiEpoch.boxFailure` |
| L1992 | `theorem` | `DPTheory.MultiEpoch.box_meas` |
| L1997 | `theorem` | `DPTheory.MultiEpoch.box_prob` |
| L2004 | `theorem` | `DPTheory.MultiEpoch.mixture_prob` |
| L2008 | `theorem` | `DPTheory.MultiEpoch.mixture_box` |
| L2200 | `theorem` | `DPTheory.MultiEpoch.renyi_window` |
| L2213 | `theorem` | `DPTheory.MultiEpoch.jump_splitting` |
