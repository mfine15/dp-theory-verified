# Kernel SpecAudit Ledger: `AnchoredPreferencePrivacy.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/AnchoredPreferencePrivacy.lean` |
| Module | `DPTheory.Papers.AnchoredPreferencePrivacy` |
| SHA-256 | `6c1790b0bac9206d134112c699623805c12ab1fdd1c51f7e9d539484b35265f5` |
| Line Count | 1,718 |
| Total Local Kernel Declarations | 383 |
| User-Visible Declarations | 143 (143 public, 0 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 8 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 35 / 35 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 2 |
| Negative-Control / Anti-Gaming Theorems | 2 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (37)

### `DPTheory.Anchored.Step` (`structure`, L31)

```lean
structure DPTheory.Anchored.Step : Type where
  .d : DPTheory.Anchored.Step → ℝ
  .v : DPTheory.Anchored.Step → NNReal
  .hd : ∀ (self : DPTheory.Anchored.Step), 0 ≤ self.d
  .hv : ∀ (self : DPTheory.Anchored.Step), 0 < ↑self.v
```

### `DPTheory.Anchored.need` (`def`, L37)

```lean
def DPTheory.Anchored.need :
List DPTheory.Anchored.Step → ℝ → ℝ
:=
fun x x_1 => List.brecOn (motive := fun x => ℝ → ℝ) x DPTheory.Anchored.need._f x_1
```

### `DPTheory.Anchored.Pay` (`inductive`, L56)

```lean
inductive DPTheory.Anchored.Pay : List DPTheory.Anchored.Step → ℝ → ℝ → ℝ → Prop
  | DPTheory.Anchored.Pay.nil : ∀ (x : ℝ), 0 ≤ x → DPTheory.Anchored.Pay [] x x 0
  | DPTheory.Anchored.Pay.cons : ∀ {i : DPTheory.Anchored.Step} {l : List DPTheory.Anchored.Step} {x a y z c : ℝ},
  0 ≤ a →
    0 ≤ y →
      a + y = x + i.d →
        DPTheory.Anchored.Pay l y z c → DPTheory.Anchored.Pay (i :: l) x z (a ^ 2 / ↑i.v + c)
```

### `DPTheory.Anchored.Polygon` (`inductive`, L63)

```lean
inductive DPTheory.Anchored.Polygon : List DPTheory.Anchored.Step → ℝ → ℝ → ℝ → Prop
  | DPTheory.Anchored.Polygon.nil : ∀ (p : ℝ), DPTheory.Anchored.Polygon [] 0 p 0
  | DPTheory.Anchored.Polygon.cons : ∀ {i : DPTheory.Anchored.Step} {l : List DPTheory.Anchored.Step} {x p q y H : ℝ},
  0 ≤ p →
    p ≤ q →
      x * (q - p) = 0 →
        0 ≤ y →
          ↑i.v * q + y = x + i.d →
            DPTheory.Anchored.Polygon l y q H →
              DPTheory.Anchored.Polygon (i :: l) x p (↑i.v * q ^ 2 + H)
```

### `DPTheory.Anchored.transcript` (`def`, L138)

```lean
def DPTheory.Anchored.transcript :
List DPTheory.Anchored.Step → ℝ
:=
fun x => List.brecOn x DPTheory.Anchored.transcript._f
```

### `DPTheory.Anchored.noise` (`def`, L152)

```lean
def DPTheory.Anchored.noise :
(f : ℝ → ℝ) → Measurable f → NNReal → ProbabilityTheory.Kernel ℝ ℝ
:=
fun f hf v => { toFun := fun u => ProbabilityTheory.gaussianReal (f u) v, measurable' := ⋯ }
```

### `DPTheory.Anchored.Chain` (`inductive`, L158)

```lean
inductive DPTheory.Anchored.Chain : List DPTheory.Anchored.Step → ProbabilityTheory.Kernel ℝ ℝ → ProbabilityTheory.Kernel ℝ ℝ → Prop
  | DPTheory.Anchored.Chain.nil : DPTheory.Anchored.Chain [] ProbabilityTheory.Kernel.id ProbabilityTheory.Kernel.id
  | DPTheory.Anchored.Chain.cons : ∀ {i : DPTheory.Anchored.Step} {t : List DPTheory.Anchored.Step}
  {P Q : ProbabilityTheory.Kernel ℝ ℝ} {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g),
  (∀ (u w : ℝ), |f u - g w| ≤ |u - w| + i.d) →
    DPTheory.Anchored.Chain t P Q →
      DPTheory.Anchored.Chain (i :: t) (P.comp (DPTheory.Anchored.noise f hf i.v))
        (Q.comp (DPTheory.Anchored.noise g hg i.v))
```

### `DPTheory.Anchored.Z` (`def`, L331)

```lean
def DPTheory.Anchored.Z :
ℝ → ℝ → ℝ
:=
fun t s => 1 - t + t * Real.exp s
```

### `DPTheory.Anchored.binaryCost` (`def`, L339)

```lean
def DPTheory.Anchored.binaryCost :
ℝ → ℝ → ℝ → ℝ
:=
fun α h t =>
  (Real.log (DPTheory.Anchored.Z t (α * h)) - α * Real.log (DPTheory.Anchored.Z t h)) / (α - 1)
```

### `DPTheory.Anchored.M` (`def`, L381)

```lean
def DPTheory.Anchored.M :
ℝ → ℝ → ℝ
:=
fun α h => sSup (DPTheory.Anchored.binaryCost α h '' Set.Icc 0 1)
```

### `DPTheory.Anchored.soft` (`def`, L398)

```lean
def DPTheory.Anchored.soft :
{ι : Type} → [Fintype ι] → (ι → ℝ) → ι → ℝ
:=
fun {ι} [Fintype ι] f i => Real.exp (f i) / ∑ j, Real.exp (f j)
```

### `DPTheory.Anchored.Osc` (`def`, L409)

```lean
def DPTheory.Anchored.Osc :
{ι : Type} → (ι → ℝ) → (ι → ℝ) → ℝ → Prop
:=
fun {ι} f g h => ∀ (i j : ι), f i - g i - (f j - g j) ≤ h
```

### `DPTheory.Anchored.Draw` (`inductive`, L508)

```lean
inductive DPTheory.Anchored.Draw : (ι Ω : Type) →
  [Fintype ι] →
    [MeasurableSpace ι] →
      [inst : MeasurableSpace Ω] → ℝ → ℕ → MeasureTheory.Measure Ω → MeasureTheory.Measure Ω → Prop
  | DPTheory.Anchored.Draw.stop : ∀ {ι Ω : Type} [inst : Fintype ι] [inst_1 : MeasurableSpace ι] [inst_2 : MeasurableSpace Ω] {h : ℝ}
  (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ],
  DPTheory.Anchored.Draw ι Ω h 0 μ μ
  | DPTheory.Anchored.Draw.ask : ∀ {ι Ω : Type} [inst : Fintype ι] [inst_1 : MeasurableSpace ι] [inst_2 : MeasurableSpace Ω] {h : ℝ}
  {n : ℕ} {U V : MeasureTheory.Measure ι} [MeasureTheory.IsProbabilityMeasure U]
  [MeasureTheory.IsProbabilityMeasure V] {A B : ProbabilityTheory.Kernel ι Ω}
  [ProbabilityTheory.IsMarkovKernel A] [ProbabilityTheory.IsMarkovKernel B] {f g : ι → ℝ},
  (∀ (i : ι), U {i} = ENNReal.ofReal (DPTheory.Anchored.soft f i)) →
    (∀ (i : ι), V {i} = ENNReal.ofReal (DPTheory.Anchored.soft g i)) →
      DPTheory.Anchored.Osc f g h →
        (∀ (i : ι), DPTheory.Anchored.Draw ι Ω h n (A i) (B i)) →
          DPTheory.Anchored.Draw ι Ω h (n + 1) (U.bind ⇑A) (V.bind ⇑B)
```

### `DPTheory.Anchored.sig` (`def`, L553)

```lean
def DPTheory.Anchored.sig :
ℝ → ℝ
:=
fun t => Real.exp t / (1 + Real.exp t)
```

### `DPTheory.Anchored.Linked` (`def`, L562)

```lean
def DPTheory.Anchored.Linked :
(ℝ → ℝ) → (ℝ → ℝ) → ℝ → Prop
:=
fun f F b => ∀ (x y t : ℝ), f x ≤ F t → f y ≤ F (t + b * |y - x|)
```

### `DPTheory.Anchored.reject` (`def`, L567)

```lean
def DPTheory.Anchored.reject :
{ι : Type} → [Fintype ι] → (ι → ℝ) → (ι → ℝ) → ℝ
:=
fun {ι} [Fintype ι] f a => ∑ i, a i * DPTheory.Anchored.soft f i
```

### `DPTheory.Anchored.Test` (`def`, L639)

```lean
def DPTheory.Anchored.Test :
(ℝ → ℝ) → Prop
:=
fun f => Measurable f ∧ ∀ (x : ℝ), f x ∈ Set.Icc 0 1
```

### `DPTheory.Anchored.smooth` (`def`, L640)

```lean
def DPTheory.Anchored.smooth :
NNReal → (ℝ → ℝ) → ℝ → ℝ
:=
fun v f x => ∫ (z : ℝ), f z ∂ProbabilityTheory.gaussianReal x v
```

### `DPTheory.Anchored.Common` (`structure`, L787)

```lean
structure DPTheory.Anchored.Common : Type where
  .var : DPTheory.Anchored.Common → NNReal
  .pos : ∀ (self : DPTheory.Anchored.Common), self.var ≠ 0
  .map : DPTheory.Anchored.Common → ℝ → ℝ
  .meas : ∀ (self : DPTheory.Anchored.Common), Measurable self.map
  .lip : ∀ (self : DPTheory.Anchored.Common) (u w : ℝ), |self.map u - self.map w| ≤ |u - w|
```

### `DPTheory.Anchored.back` (`def`, L794)

```lean
def DPTheory.Anchored.back :
(ℝ → ℝ) → List DPTheory.Anchored.Common → ℝ → ℝ
:=
fun f x => List.brecOn (motive := fun x => ℝ → ℝ) x (DPTheory.Anchored.back._f f)
```

### `DPTheory.Anchored.variance` (`def`, L798)

```lean
def DPTheory.Anchored.variance :
List DPTheory.Anchored.Common → NNReal
:=
fun x => List.brecOn x DPTheory.Anchored.variance._f
```

### `DPTheory.Anchored.cut` (`def`, L891)

```lean
def DPTheory.Anchored.cut :
ℝ → ℝ
:=
fun z => if 0 < z then 1 else 0
```

### `DPTheory.Anchored.Dom` (`def`, L898)

```lean
def DPTheory.Anchored.Dom :
NNReal → ℝ → ℝ → Prop
:=
fun C a b =>
  ∀ (t : ℝ),
    a - DPTheory.Anchored.smooth C DPTheory.Anchored.cut (↑C + t) ≤
      Real.exp (-t - ↑C / 2) * (b - DPTheory.Anchored.smooth C DPTheory.Anchored.cut t)
```

### `DPTheory.Anchored.observe` (`def`, L999)

```lean
def DPTheory.Anchored.observe :
ProbabilityTheory.Kernel ℝ ℝ → (ℝ → ℝ) → ℝ → ℝ
:=
fun P f u => ∫ (z : ℝ), f z ∂P u
```

### `DPTheory.Anchored.binaryKL` (`def`, L1056)

```lean
def DPTheory.Anchored.binaryKL :
ℝ → ℝ
:=
fun u => DPTheory.Anchored.sig u * u - Real.log (1 + Real.exp u) + Real.log 2
```

### `DPTheory.Anchored.score` (`def`, L1057)

```lean
def DPTheory.Anchored.score :
ℝ → ℝ
:=
fun u => u * DPTheory.Anchored.sig u * (1 - DPTheory.Anchored.sig u)
```

### `DPTheory.Anchored.curvature` (`def`, L1058)

```lean
def DPTheory.Anchored.curvature :
ℝ → ℝ
:=
fun u =>
  DPTheory.Anchored.sig u * (1 - DPTheory.Anchored.sig u) *
    (1 + u * (1 - 2 * DPTheory.Anchored.sig u))
```

### `DPTheory.Anchored.tilted` (`def`, L1088)

```lean
def DPTheory.Anchored.tilted :
ℝ → ℝ → ℝ → ℝ → ℝ
:=
fun η lam β u =>
  u - η * (lam * u + β * DPTheory.Anchored.score u - (lam * 2 + β * DPTheory.Anchored.score 2))
```

### `DPTheory.Anchored.path` (`def`, L1091)

```lean
def DPTheory.Anchored.path :
(ℝ → ℝ) → List ℝ → ℝ → ℝ
:=
fun F x x_1 => List.brecOn (motive := fun x => ℝ → ℝ) x (DPTheory.Anchored.path._f F) x_1
```

### `DPTheory.Anchored.linearPath` (`def`, L1095)

```lean
def DPTheory.Anchored.linearPath :
ℝ → List ℝ → ℝ
:=
fun r x => List.brecOn x (DPTheory.Anchored.linearPath._f r)
```

### `DPTheory.Anchored.virtual` (`def`, L1151)

```lean
def DPTheory.Anchored.virtual :
(n : ℕ) → (b : ℝ) → 0 < n → 0 < b → DPTheory.Anchored.Step
:=
fun n b hn hb =>
  { d := 0, v := NNReal.mk (4 / (↑n * b ^ 2)) ⋯, hd := DPTheory.Anchored.virtual._proof_3, hv := ⋯ }
```

### `DPTheory.Anchored.signal` (`def`, L1170)

```lean
def DPTheory.Anchored.signal :
List DPTheory.Anchored.Step → ℝ
:=
fun x => List.brecOn x DPTheory.Anchored.signal._f
```

### `DPTheory.Anchored.visit` (`def`, L1224)

```lean
def DPTheory.Anchored.visit :
DPTheory.Anchored.Step
:=
{ d := 1, v := 1, hd := DPTheory.Anchored.visit._proof_1, hv := DPTheory.Anchored.visit._proof_2 }
```

### `DPTheory.Anchored.quiet` (`def`, L1225)

```lean
def DPTheory.Anchored.quiet :
DPTheory.Anchored.Step
:=
{ d := 0, v := 1, hd := DPTheory.Anchored.quiet._proof_1, hv := DPTheory.Anchored.visit._proof_2 }
```

### `DPTheory.Anchored.star` (`def`, L1247)

```lean
def DPTheory.Anchored.star :
ℝ → ℝ → ℝ
:=
fun α h =>
  (Real.exp (α * h) - 1 - α * (Real.exp h - 1)) /
    ((α - 1) * (Real.exp (α * h) - 1) * (Real.exp h - 1))
```

### `DPTheory.Anchored.Ordered` (`def`, L1310)

```lean
def DPTheory.Anchored.Ordered :
List DPTheory.Anchored.Step → ℝ → Prop
:=
fun x x_1 => List.brecOn (motive := fun x => ℝ → Prop) x DPTheory.Anchored.Ordered._f x_1
```

### `DPTheory.Anchored.Binary` (`def`, L1493)

```lean
def DPTheory.Anchored.Binary :
(ℝ → ℝ) → Prop
:=
fun f =>
  DPTheory.Anchored.Test f ∧
    ∀ (z d : ℝ), f (z + d) * (1 + (Real.exp d - 1) * f z) = Real.exp d * f z
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (102)

### `DPTheory.Anchored.need_nonneg` (`theorem`, L41)

```lean
theorem DPTheory.Anchored.need_nonneg :
∀ (l : List DPTheory.Anchored.Step) (p : ℝ), 0 ≤ DPTheory.Anchored.need l p
```

### `DPTheory.Anchored.need_zero` (`theorem`, L44)

```lean
theorem DPTheory.Anchored.need_zero :
∀ (l : List DPTheory.Anchored.Step), DPTheory.Anchored.need l 0 = 0
```

### `DPTheory.Anchored.need_cont` (`theorem`, L49)

```lean
theorem DPTheory.Anchored.need_cont :
∀ (l : List DPTheory.Anchored.Step), Continuous (DPTheory.Anchored.need l)
```

### `DPTheory.Anchored.polygon_exists` (`theorem`, L72)

```lean
theorem DPTheory.Anchored.polygon_exists :
∀ (l : List DPTheory.Anchored.Step) {p : ℝ},
  0 ≤ p → ∃ H, DPTheory.Anchored.Polygon l (DPTheory.Anchored.need l p) p H
```

### `DPTheory.Anchored.schedule_exists` (`theorem`, L100)

```lean
theorem DPTheory.Anchored.schedule_exists :
∀ (l : List DPTheory.Anchored.Step), ∃ H, DPTheory.Anchored.Polygon l 0 0 H
```

### `DPTheory.Anchored.Pay.nonneg` (`theorem`, L105)

```lean
theorem DPTheory.Anchored.Pay.nonneg :
∀ {l : List DPTheory.Anchored.Step} {x z c : ℝ}, DPTheory.Anchored.Pay l x z c → 0 ≤ c
```

### `DPTheory.Anchored.Polygon.feasible` (`theorem`, L110)

```lean
theorem DPTheory.Anchored.Polygon.feasible :
∀ {l : List DPTheory.Anchored.Step} {x p H : ℝ},
  DPTheory.Anchored.Polygon l x p H → DPTheory.Anchored.Pay l x 0 H
```

### `DPTheory.Anchored.Polygon.dual` (`theorem`, L119)

```lean
theorem DPTheory.Anchored.Polygon.dual :
∀ {l : List DPTheory.Anchored.Step} {x p H c : ℝ},
  DPTheory.Anchored.Polygon l x p H →
    ∀ {u : ℝ}, 0 ≤ u → DPTheory.Anchored.Pay l u 0 c → H + 2 * p * (u - x) ≤ c
```

### `DPTheory.Anchored.polygon_minimum` (`theorem`, L134)

```lean
theorem DPTheory.Anchored.polygon_minimum :
∀ {l : List DPTheory.Anchored.Step} {H : ℝ},
  DPTheory.Anchored.Polygon l 0 0 H → IsLeast {k | DPTheory.Anchored.Pay l 0 0 k} H
```

### `DPTheory.Anchored.transcript_bound` (`theorem`, L142)

```lean
theorem DPTheory.Anchored.transcript_bound :
∀ {l : List DPTheory.Anchored.Step} {H : ℝ},
  DPTheory.Anchored.Polygon l 0 0 H → H ≤ DPTheory.Anchored.transcript l
```

### `DPTheory.Anchored.instIsMarkovKernelRealNoise` (`theorem`, L155)

```lean
theorem DPTheory.Anchored.instIsMarkovKernelRealNoise :
∀ (f : ℝ → ℝ) (hf : Measurable f) (v : NNReal),
  ProbabilityTheory.IsMarkovKernel (DPTheory.Anchored.noise f hf v)
```

### `DPTheory.Anchored.Chain.markov` (`theorem`, L170)

```lean
theorem DPTheory.Anchored.Chain.markov :
∀ {l : List DPTheory.Anchored.Step} {P Q : ProbabilityTheory.Kernel ℝ ℝ},
  DPTheory.Anchored.Chain l P Q →
    ProbabilityTheory.IsMarkovKernel P ∧ ProbabilityTheory.IsMarkovKernel Q
```

### `DPTheory.Anchored.translate` (`theorem`, L177)

```lean
theorem DPTheory.Anchored.translate :
∀ {m n a y : ℝ}, 0 ≤ a → 0 ≤ y → |m - n| ≤ a + y → ∃ b, |b| ≤ a ∧ |m - b - n| ≤ y
```

### `DPTheory.Anchored.bind_cost` (`theorem`, L185)

```lean
theorem DPTheory.Anchored.bind_cost :
∀ {α : ℝ} {Ω : Type} [inst : MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω] {I : Type}
  [inst_2 : MeasurableSpace I] {U V : MeasureTheory.Measure I}
  [MeasureTheory.IsProbabilityMeasure U] [MeasureTheory.IsProbabilityMeasure V]
  {A B : ProbabilityTheory.Kernel I Ω} [ProbabilityTheory.IsMarkovKernel A]
  [ProbabilityTheory.IsMarkovKernel B] {a b : ℝ},
  1 < α →
    0 ≤ a →
      0 ≤ b →
        DPTheory.renyiDiv α U V ≤ ENNReal.ofReal a →
          (∀ (t : I), DPTheory.renyiDiv α (A t) (B t) ≤ ENNReal.ofReal b) →
            DPTheory.renyiDiv α (U.bind ⇑A) (V.bind ⇑B) ≤ ENNReal.ofReal (a + b)
```

### `DPTheory.Anchored.residual_composition` (`theorem`, L196)

```lean
theorem DPTheory.Anchored.residual_composition :
∀ {l : List DPTheory.Anchored.Step} {x z c : ℝ} {P Q : ProbabilityTheory.Kernel ℝ ℝ} {α : ℝ}
  {Ω : Type} [inst : MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω],
  DPTheory.Anchored.Chain l P Q →
    DPTheory.Anchored.Pay l x z c →
      1 < α →
        ∀ (K : ProbabilityTheory.Kernel ℝ Ω) [ProbabilityTheory.IsMarkovKernel K] {C : ℝ},
          0 ≤ C →
            (∀ (u w : ℝ), |u - w| ≤ z → DPTheory.renyiDiv α (K u) (K w) ≤ ENNReal.ofReal C) →
              ∀ {u w : ℝ},
                |u - w| ≤ x →
                  DPTheory.renyiDiv α ((K.comp P) u) ((K.comp Q) w) ≤ ENNReal.ofReal (α * c / 2 + C)
```

### `DPTheory.Anchored.last_iterate` (`theorem`, L240)

```lean
theorem DPTheory.Anchored.last_iterate :
∀ {l : List DPTheory.Anchored.Step} {H : ℝ} {P Q : ProbabilityTheory.Kernel ℝ ℝ} {α : ℝ},
  DPTheory.Anchored.Chain l P Q →
    DPTheory.Anchored.Polygon l 0 0 H →
      1 < α → ∀ (u : ℝ), DPTheory.renyiDiv α (P u) (Q u) ≤ ENNReal.ofReal (α * H / 2)
```

### `DPTheory.Anchored.gaussian_mix` (`theorem`, L248)

```lean
theorem DPTheory.Anchored.gaussian_mix :
∀ (m b q : ℝ) (v V : NNReal),
  ((ProbabilityTheory.gaussianReal m v).bind fun r =>
      ProbabilityTheory.gaussianReal (q * r + b) V) =
    ProbabilityTheory.gaussianReal (q * m + b) (NNReal.mk (q ^ 2) ⋯ * v + V)
```

### `DPTheory.Anchored.affine_step` (`theorem`, L263)

```lean
theorem DPTheory.Anchored.affine_step :
∀ {R : ProbabilityTheory.Kernel ℝ ℝ} {q b t : ℝ} {V : NNReal},
  (∀ (u : ℝ),
      MeasureTheory.Measure.map (fun x => t * x) (R u) =
        ProbabilityTheory.gaussianReal (q * u + b) V) →
    ∀ (m : ℝ) (v : NNReal),
      MeasureTheory.Measure.map (fun x => t * x) ((ProbabilityTheory.gaussianReal m v).bind ⇑R) =
        ProbabilityTheory.gaussianReal (q * m + b) (NNReal.mk (q ^ 2) ⋯ * v + V)
```

### `DPTheory.Anchored.exact_schedule` (`theorem`, L310)

```lean
theorem DPTheory.Anchored.exact_schedule :
∀ (l : List DPTheory.Anchored.Step),
  ∃ H,
    DPTheory.Anchored.Polygon l 0 0 H ∧
      H ≤ DPTheory.Anchored.transcript l ∧
        (∀ (A B : ProbabilityTheory.Kernel ℝ ℝ),
            DPTheory.Anchored.Chain l A B →
              ∀ (r : ℝ), 1 < r → DPTheory.renyiDiv r (A 0) (B 0) ≤ ENNReal.ofReal (r * H / 2)) ∧
          ∃ A B,
            DPTheory.Anchored.Chain l A B ∧
              ∀ (r : ℝ), 1 < r → DPTheory.renyiDiv r (A 0) (B 0) = ENNReal.ofReal (r * H / 2)
```

### `DPTheory.Anchored.Z_pos` (`theorem`, L333)

```lean
theorem DPTheory.Anchored.Z_pos :
∀ {t : ℝ}, t ∈ Set.Icc 0 1 → ∀ (s : ℝ), 0 < DPTheory.Anchored.Z t s
```

### `DPTheory.Anchored.binary_quadratic` (`theorem`, L342)

```lean
theorem DPTheory.Anchored.binary_quadratic :
∀ {α : ℝ},
  1 < α → ∀ (h : ℝ) {t : ℝ}, t ∈ Set.Icc 0 1 → DPTheory.Anchored.binaryCost α h t ≤ α * h ^ 2 / 8
```

### `DPTheory.Anchored.cost_le_M` (`theorem`, L384)

```lean
theorem DPTheory.Anchored.cost_le_M :
∀ {α : ℝ},
  1 < α →
    ∀ (h : ℝ) {t : ℝ},
      t ∈ Set.Icc 0 1 → DPTheory.Anchored.binaryCost α h t ≤ DPTheory.Anchored.M α h
```

### `DPTheory.Anchored.M_quadratic` (`theorem`, L388)

```lean
theorem DPTheory.Anchored.M_quadratic :
∀ {α : ℝ}, 1 < α → ∀ (h : ℝ), 0 ≤ DPTheory.Anchored.M α h ∧ DPTheory.Anchored.M α h ≤ α * h ^ 2 / 8
```

### `DPTheory.Anchored.part_pos` (`theorem`, L400)

```lean
theorem DPTheory.Anchored.part_pos :
∀ {ι : Type} [inst : Fintype ι] [Nonempty ι] (f : ι → ℝ), 0 < ∑ j, Real.exp (f j)
```

### `DPTheory.Anchored.soft_pos` (`theorem`, L403)

```lean
theorem DPTheory.Anchored.soft_pos :
∀ {ι : Type} [inst : Fintype ι] [Nonempty ι] (f : ι → ℝ) (i : ι), 0 < DPTheory.Anchored.soft f i
```

### `DPTheory.Anchored.soft_sum` (`theorem`, L405)

```lean
theorem DPTheory.Anchored.soft_sum :
∀ {ι : Type} [inst : Fintype ι] [Nonempty ι] (f : ι → ℝ), ∑ i, DPTheory.Anchored.soft f i = 1
```

### `DPTheory.Anchored.soft_tilt` (`theorem`, L413)

```lean
theorem DPTheory.Anchored.soft_tilt :
∀ {ι : Type} [inst : Fintype ι] [Nonempty ι] {f g : ι → ℝ} {h : ℝ},
  DPTheory.Anchored.Osc f g h →
    ∃ U m,
      0 < m ∧
        (∀ (i : ι), U i ∈ Set.Icc 0 h) ∧
          ∀ (i : ι), Real.exp (U i) / m * DPTheory.Anchored.soft g i = DPTheory.Anchored.soft f i
```

### `DPTheory.Anchored.chord` (`theorem`, L427)

```lean
theorem DPTheory.Anchored.chord :
∀ {α h u : ℝ},
  u ∈ Set.Icc 0 h →
    1 < α →
      ∃ t ∈ Set.Icc 0 1,
        Real.exp u = DPTheory.Anchored.Z t h ∧ Real.exp (α * u) ≤ DPTheory.Anchored.Z t (α * h)
```

### `DPTheory.Anchored.tilt_moment` (`theorem`, L446)

```lean
theorem DPTheory.Anchored.tilt_moment :
∀ {α : ℝ} {ι : Type} [inst : Fintype ι] [Nonempty ι] {f g : ι → ℝ} {h : ℝ},
  DPTheory.Anchored.Osc f g h →
    1 < α →
      ∃ L,
        (∀ (i : ι), 0 ≤ L i) ∧
          (∀ (i : ι), L i * DPTheory.Anchored.soft g i = DPTheory.Anchored.soft f i) ∧
            ∑ i, L i ^ α * DPTheory.Anchored.soft g i ≤ Real.exp ((α - 1) * DPTheory.Anchored.M α h)
```

### `DPTheory.Anchored.softmax_renyi` (`theorem`, L482)

```lean
theorem DPTheory.Anchored.softmax_renyi :
∀ {α : ℝ} {ι : Type} [inst : Fintype ι] [Nonempty ι] {f g : ι → ℝ} {h : ℝ}
  [inst_2 : MeasurableSpace ι] [MeasurableSingletonClass ι] {U V : MeasureTheory.Measure ι}
  [MeasureTheory.IsProbabilityMeasure U] [MeasureTheory.IsProbabilityMeasure V],
  (∀ (i : ι), U {i} = ENNReal.ofReal (DPTheory.Anchored.soft f i)) →
    (∀ (i : ι), V {i} = ENNReal.ofReal (DPTheory.Anchored.soft g i)) →
      DPTheory.Anchored.Osc f g h →
        1 < α → DPTheory.renyiDiv α U V ≤ ENNReal.ofReal (DPTheory.Anchored.M α h)
```

### `DPTheory.Anchored.adaptive` (`theorem`, L522)

```lean
theorem DPTheory.Anchored.adaptive :
∀ {α : ℝ} {Ω : Type} [inst : MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω] {ι : Type}
  [inst_2 : Fintype ι] [Nonempty ι] {h : ℝ} [inst_4 : MeasurableSpace ι]
  [MeasurableSingletonClass ι] {n : ℕ} {U V : MeasureTheory.Measure Ω},
  DPTheory.Anchored.Draw ι Ω h n U V →
    1 < α → DPTheory.renyiDiv α U V ≤ ENNReal.ofReal (↑n * DPTheory.Anchored.M α h)
```

### `DPTheory.Anchored.temperature` (`theorem`, L532)

```lean
theorem DPTheory.Anchored.temperature :
∀ {z : ℝ} {ι : Type} {f g : ι → ℝ} {τ L : ℝ},
  0 < τ →
    DPTheory.Anchored.Osc f g (L * z) →
      DPTheory.Anchored.Osc (fun i => f i / τ) (fun i => g i / τ) (L / τ * z)
```

### `DPTheory.Anchored.joint_api` (`theorem`, L538)

```lean
theorem DPTheory.Anchored.joint_api :
∀ {l : List DPTheory.Anchored.Step} {z c : ℝ} {P Q : ProbabilityTheory.Kernel ℝ ℝ} {α : ℝ}
  {Ω : Type} [inst : MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω] {ι : Type}
  [inst_2 : Fintype ι] [Nonempty ι] [inst_4 : MeasurableSpace ι] [MeasurableSingletonClass ι]
  {n : ℕ},
  DPTheory.Anchored.Chain l P Q →
    DPTheory.Anchored.Pay l 0 z c →
      1 < α →
        ∀ {τ L : ℝ},
          0 < τ →
            ∀ (K : ProbabilityTheory.Kernel ℝ Ω) [ProbabilityTheory.IsMarkovKernel K],
              (∀ (u w : ℝ), |u - w| ≤ z → DPTheory.Anchored.Draw ι Ω (L / τ * z) n (K u) (K w)) →
                ∀ (u : ℝ),
                  DPTheory.renyiDiv α ((K.comp P) u) ((K.comp Q) u) ≤
                      ENNReal.ofReal (α * c / 2 + ↑n * DPTheory.Anchored.M α (L / τ * z)) ∧
                    α * c / 2 + ↑n * DPTheory.Anchored.M α (L / τ * z) ≤
                      α / 2 * (c + ↑n * (L / τ) ^ 2 * z ^ 2 / 4)
```

### `DPTheory.Anchored.sig_range` (`theorem`, L555)

```lean
theorem DPTheory.Anchored.sig_range :
∀ (t : ℝ), DPTheory.Anchored.sig t ∈ Set.Icc 0 1
```

### `DPTheory.Anchored.sig_mono` (`theorem`, L558)

```lean
theorem DPTheory.Anchored.sig_mono :
Monotone DPTheory.Anchored.sig
```

### `DPTheory.Anchored.reject_range` (`theorem`, L571)

```lean
theorem DPTheory.Anchored.reject_range :
∀ {ι : Type} [inst : Fintype ι] [Nonempty ι] {a : ι → ℝ},
  (∀ (i : ι), a i ∈ Set.Icc 0 1) → ∀ (f : ι → ℝ), DPTheory.Anchored.reject f a ∈ Set.Icc 0 1
```

### `DPTheory.Anchored.softmax_odds` (`theorem`, L577)

```lean
theorem DPTheory.Anchored.softmax_odds :
∀ {ι : Type} [inst : Fintype ι] [Nonempty ι] {a f g : ι → ℝ},
  (∀ (i : ι), a i ∈ Set.Icc 0 1) →
    ∀ {h : ℝ},
      DPTheory.Anchored.Osc f g h →
        DPTheory.Anchored.reject f a * (1 - DPTheory.Anchored.reject g a) ≤
          Real.exp h * DPTheory.Anchored.reject g a * (1 - DPTheory.Anchored.reject f a)
```

### `DPTheory.Anchored.softmax_link` (`theorem`, L599)

```lean
theorem DPTheory.Anchored.softmax_link :
∀ {ι : Type} [inst : Fintype ι] [Nonempty ι] {a f g : ι → ℝ},
  (∀ (i : ι), a i ∈ Set.Icc 0 1) →
    ∀ {h t : ℝ},
      DPTheory.Anchored.Osc f g h →
        DPTheory.Anchored.reject g a ≤ DPTheory.Anchored.sig t →
          DPTheory.Anchored.reject f a ≤ DPTheory.Anchored.sig (t + h)
```

### `DPTheory.Anchored.binary_reject` (`theorem`, L612)

```lean
theorem DPTheory.Anchored.binary_reject :
∀ (u : ℝ),
  (DPTheory.Anchored.reject (fun i => if i = true then u else 0) fun i =>
      if i = true then 1 else 0) =
    DPTheory.Anchored.sig u
```

### `DPTheory.Anchored.token_tv` (`theorem`, L616)

```lean
theorem DPTheory.Anchored.token_tv :
∀ {ι : Type} [inst : Fintype ι] [Nonempty ι] {a f g : ι → ℝ},
  (∀ (i : ι), a i ∈ Set.Icc 0 1) →
    ∀ {h : ℝ},
      0 ≤ h →
        DPTheory.Anchored.Osc f g h →
          DPTheory.Anchored.reject f a - DPTheory.Anchored.reject g a ≤ Real.tanh (h / 4)
```

### `DPTheory.Anchored.Test.comp` (`theorem`, L644)

```lean
theorem DPTheory.Anchored.Test.comp :
∀ {f g : ℝ → ℝ}, DPTheory.Anchored.Test f → Measurable g → DPTheory.Anchored.Test fun u => f (g u)
```

### `DPTheory.Anchored.Test.norm` (`theorem`, L647)

```lean
theorem DPTheory.Anchored.Test.norm :
∀ {f : ℝ → ℝ}, DPTheory.Anchored.Test f → ∀ (u : ℝ), ‖f u‖ ≤ 1
```

### `DPTheory.Anchored.Test.int` (`theorem`, L651)

```lean
theorem DPTheory.Anchored.Test.int :
∀ {f : ℝ → ℝ},
  DPTheory.Anchored.Test f →
    ∀ (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ], MeasureTheory.Integrable f μ
```

### `DPTheory.Anchored.Test.sm` (`theorem`, L654)

```lean
theorem DPTheory.Anchored.Test.sm :
∀ {f : ℝ → ℝ},
  DPTheory.Anchored.Test f → ∀ (v : NNReal), DPTheory.Anchored.Test (DPTheory.Anchored.smooth v f)
```

### `DPTheory.Anchored.smooth_shift` (`theorem`, L661)

```lean
theorem DPTheory.Anchored.smooth_shift :
∀ {f : ℝ → ℝ},
  DPTheory.Anchored.Test f →
    ∀ (x y : ℝ) (v : NNReal),
      DPTheory.Anchored.smooth v f (x + y) = DPTheory.Anchored.smooth v (fun z => f (z + y)) x
```

### `DPTheory.Anchored.Test.density` (`theorem`, L666)

```lean
theorem DPTheory.Anchored.Test.density :
∀ {f : ℝ → ℝ},
  DPTheory.Anchored.Test f →
    ∀ (x : ℝ) (v : NNReal),
      MeasureTheory.Integrable (fun z => ProbabilityTheory.gaussianPDFReal x v z * f z)
        MeasureTheory.volume
```

### `DPTheory.Anchored.crossing` (`theorem`, L670)

```lean
theorem DPTheory.Anchored.crossing :
∀ {f g : ℝ → ℝ} {v : NNReal},
  DPTheory.Anchored.Test f →
    DPTheory.Anchored.Test g →
      v ≠ 0 →
        (∀ (a b : ℝ), f a < g a → g b < f b → b ≤ a) →
          DPTheory.Anchored.smooth v f 0 ≤ DPTheory.Anchored.smooth v g 0 →
            ∀ {d : ℝ}, 0 ≤ d → DPTheory.Anchored.smooth v f d ≤ DPTheory.Anchored.smooth v g d
```

### `DPTheory.Anchored.smooth_affine` (`theorem`, L728)

```lean
theorem DPTheory.Anchored.smooth_affine :
∀ {f : ℝ → ℝ},
  DPTheory.Anchored.Test f →
    ∀ (v V : NNReal) (m q t : ℝ),
      DPTheory.Anchored.smooth v (fun z => DPTheory.Anchored.smooth V f (q * z + t)) m =
        DPTheory.Anchored.smooth (NNReal.mk (q ^ 2) ⋯ * v + V) f (q * m + t)
```

### `DPTheory.Anchored.sig_test` (`theorem`, L739)

```lean
theorem DPTheory.Anchored.sig_test :
DPTheory.Anchored.Test DPTheory.Anchored.sig
```

### `DPTheory.Anchored.smooth_mono` (`theorem`, L741)

```lean
theorem DPTheory.Anchored.smooth_mono :
∀ (v : NNReal), Monotone (DPTheory.Anchored.smooth v DPTheory.Anchored.sig)
```

### `DPTheory.Anchored.orient` (`theorem`, L747)

```lean
theorem DPTheory.Anchored.orient :
∀ {f : ℝ → ℝ},
  DPTheory.Anchored.Test f →
    ∀ {s : ℝ},
      |s| = 1 →
        ∀ (u d : ℝ) (v : NNReal),
          DPTheory.Anchored.smooth v (fun z => f (s * z + u)) d =
            DPTheory.Anchored.smooth v f (s * d + u)
```

### `DPTheory.Anchored.smoothing` (`theorem`, L760)

```lean
theorem DPTheory.Anchored.smoothing :
∀ {f : ℝ → ℝ} {v : NNReal} {b : ℝ} {V : NNReal},
  v ≠ 0 →
    DPTheory.Anchored.Test f →
      DPTheory.Anchored.Linked f (DPTheory.Anchored.smooth V DPTheory.Anchored.sig) b →
        DPTheory.Anchored.Linked (DPTheory.Anchored.smooth v f)
          (DPTheory.Anchored.smooth (NNReal.mk (b ^ 2) ⋯ * v + V) DPTheory.Anchored.sig) b
```

### `DPTheory.Anchored.backward` (`theorem`, L802)

```lean
theorem DPTheory.Anchored.backward :
∀ {f : ℝ → ℝ},
  DPTheory.Anchored.Test f →
    ∀ {b : ℝ},
      0 ≤ b →
        DPTheory.Anchored.Linked f DPTheory.Anchored.sig b →
          ∀ (s : List DPTheory.Anchored.Common),
            DPTheory.Anchored.Test (DPTheory.Anchored.back f s) ∧
              DPTheory.Anchored.Linked (DPTheory.Anchored.back f s)
                (DPTheory.Anchored.smooth (NNReal.mk (b ^ 2) ⋯ * DPTheory.Anchored.variance s)
                  DPTheory.Anchored.sig)
                b
```

### `DPTheory.Anchored.token_envelope` (`theorem`, L815)

```lean
theorem DPTheory.Anchored.token_envelope :
∀ {ι : Type} [inst : Fintype ι] [Nonempty ι] {a : ι → ℝ},
  (∀ (i : ι), a i ∈ Set.Icc 0 1) →
    ∀ (logits : ℝ → ι → ℝ),
      (∀ (i : ι), Measurable fun u => logits u i) →
        ∀ {b : ℝ},
          0 ≤ b →
            (∀ (u w : ℝ), DPTheory.Anchored.Osc (logits u) (logits w) (b * |u - w|)) →
              ∀ (s : List DPTheory.Anchored.Common),
                DPTheory.Anchored.Linked
                  (DPTheory.Anchored.back (fun u => DPTheory.Anchored.reject (logits u) a) s)
                  (DPTheory.Anchored.smooth (NNReal.mk (b ^ 2) ⋯ * DPTheory.Anchored.variance s)
                    DPTheory.Anchored.sig)
                  b
```

### `DPTheory.Anchored.token_sharp` (`theorem`, L827)

```lean
theorem DPTheory.Anchored.token_sharp :
∀ (s : List DPTheory.Anchored.Common) (b t u : ℝ),
  DPTheory.Anchored.back
      (fun x =>
        DPTheory.Anchored.reject (fun i => if i = true then b * x + t else 0) fun i =>
          if i = true then 1 else 0)
      (List.map (fun i => { var := i.var, pos := ⋯, map := id, meas := ⋯, lip := ⋯ }) s) u =
    DPTheory.Anchored.smooth (NNReal.mk (b ^ 2) ⋯ * DPTheory.Anchored.variance s)
      DPTheory.Anchored.sig (b * u + t)
```

### `DPTheory.Anchored.intercept` (`theorem`, L841)

```lean
theorem DPTheory.Anchored.intercept :
∀ (v : NNReal) {u : ℝ},
  u ∈ Set.Ioo 0 1 → ∃ t, DPTheory.Anchored.smooth v DPTheory.Anchored.sig t = u
```

### `DPTheory.Anchored.token_hockey` (`theorem`, L881)

```lean
theorem DPTheory.Anchored.token_hockey :
∀ {f : ℝ → ℝ} {v : NNReal} {b D t ε : ℝ},
  DPTheory.Anchored.Linked f (DPTheory.Anchored.smooth v DPTheory.Anchored.sig) b →
    f 0 = DPTheory.Anchored.smooth v DPTheory.Anchored.sig t →
      0 ≤ D →
        f D - Real.exp ε * f 0 ≤
          DPTheory.Anchored.smooth v DPTheory.Anchored.sig (t + b * D) -
            Real.exp ε * DPTheory.Anchored.smooth v DPTheory.Anchored.sig t
```

### `DPTheory.Anchored.cut_test` (`theorem`, L892)

```lean
theorem DPTheory.Anchored.cut_test :
DPTheory.Anchored.Test DPTheory.Anchored.cut
```

### `DPTheory.Anchored.dom_zero` (`theorem`, L903)

```lean
theorem DPTheory.Anchored.dom_zero :
∀ {a : ℝ}, a ∈ Set.Icc 0 1 → DPTheory.Anchored.Dom 0 a a
```

### `DPTheory.Anchored.dom_average` (`theorem`, L913)

```lean
theorem DPTheory.Anchored.dom_average :
∀ {f g : ℝ → ℝ},
  DPTheory.Anchored.Test f →
    DPTheory.Anchored.Test g →
      ∀ {C : NNReal},
        (∀ (z : ℝ), DPTheory.Anchored.Dom C (f z) (g z)) →
          ∀ (v : NNReal),
            DPTheory.Anchored.Dom C (DPTheory.Anchored.smooth v f 0)
              (DPTheory.Anchored.smooth v g 0)
```

### `DPTheory.Anchored.gaussian_price` (`theorem`, L921)

```lean
theorem DPTheory.Anchored.gaussian_price :
∀ {v : NNReal} (a z t H : ℝ),
  v ≠ 0 →
    ProbabilityTheory.gaussianPDFReal a v z * Real.exp (-(a / ↑v * z + t) - H / 2) =
      Real.exp (-t - (a ^ 2 / ↑v + H) / 2) * ProbabilityTheory.gaussianPDFReal 0 v z
```

### `DPTheory.Anchored.dom_shift` (`theorem`, L929)

```lean
theorem DPTheory.Anchored.dom_shift :
∀ {f g : ℝ → ℝ} {v : NNReal},
  DPTheory.Anchored.Test f →
    DPTheory.Anchored.Test g →
      ∀ {C : NNReal},
        (∀ (z : ℝ), DPTheory.Anchored.Dom C (f z) (g z)) →
          v ≠ 0 →
            ∀ (a : ℝ),
              DPTheory.Anchored.Dom (NNReal.mk ((a / ↑v) ^ 2) ⋯ * v + C)
                (DPTheory.Anchored.smooth v f a) (DPTheory.Anchored.smooth v g 0)
```

### `DPTheory.Anchored.dom_step` (`theorem`, L963)

```lean
theorem DPTheory.Anchored.dom_step :
∀ {f g : ℝ → ℝ} {v : NNReal},
  DPTheory.Anchored.Test f →
    DPTheory.Anchored.Test g →
      ∀ {C : NNReal} {y m n a : ℝ},
        (∀ (r s : ℝ), |r - s| ≤ y → DPTheory.Anchored.Dom C (f r) (g s)) →
          v ≠ 0 →
            0 ≤ a →
              0 ≤ y →
                |m - n| ≤ a + y →
                  ∃ V,
                    ↑V = a ^ 2 / ↑v + ↑C ∧
                      DPTheory.Anchored.Dom V (DPTheory.Anchored.smooth v f m)
                        (DPTheory.Anchored.smooth v g n)
```

### `DPTheory.Anchored.Test.observeTest` (`theorem`, L1001)

```lean
theorem DPTheory.Anchored.Test.observeTest :
∀ {f : ℝ → ℝ},
  DPTheory.Anchored.Test f →
    ∀ (P : ProbabilityTheory.Kernel ℝ ℝ) [ProbabilityTheory.IsMarkovKernel P],
      DPTheory.Anchored.Test (DPTheory.Anchored.observe P f)
```

### `DPTheory.Anchored.gaussian_testing` (`theorem`, L1008)

```lean
theorem DPTheory.Anchored.gaussian_testing :
∀ {l : List DPTheory.Anchored.Step} {x c : ℝ} {P Q : ProbabilityTheory.Kernel ℝ ℝ} {f : ℝ → ℝ},
  DPTheory.Anchored.Chain l P Q →
    DPTheory.Anchored.Pay l x 0 c →
      DPTheory.Anchored.Test f →
        ∀ {u w : ℝ},
          |u - w| ≤ x →
            DPTheory.Anchored.Dom c.toNNReal (DPTheory.Anchored.observe P f u)
              (DPTheory.Anchored.observe Q f w)
```

### `DPTheory.Anchored.gaussian_power` (`theorem`, L1029)

```lean
theorem DPTheory.Anchored.gaussian_power :
∀ {l : List DPTheory.Anchored.Step} {H : ℝ} {P Q : ProbabilityTheory.Kernel ℝ ℝ} {f : ℝ → ℝ},
  DPTheory.Anchored.Chain l P Q →
    DPTheory.Anchored.Polygon l 0 0 H →
      DPTheory.Anchored.Test f →
        ∀ (u t : ℝ),
          DPTheory.Anchored.observe Q f u ≤
              DPTheory.Anchored.smooth H.toNNReal DPTheory.Anchored.cut t →
            DPTheory.Anchored.observe P f u ≤
              DPTheory.Anchored.smooth H.toNNReal DPTheory.Anchored.cut (H + t)
```

### `DPTheory.Anchored.gaussian_attained` (`theorem`, L1036)

```lean
theorem DPTheory.Anchored.gaussian_attained :
∀ {l : List DPTheory.Anchored.Step} {H : ℝ},
  DPTheory.Anchored.Polygon l 0 0 H →
    ∃ A B,
      DPTheory.Anchored.Chain l A B ∧
        ∀ (t : ℝ),
          ∃ f,
            DPTheory.Anchored.Test f ∧
              DPTheory.Anchored.observe A f 0 =
                  DPTheory.Anchored.smooth H.toNNReal DPTheory.Anchored.cut (H + t) ∧
                DPTheory.Anchored.observe B f 0 =
                  DPTheory.Anchored.smooth H.toNNReal DPTheory.Anchored.cut t
```

### `DPTheory.Anchored.sig_deriv` (`theorem`, L1060)

```lean
theorem DPTheory.Anchored.sig_deriv :
∀ (u : ℝ),
  HasDerivAt DPTheory.Anchored.sig (DPTheory.Anchored.sig u * (1 - DPTheory.Anchored.sig u)) u
```

### `DPTheory.Anchored.kl_deriv` (`theorem`, L1065)

```lean
theorem DPTheory.Anchored.kl_deriv :
∀ (u : ℝ), HasDerivAt DPTheory.Anchored.binaryKL (DPTheory.Anchored.score u) u
```

### `DPTheory.Anchored.score_deriv` (`theorem`, L1071)

```lean
theorem DPTheory.Anchored.score_deriv :
∀ (u : ℝ), HasDerivAt DPTheory.Anchored.score (DPTheory.Anchored.curvature u) u
```

### `DPTheory.Anchored.kl_path_limit` (`theorem`, L1099)

```lean
theorem DPTheory.Anchored.kl_path_limit :
∀ (η lam β : ℝ) (l : List ℝ),
  Filter.Tendsto (fun e => (DPTheory.Anchored.path (DPTheory.Anchored.tilted η lam β) l e - 2) / e)
    (nhdsWithin 0 (Set.Ioi 0))
    (nhds (DPTheory.Anchored.linearPath (1 - η * (lam + β * DPTheory.Anchored.curvature 2)) l))
```

### `DPTheory.Anchored.curvature_threshold` (`theorem`, L1120)

```lean
theorem DPTheory.Anchored.curvature_threshold :
∀ {η β : ℝ},
  0 < η →
    0 < β →
      ∀ (lam : ℝ),
        0 < -β * DPTheory.Anchored.curvature 2 ∧
          (1 < 1 - η * (lam + β * DPTheory.Anchored.curvature 2) ↔
              lam < -β * DPTheory.Anchored.curvature 2) ∧
            (1 = 1 - η * (lam + β * DPTheory.Anchored.curvature 2) ↔
              lam = -β * DPTheory.Anchored.curvature 2)
```

### `DPTheory.Anchored.split_payment` (`theorem`, L1136)

```lean
theorem DPTheory.Anchored.split_payment :
∀ {l : List DPTheory.Anchored.Step} {x c : ℝ} (i : DPTheory.Anchored.Step),
  0 ≤ x →
    DPTheory.Anchored.Pay (l ++ [i]) x 0 c →
      ∃ z k, DPTheory.Anchored.Pay l x z k ∧ 0 ≤ z ∧ c = k + (z + i.d) ^ 2 / ↑i.v
```

### `DPTheory.Anchored.extended_api` (`theorem`, L1154)

```lean
theorem DPTheory.Anchored.extended_api :
∀ {l : List DPTheory.Anchored.Step} {H : ℝ} {P Q : ProbabilityTheory.Kernel ℝ ℝ} {α : ℝ} {Ω : Type}
  [inst : MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω] {ι : Type} [inst_2 : Fintype ι]
  [Nonempty ι] [inst_4 : MeasurableSpace ι] [MeasurableSingletonClass ι] {n : ℕ} {L τ : ℝ}
  (hn : 0 < n) (ht : 0 < τ) (hL : 0 < L),
  DPTheory.Anchored.Chain l P Q →
    1 < α →
      ∀ (K : ProbabilityTheory.Kernel ℝ Ω) [ProbabilityTheory.IsMarkovKernel K],
        (∀ (z : ℝ),
            0 ≤ z →
              ∀ (u w : ℝ), |u - w| ≤ z → DPTheory.Anchored.Draw ι Ω (L / τ * z) n (K u) (K w)) →
          DPTheory.Anchored.Polygon (l ++ [DPTheory.Anchored.virtual n (L / τ) hn ⋯]) 0 0 H →
            ∀ (u : ℝ),
              DPTheory.renyiDiv α ((K.comp P) u) ((K.comp Q) u) ≤ ENNReal.ofReal (α * H / 2)
```

### `DPTheory.Anchored.scale_payment` (`theorem`, L1174)

```lean
theorem DPTheory.Anchored.scale_payment :
∀ {l : List DPTheory.Anchored.Step} {x z c : ℝ},
  DPTheory.Anchored.Pay l x z c →
    ∀ {t : ℝ},
      t ∈ Set.Icc 0 1 →
        ∀ {u : ℝ},
          t * x ≤ u →
            DPTheory.Anchored.Pay l u (u - t * x + (1 - t) * DPTheory.Anchored.signal l + t * z)
              (t ^ 2 * c)
```

### `DPTheory.Anchored.pay_append` (`theorem`, L1190)

```lean
theorem DPTheory.Anchored.pay_append :
∀ {l : List DPTheory.Anchored.Step} {x z c : ℝ} {i : DPTheory.Anchored.Step},
  DPTheory.Anchored.Pay l x z c →
    0 ≤ z → i.d = 0 → DPTheory.Anchored.Pay (l ++ [i]) x 0 (c + z ^ 2 / ↑i.v)
```

### `DPTheory.Anchored.strict_improvement` (`theorem`, L1200)

```lean
theorem DPTheory.Anchored.strict_improvement :
∀ {l : List DPTheory.Anchored.Step} {H : ℝ} {i : DPTheory.Anchored.Step} {G : ℝ},
  i.d = 0 →
    DPTheory.Anchored.Polygon l 0 0 H →
      0 < H →
        DPTheory.Anchored.Polygon (l ++ [i]) 0 0 G →
          G ≤ H * DPTheory.Anchored.signal l ^ 2 / (H * ↑i.v + DPTheory.Anchored.signal l ^ 2) ∧
            G < H
```

### `DPTheory.Anchored.binary_positive` (`theorem`, L1251)

```lean
theorem DPTheory.Anchored.binary_positive :
∀ {α : ℝ}, 1 < α → ∀ {h : ℝ}, 0 < h → 0 < DPTheory.Anchored.binaryCost α h (1 / 2)
```

### `DPTheory.Anchored.M_exact` (`theorem`, L1268)

```lean
theorem DPTheory.Anchored.M_exact :
∀ {α : ℝ},
  1 < α →
    ∀ {h : ℝ},
      0 < h →
        DPTheory.Anchored.star α h ∈ Set.Ioo 0 1 ∧
          DPTheory.Anchored.M α h = DPTheory.Anchored.binaryCost α h (DPTheory.Anchored.star α h)
```

### `DPTheory.Anchored.M_zero` (`theorem`, L1304)

```lean
theorem DPTheory.Anchored.M_zero :
∀ {α : ℝ}, 1 < α → DPTheory.Anchored.M α 0 = 0
```

### `DPTheory.Anchored.raw_pay` (`theorem`, L1314)

```lean
theorem DPTheory.Anchored.raw_pay :
∀ (l : List DPTheory.Anchored.Step), DPTheory.Anchored.Pay l 0 0 (DPTheory.Anchored.transcript l)
```

### `DPTheory.Anchored.raw_ordered` (`theorem`, L1319)

```lean
theorem DPTheory.Anchored.raw_ordered :
∀ {l : List DPTheory.Anchored.Step} {x p H : ℝ},
  DPTheory.Anchored.Polygon l x p H →
    x = 0 → H = DPTheory.Anchored.transcript l → DPTheory.Anchored.Ordered l p
```

### `DPTheory.Anchored.ordered_raw` (`theorem`, L1339)

```lean
theorem DPTheory.Anchored.ordered_raw :
∀ {p : ℝ} (l : List DPTheory.Anchored.Step),
  0 ≤ p →
    DPTheory.Anchored.Ordered l p → DPTheory.Anchored.Polygon l 0 p (DPTheory.Anchored.transcript l)
```

### `DPTheory.Anchored.transcript_equality` (`theorem`, L1350)

```lean
theorem DPTheory.Anchored.transcript_equality :
∀ {l : List DPTheory.Anchored.Step} {H : ℝ},
  DPTheory.Anchored.Polygon l 0 0 H →
    (H = DPTheory.Anchored.transcript l ↔ DPTheory.Anchored.Ordered l 0)
```

### `DPTheory.Anchored.terminal_rescaling` (`theorem`, L1354)

```lean
theorem DPTheory.Anchored.terminal_rescaling :
∀ {f g : ℝ → ℝ} {w r s : ℝ},
  0 < w →
    0 < r →
      (∀ (a b : ℝ), |f a - g b| ≤ r * |a - b| + s) →
        ∀ (a b : ℝ), |w * f (a / (w * r)) - w * g (b / (w * r))| ≤ |a - b| + w * s
```

### `DPTheory.Anchored.integral_strict` (`theorem`, L1364)

```lean
theorem DPTheory.Anchored.integral_strict :
∀ {μ : MeasureTheory.Measure ℝ} [NeZero μ] {F G : ℝ → ℝ},
  MeasureTheory.Integrable F μ →
    MeasureTheory.Integrable G μ →
      (∀ᵐ (z : ℝ) ∂μ, F z < G z) → ∫ (z : ℝ), F z ∂μ < ∫ (z : ℝ), G z ∂μ
```

### `DPTheory.Anchored.strict_gaussian` (`theorem`, L1375)

```lean
theorem DPTheory.Anchored.strict_gaussian :
∀ {f : ℝ → ℝ} {v : NNReal} {D k : ℝ},
  0 < D →
    v ≠ 0 →
      DPTheory.Anchored.Test f →
        (∀ (u : ℝ), f u ∈ Set.Ioo 0 1) →
          DPTheory.Anchored.smooth v f 0 ≤ DPTheory.Anchored.smooth v DPTheory.Anchored.cut k →
            DPTheory.Anchored.smooth v f D <
              DPTheory.Anchored.smooth v DPTheory.Anchored.cut (D + k)
```

### `DPTheory.Anchored.token_strict` (`theorem`, L1420)

```lean
theorem DPTheory.Anchored.token_strict :
∀ {v : NNReal} {D b k t : ℝ},
  0 < D →
    v ≠ 0 →
      DPTheory.Anchored.smooth (NNReal.mk (b ^ 2) ⋯ * v) DPTheory.Anchored.sig t ≤
          DPTheory.Anchored.smooth v DPTheory.Anchored.cut k →
        DPTheory.Anchored.smooth (NNReal.mk (b ^ 2) ⋯ * v) DPTheory.Anchored.sig (t + b * D) <
          DPTheory.Anchored.smooth v DPTheory.Anchored.cut (D + k)
```

### `DPTheory.Anchored.binary_osc` (`theorem`, L1431)

```lean
theorem DPTheory.Anchored.binary_osc :
∀ {b : ℝ},
  0 ≤ b →
    ∀ (t u w : ℝ),
      DPTheory.Anchored.Osc (fun i => if i = true then b * u + t else 0)
        (fun i => if i = true then b * w + t else 0) (b * |u - w|)
```

### `DPTheory.Anchored.pointwise_attainment` (`theorem`, L1439)

```lean
theorem DPTheory.Anchored.pointwise_attainment :
∀ (s : List DPTheory.Anchored.Common) (b : ℝ),
  0 ≤ b →
    ∀ {u : ℝ},
      u ∈ Set.Ioo 0 1 →
        ∃ t,
          (∀ (x y : ℝ),
              DPTheory.Anchored.Osc (fun i => if i = true then b * x + t else 0)
                (fun i => if i = true then b * y + t else 0) (b * |x - y|)) ∧
            DPTheory.Anchored.smooth (NNReal.mk (b ^ 2) ⋯ * DPTheory.Anchored.variance s)
                  DPTheory.Anchored.sig t =
                u ∧
              ∀ (D : ℝ),
                DPTheory.Anchored.back
                    (fun x =>
                      DPTheory.Anchored.reject (fun i => if i = true then b * x + t else 0) fun i =>
                        if i = true then 1 else 0)
                    (List.map (fun i => { var := i.var, pos := ⋯, map := id, meas := ⋯, lip := ⋯ })
                      s)
                    D =
                  DPTheory.Anchored.smooth (NNReal.mk (b ^ 2) ⋯ * DPTheory.Anchored.variance s)
                    DPTheory.Anchored.sig (t + b * D)
```

### `DPTheory.Anchored.Draw.mono` (`theorem`, L1452)

```lean
theorem DPTheory.Anchored.Draw.mono :
∀ {Ω : Type} [inst : MeasurableSpace Ω] {ι : Type} [inst_1 : Fintype ι] [inst_2 : MeasurableSpace ι]
  {n : ℕ} {h h' : ℝ} {U V : MeasureTheory.Measure Ω},
  DPTheory.Anchored.Draw ι Ω h n U V → h ≤ h' → DPTheory.Anchored.Draw ι Ω h' n U V
```

### `DPTheory.Anchored.api_schedule` (`theorem`, L1459)

```lean
theorem DPTheory.Anchored.api_schedule :
∀ {l : List DPTheory.Anchored.Step} {P Q : ProbabilityTheory.Kernel ℝ ℝ} {α : ℝ} {Ω : Type}
  [inst : MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω] {ι : Type} [inst_2 : Fintype ι]
  [Nonempty ι] [inst_4 : MeasurableSpace ι] [MeasurableSingletonClass ι] {n : ℕ} {L τ : ℝ}
  (hn : 0 < n) (ht : 0 < τ) (hL : 0 < L),
  DPTheory.Anchored.Chain l P Q →
    1 < α →
      ∀ (K : ProbabilityTheory.Kernel ℝ Ω) [ProbabilityTheory.IsMarkovKernel K],
        (∀ (u w : ℝ), DPTheory.Anchored.Draw ι Ω (L / τ * |u - w|) n (K u) (K w)) →
          ∀ (u : ℝ),
            ∃ G,
              DPTheory.Anchored.Polygon (l ++ [DPTheory.Anchored.virtual n (L / τ) hn ⋯]) 0 0 G ∧
                DPTheory.renyiDiv α ((K.comp P) u) ((K.comp Q) u) ≤ ENNReal.ofReal (α * G / 2) ∧
                  ∀ (H : ℝ), DPTheory.Anchored.Polygon l 0 0 H → 0 < H → G < H
```

### `DPTheory.Anchored.shifted_binary` (`theorem`, L1496)

```lean
theorem DPTheory.Anchored.shifted_binary :
∀ (a : ℝ), DPTheory.Anchored.Binary fun z => DPTheory.Anchored.sig (z + a)
```

### `DPTheory.Anchored.tangent` (`theorem`, L1504)

```lean
theorem DPTheory.Anchored.tangent :
∀ {f : ℝ → ℝ},
  DPTheory.Anchored.Binary f →
    ∀ (z t : ℝ) {d : ℝ},
      0 ≤ d →
        (1 + (Real.exp d - 1) * DPTheory.Anchored.sig (z + t)) ^ 2 *
            (f (z + d) - DPTheory.Anchored.sig (z + d + t)) ≤
          Real.exp d * (f z - DPTheory.Anchored.sig (z + t))
```

### `DPTheory.Anchored.mix_power` (`theorem`, L1515)

```lean
theorem DPTheory.Anchored.mix_power :
∀ {f g : ℝ → ℝ} {v : NNReal},
  DPTheory.Anchored.Binary f →
    DPTheory.Anchored.Binary g →
      ∀ {d w t : ℝ},
        0 ≤ d →
          w ∈ Set.Icc 0 1 →
            w * DPTheory.Anchored.smooth v f 0 + (1 - w) * DPTheory.Anchored.smooth v g 0 ≤
                DPTheory.Anchored.smooth v DPTheory.Anchored.sig t →
              w * DPTheory.Anchored.smooth v f d + (1 - w) * DPTheory.Anchored.smooth v g d ≤
                DPTheory.Anchored.smooth v DPTheory.Anchored.sig (t + d)
```

### `DPTheory.Anchored.link_interior` (`theorem`, L1552)

```lean
theorem DPTheory.Anchored.link_interior :
∀ (v : NNReal) (t : ℝ), DPTheory.Anchored.smooth v DPTheory.Anchored.sig t ∈ Set.Ioo 0 1
```

### `DPTheory.Anchored.zero_binary` (`theorem`, L1560)

```lean
theorem DPTheory.Anchored.zero_binary :
DPTheory.Anchored.Binary fun x => 0
```

### `DPTheory.Anchored.one_binary` (`theorem`, L1563)

```lean
theorem DPTheory.Anchored.one_binary :
DPTheory.Anchored.Binary fun x => 1
```

### `DPTheory.Anchored.support` (`theorem`, L1566)

```lean
theorem DPTheory.Anchored.support :
∀ (v : NNReal) (t : ℝ) {d : ℝ},
  0 ≤ d →
    ∃ k,
      0 ≤ k ∧
        ∀ (f : ℝ → ℝ),
          DPTheory.Anchored.Binary f →
            DPTheory.Anchored.smooth v f d -
                DPTheory.Anchored.smooth v DPTheory.Anchored.sig (t + d) ≤
              k *
                (DPTheory.Anchored.smooth v f 0 -
                  DPTheory.Anchored.smooth v DPTheory.Anchored.sig t)
```

### `DPTheory.Anchored.conditional_binary` (`theorem`, L1602)

```lean
theorem DPTheory.Anchored.conditional_binary :
∀ {v : NNReal} {a b d : ℝ},
  a ∈ Set.Icc 0 1 →
    b ∈ Set.Icc 0 1 →
      (∀ (t : ℝ),
          a ≤ DPTheory.Anchored.smooth v DPTheory.Anchored.sig t →
            b ≤ DPTheory.Anchored.smooth v DPTheory.Anchored.sig (t + d)) →
        ∃ f,
          DPTheory.Anchored.Binary f ∧
            DPTheory.Anchored.smooth v f 0 = a ∧ b ≤ DPTheory.Anchored.smooth v f d
```

### `DPTheory.Anchored.average_token` (`theorem`, L1623)

```lean
theorem DPTheory.Anchored.average_token :
∀ {v : NNReal} {X : Type} [inst : MeasurableSpace X] {μ : MeasureTheory.Measure X}
  [MeasureTheory.IsProbabilityMeasure μ] {a b : X → ℝ},
  Measurable a →
    Measurable b →
      (∀ (x : X), a x ∈ Set.Icc 0 1) →
        (∀ (x : X), b x ∈ Set.Icc 0 1) →
          ∀ {d t : ℝ},
            0 ≤ d →
              (∀ (x : X) (s : ℝ),
                  a x ≤ DPTheory.Anchored.smooth v DPTheory.Anchored.sig s →
                    b x ≤ DPTheory.Anchored.smooth v DPTheory.Anchored.sig (s + d)) →
                ∫ (x : X), a x ∂μ ≤ DPTheory.Anchored.smooth v DPTheory.Anchored.sig t →
                  ∫ (x : X), b x ∂μ ≤ DPTheory.Anchored.smooth v DPTheory.Anchored.sig (t + d)
```

### `DPTheory.Anchored.one_token` (`theorem`, L1646)

```lean
theorem DPTheory.Anchored.one_token :
∀ {X ι : Type} [inst : MeasurableSpace X] {μ : MeasureTheory.Measure X}
  [MeasureTheory.IsProbabilityMeasure μ] [inst_2 : Fintype ι] [Nonempty ι] {a : ι → ℝ},
  (∀ (i : ι), a i ∈ Set.Icc 0 1) →
    ∀ (logits : ℝ → ι → ℝ),
      (∀ (i : ι), Measurable fun u => logits u i) →
        ∀ {L τ D t : ℝ},
          0 ≤ L →
            0 < τ →
              0 ≤ D →
                (∀ (u w : ℝ), DPTheory.Anchored.Osc (logits u) (logits w) (L * |u - w|)) →
                  ∀ (s : List DPTheory.Anchored.Common) (m n : X → ℝ),
                    Measurable m →
                      Measurable n →
                        (∀ (x : X), |m x - n x| ≤ D) →
                          have b := L / τ;
                          have V := NNReal.mk (b ^ 2) ⋯ * DPTheory.Anchored.variance s;
                          have F :=
                            DPTheory.Anchored.back
                              (fun u => DPTheory.Anchored.reject (fun i => logits u i / τ) a) s;
                          ∫ (x : X), F (n x) ∂μ ≤
                              DPTheory.Anchored.smooth V DPTheory.Anchored.sig t →
                            ∫ (x : X), F (m x) ∂μ ≤
                              DPTheory.Anchored.smooth V DPTheory.Anchored.sig (t + b * D)
```

## 3. Compiled Non-Vacuity Witnesses (2)

### `DPTheory.Anchored.affine_witness` (`theorem`, L272)

```lean
theorem DPTheory.Anchored.affine_witness :
∀ {l : List DPTheory.Anchored.Step} {x p H : ℝ},
  DPTheory.Anchored.Polygon l x p H →
    ∃ A B t V,
      DPTheory.Anchored.Chain l A B ∧
        ↑V = H ∧
          (∀ (u : ℝ),
              MeasureTheory.Measure.map (fun x => t * x) (A u) =
                ProbabilityTheory.gaussianReal (p * u + (H - p * x)) V) ∧
            ∀ (u : ℝ),
              MeasureTheory.Measure.map (fun x => t * x) (B u) =
                ProbabilityTheory.gaussianReal (p * u + 0) V
```

### `DPTheory.Anchored.concrete` (`theorem`, L1227)

```lean
theorem DPTheory.Anchored.concrete :
DPTheory.Anchored.Polygon [DPTheory.Anchored.visit, DPTheory.Anchored.quiet] 0 0 (1 / 2) ∧
  DPTheory.Anchored.Polygon [DPTheory.Anchored.quiet, DPTheory.Anchored.visit] 0 0 1 ∧
    DPTheory.Anchored.transcript [DPTheory.Anchored.visit, DPTheory.Anchored.quiet] = 1
```

## 4. Negative-Control / Anti-Gaming Theorems (2)

### `DPTheory.Anchored.kl_obstruction` (`theorem`, L1077)

```lean
theorem DPTheory.Anchored.kl_obstruction :
deriv (deriv DPTheory.Anchored.binaryKL) 2 = DPTheory.Anchored.curvature 2 ∧
  DPTheory.Anchored.curvature 2 < 0
```

### `DPTheory.Anchored.repeated_control` (`theorem`, L1471)

```lean
theorem DPTheory.Anchored.repeated_control :
∀ (n : ℕ),
  DPTheory.Anchored.Polygon (List.replicate n DPTheory.Anchored.visit) 0 0 ↑n ∧
    DPTheory.Anchored.transcript (List.replicate n DPTheory.Anchored.visit) = ↑n
```

## 5. Index of Remaining Public Declarations (0)

_None._
