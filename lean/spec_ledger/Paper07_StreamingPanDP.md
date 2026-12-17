# Kernel SpecAudit Ledger: `Paper07_StreamingPanDP.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/Paper07_StreamingPanDP.lean` |
| Module | `DPTheory.Papers.Paper07_StreamingPanDP` |
| SHA-256 | `878456c563560a25530c8b7c351e385be73a4a756c915e8ab4b2b0f0821b6153` |
| Line Count | 11,220 |
| Total Local Kernel Declarations | 1,217 |
| User-Visible Declarations | 348 (321 public, 27 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 2 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 0 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 2 |
| Headline Transitive Local Defs Included | 112 / 112 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 4 |
| Negative-Control / Anti-Gaming Theorems | 4 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (112)

### `DPTheory.Papers.Paper07.EventStream` (`abbrev`, L172)

```lean
abbrev DPTheory.Papers.Paper07.EventStream :
Type u_1 → Type u_1
:=
fun X => List X
```

### `DPTheory.Papers.Paper07.EventSubstAdj` (`def`, L175)

```lean
def DPTheory.Papers.Paper07.EventSubstAdj :
{X : Type u_1} →
  DPTheory.Papers.Paper07.EventStream X → DPTheory.Papers.Paper07.EventStream X → Prop
:=
fun {X} σ σ' => List.length σ = List.length σ' ∧ ∃ t, ∀ (i : ℕ), i ≠ t → σ[i]? = σ'[i]?
```

### `DPTheory.Papers.Paper07.EventAddRemoveAdj` (`def`, L212)

```lean
def DPTheory.Papers.Paper07.EventAddRemoveAdj :
{X : Type u_1} →
  DPTheory.Papers.Paper07.EventStream X → DPTheory.Papers.Paper07.EventStream X → Prop
:=
fun {X} σ σ' =>
  σ = σ' ∨ (∃ l r x, σ = l ++ [x] ++ r ∧ σ' = l ++ r) ∨ ∃ l r x, σ' = l ++ [x] ++ r ∧ σ = l ++ r
```

### `DPTheory.Papers.Paper07.EventAdj` (`def`, L229)

```lean
def DPTheory.Papers.Paper07.EventAdj :
{X : Type u_1} →
  DPTheory.Papers.Paper07.EventStream X → DPTheory.Papers.Paper07.EventStream X → Prop
:=
fun {X} σ σ' =>
  DPTheory.Papers.Paper07.EventSubstAdj σ σ' ∨ DPTheory.Papers.Paper07.EventAddRemoveAdj σ σ'
```

### `DPTheory.Papers.Paper07.UserStream` (`abbrev`, L241)

```lean
abbrev DPTheory.Papers.Paper07.UserStream :
Type u_1 → Type u_2 → Type (max u_2 u_1)
:=
fun U X => List (U × X)
```

### `DPTheory.Papers.Paper07.BoundedUserStream` (`abbrev`, L244)

```lean
abbrev DPTheory.Papers.Paper07.BoundedUserStream :
Type u_1 → Type u_2 → ℕ → Type (max 0 u_1 u_2)
:=
fun U X T => { σ // List.length σ ≤ T }
```

### `DPTheory.Papers.Paper07.removeUser` (`def`, L247)

```lean
def DPTheory.Papers.Paper07.removeUser :
{U : Type u_1} →
  {X : Type u_2} →
    [DecidableEq U] →
      U → DPTheory.Papers.Paper07.UserStream U X → DPTheory.Papers.Paper07.UserStream U X
:=
fun {U} {X} [DecidableEq U] u σ => List.filter (fun p => decide (p.1 ≠ u)) σ
```

### `DPTheory.Papers.Paper07.UserAddRemoveAdj` (`def`, L255)

```lean
def DPTheory.Papers.Paper07.UserAddRemoveAdj :
{U : Type u_1} →
  {X : Type u_2} →
    [DecidableEq U] →
      DPTheory.Papers.Paper07.UserStream U X → DPTheory.Papers.Paper07.UserStream U X → Prop
:=
fun {U} {X} [DecidableEq U] σ σ' =>
  σ = σ' ∨
    (∃ u, σ' = DPTheory.Papers.Paper07.removeUser u σ) ∨
      ∃ u, σ = DPTheory.Papers.Paper07.removeUser u σ'
```

### `DPTheory.Papers.Paper07.BoundedUserAdj` (`def`, L274)

```lean
def DPTheory.Papers.Paper07.BoundedUserAdj :
{U : Type u_1} →
  {X : Type u_2} →
    [DecidableEq U] →
      (T : ℕ) →
        DPTheory.Papers.Paper07.BoundedUserStream U X T →
          DPTheory.Papers.Paper07.BoundedUserStream U X T → Prop
:=
fun {U} {X} [DecidableEq U] T σ σ' => DPTheory.Papers.Paper07.UserAddRemoveAdj ↑σ ↑σ'
```

### `DPTheory.Papers.Paper07.removeUsers` (`def`, L288)

```lean
def DPTheory.Papers.Paper07.removeUsers :
{U : Type u_1} →
  {X : Type u_2} →
    [DecidableEq U] →
      List U → DPTheory.Papers.Paper07.UserStream U X → DPTheory.Papers.Paper07.UserStream U X
:=
fun {U} {X} [DecidableEq U] us σ =>
  List.foldl (fun acc u => DPTheory.Papers.Paper07.removeUser u acc) σ us
```

### `DPTheory.Papers.Paper07.OnePerUser` (`def`, L334)

```lean
def DPTheory.Papers.Paper07.OnePerUser :
{U : Type u_1} → {X : Type u_2} → DPTheory.Papers.Paper07.UserStream U X → Prop
:=
fun {U} {X} σ => (List.map Prod.fst σ).Nodup
```

### `DPTheory.Papers.Paper07.MultiPassStreamingAlg` (`structure`, L349)

```lean
structure DPTheory.Papers.Paper07.MultiPassStreamingAlg : Type u_1 → (S : Type u_2) → Type u_3 → [Fintype S] → [Nonempty S] → ℕ → Type (max (max u_1 u_2) u_3) where
  .init : {α : Type u_1} →
  {S : Type u_2} →
    {Y : Type u_3} →
      [inst : Fintype S] →
        [inst_1 : Nonempty S] →
          {R : ℕ} → DPTheory.Papers.Paper07.MultiPassStreamingAlg α S Y R → PMF S
  .step : {α : Type u_1} →
  {S : Type u_2} →
    {Y : Type u_3} →
      [inst : Fintype S] →
        [inst_1 : Nonempty S] →
          {R : ℕ} → DPTheory.Papers.Paper07.MultiPassStreamingAlg α S Y R → Fin R → S → α → PMF S
  .out : {α : Type u_1} →
  {S : Type u_2} →
    {Y : Type u_3} →
      [inst : Fintype S] →
        [inst_1 : Nonempty S] →
          {R : ℕ} → DPTheory.Papers.Paper07.MultiPassStreamingAlg α S Y R → S → PMF Y
```

### `DPTheory.Papers.Paper07.MultiPassStreamingAlg.runPassFrom` (`def`, L363)

```lean
def DPTheory.Papers.Paper07.MultiPassStreamingAlg.runPassFrom :
{α : Type u_1} →
  {S : Type u_2} →
    {Y : Type u_3} →
      [inst : Fintype S] →
        [inst_1 : Nonempty S] →
          {R : ℕ} →
            DPTheory.Papers.Paper07.MultiPassStreamingAlg α S Y R → Fin R → S → List α → PMF S
:=
fun {α} {S} {Y} [Fintype S] [Nonempty S] {R} A r x x_1 =>
  List.brecOn (motive := fun x => S → PMF S) x_1
    (DPTheory.Papers.Paper07.MultiPassStreamingAlg.runPassFrom._f A r) x
```

### `DPTheory.Papers.Paper07.MultiPassStreamingAlg.runPasses` (`def`, L382)

```lean
def DPTheory.Papers.Paper07.MultiPassStreamingAlg.runPasses :
{α : Type u_1} →
  {S : Type u_2} →
    {Y : Type u_3} →
      [inst : Fintype S] →
        [inst_1 : Nonempty S] →
          {R : ℕ} →
            DPTheory.Papers.Paper07.MultiPassStreamingAlg α S Y R → (k : ℕ) → k ≤ R → List α → PMF S
:=
fun {α} {S} {Y} [Fintype S] [Nonempty S] {R} A x x_1 x_2 =>
  Nat.brecOn (motive := fun x => x ≤ R → List α → PMF S) x
    (DPTheory.Papers.Paper07.MultiPassStreamingAlg.runPasses._f A) x_1 x_2
```

### `DPTheory.Papers.Paper07.MultiPassStreamingAlg.eval` (`def`, L390)

```lean
def DPTheory.Papers.Paper07.MultiPassStreamingAlg.eval :
{α : Type u_1} →
  {S : Type u_2} →
    {Y : Type u_3} →
      [inst : Fintype S] →
        [inst_1 : Nonempty S] →
          {R : ℕ} → DPTheory.Papers.Paper07.MultiPassStreamingAlg α S Y R → List α → PMF Y
:=
fun {α} {S} {Y} [Fintype S] [Nonempty S] {R} A σ => (A.runPasses R ⋯ σ).bind A.out
```

### `DPTheory.Papers.Paper07.MultiPassStreamingAlg.spaceBits` (`def`, L394)

```lean
def DPTheory.Papers.Paper07.MultiPassStreamingAlg.spaceBits :
{α : Type u_1} →
  {S : Type u_2} →
    {Y : Type u_3} →
      [inst : Fintype S] →
        [inst_1 : Nonempty S] → {R : ℕ} → DPTheory.Papers.Paper07.MultiPassStreamingAlg α S Y R → ℕ
:=
fun {α} {S} {Y} [Fintype S] [Nonempty S] {R} _A => Nat.clog 2 (Fintype.card S)
```

### `DPTheory.Papers.Paper07.OnePassStreamingAlg` (`structure`, L402)

```lean
structure DPTheory.Papers.Paper07.OnePassStreamingAlg : Type u_1 → Type u_2 → Type u_3 → Type (max (max u_1 u_2) u_3) where
  .init : {α : Type u_1} →
  {S : Type u_2} → {Y : Type u_3} → DPTheory.Papers.Paper07.OnePassStreamingAlg α S Y → PMF S
  .step : {α : Type u_1} →
  {S : Type u_2} →
    {Y : Type u_3} → DPTheory.Papers.Paper07.OnePassStreamingAlg α S Y → S → α → PMF S
  .out : {α : Type u_1} →
  {S : Type u_2} → {Y : Type u_3} → DPTheory.Papers.Paper07.OnePassStreamingAlg α S Y → S → PMF Y
```

### `DPTheory.Papers.Paper07.OnePassStreamingAlg.runFrom` (`def`, L413)

```lean
def DPTheory.Papers.Paper07.OnePassStreamingAlg.runFrom :
{α : Type u_1} →
  {S : Type u_2} →
    {Y : Type u_3} → DPTheory.Papers.Paper07.OnePassStreamingAlg α S Y → S → List α → PMF S
:=
fun {α} {S} {Y} A x x_1 =>
  List.brecOn (motive := fun x => S → PMF S) x_1
    (DPTheory.Papers.Paper07.OnePassStreamingAlg.runFrom._f A) x
```

### `DPTheory.Papers.Paper07.OnePassStreamingAlg.stateAfter` (`def`, L428)

```lean
def DPTheory.Papers.Paper07.OnePassStreamingAlg.stateAfter :
{α : Type u_1} →
  {S : Type u_2} →
    {Y : Type u_3} → DPTheory.Papers.Paper07.OnePassStreamingAlg α S Y → List α → PMF S
:=
fun {α} {S} {Y} A σ => A.init.bind fun s => A.runFrom s σ
```

### `DPTheory.Papers.Paper07.OnePassStreamingAlg.suffixOut` (`def`, L432)

```lean
def DPTheory.Papers.Paper07.OnePassStreamingAlg.suffixOut :
{α : Type u_1} →
  {S : Type u_2} →
    {Y : Type u_3} → DPTheory.Papers.Paper07.OnePassStreamingAlg α S Y → S → List α → PMF Y
:=
fun {α} {S} {Y} A m σ₂ => (A.runFrom m σ₂).bind A.out
```

### `DPTheory.Papers.Paper07.OnePassStreamingAlg.eval` (`def`, L436)

```lean
def DPTheory.Papers.Paper07.OnePassStreamingAlg.eval :
{α : Type u_1} →
  {S : Type u_2} →
    {Y : Type u_3} → DPTheory.Papers.Paper07.OnePassStreamingAlg α S Y → List α → PMF Y
:=
fun {α} {S} {Y} A σ => (A.stateAfter σ).bind A.out
```

### `DPTheory.Papers.Paper07.OnePassStreamingAlg.intrusionJoint` (`def`, L440)

```lean
def DPTheory.Papers.Paper07.OnePassStreamingAlg.intrusionJoint :
{α : Type u_1} →
  {S : Type u_2} →
    {Y : Type u_3} → DPTheory.Papers.Paper07.OnePassStreamingAlg α S Y → List α → ℕ → PMF (S × Y)
:=
fun {α} {S} {Y} A σ t =>
  (A.stateAfter (List.take t σ)).bind fun m =>
    PMF.map (fun y => (m, y)) (A.suffixOut m (List.drop t σ))
```

### `DPTheory.Papers.Paper07.PanPrivate` (`def`, L539)

```lean
def DPTheory.Papers.Paper07.PanPrivate :
{α : Type u_1} →
  {S : Type u_2} →
    {Y : Type u_3} →
      [MeasurableSpace S] →
        [MeasurableSpace Y] →
          DPTheory.Papers.Paper07.OnePassStreamingAlg α S Y →
            (List α → List α → Prop) → ℕ → ℝ → ℝ → Prop
:=
fun {α} {S} {Y} [MeasurableSpace S] [MeasurableSpace Y] A Adj T ε δ =>
  ∀ t ≤ T,
    DPTheory.ProbApproxDP (fun σ => (A.intrusionJoint (↑σ) t).toMeasure) (fun σ σ' => Adj ↑σ ↑σ') ε
      δ
```

### `DPTheory.Papers.Paper07.PanPrivateFixed` (`def`, L560)

```lean
def DPTheory.Papers.Paper07.PanPrivateFixed :
{α : Type u_1} →
  {S : Type u_2} →
    {Y : Type u_3} →
      [DecidableEq α] →
        [MeasurableSpace S] →
          [MeasurableSpace Y] → DPTheory.Papers.Paper07.OnePassStreamingAlg α S Y → ℕ → ℝ → ℝ → Prop
:=
fun {α} {S} {Y} [DecidableEq α] [MeasurableSpace S] [MeasurableSpace Y] A n ε δ =>
  ∀ (t : Fin (n + 1)),
    DPTheory.ProbApproxDP (fun σ => (A.intrusionJoint (List.ofFn σ) ↑t).toMeasure)
      DPTheory.HammingAdj ε δ
```

### `DPTheory.Papers.Paper07.binarySum` (`def`, L703)

```lean
def DPTheory.Papers.Paper07.binarySum :
{U : Type u_1} → DPTheory.Papers.Paper07.UserStream U Bool → ℕ
:=
fun {U} σ => List.countP (fun p => p.2) σ
```

### `DPTheory.Papers.Paper07.AdditiveUtilityOnOnePerUser` (`def`, L721)

```lean
def DPTheory.Papers.Paper07.AdditiveUtilityOnOnePerUser :
{U : Type u_1} →
  {X : Type u_2} →
    {S : Type u_3} →
      [inst : Fintype S] →
        [inst_1 : Nonempty S] →
          {R : ℕ} →
            DPTheory.Papers.Paper07.MultiPassStreamingAlg (U × X) S ℝ R →
              (DPTheory.Papers.Paper07.UserStream U X → ℝ) → ℕ → ℝ → ℝ → Prop
:=
fun {U} {X} {S} [Fintype S] [Nonempty S] {R} A f T Δ β =>
  ∀ (σ : DPTheory.Papers.Paper07.UserStream U X),
    List.length σ ≤ T →
      DPTheory.Papers.Paper07.OnePerUser σ → ((A.eval σ).toMeasure {y | Δ < |y - f σ|}).toReal ≤ β
```

### `DPTheory.Papers.Paper07.ValidBinaryMedian` (`def`, L728)

```lean
def DPTheory.Papers.Paper07.ValidBinaryMedian :
{U : Type u_1} → DPTheory.Papers.Paper07.UserStream U Bool → ℝ → Bool → Prop
:=
fun {U} σ Δ y =>
  have n₀ := ↑(List.countP (fun p => !p.2) σ);
  have n := ↑(List.length σ);
  match y with
  | false => n / 2 - Δ ≤ n₀
  | true => n₀ ≤ n / 2 + Δ
```

### `DPTheory.Papers.Paper07.IsDisjNO` (`def`, L739)

```lean
def DPTheory.Papers.Paper07.IsDisjNO :
(M L' : ℕ) → (Fin L' → Finset (Fin M)) → Prop
:=
fun M L' A => ∀ (j₁ j₂ : Fin L'), j₁ ≠ j₂ → Disjoint (A j₁) (A j₂)
```

### `DPTheory.Papers.Paper07.IsDisjYES` (`def`, L744)

```lean
def DPTheory.Papers.Paper07.IsDisjYES :
(M L' : ℕ) → (Fin L' → Finset (Fin M)) → Prop
:=
fun M L' A =>
  ∃ uStar,
    (∀ (j : Fin L'), uStar ∈ A j) ∧
      ∀ (j₁ j₂ : Fin L'), j₁ ≠ j₂ → Disjoint ((A j₁).erase uStar) ((A j₂).erase uStar)
```

### `DPTheory.Papers.Paper07.disjWeight` (`def`, L752)

```lean
def DPTheory.Papers.Paper07.disjWeight :
{M L' : ℕ} → (Fin L' → Finset (Fin M)) → ℕ
:=
fun {M L'} A => ∑ j, (A j).card
```

### `DPTheory.Papers.Paper07.BlackboardProtocol` (`structure`, L782)

```lean
structure DPTheory.Papers.Paper07.BlackboardProtocol : ℕ → ℕ → Type 1 where
  .rounds : {M L' : ℕ} → DPTheory.Papers.Paper07.BlackboardProtocol M L' → ℕ
  .speaker : {M L' : ℕ} → (self : DPTheory.Papers.Paper07.BlackboardProtocol M L') → Fin self.rounds → Fin L'
  .Msg : {M L' : ℕ} → (self : DPTheory.Papers.Paper07.BlackboardProtocol M L') → Fin self.rounds → Type
  .msgFintype : {M L' : ℕ} →
  (self : DPTheory.Papers.Paper07.BlackboardProtocol M L') →
    (r : Fin self.rounds) → Fintype (self.Msg r)
  .msgNonempty : ∀ {M L' : ℕ} (self : DPTheory.Papers.Paper07.BlackboardProtocol M L') (r : Fin self.rounds),
  Nonempty (self.Msg r)
  .send : {M L' : ℕ} →
  (self : DPTheory.Papers.Paper07.BlackboardProtocol M L') →
    (r : Fin self.rounds) → ((i : Fin ↑r) → self.Msg ⟨↑i, ⋯⟩) → Finset (Fin M) → PMF (self.Msg r)
  .decide : {M L' : ℕ} →
  (self : DPTheory.Papers.Paper07.BlackboardProtocol M L') →
    ((r : Fin self.rounds) → self.Msg r) → PMF Bool
```

### `DPTheory.Papers.Paper07.BlackboardProtocol.PrefixTranscript` (`def`, L804)

```lean
def DPTheory.Papers.Paper07.BlackboardProtocol.PrefixTranscript :
{M L' : ℕ} → (P : DPTheory.Papers.Paper07.BlackboardProtocol M L') → (k : ℕ) → k ≤ P.rounds → Type
:=
fun {M L'} P k hk => (i : Fin k) → P.Msg ⟨↑i, ⋯⟩
```

### `DPTheory.Papers.Paper07.BlackboardProtocol.snocTranscript` (`def`, L808)

```lean
def DPTheory.Papers.Paper07.BlackboardProtocol.snocTranscript :
{M L' : ℕ} →
  (P : DPTheory.Papers.Paper07.BlackboardProtocol M L') →
    {k : ℕ} →
      (hk : k + 1 ≤ P.rounds) →
        P.PrefixTranscript k ⋯ → P.Msg ⟨k, hk⟩ → P.PrefixTranscript (k + 1) hk
:=
fun {M L'} P {k} hk tr m i =>
  if h : ↑i < k then tr ⟨↑i, h⟩
  else
    have hik_val := ⋯;
    have hik := ⋯;
    cast ⋯ m
```

### `DPTheory.Papers.Paper07.BlackboardProtocol.runPrefix` (`def`, L820)

```lean
def DPTheory.Papers.Paper07.BlackboardProtocol.runPrefix :
{M L' : ℕ} →
  (P : DPTheory.Papers.Paper07.BlackboardProtocol M L') →
    (Fin L' → Finset (Fin M)) → (k : ℕ) → (hk : k ≤ P.rounds) → PMF (P.PrefixTranscript k hk)
:=
fun {M L'} P A x x_1 =>
  Nat.brecOn (motive := fun x => (x_2 : x ≤ P.rounds) → PMF (P.PrefixTranscript x x_2)) x
    (DPTheory.Papers.Paper07.BlackboardProtocol.runPrefix._f P A) x_1
```

### `DPTheory.Papers.Paper07.BlackboardProtocol.eval` (`def`, L829)

```lean
def DPTheory.Papers.Paper07.BlackboardProtocol.eval :
{M L' : ℕ} → DPTheory.Papers.Paper07.BlackboardProtocol M L' → (Fin L' → Finset (Fin M)) → PMF Bool
:=
fun {M L'} P A => (P.runPrefix A P.rounds ⋯).bind fun tr => P.decide fun r => tr r
```

### `DPTheory.Papers.Paper07.BlackboardProtocol.commBits` (`def`, L834)

```lean
def DPTheory.Papers.Paper07.BlackboardProtocol.commBits :
{M L' : ℕ} → DPTheory.Papers.Paper07.BlackboardProtocol M L' → ℕ
:=
fun {M L'} P => ∑ r, Nat.clog 2 (Fintype.card (P.Msg r))
```

### `DPTheory.Papers.Paper07.BlackboardProtocol.SolvesDISJ` (`def`, L838)

```lean
def DPTheory.Papers.Paper07.BlackboardProtocol.SolvesDISJ :
{M L' : ℕ} → DPTheory.Papers.Paper07.BlackboardProtocol M L' → ℝ → Prop
:=
fun {M L'} P η =>
  (∀ (A : Fin L' → Finset (Fin M)),
      DPTheory.Papers.Paper07.IsDisjNO M L' A → ((P.eval A).toMeasure {true}).toReal ≤ η) ∧
    ∀ (A : Fin L' → Finset (Fin M)),
      DPTheory.Papers.Paper07.IsDisjYES M L' A → ((P.eval A).toMeasure {false}).toReal ≤ η
```

### `DPTheory.Papers.Paper07.thm1_g` (`def`, L864)

```lean
def DPTheory.Papers.Paper07.thm1_g :
ℝ → ℕ
:=
fun ε => ⌊Real.log (5 / 4) / ε⌋₊
```

### `DPTheory.Papers.Paper07.thm1_L'` (`def`, L866)

```lean
def DPTheory.Papers.Paper07.thm1_L' :
ℝ → ℝ → ℕ
:=
fun ε Δ => ⌈(2 * Δ + 1) / ↑(DPTheory.Papers.Paper07.thm1_g ε)⌉₊
```

### `DPTheory.Papers.Paper07.thm1_M` (`def`, L867)

```lean
def DPTheory.Papers.Paper07.thm1_M :
ℕ → ℝ → ℝ → ℕ
:=
fun T ε Δ => ⌊↑T / ↑(DPTheory.Papers.Paper07.thm1_g ε)⌋₊ - DPTheory.Papers.Paper07.thm1_L' ε Δ
```

### `DPTheory.Papers.Paper07.dupUserId` (`def`, L987)

```lean
def DPTheory.Papers.Paper07.dupUserId :
{M g N : ℕ} → g * M ≤ N → Fin M → Fin g → Fin N
:=
fun {M g N} hN u r => ⟨↑u * g + ↑r, ⋯⟩
```

### `DPTheory.Papers.Paper07.finsetToList` (`def`, L1010)

```lean
def DPTheory.Papers.Paper07.finsetToList :
{M : ℕ} → Finset (Fin M) → List (Fin M)
:=
fun {M} S => List.filter (fun u => decide (u ∈ S)) (List.finRange M)
```

### `DPTheory.Papers.Paper07.playerBlock` (`def`, L1031)

```lean
def DPTheory.Papers.Paper07.playerBlock :
{M g N : ℕ} → g * M ≤ N → Finset (Fin M) → DPTheory.Papers.Paper07.UserStream (Fin N) Bool
:=
fun {M g N} hN S =>
  List.flatMap
    (fun u =>
      List.map (fun r => (DPTheory.Papers.Paper07.dupUserId hN u r, true)) (List.finRange g))
    (DPTheory.Papers.Paper07.finsetToList S)
```

### `DPTheory.Papers.Paper07.disjStream` (`def`, L1083)

```lean
def DPTheory.Papers.Paper07.disjStream :
{M L' g N : ℕ} →
  g * M ≤ N → (Fin L' → Finset (Fin M)) → DPTheory.Papers.Paper07.UserStream (Fin N) Bool
:=
fun {M L' g N} hN A =>
  List.flatMap (fun j => DPTheory.Papers.Paper07.playerBlock hN (A j)) (List.finRange L')
```

### `DPTheory.Papers.Paper07.collidingUsers` (`def`, L1129)

```lean
def DPTheory.Papers.Paper07.collidingUsers :
{M g N : ℕ} → g * M ≤ N → Fin M → List (Fin N)
:=
fun {M g N} hN uStar =>
  List.map (fun r => DPTheory.Papers.Paper07.dupUserId hN uStar r) (List.finRange g)
```

### `DPTheory.Papers.Paper07.streamToBlackboard` (`def`, L1217)

```lean
def DPTheory.Papers.Paper07.streamToBlackboard :
{M L' g N : ℕ} →
  {T : ℕ} →
    {R : ℕ} →
      {S : Type} →
        [inst : Fintype S] →
          [inst_1 : Nonempty S] →
            g * M ≤ N →
              0 < L' →
                0 < R →
                  ℝ →
                    DPTheory.Papers.Paper07.MultiPassStreamingAlg (Fin N × Bool) S ℝ R →
                      DPTheory.Papers.Paper07.BlackboardProtocol M L'
:=
fun {M L' g N T R} {S} [Fintype S] [Nonempty S] hN hL' hR Δ Alg =>
  { rounds := R * L', speaker := fun r => ⟨↑r % L', ⋯⟩,
    Msg := fun r => S × Fin (if ↑r < L' then T + 1 else 1), msgFintype := fun r => inferInstance,
    msgNonempty := ⋯,
    send := fun r tr mySet =>
      have prevStatePMF := if h0 : ↑r = 0 then Alg.init else PMF.pure (tr ⟨↑r - 1, ⋯⟩).1;
      have hpass_lt := ⋯;
      have passIdx := ⟨↑r / L', hpass_lt⟩;
      have nextStatePMF :=
        prevStatePMF.bind fun s =>
          Alg.runPassFrom passIdx s (DPTheory.Papers.Paper07.playerBlock hN mySet);
      have sumCoord :=
        if hr : ↑r < L' then
          let prevSum := if h0 : ↑r = 0 then 0 else ↑(tr ⟨↑r - 1, ⋯⟩).2;
          ⟨min T (prevSum + mySet.card), ⋯⟩
        else ⟨0, ⋯⟩;
      PMF.map (fun s => (s, sumCoord)) nextStatePMF,
    decide := fun tr =>
      have lastRound := ⟨R * L' - 1, ⋯⟩;
      have pass0Last := ⟨L' - 1, ⋯⟩;
      have W := ↑(tr pass0Last).2;
      have finalState := (tr lastRound).1;
      PMF.map (fun y => decide (y ≤ ↑g * ↑W - Δ - 1)) (Alg.out finalState) }
```

### `DPTheory.Papers.Paper07.bucketUpdate` (`def`, L1986)

```lean
def DPTheory.Papers.Paper07.bucketUpdate :
{N B C : ℕ} → (Fin N → Fin B) → (Fin B → Fin (C + 1)) → Fin N × Bool → Fin B → Fin (C + 1)
:=
fun {N B C} h st rec =>
  if rec.2 = true then Function.update st (h rec.1) ⟨min C (↑(st (h rec.1)) + 1), ⋯⟩ else st
```

### `DPTheory.Papers.Paper07.bucketRun` (`def`, L1996)

```lean
def DPTheory.Papers.Paper07.bucketRun :
{N B C : ℕ} →
  (Fin N → Fin B) → DPTheory.Papers.Paper07.UserStream (Fin N) Bool → Fin B → Fin (C + 1)
:=
fun {N B C} h σ => List.foldl (DPTheory.Papers.Paper07.bucketUpdate h) (fun x => ⟨0, ⋯⟩) σ
```

### `DPTheory.Papers.Paper07.bucketSum` (`def`, L2027)

```lean
def DPTheory.Papers.Paper07.bucketSum :
{N B : ℕ} → {C : ℕ} → (Fin N → Fin B) → DPTheory.Papers.Paper07.UserStream (Fin N) Bool → ℕ
:=
fun {N B C} h σ => ∑ b, ↑(DPTheory.Papers.Paper07.bucketRun h σ b)
```

### `DPTheory.Papers.Paper07.bucketCappingMech` (`def`, L2144)

```lean
def DPTheory.Papers.Paper07.bucketCappingMech :
{N B : ℕ} →
  PMF (Fin N → Fin B) →
    (C : ℕ) → 0 < C → (ε : ℝ) → 0 < ε → DPTheory.Papers.Paper07.UserStream (Fin N) Bool → PMF ℤ
:=
fun {N B} hashDist C hC ε hε σ =>
  hashDist.bind fun h =>
    DPTheory.discLapMech (fun τ => ↑(DPTheory.Papers.Paper07.bucketSum h τ)) C hC ε hε σ
```

### `DPTheory.Papers.Paper07.twoArrayMedianMech` (`def`, L2185)

```lean
def DPTheory.Papers.Paper07.twoArrayMedianMech :
{N B : ℕ} →
  PMF (Fin N → Fin B) →
    (C : ℕ) → 0 < C → (ε : ℝ) → 0 < ε → DPTheory.Papers.Paper07.UserStream (Fin N) Bool → PMF Bool
:=
fun {N B} hashDist C hC ε hε σ =>
  have M₀ :=
    DPTheory.Papers.Paper07.bucketCappingMech hashDist C hC (ε / 2) ⋯
      (List.map (fun p => (p.1, !p.2)) σ);
  have M₁ := DPTheory.Papers.Paper07.bucketCappingMech hashDist C hC (ε / 2) ⋯ σ;
  PMF.map (fun q => decide (q.1 < q.2)) (M₀.bind fun n₀ => PMF.map (fun n₁ => (n₀, n₁)) M₁)
```

### `DPTheory.Papers.Paper07.GF2` (`abbrev`, L2306)

```lean
abbrev DPTheory.Papers.Paper07.GF2 :
ℕ → Type
:=
fun r => GaloisField 2 r
```

### `DPTheory.Papers.Paper07.polyEval` (`def`, L2320)

```lean
def DPTheory.Papers.Paper07.polyEval :
{r k : ℕ} →
  (Fin k → DPTheory.Papers.Paper07.GF2 r) →
    DPTheory.Papers.Paper07.GF2 r → DPTheory.Papers.Paper07.GF2 r
:=
fun {r k} a x => ∑ j, a j * x ^ ↑j
```

### `DPTheory.Papers.Paper07.gf2Embed` (`def`, L2418)

```lean
def DPTheory.Papers.Paper07.gf2Embed :
{N r : ℕ} → 1 ≤ r → N ≤ 2 ^ r → Fin N → DPTheory.Papers.Paper07.GF2 r
:=
fun {N r} hr hN u => (Fintype.equivFinOfCardEq ⋯).symm ⟨↑u, ⋯⟩
```

### `DPTheory.Papers.Paper07.uniformFintypePMF` (`def`, L2422)

```lean
def DPTheory.Papers.Paper07.uniformFintypePMF :
(α : Type u_1) → [Fintype α] → [Nonempty α] → PMF α
:=
fun α [Fintype α] [Nonempty α] => ⟨fun x => (↑(Fintype.card α))⁻¹, ⋯⟩
```

### `DPTheory.Papers.Paper07.gf2Proj` (`def`, L2442)

```lean
def DPTheory.Papers.Paper07.gf2Proj :
{r B : ℕ} → 1 ≤ r → 1 ≤ B → DPTheory.Papers.Paper07.GF2 r → Fin B
:=
fun {r B} hr hB x => ⟨↑((Fintype.equivFinOfCardEq ⋯) x) % B, ⋯⟩
```

### `DPTheory.Papers.Paper07.polyHashEval` (`def`, L2485)

```lean
def DPTheory.Papers.Paper07.polyHashEval :
{N B r k : ℕ} → 1 ≤ r → N ≤ 2 ^ r → 1 ≤ B → (Fin k → DPTheory.Papers.Paper07.GF2 r) → Fin N → Fin B
:=
fun {N B r k} hr hN hB a u =>
  DPTheory.Papers.Paper07.gf2Proj hr hB
    (DPTheory.Papers.Paper07.polyEval a (DPTheory.Papers.Paper07.gf2Embed hr hN u))
```

### `DPTheory.Papers.Paper07.thm2_C` (`def`, L2756)

```lean
def DPTheory.Papers.Paper07.thm2_C :
ℝ → ℝ → ℝ → ℕ
:=
fun ε β Δ => ⌊ε * Δ / Real.log (4 / β)⌋₊
```

### `DPTheory.Papers.Paper07.thm2_B` (`def`, L2760)

```lean
def DPTheory.Papers.Paper07.thm2_B :
ℕ → ℝ → ℝ → ℝ → ℕ
:=
fun T ε β Δ => 2 ^ Nat.clog 2 ⌈3 * ↑T / ↑(DPTheory.Papers.Paper07.thm2_C ε β Δ)⌉₊
```

### `DPTheory.Papers.Paper07.thm2_k` (`def`, L2764)

```lean
def DPTheory.Papers.Paper07.thm2_k :
ℕ → ℝ → ℕ
:=
fun T β => 2 * ⌈Real.log (16 * ↑T / β)⌉₊
```

### `DPTheory.Papers.Paper07.thm2_r` (`def`, L2768)

```lean
def DPTheory.Papers.Paper07.thm2_r :
ℕ → ℕ → ℝ → ℝ → ℝ → ℕ
:=
fun N T ε β Δ => max 1 (max (Nat.clog 2 N) (Nat.clog 2 (DPTheory.Papers.Paper07.thm2_B T ε β Δ)))
```

### `DPTheory.Papers.Paper07.bucketCappingCase1Alg` (`def`, L2910)

```lean
def DPTheory.Papers.Paper07.bucketCappingCase1Alg :
(N T : ℕ) →
  1 ≤ T →
    (ε : ℝ) → 0 < ε → DPTheory.Papers.Paper07.MultiPassStreamingAlg (Fin N × Bool) (Fin (T + 1)) ℤ 1
:=
fun N T hT ε hε =>
  { init := PMF.pure ⟨0, ⋯⟩,
    step := fun x c rec => PMF.pure (if rec.2 = true then ⟨min T (↑c + 1), ⋯⟩ else c),
    out := fun c => PMF.map (fun z => ↑↑c + z) (DPTheory.discLapPMF (ε / ↑T) ⋯) }
```

### `DPTheory.Papers.Paper07.bucketCappingCase2Alg` (`def`, L2920)

```lean
def DPTheory.Papers.Paper07.bucketCappingCase2Alg :
{N B C r k : ℕ} →
  1 ≤ r →
    N ≤ 2 ^ r →
      1 ≤ B →
        0 < C →
          (ε : ℝ) →
            0 < ε →
              DPTheory.Papers.Paper07.MultiPassStreamingAlg (Fin N × Bool)
                ((Fin k → DPTheory.Papers.Paper07.GF2 r) × (Fin B → Fin (C + 1))) ℤ 1
:=
fun {N B C r k} hr hN hB hC ε hε =>
  {
    init :=
      PMF.map (fun a => (a, fun x => ⟨0, ⋯⟩))
        (DPTheory.Papers.Paper07.uniformFintypePMF (Fin k → DPTheory.Papers.Paper07.GF2 r)),
    step := fun x st rec =>
      PMF.pure
        (st.1,
          DPTheory.Papers.Paper07.bucketUpdate (DPTheory.Papers.Paper07.polyHashEval hr hN hB st.1)
            st.2 rec),
    out := fun st => PMF.map (fun z => ∑ b, ↑↑(st.2 b) + z) (DPTheory.discLapPMF (ε / ↑C) ⋯) }
```

### `DPTheory.Papers.Paper07.parallelMedianAlg` (`def`, L3339)

```lean
def DPTheory.Papers.Paper07.parallelMedianAlg :
{N : ℕ} →
  {S₀ S₁ : Type} →
    [inst : Fintype S₀] →
      [inst_1 : Nonempty S₀] →
        [inst_2 : Fintype S₁] →
          [inst_3 : Nonempty S₁] →
            DPTheory.Papers.Paper07.MultiPassStreamingAlg (Fin N × Bool) S₀ ℤ 1 →
              DPTheory.Papers.Paper07.MultiPassStreamingAlg (Fin N × Bool) S₁ ℤ 1 →
                DPTheory.Papers.Paper07.MultiPassStreamingAlg (Fin N × Bool) (S₀ × S₁) Bool 1
:=
fun {N} {S₀ S₁} [Fintype S₀] [Nonempty S₀] [Fintype S₁] [Nonempty S₁] A₀ A₁ =>
  { init := A₀.init.bind fun s₀ => PMF.map (fun s₁ => (s₀, s₁)) A₁.init,
    step := fun r st rec =>
      (A₀.step r st.1 (rec.1, !rec.2)).bind fun s₀' =>
        PMF.map (fun s₁' => (s₀', s₁')) (A₁.step r st.2 rec),
    out := fun st =>
      PMF.map (fun q => decide (q.1 < q.2))
        ((A₀.out st.1).bind fun n₀ => PMF.map (fun n₁ => (n₀, n₁)) (A₁.out st.2)) }
```

### `DPTheory.Papers.Paper07.BMState` (`inductive`, L3642)

```lean
inductive DPTheory.Papers.Paper07.BMState : ℕ → Type
  | DPTheory.Papers.Paper07.BMState.hub : {d : ℕ} → DPTheory.Papers.Paper07.BMState d
  | DPTheory.Papers.Paper07.BMState.ray : {d : ℕ} → Fin d → ℕ → DPTheory.Papers.Paper07.BMState d
```

### `DPTheory.Papers.Paper07.BMState.count` (`def`, L3653)

```lean
def DPTheory.Papers.Paper07.BMState.count :
{d : ℕ} → DPTheory.Papers.Paper07.BMState d → ℕ
:=
fun {d} x =>
  match x with
  | DPTheory.Papers.Paper07.BMState.hub => 0
  | DPTheory.Papers.Paper07.BMState.ray c k => k + 1
```

### `DPTheory.Papers.Paper07.BMState.cand` (`def`, L3658)

```lean
def DPTheory.Papers.Paper07.BMState.cand :
{d : ℕ} → DPTheory.Papers.Paper07.BMState d → Option (Fin d)
:=
fun {d} x =>
  match x with
  | DPTheory.Papers.Paper07.BMState.hub => none
  | DPTheory.Papers.Paper07.BMState.ray c k => some c
```

### `DPTheory.Papers.Paper07.BMState.dStar` (`def`, L3663)

```lean
def DPTheory.Papers.Paper07.BMState.dStar :
{d : ℕ} → DPTheory.Papers.Paper07.BMState d → DPTheory.Papers.Paper07.BMState d → ℕ
:=
fun {d} x x_1 =>
  match x, x_1 with
  | DPTheory.Papers.Paper07.BMState.hub, DPTheory.Papers.Paper07.BMState.hub => 0
  | DPTheory.Papers.Paper07.BMState.hub, DPTheory.Papers.Paper07.BMState.ray c k => k + 1
  | DPTheory.Papers.Paper07.BMState.ray c k, DPTheory.Papers.Paper07.BMState.hub => k + 1
  | DPTheory.Papers.Paper07.BMState.ray c₁ k₁, DPTheory.Papers.Paper07.BMState.ray c₂ k₂ =>
    if c₁ = c₂ then (↑k₁ - ↑k₂).natAbs else k₁ + 1 + (k₂ + 1)
```

### `DPTheory.Papers.Paper07.BMState.update` (`def`, L3744)

```lean
def DPTheory.Papers.Paper07.BMState.update :
{d : ℕ} → DPTheory.Papers.Paper07.BMState d → Fin d → DPTheory.Papers.Paper07.BMState d
:=
fun {d} s x =>
  match s with
  | DPTheory.Papers.Paper07.BMState.hub => DPTheory.Papers.Paper07.BMState.ray x 0
  | DPTheory.Papers.Paper07.BMState.ray c k =>
    if c = x then DPTheory.Papers.Paper07.BMState.ray c (k + 1)
    else
      match k with
      | 0 => DPTheory.Papers.Paper07.BMState.hub
      | k'.succ => DPTheory.Papers.Paper07.BMState.ray c k'
```

### `DPTheory.Papers.Paper07.BMState.runFrom` (`def`, L3818)

```lean
def DPTheory.Papers.Paper07.BMState.runFrom :
{d : ℕ} →
  DPTheory.Papers.Paper07.BMState d →
    DPTheory.Papers.Paper07.EventStream (Fin d) → DPTheory.Papers.Paper07.BMState d
:=
fun {d} s σ => List.foldl DPTheory.Papers.Paper07.BMState.update s σ
```

### `DPTheory.Papers.Paper07.BMState.run` (`def`, L3822)

```lean
def DPTheory.Papers.Paper07.BMState.run :
{d : ℕ} → DPTheory.Papers.Paper07.EventStream (Fin d) → DPTheory.Papers.Paper07.BMState d
:=
fun {d} σ => DPTheory.Papers.Paper07.BMState.hub.runFrom σ
```

### `DPTheory.Papers.Paper07.BMState.potential` (`def`, L3944)

```lean
def DPTheory.Papers.Paper07.BMState.potential :
{d : ℕ} → Fin d → DPTheory.Papers.Paper07.BMState d → ℤ
:=
fun {d} iStar s => if s.cand = some iStar then ↑s.count else -↑s.count
```

### `DPTheory.Papers.Paper07.BMState.bmApproxThresh` (`def`, L4113)

```lean
def DPTheory.Papers.Paper07.BMState.bmApproxThresh :
ℝ → ℝ → ℕ
:=
fun ε δ => 2 + ⌈2 * Real.log (2 / δ) / ε⌉₊
```

### `DPTheory.Papers.Paper07.BMState.bmApproxMech` (`def`, L4118)

```lean
def DPTheory.Papers.Paper07.BMState.bmApproxMech :
{d : ℕ} → (ε : ℝ) → ℝ → 0 < ε → DPTheory.Papers.Paper07.EventStream (Fin d) → PMF (Option (Fin d))
:=
fun {d} ε δ hε σ =>
  have s := DPTheory.Papers.Paper07.BMState.run σ;
  have τ := ↑(DPTheory.Papers.Paper07.BMState.bmApproxThresh ε δ);
  PMF.map (fun z => if ↑s.count + z ≥ τ then s.cand else none) (DPTheory.discLapPMF (ε / 2) ⋯)
```

### `DPTheory.Papers.Paper07.BMState.bmScore` (`def`, L4339)

```lean
def DPTheory.Papers.Paper07.BMState.bmScore :
{d : ℕ} → DPTheory.Papers.Paper07.EventStream (Fin d) → Fin d → ℝ
:=
fun {d} σ i =>
  if (DPTheory.Papers.Paper07.BMState.run σ).cand = some i then
    ↑(DPTheory.Papers.Paper07.BMState.run σ).count
  else 0
```

### `DPTheory.Papers.Paper07.BMState.bmPureMech` (`def`, L4343)

```lean
def DPTheory.Papers.Paper07.BMState.bmPureMech :
{d : ℕ} → [NeZero d] → ℝ → DPTheory.Papers.Paper07.EventStream (Fin d) → PMF (Fin d)
:=
fun {d} [NeZero d] ε σ => DPTheory.boltzmannPMF (ε / 2) DPTheory.Papers.Paper07.BMState.bmScore σ
```

### `DPTheory.Papers.Paper07.BMState.decodeFinite` (`def`, L4590)

```lean
def DPTheory.Papers.Paper07.BMState.decodeFinite :
{d T : ℕ} → Fin d × Fin (T + 1) → DPTheory.Papers.Paper07.BMState d
:=
fun {d T} st =>
  match ↑st.2 with
  | 0 => DPTheory.Papers.Paper07.BMState.hub
  | k.succ => DPTheory.Papers.Paper07.BMState.ray st.1 k
```

### `DPTheory.Papers.Paper07.BMState.encodeFinite` (`def`, L4596)

```lean
def DPTheory.Papers.Paper07.BMState.encodeFinite :
{d : ℕ} →
  [NeZero d] → {T : ℕ} → (s : DPTheory.Papers.Paper07.BMState d) → s.count ≤ T → Fin d × Fin (T + 1)
:=
fun {d} [NeZero d] {T} s hs =>
  match s, hs with
  | DPTheory.Papers.Paper07.BMState.hub, x => (⟨0, ⋯⟩, ⟨0, ⋯⟩)
  | DPTheory.Papers.Paper07.BMState.ray c k, hs => (c, ⟨k + 1, ⋯⟩)
```

### `DPTheory.Papers.Paper07.BMState.finiteUpdate` (`def`, L4606)

```lean
def DPTheory.Papers.Paper07.BMState.finiteUpdate :
{d : ℕ} → (T : ℕ) → Fin d × Fin (T + 1) → Fin d → Fin d × Fin (T + 1)
:=
fun {d} T st x =>
  match hv : ↑st.2 with
  | 0 => if h0 : 1 ≤ T then (x, ⟨1, ⋯⟩) else (x, ⟨0, ⋯⟩)
  | k.succ => if st.1 = x then (st.1, ⟨min T (k + 2), ⋯⟩) else (st.1, ⟨k, ⋯⟩)
```

### `DPTheory.Papers.Paper07.BMState.bmApproxStreamingAlg` (`def`, L4662)

```lean
def DPTheory.Papers.Paper07.BMState.bmApproxStreamingAlg :
{d : ℕ} →
  [inst : NeZero d] →
    (T : ℕ) →
      (ε : ℝ) →
        ℝ →
          0 < ε →
            DPTheory.Papers.Paper07.MultiPassStreamingAlg (Fin d) (Fin d × Fin (T + 1))
              (Option (Fin d)) 1
:=
fun {d} [NeZero d] T ε δ hε =>
  { init := PMF.pure (⟨0, ⋯⟩, ⟨0, ⋯⟩),
    step := fun x st x_1 => PMF.pure (DPTheory.Papers.Paper07.BMState.finiteUpdate T st x_1),
    out := fun st =>
      have s := DPTheory.Papers.Paper07.BMState.decodeFinite st;
      have τ := ↑(DPTheory.Papers.Paper07.BMState.bmApproxThresh ε δ);
      PMF.map (fun z => if ↑s.count + z ≥ τ then s.cand else none) (DPTheory.discLapPMF (ε / 2) ⋯) }
```

### `DPTheory.Papers.Paper07.BMState.bmPureStreamingAlg` (`def`, L4674)

```lean
def DPTheory.Papers.Paper07.BMState.bmPureStreamingAlg :
{d : ℕ} →
  [inst : NeZero d] →
    (T : ℕ) →
      ℝ → DPTheory.Papers.Paper07.MultiPassStreamingAlg (Fin d) (Fin d × Fin (T + 1)) (Fin d) 1
:=
fun {d} [NeZero d] T ε =>
  { init := PMF.pure (⟨0, ⋯⟩, ⟨0, ⋯⟩),
    step := fun x st x_1 => PMF.pure (DPTheory.Papers.Paper07.BMState.finiteUpdate T st x_1),
    out := fun st =>
      DPTheory.boltzmannPMF (ε / 2) (fun s i => if s.cand = some i then ↑s.count else 0)
        (DPTheory.Papers.Paper07.BMState.decodeFinite st) }
```

### `DPTheory.Papers.Paper07.signR` (`def`, L4811)

```lean
def DPTheory.Papers.Paper07.signR :
Bool → ℝ
:=
fun b => if b = true then 1 else -1
```

### `DPTheory.Papers.Paper07.bool01` (`def`, L4814)

```lean
def DPTheory.Papers.Paper07.bool01 :
Bool → ℝ
:=
fun b => if b = true then 1 else 0
```

### `DPTheory.Papers.Paper07.radDot` (`def`, L4825)

```lean
def DPTheory.Papers.Paper07.radDot :
{d' : ℕ} → (Fin d' → Bool) → (Fin d' → ℝ) → ℝ
:=
fun {d'} y u => ∑ i, DPTheory.Papers.Paper07.signR (y i) * u i
```

### `DPTheory.Papers.Paper07.freqMoment` (`def`, L5385)

```lean
def DPTheory.Papers.Paper07.freqMoment :
{d : ℕ} → ℝ → DPTheory.Papers.Paper07.EventStream (Fin d) → ℝ
:=
fun {d} p σ => ∑ u, if List.count u σ = 0 then 0 else ↑(List.count u σ) ^ p
```

### `DPTheory.Papers.Paper07.activeItem` (`def`, L5390)

```lean
def DPTheory.Papers.Paper07.activeItem :
{d b d' : ℕ} → 2 * b * d' ≤ d → Fin d' → Fin b → Fin d
:=
fun {d b d'} hfit j r => ⟨2 * ↑j * b + ↑r, ⋯⟩
```

### `DPTheory.Papers.Paper07.twinItem` (`def`, L5399)

```lean
def DPTheory.Papers.Paper07.twinItem :
{d b d' : ℕ} → 2 * b * d' ≤ d → Fin d' → Fin b → Fin d
:=
fun {d b d'} hfit j r => ⟨(2 * ↑j + 1) * b + ↑r, ⋯⟩
```

### `DPTheory.Papers.Paper07.twinPrefixVec` (`def`, L5449)

```lean
def DPTheory.Papers.Paper07.twinPrefixVec :
{d b m d' : ℕ} → 2 * b * d' ≤ d → 0 < b → 0 < m → (Fin d' → Bool) → Fin (d' * (b * m)) → Fin d
:=
fun {d b m d'} hfit hb hm xTilde pos =>
  let bm := b * m;
  have hbm := ⋯;
  have j := ⟨↑pos / bm, ⋯⟩;
  let rem := ↑pos % bm;
  have r := ⟨rem / m, ⋯⟩;
  if xTilde j = true then DPTheory.Papers.Paper07.activeItem hfit j r
  else DPTheory.Papers.Paper07.twinItem hfit j r
```

### `DPTheory.Papers.Paper07.twinPrefix` (`def`, L5461)

```lean
def DPTheory.Papers.Paper07.twinPrefix :
{d b m d' : ℕ} →
  2 * b * d' ≤ d → 0 < b → 0 < m → (Fin d' → Bool) → DPTheory.Papers.Paper07.EventStream (Fin d)
:=
fun {d b m d'} hfit hb hm xTilde =>
  List.ofFn (DPTheory.Papers.Paper07.twinPrefixVec hfit hb hm xTilde)
```

### `DPTheory.Papers.Paper07.twinSuffix` (`def`, L5523)

```lean
def DPTheory.Papers.Paper07.twinSuffix :
{d b : ℕ} →
  {m : ℕ} →
    {d' : ℕ} → 2 * b * d' ≤ d → (Fin d' → Bool) → DPTheory.Papers.Paper07.EventStream (Fin d)
:=
fun {d b m d'} hfit yTilde =>
  List.flatMap
    (fun j =>
      if yTilde j = true then
        List.flatMap (fun r => List.replicate m (DPTheory.Papers.Paper07.activeItem hfit j r))
          (List.finRange b)
      else [])
    (List.finRange d')
```

### `DPTheory.Papers.Paper07.iidPMF` (`def`, L6087)

```lean
def DPTheory.Papers.Paper07.iidPMF :
{α : Type u_1} → (K : ℕ) → PMF α → PMF (Fin K → α)
:=
fun {α} x x_1 =>
  Nat.brecOn (motive := fun x => PMF α → PMF (Fin x → α)) x DPTheory.Papers.Paper07.iidPMF._f x_1
```

### `DPTheory.Papers.Paper07.vecMedian` (`def`, L6188)

```lean
def DPTheory.Papers.Paper07.vecMedian :
{h : ℕ} → (Fin (2 * h + 1) → ℝ) → ℝ
:=
fun {h} v => ((List.ofFn v).mergeSort fun x1 x2 => decide (x1 ≤ x2)).getD h 0
```

### `DPTheory.Papers.Paper07.piPMF` (`def`, L6381)

```lean
def DPTheory.Papers.Paper07.piPMF :
{α : Type u_1} → {n : ℕ} → (Fin n → PMF α) → PMF (Fin n → α)
:=
fun {α} x x_1 =>
  Nat.brecOn (motive := fun x => (Fin x → PMF α) → PMF (Fin x → α)) x
    DPTheory.Papers.Paper07.piPMF._f x_1
```

### `DPTheory.Papers.Paper07.lpNorm` (`def`, L7385)

```lean
def DPTheory.Papers.Paper07.lpNorm :
{d : ℕ} → ℝ → DPTheory.Papers.Paper07.EventStream (Fin d) → ℝ
:=
fun {d} p σ => DPTheory.Papers.Paper07.freqMoment p σ ^ (1 / p)
```

### `DPTheory.Papers.Paper07.clipInt` (`def`, L7606)

```lean
def DPTheory.Papers.Paper07.clipInt :
ℕ → ℤ → ℤ
:=
fun K z => max (-↑K) (min (↑K) z)
```

### `DPTheory.Papers.Paper07.twoPhase_δ0` (`def`, L7631)

```lean
def DPTheory.Papers.Paper07.twoPhase_δ0 :
ℝ → ℝ
:=
fun δ => δ / 10
```

### `DPTheory.Papers.Paper07.twoPhase_n1` (`def`, L7634)

```lean
def DPTheory.Papers.Paper07.twoPhase_n1 :
ℕ → ℕ
:=
fun n => n / 2
```

### `DPTheory.Papers.Paper07.twoPhase_n2` (`def`, L7637)

```lean
def DPTheory.Papers.Paper07.twoPhase_n2 :
ℕ → ℕ
:=
fun n => n - n / 2
```

### `DPTheory.Papers.Paper07.twoPhase_ell` (`def`, L7640)

```lean
def DPTheory.Papers.Paper07.twoPhase_ell :
ℕ → ℝ → ℝ → ℕ
:=
fun n δ β => Nat.clog 2 ⌈10 * (↑n + 1) ^ 2 / min δ β⌉₊
```

### `DPTheory.Papers.Paper07.twoPhase_tau` (`def`, L7644)

```lean
def DPTheory.Papers.Paper07.twoPhase_tau :
ℝ → ℝ → ℕ
:=
fun ε δ => ⌈Real.log (2 / DPTheory.Papers.Paper07.twoPhase_δ0 δ) / ε⌉₊
```

### `DPTheory.Papers.Paper07.twoPhase_K1` (`def`, L7648)

```lean
def DPTheory.Papers.Paper07.twoPhase_K1 :
ℕ → ℝ → ℝ → ℝ → ℕ
:=
fun n ε δ β =>
  ⌈↑(DPTheory.Papers.Paper07.twoPhase_ell n δ β) / ε *
      Real.log
        (8 * ↑(DPTheory.Papers.Paper07.twoPhase_ell n δ β) /
          DPTheory.Papers.Paper07.twoPhase_δ0 δ)⌉₊
```

### `DPTheory.Papers.Paper07.twoPhase_K2` (`def`, L7652)

```lean
def DPTheory.Papers.Paper07.twoPhase_K2 :
ℝ → ℝ → ℕ
:=
fun ε δ => ⌈1 / ε * Real.log (8 / DPTheory.Papers.Paper07.twoPhase_δ0 δ)⌉₊
```

### `DPTheory.Papers.Paper07.PairwiseCollisionHash` (`structure`, L7813)

```lean
structure DPTheory.Papers.Paper07.PairwiseCollisionHash : ℕ → ℕ → Type 1 where
  .Seed : {d ℓ : ℕ} → DPTheory.Papers.Paper07.PairwiseCollisionHash d ℓ → Type
  .fintypeSeed : {d ℓ : ℕ} → (self : DPTheory.Papers.Paper07.PairwiseCollisionHash d ℓ) → Fintype self.Seed
  .decEqSeed : {d ℓ : ℕ} → (self : DPTheory.Papers.Paper07.PairwiseCollisionHash d ℓ) → DecidableEq self.Seed
  .eval : {d ℓ : ℕ} →
  (self : DPTheory.Papers.Paper07.PairwiseCollisionHash d ℓ) → self.Seed → Fin d → Fin ℓ → Bool
  .seedPMF : {d ℓ : ℕ} → (self : DPTheory.Papers.Paper07.PairwiseCollisionHash d ℓ) → PMF self.Seed
  .collision_le : ∀ {d ℓ : ℕ} (self : DPTheory.Papers.Paper07.PairwiseCollisionHash d ℓ) (u v : Fin d),
  u ≠ v → (self.seedPMF.toMeasure {h | self.eval h u = self.eval h v}).toReal ≤ (2 ^ ℓ)⁻¹
```

### `DPTheory.Papers.Paper07.twoPhase_step2` (`def`, L8052)

```lean
def DPTheory.Papers.Paper07.twoPhase_step2 :
{d ℓ : ℕ} →
  (Fin d → Fin ℓ → Bool) → (Fin ℓ → Bool) → ℕ → ℤ × Option (Fin d) → Fin d → ℤ × Option (Fin d)
:=
fun {d ℓ} evalH b τ st x =>
  if evalH x = b then
    have C' := st.1 + 1;
    (C', if ↑τ ≤ C' ∧ st.2 = none then some x else st.2)
  else st
```

### `DPTheory.Papers.Paper07.twoPhase_run2` (`def`, L8060)

```lean
def DPTheory.Papers.Paper07.twoPhase_run2 :
{d ℓ : ℕ} →
  (Fin d → Fin ℓ → Bool) →
    (Fin ℓ → Bool) →
      ℕ → ℤ × Option (Fin d) → DPTheory.Papers.Paper07.EventStream (Fin d) → ℤ × Option (Fin d)
:=
fun {d ℓ} evalH b τ st l => List.foldl (DPTheory.Papers.Paper07.twoPhase_step2 evalH b τ) st l
```

### `DPTheory.Papers.Paper07.twoPhase_bitSum` (`def`, L8587)

```lean
def DPTheory.Papers.Paper07.twoPhase_bitSum :
{d ℓ : ℕ} → (Fin d → Fin ℓ → Bool) → DPTheory.Papers.Paper07.EventStream (Fin d) → Fin ℓ → ℤ
:=
fun {d ℓ} evalH l j => (List.map (fun x => if evalH x j = true then 1 else 0) l).sum
```

### `DPTheory.Papers.Paper07.TwoPhaseState` (`inductive`, L8670)

```lean
inductive DPTheory.Papers.Paper07.TwoPhaseState : Type → ℕ → ℕ → Type
  | DPTheory.Papers.Paper07.TwoPhaseState.phase1 : {Seed : Type} → {d ℓ : ℕ} → Seed → ℕ → (Fin ℓ → ℤ) → DPTheory.Papers.Paper07.TwoPhaseState Seed d ℓ
  | DPTheory.Papers.Paper07.TwoPhaseState.phase2 : {Seed : Type} →
  {d ℓ : ℕ} →
    Seed → ℕ → (Fin ℓ → Bool) → ℤ → Option (Fin d) → DPTheory.Papers.Paper07.TwoPhaseState Seed d ℓ
```

### `DPTheory.Papers.Paper07.twoPhaseAlg` (`def`, L8677)

```lean
def DPTheory.Papers.Paper07.twoPhaseAlg :
{d n : ℕ} →
  {ε δ β : ℝ} →
    20 ≤ n →
      0 < ε →
        0 < δ →
          δ < 1 / 2 →
            0 < β →
              β < 1 / 2 →
                (H :
                    DPTheory.Papers.Paper07.PairwiseCollisionHash d
                      (DPTheory.Papers.Paper07.twoPhase_ell n δ β)) →
                  DPTheory.Papers.Paper07.OnePassStreamingAlg (Fin d)
                    (DPTheory.Papers.Paper07.TwoPhaseState H.Seed d
                      (DPTheory.Papers.Paper07.twoPhase_ell n δ β))
                    (Option (Fin d))
:=
fun {d n} {ε δ β} hn hε0 hδ0 hδ1 hβ0 hβ1 H =>
  let ℓ := DPTheory.Papers.Paper07.twoPhase_ell n δ β;
  have n₁ := DPTheory.Papers.Paper07.twoPhase_n1 n;
  have τ := DPTheory.Papers.Paper07.twoPhase_tau ε δ;
  have K₁ := DPTheory.Papers.Paper07.twoPhase_K1 n ε δ β;
  have K₂ := DPTheory.Papers.Paper07.twoPhase_K2 ε δ;
  have hℓ := ⋯;
  have hεℓ := ⋯;
  have μ₁ := DPTheory.Papers.Paper07.iidPMF ℓ (DPTheory.discLapPMF (ε / ↑ℓ) hεℓ);
  have μ₂ := DPTheory.discLapPMF ε hε0;
  {
    init :=
      H.seedPMF.bind fun h =>
        PMF.map
          (fun Z₁ =>
            DPTheory.Papers.Paper07.TwoPhaseState.phase1 h 0 fun j =>
              DPTheory.Papers.Paper07.clipInt K₁ (Z₁ j))
          μ₁,
    step := fun st x =>
      match st with
      | DPTheory.Papers.Paper07.TwoPhaseState.phase1 h s A =>
        have A' := fun j => A j + if H.eval h x j = true then 1 else 0;
        if s + 1 < n₁ then PMF.pure (DPTheory.Papers.Paper07.TwoPhaseState.phase1 h (s + 1) A')
        else
          μ₁.bind fun Z₁' =>
            have b := fun j =>
              decide (↑n₁ ≤ 2 * (A' j + DPTheory.Papers.Paper07.clipInt K₁ (Z₁' j)));
            PMF.map
              (fun Z₂ =>
                DPTheory.Papers.Paper07.TwoPhaseState.phase2 h (s + 1) b
                  (DPTheory.Papers.Paper07.clipInt K₂ Z₂) none)
              μ₂
      | DPTheory.Papers.Paper07.TwoPhaseState.phase2 h s b C R =>
        have res := DPTheory.Papers.Paper07.twoPhase_step2 (H.eval h) b τ (C, R) x;
        PMF.pure (DPTheory.Papers.Paper07.TwoPhaseState.phase2 h (s + 1) b res.1 res.2),
    out := fun st =>
      match st with
      | DPTheory.Papers.Paper07.TwoPhaseState.phase1 h step A => PMF.pure none
      | DPTheory.Papers.Paper07.TwoPhaseState.phase2 h step b C R =>
        PMF.map
          (fun Zout =>
            if R ≠ none ∧ 2 * ↑τ ≤ C + DPTheory.Papers.Paper07.clipInt K₂ Zout then R else none)
          μ₂ }
```

### `DPTheory.Papers.Paper07.affineGF2Hash` (`def`, L10291)

```lean
def DPTheory.Papers.Paper07.affineGF2Hash :
(d ℓ : ℕ) → 1 ≤ ℓ → DPTheory.Papers.Paper07.PairwiseCollisionHash d ℓ
:=
fun d ℓ hℓ =>
  let r := max (Nat.clog 2 d) ℓ;
  have hr := ⋯;
  have hd := ⋯;
  have hB := ⋯;
  have hdvd := ⋯;
  have hcardBits := ⋯;
  let eBits := (Fintype.equivFinOfCardEq hcardBits).symm;
  have this := ⋯;
  { Seed := Fin 2 → DPTheory.Papers.Paper07.GF2 r, fintypeSeed := inferInstance,
    decEqSeed := Classical.decEq (Fin 2 → DPTheory.Papers.Paper07.GF2 r),
    eval := fun a u => eBits (DPTheory.Papers.Paper07.polyHashEval hr hd hB a u),
    seedPMF := DPTheory.Papers.Paper07.uniformFintypePMF (Fin 2 → DPTheory.Papers.Paper07.GF2 r),
    collision_le := ⋯ }
```

### `DPTheory.Papers.Paper07.TwoPhaseFiniteState` (`abbrev`, L10429)

```lean
abbrev DPTheory.Papers.Paper07.TwoPhaseFiniteState :
Type → ℕ → ℕ → ℕ → ℕ → ℕ → Type
:=
fun Seed d n ℓ K₁ K₂ =>
  Seed ×
      Fin (DPTheory.Papers.Paper07.twoPhase_n1 n + 1) ×
        (Fin ℓ → Fin (2 * K₁ + DPTheory.Papers.Paper07.twoPhase_n1 n + 1)) ⊕
    Seed ×
      Fin (DPTheory.Papers.Paper07.twoPhase_n2 n + 1) ×
        (Fin ℓ → Bool) × Fin (2 * K₂ + DPTheory.Papers.Paper07.twoPhase_n2 n + 1) × Option (Fin d)
```

### `DPTheory.Papers.Paper07.TwoPhaseFiniteState.toState` (`def`, L10440)

```lean
def DPTheory.Papers.Paper07.TwoPhaseFiniteState.toState :
{Seed : Type} →
  {d n ℓ K₁ K₂ : ℕ} →
    DPTheory.Papers.Paper07.TwoPhaseFiniteState Seed d n ℓ K₁ K₂ →
      DPTheory.Papers.Paper07.TwoPhaseState Seed d ℓ
:=
fun {Seed} {d n ℓ K₁ K₂} x =>
  match x with
  | Sum.inl (h, s, A) => DPTheory.Papers.Paper07.TwoPhaseState.phase1 h ↑s fun j => ↑↑(A j) - ↑K₁
  | Sum.inr (h, sOff, b, C, R) =>
    DPTheory.Papers.Paper07.TwoPhaseState.phase2 h (DPTheory.Papers.Paper07.twoPhase_n1 n + ↑sOff) b
      (↑↑C - ↑K₂) R
```

### `DPTheory.Papers.Paper07.twoPhase_minN` (`def`, L10645)

```lean
def DPTheory.Papers.Paper07.twoPhase_minN :
ℝ → ℝ → ℝ → ℕ
:=
fun ε δ β => ⌈10000 * Real.log (20 / (ε * min δ β)) ^ 2 / ε⌉₊
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (196)

### `DPTheory.Papers.Paper07.eventSubstAdj_refl` (`theorem`, L180)

```lean
theorem DPTheory.Papers.Paper07.eventSubstAdj_refl :
∀ {X : Type u_1} (σ : DPTheory.Papers.Paper07.EventStream X),
  DPTheory.Papers.Paper07.EventSubstAdj σ σ
```

### `DPTheory.Papers.Paper07.eventSubstAdj_symm` (`theorem`, L183)

```lean
theorem DPTheory.Papers.Paper07.eventSubstAdj_symm :
∀ {X : Type u_1} {σ σ' : DPTheory.Papers.Paper07.EventStream X},
  DPTheory.Papers.Paper07.EventSubstAdj σ σ' → DPTheory.Papers.Paper07.EventSubstAdj σ' σ
```

### `DPTheory.Papers.Paper07.eventSubstAdj_ofFn_of_hammingAdj` (`theorem`, L188)

```lean
theorem DPTheory.Papers.Paper07.eventSubstAdj_ofFn_of_hammingAdj :
∀ {n : ℕ} {X : Type u_1} [inst : DecidableEq X] {σ σ' : Fin n → X},
  DPTheory.HammingAdj σ σ' → DPTheory.Papers.Paper07.EventSubstAdj (List.ofFn σ) (List.ofFn σ')
```

### `DPTheory.Papers.Paper07.eventAddRemoveAdj_refl` (`theorem`, L219)

```lean
theorem DPTheory.Papers.Paper07.eventAddRemoveAdj_refl :
∀ {X : Type u_1} (σ : DPTheory.Papers.Paper07.EventStream X),
  DPTheory.Papers.Paper07.EventAddRemoveAdj σ σ
```

### `DPTheory.Papers.Paper07.eventAddRemoveAdj_symm` (`theorem`, L222)

```lean
theorem DPTheory.Papers.Paper07.eventAddRemoveAdj_symm :
∀ {X : Type u_1} {σ σ' : DPTheory.Papers.Paper07.EventStream X},
  DPTheory.Papers.Paper07.EventAddRemoveAdj σ σ' → DPTheory.Papers.Paper07.EventAddRemoveAdj σ' σ
```

### `DPTheory.Papers.Paper07.eventAdj_refl` (`theorem`, L234)

```lean
theorem DPTheory.Papers.Paper07.eventAdj_refl :
∀ {X : Type u_1} (σ : DPTheory.Papers.Paper07.EventStream X), DPTheory.Papers.Paper07.EventAdj σ σ
```

### `DPTheory.Papers.Paper07.eventAdj_symm` (`theorem`, L237)

```lean
theorem DPTheory.Papers.Paper07.eventAdj_symm :
∀ {X : Type u_1} {σ σ' : DPTheory.Papers.Paper07.EventStream X},
  DPTheory.Papers.Paper07.EventAdj σ σ' → DPTheory.Papers.Paper07.EventAdj σ' σ
```

### `DPTheory.Papers.Paper07.removeUser_length_le` (`theorem`, L251)

```lean
theorem DPTheory.Papers.Paper07.removeUser_length_le :
∀ {U : Type u_1} {X : Type u_2} [inst : DecidableEq U] (u : U)
  (σ : DPTheory.Papers.Paper07.UserStream U X),
  List.length (DPTheory.Papers.Paper07.removeUser u σ) ≤ List.length σ
```

### `DPTheory.Papers.Paper07.userAddRemoveAdj_refl` (`theorem`, L260)

```lean
theorem DPTheory.Papers.Paper07.userAddRemoveAdj_refl :
∀ {U : Type u_1} {X : Type u_2} [inst : DecidableEq U] (σ : DPTheory.Papers.Paper07.UserStream U X),
  DPTheory.Papers.Paper07.UserAddRemoveAdj σ σ
```

### `DPTheory.Papers.Paper07.userAddRemoveAdj_symm` (`theorem`, L263)

```lean
theorem DPTheory.Papers.Paper07.userAddRemoveAdj_symm :
∀ {U : Type u_1} {X : Type u_2} [inst : DecidableEq U]
  {σ σ' : DPTheory.Papers.Paper07.UserStream U X},
  DPTheory.Papers.Paper07.UserAddRemoveAdj σ σ' → DPTheory.Papers.Paper07.UserAddRemoveAdj σ' σ
```

### `DPTheory.Papers.Paper07.userAddRemoveAdj_removeUser` (`theorem`, L270)

```lean
theorem DPTheory.Papers.Paper07.userAddRemoveAdj_removeUser :
∀ {U : Type u_1} {X : Type u_2} [inst : DecidableEq U] (u : U)
  (σ : DPTheory.Papers.Paper07.UserStream U X),
  DPTheory.Papers.Paper07.UserAddRemoveAdj σ (DPTheory.Papers.Paper07.removeUser u σ)
```

### `DPTheory.Papers.Paper07.boundedUserAdj_refl` (`theorem`, L279)

```lean
theorem DPTheory.Papers.Paper07.boundedUserAdj_refl :
∀ {U : Type u_1} {X : Type u_2} [inst : DecidableEq U] (T : ℕ)
  (σ : DPTheory.Papers.Paper07.BoundedUserStream U X T),
  DPTheory.Papers.Paper07.BoundedUserAdj T σ σ
```

### `DPTheory.Papers.Paper07.boundedUserAdj_symm` (`theorem`, L283)

```lean
theorem DPTheory.Papers.Paper07.boundedUserAdj_symm :
∀ {U : Type u_1} {X : Type u_2} [inst : DecidableEq U] {T : ℕ}
  {σ σ' : DPTheory.Papers.Paper07.BoundedUserStream U X T},
  DPTheory.Papers.Paper07.BoundedUserAdj T σ σ' → DPTheory.Papers.Paper07.BoundedUserAdj T σ' σ
```

### `DPTheory.Papers.Paper07.removeUsers_length_le` (`theorem`, L293)

```lean
theorem DPTheory.Papers.Paper07.removeUsers_length_le :
∀ {U : Type u_1} {X : Type u_2} [inst : DecidableEq U] (us : List U)
  (σ : DPTheory.Papers.Paper07.UserStream U X),
  List.length (DPTheory.Papers.Paper07.removeUsers us σ) ≤ List.length σ
```

### `DPTheory.Papers.Paper07.removeUsers_eq_filter` (`theorem`, L300)

```lean
theorem DPTheory.Papers.Paper07.removeUsers_eq_filter :
∀ {U : Type u_1} {X : Type u_2} [inst : DecidableEq U] (us : List U)
  (σ : DPTheory.Papers.Paper07.UserStream U X),
  DPTheory.Papers.Paper07.removeUsers us σ = List.filter (fun p => decide (p.1 ∉ us)) σ
```

### `DPTheory.Papers.Paper07.adjChain_removeUsers` (`theorem`, L312)

```lean
theorem DPTheory.Papers.Paper07.adjChain_removeUsers :
∀ {U : Type u_1} {X : Type u_2} [inst : DecidableEq U] {T : ℕ} (us : List U)
  (σ : DPTheory.Papers.Paper07.BoundedUserStream U X T),
  DPTheory.AdjChain (DPTheory.Papers.Paper07.BoundedUserAdj T) us.length σ
    ⟨DPTheory.Papers.Paper07.removeUsers us ↑σ, ⋯⟩
```

### `DPTheory.Papers.Paper07.onePerUser_filter` (`theorem`, L338)

```lean
theorem DPTheory.Papers.Paper07.onePerUser_filter :
∀ {U : Type u_1} {X : Type u_2} {σ : DPTheory.Papers.Paper07.UserStream U X},
  DPTheory.Papers.Paper07.OnePerUser σ →
    ∀ (p : U × X → Bool), DPTheory.Papers.Paper07.OnePerUser (List.filter p σ)
```

### `DPTheory.Papers.Paper07.onePerUser_removeUser` (`theorem`, L343)

```lean
theorem DPTheory.Papers.Paper07.onePerUser_removeUser :
∀ {U : Type u_1} {X : Type u_2} [inst : DecidableEq U] {σ : DPTheory.Papers.Paper07.UserStream U X},
  DPTheory.Papers.Paper07.OnePerUser σ →
    ∀ (u : U), DPTheory.Papers.Paper07.OnePerUser (DPTheory.Papers.Paper07.removeUser u σ)
```

### `DPTheory.Papers.Paper07.MultiPassStreamingAlg.runPassFrom_append` (`theorem`, L369)

```lean
theorem DPTheory.Papers.Paper07.MultiPassStreamingAlg.runPassFrom_append :
∀ {α : Type u_1} {S : Type u_2} {Y : Type u_3} [inst : Fintype S] [inst_1 : Nonempty S] {R : ℕ}
  (A : DPTheory.Papers.Paper07.MultiPassStreamingAlg α S Y R) (r : Fin R) (s : S) (σ₁ σ₂ : List α),
  A.runPassFrom r s (σ₁ ++ σ₂) = (A.runPassFrom r s σ₁).bind fun s' => A.runPassFrom r s' σ₂
```

### `DPTheory.Papers.Paper07.OnePassStreamingAlg.runFrom_append` (`theorem`, L418)

```lean
theorem DPTheory.Papers.Paper07.OnePassStreamingAlg.runFrom_append :
∀ {α : Type u_1} {S : Type u_2} {Y : Type u_3}
  (A : DPTheory.Papers.Paper07.OnePassStreamingAlg α S Y) (s : S) (σ₁ σ₂ : List α),
  A.runFrom s (σ₁ ++ σ₂) = (A.runFrom s σ₁).bind fun s' => A.runFrom s' σ₂
```

### `DPTheory.Papers.Paper07.OnePassStreamingAlg.intrusionJoint_map_fst` (`theorem`, L447)

```lean
theorem DPTheory.Papers.Paper07.OnePassStreamingAlg.intrusionJoint_map_fst :
∀ {α : Type u_1} {S : Type u_2} {Y : Type u_3}
  (A : DPTheory.Papers.Paper07.OnePassStreamingAlg α S Y) (σ : List α) (t : ℕ),
  PMF.map Prod.fst (A.intrusionJoint σ t) = A.stateAfter (List.take t σ)
```

### `DPTheory.Papers.Paper07.OnePassStreamingAlg.intrusionJoint_map_snd` (`theorem`, L466)

```lean
theorem DPTheory.Papers.Paper07.OnePassStreamingAlg.intrusionJoint_map_snd :
∀ {α : Type u_1} {S : Type u_2} {Y : Type u_3}
  (A : DPTheory.Papers.Paper07.OnePassStreamingAlg α S Y) (σ : List α) (t : ℕ),
  PMF.map Prod.snd (A.intrusionJoint σ t) = A.eval σ
```

### `DPTheory.Papers.Paper07.OnePassStreamingAlg.eval_append` (`theorem`, L491)

```lean
theorem DPTheory.Papers.Paper07.OnePassStreamingAlg.eval_append :
∀ {α : Type u_1} {S : Type u_2} {Y : Type u_3}
  (A : DPTheory.Papers.Paper07.OnePassStreamingAlg α S Y) (σ₁ σ₂ : List α),
  A.eval (σ₁ ++ σ₂) = (A.stateAfter σ₁).bind fun m => A.suffixOut m σ₂
```

### `DPTheory.Papers.Paper07.pmf_map_toMeasure_general` (`theorem`, L508)

```lean
theorem DPTheory.Papers.Paper07.pmf_map_toMeasure_general :
∀ {β : Type u_1} {γ : Type u_2} [inst : MeasurableSpace β] [inst_1 : MeasurableSpace γ] (p : PMF β)
  {f : β → γ}, Measurable f → (PMF.map f p).toMeasure = MeasureTheory.Measure.map f p.toMeasure
```

### `DPTheory.Papers.Paper07.PanPrivateFixed.state_dp` (`theorem`, L574)

```lean
theorem DPTheory.Papers.Paper07.PanPrivateFixed.state_dp :
∀ {α : Type u_1} {S : Type u_2} {Y : Type u_3} [inst : DecidableEq α] [inst_1 : MeasurableSpace S]
  [inst_2 : MeasurableSpace Y] {A : DPTheory.Papers.Paper07.OnePassStreamingAlg α S Y} {n : ℕ}
  {ε δ : ℝ},
  DPTheory.Papers.Paper07.PanPrivateFixed A n ε δ →
    ∀ (t : Fin (n + 1)),
      DPTheory.ProbApproxDP (fun σ => (A.stateAfter (List.take (↑t) (List.ofFn σ))).toMeasure)
        DPTheory.HammingAdj ε δ
```

### `DPTheory.Papers.Paper07.PanPrivateFixed.output_dp` (`theorem`, L592)

```lean
theorem DPTheory.Papers.Paper07.PanPrivateFixed.output_dp :
∀ {α : Type u_1} {S : Type u_2} {Y : Type u_3} [inst : DecidableEq α] [inst_1 : MeasurableSpace S]
  [inst_2 : MeasurableSpace Y] {A : DPTheory.Papers.Paper07.OnePassStreamingAlg α S Y} {n : ℕ}
  {ε δ : ℝ},
  DPTheory.Papers.Paper07.PanPrivateFixed A n ε δ →
    DPTheory.ProbApproxDP (fun σ => (A.eval (List.ofFn σ)).toMeasure) DPTheory.HammingAdj ε δ
```

### `DPTheory.Papers.Paper07.PanPrivate.prefix_state_dp` (`theorem`, L609)

```lean
theorem DPTheory.Papers.Paper07.PanPrivate.prefix_state_dp :
∀ {α : Type u_1} {S : Type u_2} {Y : Type u_3} [inst : MeasurableSpace S]
  [inst_1 : MeasurableSpace Y] {A : DPTheory.Papers.Paper07.OnePassStreamingAlg α S Y}
  {Adj : List α → List α → Prop} {T : ℕ} {ε δ : ℝ},
  DPTheory.Papers.Paper07.PanPrivate A Adj T ε δ →
    ∀ {t : ℕ},
      t ≤ T →
        DPTheory.ProbApproxDP (fun σ => (A.stateAfter ↑σ).toMeasure) (fun σ σ' => Adj ↑σ ↑σ') ε δ
```

### `DPTheory.Papers.Paper07.sum_exp_le_mul_exp` (`theorem`, L635)

```lean
theorem DPTheory.Papers.Paper07.sum_exp_le_mul_exp :
∀ {ε : ℝ}, 0 ≤ ε → ∀ (k : ℕ), ∑ j ∈ Finset.range k, Real.exp (↑j * ε) ≤ ↑k * Real.exp (↑k * ε)
```

### `DPTheory.Papers.Paper07.two_sided_group_privacy_upper` (`theorem`, L647)

```lean
theorem DPTheory.Papers.Paper07.two_sided_group_privacy_upper :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {M : α → MeasureTheory.Measure β}
  {Adj : α → α → Prop} {ε δ : ℝ},
  DPTheory.ProbApproxDP M Adj ε δ →
    0 < ε →
      ∀ {k : ℕ} {σ₀ σ_k : α},
        DPTheory.AdjChain Adj k σ₀ σ_k →
          ∀ {E : Set β},
            MeasurableSet E →
              ((M σ₀) E).toReal ≤
                  Real.exp (↑k * ε) * ((M σ_k) E).toReal +
                    (Real.exp (↑k * ε) - 1) / (Real.exp ε - 1) * δ ∧
                Real.exp (↑k * ε) * ((M σ_k) E).toReal +
                    (Real.exp (↑k * ε) - 1) / (Real.exp ε - 1) * δ ≤
                  Real.exp (↑k * ε) * (((M σ_k) E).toReal + ↑k * δ)
```

### `DPTheory.Papers.Paper07.two_sided_group_privacy_lower` (`theorem`, L678)

```lean
theorem DPTheory.Papers.Paper07.two_sided_group_privacy_lower :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {M : α → MeasureTheory.Measure β}
  {Adj : α → α → Prop} {ε δ : ℝ},
  DPTheory.ProbApproxDP M Adj ε δ →
    0 < ε →
      ∀ {k : ℕ} {σ₀ σ_k : α},
        DPTheory.AdjChain Adj k σ₀ σ_k →
          ∀ {E : Set β},
            MeasurableSet E → Real.exp (-(↑k * ε)) * ((M σ₀) E).toReal - ↑k * δ ≤ ((M σ_k) E).toReal
```

### `DPTheory.Papers.Paper07.binarySum_eq_length_of_all_true` (`theorem`, L707)

```lean
theorem DPTheory.Papers.Paper07.binarySum_eq_length_of_all_true :
∀ {U : Type u_1} {σ : DPTheory.Papers.Paper07.UserStream U Bool},
  (∀ p ∈ σ, p.2 = true) → DPTheory.Papers.Paper07.binarySum σ = List.length σ
```

### `DPTheory.Papers.Paper07.lp_norm_one_item_eq` (`theorem`, L715)

```lean
theorem DPTheory.Papers.Paper07.lp_norm_one_item_eq :
∀ (n : ℕ) {p : ℝ}, 1 ≤ p → (↑n ^ p) ^ (1 / p) = ↑n
```

### `DPTheory.Papers.Paper07.disjWeight_le_of_NO` (`theorem`, L756)

```lean
theorem DPTheory.Papers.Paper07.disjWeight_le_of_NO :
∀ {M L' : ℕ} {A : Fin L' → Finset (Fin M)},
  DPTheory.Papers.Paper07.IsDisjNO M L' A → DPTheory.Papers.Paper07.disjWeight A ≤ M
```

### `DPTheory.Papers.Paper07.disjWeight_le_of_YES` (`theorem`, L765)

```lean
theorem DPTheory.Papers.Paper07.disjWeight_le_of_YES :
∀ {M L' : ℕ} {A : Fin L' → Finset (Fin M)},
  DPTheory.Papers.Paper07.IsDisjYES M L' A → DPTheory.Papers.Paper07.disjWeight A ≤ M + L'
```

### `DPTheory.Papers.Paper07.log_five_fourths_bounds` (`theorem`, L847)

```lean
theorem DPTheory.Papers.Paper07.log_five_fourths_bounds :
0.223 < Real.log (5 / 4) ∧ Real.log (5 / 4) < 0.225
```

### `DPTheory.Papers.Paper07.thm1_param_bounds` (`theorem`, L869)

```lean
theorem DPTheory.Papers.Paper07.thm1_param_bounds :
∀ {T : ℕ} {ε Δ : ℝ},
  0 < ε →
    ε ≤ Real.log (5 / 4) →
      100 ≤ T →
        1 / (2 * ε) ≤ Δ →
          Δ ≤ ↑T / 20 →
            have g := DPTheory.Papers.Paper07.thm1_g ε;
            have L' := DPTheory.Papers.Paper07.thm1_L' ε Δ;
            have M := DPTheory.Papers.Paper07.thm1_M T ε Δ;
            1 ≤ g ∧
              ↑g ≤ Real.log (5 / 4) / ε ∧
                Real.log (5 / 4) / (2 * ε) ≤ ↑g ∧
                  5 ≤ L' ∧
                    2 * Δ + 1 ≤ ↑g * ↑L' ∧
                      ↑g * ↑L' < 3 * Δ ∧
                        g * (M + L') ≤ T ∧
                          ↑T / (2 * ↑g) < ↑M ∧ ↑g * ↑L' ^ 2 < 18 / Real.log (5 / 4) * ε * Δ ^ 2
```

### `DPTheory.Papers.Paper07.dupUserId_injective` (`theorem`, L996)

```lean
theorem DPTheory.Papers.Paper07.dupUserId_injective :
∀ {M g N : ℕ} (hN : g * M ≤ N),
  Function.Injective fun p => DPTheory.Papers.Paper07.dupUserId hN p.1 p.2
```

### `DPTheory.Papers.Paper07.mem_finsetToList` (`theorem`, L1014)

```lean
theorem DPTheory.Papers.Paper07.mem_finsetToList :
∀ {M : ℕ} (S : Finset (Fin M)) (u : Fin M), u ∈ DPTheory.Papers.Paper07.finsetToList S ↔ u ∈ S
```

### `DPTheory.Papers.Paper07.nodup_finsetToList` (`theorem`, L1018)

```lean
theorem DPTheory.Papers.Paper07.nodup_finsetToList :
∀ {M : ℕ} (S : Finset (Fin M)), (DPTheory.Papers.Paper07.finsetToList S).Nodup
```

### `DPTheory.Papers.Paper07.length_finsetToList` (`theorem`, L1021)

```lean
theorem DPTheory.Papers.Paper07.length_finsetToList :
∀ {M : ℕ} (S : Finset (Fin M)), (DPTheory.Papers.Paper07.finsetToList S).length = S.card
```

### `DPTheory.Papers.Paper07.playerBlock_length` (`theorem`, L1036)

```lean
theorem DPTheory.Papers.Paper07.playerBlock_length :
∀ {M g N : ℕ} (hN : g * M ≤ N) (S : Finset (Fin M)),
  List.length (DPTheory.Papers.Paper07.playerBlock hN S) = g * S.card
```

### `DPTheory.Papers.Paper07.playerBlock_all_true` (`theorem`, L1046)

```lean
theorem DPTheory.Papers.Paper07.playerBlock_all_true :
∀ {M g N : ℕ} (hN : g * M ≤ N) (S : Finset (Fin M)) {p : Fin N × Bool},
  p ∈ DPTheory.Papers.Paper07.playerBlock hN S → p.2 = true
```

### `DPTheory.Papers.Paper07.mem_playerBlock_fst_iff` (`theorem`, L1053)

```lean
theorem DPTheory.Papers.Paper07.mem_playerBlock_fst_iff :
∀ {M g N : ℕ} (hN : g * M ≤ N) (S : Finset (Fin M)) (uid : Fin N),
  uid ∈ List.map Prod.fst (DPTheory.Papers.Paper07.playerBlock hN S) ↔
    ∃ u ∈ S, ∃ r, uid = DPTheory.Papers.Paper07.dupUserId hN u r
```

### `DPTheory.Papers.Paper07.playerBlock_onePerUser` (`theorem`, L1065)

```lean
theorem DPTheory.Papers.Paper07.playerBlock_onePerUser :
∀ {M g N : ℕ} (hN : g * M ≤ N) (S : Finset (Fin M)),
  DPTheory.Papers.Paper07.OnePerUser (DPTheory.Papers.Paper07.playerBlock hN S)
```

### `DPTheory.Papers.Paper07.disjStream_length` (`theorem`, L1088)

```lean
theorem DPTheory.Papers.Paper07.disjStream_length :
∀ {M L' g N : ℕ} (hN : g * M ≤ N) (A : Fin L' → Finset (Fin M)),
  List.length (DPTheory.Papers.Paper07.disjStream hN A) = g * DPTheory.Papers.Paper07.disjWeight A
```

### `DPTheory.Papers.Paper07.disjStream_all_true` (`theorem`, L1101)

```lean
theorem DPTheory.Papers.Paper07.disjStream_all_true :
∀ {M L' g N : ℕ} (hN : g * M ≤ N) (A : Fin L' → Finset (Fin M)) {p : Fin N × Bool},
  p ∈ DPTheory.Papers.Paper07.disjStream hN A → p.2 = true
```

### `DPTheory.Papers.Paper07.disjStream_binarySum` (`theorem`, L1108)

```lean
theorem DPTheory.Papers.Paper07.disjStream_binarySum :
∀ {M L' g N : ℕ} (hN : g * M ≤ N) (A : Fin L' → Finset (Fin M)),
  DPTheory.Papers.Paper07.binarySum (DPTheory.Papers.Paper07.disjStream hN A) =
    g * DPTheory.Papers.Paper07.disjWeight A
```

### `DPTheory.Papers.Paper07.disjStream_onePerUser_of_NO` (`theorem`, L1113)

```lean
theorem DPTheory.Papers.Paper07.disjStream_onePerUser_of_NO :
∀ {M L' g N : ℕ} (hN : g * M ≤ N) {A : Fin L' → Finset (Fin M)},
  DPTheory.Papers.Paper07.IsDisjNO M L' A →
    DPTheory.Papers.Paper07.OnePerUser (DPTheory.Papers.Paper07.disjStream hN A)
```

### `DPTheory.Papers.Paper07.collidingUsers_length` (`theorem`, L1133)

```lean
theorem DPTheory.Papers.Paper07.collidingUsers_length :
∀ {M g N : ℕ} (hN : g * M ≤ N) (uStar : Fin M),
  (DPTheory.Papers.Paper07.collidingUsers hN uStar).length = g
```

### `DPTheory.Papers.Paper07.removeUsers_playerBlock` (`theorem`, L1137)

```lean
theorem DPTheory.Papers.Paper07.removeUsers_playerBlock :
∀ {M g N : ℕ} (hN : g * M ≤ N) (uStar : Fin M) (S : Finset (Fin M)),
  DPTheory.Papers.Paper07.removeUsers (DPTheory.Papers.Paper07.collidingUsers hN uStar)
      (DPTheory.Papers.Paper07.playerBlock hN S) =
    DPTheory.Papers.Paper07.playerBlock hN (S.erase uStar)
```

### `DPTheory.Papers.Paper07.disjStream_yes_base` (`theorem`, L1184)

```lean
theorem DPTheory.Papers.Paper07.disjStream_yes_base :
∀ {M L' g N : ℕ} (hN : g * M ≤ N) {A : Fin L' → Finset (Fin M)} {uStar : Fin M},
  (∀ (j : Fin L'), uStar ∈ A j) →
    (∀ (j₁ j₂ : Fin L'), j₁ ≠ j₂ → Disjoint ((A j₁).erase uStar) ((A j₂).erase uStar)) →
      have σBase :=
        DPTheory.Papers.Paper07.removeUsers (DPTheory.Papers.Paper07.collidingUsers hN uStar)
          (DPTheory.Papers.Paper07.disjStream hN A);
      (σBase = DPTheory.Papers.Paper07.disjStream hN fun j => (A j).erase uStar) ∧
        DPTheory.Papers.Paper07.OnePerUser σBase ∧
          DPTheory.Papers.Paper07.binarySum σBase + g * L' =
            g * DPTheory.Papers.Paper07.disjWeight A
```

### `DPTheory.Papers.Paper07.streamToBlackboard_commBits` (`theorem`, L1268)

```lean
theorem DPTheory.Papers.Paper07.streamToBlackboard_commBits :
∀ {M L' g N T R : ℕ} {S : Type} [inst : Fintype S] [inst_1 : Nonempty S] (hN : g * M ≤ N)
  (hL' : 0 < L') (hR : 0 < R) (Δ : ℝ)
  (Alg : DPTheory.Papers.Paper07.MultiPassStreamingAlg (Fin N × Bool) S ℝ R),
  (DPTheory.Papers.Paper07.streamToBlackboard hN hL' hR Δ Alg).commBits ≤
    L' * (R * Alg.spaceBits + Nat.clog 2 (T + 1))
```

### `DPTheory.Papers.Paper07.streamToBlackboard_eval_eq` (`theorem`, L1379)

```lean
theorem DPTheory.Papers.Paper07.streamToBlackboard_eval_eq :
∀ {M L' g N T R : ℕ} {S : Type} [inst : Fintype S] [inst_1 : Nonempty S] (hN : g * M ≤ N)
  (hL' : 0 < L') (hR : 0 < R) (Δ : ℝ)
  (Alg : DPTheory.Papers.Paper07.MultiPassStreamingAlg (Fin N × Bool) S ℝ R)
  (A : Fin L' → Finset (Fin M)),
  DPTheory.Papers.Paper07.disjWeight A ≤ T →
    (DPTheory.Papers.Paper07.streamToBlackboard hN hL' hR Δ Alg).eval A =
      PMF.map (fun y => decide (y ≤ ↑g * ↑(DPTheory.Papers.Paper07.disjWeight A) - Δ - 1))
        (Alg.eval (DPTheory.Papers.Paper07.disjStream hN A))
```

### `DPTheory.Papers.Paper07.pmf_map_bool_true_toReal` (`theorem`, L1688)

```lean
theorem DPTheory.Papers.Paper07.pmf_map_bool_true_toReal :
∀ {α : Type u_1} [inst : MeasurableSpace α] [DiscreteMeasurableSpace α] (p : PMF α) (P : α → Bool),
  ((PMF.map P p).toMeasure {true}).toReal = (p.toMeasure {x | P x = true}).toReal
```

### `DPTheory.Papers.Paper07.pmf_map_bool_false_toReal` (`theorem`, L1696)

```lean
theorem DPTheory.Papers.Paper07.pmf_map_bool_false_toReal :
∀ {α : Type u_1} [inst : MeasurableSpace α] [DiscreteMeasurableSpace α] (p : PMF α) (P : α → Bool),
  ((PMF.map P p).toMeasure {false}).toReal = (p.toMeasure {x | P x = false}).toReal
```

### `DPTheory.Papers.Paper07.theorem1_disj_reduction_solves` (`theorem`, L1702)

```lean
theorem DPTheory.Papers.Paper07.theorem1_disj_reduction_solves :
∀ {T N R : ℕ} {S : Type} [inst : Fintype S] [inst_1 : Nonempty S] {ε δ β Δ : ℝ} (hε0 : 0 < ε)
  (hε1 : ε ≤ Real.log (5 / 4)),
  0 ≤ δ →
    δ ≤ ε / 20 →
      0 ≤ β →
        β ≤ 4e-2 →
          ∀ (hT : 100 ≤ T) (hN : T ≤ N) (hR : 0 < R) (hΔlo : 1 / (2 * ε) ≤ Δ) (hΔhi : Δ ≤ ↑T / 20)
            (Alg : DPTheory.Papers.Paper07.MultiPassStreamingAlg (Fin N × Bool) S ℝ R),
            DPTheory.ProbApproxDP (fun σ => (Alg.eval ↑σ).toMeasure)
                (DPTheory.Papers.Paper07.BoundedUserAdj T) ε δ →
              DPTheory.Papers.Paper07.AdditiveUtilityOnOnePerUser Alg
                  (fun σ => ↑(DPTheory.Papers.Paper07.binarySum σ)) T Δ β →
                let g := DPTheory.Papers.Paper07.thm1_g ε;
                let L' := DPTheory.Papers.Paper07.thm1_L' ε Δ;
                let M := DPTheory.Papers.Paper07.thm1_M T ε Δ;
                have hML' := ⋯;
                have hGM := ⋯;
                have hL'pos := ⋯;
                (DPTheory.Papers.Paper07.streamToBlackboard hGM hL'pos hR Δ Alg).SolvesDISJ (1 / 4)
```

### `DPTheory.Papers.Paper07.theorem1_multipass_lower_bound` (`theorem`, L1871)

```lean
theorem DPTheory.Papers.Paper07.theorem1_multipass_lower_bound :
∀ {T N R : ℕ} {S : Type} [inst : Fintype S] [inst_1 : Nonempty S] {ε δ β Δ c₀ : ℝ},
  0 < ε →
    ε ≤ Real.log (5 / 4) →
      0 ≤ δ →
        δ ≤ ε / 20 →
          0 ≤ β →
            β ≤ 4e-2 →
              100 ≤ T →
                T ≤ N →
                  0 < R →
                    1 / (2 * ε) ≤ Δ →
                      Δ ≤ ↑T / 20 →
                        0 < c₀ →
                          ∀
                            (Alg :
                              DPTheory.Papers.Paper07.MultiPassStreamingAlg (Fin N × Bool) S ℝ R),
                            DPTheory.ProbApproxDP (fun σ => (Alg.eval ↑σ).toMeasure)
                                (DPTheory.Papers.Paper07.BoundedUserAdj T) ε δ →
                              DPTheory.Papers.Paper07.AdditiveUtilityOnOnePerUser Alg
                                  (fun σ => ↑(DPTheory.Papers.Paper07.binarySum σ)) T Δ β →
                                (∀
                                    (P :
                                      DPTheory.Papers.Paper07.BlackboardProtocol
                                        (DPTheory.Papers.Paper07.thm1_M T ε Δ)
                                        (DPTheory.Papers.Paper07.thm1_L' ε Δ)),
                                    P.SolvesDISJ (1 / 4) →
                                      c₀ * ↑(DPTheory.Papers.Paper07.thm1_M T ε Δ) /
                                          ↑(DPTheory.Papers.Paper07.thm1_L' ε Δ) ≤
                                        ↑P.commBits) →
                                  c₀ * Real.log (5 / 4) / 36 * (↑T / (ε * Δ ^ 2)) <
                                    ↑R * ↑Alg.spaceBits + ↑(Nat.clog 2 (T + 1))
```

### `DPTheory.Papers.Paper07.binaryMedian_rank_margins` (`theorem`, L1946)

```lean
theorem DPTheory.Papers.Paper07.binaryMedian_rank_margins :
∀ {U : Type u_1} {σNO σBase : DPTheory.Papers.Paper07.UserStream U Bool} {g W L' k₁ : ℕ} {Δ : ℝ},
  2 * Δ < ↑k₁ →
    ↑k₁ ≤ 2 * Δ + 1 →
      4 * Δ + 2 ≤ ↑g * ↑L' →
        List.countP (fun p => !p.2) σNO = g * W →
          List.length σNO = 2 * (g * W) + k₁ →
            List.countP (fun p => !p.2) σBase = g * W →
              List.length σBase + g * L' = 2 * (g * W) + k₁ →
                (∀ (y : Bool), DPTheory.Papers.Paper07.ValidBinaryMedian σNO Δ y → y = true) ∧
                  ∀ (y : Bool), DPTheory.Papers.Paper07.ValidBinaryMedian σBase Δ y → y = false
```

### `DPTheory.Papers.Paper07.bucketRun_from_eq` (`theorem`, L2001)

```lean
theorem DPTheory.Papers.Paper07.bucketRun_from_eq :
∀ {N B C : ℕ} (h : Fin N → Fin B) (σ : DPTheory.Papers.Paper07.UserStream (Fin N) Bool)
  (st₀ : Fin B → Fin (C + 1)) (b : Fin B),
  ↑(List.foldl (DPTheory.Papers.Paper07.bucketUpdate h) st₀ σ b) =
    min C (↑(st₀ b) + List.countP (fun p => p.2 && decide (h p.1 = b)) σ)
```

### `DPTheory.Papers.Paper07.bucketRun_eq_capped_count` (`theorem`, L2020)

```lean
theorem DPTheory.Papers.Paper07.bucketRun_eq_capped_count :
∀ {N B C : ℕ} (h : Fin N → Fin B) (σ : DPTheory.Papers.Paper07.UserStream (Fin N) Bool) (b : Fin B),
  ↑(DPTheory.Papers.Paper07.bucketRun h σ b) =
    min C (List.countP (fun p => p.2 && decide (h p.1 = b)) σ)
```

### `DPTheory.Papers.Paper07.bucketCapping_state_space_bits` (`theorem`, L2031)

```lean
theorem DPTheory.Papers.Paper07.bucketCapping_state_space_bits :
∀ (B C : ℕ), Nat.clog 2 (Fintype.card (Fin B → Fin (C + 1))) ≤ B * Nat.clog 2 (C + 1)
```

### `DPTheory.Papers.Paper07.bucketRun_removeUser_ne` (`theorem`, L2040)

```lean
theorem DPTheory.Papers.Paper07.bucketRun_removeUser_ne :
∀ {N B C : ℕ} (h : Fin N → Fin B) (σ : DPTheory.Papers.Paper07.UserStream (Fin N) Bool)
  (uStar : Fin N) {b : Fin B},
  b ≠ h uStar →
    ↑(DPTheory.Papers.Paper07.bucketRun h (DPTheory.Papers.Paper07.removeUser uStar σ) b) =
      ↑(DPTheory.Papers.Paper07.bucketRun h σ b)
```

### `DPTheory.Papers.Paper07.bucketSum_user_sensitivity` (`theorem`, L2063)

```lean
theorem DPTheory.Papers.Paper07.bucketSum_user_sensitivity :
∀ {N B C : ℕ} (h : Fin N → Fin B) {σ σ' : DPTheory.Papers.Paper07.UserStream (Fin N) Bool},
  DPTheory.Papers.Paper07.UserAddRemoveAdj σ σ' →
    |↑(DPTheory.Papers.Paper07.bucketSum h σ) - ↑(DPTheory.Papers.Paper07.bucketSum h σ')| ≤ ↑C
```

### `DPTheory.Papers.Paper07.sum_bucket_countP_eq_binarySum` (`theorem`, L2097)

```lean
theorem DPTheory.Papers.Paper07.sum_bucket_countP_eq_binarySum :
∀ {N B : ℕ} (h : Fin N → Fin B) (σ : DPTheory.Papers.Paper07.UserStream (Fin N) Bool),
  ∑ b, List.countP (fun p => p.2 && decide (h p.1 = b)) σ = DPTheory.Papers.Paper07.binarySum σ
```

### `DPTheory.Papers.Paper07.bucketSum_eq_binarySum_of_no_overflow` (`theorem`, L2114)

```lean
theorem DPTheory.Papers.Paper07.bucketSum_eq_binarySum_of_no_overflow :
∀ {N B C : ℕ} (h : Fin N → Fin B) (σ : DPTheory.Papers.Paper07.UserStream (Fin N) Bool),
  (∀ (b : Fin B), List.countP (fun p => p.2 && decide (h p.1 = b)) σ ≤ C) →
    DPTheory.Papers.Paper07.bucketSum h σ = DPTheory.Papers.Paper07.binarySum σ
```

### `DPTheory.Papers.Paper07.pureDP_pmf_mixture` (`theorem`, L2127)

```lean
theorem DPTheory.Papers.Paper07.pureDP_pmf_mixture :
∀ {α : Type u_1} {β : Type u_2} {Seed : Type u_3} [inst : MeasurableSpace β]
  [DiscreteMeasurableSpace β] {Adj : α → α → Prop} {ε : ℝ} (seedPMF : PMF Seed)
  (M : Seed → α → PMF β),
  (∀ (s : Seed), DPTheory.PureDP (fun x => (M s x).toMeasure) Adj ε) →
    DPTheory.PureDP (fun x => (seedPMF.bind fun s => M s x).toMeasure) Adj ε
```

### `DPTheory.Papers.Paper07.bucketCappingMech_probPureDP` (`theorem`, L2151)

```lean
theorem DPTheory.Papers.Paper07.bucketCappingMech_probPureDP :
∀ {N B : ℕ} (hashDist : PMF (Fin N → Fin B)) (C : ℕ) (hC : 0 < C) (ε : ℝ) (hε : 0 < ε),
  DPTheory.ProbPureDP
    (fun σ => (DPTheory.Papers.Paper07.bucketCappingMech hashDist C hC ε hε σ).toMeasure)
    DPTheory.Papers.Paper07.UserAddRemoveAdj ε
```

### `DPTheory.Papers.Paper07.bucketCappingMech_fixedHash_tail` (`theorem`, L2163)

```lean
theorem DPTheory.Papers.Paper07.bucketCappingMech_fixedHash_tail :
∀ {N B : ℕ} (h : Fin N → Fin B) (C : ℕ) (hC : 0 < C) (ε : ℝ) (hε : 0 < ε)
  (σ : DPTheory.Papers.Paper07.UserStream (Fin N) Bool),
  (∀ (b : Fin B), List.countP (fun p => p.2 && decide (h p.1 = b)) σ ≤ C) →
    ∀ (t : ℕ),
      (DPTheory.discLapMech (fun τ => ↑(DPTheory.Papers.Paper07.bucketSum h τ)) C hC ε hε
              σ).toMeasure
          {y | ↑t < |y - ↑(DPTheory.Papers.Paper07.binarySum σ)|} ≤
        ENNReal.ofReal (Real.exp (-(ε / ↑C) * ↑t))
```

### `DPTheory.Papers.Paper07.userAddRemoveAdj_map_not` (`theorem`, L2194)

```lean
theorem DPTheory.Papers.Paper07.userAddRemoveAdj_map_not :
∀ {N : ℕ} {σ σ' : DPTheory.Papers.Paper07.UserStream (Fin N) Bool},
  DPTheory.Papers.Paper07.UserAddRemoveAdj σ σ' →
    DPTheory.Papers.Paper07.UserAddRemoveAdj (List.map (fun p => (p.1, !p.2)) σ)
      (List.map (fun p => (p.1, !p.2)) σ')
```

### `DPTheory.Papers.Paper07.twoArrayMedianMech_probPureDP` (`theorem`, L2209)

```lean
theorem DPTheory.Papers.Paper07.twoArrayMedianMech_probPureDP :
∀ {N B : ℕ} (hashDist : PMF (Fin N → Fin B)) (C : ℕ) (hC : 0 < C) (ε : ℝ) (hε : 0 < ε),
  DPTheory.ProbPureDP
    (fun σ => (DPTheory.Papers.Paper07.twoArrayMedianMech hashDist C hC ε hε σ).toMeasure)
    DPTheory.Papers.Paper07.UserAddRemoveAdj ε
```

### `DPTheory.Papers.Paper07.twoArrayMedian_rank_error` (`theorem`, L2271)

```lean
theorem DPTheory.Papers.Paper07.twoArrayMedian_rank_error :
∀ {N : ℕ} (σ : DPTheory.Papers.Paper07.UserStream (Fin N) Bool) {nHat₀ nHat₁ : ℤ} {Δ : ℝ},
  |↑nHat₀ - ↑(List.countP (fun p => !p.2) σ)| ≤ Δ →
    |↑nHat₁ - ↑(DPTheory.Papers.Paper07.binarySum σ)| ≤ Δ →
      DPTheory.Papers.Paper07.ValidBinaryMedian σ Δ (decide (nHat₀ < nHat₁))
```

### `DPTheory.Papers.Paper07.gf2_card` (`theorem`, L2314)

```lean
theorem DPTheory.Papers.Paper07.gf2_card :
∀ {r : ℕ}, 1 ≤ r → Fintype.card (DPTheory.Papers.Paper07.GF2 r) = 2 ^ r
```

### `DPTheory.Papers.Paper07.polyEval_add` (`theorem`, L2324)

```lean
theorem DPTheory.Papers.Paper07.polyEval_add :
∀ {r k : ℕ} (a b : Fin k → DPTheory.Papers.Paper07.GF2 r) (x : DPTheory.Papers.Paper07.GF2 r),
  DPTheory.Papers.Paper07.polyEval (a + b) x =
    DPTheory.Papers.Paper07.polyEval a x + DPTheory.Papers.Paper07.polyEval b x
```

### `DPTheory.Papers.Paper07.polyEval_surjective` (`theorem`, L2329)

```lean
theorem DPTheory.Papers.Paper07.polyEval_surjective :
∀ {r k m : ℕ},
  m ≤ k →
    ∀ {xs : Fin m → DPTheory.Papers.Paper07.GF2 r},
      Function.Injective xs →
        ∀ (y : Fin m → DPTheory.Papers.Paper07.GF2 r),
          ∃ a, ∀ (i : Fin m), DPTheory.Papers.Paper07.polyEval a (xs i) = y i
```

### `DPTheory.Papers.Paper07.card_filter_polyEval_eq` (`theorem`, L2356)

```lean
theorem DPTheory.Papers.Paper07.card_filter_polyEval_eq :
∀ {r k m : ℕ},
  1 ≤ r →
    m ≤ k →
      ∀ {xs : Fin m → DPTheory.Papers.Paper07.GF2 r},
        Function.Injective xs →
          ∀ (y : Fin m → DPTheory.Papers.Paper07.GF2 r)
            [inst : DecidableEq (DPTheory.Papers.Paper07.GF2 r)],
            {a | ∀ (i : Fin m), DPTheory.Papers.Paper07.polyEval a (xs i) = y i}.card *
                (2 ^ r) ^ m =
              Fintype.card (Fin k → DPTheory.Papers.Paper07.GF2 r)
```

### `DPTheory.Papers.Paper07.uniformFintypePMF_apply` (`theorem`, L2431)

```lean
theorem DPTheory.Papers.Paper07.uniformFintypePMF_apply :
∀ (α : Type u_1) [inst : Fintype α] [inst_1 : Nonempty α] (a : α),
  (DPTheory.Papers.Paper07.uniformFintypePMF α) a = (↑(Fintype.card α))⁻¹
```

### `DPTheory.Papers.Paper07.gf2Embed_injective` (`theorem`, L2435)

```lean
theorem DPTheory.Papers.Paper07.gf2Embed_injective :
∀ {N r : ℕ} (hr : 1 ≤ r) (hN : N ≤ 2 ^ r),
  Function.Injective (DPTheory.Papers.Paper07.gf2Embed hr hN)
```

### `DPTheory.Papers.Paper07.card_filter_gf2Proj_eq` (`theorem`, L2447)

```lean
theorem DPTheory.Papers.Paper07.card_filter_gf2Proj_eq :
∀ {r B : ℕ} (hr : 1 ≤ r) (hB : 1 ≤ B),
  B ∣ 2 ^ r → ∀ (b : Fin B), {x | DPTheory.Papers.Paper07.gf2Proj hr hB x = b}.card = 2 ^ r / B
```

### `DPTheory.Papers.Paper07.polyHash_seed_bits` (`theorem`, L2490)

```lean
theorem DPTheory.Papers.Paper07.polyHash_seed_bits :
∀ (r k : ℕ), 1 ≤ r → Nat.clog 2 (Fintype.card (Fin k → DPTheory.Papers.Paper07.GF2 r)) = k * r
```

### `DPTheory.Papers.Paper07.card_filter_polyHashEval_eq` (`theorem`, L2496)

```lean
theorem DPTheory.Papers.Paper07.card_filter_polyHashEval_eq :
∀ {N B r k m : ℕ} (hr : 1 ≤ r) (hN : N ≤ 2 ^ r) (hB : 1 ≤ B),
  B ∣ 2 ^ r →
    m ≤ k →
      ∀ {u : Fin m → Fin N},
        Function.Injective u →
          ∀ (y : Fin m → Fin B),
            {a | ∀ (i : Fin m), DPTheory.Papers.Paper07.polyHashEval hr hN hB a (u i) = y i}.card *
                B ^ m =
              Fintype.card (Fin k → DPTheory.Papers.Paper07.GF2 r)
```

### `DPTheory.Papers.Paper07.descFactorial_ge_sub_pow` (`theorem`, L2570)

```lean
theorem DPTheory.Papers.Paper07.descFactorial_ge_sub_pow :
∀ (n k : ℕ), (n - k) ^ k ≤ n.descFactorial k
```

### `DPTheory.Papers.Paper07.polyHash_bucket_overflow_card_le` (`theorem`, L2579)

```lean
theorem DPTheory.Papers.Paper07.polyHash_bucket_overflow_card_le :
∀ {N B r k C : ℕ} (hr : 1 ≤ r) (hN : N ≤ 2 ^ r) (hB : 1 ≤ B),
  B ∣ 2 ^ r →
    ∀ (S : Finset (Fin N)) (b : Fin B),
      {a | C < {u ∈ S | DPTheory.Papers.Paper07.polyHashEval hr hN hB a u = b}.card}.card * B ^ k *
          (C + 1 - k) ^ k ≤
        S.card ^ k * Fintype.card (Fin k → DPTheory.Papers.Paper07.GF2 r)
```

### `DPTheory.Papers.Paper07.discLapPMF_real_tail_le` (`theorem`, L2699)

```lean
theorem DPTheory.Papers.Paper07.discLapPMF_real_tail_le :
∀ {α Δ : ℝ} (hα : 0 < α),
  0 ≤ Δ →
    (DPTheory.discLapPMF α hα).toMeasure {z | Δ < |↑z|} ≤ ENNReal.ofReal (2 * Real.exp (-α * Δ))
```

### `DPTheory.Papers.Paper07.countP_bucket_eq_card_filter_of_onePerUser` (`theorem`, L2727)

```lean
theorem DPTheory.Papers.Paper07.countP_bucket_eq_card_filter_of_onePerUser :
∀ {N B : ℕ} (h : Fin N → Fin B) {σ : DPTheory.Papers.Paper07.UserStream (Fin N) Bool},
  DPTheory.Papers.Paper07.OnePerUser σ →
    ∀ (b : Fin B),
      List.countP (fun p => p.2 && decide (h p.1 = b)) σ =
        {u ∈ (List.map Prod.fst (List.filter Prod.snd σ)).toFinset | h u = b}.card
```

### `DPTheory.Papers.Paper07.thm2_case2_param_bounds` (`theorem`, L2772)

```lean
theorem DPTheory.Papers.Paper07.thm2_case2_param_bounds :
∀ {N T : ℕ} {ε β Δ : ℝ},
  1 ≤ T →
    0 < ε →
      0 < β →
        β < 1 / 2 →
          32 * Real.log (2 / β) * Real.log (16 * ↑T / β) / ε ≤ Δ →
            DPTheory.Papers.Paper07.thm2_C ε β Δ ≤ T →
              have C := DPTheory.Papers.Paper07.thm2_C ε β Δ;
              have B := DPTheory.Papers.Paper07.thm2_B T ε β Δ;
              have k := DPTheory.Papers.Paper07.thm2_k T β;
              have r := DPTheory.Papers.Paper07.thm2_r N T ε β Δ;
              64 ≤ C ∧
                ↑C ≤ ε * Δ / Real.log (4 / β) ∧
                  ε * Δ / (2 * Real.log (4 / β)) ≤ ↑C ∧
                    1 ≤ B ∧
                      B < T ∧
                        B ∣ 2 ^ r ∧
                          3 * ↑T / ↑C ≤ ↑B ∧
                            ↑B < 6 * ↑T / ↑C ∧
                              1 ≤ k ∧
                                k ≤ C ∧
                                  7 / 8 * ↑C < ↑(C + 1 - k) ∧
                                    1 ≤ r ∧
                                      N ≤ 2 ^ r ∧ r ≤ max 1 (max (Nat.clog 2 N) (Nat.clog 2 T))
```

### `DPTheory.Papers.Paper07.bucketCappingCase1Alg_eval_eq` (`theorem`, L2935)

```lean
theorem DPTheory.Papers.Paper07.bucketCappingCase1Alg_eval_eq :
∀ (N T : ℕ) (hT : 1 ≤ T) (ε : ℝ) (hε : 0 < ε) (σ : DPTheory.Papers.Paper07.UserStream (Fin N) Bool),
  (DPTheory.Papers.Paper07.bucketCappingCase1Alg N T hT ε hε).eval σ =
    DPTheory.Papers.Paper07.bucketCappingMech (PMF.pure fun x => 0) T hT ε hε σ
```

### `DPTheory.Papers.Paper07.bucketCappingCase2Alg_eval_eq` (`theorem`, L2976)

```lean
theorem DPTheory.Papers.Paper07.bucketCappingCase2Alg_eval_eq :
∀ {N B C r k : ℕ} (hr : 1 ≤ r) (hN : N ≤ 2 ^ r) (hB : 1 ≤ B) (hC : 0 < C) (ε : ℝ) (hε : 0 < ε)
  (σ : DPTheory.Papers.Paper07.UserStream (Fin N) Bool),
  (DPTheory.Papers.Paper07.bucketCappingCase2Alg hr hN hB hC ε hε).eval σ =
    DPTheory.Papers.Paper07.bucketCappingMech
      (PMF.map (DPTheory.Papers.Paper07.polyHashEval hr hN hB)
        (DPTheory.Papers.Paper07.uniformFintypePMF (Fin k → DPTheory.Papers.Paper07.GF2 r)))
      C hC ε hε σ
```

### `DPTheory.Papers.Paper07.theorem2_bucketCapping_endToEnd` (`theorem`, L3006)

```lean
theorem DPTheory.Papers.Paper07.theorem2_bucketCapping_endToEnd :
∀ {N T : ℕ} {ε β Δ : ℝ},
  1 ≤ T →
    0 < ε →
      0 < β →
        β < 1 / 2 →
          32 * Real.log (2 / β) * Real.log (16 * ↑T / β) / ε ≤ Δ →
            ∃ S x,
              ∃ (x_1 : Nonempty S),
                ∃ Alg,
                  DPTheory.ProbPureDP (fun σ => (Alg.eval σ).toMeasure)
                      DPTheory.Papers.Paper07.UserAddRemoveAdj ε ∧
                    (∀ (σ : DPTheory.Papers.Paper07.UserStream (Fin N) Bool),
                        List.length σ ≤ T →
                          DPTheory.Papers.Paper07.OnePerUser σ →
                            ((Alg.eval σ).toMeasure
                                  {y | Δ < |↑y - ↑(DPTheory.Papers.Paper07.binarySum σ)|}).toReal ≤
                              β) ∧
                      if DPTheory.Papers.Paper07.thm2_C ε β Δ > T then
                        Alg.spaceBits ≤ Nat.clog 2 (T + 1)
                      else
                        Alg.spaceBits ≤
                          DPTheory.Papers.Paper07.thm2_B T ε β Δ *
                              Nat.clog 2 (DPTheory.Papers.Paper07.thm2_C ε β Δ + 1) +
                            DPTheory.Papers.Paper07.thm2_k T β *
                              DPTheory.Papers.Paper07.thm2_r N T ε β Δ
```

### `DPTheory.Papers.Paper07.parallelMedianAlg_eval_eq` (`theorem`, L3355)

```lean
theorem DPTheory.Papers.Paper07.parallelMedianAlg_eval_eq :
∀ {N : ℕ} {S₀ S₁ : Type} [inst : Fintype S₀] [inst_1 : Nonempty S₀] [inst_2 : Fintype S₁]
  [inst_3 : Nonempty S₁] (A₀ : DPTheory.Papers.Paper07.MultiPassStreamingAlg (Fin N × Bool) S₀ ℤ 1)
  (A₁ : DPTheory.Papers.Paper07.MultiPassStreamingAlg (Fin N × Bool) S₁ ℤ 1)
  (σ : DPTheory.Papers.Paper07.UserStream (Fin N) Bool),
  (DPTheory.Papers.Paper07.parallelMedianAlg A₀ A₁).eval σ =
    PMF.map (fun q => decide (q.1 < q.2))
      ((A₀.eval (List.map (fun p => (p.1, !p.2)) σ)).bind fun n₀ =>
        PMF.map (fun n₁ => (n₀, n₁)) (A₁.eval σ))
```

### `DPTheory.Papers.Paper07.theorem2_binaryMedian_endToEnd` (`theorem`, L3470)

```lean
theorem DPTheory.Papers.Paper07.theorem2_binaryMedian_endToEnd :
∀ {N T : ℕ} {ε β Δ : ℝ},
  1 ≤ T →
    0 < ε →
      0 < β →
        β < 1 / 2 →
          64 * Real.log (4 / β) * Real.log (32 * ↑T / β) / ε ≤ Δ →
            ∃ S x,
              ∃ (x_1 : Nonempty S),
                ∃ Alg,
                  DPTheory.ProbPureDP (fun σ => (Alg.eval σ).toMeasure)
                      DPTheory.Papers.Paper07.UserAddRemoveAdj ε ∧
                    (∀ (σ : DPTheory.Papers.Paper07.UserStream (Fin N) Bool),
                        List.length σ ≤ T →
                          DPTheory.Papers.Paper07.OnePerUser σ →
                            ((Alg.eval σ).toMeasure
                                  {y | ¬DPTheory.Papers.Paper07.ValidBinaryMedian σ Δ y}).toReal ≤
                              β) ∧
                      if DPTheory.Papers.Paper07.thm2_C (ε / 2) (β / 2) Δ > T then
                        Alg.spaceBits ≤ 2 * Nat.clog 2 (T + 1)
                      else
                        Alg.spaceBits ≤
                          2 *
                            (DPTheory.Papers.Paper07.thm2_B T (ε / 2) (β / 2) Δ *
                                Nat.clog 2 (DPTheory.Papers.Paper07.thm2_C (ε / 2) (β / 2) Δ + 1) +
                              DPTheory.Papers.Paper07.thm2_k T (β / 2) *
                                DPTheory.Papers.Paper07.thm2_r N T (ε / 2) (β / 2) Δ)
```

### `DPTheory.Papers.Paper07.BMState.dStar_self` (`theorem`, L3674)

```lean
theorem DPTheory.Papers.Paper07.BMState.dStar_self :
∀ {d : ℕ} (s : DPTheory.Papers.Paper07.BMState d), s.dStar s = 0
```

### `DPTheory.Papers.Paper07.BMState.dStar_comm` (`theorem`, L3680)

```lean
theorem DPTheory.Papers.Paper07.BMState.dStar_comm :
∀ {d : ℕ} (s₁ s₂ : DPTheory.Papers.Paper07.BMState d), s₁.dStar s₂ = s₂.dStar s₁
```

### `DPTheory.Papers.Paper07.BMState.dStar_eq_zero` (`theorem`, L3692)

```lean
theorem DPTheory.Papers.Paper07.BMState.dStar_eq_zero :
∀ {d : ℕ} {s₁ s₂ : DPTheory.Papers.Paper07.BMState d}, s₁.dStar s₂ = 0 ↔ s₁ = s₂
```

### `DPTheory.Papers.Paper07.BMState.dStar_triangle` (`theorem`, L3710)

```lean
theorem DPTheory.Papers.Paper07.BMState.dStar_triangle :
∀ {d : ℕ} (s₁ s₂ s₃ : DPTheory.Papers.Paper07.BMState d), s₁.dStar s₃ ≤ s₁.dStar s₂ + s₂.dStar s₃
```

### `DPTheory.Papers.Paper07.BMState.dStar_update_self` (`theorem`, L3755)

```lean
theorem DPTheory.Papers.Paper07.BMState.dStar_update_self :
∀ {d : ℕ} (s : DPTheory.Papers.Paper07.BMState d) (x : Fin d), (s.update x).dStar s = 1
```

### `DPTheory.Papers.Paper07.BMState.update_one_lipschitz` (`theorem`, L3766)

```lean
theorem DPTheory.Papers.Paper07.BMState.update_one_lipschitz :
∀ {d : ℕ} (s₁ s₂ : DPTheory.Papers.Paper07.BMState d) (x : Fin d),
  (s₁.update x).dStar (s₂.update x) ≤ s₁.dStar s₂
```

### `DPTheory.Papers.Paper07.BMState.runFrom_append` (`theorem`, L3826)

```lean
theorem DPTheory.Papers.Paper07.BMState.runFrom_append :
∀ {d : ℕ} (s : DPTheory.Papers.Paper07.BMState d)
  (σ₁ σ₂ : DPTheory.Papers.Paper07.EventStream (Fin d)),
  s.runFrom (σ₁ ++ σ₂) = (s.runFrom σ₁).runFrom σ₂
```

### `DPTheory.Papers.Paper07.BMState.runFrom_one_lipschitz` (`theorem`, L3830)

```lean
theorem DPTheory.Papers.Paper07.BMState.runFrom_one_lipschitz :
∀ {d : ℕ} (s₁ s₂ : DPTheory.Papers.Paper07.BMState d)
  (r : DPTheory.Papers.Paper07.EventStream (Fin d)),
  (s₁.runFrom r).dStar (s₂.runFrom r) ≤ s₁.dStar s₂
```

### `DPTheory.Papers.Paper07.BMState.run_sensitivity_subst` (`theorem`, L3838)

```lean
theorem DPTheory.Papers.Paper07.BMState.run_sensitivity_subst :
∀ {d : ℕ} {σ σ' : DPTheory.Papers.Paper07.EventStream (Fin d)},
  DPTheory.Papers.Paper07.EventSubstAdj σ σ' →
    (DPTheory.Papers.Paper07.BMState.run σ).dStar (DPTheory.Papers.Paper07.BMState.run σ') ≤ 2
```

### `DPTheory.Papers.Paper07.BMState.run_sensitivity_addRemove` (`theorem`, L3893)

```lean
theorem DPTheory.Papers.Paper07.BMState.run_sensitivity_addRemove :
∀ {d : ℕ} {σ σ' : DPTheory.Papers.Paper07.EventStream (Fin d)},
  DPTheory.Papers.Paper07.EventAddRemoveAdj σ σ' →
    (DPTheory.Papers.Paper07.BMState.run σ).dStar (DPTheory.Papers.Paper07.BMState.run σ') ≤ 1
```

### `DPTheory.Papers.Paper07.BMState.run_sensitivity_eventAdj` (`theorem`, L3910)

```lean
theorem DPTheory.Papers.Paper07.BMState.run_sensitivity_eventAdj :
∀ {d : ℕ} {σ σ' : DPTheory.Papers.Paper07.EventStream (Fin d)},
  DPTheory.Papers.Paper07.EventAdj σ σ' →
    (DPTheory.Papers.Paper07.BMState.run σ).dStar (DPTheory.Papers.Paper07.BMState.run σ') ≤ 2
```

### `DPTheory.Papers.Paper07.BMState.update_count_le` (`theorem`, L3917)

```lean
theorem DPTheory.Papers.Paper07.BMState.update_count_le :
∀ {d : ℕ} (s : DPTheory.Papers.Paper07.BMState d) (x : Fin d), (s.update x).count ≤ s.count + 1
```

### `DPTheory.Papers.Paper07.BMState.runFrom_count_le` (`theorem`, L3928)

```lean
theorem DPTheory.Papers.Paper07.BMState.runFrom_count_le :
∀ {d : ℕ} (s : DPTheory.Papers.Paper07.BMState d) (σ : DPTheory.Papers.Paper07.EventStream (Fin d)),
  (s.runFrom σ).count ≤ s.count + List.length σ
```

### `DPTheory.Papers.Paper07.BMState.run_count_le_length` (`theorem`, L3940)

```lean
theorem DPTheory.Papers.Paper07.BMState.run_count_le_length :
∀ {d : ℕ} (σ : DPTheory.Papers.Paper07.EventStream (Fin d)),
  (DPTheory.Papers.Paper07.BMState.run σ).count ≤ List.length σ
```

### `DPTheory.Papers.Paper07.BMState.potential_update_ge` (`theorem`, L3948)

```lean
theorem DPTheory.Papers.Paper07.BMState.potential_update_ge :
∀ {d : ℕ} (iStar : Fin d) (s : DPTheory.Papers.Paper07.BMState d) (x : Fin d),
  (DPTheory.Papers.Paper07.BMState.potential iStar s + if x = iStar then 1 else -1) ≤
    DPTheory.Papers.Paper07.BMState.potential iStar (s.update x)
```

### `DPTheory.Papers.Paper07.BMState.potential_runFrom_ge` (`theorem`, L3973)

```lean
theorem DPTheory.Papers.Paper07.BMState.potential_runFrom_ge :
∀ {d : ℕ} (iStar : Fin d) (s : DPTheory.Papers.Paper07.BMState d)
  (σ : DPTheory.Papers.Paper07.EventStream (Fin d)),
  DPTheory.Papers.Paper07.BMState.potential iStar s + 2 * ↑(List.count iStar σ) - ↑(List.length σ) ≤
    DPTheory.Papers.Paper07.BMState.potential iStar (s.runFrom σ)
```

### `DPTheory.Papers.Paper07.BMState.run_majority_invariant` (`theorem`, L3991)

```lean
theorem DPTheory.Papers.Paper07.BMState.run_majority_invariant :
∀ {d : ℕ} (iStar : Fin d) (σ : DPTheory.Papers.Paper07.EventStream (Fin d)),
  List.length σ < 2 * List.count iStar σ →
    (DPTheory.Papers.Paper07.BMState.run σ).cand = some iStar ∧
      2 * List.count iStar σ - List.length σ ≤ (DPTheory.Papers.Paper07.BMState.run σ).count
```

### `DPTheory.Papers.Paper07.BMState.bm_space_bits` (`theorem`, L4009)

```lean
theorem DPTheory.Papers.Paper07.BMState.bm_space_bits :
∀ (d T : ℕ), Nat.clog 2 (Fintype.card (Fin d × Fin (T + 1))) ≤ Nat.clog 2 d + Nat.clog 2 (T + 1)
```

### `DPTheory.Papers.Paper07.BMState.discLapPMF_oneSided_tail_le` (`theorem`, L4021)

```lean
theorem DPTheory.Papers.Paper07.BMState.discLapPMF_oneSided_tail_le :
∀ {α : ℝ} (hα : 0 < α) {m : ℕ},
  1 ≤ m → (DPTheory.discLapPMF α hα).toMeasure {z | ↑m ≤ z} ≤ ENNReal.ofReal (Real.exp (-α * ↑m))
```

### `DPTheory.Papers.Paper07.BMState.discLapPMF_oneSided_neg_tail_le` (`theorem`, L4088)

```lean
theorem DPTheory.Papers.Paper07.BMState.discLapPMF_oneSided_neg_tail_le :
∀ {α : ℝ} (hα : 0 < α) {m : ℕ},
  1 ≤ m → (DPTheory.discLapPMF α hα).toMeasure {z | z ≤ -↑m} ≤ ENNReal.ofReal (Real.exp (-α * ↑m))
```

### `DPTheory.Papers.Paper07.BMState.bmApproxMech_probApproxDP_eventAdj` (`theorem`, L4128)

```lean
theorem DPTheory.Papers.Paper07.BMState.bmApproxMech_probApproxDP_eventAdj :
∀ {d : ℕ} [inst : MeasurableSpace (Option (Fin d))] [DiscreteMeasurableSpace (Option (Fin d))]
  {ε δ : ℝ} (hε : 0 < ε),
  0 < δ →
    δ < 1 →
      DPTheory.ProbApproxDP
        (fun σ => (DPTheory.Papers.Paper07.BMState.bmApproxMech ε δ hε σ).toMeasure)
        DPTheory.Papers.Paper07.EventAdj ε δ
```

### `DPTheory.Papers.Paper07.BMState.bmApproxMech_probApproxDP` (`theorem`, L4280)

```lean
theorem DPTheory.Papers.Paper07.BMState.bmApproxMech_probApproxDP :
∀ {d : ℕ} [inst : MeasurableSpace (Option (Fin d))] [DiscreteMeasurableSpace (Option (Fin d))]
  {ε δ : ℝ} (hε : 0 < ε),
  0 < δ →
    δ < 1 →
      DPTheory.ProbApproxDP
        (fun σ => (DPTheory.Papers.Paper07.BMState.bmApproxMech ε δ hε σ).toMeasure)
        DPTheory.Papers.Paper07.EventSubstAdj ε δ
```

### `DPTheory.Papers.Paper07.BMState.bmApproxMech_utility` (`theorem`, L4290)

```lean
theorem DPTheory.Papers.Paper07.BMState.bmApproxMech_utility :
∀ {d : ℕ} [inst : MeasurableSpace (Option (Fin d))] [DiscreteMeasurableSpace (Option (Fin d))]
  {ε δ β : ℝ} (hε : 0 < ε),
  0 < β →
    β < 1 →
      ∀ (iStar : Fin d) (σ : DPTheory.Papers.Paper07.EventStream (Fin d)),
        List.length σ + DPTheory.Papers.Paper07.BMState.bmApproxThresh ε δ +
              ⌈2 * Real.log (1 / β) / ε⌉₊ ≤
            2 * List.count iStar σ →
          ((DPTheory.Papers.Paper07.BMState.bmApproxMech ε δ hε σ).toMeasure
                {o | o ≠ some iStar}).toReal ≤
            β
```

### `DPTheory.Papers.Paper07.BMState.bmPureMech_probPureDP_eventAdj` (`theorem`, L4348)

```lean
theorem DPTheory.Papers.Paper07.BMState.bmPureMech_probPureDP_eventAdj :
∀ {d : ℕ} [inst : NeZero d] {ε : ℝ},
  0 ≤ ε →
    DPTheory.ProbPureDP (fun σ => (DPTheory.Papers.Paper07.BMState.bmPureMech ε σ).toMeasure)
      DPTheory.Papers.Paper07.EventAdj ε
```

### `DPTheory.Papers.Paper07.BMState.bmPureMech_utility` (`theorem`, L4489)

```lean
theorem DPTheory.Papers.Paper07.BMState.bmPureMech_utility :
∀ {d : ℕ} [inst : NeZero d] {ε β : ℝ},
  0 < ε →
    0 < β →
      β ≤ 1 →
        ∀ (iStar : Fin d) (σ : DPTheory.Papers.Paper07.EventStream (Fin d)),
          ↑(List.length σ) / 2 + 1 / ε * Real.log (↑d / β) ≤ ↑(List.count iStar σ) →
            ((DPTheory.Papers.Paper07.BMState.bmPureMech ε σ).toMeasure {i | i ≠ iStar}).toReal ≤ β
```

### `DPTheory.Papers.Paper07.BMState.bmPureMech_probPureDP` (`theorem`, L4581)

```lean
theorem DPTheory.Papers.Paper07.BMState.bmPureMech_probPureDP :
∀ {d : ℕ} [inst : NeZero d] {ε : ℝ},
  0 ≤ ε →
    DPTheory.ProbPureDP (fun σ => (DPTheory.Papers.Paper07.BMState.bmPureMech ε σ).toMeasure)
      DPTheory.Papers.Paper07.EventSubstAdj ε
```

### `DPTheory.Papers.Paper07.BMState.decodeFinite_encodeFinite` (`theorem`, L4602)

```lean
theorem DPTheory.Papers.Paper07.BMState.decodeFinite_encodeFinite :
∀ {d : ℕ} [inst : NeZero d] {T : ℕ} (s : DPTheory.Papers.Paper07.BMState d) (hs : s.count ≤ T),
  DPTheory.Papers.Paper07.BMState.decodeFinite (s.encodeFinite hs) = s
```

### `DPTheory.Papers.Paper07.BMState.decodeFinite_finiteUpdate` (`theorem`, L4618)

```lean
theorem DPTheory.Papers.Paper07.BMState.decodeFinite_finiteUpdate :
∀ {d T : ℕ} (st : Fin d × Fin (T + 1)) (x : Fin d),
  ↑st.2 < T →
    DPTheory.Papers.Paper07.BMState.decodeFinite
        (DPTheory.Papers.Paper07.BMState.finiteUpdate T st x) =
      (DPTheory.Papers.Paper07.BMState.decodeFinite st).update x
```

### `DPTheory.Papers.Paper07.BMState.finiteUpdate_val_le` (`theorem`, L4635)

```lean
theorem DPTheory.Papers.Paper07.BMState.finiteUpdate_val_le :
∀ {d T : ℕ} (st : Fin d × Fin (T + 1)) (x : Fin d),
  ↑(DPTheory.Papers.Paper07.BMState.finiteUpdate T st x).2 ≤ ↑st.2 + 1
```

### `DPTheory.Papers.Paper07.BMState.finiteRun_decode_eq` (`theorem`, L4648)

```lean
theorem DPTheory.Papers.Paper07.BMState.finiteRun_decode_eq :
∀ {d : ℕ} [NeZero d] {T : ℕ} (st : Fin d × Fin (T + 1))
  (σ : DPTheory.Papers.Paper07.EventStream (Fin d)),
  ↑st.2 + List.length σ ≤ T →
    DPTheory.Papers.Paper07.BMState.decodeFinite
        (List.foldl (DPTheory.Papers.Paper07.BMState.finiteUpdate T) st σ) =
      (DPTheory.Papers.Paper07.BMState.decodeFinite st).runFrom σ
```

### `DPTheory.Papers.Paper07.BMState.bmApproxStreamingAlg_spaceBits` (`theorem`, L4685)

```lean
theorem DPTheory.Papers.Paper07.BMState.bmApproxStreamingAlg_spaceBits :
∀ {d : ℕ} [inst : NeZero d] (T : ℕ) (ε δ : ℝ) (hε : 0 < ε),
  (DPTheory.Papers.Paper07.BMState.bmApproxStreamingAlg T ε δ hε).spaceBits ≤
    Nat.clog 2 d + Nat.clog 2 (T + 1)
```

### `DPTheory.Papers.Paper07.BMState.bmPureStreamingAlg_spaceBits` (`theorem`, L4690)

```lean
theorem DPTheory.Papers.Paper07.BMState.bmPureStreamingAlg_spaceBits :
∀ {d : ℕ} [inst : NeZero d] (T : ℕ) (ε : ℝ),
  (DPTheory.Papers.Paper07.BMState.bmPureStreamingAlg T ε).spaceBits ≤
    Nat.clog 2 d + Nat.clog 2 (T + 1)
```

### `DPTheory.Papers.Paper07.BMState.bmApproxStreamingAlg_eval_eq` (`theorem`, L4695)

```lean
theorem DPTheory.Papers.Paper07.BMState.bmApproxStreamingAlg_eval_eq :
∀ {d : ℕ} [inst : NeZero d] (T : ℕ) (ε δ : ℝ) (hε : 0 < ε)
  {σ : DPTheory.Papers.Paper07.EventStream (Fin d)},
  List.length σ ≤ T →
    (DPTheory.Papers.Paper07.BMState.bmApproxStreamingAlg T ε δ hε).eval σ =
      DPTheory.Papers.Paper07.BMState.bmApproxMech ε δ hε σ
```

### `DPTheory.Papers.Paper07.BMState.bmPureStreamingAlg_eval_eq` (`theorem`, L4721)

```lean
theorem DPTheory.Papers.Paper07.BMState.bmPureStreamingAlg_eval_eq :
∀ {d : ℕ} [inst : NeZero d] (T : ℕ) (ε : ℝ) {σ : DPTheory.Papers.Paper07.EventStream (Fin d)},
  List.length σ ≤ T →
    (DPTheory.Papers.Paper07.BMState.bmPureStreamingAlg T ε).eval σ =
      DPTheory.Papers.Paper07.BMState.bmPureMech ε σ
```

### `DPTheory.Papers.Paper07.BMState.bmApproxStreamingAlg_endToEnd` (`theorem`, L4749)

```lean
theorem DPTheory.Papers.Paper07.BMState.bmApproxStreamingAlg_endToEnd :
∀ {d : ℕ} [inst : NeZero d] [inst_1 : MeasurableSpace (Option (Fin d))]
  [DiscreteMeasurableSpace (Option (Fin d))] (T : ℕ) {ε δ β : ℝ} (hε : 0 < ε),
  0 < δ →
    δ < 1 →
      0 < β →
        β < 1 →
          (DPTheory.Papers.Paper07.BMState.bmApproxStreamingAlg T ε δ hε).spaceBits ≤
              Nat.clog 2 d + Nat.clog 2 (T + 1) ∧
            DPTheory.ProbApproxDP
                (fun σ =>
                  ((DPTheory.Papers.Paper07.BMState.bmApproxStreamingAlg T ε δ hε).eval
                      ↑σ).toMeasure)
                (fun σ σ' => DPTheory.Papers.Paper07.EventAdj ↑σ ↑σ') ε δ ∧
              ∀ (iStar : Fin d) (σ : DPTheory.Papers.Paper07.EventStream (Fin d)),
                List.length σ ≤ T →
                  List.length σ + DPTheory.Papers.Paper07.BMState.bmApproxThresh ε δ +
                        ⌈2 * Real.log (1 / β) / ε⌉₊ ≤
                      2 * List.count iStar σ →
                    (((DPTheory.Papers.Paper07.BMState.bmApproxStreamingAlg T ε δ hε).eval
                              σ).toMeasure
                          {o | o ≠ some iStar}).toReal ≤
                      β
```

### `DPTheory.Papers.Paper07.BMState.bmPureStreamingAlg_endToEnd` (`theorem`, L4776)

```lean
theorem DPTheory.Papers.Paper07.BMState.bmPureStreamingAlg_endToEnd :
∀ {d : ℕ} [inst : NeZero d] (T : ℕ) {ε β : ℝ},
  0 < ε →
    0 < β →
      β ≤ 1 →
        (DPTheory.Papers.Paper07.BMState.bmPureStreamingAlg T ε).spaceBits ≤
            Nat.clog 2 d + Nat.clog 2 (T + 1) ∧
          DPTheory.ProbPureDP
              (fun σ =>
                ((DPTheory.Papers.Paper07.BMState.bmPureStreamingAlg T ε).eval ↑σ).toMeasure)
              (fun σ σ' => DPTheory.Papers.Paper07.EventAdj ↑σ ↑σ') ε ∧
            ∀ (iStar : Fin d) (σ : DPTheory.Papers.Paper07.EventStream (Fin d)),
              List.length σ ≤ T →
                ↑(List.length σ) / 2 + 1 / ε * Real.log (↑d / β) ≤ ↑(List.count iStar σ) →
                  (((DPTheory.Papers.Paper07.BMState.bmPureStreamingAlg T ε).eval σ).toMeasure
                        {i | i ≠ iStar}).toReal ≤
                    β
```

### `DPTheory.Papers.Paper07.signR_true` (`theorem`, L4817)

```lean
theorem DPTheory.Papers.Paper07.signR_true :
DPTheory.Papers.Paper07.signR true = 1
```

### `DPTheory.Papers.Paper07.signR_false` (`theorem`, L4818)

```lean
theorem DPTheory.Papers.Paper07.signR_false :
DPTheory.Papers.Paper07.signR false = -1
```

### `DPTheory.Papers.Paper07.signR_not` (`theorem`, L4819)

```lean
theorem DPTheory.Papers.Paper07.signR_not :
∀ (b : Bool), (DPTheory.Papers.Paper07.signR !b) = -DPTheory.Papers.Paper07.signR b
```

### `DPTheory.Papers.Paper07.signR_sq` (`theorem`, L4820)

```lean
theorem DPTheory.Papers.Paper07.signR_sq :
∀ (b : Bool), DPTheory.Papers.Paper07.signR b ^ 2 = 1
```

### `DPTheory.Papers.Paper07.signR_mul_self` (`theorem`, L4821)

```lean
theorem DPTheory.Papers.Paper07.signR_mul_self :
∀ (b : Bool), DPTheory.Papers.Paper07.signR b * DPTheory.Papers.Paper07.signR b = 1
```

### `DPTheory.Papers.Paper07.signR_eq_two_mul_bool01_sub_one` (`theorem`, L4822)

```lean
theorem DPTheory.Papers.Paper07.signR_eq_two_mul_bool01_sub_one :
∀ (b : Bool), DPTheory.Papers.Paper07.signR b = 2 * DPTheory.Papers.Paper07.bool01 b - 1
```

### `DPTheory.Papers.Paper07.sum_signR_mul` (`theorem`, L4851)

```lean
theorem DPTheory.Papers.Paper07.sum_signR_mul :
∀ {d' : ℕ} (i j : Fin d'),
  ∑ y, DPTheory.Papers.Paper07.signR (y i) * DPTheory.Papers.Paper07.signR (y j) =
    if i = j then 2 ^ d' else 0
```

### `DPTheory.Papers.Paper07.rademacher_second_moment` (`theorem`, L4864)

```lean
theorem DPTheory.Papers.Paper07.rademacher_second_moment :
∀ {d' : ℕ} (u : Fin d' → ℝ), ∑ y, DPTheory.Papers.Paper07.radDot y u ^ 2 = 2 ^ d' * ∑ i, u i ^ 2
```

### `DPTheory.Papers.Paper07.sum_signR_four_eq_zero_of_unpaired` (`theorem`, L4892)

```lean
theorem DPTheory.Papers.Paper07.sum_signR_four_eq_zero_of_unpaired :
∀ {d' : ℕ} {i j k l : Fin d'},
  ¬(i = j ∧ k = l) →
    ¬(i = k ∧ j = l) →
      ¬(i = l ∧ j = k) →
        ∑ y,
            DPTheory.Papers.Paper07.signR (y i) * DPTheory.Papers.Paper07.signR (y j) *
                DPTheory.Papers.Paper07.signR (y k) *
              DPTheory.Papers.Paper07.signR (y l) =
          0
```

### `DPTheory.Papers.Paper07.rademacher_fourth_moment_le` (`theorem`, L4938)

```lean
theorem DPTheory.Papers.Paper07.rademacher_fourth_moment_le :
∀ {d' : ℕ} (u : Fin d' → ℝ),
  ∑ y, DPTheory.Papers.Paper07.radDot y u ^ 4 ≤ 3 * 2 ^ d' * (∑ i, u i ^ 2) ^ 2
```

### `DPTheory.Papers.Paper07.rademacher_paley_zygmund_card` (`theorem`, L5110)

```lean
theorem DPTheory.Papers.Paper07.rademacher_paley_zygmund_card :
∀ {d' : ℕ} (u : Fin d' → ℝ),
  0 < ∑ i, u i ^ 2 →
    3 / 16 * 2 ^ d' ≤ ↑{y | 1 / 4 * ∑ i, u i ^ 2 ≤ DPTheory.Papers.Paper07.radDot y u ^ 2}.card
```

### `DPTheory.Papers.Paper07.lemma_paley_zygmund_matrix` (`theorem`, L5174)

```lean
theorem DPTheory.Papers.Paper07.lemma_paley_zygmund_matrix :
∀ (d' : ℕ),
  1 ≤ d' →
    ∃ Y,
      ∀ (w z : Fin d' → Bool),
        40 * d' ≤
          {k |
              1 / 4 *
                  ∑ i,
                    (DPTheory.Papers.Paper07.signR (w i) - DPTheory.Papers.Paper07.signR (z i)) ^
                      2 ≤
                (DPTheory.Papers.Paper07.radDot (Y k) fun i =>
                    DPTheory.Papers.Paper07.signR (w i) - DPTheory.Papers.Paper07.signR (z i)) ^
                  2}.card
```

### `DPTheory.Papers.Paper07.activeItem_ne_twinItem` (`theorem`, L5408)

```lean
theorem DPTheory.Papers.Paper07.activeItem_ne_twinItem :
∀ {d b d' : ℕ} (hfit : 2 * b * d' ≤ d) (j₁ j₂ : Fin d') (r₁ r₂ : Fin b),
  DPTheory.Papers.Paper07.activeItem hfit j₁ r₁ ≠ DPTheory.Papers.Paper07.twinItem hfit j₂ r₂
```

### `DPTheory.Papers.Paper07.activeItem_injective` (`theorem`, L5421)

```lean
theorem DPTheory.Papers.Paper07.activeItem_injective :
∀ {d b d' : ℕ} (hfit : 2 * b * d' ≤ d),
  Function.Injective fun p => DPTheory.Papers.Paper07.activeItem hfit p.1 p.2
```

### `DPTheory.Papers.Paper07.twinItem_injective` (`theorem`, L5435)

```lean
theorem DPTheory.Papers.Paper07.twinItem_injective :
∀ {d b d' : ℕ} (hfit : 2 * b * d' ≤ d),
  Function.Injective fun p => DPTheory.Papers.Paper07.twinItem hfit p.1 p.2
```

### `DPTheory.Papers.Paper07.twinPrefix_length` (`theorem`, L5466)

```lean
theorem DPTheory.Papers.Paper07.twinPrefix_length :
∀ {d b m d' : ℕ} (hfit : 2 * b * d' ≤ d) (hb : 0 < b) (hm : 0 < m) (xTilde : Fin d' → Bool),
  List.length (DPTheory.Papers.Paper07.twinPrefix hfit hb hm xTilde) = d' * (b * m)
```

### `DPTheory.Papers.Paper07.twinPrefixVec_hammingDist_le` (`theorem`, L5471)

```lean
theorem DPTheory.Papers.Paper07.twinPrefixVec_hammingDist_le :
∀ {d b m d' : ℕ} (hfit : 2 * b * d' ≤ d) (hb : 0 < b) (hm : 0 < m) {x₁ x₂ : Fin d' → Bool},
  DPTheory.HammingAdj x₁ x₂ →
    DPTheory.HammingDist (DPTheory.Papers.Paper07.twinPrefixVec hfit hb hm x₁)
        (DPTheory.Papers.Paper07.twinPrefixVec hfit hb hm x₂) ≤
      b * m
```

### `DPTheory.Papers.Paper07.twinSuffix_length_le` (`theorem`, L5532)

```lean
theorem DPTheory.Papers.Paper07.twinSuffix_length_le :
∀ {d b m d' : ℕ} (hfit : 2 * b * d' ≤ d) (yTilde : Fin d' → Bool),
  List.length (DPTheory.Papers.Paper07.twinSuffix hfit yTilde) ≤ d' * (b * m)
```

### `DPTheory.Papers.Paper07.twinPrefix_count_active` (`theorem`, L5575)

```lean
theorem DPTheory.Papers.Paper07.twinPrefix_count_active :
∀ {d b m d' : ℕ} (hfit : 2 * b * d' ≤ d) (hb : 0 < b) (hm : 0 < m) (xTilde : Fin d' → Bool)
  (j : Fin d') (r : Fin b),
  List.count (DPTheory.Papers.Paper07.activeItem hfit j r)
      (DPTheory.Papers.Paper07.twinPrefix hfit hb hm xTilde) =
    if xTilde j = true then m else 0
```

### `DPTheory.Papers.Paper07.twinPrefix_count_twin` (`theorem`, L5659)

```lean
theorem DPTheory.Papers.Paper07.twinPrefix_count_twin :
∀ {d b m d' : ℕ} (hfit : 2 * b * d' ≤ d) (hb : 0 < b) (hm : 0 < m) (xTilde : Fin d' → Bool)
  (j : Fin d') (r : Fin b),
  List.count (DPTheory.Papers.Paper07.twinItem hfit j r)
      (DPTheory.Papers.Paper07.twinPrefix hfit hb hm xTilde) =
    if xTilde j = true then 0 else m
```

### `DPTheory.Papers.Paper07.twinSuffix_count_active` (`theorem`, L5741)

```lean
theorem DPTheory.Papers.Paper07.twinSuffix_count_active :
∀ {d b m d' : ℕ} (hfit : 2 * b * d' ≤ d) (yTilde : Fin d' → Bool) (j : Fin d') (r : Fin b),
  List.count (DPTheory.Papers.Paper07.activeItem hfit j r)
      (DPTheory.Papers.Paper07.twinSuffix hfit yTilde) =
    if yTilde j = true then m else 0
```

### `DPTheory.Papers.Paper07.twinSuffix_count_twin` (`theorem`, L5808)

```lean
theorem DPTheory.Papers.Paper07.twinSuffix_count_twin :
∀ {d b m d' : ℕ} (hfit : 2 * b * d' ≤ d) (yTilde : Fin d' → Bool) (j : Fin d') (r : Fin b),
  List.count (DPTheory.Papers.Paper07.twinItem hfit j r)
      (DPTheory.Papers.Paper07.twinSuffix hfit yTilde) =
    0
```

### `DPTheory.Papers.Paper07.twinBlock_count_outside` (`theorem`, L5821)

```lean
theorem DPTheory.Papers.Paper07.twinBlock_count_outside :
∀ {d b m d' : ℕ} (hfit : 2 * b * d' ≤ d) (hb : 0 < b) (hm : 0 < m) (xTilde yTilde : Fin d' → Bool)
  {u : Fin d},
  2 * b * d' ≤ ↑u →
    List.count u
        (DPTheory.Papers.Paper07.twinPrefix hfit hb hm xTilde ++
          DPTheory.Papers.Paper07.twinSuffix hfit yTilde) =
      0
```

### `DPTheory.Papers.Paper07.twinBlock_Fp_identity` (`theorem`, L5857)

```lean
theorem DPTheory.Papers.Paper07.twinBlock_Fp_identity :
∀ {d b m d' : ℕ} (hfit : 2 * b * d' ≤ d) (hb : 0 < b) (hm : 0 < m) (p : ℝ)
  (xTilde yTilde : Fin d' → Bool),
  DPTheory.Papers.Paper07.freqMoment p
      (DPTheory.Papers.Paper07.twinPrefix hfit hb hm xTilde ++
        DPTheory.Papers.Paper07.twinSuffix hfit yTilde) =
    ↑b * ↑m ^ p * ↑d' + ↑b * ↑m ^ p * ∑ j, DPTheory.Papers.Paper07.bool01 (yTilde j) +
      (2 ^ p - 2) * ↑b * ↑m ^ p *
        ∑ j, DPTheory.Papers.Paper07.bool01 (xTilde j) * DPTheory.Papers.Paper07.bool01 (yTilde j)
```

### `DPTheory.Papers.Paper07.twinBlock_sym_diff` (`theorem`, L5963)

```lean
theorem DPTheory.Papers.Paper07.twinBlock_sym_diff :
∀ {d b m d' : ℕ} (hfit : 2 * b * d' ≤ d) (hb : 0 < b) (hm : 0 < m) (p : ℝ)
  (xTilde y : Fin d' → Bool),
  DPTheory.Papers.Paper07.freqMoment p
        (DPTheory.Papers.Paper07.twinPrefix hfit hb hm xTilde ++
          DPTheory.Papers.Paper07.twinSuffix hfit y) -
      DPTheory.Papers.Paper07.freqMoment p
        (DPTheory.Papers.Paper07.twinPrefix hfit hb hm xTilde ++
          DPTheory.Papers.Paper07.twinSuffix hfit fun j => !y j) =
    2 ^ (p - 1) * ↑b * ↑m ^ p * ∑ j, DPTheory.Papers.Paper07.signR (y j) +
      (2 ^ p - 2) / 2 * ↑b * ↑m ^ p *
        DPTheory.Papers.Paper07.radDot y fun j => DPTheory.Papers.Paper07.signR (xTilde j)
```

### `DPTheory.Papers.Paper07.dp_avg_coord_accuracy_le` (`theorem`, L5994)

```lean
theorem DPTheory.Papers.Paper07.dp_avg_coord_accuracy_le :
∀ {d' : ℕ},
  1 ≤ d' →
    ∀ (Q : (Fin d' → Bool) → PMF (Fin d' → Bool)) {ε' δ' : ℝ},
      DPTheory.ProbApproxDP (fun z => (Q z).toMeasure) DPTheory.HammingAdj ε' δ' →
        1 / ↑d' * ∑ j, 1 / 2 ^ d' * ∑ z, ((Q z).toMeasure {zBar | zBar j = z j}).toReal ≤
          (Real.exp ε' + δ') / (1 + Real.exp ε')
```

### `DPTheory.Papers.Paper07.iidPMF_two_pow_moment` (`theorem`, L6092)

```lean
theorem DPTheory.Papers.Paper07.iidPMF_two_pow_moment :
∀ {α : Type u_1} (q : PMF α) (bad : α → Prop) [inst : DecidablePred bad] (K : ℕ),
  ∑' (v : Fin K → α),
      (DPTheory.Papers.Paper07.iidPMF K q) v * ENNReal.ofReal (2 ^ {i | bad (v i)}.card) =
    ENNReal.ofReal ((1 + (∑' (x : α), if bad x then q x else 0).toReal) ^ K)
```

### `DPTheory.Papers.Paper07.abs_vecMedian_sub_le` (`theorem`, L6192)

```lean
theorem DPTheory.Papers.Paper07.abs_vecMedian_sub_le :
∀ {h : ℕ} (v : Fin (2 * h + 1) → ℝ) (c Δ : ℝ),
  0 ≤ Δ → {i | Δ < |v i - c|}.card ≤ h → |DPTheory.Papers.Paper07.vecMedian v - c| ≤ Δ
```

### `DPTheory.Papers.Paper07.median_amp_tail_le` (`theorem`, L6289)

```lean
theorem DPTheory.Papers.Paper07.median_amp_tail_le :
∀ (q : PMF ℝ) (c Δ : ℝ),
  0 ≤ Δ →
    ∀ (h : ℕ),
      (∑' (x : ℝ), if Δ < |x - c| then q x else 0).toReal ≤ 1 / 3 →
        ((PMF.map DPTheory.Papers.Paper07.vecMedian
                  (DPTheory.Papers.Paper07.iidPMF (2 * h + 1) q)).toMeasure
              {y | Δ < |y - c|}).toReal ≤
          2 / 3 * (8 / 9) ^ h
```

### `DPTheory.Papers.Paper07.piPMF_map_eval` (`theorem`, L6386)

```lean
theorem DPTheory.Papers.Paper07.piPMF_map_eval :
∀ {α : Type u_1} {n : ℕ} (f : Fin n → PMF α) (k : Fin n),
  PMF.map (fun v => v k) (DPTheory.Papers.Paper07.piPMF f) = f k
```

### `DPTheory.Papers.Paper07.piPMF_exists_bad_le` (`theorem`, L6416)

```lean
theorem DPTheory.Papers.Paper07.piPMF_exists_bad_le :
∀ {α : Type u_1} [inst : MeasurableSpace α] {n : ℕ} (f : Fin n → PMF α) (bad : Fin n → Set α),
  (∀ (k : Fin n), MeasurableSet (bad k)) →
    ((DPTheory.Papers.Paper07.piPMF f).toMeasure {v | ∃ k, v k ∈ bad k}).toReal ≤
      ∑ k, ((f k).toMeasure (bad k)).toReal
```

### `DPTheory.Papers.Paper07.log_two_and_sqrt_two_bounds` (`theorem`, L6451)

```lean
theorem DPTheory.Papers.Paper07.log_two_and_sqrt_two_bounds :
Real.log 2 < 0.694 ∧ √2 < 1.415 ∧ (√2 + 25e-3) / (1 + √2) < 0.597
```

### `DPTheory.Papers.Paper07.theorem4_master_pan_privacy_bound` (`theorem`, L6799)

```lean
theorem DPTheory.Papers.Paper07.theorem4_master_pan_privacy_bound :
∀ {d T b m : ℕ} {S : Type u_1} [inst : MeasurableSpace S] [DiscreteMeasurableSpace S]
  {ε δ β Δ p : ℝ},
  8 ≤ d →
    0 < ε →
      ε ≤ Real.log 2 / 2 →
        0 ≤ δ →
          δ ≤ ε / 20 →
            0 ≤ β →
              β ≤ 1 / 1000 →
                0 ≤ Δ →
                  0 ≤ p →
                    p ≠ 1 →
                      1 ≤ b →
                        1 ≤ m →
                          b ≤ d / 4 →
                            b * m ≤ ⌊Real.log 2 / (2 * ε)⌋₊ →
                              2 * b * m * (d / (2 * b)) ≤ T →
                                ∀ (A : DPTheory.Papers.Paper07.OnePassStreamingAlg (Fin d) S ℝ),
                                  DPTheory.Papers.Paper07.PanPrivate A
                                      DPTheory.Papers.Paper07.EventSubstAdj T ε δ →
                                    (∀ (σ : DPTheory.Papers.Paper07.EventStream (Fin d)),
                                        List.length σ ≤ T →
                                          (∀ (u : Fin d), List.count u σ ≤ 2 * m) →
                                            ((A.eval σ).toMeasure
                                                  {y |
                                                    Δ <
                                                      |y -
                                                          DPTheory.Papers.Paper07.freqMoment p
                                                            σ|}).toReal ≤
                                              β) →
                                      |2 ^ p - 2| / 32 * ↑b * ↑m ^ p * √↑(d / (2 * b)) < Δ
```

### `DPTheory.Papers.Paper07.theorem4_cor_F0` (`theorem`, L7316)

```lean
theorem DPTheory.Papers.Paper07.theorem4_cor_F0 :
∀ {d T : ℕ} {S : Type u_1} [inst : MeasurableSpace S] [DiscreteMeasurableSpace S] {ε δ β Δ : ℝ},
  8 ≤ d →
    0 < ε →
      ε ≤ Real.log 2 / 2 →
        0 ≤ δ →
          δ ≤ ε / 20 →
            0 ≤ β →
              β ≤ 1 / 1000 →
                0 ≤ Δ →
                  d ≤ T →
                    ∀ (A : DPTheory.Papers.Paper07.OnePassStreamingAlg (Fin d) S ℝ),
                      DPTheory.Papers.Paper07.PanPrivate A DPTheory.Papers.Paper07.EventSubstAdj T ε
                          δ →
                        (∀ (σ : DPTheory.Papers.Paper07.EventStream (Fin d)),
                            List.length σ ≤ T →
                              ((A.eval σ).toMeasure
                                    {y | Δ < |y - DPTheory.Papers.Paper07.freqMoment 0 σ|}).toReal ≤
                                β) →
                          have b := min ⌊Real.log 2 / (2 * ε)⌋₊ (d / 4);
                          1 / 32 * ↑b * √↑(d / (2 * b)) < Δ
```

### `DPTheory.Papers.Paper07.theorem4_cor_Fp_superlinear` (`theorem`, L7351)

```lean
theorem DPTheory.Papers.Paper07.theorem4_cor_Fp_superlinear :
∀ {d T : ℕ} {S : Type u_1} [inst : MeasurableSpace S] [DiscreteMeasurableSpace S] {ε δ β Δ p : ℝ},
  8 ≤ d →
    0 < ε →
      ε ≤ Real.log 2 / 2 →
        0 ≤ δ →
          δ ≤ ε / 20 →
            0 ≤ β →
              β ≤ 1 / 1000 →
                0 ≤ Δ →
                  1 < p →
                    d * ⌊Real.log 2 / (2 * ε)⌋₊ ≤ T →
                      ∀ (A : DPTheory.Papers.Paper07.OnePassStreamingAlg (Fin d) S ℝ),
                        DPTheory.Papers.Paper07.PanPrivate A DPTheory.Papers.Paper07.EventSubstAdj T
                            ε δ →
                          (∀ (σ : DPTheory.Papers.Paper07.EventStream (Fin d)),
                              List.length σ ≤ T →
                                ((A.eval σ).toMeasure
                                      {y |
                                        Δ < |y - DPTheory.Papers.Paper07.freqMoment p σ|}).toReal ≤
                                  β) →
                            (2 ^ p - 2) / 32 * ↑⌊Real.log 2 / (2 * ε)⌋₊ ^ p * √↑(d / 2) < Δ
```

### `DPTheory.Papers.Paper07.abs_rpow_sub_le_mvt` (`theorem`, L7389)

```lean
theorem DPTheory.Papers.Paper07.abs_rpow_sub_le_mvt :
∀ {p M a b : ℝ},
  1 ≤ p → 0 ≤ M → 0 ≤ a → a ≤ M → 0 ≤ b → b ≤ M → |a ^ p - b ^ p| ≤ p * M ^ (p - 1) * |a - b|
```

### `DPTheory.Papers.Paper07.theorem4_cor_lp_norm` (`theorem`, L7426)

```lean
theorem DPTheory.Papers.Paper07.theorem4_cor_lp_norm :
∀ {d T : ℕ} {S : Type u_1} [inst : MeasurableSpace S] [DiscreteMeasurableSpace S] {ε δ β Δ p : ℝ},
  8 ≤ d →
    0 < ε →
      ε ≤ Real.log 2 / 2 →
        0 ≤ δ →
          δ ≤ ε / 20 →
            0 ≤ β →
              β ≤ 1 / 1000 →
                0 ≤ Δ →
                  1 < p →
                    p < 2 →
                      d * ⌊Real.log 2 / (2 * ε)⌋₊ ≤ T →
                        ∀ (A : DPTheory.Papers.Paper07.OnePassStreamingAlg (Fin d) S ℝ),
                          DPTheory.Papers.Paper07.PanPrivate A DPTheory.Papers.Paper07.EventSubstAdj
                              T ε δ →
                            (∀ (σ : DPTheory.Papers.Paper07.EventStream (Fin d)),
                                List.length σ ≤ T →
                                  ((A.eval σ).toMeasure
                                        {y | Δ < |y - DPTheory.Papers.Paper07.lpNorm p σ|}).toReal ≤
                                    β) →
                              have K₀ := ⌊Real.log 2 / (2 * ε)⌋₊;
                              have Mp := 2 * ↑K₀ * ↑d ^ (1 / p);
                              (2 ^ p - 2) / 32 * ↑K₀ ^ p * √↑(d / 2) < p * Mp ^ (p - 1) * Δ
```

### `DPTheory.Papers.Paper07.clipInt_eq_of_abs_le` (`theorem`, L7609)

```lean
theorem DPTheory.Papers.Paper07.clipInt_eq_of_abs_le :
∀ {K : ℕ} {z : ℤ}, |z| ≤ ↑K → DPTheory.Papers.Paper07.clipInt K z = z
```

### `DPTheory.Papers.Paper07.clipInt_abs_le` (`theorem`, L7615)

```lean
theorem DPTheory.Papers.Paper07.clipInt_abs_le :
∀ (K : ℕ) (z : ℤ), |DPTheory.Papers.Paper07.clipInt K z| ≤ |z|
```

### `DPTheory.Papers.Paper07.clipInt_mem` (`theorem`, L7627)

```lean
theorem DPTheory.Papers.Paper07.clipInt_mem :
∀ (K : ℕ) (z : ℤ),
  -↑K ≤ DPTheory.Papers.Paper07.clipInt K z ∧ DPTheory.Papers.Paper07.clipInt K z ≤ ↑K
```

### `DPTheory.Papers.Paper07.twoPhase_ell_bounds` (`theorem`, L7656)

```lean
theorem DPTheory.Papers.Paper07.twoPhase_ell_bounds :
∀ {n : ℕ} {δ β : ℝ},
  20 ≤ n →
    0 < δ →
      δ < 1 / 2 →
        0 < β →
          β < 1 / 2 →
            1 ≤ DPTheory.Papers.Paper07.twoPhase_ell n δ β ∧
              (2 ^ DPTheory.Papers.Paper07.twoPhase_ell n δ β)⁻¹ ≤ min δ β / (10 * (↑n + 1) ^ 2)
```

### `DPTheory.Papers.Paper07.twoPhase_tau_bounds` (`theorem`, L7692)

```lean
theorem DPTheory.Papers.Paper07.twoPhase_tau_bounds :
∀ {ε δ : ℝ},
  0 < ε →
    ε ≤ 1 →
      0 < δ →
        δ < 1 / 2 →
          1 ≤ DPTheory.Papers.Paper07.twoPhase_tau ε δ ∧
            Real.exp (-(ε * ↑(DPTheory.Papers.Paper07.twoPhase_tau ε δ))) ≤
              DPTheory.Papers.Paper07.twoPhase_δ0 δ / 2
```

### `DPTheory.Papers.Paper07.twoPhase_K1_bounds` (`theorem`, L7724)

```lean
theorem DPTheory.Papers.Paper07.twoPhase_K1_bounds :
∀ {n : ℕ} {ε δ β : ℝ},
  20 ≤ n →
    0 < ε →
      ε ≤ 1 →
        0 < δ →
          δ < 1 / 2 →
            0 < β →
              β < 1 / 2 →
                1 ≤ DPTheory.Papers.Paper07.twoPhase_K1 n ε δ β ∧
                  2 *
                      Real.exp
                        (-(ε / ↑(DPTheory.Papers.Paper07.twoPhase_ell n δ β) *
                            ↑(DPTheory.Papers.Paper07.twoPhase_K1 n ε δ β))) ≤
                    DPTheory.Papers.Paper07.twoPhase_δ0 δ /
                      (4 * ↑(DPTheory.Papers.Paper07.twoPhase_ell n δ β))
```

### `DPTheory.Papers.Paper07.twoPhase_K2_bounds` (`theorem`, L7779)

```lean
theorem DPTheory.Papers.Paper07.twoPhase_K2_bounds :
∀ {ε δ : ℝ},
  0 < ε →
    ε ≤ 1 →
      0 < δ →
        δ < 1 / 2 →
          1 ≤ DPTheory.Papers.Paper07.twoPhase_K2 ε δ ∧
            2 * Real.exp (-(ε * ↑(DPTheory.Papers.Paper07.twoPhase_K2 ε δ))) ≤
              DPTheory.Papers.Paper07.twoPhase_δ0 δ / 4
```

### `DPTheory.Papers.Paper07.union_toFinset_card_le_of_eventSubstAdj` (`theorem`, L7832)

```lean
theorem DPTheory.Papers.Paper07.union_toFinset_card_le_of_eventSubstAdj :
∀ {d n : ℕ} {σ σ' : DPTheory.Papers.Paper07.EventStream (Fin d)},
  DPTheory.Papers.Paper07.EventSubstAdj σ σ' →
    List.length σ = n → (List.toFinset σ ∪ List.toFinset σ').card ≤ n + 1
```

### `DPTheory.Papers.Paper07.twoPhase_privacy_collision_bound` (`theorem`, L7869)

```lean
theorem DPTheory.Papers.Paper07.twoPhase_privacy_collision_bound :
∀ {d n : ℕ} {δ β : ℝ},
  20 ≤ n →
    0 < δ →
      δ < 1 / 2 →
        0 < β →
          β < 1 / 2 →
            ∀
              (H :
                DPTheory.Papers.Paper07.PairwiseCollisionHash d
                  (DPTheory.Papers.Paper07.twoPhase_ell n δ β))
              {σ σ' : DPTheory.Papers.Paper07.EventStream (Fin d)},
              DPTheory.Papers.Paper07.EventSubstAdj σ σ' →
                List.length σ = n →
                  have x := ⊤;
                  (H.seedPMF.toMeasure
                        {h | ¬Set.InjOn (H.eval h) ↑(List.toFinset σ ∪ List.toFinset σ')}).toReal ≤
                    DPTheory.Papers.Paper07.twoPhase_δ0 δ / 2
```

### `DPTheory.Papers.Paper07.twoPhase_utility_collision_bound` (`theorem`, L7961)

```lean
theorem DPTheory.Papers.Paper07.twoPhase_utility_collision_bound :
∀ {d n : ℕ} {δ β : ℝ},
  20 ≤ n →
    0 < δ →
      δ < 1 / 2 →
        0 < β →
          β < 1 / 2 →
            ∀
              (H :
                DPTheory.Papers.Paper07.PairwiseCollisionHash d
                  (DPTheory.Papers.Paper07.twoPhase_ell n δ β))
              {σ : DPTheory.Papers.Paper07.EventStream (Fin d)},
              List.length σ = n →
                ∀ {iStar : Fin d},
                  4 / 5 * ↑n ≤ ↑(List.count iStar σ) →
                    have x := ⊤;
                    (H.seedPMF.toMeasure
                          {h |
                            ∃ u ∈ (List.toFinset σ).erase iStar,
                              H.eval h u = H.eval h iStar}).toReal <
                      β / 4
```

### `DPTheory.Papers.Paper07.twoPhase_run2_append` (`theorem`, L8065)

```lean
theorem DPTheory.Papers.Paper07.twoPhase_run2_append :
∀ {d ℓ : ℕ} (evalH : Fin d → Fin ℓ → Bool) (b : Fin ℓ → Bool) (τ : ℕ) (st : ℤ × Option (Fin d))
  (l₁ l₂ : DPTheory.Papers.Paper07.EventStream (Fin d)),
  DPTheory.Papers.Paper07.twoPhase_run2 evalH b τ st (l₁ ++ l₂) =
    DPTheory.Papers.Paper07.twoPhase_run2 evalH b τ
      (DPTheory.Papers.Paper07.twoPhase_run2 evalH b τ st l₁) l₂
```

### `DPTheory.Papers.Paper07.twoPhase_run2_no_match` (`theorem`, L8071)

```lean
theorem DPTheory.Papers.Paper07.twoPhase_run2_no_match :
∀ {d ℓ : ℕ} (evalH : Fin d → Fin ℓ → Bool) (b : Fin ℓ → Bool) (τ : ℕ) (st : ℤ × Option (Fin d))
  (l : DPTheory.Papers.Paper07.EventStream (Fin d)),
  (∀ x ∈ l, evalH x ≠ b) → DPTheory.Papers.Paper07.twoPhase_run2 evalH b τ st l = st
```

### `DPTheory.Papers.Paper07.twoPhase_path_independence` (`theorem`, L8084)

```lean
theorem DPTheory.Papers.Paper07.twoPhase_path_independence :
∀ {d ℓ : ℕ} (evalH : Fin d → Fin ℓ → Bool) (b : Fin ℓ → Bool) (τ : ℕ) (C₀ : ℤ) (uStar : Fin d),
  evalH uStar = b →
    ∀ (l : DPTheory.Papers.Paper07.EventStream (Fin d)),
      (∀ x ∈ l, evalH x = b → x = uStar) →
        have res := DPTheory.Papers.Paper07.twoPhase_run2 evalH b τ (C₀, none) l;
        res.1 = C₀ + ↑(List.count uStar l) ∧
          (res.2 = some uStar ↔ 1 ≤ List.count uStar l ∧ ↑τ ≤ C₀ + ↑(List.count uStar l)) ∧
            (res.2 = none ∨ res.2 = some uStar)
```

### `DPTheory.Papers.Paper07.twoPhase_ideal_coupling_eq` (`theorem`, L8136)

```lean
theorem DPTheory.Papers.Paper07.twoPhase_ideal_coupling_eq :
∀ {d ℓ : ℕ} (evalH : Fin d → Fin ℓ → Bool) (b : Fin ℓ → Bool) (τ K₂ : ℕ) (uStar : Fin d),
  evalH uStar = b →
    ∀ (l₁ l₂ : DPTheory.Papers.Paper07.EventStream (Fin d)),
      (∀ x ∈ l₁ ++ l₂, evalH x = b → x = uStar) →
        ∀ {Z₂ Zout : ℤ},
          |Z₂| ≤ ↑K₂ →
            |Zout| ≤ ↑K₂ →
              Z₂ < ↑τ →
                Zout < ↑τ →
                  have st_t :=
                    DPTheory.Papers.Paper07.twoPhase_run2 evalH b τ
                      (DPTheory.Papers.Paper07.clipInt K₂ Z₂, none) l₁;
                  have st_n :=
                    DPTheory.Papers.Paper07.twoPhase_run2 evalH b τ
                      (DPTheory.Papers.Paper07.clipInt K₂ Z₂, none) (l₁ ++ l₂);
                  have Y_real :=
                    if
                        st_n.2 ≠ none ∧
                          2 * ↑τ ≤ st_n.1 + DPTheory.Papers.Paper07.clipInt K₂ Zout then
                      st_n.2
                    else none;
                  st_t.1 = Z₂ + ↑(List.count uStar l₁) ∧
                    (st_t.2 = if ↑τ ≤ Z₂ + ↑(List.count uStar l₁) then some uStar else none) ∧
                      Y_real =
                        if 2 * ↑τ ≤ Z₂ + ↑(List.count uStar (l₁ ++ l₂)) + Zout then some uStar
                        else none
```

### `DPTheory.Papers.Paper07.iidPMF_apply` (`theorem`, L8191)

```lean
theorem DPTheory.Papers.Paper07.iidPMF_apply :
∀ {α : Type u_1} (q : PMF α) {K : ℕ} (v : Fin K → α),
  (DPTheory.Papers.Paper07.iidPMF K q) v = ∏ j, q (v j)
```

### `DPTheory.Papers.Paper07.discLap_vec_shift_ratio` (`theorem`, L8219)

```lean
theorem DPTheory.Papers.Paper07.discLap_vec_shift_ratio :
∀ {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {ε : ℝ} (hε : 0 < ε) (a a' : Fin ℓ → ℤ),
  ∑ j, |a j - a' j| ≤ ↑ℓ →
    ∀ (y : Fin ℓ → ℤ),
      have hεℓ := ⋯;
      (PMF.map (fun z j => a j + z j)
            (DPTheory.Papers.Paper07.iidPMF ℓ (DPTheory.discLapPMF (ε / ↑ℓ) hεℓ)))
          y ≤
        ENNReal.ofReal (Real.exp ε) *
          (PMF.map (fun z j => a' j + z j)
              (DPTheory.Papers.Paper07.iidPMF ℓ (DPTheory.discLapPMF (ε / ↑ℓ) hεℓ)))
            y
```

### `DPTheory.Papers.Paper07.approxDP_of_coupling` (`theorem`, L8288)

```lean
theorem DPTheory.Papers.Paper07.approxDP_of_coupling :
∀ {R : Type u_1} {Ω : Type u_2} [inst : MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (μ : PMF R)
  (f₁ f₂ g₁ g₂ : R → PMF Ω) (G : Set R) [inst_2 : DecidablePred fun x => x ∈ G] {ε γ : ℝ},
  0 ≤ ε →
    0 ≤ γ →
      (∑' (r : R), if r ∈ G then 0 else μ r) ≤ ENNReal.ofReal γ →
        (∀ r ∈ G, f₁ r = g₁ r ∧ f₂ r = g₂ r) →
          (∀ (ω : Ω), (μ.bind g₁) ω ≤ ENNReal.ofReal (Real.exp ε) * (μ.bind g₂) ω) →
            ∀ (E : Set Ω),
              (μ.bind f₁).toMeasure E ≤
                ENNReal.ofReal (Real.exp ε) * (μ.bind f₂).toMeasure E +
                  ENNReal.ofReal ((1 + Real.exp ε) * γ)
```

### `DPTheory.Papers.Paper07.twoPhase_E1_tail_bound` (`theorem`, L8353)

```lean
theorem DPTheory.Papers.Paper07.twoPhase_E1_tail_bound :
∀ {n : ℕ} {ε δ β : ℝ} (hn : 20 ≤ n) (hε0 : 0 < ε),
  ε ≤ 1 →
    ∀ (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hβ0 : 0 < β) (hβ1 : β < 1 / 2),
      let ℓ := DPTheory.Papers.Paper07.twoPhase_ell n δ β;
      have K₁ := DPTheory.Papers.Paper07.twoPhase_K1 n ε δ β;
      have hℓ := ⋯;
      have hεℓ := ⋯;
      have μZ := DPTheory.Papers.Paper07.iidPMF ℓ (DPTheory.discLapPMF (ε / ↑ℓ) hεℓ);
      (∑' (p : (Fin ℓ → ℤ) × (Fin ℓ → ℤ)),
          if ∀ (j : Fin ℓ), |p.1 j| ≤ ↑K₁ ∧ |p.2 j| ≤ ↑K₁ then 0 else μZ p.1 * μZ p.2) ≤
        ENNReal.ofReal (DPTheory.Papers.Paper07.twoPhase_δ0 δ / 2)
```

### `DPTheory.Papers.Paper07.twoPhase_Egood_tail_bound` (`theorem`, L8474)

```lean
theorem DPTheory.Papers.Paper07.twoPhase_Egood_tail_bound :
∀ {ε δ : ℝ} (hε0 : 0 < ε),
  ε ≤ 1 →
    0 < δ →
      δ < 1 / 2 →
        have K₂ := DPTheory.Papers.Paper07.twoPhase_K2 ε δ;
        have τ := DPTheory.Papers.Paper07.twoPhase_tau ε δ;
        have μ := DPTheory.discLapPMF ε hε0;
        (∑' (p : ℤ × ℤ),
            if |p.1| ≤ ↑K₂ ∧ |p.2| ≤ ↑K₂ ∧ p.1 < ↑τ ∧ p.2 < ↑τ then 0 else μ p.1 * μ p.2) ≤
          ENNReal.ofReal (3 * DPTheory.Papers.Paper07.twoPhase_δ0 δ / 2)
```

### `DPTheory.Papers.Paper07.clipInt_ge_neg_of_ge_neg` (`theorem`, L8575)

```lean
theorem DPTheory.Papers.Paper07.clipInt_ge_neg_of_ge_neg :
∀ {K : ℕ} {z : ℤ} {M : ℝ}, 0 ≤ M → -M ≤ ↑z → -M ≤ ↑(DPTheory.Papers.Paper07.clipInt K z)
```

### `DPTheory.Papers.Paper07.twoPhase_bitSum_nil` (`theorem`, L8592)

```lean
theorem DPTheory.Papers.Paper07.twoPhase_bitSum_nil :
∀ {d ℓ : ℕ} (evalH : Fin d → Fin ℓ → Bool) (j : Fin ℓ),
  DPTheory.Papers.Paper07.twoPhase_bitSum evalH [] j = 0
```

### `DPTheory.Papers.Paper07.twoPhase_bitSum_cons` (`theorem`, L8595)

```lean
theorem DPTheory.Papers.Paper07.twoPhase_bitSum_cons :
∀ {d ℓ : ℕ} (evalH : Fin d → Fin ℓ → Bool) (x : Fin d)
  (l : DPTheory.Papers.Paper07.EventStream (Fin d)) (j : Fin ℓ),
  DPTheory.Papers.Paper07.twoPhase_bitSum evalH (x :: l) j =
    (if evalH x j = true then 1 else 0) + DPTheory.Papers.Paper07.twoPhase_bitSum evalH l j
```

### `DPTheory.Papers.Paper07.twoPhase_bitSum_append` (`theorem`, L8601)

```lean
theorem DPTheory.Papers.Paper07.twoPhase_bitSum_append :
∀ {d ℓ : ℕ} (evalH : Fin d → Fin ℓ → Bool) (l₁ l₂ : DPTheory.Papers.Paper07.EventStream (Fin d))
  (j : Fin ℓ),
  DPTheory.Papers.Paper07.twoPhase_bitSum evalH (l₁ ++ l₂) j =
    DPTheory.Papers.Paper07.twoPhase_bitSum evalH l₁ j +
      DPTheory.Papers.Paper07.twoPhase_bitSum evalH l₂ j
```

### `DPTheory.Papers.Paper07.eventSubstAdj_exists_split` (`theorem`, L8607)

```lean
theorem DPTheory.Papers.Paper07.eventSubstAdj_exists_split :
∀ {X : Type u_1} [DecidableEq X] {σ₁ σ₂ : DPTheory.Papers.Paper07.EventStream X},
  DPTheory.Papers.Paper07.EventSubstAdj σ₁ σ₂ →
    σ₁ = σ₂ ∨ ∃ pre suf x₁ x₂, σ₁ = pre ++ x₁ :: suf ∧ σ₂ = pre ++ x₂ :: suf ∧ x₁ ≠ x₂
```

### `DPTheory.Papers.Paper07.twoPhase_bitSum_subst_l1` (`theorem`, L8651)

```lean
theorem DPTheory.Papers.Paper07.twoPhase_bitSum_subst_l1 :
∀ {d ℓ : ℕ} (evalH : Fin d → Fin ℓ → Bool) {l₁ l₂ : DPTheory.Papers.Paper07.EventStream (Fin d)},
  DPTheory.Papers.Paper07.EventSubstAdj l₁ l₂ →
    ∑ j,
        |DPTheory.Papers.Paper07.twoPhase_bitSum evalH l₁ j -
            DPTheory.Papers.Paper07.twoPhase_bitSum evalH l₂ j| ≤
      ↑ℓ
```

### `DPTheory.Papers.Paper07.twoPhaseAlg_panPrivate` (`theorem`, L8995)

```lean
theorem DPTheory.Papers.Paper07.twoPhaseAlg_panPrivate :
∀ {d n : ℕ} {ε δ β : ℝ} (hn : 20 ≤ n) (hε0 : 0 < ε),
  ε ≤ 1 →
    ∀ (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
      (H :
        DPTheory.Papers.Paper07.PairwiseCollisionHash d
          (DPTheory.Papers.Paper07.twoPhase_ell n δ β)),
      have x := ⊤;
      have x_1 := ⊤;
      DPTheory.Papers.Paper07.PanPrivateFixed
        (DPTheory.Papers.Paper07.twoPhaseAlg hn hε0 hδ0 hδ1 hβ0 hβ1 H) n ε δ
```

### `DPTheory.Papers.Paper07.twoPhaseAlg_utility` (`theorem`, L9790)

```lean
theorem DPTheory.Papers.Paper07.twoPhaseAlg_utility :
∀ {d n : ℕ} {ε δ β : ℝ} (hn : 20 ≤ n) (hε0 : 0 < ε),
  ε ≤ 1 →
    ∀ (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
      (H :
        DPTheory.Papers.Paper07.PairwiseCollisionHash d
          (DPTheory.Papers.Paper07.twoPhase_ell n δ β)),
      60 * ↑(DPTheory.Papers.Paper07.twoPhase_ell n δ β) / ε *
            Real.log (8 * ↑(DPTheory.Papers.Paper07.twoPhase_ell n δ β) / β) ≤
          ↑n →
        10 / 3 * (2 * ↑(DPTheory.Papers.Paper07.twoPhase_tau ε δ) + 2 / ε * Real.log (8 / β)) ≤ ↑n →
          ∀ {σ : DPTheory.Papers.Paper07.EventStream (Fin d)},
            List.length σ = n →
              ∀ {iStar : Fin d},
                4 / 5 * ↑n ≤ ↑(List.count iStar σ) →
                  have x := ⊤;
                  (((DPTheory.Papers.Paper07.twoPhaseAlg hn hε0 hδ0 hδ1 hβ0 hβ1 H).eval σ).toMeasure
                        {y | y ≠ some iStar}).toReal <
                    β
```

### `DPTheory.Papers.Paper07.affineGF2Hash_seed_bits` (`theorem`, L10423)

```lean
theorem DPTheory.Papers.Paper07.affineGF2Hash_seed_bits :
∀ (d ℓ : ℕ) (hℓ : 1 ≤ ℓ),
  Nat.clog 2 (Fintype.card (DPTheory.Papers.Paper07.affineGF2Hash d ℓ hℓ).Seed) =
    2 * max (Nat.clog 2 d) ℓ
```

### `DPTheory.Papers.Paper07.TwoPhaseFiniteState.toState_injective` (`theorem`, L10447)

```lean
theorem DPTheory.Papers.Paper07.TwoPhaseFiniteState.toState_injective :
∀ {Seed : Type} {d n ℓ K₁ K₂ : ℕ},
  Function.Injective DPTheory.Papers.Paper07.TwoPhaseFiniteState.toState
```

### `DPTheory.Papers.Paper07.twoPhaseAlg_reachable_in_finiteState` (`theorem`, L10496)

```lean
theorem DPTheory.Papers.Paper07.twoPhaseAlg_reachable_in_finiteState :
∀ {d n : ℕ} {ε δ β : ℝ} (hn : 20 ≤ n) (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hβ0 : 0 < β)
  (hβ1 : β < 1 / 2)
  (H : DPTheory.Papers.Paper07.PairwiseCollisionHash d (DPTheory.Papers.Paper07.twoPhase_ell n δ β))
  {σ : DPTheory.Papers.Paper07.EventStream (Fin d)},
  List.length σ = n →
    ∀ {t : ℕ},
      t ≤ n →
        ∀
          {st :
            DPTheory.Papers.Paper07.TwoPhaseState H.Seed d
              (DPTheory.Papers.Paper07.twoPhase_ell n δ β)},
          ((DPTheory.Papers.Paper07.twoPhaseAlg hn hε0 hδ0 hδ1 hβ0 hβ1 H).stateAfter
                  (List.take t σ))
                st ≠
              0 →
            ∃ fs, fs.toState = st
```

### `DPTheory.Papers.Paper07.twoPhaseFiniteState_space_bits` (`theorem`, L10592)

```lean
theorem DPTheory.Papers.Paper07.twoPhaseFiniteState_space_bits :
∀ (Seed : Type) [inst : Fintype Seed] (d n ℓ K₁ K₂ : ℕ),
  Nat.clog 2 (Fintype.card (DPTheory.Papers.Paper07.TwoPhaseFiniteState Seed d n ℓ K₁ K₂)) ≤
    1 + Nat.clog 2 (Fintype.card Seed) +
      max
        (Nat.clog 2 (DPTheory.Papers.Paper07.twoPhase_n1 n + 1) +
          ℓ * Nat.clog 2 (2 * K₁ + DPTheory.Papers.Paper07.twoPhase_n1 n + 1))
        (Nat.clog 2 (DPTheory.Papers.Paper07.twoPhase_n2 n + 1) + ℓ +
            Nat.clog 2 (2 * K₂ + DPTheory.Papers.Paper07.twoPhase_n2 n + 1) +
          Nat.clog 2 (d + 1))
```

### `DPTheory.Papers.Paper07.twoPhase_sufficient_n` (`theorem`, L10652)

```lean
theorem DPTheory.Papers.Paper07.twoPhase_sufficient_n :
∀ {ε δ β : ℝ},
  0 < ε →
    ε ≤ 1 →
      0 < δ →
        δ < 1 / 2 →
          0 < β →
            β < 1 / 2 →
              ∀ {n : ℕ},
                DPTheory.Papers.Paper07.twoPhase_minN ε δ β ≤ n →
                  20 ≤ n ∧
                    60 * ↑(DPTheory.Papers.Paper07.twoPhase_ell n δ β) / ε *
                          Real.log (8 * ↑(DPTheory.Papers.Paper07.twoPhase_ell n δ β) / β) ≤
                        ↑n ∧
                      10 / 3 *
                          (2 * ↑(DPTheory.Papers.Paper07.twoPhase_tau ε δ) +
                            2 / ε * Real.log (8 / β)) ≤
                        ↑n
```

### `DPTheory.Papers.Paper07.theoremD2_endToEnd` (`theorem`, L10866)

```lean
theorem DPTheory.Papers.Paper07.theoremD2_endToEnd :
∀ {d n : ℕ} {ε δ β : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hβ0 : 0 < β)
  (hβ1 : β < 1 / 2) (hn_min : DPTheory.Papers.Paper07.twoPhase_minN ε δ β ≤ n),
  let ℓ := DPTheory.Papers.Paper07.twoPhase_ell n δ β;
  have hn20 := ⋯;
  have hℓ1 := ⋯;
  have H := DPTheory.Papers.Paper07.affineGF2Hash d ℓ hℓ1;
  have A := DPTheory.Papers.Paper07.twoPhaseAlg hn20 hε0 hδ0 hδ1 hβ0 hβ1 H;
  have x := ⊤;
  have x_1 := ⊤;
  DPTheory.Papers.Paper07.PanPrivateFixed A n ε δ ∧
    (∀ (σ : DPTheory.Papers.Paper07.EventStream (Fin d)) (iStar : Fin d),
        List.length σ = n →
          4 / 5 * ↑n ≤ ↑(List.count iStar σ) →
            ((A.eval σ).toMeasure {y | y ≠ some iStar}).toReal < β) ∧
      (∀ (σ : DPTheory.Papers.Paper07.EventStream (Fin d)) (t : ℕ)
          (st : DPTheory.Papers.Paper07.TwoPhaseState H.Seed d ℓ),
          List.length σ = n →
            t ≤ n → (A.stateAfter (List.take t σ)) st ≠ 0 → ∃ fs, fs.toState = st) ∧
        Nat.clog 2
            (Fintype.card
              (DPTheory.Papers.Paper07.TwoPhaseFiniteState H.Seed d n ℓ
                (DPTheory.Papers.Paper07.twoPhase_K1 n ε δ β)
                (DPTheory.Papers.Paper07.twoPhase_K2 ε δ))) ≤
          1 + 2 * max (Nat.clog 2 d) ℓ +
            max
              (Nat.clog 2 (DPTheory.Papers.Paper07.twoPhase_n1 n + 1) +
                ℓ *
                  Nat.clog 2
                    (2 * DPTheory.Papers.Paper07.twoPhase_K1 n ε δ β +
                        DPTheory.Papers.Paper07.twoPhase_n1 n +
                      1))
              (Nat.clog 2 (DPTheory.Papers.Paper07.twoPhase_n2 n + 1) + ℓ +
                  Nat.clog 2
                    (2 * DPTheory.Papers.Paper07.twoPhase_K2 ε δ +
                        DPTheory.Papers.Paper07.twoPhase_n2 n +
                      1) +
                Nat.clog 2 (d + 1))
```

## 3. Compiled Non-Vacuity Witnesses (4)

### `DPTheory.Papers.Paper07.witness_nonvac_thm1_params` (`theorem`, L11013)

```lean
theorem DPTheory.Papers.Paper07.witness_nonvac_thm1_params :
have g := DPTheory.Papers.Paper07.thm1_g 0.2;
have L' := DPTheory.Papers.Paper07.thm1_L' 0.2 3;
have M := DPTheory.Papers.Paper07.thm1_M 100 0.2 3;
(1 ≤ g ∧ 5 ≤ L' ∧ 1 ≤ M ∧ g * (M + L') ≤ 100) ∧
  (∃ A, DPTheory.Papers.Paper07.IsDisjNO M L' A) ∧ ∃ A, DPTheory.Papers.Paper07.IsDisjYES M L' A
```

### `DPTheory.Papers.Paper07.witness_nonvac_thm2` (`theorem`, L11038)

```lean
theorem DPTheory.Papers.Paper07.witness_nonvac_thm2 :
∃ S x,
  ∃ (x_1 : Nonempty S),
    ∃ Alg,
      DPTheory.ProbPureDP (fun σ => (Alg.eval σ).toMeasure) DPTheory.Papers.Paper07.UserAddRemoveAdj
          1 ∧
        ∀ (σ : DPTheory.Papers.Paper07.UserStream (Fin 100) Bool),
          List.length σ ≤ 100 →
            DPTheory.Papers.Paper07.OnePerUser σ →
              ((Alg.eval σ).toMeasure
                    {y | 2000 < |↑y - ↑(DPTheory.Papers.Paper07.binarySum σ)|}).toReal ≤
                1 / 4
```

### `DPTheory.Papers.Paper07.witness_nonvac_thm3` (`theorem`, L11074)

```lean
theorem DPTheory.Papers.Paper07.witness_nonvac_thm3 :
(DPTheory.Papers.Paper07.BMState.bmPureStreamingAlg 100 1).spaceBits ≤ 10 ∧
  DPTheory.ProbPureDP
    (fun σ => ((DPTheory.Papers.Paper07.BMState.bmPureStreamingAlg 100 1).eval ↑σ).toMeasure)
    (fun σ σ' => DPTheory.Papers.Paper07.EventAdj ↑σ ↑σ') 1
```

### `DPTheory.Papers.Paper07.witness_nonvac_thmD2` (`theorem`, L11088)

```lean
theorem DPTheory.Papers.Paper07.witness_nonvac_thmD2 :
let n := DPTheory.Papers.Paper07.twoPhase_minN 1 (1 / 4) (1 / 8);
let ℓ := DPTheory.Papers.Paper07.twoPhase_ell n (1 / 4) (1 / 8);
have hn20 := ⋯;
have hℓ1 := ⋯;
have H := DPTheory.Papers.Paper07.affineGF2Hash 4 ℓ hℓ1;
have A :=
  DPTheory.Papers.Paper07.twoPhaseAlg hn20 DPTheory.Papers.Paper07.witness_nonvac_thmD2._proof_1
    DPTheory.Papers.Paper07.witness_nonvac_thmD2._proof_3
    DPTheory.Papers.Paper07.witness_nonvac_thmD2._proof_4
    DPTheory.Papers.Paper07.witness_nonvac_thmD2._proof_5
    DPTheory.Papers.Paper07.witness_nonvac_thmD2._proof_6 H;
have x := ⊤;
have x_1 := ⊤;
DPTheory.Papers.Paper07.PanPrivateFixed A n 1 (1 / 4) ∧
  ((A.eval (List.replicate n 0)).toMeasure {y | y ≠ some 0}).toReal < 1 / 8 ∧
    (∀ (σ : DPTheory.Papers.Paper07.EventStream (Fin 4)) (t : ℕ)
        (st : DPTheory.Papers.Paper07.TwoPhaseState H.Seed 4 ℓ),
        List.length σ = n → t ≤ n → (A.stateAfter (List.take t σ)) st ≠ 0 → ∃ fs, fs.toState = st) ∧
      Nat.clog 2
          (Fintype.card
            (DPTheory.Papers.Paper07.TwoPhaseFiniteState H.Seed 4 n ℓ
              (DPTheory.Papers.Paper07.twoPhase_K1 n 1 (1 / 4) (1 / 8))
              (DPTheory.Papers.Paper07.twoPhase_K2 1 (1 / 4)))) ≤
        1 + 2 * max (Nat.clog 2 4) ℓ +
          max
            (Nat.clog 2 (DPTheory.Papers.Paper07.twoPhase_n1 n + 1) +
              ℓ *
                Nat.clog 2
                  (2 * DPTheory.Papers.Paper07.twoPhase_K1 n 1 (1 / 4) (1 / 8) +
                      DPTheory.Papers.Paper07.twoPhase_n1 n +
                    1))
            (Nat.clog 2 (DPTheory.Papers.Paper07.twoPhase_n2 n + 1) + ℓ +
                Nat.clog 2
                  (2 * DPTheory.Papers.Paper07.twoPhase_K2 1 (1 / 4) +
                      DPTheory.Papers.Paper07.twoPhase_n2 n +
                    1) +
              Nat.clog 2 (4 + 1))
```

## 4. Negative-Control / Anti-Gaming Theorems (4)

### `DPTheory.Papers.Paper07.witness_negControl_zeroMeasure` (`theorem`, L10921)

```lean
theorem DPTheory.Papers.Paper07.witness_negControl_zeroMeasure :
DPTheory.ApproxDP (fun x => 0) (fun x x_1 => True) 0 0 ∧
  ¬DPTheory.ProbApproxDP (fun x => 0) (fun x x_1 => True) 0 0 ∧
    ¬DPTheory.ProbPureDP (fun x => 0) (fun x x_1 => True) 0
```

### `DPTheory.Papers.Paper07.witness_negControl_eventAdj_separation` (`theorem`, L10935)

```lean
theorem DPTheory.Papers.Paper07.witness_negControl_eventAdj_separation :
DPTheory.Papers.Paper07.EventSubstAdj [true] [false] ∧
  ¬DPTheory.Papers.Paper07.EventAddRemoveAdj [true] [false] ∧
    DPTheory.Papers.Paper07.EventAdj [true] [false]
```

### `DPTheory.Papers.Paper07.witness_negControl_bucket_overflow` (`theorem`, L10956)

```lean
theorem DPTheory.Papers.Paper07.witness_negControl_bucket_overflow :
have σ := [(0, true), (1, true)];
DPTheory.Papers.Paper07.OnePerUser σ ∧
  DPTheory.Papers.Paper07.binarySum σ = 2 ∧ DPTheory.Papers.Paper07.bucketSum (fun x => 0) σ = 1
```

### `DPTheory.Papers.Paper07.witness_negControl_pan_indiscrete_vs_discrete` (`theorem`, L10968)

```lean
theorem DPTheory.Papers.Paper07.witness_negControl_pan_indiscrete_vs_discrete :
have leak := { init := PMF.pure false, step := fun x x_1 => PMF.pure x_1, out := PMF.pure };
(have x := ⊥;
  DPTheory.Papers.Paper07.PanPrivateFixed leak 1 0 0) ∧
  have x := ⊤;
  ¬DPTheory.Papers.Paper07.PanPrivateFixed leak 1 0 0
```

## 5. Index of Remaining Public Declarations (5)

| Line | Kind | Declaration |
|---:|---|---|
| L2309 | `def` | `DPTheory.Papers.Paper07.instFintypeGF2` |
| L3647 | `def` | `DPTheory.Papers.Paper07.instDecidableEqBMState` |
| L3647 | `def` | `DPTheory.Papers.Paper07.instDecidableEqBMState.decEq` |
| L8675 | `def` | `DPTheory.Papers.Paper07.instDecidableEqTwoPhaseState` |
| L8675 | `def` | `DPTheory.Papers.Paper07.instDecidableEqTwoPhaseState.decEq` |
