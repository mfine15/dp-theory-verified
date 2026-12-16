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
| Headline Transitive Local Defs Included | 90 / 90 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 4 |
| Negative-Control / Anti-Gaming Theorems | 4 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (96)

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

### `DPTheory.Papers.Paper07.freqMoment` (`def`, L5385)

```lean
def DPTheory.Papers.Paper07.freqMoment :
{d : ℕ} → ℝ → DPTheory.Papers.Paper07.EventStream (Fin d) → ℝ
:=
fun {d} p σ => ∑ u, if List.count u σ = 0 then 0 else ↑(List.count u σ) ^ p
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

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (20)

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

### `DPTheory.Papers.Paper07.twoArrayMedianMech_probPureDP` (`theorem`, L2209)

```lean
theorem DPTheory.Papers.Paper07.twoArrayMedianMech_probPureDP :
∀ {N B : ℕ} (hashDist : PMF (Fin N → Fin B)) (C : ℕ) (hC : 0 < C) (ε : ℝ) (hε : 0 < ε),
  DPTheory.ProbPureDP
    (fun σ => (DPTheory.Papers.Paper07.twoArrayMedianMech hashDist C hC ε hε σ).toMeasure)
    DPTheory.Papers.Paper07.UserAddRemoveAdj ε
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

### `DPTheory.Papers.Paper07.BMState.bmPureMech_probPureDP_eventAdj` (`theorem`, L4348)

```lean
theorem DPTheory.Papers.Paper07.BMState.bmPureMech_probPureDP_eventAdj :
∀ {d : ℕ} [inst : NeZero d] {ε : ℝ},
  0 ≤ ε →
    DPTheory.ProbPureDP (fun σ => (DPTheory.Papers.Paper07.BMState.bmPureMech ε σ).toMeasure)
      DPTheory.Papers.Paper07.EventAdj ε
```

### `DPTheory.Papers.Paper07.BMState.bmPureMech_probPureDP` (`theorem`, L4581)

```lean
theorem DPTheory.Papers.Paper07.BMState.bmPureMech_probPureDP :
∀ {d : ℕ} [inst : NeZero d] {ε : ℝ},
  0 ≤ ε →
    DPTheory.ProbPureDP (fun σ => (DPTheory.Papers.Paper07.BMState.bmPureMech ε σ).toMeasure)
      DPTheory.Papers.Paper07.EventSubstAdj ε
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

## 5. Index of Remaining Public Declarations (197)

| Line | Kind | Declaration |
|---:|---|---|
| L180 | `theorem` | `DPTheory.Papers.Paper07.eventSubstAdj_refl` |
| L183 | `theorem` | `DPTheory.Papers.Paper07.eventSubstAdj_symm` |
| L188 | `theorem` | `DPTheory.Papers.Paper07.eventSubstAdj_ofFn_of_hammingAdj` |
| L219 | `theorem` | `DPTheory.Papers.Paper07.eventAddRemoveAdj_refl` |
| L222 | `theorem` | `DPTheory.Papers.Paper07.eventAddRemoveAdj_symm` |
| L234 | `theorem` | `DPTheory.Papers.Paper07.eventAdj_refl` |
| L237 | `theorem` | `DPTheory.Papers.Paper07.eventAdj_symm` |
| L251 | `theorem` | `DPTheory.Papers.Paper07.removeUser_length_le` |
| L260 | `theorem` | `DPTheory.Papers.Paper07.userAddRemoveAdj_refl` |
| L263 | `theorem` | `DPTheory.Papers.Paper07.userAddRemoveAdj_symm` |
| L270 | `theorem` | `DPTheory.Papers.Paper07.userAddRemoveAdj_removeUser` |
| L279 | `theorem` | `DPTheory.Papers.Paper07.boundedUserAdj_refl` |
| L283 | `theorem` | `DPTheory.Papers.Paper07.boundedUserAdj_symm` |
| L288 | `def` | `DPTheory.Papers.Paper07.removeUsers` |
| L293 | `theorem` | `DPTheory.Papers.Paper07.removeUsers_length_le` |
| L300 | `theorem` | `DPTheory.Papers.Paper07.removeUsers_eq_filter` |
| L312 | `theorem` | `DPTheory.Papers.Paper07.adjChain_removeUsers` |
| L338 | `theorem` | `DPTheory.Papers.Paper07.onePerUser_filter` |
| L343 | `theorem` | `DPTheory.Papers.Paper07.onePerUser_removeUser` |
| L369 | `theorem` | `DPTheory.Papers.Paper07.MultiPassStreamingAlg.runPassFrom_append` |
| L418 | `theorem` | `DPTheory.Papers.Paper07.OnePassStreamingAlg.runFrom_append` |
| L447 | `theorem` | `DPTheory.Papers.Paper07.OnePassStreamingAlg.intrusionJoint_map_fst` |
| L466 | `theorem` | `DPTheory.Papers.Paper07.OnePassStreamingAlg.intrusionJoint_map_snd` |
| L491 | `theorem` | `DPTheory.Papers.Paper07.OnePassStreamingAlg.eval_append` |
| L508 | `theorem` | `DPTheory.Papers.Paper07.pmf_map_toMeasure_general` |
| L574 | `theorem` | `DPTheory.Papers.Paper07.PanPrivateFixed.state_dp` |
| L592 | `theorem` | `DPTheory.Papers.Paper07.PanPrivateFixed.output_dp` |
| L609 | `theorem` | `DPTheory.Papers.Paper07.PanPrivate.prefix_state_dp` |
| L635 | `theorem` | `DPTheory.Papers.Paper07.sum_exp_le_mul_exp` |
| L647 | `theorem` | `DPTheory.Papers.Paper07.two_sided_group_privacy_upper` |
| L678 | `theorem` | `DPTheory.Papers.Paper07.two_sided_group_privacy_lower` |
| L707 | `theorem` | `DPTheory.Papers.Paper07.binarySum_eq_length_of_all_true` |
| L715 | `theorem` | `DPTheory.Papers.Paper07.lp_norm_one_item_eq` |
| L752 | `def` | `DPTheory.Papers.Paper07.disjWeight` |
| L756 | `theorem` | `DPTheory.Papers.Paper07.disjWeight_le_of_NO` |
| L765 | `theorem` | `DPTheory.Papers.Paper07.disjWeight_le_of_YES` |
| L847 | `theorem` | `DPTheory.Papers.Paper07.log_five_fourths_bounds` |
| L996 | `theorem` | `DPTheory.Papers.Paper07.dupUserId_injective` |
| L1014 | `theorem` | `DPTheory.Papers.Paper07.mem_finsetToList` |
| L1018 | `theorem` | `DPTheory.Papers.Paper07.nodup_finsetToList` |
| L1021 | `theorem` | `DPTheory.Papers.Paper07.length_finsetToList` |
| L1036 | `theorem` | `DPTheory.Papers.Paper07.playerBlock_length` |
| L1046 | `theorem` | `DPTheory.Papers.Paper07.playerBlock_all_true` |
| L1053 | `theorem` | `DPTheory.Papers.Paper07.mem_playerBlock_fst_iff` |
| L1065 | `theorem` | `DPTheory.Papers.Paper07.playerBlock_onePerUser` |
| L1088 | `theorem` | `DPTheory.Papers.Paper07.disjStream_length` |
| L1101 | `theorem` | `DPTheory.Papers.Paper07.disjStream_all_true` |
| L1108 | `theorem` | `DPTheory.Papers.Paper07.disjStream_binarySum` |
| L1113 | `theorem` | `DPTheory.Papers.Paper07.disjStream_onePerUser_of_NO` |
| L1129 | `def` | `DPTheory.Papers.Paper07.collidingUsers` |
| L1133 | `theorem` | `DPTheory.Papers.Paper07.collidingUsers_length` |
| L1137 | `theorem` | `DPTheory.Papers.Paper07.removeUsers_playerBlock` |
| L1184 | `theorem` | `DPTheory.Papers.Paper07.disjStream_yes_base` |
| L1268 | `theorem` | `DPTheory.Papers.Paper07.streamToBlackboard_commBits` |
| L1379 | `theorem` | `DPTheory.Papers.Paper07.streamToBlackboard_eval_eq` |
| L1688 | `theorem` | `DPTheory.Papers.Paper07.pmf_map_bool_true_toReal` |
| L1696 | `theorem` | `DPTheory.Papers.Paper07.pmf_map_bool_false_toReal` |
| L1946 | `theorem` | `DPTheory.Papers.Paper07.binaryMedian_rank_margins` |
| L2001 | `theorem` | `DPTheory.Papers.Paper07.bucketRun_from_eq` |
| L2020 | `theorem` | `DPTheory.Papers.Paper07.bucketRun_eq_capped_count` |
| L2031 | `theorem` | `DPTheory.Papers.Paper07.bucketCapping_state_space_bits` |
| L2040 | `theorem` | `DPTheory.Papers.Paper07.bucketRun_removeUser_ne` |
| L2063 | `theorem` | `DPTheory.Papers.Paper07.bucketSum_user_sensitivity` |
| L2097 | `theorem` | `DPTheory.Papers.Paper07.sum_bucket_countP_eq_binarySum` |
| L2114 | `theorem` | `DPTheory.Papers.Paper07.bucketSum_eq_binarySum_of_no_overflow` |
| L2163 | `theorem` | `DPTheory.Papers.Paper07.bucketCappingMech_fixedHash_tail` |
| L2194 | `theorem` | `DPTheory.Papers.Paper07.userAddRemoveAdj_map_not` |
| L2271 | `theorem` | `DPTheory.Papers.Paper07.twoArrayMedian_rank_error` |
| L2309 | `def` | `DPTheory.Papers.Paper07.instFintypeGF2` |
| L2314 | `theorem` | `DPTheory.Papers.Paper07.gf2_card` |
| L2324 | `theorem` | `DPTheory.Papers.Paper07.polyEval_add` |
| L2329 | `theorem` | `DPTheory.Papers.Paper07.polyEval_surjective` |
| L2356 | `theorem` | `DPTheory.Papers.Paper07.card_filter_polyEval_eq` |
| L2431 | `theorem` | `DPTheory.Papers.Paper07.uniformFintypePMF_apply` |
| L2435 | `theorem` | `DPTheory.Papers.Paper07.gf2Embed_injective` |
| L2447 | `theorem` | `DPTheory.Papers.Paper07.card_filter_gf2Proj_eq` |
| L2490 | `theorem` | `DPTheory.Papers.Paper07.polyHash_seed_bits` |
| L2496 | `theorem` | `DPTheory.Papers.Paper07.card_filter_polyHashEval_eq` |
| L2570 | `theorem` | `DPTheory.Papers.Paper07.descFactorial_ge_sub_pow` |
| L2579 | `theorem` | `DPTheory.Papers.Paper07.polyHash_bucket_overflow_card_le` |
| L2699 | `theorem` | `DPTheory.Papers.Paper07.discLapPMF_real_tail_le` |
| L2727 | `theorem` | `DPTheory.Papers.Paper07.countP_bucket_eq_card_filter_of_onePerUser` |
| L2935 | `theorem` | `DPTheory.Papers.Paper07.bucketCappingCase1Alg_eval_eq` |
| L2976 | `theorem` | `DPTheory.Papers.Paper07.bucketCappingCase2Alg_eval_eq` |
| L3355 | `theorem` | `DPTheory.Papers.Paper07.parallelMedianAlg_eval_eq` |
| L3647 | `def` | `DPTheory.Papers.Paper07.instDecidableEqBMState` |
| L3647 | `def` | `DPTheory.Papers.Paper07.instDecidableEqBMState.decEq` |
| L3663 | `def` | `DPTheory.Papers.Paper07.BMState.dStar` |
| L3674 | `theorem` | `DPTheory.Papers.Paper07.BMState.dStar_self` |
| L3680 | `theorem` | `DPTheory.Papers.Paper07.BMState.dStar_comm` |
| L3692 | `theorem` | `DPTheory.Papers.Paper07.BMState.dStar_eq_zero` |
| L3710 | `theorem` | `DPTheory.Papers.Paper07.BMState.dStar_triangle` |
| L3755 | `theorem` | `DPTheory.Papers.Paper07.BMState.dStar_update_self` |
| L3766 | `theorem` | `DPTheory.Papers.Paper07.BMState.update_one_lipschitz` |
| L3826 | `theorem` | `DPTheory.Papers.Paper07.BMState.runFrom_append` |
| L3830 | `theorem` | `DPTheory.Papers.Paper07.BMState.runFrom_one_lipschitz` |
| L3838 | `theorem` | `DPTheory.Papers.Paper07.BMState.run_sensitivity_subst` |
| L3893 | `theorem` | `DPTheory.Papers.Paper07.BMState.run_sensitivity_addRemove` |
| L3910 | `theorem` | `DPTheory.Papers.Paper07.BMState.run_sensitivity_eventAdj` |
| L3917 | `theorem` | `DPTheory.Papers.Paper07.BMState.update_count_le` |
| L3928 | `theorem` | `DPTheory.Papers.Paper07.BMState.runFrom_count_le` |
| L3940 | `theorem` | `DPTheory.Papers.Paper07.BMState.run_count_le_length` |
| L3944 | `def` | `DPTheory.Papers.Paper07.BMState.potential` |
| L3948 | `theorem` | `DPTheory.Papers.Paper07.BMState.potential_update_ge` |
| L3973 | `theorem` | `DPTheory.Papers.Paper07.BMState.potential_runFrom_ge` |
| L3991 | `theorem` | `DPTheory.Papers.Paper07.BMState.run_majority_invariant` |
| L4009 | `theorem` | `DPTheory.Papers.Paper07.BMState.bm_space_bits` |
| L4021 | `theorem` | `DPTheory.Papers.Paper07.BMState.discLapPMF_oneSided_tail_le` |
| L4088 | `theorem` | `DPTheory.Papers.Paper07.BMState.discLapPMF_oneSided_neg_tail_le` |
| L4290 | `theorem` | `DPTheory.Papers.Paper07.BMState.bmApproxMech_utility` |
| L4489 | `theorem` | `DPTheory.Papers.Paper07.BMState.bmPureMech_utility` |
| L4596 | `def` | `DPTheory.Papers.Paper07.BMState.encodeFinite` |
| L4602 | `theorem` | `DPTheory.Papers.Paper07.BMState.decodeFinite_encodeFinite` |
| L4618 | `theorem` | `DPTheory.Papers.Paper07.BMState.decodeFinite_finiteUpdate` |
| L4635 | `theorem` | `DPTheory.Papers.Paper07.BMState.finiteUpdate_val_le` |
| L4648 | `theorem` | `DPTheory.Papers.Paper07.BMState.finiteRun_decode_eq` |
| L4685 | `theorem` | `DPTheory.Papers.Paper07.BMState.bmApproxStreamingAlg_spaceBits` |
| L4690 | `theorem` | `DPTheory.Papers.Paper07.BMState.bmPureStreamingAlg_spaceBits` |
| L4695 | `theorem` | `DPTheory.Papers.Paper07.BMState.bmApproxStreamingAlg_eval_eq` |
| L4721 | `theorem` | `DPTheory.Papers.Paper07.BMState.bmPureStreamingAlg_eval_eq` |
| L4811 | `def` | `DPTheory.Papers.Paper07.signR` |
| L4814 | `def` | `DPTheory.Papers.Paper07.bool01` |
| L4817 | `theorem` | `DPTheory.Papers.Paper07.signR_true` |
| L4818 | `theorem` | `DPTheory.Papers.Paper07.signR_false` |
| L4819 | `theorem` | `DPTheory.Papers.Paper07.signR_not` |
| L4820 | `theorem` | `DPTheory.Papers.Paper07.signR_sq` |
| L4821 | `theorem` | `DPTheory.Papers.Paper07.signR_mul_self` |
| L4822 | `theorem` | `DPTheory.Papers.Paper07.signR_eq_two_mul_bool01_sub_one` |
| L4825 | `def` | `DPTheory.Papers.Paper07.radDot` |
| L4851 | `theorem` | `DPTheory.Papers.Paper07.sum_signR_mul` |
| L4864 | `theorem` | `DPTheory.Papers.Paper07.rademacher_second_moment` |
| L4892 | `theorem` | `DPTheory.Papers.Paper07.sum_signR_four_eq_zero_of_unpaired` |
| L4938 | `theorem` | `DPTheory.Papers.Paper07.rademacher_fourth_moment_le` |
| L5110 | `theorem` | `DPTheory.Papers.Paper07.rademacher_paley_zygmund_card` |
| L5174 | `theorem` | `DPTheory.Papers.Paper07.lemma_paley_zygmund_matrix` |
| L5390 | `def` | `DPTheory.Papers.Paper07.activeItem` |
| L5399 | `def` | `DPTheory.Papers.Paper07.twinItem` |
| L5408 | `theorem` | `DPTheory.Papers.Paper07.activeItem_ne_twinItem` |
| L5421 | `theorem` | `DPTheory.Papers.Paper07.activeItem_injective` |
| L5435 | `theorem` | `DPTheory.Papers.Paper07.twinItem_injective` |
| L5449 | `def` | `DPTheory.Papers.Paper07.twinPrefixVec` |
| L5461 | `def` | `DPTheory.Papers.Paper07.twinPrefix` |
| L5466 | `theorem` | `DPTheory.Papers.Paper07.twinPrefix_length` |
| L5471 | `theorem` | `DPTheory.Papers.Paper07.twinPrefixVec_hammingDist_le` |
| L5523 | `def` | `DPTheory.Papers.Paper07.twinSuffix` |
| L5532 | `theorem` | `DPTheory.Papers.Paper07.twinSuffix_length_le` |
| L5575 | `theorem` | `DPTheory.Papers.Paper07.twinPrefix_count_active` |
| L5659 | `theorem` | `DPTheory.Papers.Paper07.twinPrefix_count_twin` |
| L5741 | `theorem` | `DPTheory.Papers.Paper07.twinSuffix_count_active` |
| L5808 | `theorem` | `DPTheory.Papers.Paper07.twinSuffix_count_twin` |
| L5821 | `theorem` | `DPTheory.Papers.Paper07.twinBlock_count_outside` |
| L5857 | `theorem` | `DPTheory.Papers.Paper07.twinBlock_Fp_identity` |
| L5963 | `theorem` | `DPTheory.Papers.Paper07.twinBlock_sym_diff` |
| L5994 | `theorem` | `DPTheory.Papers.Paper07.dp_avg_coord_accuracy_le` |
| L6092 | `theorem` | `DPTheory.Papers.Paper07.iidPMF_two_pow_moment` |
| L6192 | `theorem` | `DPTheory.Papers.Paper07.abs_vecMedian_sub_le` |
| L6289 | `theorem` | `DPTheory.Papers.Paper07.median_amp_tail_le` |
| L6386 | `theorem` | `DPTheory.Papers.Paper07.piPMF_map_eval` |
| L6416 | `theorem` | `DPTheory.Papers.Paper07.piPMF_exists_bad_le` |
| L6451 | `theorem` | `DPTheory.Papers.Paper07.log_two_and_sqrt_two_bounds` |
| L7389 | `theorem` | `DPTheory.Papers.Paper07.abs_rpow_sub_le_mvt` |
| L7609 | `theorem` | `DPTheory.Papers.Paper07.clipInt_eq_of_abs_le` |
| L7615 | `theorem` | `DPTheory.Papers.Paper07.clipInt_abs_le` |
| L7627 | `theorem` | `DPTheory.Papers.Paper07.clipInt_mem` |
| L7656 | `theorem` | `DPTheory.Papers.Paper07.twoPhase_ell_bounds` |
| L7692 | `theorem` | `DPTheory.Papers.Paper07.twoPhase_tau_bounds` |
| L7724 | `theorem` | `DPTheory.Papers.Paper07.twoPhase_K1_bounds` |
| L7779 | `theorem` | `DPTheory.Papers.Paper07.twoPhase_K2_bounds` |
| L7832 | `theorem` | `DPTheory.Papers.Paper07.union_toFinset_card_le_of_eventSubstAdj` |
| L7869 | `theorem` | `DPTheory.Papers.Paper07.twoPhase_privacy_collision_bound` |
| L7961 | `theorem` | `DPTheory.Papers.Paper07.twoPhase_utility_collision_bound` |
| L8060 | `def` | `DPTheory.Papers.Paper07.twoPhase_run2` |
| L8065 | `theorem` | `DPTheory.Papers.Paper07.twoPhase_run2_append` |
| L8071 | `theorem` | `DPTheory.Papers.Paper07.twoPhase_run2_no_match` |
| L8084 | `theorem` | `DPTheory.Papers.Paper07.twoPhase_path_independence` |
| L8136 | `theorem` | `DPTheory.Papers.Paper07.twoPhase_ideal_coupling_eq` |
| L8191 | `theorem` | `DPTheory.Papers.Paper07.iidPMF_apply` |
| L8219 | `theorem` | `DPTheory.Papers.Paper07.discLap_vec_shift_ratio` |
| L8288 | `theorem` | `DPTheory.Papers.Paper07.approxDP_of_coupling` |
| L8353 | `theorem` | `DPTheory.Papers.Paper07.twoPhase_E1_tail_bound` |
| L8474 | `theorem` | `DPTheory.Papers.Paper07.twoPhase_Egood_tail_bound` |
| L8575 | `theorem` | `DPTheory.Papers.Paper07.clipInt_ge_neg_of_ge_neg` |
| L8587 | `def` | `DPTheory.Papers.Paper07.twoPhase_bitSum` |
| L8592 | `theorem` | `DPTheory.Papers.Paper07.twoPhase_bitSum_nil` |
| L8595 | `theorem` | `DPTheory.Papers.Paper07.twoPhase_bitSum_cons` |
| L8601 | `theorem` | `DPTheory.Papers.Paper07.twoPhase_bitSum_append` |
| L8607 | `theorem` | `DPTheory.Papers.Paper07.eventSubstAdj_exists_split` |
| L8651 | `theorem` | `DPTheory.Papers.Paper07.twoPhase_bitSum_subst_l1` |
| L8675 | `def` | `DPTheory.Papers.Paper07.instDecidableEqTwoPhaseState` |
| L8675 | `def` | `DPTheory.Papers.Paper07.instDecidableEqTwoPhaseState.decEq` |
| L8995 | `theorem` | `DPTheory.Papers.Paper07.twoPhaseAlg_panPrivate` |
| L9790 | `theorem` | `DPTheory.Papers.Paper07.twoPhaseAlg_utility` |
| L10423 | `theorem` | `DPTheory.Papers.Paper07.affineGF2Hash_seed_bits` |
| L10447 | `theorem` | `DPTheory.Papers.Paper07.TwoPhaseFiniteState.toState_injective` |
| L10496 | `theorem` | `DPTheory.Papers.Paper07.twoPhaseAlg_reachable_in_finiteState` |
| L10592 | `theorem` | `DPTheory.Papers.Paper07.twoPhaseFiniteState_space_bits` |
| L10652 | `theorem` | `DPTheory.Papers.Paper07.twoPhase_sufficient_n` |
