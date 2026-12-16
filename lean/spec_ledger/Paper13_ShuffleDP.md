# Kernel SpecAudit Ledger: `Paper13_ShuffleDP.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/Paper13_ShuffleDP.lean` |
| Module | `DPTheory.Papers.Paper13_ShuffleDP` |
| SHA-256 | `a9e1057d3d27fbb95af68882aa44197abc133e37eb689c61f75a0a5512d12d35` |
| Line Count | 12,820 |
| Total Local Kernel Declarations | 873 |
| User-Visible Declarations | 257 (253 public, 4 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 0 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 35 / 35 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 9 |
| Negative-Control / Anti-Gaming Theorems | 4 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (62)

### `DPTheory.Paper13.pmfPi` (`def`, L153)

```lean
def DPTheory.Paper13.pmfPi :
{n : ℕ} → {α : Type u_1} → [Fintype α] → (Fin n → PMF α) → PMF (Fin n → α)
:=
fun {n} {α} [Fintype α] f => ⟨fun g => ∏ i, (f i) (g i), ⋯⟩
```

### `DPTheory.Paper13.pmfReal` (`def`, L172)

```lean
def DPTheory.Paper13.pmfReal :
{α : Type u_1} → PMF α → α → ℝ
:=
fun {α} p a => (p a).toReal
```

### `DPTheory.Paper13.pmfOfReal` (`def`, L208)

```lean
def DPTheory.Paper13.pmfOfReal :
{α : Type u_1} → [inst : Fintype α] → (p : α → ℝ) → (∀ (a : α), 0 ≤ p a) → ∑ a, p a = 1 → PMF α
:=
fun {α} [Fintype α] p hp hsum => ⟨fun a => ENNReal.ofReal (p a), ⋯⟩
```

### `DPTheory.Paper13.uniformFintypePMF` (`def`, L224)

```lean
def DPTheory.Paper13.uniformFintypePMF :
(α : Type u_1) → [Fintype α] → [Nonempty α] → PMF α
:=
fun α [Fintype α] [Nonempty α] => DPTheory.Paper13.pmfOfReal (fun x => 1 / ↑(Fintype.card α)) ⋯ ⋯
```

### `DPTheory.Paper13.jointPMF` (`def`, L262)

```lean
def DPTheory.Paper13.jointPMF :
{α : Type u_1} → {β : Type u_2} → PMF α → (α → PMF β) → PMF (α × β)
:=
fun {α} {β} pW K => pW.bind fun w => PMF.map (fun y => (w, y)) (K w)
```

### `DPTheory.Paper13.BoundedMultiset` (`abbrev`, L541)

```lean
abbrev DPTheory.Paper13.BoundedMultiset :
Type u_1 → ℕ → Type (max 0 u_1)
:=
fun M k => { s // s.card ≤ k }
```

### `DPTheory.Paper13.padToSym` (`def`, L544)

```lean
def DPTheory.Paper13.padToSym :
{M : Type u_1} → {k : ℕ} → DPTheory.Paper13.BoundedMultiset M k → Sym (Option M) k
:=
fun {M} {k} s => ⟨Multiset.map some ↑s + Multiset.replicate (k - (↑s).card) none, ⋯⟩
```

### `DPTheory.Paper13.shuffleHist` (`def`, L614)

```lean
def DPTheory.Paper13.shuffleHist :
{M : Type u_1} →
  {n k : ℕ} →
    (Fin n → DPTheory.Paper13.BoundedMultiset M k) → DPTheory.Paper13.BoundedMultiset M (n * k)
:=
fun {M} {n k} Y => ⟨∑ i, ↑(Y i), ⋯⟩
```

### `DPTheory.Paper13.paddedShuffleHist` (`def`, L623)

```lean
def DPTheory.Paper13.paddedShuffleHist :
{M : Type u_1} → {n k : ℕ} → (Fin n → Sym (Option M) k) → Sym (Option M) (n * k)
:=
fun {M} {n k} Y => ⟨∑ i, ↑(Y i), ⋯⟩
```

### `DPTheory.Paper13.ShuffleProtocol` (`structure`, L660)

```lean
structure DPTheory.Paper13.ShuffleProtocol : Type u_1 →
  (W : Type u_2) →
    (M : Type u_3) →
      [Fintype W] → [Fintype M] → [DecidableEq M] → ℕ → ℕ → Type (max (max u_1 u_2) u_3) where
  .publicCoin : {X : Type u_1} →
  {W : Type u_2} →
    {M : Type u_3} →
      [inst : Fintype W] →
        [inst_1 : Fintype M] →
          [inst_2 : DecidableEq M] → {n k : ℕ} → DPTheory.Paper13.ShuffleProtocol X W M n k → PMF W
  .randomizer : {X : Type u_1} →
  {W : Type u_2} →
    {M : Type u_3} →
      [inst : Fintype W] →
        [inst_1 : Fintype M] →
          [inst_2 : DecidableEq M] →
            {n k : ℕ} →
              DPTheory.Paper13.ShuffleProtocol X W M n k →
                Fin n → W → X → PMF (DPTheory.Paper13.BoundedMultiset M k)
```

### `DPTheory.Paper13.ShuffleProtocol.paddedRandomizer` (`def`, L670)

```lean
def DPTheory.Paper13.ShuffleProtocol.paddedRandomizer :
{X : Type u_1} →
  {W : Type u_2} →
    {M : Type u_3} →
      [inst : Fintype W] →
        [inst_1 : Fintype M] →
          [inst_2 : DecidableEq M] →
            {n k : ℕ} →
              DPTheory.Paper13.ShuffleProtocol X W M n k → Fin n → W → X → PMF (Sym (Option M) k)
:=
fun {X} {W} {M} [Fintype W] [Fintype M] [DecidableEq M] {n k} P i w x =>
  PMF.map DPTheory.Paper13.padToSym (P.randomizer i w x)
```

### `DPTheory.Paper13.ShuffleProtocol.rawJointPMF` (`def`, L675)

```lean
def DPTheory.Paper13.ShuffleProtocol.rawJointPMF :
{X : Type u_1} →
  {W : Type u_2} →
    {M : Type u_3} →
      [inst : Fintype W] →
        [inst_1 : Fintype M] →
          [inst_2 : DecidableEq M] →
            {n k : ℕ} →
              DPTheory.Paper13.ShuffleProtocol X W M n k →
                (Fin n → X) → PMF (W × (Fin n → DPTheory.Paper13.BoundedMultiset M k))
:=
fun {X} {W} {M} [Fintype W] [Fintype M] [DecidableEq M] {n k} P D =>
  DPTheory.Paper13.jointPMF P.publicCoin fun w =>
    DPTheory.Paper13.pmfPi fun i => P.randomizer i w (D i)
```

### `DPTheory.Paper13.ShuffleProtocol.paddedJointPMF` (`def`, L680)

```lean
def DPTheory.Paper13.ShuffleProtocol.paddedJointPMF :
{X : Type u_1} →
  {W : Type u_2} →
    {M : Type u_3} →
      [inst : Fintype W] →
        [inst_1 : Fintype M] →
          [inst_2 : DecidableEq M] →
            {n k : ℕ} →
              DPTheory.Paper13.ShuffleProtocol X W M n k →
                (Fin n → X) → PMF (W × (Fin n → Sym (Option M) k))
:=
fun {X} {W} {M} [Fintype W] [Fintype M] [DecidableEq M] {n k} P D =>
  DPTheory.Paper13.jointPMF P.publicCoin fun w =>
    DPTheory.Paper13.pmfPi fun i => P.paddedRandomizer i w (D i)
```

### `DPTheory.Paper13.ShuffleProtocol.shuffleViewPMF` (`def`, L685)

```lean
def DPTheory.Paper13.ShuffleProtocol.shuffleViewPMF :
{X : Type u_1} →
  {W : Type u_2} →
    {M : Type u_3} →
      [inst : Fintype W] →
        [inst_1 : Fintype M] →
          [inst_2 : DecidableEq M] →
            {n k : ℕ} →
              DPTheory.Paper13.ShuffleProtocol X W M n k →
                (Fin n → X) → PMF (W × DPTheory.Paper13.BoundedMultiset M (n * k))
:=
fun {X} {W} {M} [Fintype W] [Fintype M] [DecidableEq M] {n k} P D =>
  PMF.map (fun wy => (wy.1, DPTheory.Paper13.shuffleHist wy.2)) (P.rawJointPMF D)
```

### `DPTheory.Paper13.ShuffleProtocol.paddedShuffleViewPMF` (`def`, L690)

```lean
def DPTheory.Paper13.ShuffleProtocol.paddedShuffleViewPMF :
{X : Type u_1} →
  {W : Type u_2} →
    {M : Type u_3} →
      [inst : Fintype W] →
        [inst_1 : Fintype M] →
          [inst_2 : DecidableEq M] →
            {n k : ℕ} →
              DPTheory.Paper13.ShuffleProtocol X W M n k →
                (Fin n → X) → PMF (W × Sym (Option M) (n * k))
:=
fun {X} {W} {M} [Fintype W] [Fintype M] [DecidableEq M] {n k} P D =>
  PMF.map (fun wy => (wy.1, DPTheory.Paper13.paddedShuffleHist wy.2)) (P.paddedJointPMF D)
```

### `DPTheory.Paper13.ShuffleProtocol.IsShuffleDP` (`def`, L746)

```lean
def DPTheory.Paper13.ShuffleProtocol.IsShuffleDP :
{X : Type u_1} →
  {W : Type u_2} →
    {M : Type u_3} →
      [inst : Fintype W] →
        [inst_1 : Fintype M] →
          [inst_2 : DecidableEq M] →
            {n k : ℕ} → [DecidableEq X] → DPTheory.Paper13.ShuffleProtocol X W M n k → ℝ → ℝ → Prop
:=
fun {X} {W} {M} [Fintype W] [Fintype M] [DecidableEq M] {n k} [DecidableEq X] P ε δ =>
  DPTheory.ProbApproxDP (fun D => (P.shuffleViewPMF D).toMeasure) DPTheory.HammingAdj ε δ
```

### `DPTheory.Paper13.repTuple` (`def`, L976)

```lean
def DPTheory.Paper13.repTuple :
{α : Type u_1} → {m : ℕ} → Sym α m → Fin m → α
:=
fun {α} {m} H =>
  let l := (↑H).toList;
  have hl := ⋯;
  fun idx => l.get (Fin.cast ⋯ idx)
```

### `DPTheory.Paper13.subMultisetPMF` (`def`, L999)

```lean
def DPTheory.Paper13.subMultisetPMF :
{α : Type u_1} → [DecidableEq α] → {n k : ℕ} → 1 ≤ n → Sym α (n * k) → PMF (Sym α k)
:=
fun {α} [DecidableEq α] {n k} hn H =>
  PMF.map (fun I => ⟨Multiset.map (DPTheory.Paper13.repTuple H) (↑I).val, ⋯⟩)
    (DPTheory.Paper13.uniformFintypePMF { I // I.card = k })
```

### `DPTheory.Paper13.clippedSubDensity` (`def`, L1334)

```lean
def DPTheory.Paper13.clippedSubDensity :
{Y : Type u_1} → (Y → ℝ) → (Y → ℝ) → ℝ → Y → ℝ
:=
fun {Y} p q Γ y => min (p y) (Γ * q y)
```

### `DPTheory.Paper13.clippedExcess` (`def`, L1338)

```lean
def DPTheory.Paper13.clippedExcess :
{Y : Type u_1} → [Fintype Y] → (Y → ℝ) → (Y → ℝ) → ℝ → ℝ
:=
fun {Y} [Fintype Y] p q Γ => ∑ y, max (p y - Γ * q y) 0
```

### `DPTheory.Paper13.redistributedDensity` (`def`, L1342)

```lean
def DPTheory.Paper13.redistributedDensity :
{Y : Type u_1} → [Fintype Y] → (Y → ℝ) → (Y → ℝ) → ℝ → Y → ℝ
:=
fun {Y} [Fintype Y] p q Γ y =>
  DPTheory.Paper13.clippedSubDensity p q Γ y + DPTheory.Paper13.clippedExcess p q Γ * q y
```

### `DPTheory.Paper13.flipCoord` (`def`, L1782)

```lean
def DPTheory.Paper13.flipCoord :
{d : ℕ} → (Fin d → Bool) → Fin d → Fin d → Bool
:=
fun {d} θ j => Function.update θ j !θ j
```

### `DPTheory.Paper13.biasedBit` (`def`, L1794)

```lean
def DPTheory.Paper13.biasedBit :
ℝ → Bool → Bool → ℝ
:=
fun γ θj z => 1 / 2 + γ * DPTheory.signBool θj * DPTheory.signBool z
```

### `DPTheory.Paper13.biasedProd` (`def`, L1816)

```lean
def DPTheory.Paper13.biasedProd :
{d : ℕ} → ℝ → (Fin d → Bool) → (Fin d → Bool) → ℝ
:=
fun {d} γ θ z => ∏ j, DPTheory.Paper13.biasedBit γ (θ j) (z j)
```

### `DPTheory.Paper13.embedHypercube` (`def`, L2170)

```lean
def DPTheory.Paper13.embedHypercube :
(d : ℕ) → (Fin d → Bool) → Fin d → ℝ
:=
fun d z j => DPTheory.signBool (z j) / √↑d
```

### `DPTheory.Paper13.popMean` (`def`, L2185)

```lean
def DPTheory.Paper13.popMean :
(d : ℕ) → ℝ → (Fin d → Bool) → Fin d → ℝ
:=
fun d γ θ j => 2 * γ * DPTheory.signBool (θ j) / √↑d
```

### `DPTheory.Paper13.sqL2Dist` (`def`, L2198)

```lean
def DPTheory.Paper13.sqL2Dist :
(d : ℕ) → (Fin d → ℝ) → (Fin d → ℝ) → ℝ
:=
fun d u v => ∑ j, (u j - v j) ^ 2
```

### `DPTheory.Paper13.empMean` (`def`, L2202)

```lean
def DPTheory.Paper13.empMean :
(d n : ℕ) → (Fin n → Fin d → Bool) → Fin d → ℝ
:=
fun d n D j => 1 / ↑n * ∑ i, DPTheory.Paper13.embedHypercube d (D i) j
```

### `DPTheory.Paper13.estMSEAt` (`def`, L2206)

```lean
def DPTheory.Paper13.estMSEAt :
{W : Type u_1} →
  {M : Type u_2} →
    {ΩA : Type u_3} →
      [inst : Fintype W] →
        [inst_1 : Fintype M] →
          [inst_2 : DecidableEq M] →
            [Fintype ΩA] →
              {n k d : ℕ} →
                DPTheory.Paper13.ShuffleProtocol (Fin d → Bool) W M n k →
                  PMF ΩA →
                    (W → DPTheory.Paper13.BoundedMultiset M (n * k) → ΩA → Fin d → ℝ) →
                      (Fin n → Fin d → Bool) → (Fin d → ℝ) → ℝ
:=
fun {W} {M} {ΩA} [Fintype W] [Fintype M] [DecidableEq M] [Fintype ΩA] {n k d} P coinA est D v =>
  ∑ wh,
    DPTheory.Paper13.pmfReal (P.shuffleViewPMF D) wh *
      ∑ ω, DPTheory.Paper13.pmfReal coinA ω * DPTheory.Paper13.sqL2Dist d (est wh.1 wh.2 ω) v
```

### `DPTheory.Paper13.popMSE` (`def`, L2215)

```lean
def DPTheory.Paper13.popMSE :
{W : Type u_1} →
  {M : Type u_2} →
    {ΩA : Type u_3} →
      [inst : Fintype W] →
        [inst_1 : Fintype M] →
          [inst_2 : DecidableEq M] →
            [Fintype ΩA] →
              {n k d : ℕ} →
                DPTheory.Paper13.ShuffleProtocol (Fin d → Bool) W M n k →
                  PMF ΩA →
                    (W → DPTheory.Paper13.BoundedMultiset M (n * k) → ΩA → Fin d → ℝ) →
                      ℝ → (Fin d → Bool) → ℝ
:=
fun {W} {M} {ΩA} [Fintype W] [Fintype M] [DecidableEq M] [Fintype ΩA] {n k d} P coinA est γ θ =>
  ∑ D,
    (∏ i, DPTheory.Paper13.biasedProd γ θ (D i)) *
      DPTheory.Paper13.estMSEAt P coinA est D (DPTheory.Paper13.popMean d γ θ)
```

### `DPTheory.Paper13.empMSE` (`def`, L2223)

```lean
def DPTheory.Paper13.empMSE :
{W : Type u_1} →
  {M : Type u_2} →
    {ΩA : Type u_3} →
      [inst : Fintype W] →
        [inst_1 : Fintype M] →
          [inst_2 : DecidableEq M] →
            [Fintype ΩA] →
              {n k d : ℕ} →
                DPTheory.Paper13.ShuffleProtocol (Fin d → Bool) W M n k →
                  PMF ΩA →
                    (W → DPTheory.Paper13.BoundedMultiset M (n * k) → ΩA → Fin d → ℝ) →
                      (Fin n → Fin d → Bool) → ℝ
:=
fun {W} {M} {ΩA} [Fintype W] [Fintype M] [DecidableEq M] [Fintype ΩA] {n k d} P coinA est D =>
  DPTheory.Paper13.estMSEAt P coinA est D (DPTheory.Paper13.empMean d n D)
```

### `DPTheory.Paper13.paddedTranscriptLaw` (`def`, L2230)

```lean
def DPTheory.Paper13.paddedTranscriptLaw :
{W : Type u_1} →
  {M : Type u_2} →
    [inst : Fintype W] →
      [inst_1 : Fintype M] →
        [inst_2 : DecidableEq M] →
          {n k d : ℕ} →
            DPTheory.Paper13.ShuffleProtocol (Fin d → Bool) W M n k →
              ℝ → (Fin d → Bool) → W × (Fin n → Sym (Option M) k) → ℝ
:=
fun {W} {M} [Fintype W] [Fintype M] [DecidableEq M] {n k d} P γ θ wy =>
  DPTheory.Paper13.pmfReal P.publicCoin wy.1 *
    ∏ i,
      ∑ z,
        DPTheory.Paper13.biasedProd γ θ z *
          DPTheory.Paper13.pmfReal (P.paddedRandomizer i wy.1 z) (wy.2 i)
```

### `DPTheory.Paper13.selBit` (`def`, L4722)

```lean
def DPTheory.Paper13.selBit :
ℝ → {D : ℕ} → Fin D → Fin D → Bool → ℝ
:=
fun α {D} j r b => if r = j then 1 / 2 + α * DPTheory.signBool b else 1 / 2
```

### `DPTheory.Paper13.selProd` (`def`, L4727)

```lean
def DPTheory.Paper13.selProd :
(D : ℕ) → ℝ → Fin D → (Fin D → Bool) → ℝ
:=
fun D α j z => ∏ r, DPTheory.Paper13.selBit α j r (z r)
```

### `DPTheory.Paper13.empAttrMean` (`def`, L5385)

```lean
def DPTheory.Paper13.empAttrMean :
{n D : ℕ} → (Fin n → Fin D → Bool) → Fin D → ℝ
:=
fun {n D} Dset j => 1 / ↑n * ∑ i, if Dset i j = true then 1 else 0
```

### `DPTheory.Paper13.parityBit` (`def`, L5851)

```lean
def DPTheory.Paper13.parityBit :
{d : ℕ} → (Fin d → Bool) → (Fin d → Bool) → Bool
:=
fun {d} a s => decide ({j | (a j && s j) = true}.card % 2 = 1)
```

### `DPTheory.Paper13.paritySampleDist` (`def`, L6016)

```lean
def DPTheory.Paper13.paritySampleDist :
(d : ℕ) → (Fin d → Bool) → (Fin d → Bool) × Bool → ℝ
:=
fun d s x => if x.2 = DPTheory.Paper13.parityBit x.1 s then 1 / 2 ^ d else 0
```

### `DPTheory.Paper13.parityNullDist` (`def`, L6021)

```lean
def DPTheory.Paper13.parityNullDist :
(d : ℕ) → (Fin d → Bool) × Bool → ℝ
:=
fun d _x => 1 / 2 ^ (d + 1)
```

### `DPTheory.Paper13.barycenterEst` (`def`, L6528)

```lean
def DPTheory.Paper13.barycenterEst :
{W : Type u_1} →
  {M : Type u_2} →
    {n k d : ℕ} →
      (W → DPTheory.Paper13.BoundedMultiset M (n * k) → MeasureTheory.Measure (Fin d → ℝ)) →
        W → DPTheory.Paper13.BoundedMultiset M (n * k) → Fin d → ℝ
:=
fun {W} {M} {n k d} A w h j => ∫ (u : Fin d → ℝ), u j ∂A w h
```

### `DPTheory.Paper13.estMSEAtENN` (`def`, L6535)

```lean
def DPTheory.Paper13.estMSEAtENN :
{W : Type u_1} →
  {M : Type u_2} →
    [inst : Fintype W] →
      [inst_1 : Fintype M] →
        [inst_2 : DecidableEq M] →
          {n k d : ℕ} →
            DPTheory.Paper13.ShuffleProtocol (Fin d → Bool) W M n k →
              (W → DPTheory.Paper13.BoundedMultiset M (n * k) → MeasureTheory.Measure (Fin d → ℝ)) →
                (Fin n → Fin d → Bool) → (Fin d → ℝ) → ENNReal
:=
fun {W} {M} [Fintype W] [Fintype M] [DecidableEq M] {n k d} P A D v =>
  ∑ wh,
    (P.shuffleViewPMF D) wh *
      ∫⁻ (u : Fin d → ℝ), ENNReal.ofReal (DPTheory.Paper13.sqL2Dist d u v) ∂A wh.1 wh.2
```

### `DPTheory.Paper13.popMSEENN` (`def`, L6545)

```lean
def DPTheory.Paper13.popMSEENN :
{W : Type u_1} →
  {M : Type u_2} →
    [inst : Fintype W] →
      [inst_1 : Fintype M] →
        [inst_2 : DecidableEq M] →
          {n k d : ℕ} →
            DPTheory.Paper13.ShuffleProtocol (Fin d → Bool) W M n k →
              (W → DPTheory.Paper13.BoundedMultiset M (n * k) → MeasureTheory.Measure (Fin d → ℝ)) →
                ℝ → (Fin d → Bool) → ENNReal
:=
fun {W} {M} [Fintype W] [Fintype M] [DecidableEq M] {n k d} P A γ θ =>
  ∑ D,
    ENNReal.ofReal (∏ i, DPTheory.Paper13.biasedProd γ θ (D i)) *
      DPTheory.Paper13.estMSEAtENN P A D (DPTheory.Paper13.popMean d γ θ)
```

### `DPTheory.Paper13.empMSEENN` (`def`, L6554)

```lean
def DPTheory.Paper13.empMSEENN :
{W : Type u_1} →
  {M : Type u_2} →
    [inst : Fintype W] →
      [inst_1 : Fintype M] →
        [inst_2 : DecidableEq M] →
          {n k d : ℕ} →
            DPTheory.Paper13.ShuffleProtocol (Fin d → Bool) W M n k →
              (W → DPTheory.Paper13.BoundedMultiset M (n * k) → MeasureTheory.Measure (Fin d → ℝ)) →
                (Fin n → Fin d → Bool) → ENNReal
:=
fun {W} {M} [Fintype W] [Fintype M] [DecidableEq M] {n k d} P A D =>
  DPTheory.Paper13.estMSEAtENN P A D (DPTheory.Paper13.empMean d n D)
```

### `DPTheory.Paper13.pmfPiFintype` (`def`, L6911)

```lean
def DPTheory.Paper13.pmfPiFintype :
{ι : Type u_1} →
  {β : Type u_2} → [Fintype ι] → [DecidableEq ι] → [Fintype β] → (ι → PMF β) → PMF (ι → β)
:=
fun {ι} {β} [Fintype ι] [DecidableEq ι] [Fintype β] K => ⟨fun f => ∏ v, (K v) (f v), ⋯⟩
```

### `DPTheory.Paper13.pushforwardPMF` (`def`, L6975)

```lean
def DPTheory.Paper13.pushforwardPMF :
{ΩA : Type u_1} →
  {β : Type u_2} →
    [inst : MeasurableSpace ΩA] →
      [Fintype β] →
        [inst_2 : MeasurableSpace β] →
          [DiscreteMeasurableSpace β] →
            (μA : MeasureTheory.Measure ΩA) →
              [MeasureTheory.IsProbabilityMeasure μA] → (f : ΩA → β) → Measurable f → PMF β
:=
fun {ΩA} {β} [MeasurableSpace ΩA] [Fintype β] [MeasurableSpace β] [DiscreteMeasurableSpace β] μA
    [MeasureTheory.IsProbabilityMeasure μA] f hf =>
  ⟨fun b => μA (f ⁻¹' {b}), ⋯⟩
```

### `DPTheory.Paper13.ikosShares` (`def`, L7173)

```lean
def DPTheory.Paper13.ikosShares :
(k : ℕ) → 1 ≤ k → (p : ℕ) → ZMod p → (Fin (k - 1) → ZMod p) → Fin k → ZMod p
:=
fun k _hk p y r j => if h : ↑j < k - 1 then r ⟨↑j, h⟩ else y - ∑ t, r t
```

### `DPTheory.Paper13.ikosShareTuplePMF` (`def`, L7241)

```lean
def DPTheory.Paper13.ikosShareTuplePMF :
(k : ℕ) → 1 ≤ k → (p : ℕ) → [NeZero p] → ZMod p → PMF (Fin k → ZMod p)
:=
fun k hk p [NeZero p] y =>
  PMF.map (DPTheory.Paper13.ikosShares k hk p y)
    (DPTheory.Paper13.uniformFintypePMF (Fin (k - 1) → ZMod p))
```

### `DPTheory.Paper13.tupleToBoundedMultiset` (`def`, L7274)

```lean
def DPTheory.Paper13.tupleToBoundedMultiset :
{M : Type u_1} → {k : ℕ} → (Fin k → M) → DPTheory.Paper13.BoundedMultiset M k
:=
fun {M} {k} z => ⟨↑(List.ofFn z), ⋯⟩
```

### `DPTheory.Paper13.ikosUserRand` (`def`, L7278)

```lean
def DPTheory.Paper13.ikosUserRand :
(k : ℕ) → 1 ≤ k → (p : ℕ) → [NeZero p] → Bool → PMF (DPTheory.Paper13.BoundedMultiset (ZMod p) k)
:=
fun k hk p [NeZero p] x =>
  (DPTheory.Paper13.uniformFintypePMF Bool).bind fun d =>
    PMF.map DPTheory.Paper13.tupleToBoundedMultiset
      (DPTheory.Paper13.ikosShareTuplePMF k hk p
        ((if x = true then 1 else 0) + if d = true then 1 else 0))
```

### `DPTheory.Paper13.ikosProtocol` (`def`, L7286)

```lean
def DPTheory.Paper13.ikosProtocol :
(n k p : ℕ) → 1 ≤ k → [inst : NeZero p] → DPTheory.Paper13.ShuffleProtocol Bool Unit (ZMod p) n k
:=
fun n k p hk [NeZero p] =>
  { publicCoin := PMF.pure (),
    randomizer := fun x x_1 x_2 => DPTheory.Paper13.ikosUserRand k hk p x_2 }
```

### `DPTheory.Paper13.boolCountFin` (`def`, L7904)

```lean
def DPTheory.Paper13.boolCountFin :
{n : ℕ} → (Fin n → Bool) → Fin (n + 1)
:=
fun {n} d => ⟨{i | d i = true}.card, ⋯⟩
```

### `DPTheory.Paper13.binHalfPMF` (`def`, L7912)

```lean
def DPTheory.Paper13.binHalfPMF :
(n : ℕ) → PMF (Fin (n + 1))
:=
fun n => PMF.map DPTheory.Paper13.boolCountFin (DPTheory.Paper13.uniformFintypePMF (Fin n → Bool))
```

### `DPTheory.Paper13.asymTwoMsgProtocol` (`def`, L8326)

```lean
def DPTheory.Paper13.asymTwoMsgProtocol :
(m : ℕ) → DPTheory.Paper13.ShuffleProtocol Bool Unit Bool (2 * m) 2
:=
fun m =>
  { publicCoin := PMF.pure (),
    randomizer := fun i x x_1 =>
      if ↑i < m then PMF.pure ⟨{x_1}, ⋯⟩
      else PMF.map (fun d => ⟨{x_1, d}, ⋯⟩) (DPTheory.Paper13.uniformFintypePMF Bool) }
```

### `DPTheory.Paper13.permuteShares` (`def`, L9047)

```lean
def DPTheory.Paper13.permuteShares :
{n k : ℕ} → {α : Type u_1} → Equiv.Perm (Fin (n * k)) → (Fin n → Fin k → α) → Fin (n * k) → α
:=
fun {n k} {α} σ z idx =>
  z (finProdFinEquiv.symm ((Equiv.symm σ) idx)).1 (finProdFinEquiv.symm ((Equiv.symm σ) idx)).2
```

### `DPTheory.Paper13.ikosPermutedTuplePMF` (`def`, L9052)

```lean
def DPTheory.Paper13.ikosPermutedTuplePMF :
(n k p : ℕ) → 1 ≤ k → [NeZero p] → (Fin n → ZMod p) → PMF (Fin (n * k) → ZMod p)
:=
fun n k p hk [NeZero p] y =>
  PMF.map (fun σz => DPTheory.Paper13.permuteShares σz.1 σz.2)
    (DPTheory.Paper13.jointPMF (DPTheory.Paper13.uniformFintypePMF (Equiv.Perm (Fin (n * k))))
      fun x => DPTheory.Paper13.pmfPi fun i => DPTheory.Paper13.ikosShareTuplePMF k hk p (y i))
```

### `DPTheory.Paper13.isBlockConst` (`def`, L9059)

```lean
def DPTheory.Paper13.isBlockConst :
{n k p : ℕ} → Equiv.Perm (Fin (n * k)) → (Fin (n * k) → ZMod p) → Prop
:=
fun {n k p} σ a =>
  ∀ (i : Fin n) (j₁ j₂ : Fin k), a (σ (finProdFinEquiv (i, j₁))) = a (σ (finProdFinEquiv (i, j₂)))
```

### `DPTheory.Paper13.constShuffleProtocol` (`def`, L11339)

```lean
def DPTheory.Paper13.constShuffleProtocol :
(X : Type u_1) → (n k : ℕ) → DPTheory.Paper13.ShuffleProtocol X Unit Unit n k
:=
fun X n k => { publicCoin := PMF.pure (), randomizer := fun x x_1 x_2 => PMF.pure ⟨0, ⋯⟩ }
```

### `DPTheory.Paper13.rrOneMsgShuffleProtocol` (`def`, L11389)

```lean
def DPTheory.Paper13.rrOneMsgShuffleProtocol :
(n : ℕ) → ℝ → DPTheory.Paper13.ShuffleProtocol Bool Unit Bool n 1
:=
fun n ε =>
  { publicCoin := PMF.pure (),
    randomizer := fun x x_1 x_2 => PMF.map (fun b => ⟨{b}, ⋯⟩) (DPTheory.rrBoolPMF ε x_2) }
```

### `DPTheory.Paper13.noiselessIdShuffleProtocol` (`def`, L11518)

```lean
def DPTheory.Paper13.noiselessIdShuffleProtocol :
(n : ℕ) → DPTheory.Paper13.ShuffleProtocol Bool Unit Bool n 1
:=
fun n => { publicCoin := PMF.pure (), randomizer := fun x x_1 x_2 => PMF.pure ⟨{x_2}, ⋯⟩ }
```

### `DPTheory.Paper13.noiselessVecShuffleProtocol` (`def`, L11620)

```lean
def DPTheory.Paper13.noiselessVecShuffleProtocol :
(d n : ℕ) → DPTheory.Paper13.ShuffleProtocol (Fin d → Bool) Unit (Fin d → Bool) n 1
:=
fun d n => { publicCoin := PMF.pure (), randomizer := fun x x_1 x_2 => PMF.pure ⟨{x_2}, ⋯⟩ }
```

### `DPTheory.Paper13.exactEmpMeanDecoder` (`def`, L11626)

```lean
def DPTheory.Paper13.exactEmpMeanDecoder :
(d n : ℕ) → Unit → DPTheory.Paper13.BoundedMultiset (Fin d → Bool) (n * 1) → Unit → Fin d → ℝ
:=
fun d n x h x_1 j => 1 / ↑n * (Multiset.map (fun z => DPTheory.Paper13.embedHypercube d z j) ↑h).sum
```

### `DPTheory.Paper13.qaryRRPMF` (`def`, L11755)

```lean
def DPTheory.Paper13.qaryRRPMF :
(X : Type u_1) → [Fintype X] → [DecidableEq X] → [Nonempty X] → ℝ → X → PMF X
:=
fun X [Fintype X] [DecidableEq X] [Nonempty X] ε x =>
  let denom := Real.exp ε + (↑(Fintype.card X) - 1);
  DPTheory.Paper13.pmfOfReal (fun y => if y = x then Real.exp ε / denom else 1 / denom) ⋯ ⋯
```

### `DPTheory.Paper13.qaryRRShuffleProtocol` (`def`, L11780)

```lean
def DPTheory.Paper13.qaryRRShuffleProtocol :
(X : Type u_1) →
  [inst : Fintype X] →
    [inst_1 : DecidableEq X] →
      [Nonempty X] → (n : ℕ) → ℝ → DPTheory.Paper13.ShuffleProtocol X Unit X n 1
:=
fun X [Fintype X] [DecidableEq X] [Nonempty X] n ε =>
  { publicCoin := PMF.pure (),
    randomizer := fun x x_1 x_2 =>
      PMF.map (fun y => ⟨{y}, ⋯⟩) (DPTheory.Paper13.qaryRRPMF X ε x_2) }
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (24)

### `DPTheory.Paper13.lemma4_chi2_contraction` (`theorem`, L2068)

```lean
theorem DPTheory.Paper13.lemma4_chi2_contraction :
∀ {d : ℕ} {Y : Type u_1} [inst : Fintype Y] {Γ γ : ℝ},
  1 ≤ Γ →
    0 < γ →
      γ < 1 / 2 →
        ∀ (q : Y → ℝ),
          (∀ (y : Y), 0 ≤ q y) →
            ∑ y, q y = 1 →
              ∀ (μ : (Fin d → Bool) → Y → ℝ),
                (∀ (z : Fin d → Bool) (y : Y), 0 ≤ μ z y) →
                  (∀ (z : Fin d → Bool), ∑ y, μ z y = 1) →
                    (∀ (z : Fin d → Bool) (y : Y), μ z y ≤ (Γ + 1) * q y) →
                      ∀ (θ : Fin d → Bool),
                        have M := fun θ' y => ∑ z, DPTheory.Paper13.biasedProd γ θ' z * μ z y;
                        ∑ j, DPTheory.chiSqFin (M (DPTheory.Paper13.flipCoord θ j)) (M θ) ≤
                          32 * γ ^ 2 / (1 - 4 * γ ^ 2) ^ 2 * Real.log (Γ + 1)
```

### `DPTheory.Paper13.thm_1_biased_vector_mean_mse` (`theorem`, L2612)

```lean
theorem DPTheory.Paper13.thm_1_biased_vector_mean_mse :
∀ {W : Type u_1} {M : Type u_2} {ΩA : Type u_3} [inst : Fintype W] [inst_1 : Fintype M]
  [inst_2 : DecidableEq M] [inst_3 : Fintype ΩA] {n k d : ℕ},
  2 ≤ n →
    1 ≤ d →
      1 ≤ k →
        ∀ (P : DPTheory.Paper13.ShuffleProtocol (Fin d → Bool) W M n k) (coinA : PMF ΩA)
          (est : W → DPTheory.Paper13.BoundedMultiset M (n * k) → ΩA → Fin d → ℝ) {ε δ : ℝ},
          P.IsShuffleDP ε δ →
            δ ≤ 1 / (8 * ↑n) →
              have L := ε + ↑k * Real.log (Real.exp 1 * ↑n);
              ∃ γ,
                0 < γ ∧
                  γ < 1 / 2 ∧
                    ∃ θ,
                      min (1 / 32) (↑d / (512 * ↑n * L)) ≤ DPTheory.Paper13.popMSE P coinA est γ θ
```

### `DPTheory.Paper13.thm_A1_sharpened_pop_mse_logGamma` (`theorem`, L3552)

```lean
theorem DPTheory.Paper13.thm_A1_sharpened_pop_mse_logGamma :
∀ {W : Type u_1} {M : Type u_2} {ΩA : Type u_3} [inst : Fintype W] [inst_1 : Fintype M]
  [inst_2 : DecidableEq M] [inst_3 : Fintype ΩA] {n k d : ℕ},
  2 ≤ n →
    1 ≤ d →
      1 ≤ k →
        ∀ (P : DPTheory.Paper13.ShuffleProtocol (Fin d → Bool) W M n k) (coinA : PMF ΩA)
          (est : W → DPTheory.Paper13.BoundedMultiset M (n * k) → ΩA → Fin d → ℝ) {ε δ : ℝ},
          P.IsShuffleDP ε δ →
            δ ≤ 1 / (8 * ↑n) →
              have L := Real.log (Real.exp ε * ↑((n * k).choose k) + 1);
              ∃ γ,
                0 < γ ∧
                  γ < 1 / 2 ∧
                    ∃ θ,
                      min (1 / 40) (↑d / (100 * ↑n * L)) ≤ DPTheory.Paper13.popMSE P coinA est γ θ
```

### `DPTheory.Paper13.thm_A1_sharpened_pop_mse` (`theorem`, L3566)

```lean
theorem DPTheory.Paper13.thm_A1_sharpened_pop_mse :
∀ {W : Type u_1} {M : Type u_2} {ΩA : Type u_3} [inst : Fintype W] [inst_1 : Fintype M]
  [inst_2 : DecidableEq M] [inst_3 : Fintype ΩA] {n k d : ℕ},
  2 ≤ n →
    1 ≤ d →
      1 ≤ k →
        ∀ (P : DPTheory.Paper13.ShuffleProtocol (Fin d → Bool) W M n k) (coinA : PMF ΩA)
          (est : W → DPTheory.Paper13.BoundedMultiset M (n * k) → ΩA → Fin d → ℝ) {ε δ : ℝ},
          P.IsShuffleDP ε δ →
            δ ≤ 1 / (8 * ↑n) →
              have L := ε + ↑k * Real.log (Real.exp 1 * ↑n);
              ∃ γ,
                0 < γ ∧
                  γ < 1 / 2 ∧
                    ∃ θ,
                      min (1 / 40) (↑d / (100 * ↑n * L)) ≤ DPTheory.Paper13.popMSE P coinA est γ θ
```

### `DPTheory.Paper13.thm_A1_sharpened_emp_mse_logGamma` (`theorem`, L3948)

```lean
theorem DPTheory.Paper13.thm_A1_sharpened_emp_mse_logGamma :
∀ {W : Type u_1} {M : Type u_2} {ΩA : Type u_3} [inst : Fintype W] [inst_1 : Fintype M]
  [inst_2 : DecidableEq M] [inst_3 : Fintype ΩA] {n k d : ℕ},
  2 ≤ n →
    1 ≤ d →
      1 ≤ k →
        ∀ (P : DPTheory.Paper13.ShuffleProtocol (Fin d → Bool) W M n k) (coinA : PMF ΩA)
          (est : W → DPTheory.Paper13.BoundedMultiset M (n * k) → ΩA → Fin d → ℝ) {ε δ : ℝ},
          P.IsShuffleDP ε δ →
            δ ≤ 1 / (8 * ↑n) →
              have L := Real.log (Real.exp ε * ↑((n * k).choose k) + 1);
              have Pval := min (1 / 40) (↑d / (100 * ↑n * L));
              (∃ D, √Pval - 1 / √↑n ≤ √(DPTheory.Paper13.empMSE P coinA est D)) ∧
                (160 ≤ n →
                  400 * L ≤ ↑d →
                    ∃ D,
                      min (1 / 160) (↑d / (400 * ↑n * L)) ≤ DPTheory.Paper13.empMSE P coinA est D)
```

### `DPTheory.Paper13.thm_A1_sharpened_emp_mse` (`theorem`, L3965)

```lean
theorem DPTheory.Paper13.thm_A1_sharpened_emp_mse :
∀ {W : Type u_1} {M : Type u_2} {ΩA : Type u_3} [inst : Fintype W] [inst_1 : Fintype M]
  [inst_2 : DecidableEq M] [inst_3 : Fintype ΩA] {n k d : ℕ},
  2 ≤ n →
    1 ≤ d →
      1 ≤ k →
        ∀ (P : DPTheory.Paper13.ShuffleProtocol (Fin d → Bool) W M n k) (coinA : PMF ΩA)
          (est : W → DPTheory.Paper13.BoundedMultiset M (n * k) → ΩA → Fin d → ℝ) {ε δ : ℝ},
          P.IsShuffleDP ε δ →
            δ ≤ 1 / (8 * ↑n) →
              have L := ε + ↑k * Real.log (Real.exp 1 * ↑n);
              have Pval := min (1 / 40) (↑d / (100 * ↑n * L));
              (∃ D, √Pval - 1 / √↑n ≤ √(DPTheory.Paper13.empMSE P coinA est D)) ∧
                (160 ≤ n →
                  400 * L ≤ ↑d →
                    ∃ D,
                      min (1 / 160) (↑d / (400 * ↑n * L)) ≤ DPTheory.Paper13.empMSE P coinA est D)
```

### `DPTheory.Paper13.cor_1_optimal_message_bound_pop` (`theorem`, L3992)

```lean
theorem DPTheory.Paper13.cor_1_optimal_message_bound_pop :
∀ {W : Type u_1} {M : Type u_2} {ΩA : Type u_3} [inst : Fintype W] [inst_1 : Fintype M]
  [inst_2 : DecidableEq M] [inst_3 : Fintype ΩA] {n k d : ℕ},
  2 ≤ n →
    1 ≤ d →
      1 ≤ k →
        ∀ (P : DPTheory.Paper13.ShuffleProtocol (Fin d → Bool) W M n k) (coinA : PMF ΩA)
          (est : W → DPTheory.Paper13.BoundedMultiset M (n * k) → ΩA → Fin d → ℝ) {ε δ C : ℝ},
          0 < ε →
            ε ≤ 1 →
              0 < δ →
                δ ≤ 1 / (8 * ↑n) →
                  1 ≤ C →
                    P.IsShuffleDP ε δ →
                      200 * C ≤ ↑n →
                        ↑d ≤ 1 / (200 * C) * (↑n ^ 2 * ε ^ 2 / Real.log (1 / δ)) →
                          (∀ (γ : ℝ),
                              0 < γ →
                                γ < 1 / 2 →
                                  ∀ (θ : Fin d → Bool),
                                    DPTheory.Paper13.popMSE P coinA est γ θ ≤
                                      C * (1 / ↑n + ↑d * Real.log (1 / δ) / (↑n ^ 2 * ε ^ 2))) →
                            1 / (2048 * C) *
                                (min (↑n * ε ^ 2 / Real.log (1 / δ)) ↑d /
                                  Real.log (Real.exp 1 * ↑n)) ≤
                              ↑k
```

### `DPTheory.Paper13.cor_2_d_eq_n_separation` (`theorem`, L4384)

```lean
theorem DPTheory.Paper13.cor_2_d_eq_n_separation :
∀ {W : Type u_1} {M : Type u_2} {ΩA : Type u_3} [inst : Fintype W] [inst_1 : Fintype M]
  [inst_2 : DecidableEq M] [inst_3 : Fintype ΩA] {n k : ℕ},
  2 ≤ n →
    1 ≤ k →
      ∀ (P : DPTheory.Paper13.ShuffleProtocol (Fin n → Bool) W M n k) (coinA : PMF ΩA)
        (est : W → DPTheory.Paper13.BoundedMultiset M (n * k) → ΩA → Fin n → ℝ) {ε δ : ℝ},
        P.IsShuffleDP ε δ →
          δ ≤ 1 / (8 * ↑n) →
            have L := ε + ↑k * Real.log (Real.exp 1 * ↑n);
            (∃ γ,
                0 < γ ∧
                  γ < 1 / 2 ∧
                    ∃ θ, min (1 / 40) (1 / (100 * L)) ≤ DPTheory.Paper13.popMSE P coinA est γ θ) ∧
              (160 ≤ n →
                400 * L ≤ ↑n →
                  ∃ D, min (1 / 160) (1 / (400 * L)) ≤ DPTheory.Paper13.empMSE P coinA est D)
```

### `DPTheory.Paper13.cor_3_polylog_bit_separation` (`theorem`, L4414)

```lean
theorem DPTheory.Paper13.cor_3_polylog_bit_separation :
∀ {W : Type u_1} {M : Type u_2} {ΩA : Type u_3} [inst : Fintype W] [inst_1 : Fintype M]
  [inst_2 : DecidableEq M] [inst_3 : Fintype ΩA] {n k d : ℕ},
  160 ≤ n →
    1 ≤ k →
      ∀ {ε δ : ℝ},
        δ ≤ 1 / (8 * ↑n) →
          d = ⌈400 * (ε + ↑k * Real.log (Real.exp 1 * ↑n))⌉₊ →
            ∀ (P : DPTheory.Paper13.ShuffleProtocol (Fin d → Bool) W M n k) (coinA : PMF ΩA)
              (est : W → DPTheory.Paper13.BoundedMultiset M (n * k) → ΩA → Fin d → ℝ),
              P.IsShuffleDP ε δ → ∃ D, 1 / ↑n ≤ DPTheory.Paper13.empMSE P coinA est D
```

### `DPTheory.Paper13.thm_2_attribute_selection_dist` (`theorem`, L5326)

```lean
theorem DPTheory.Paper13.thm_2_attribute_selection_dist :
∀ {W : Type u_1} {M : Type u_2} {ΩA : Type u_3} [inst : Fintype W] [inst_1 : Fintype M]
  [inst_2 : DecidableEq M] [inst_3 : Fintype ΩA] {n k D : ℕ},
  2 ≤ n →
    16 ≤ D →
      1 ≤ k →
        ∀ (P : DPTheory.Paper13.ShuffleProtocol (Fin D → Bool) W M n k) (coinA : PMF ΩA)
          (sel : W → DPTheory.Paper13.BoundedMultiset M (n * k) → ΩA → Fin D) {ε δ α : ℝ},
          P.IsShuffleDP ε δ →
            δ ≤ 1 / (16 * ↑n) →
              0 < α →
                α ≤ 1 / 2 →
                  (∀ (jStar : Fin D),
                      2 / 3 ≤
                        ∑ Dset,
                          (∏ i, DPTheory.Paper13.selProd D α jStar (Dset i)) *
                            ∑ wh,
                              DPTheory.Paper13.pmfReal (P.shuffleViewPMF Dset) wh *
                                ∑ ω,
                                  if sel wh.1 wh.2 ω = jStar then DPTheory.Paper13.pmfReal coinA ω
                                  else 0) →
                    have L := ε + ↑k * Real.log (Real.exp 1 * ↑n);
                    25 / 1024 * ↑D ≤ ↑n * α ^ 2 * L ∧ ↑D / 41 < ↑n * α ^ 2 * L
```

### `DPTheory.Paper13.thm_2_attribute_selection_emp` (`theorem`, L5389)

```lean
theorem DPTheory.Paper13.thm_2_attribute_selection_emp :
∀ {W : Type u_1} {M : Type u_2} {ΩA : Type u_3} [inst : Fintype W] [inst_1 : Fintype M]
  [inst_2 : DecidableEq M] [inst_3 : Fintype ΩA] {n k D : ℕ},
  2 ≤ n →
    16 ≤ D →
      1 ≤ k →
        ∀ (P : DPTheory.Paper13.ShuffleProtocol (Fin D → Bool) W M n k) (coinA : PMF ΩA)
          (sel : W → DPTheory.Paper13.BoundedMultiset M (n * k) → ΩA → Fin D) {ε δ α : ℝ},
          P.IsShuffleDP ε δ →
            δ ≤ 1 / (16 * ↑n) →
              0 < α →
                α ≤ 1 / 2 →
                  √(8 * Real.log (6 * ↑D) / ↑n) ≤ α →
                    (∀ (Dset : Fin n → Fin D → Bool),
                        2 / 3 ≤
                          ∑ wh,
                            DPTheory.Paper13.pmfReal (P.shuffleViewPMF Dset) wh *
                              ∑ ω,
                                if
                                    ∀ (j : Fin D),
                                      DPTheory.Paper13.empAttrMean Dset j -
                                          DPTheory.Paper13.empAttrMean Dset (sel wh.1 wh.2 ω) ≤
                                        α / 2 then
                                  DPTheory.Paper13.pmfReal coinA ω
                                else 0) →
                      have L := ε + ↑k * Real.log (Real.exp 1 * ↑n);
                      25 / 1024 * ↑D ≤ ↑n * α ^ 2 * L ∧ ↑D / 41 < ↑n * α ^ 2 * L
```

### `DPTheory.Paper13.cor_4_selection_separation` (`theorem`, L5744)

```lean
theorem DPTheory.Paper13.cor_4_selection_separation :
∀ {W : Type u_1} {M : Type u_2} {ΩA : Type u_3} [inst : Fintype W] [inst_1 : Fintype M]
  [inst_2 : DecidableEq M] [inst_3 : Fintype ΩA] {n k D : ℕ},
  2 ≤ n →
    16 ≤ D →
      1 ≤ k →
        ∀ (P : DPTheory.Paper13.ShuffleProtocol (Fin D → Bool) W M n k) (coinA : PMF ΩA)
          (sel : W → DPTheory.Paper13.BoundedMultiset M (n * k) → ΩA → Fin D) {ε δ : ℝ},
          P.IsShuffleDP ε δ →
            δ ≤ 1 / (16 * ↑n) →
              (∀ (jStar : Fin D),
                  2 / 3 ≤
                    ∑ Dset,
                      (∏ i, DPTheory.Paper13.selProd D (1 / 4) jStar (Dset i)) *
                        ∑ wh,
                          DPTheory.Paper13.pmfReal (P.shuffleViewPMF Dset) wh *
                            ∑ ω,
                              if sel wh.1 wh.2 ω = jStar then DPTheory.Paper13.pmfReal coinA ω
                              else 0) →
                25 / 64 * ↑D ≤ ↑n * (ε + ↑k * Real.log (Real.exp 1 * ↑n))
```

### `DPTheory.Paper13.thm_3_parity_learning` (`theorem`, L6052)

```lean
theorem DPTheory.Paper13.thm_3_parity_learning :
∀ {W : Type u_1} {M : Type u_2} {ΩA : Type u_3} [inst : Fintype W] [inst_1 : Fintype M]
  [inst_2 : DecidableEq M] [inst_3 : Fintype ΩA] {n k d : ℕ},
  2 ≤ n →
    1 ≤ k →
      4 ≤ d →
        ∀ (P : DPTheory.Paper13.ShuffleProtocol ((Fin d → Bool) × Bool) W M n k) (coinA : PMF ΩA)
          (learner : W → DPTheory.Paper13.BoundedMultiset M (n * k) → ΩA → Fin d → Bool) {ε δ : ℝ},
          P.IsShuffleDP ε δ →
            δ ≤ 1 / (8 * ↑n) →
              (2 / 3 ≤
                  1 / 2 ^ d *
                    ∑ s,
                      ∑ Dset,
                        (∏ i, DPTheory.Paper13.paritySampleDist d s (Dset i)) *
                          ∑ wh,
                            DPTheory.Paper13.pmfReal (P.shuffleViewPMF Dset) wh *
                              ∑ ω,
                                if learner wh.1 wh.2 ω = s then DPTheory.Paper13.pmfReal coinA ω
                                else 0) →
                have Γ := Real.exp ε * ↑((n * k).choose k);
                2 ^ (d - 1) < ↑n * (Γ + 1) ∧
                  2 ^ ((↑d - 1) / (↑k + 1)) / Real.exp ((↑k + ε) / (↑k + 1)) < ↑n
```

### `DPTheory.Paper13.thm_1_biased_vector_mean_mse_arbitrary_analyzer` (`theorem`, L6734)

```lean
theorem DPTheory.Paper13.thm_1_biased_vector_mean_mse_arbitrary_analyzer :
∀ {W : Type u_1} {M : Type u_2} [inst : Fintype W] [inst_1 : Fintype M] [inst_2 : DecidableEq M]
  {n k d : ℕ},
  2 ≤ n →
    1 ≤ d →
      1 ≤ k →
        ∀ (P : DPTheory.Paper13.ShuffleProtocol (Fin d → Bool) W M n k)
          (A : W → DPTheory.Paper13.BoundedMultiset M (n * k) → MeasureTheory.Measure (Fin d → ℝ))
          [∀ (w : W) (h : DPTheory.Paper13.BoundedMultiset M (n * k)),
              MeasureTheory.IsProbabilityMeasure (A w h)]
          {ε δ : ℝ},
          P.IsShuffleDP ε δ →
            δ ≤ 1 / (8 * ↑n) →
              have L := ε + ↑k * Real.log (Real.exp 1 * ↑n);
              ∃ γ,
                0 < γ ∧
                  γ < 1 / 2 ∧
                    ∃ θ,
                      ENNReal.ofReal (min (1 / 32) (↑d / (512 * ↑n * L))) ≤
                        DPTheory.Paper13.popMSEENN P A γ θ
```

### `DPTheory.Paper13.thm_A1_sharpened_pop_mse_arbitrary_analyzer` (`theorem`, L6755)

```lean
theorem DPTheory.Paper13.thm_A1_sharpened_pop_mse_arbitrary_analyzer :
∀ {W : Type u_1} {M : Type u_2} [inst : Fintype W] [inst_1 : Fintype M] [inst_2 : DecidableEq M]
  {n k d : ℕ},
  2 ≤ n →
    1 ≤ d →
      1 ≤ k →
        ∀ (P : DPTheory.Paper13.ShuffleProtocol (Fin d → Bool) W M n k)
          (A : W → DPTheory.Paper13.BoundedMultiset M (n * k) → MeasureTheory.Measure (Fin d → ℝ))
          [∀ (w : W) (h : DPTheory.Paper13.BoundedMultiset M (n * k)),
              MeasureTheory.IsProbabilityMeasure (A w h)]
          {ε δ : ℝ},
          P.IsShuffleDP ε δ →
            δ ≤ 1 / (8 * ↑n) →
              have L := ε + ↑k * Real.log (Real.exp 1 * ↑n);
              ∃ γ,
                0 < γ ∧
                  γ < 1 / 2 ∧
                    ∃ θ,
                      ENNReal.ofReal (min (1 / 40) (↑d / (100 * ↑n * L))) ≤
                        DPTheory.Paper13.popMSEENN P A γ θ
```

### `DPTheory.Paper13.thm_A1_sharpened_emp_mse_arbitrary_analyzer` (`theorem`, L6773)

```lean
theorem DPTheory.Paper13.thm_A1_sharpened_emp_mse_arbitrary_analyzer :
∀ {W : Type u_1} {M : Type u_2} [inst : Fintype W] [inst_1 : Fintype M] [inst_2 : DecidableEq M]
  {n k d : ℕ},
  2 ≤ n →
    1 ≤ d →
      1 ≤ k →
        ∀ (P : DPTheory.Paper13.ShuffleProtocol (Fin d → Bool) W M n k)
          (A : W → DPTheory.Paper13.BoundedMultiset M (n * k) → MeasureTheory.Measure (Fin d → ℝ))
          [∀ (w : W) (h : DPTheory.Paper13.BoundedMultiset M (n * k)),
              MeasureTheory.IsProbabilityMeasure (A w h)]
          {ε δ : ℝ},
          P.IsShuffleDP ε δ →
            δ ≤ 1 / (8 * ↑n) →
              have L := ε + ↑k * Real.log (Real.exp 1 * ↑n);
              have Pval := min (1 / 40) (↑d / (100 * ↑n * L));
              (∃ D,
                  ENNReal.ofReal (max 0 (√Pval - 1 / √↑n) ^ 2) ≤ DPTheory.Paper13.empMSEENN P A D) ∧
                (160 ≤ n →
                  400 * L ≤ ↑d →
                    ∃ D,
                      ENNReal.ofReal (min (1 / 160) (↑d / (400 * ↑n * L))) ≤
                        DPTheory.Paper13.empMSEENN P A D)
```

### `DPTheory.Paper13.cor_1_optimal_message_bound_pop_arbitrary_analyzer` (`theorem`, L6811)

```lean
theorem DPTheory.Paper13.cor_1_optimal_message_bound_pop_arbitrary_analyzer :
∀ {W : Type u_1} {M : Type u_2} [inst : Fintype W] [inst_1 : Fintype M] [inst_2 : DecidableEq M]
  {n k d : ℕ},
  2 ≤ n →
    1 ≤ d →
      1 ≤ k →
        ∀ (P : DPTheory.Paper13.ShuffleProtocol (Fin d → Bool) W M n k)
          (A : W → DPTheory.Paper13.BoundedMultiset M (n * k) → MeasureTheory.Measure (Fin d → ℝ))
          [∀ (w : W) (h : DPTheory.Paper13.BoundedMultiset M (n * k)),
              MeasureTheory.IsProbabilityMeasure (A w h)]
          {ε δ C : ℝ},
          0 < ε →
            ε ≤ 1 →
              0 < δ →
                δ ≤ 1 / (8 * ↑n) →
                  1 ≤ C →
                    P.IsShuffleDP ε δ →
                      200 * C ≤ ↑n →
                        ↑d ≤ 1 / (200 * C) * (↑n ^ 2 * ε ^ 2 / Real.log (1 / δ)) →
                          (∀ (γ : ℝ),
                              0 < γ →
                                γ < 1 / 2 →
                                  ∀ (θ : Fin d → Bool),
                                    DPTheory.Paper13.popMSEENN P A γ θ ≤
                                      ENNReal.ofReal
                                        (C * (1 / ↑n + ↑d * Real.log (1 / δ) / (↑n ^ 2 * ε ^ 2)))) →
                            1 / (2048 * C) *
                                (min (↑n * ε ^ 2 / Real.log (1 / δ)) ↑d /
                                  Real.log (Real.exp 1 * ↑n)) ≤
                              ↑k
```

### `DPTheory.Paper13.cor_1_optimal_message_bound_emp_arbitrary_analyzer` (`theorem`, L6861)

```lean
theorem DPTheory.Paper13.cor_1_optimal_message_bound_emp_arbitrary_analyzer :
∀ {W : Type u_1} {M : Type u_2} [inst : Fintype W] [inst_1 : Fintype M] [inst_2 : DecidableEq M]
  {n k d : ℕ},
  2 ≤ n →
    1 ≤ d →
      1 ≤ k →
        ∀ (P : DPTheory.Paper13.ShuffleProtocol (Fin d → Bool) W M n k)
          (A : W → DPTheory.Paper13.BoundedMultiset M (n * k) → MeasureTheory.Measure (Fin d → ℝ))
          [∀ (w : W) (h : DPTheory.Paper13.BoundedMultiset M (n * k)),
              MeasureTheory.IsProbabilityMeasure (A w h)]
          {ε δ C : ℝ},
          0 < ε →
            ε ≤ 1 →
              0 < δ →
                δ ≤ 1 / (8 * ↑n) →
                  1 ≤ C →
                    P.IsShuffleDP ε δ →
                      200 * C ≤ ↑n →
                        ↑d ≤ 1 / (200 * C) * (↑n ^ 2 * ε ^ 2 / Real.log (1 / δ)) →
                          (∀ (D : Fin n → Fin d → Bool),
                              DPTheory.Paper13.empMSEENN P A D ≤
                                ENNReal.ofReal (C * (↑d * Real.log (1 / δ) / (↑n ^ 2 * ε ^ 2)))) →
                            1 / (800 * C) *
                                (min (↑n * ε ^ 2 / Real.log (1 / δ)) ↑d /
                                  Real.log (Real.exp 1 * ↑n)) ≤
                              ↑k
```

### `DPTheory.Paper13.thm_2_attribute_selection_dist_kernel` (`theorem`, L7003)

```lean
theorem DPTheory.Paper13.thm_2_attribute_selection_dist_kernel :
∀ {W : Type u_1} {M : Type u_2} [inst : Fintype W] [inst_1 : Fintype M] [inst_2 : DecidableEq M]
  {n k D : ℕ},
  2 ≤ n →
    16 ≤ D →
      1 ≤ k →
        ∀ (P : DPTheory.Paper13.ShuffleProtocol (Fin D → Bool) W M n k)
          (K : W → DPTheory.Paper13.BoundedMultiset M (n * k) → PMF (Fin D)) {ε δ α : ℝ},
          P.IsShuffleDP ε δ →
            δ ≤ 1 / (16 * ↑n) →
              0 < α →
                α ≤ 1 / 2 →
                  (∀ (jStar : Fin D),
                      2 / 3 ≤
                        ∑ Dset,
                          (∏ i, DPTheory.Paper13.selProd D α jStar (Dset i)) *
                            ∑ wh,
                              DPTheory.Paper13.pmfReal (P.shuffleViewPMF Dset) wh *
                                DPTheory.Paper13.pmfReal (K wh.1 wh.2) jStar) →
                    have L := ε + ↑k * Real.log (Real.exp 1 * ↑n);
                    25 / 1024 * ↑D ≤ ↑n * α ^ 2 * L ∧ ↑D / 41 < ↑n * α ^ 2 * L
```

### `DPTheory.Paper13.thm_2_attribute_selection_emp_kernel` (`theorem`, L7033)

```lean
theorem DPTheory.Paper13.thm_2_attribute_selection_emp_kernel :
∀ {W : Type u_1} {M : Type u_2} [inst : Fintype W] [inst_1 : Fintype M] [inst_2 : DecidableEq M]
  {n k D : ℕ},
  2 ≤ n →
    16 ≤ D →
      1 ≤ k →
        ∀ (P : DPTheory.Paper13.ShuffleProtocol (Fin D → Bool) W M n k)
          (K : W → DPTheory.Paper13.BoundedMultiset M (n * k) → PMF (Fin D)) {ε δ α : ℝ},
          P.IsShuffleDP ε δ →
            δ ≤ 1 / (16 * ↑n) →
              0 < α →
                α ≤ 1 / 2 →
                  √(8 * Real.log (6 * ↑D) / ↑n) ≤ α →
                    (∀ (Dset : Fin n → Fin D → Bool),
                        2 / 3 ≤
                          ∑ wh,
                            DPTheory.Paper13.pmfReal (P.shuffleViewPMF Dset) wh *
                              ∑ b,
                                if
                                    ∀ (j : Fin D),
                                      DPTheory.Paper13.empAttrMean Dset j -
                                          DPTheory.Paper13.empAttrMean Dset b ≤
                                        α / 2 then
                                  DPTheory.Paper13.pmfReal (K wh.1 wh.2) b
                                else 0) →
                      have L := ε + ↑k * Real.log (Real.exp 1 * ↑n);
                      25 / 1024 * ↑D ≤ ↑n * α ^ 2 * L ∧ ↑D / 41 < ↑n * α ^ 2 * L
```

### `DPTheory.Paper13.thm_3_parity_learning_kernel` (`theorem`, L7065)

```lean
theorem DPTheory.Paper13.thm_3_parity_learning_kernel :
∀ {W : Type u_1} {M : Type u_2} [inst : Fintype W] [inst_1 : Fintype M] [inst_2 : DecidableEq M]
  {n k d : ℕ},
  2 ≤ n →
    1 ≤ k →
      4 ≤ d →
        ∀ (P : DPTheory.Paper13.ShuffleProtocol ((Fin d → Bool) × Bool) W M n k)
          (K : W → DPTheory.Paper13.BoundedMultiset M (n * k) → PMF (Fin d → Bool)) {ε δ : ℝ},
          P.IsShuffleDP ε δ →
            δ ≤ 1 / (8 * ↑n) →
              2 / 3 ≤
                  1 / 2 ^ d *
                    ∑ s,
                      ∑ Dset,
                        (∏ i, DPTheory.Paper13.paritySampleDist d s (Dset i)) *
                          ∑ wh,
                            DPTheory.Paper13.pmfReal (P.shuffleViewPMF Dset) wh *
                              DPTheory.Paper13.pmfReal (K wh.1 wh.2) s →
                have Γ := Real.exp ε * ↑((n * k).choose k);
                2 ^ (d - 1) < ↑n * (Γ + 1) ∧
                  2 ^ ((↑d - 1) / (↑k + 1)) / Real.exp ((↑k + ε) / (↑k + 1)) < ↑n
```

### `DPTheory.Paper13.thm_4_part1_domination_barrier` (`theorem`, L7116)

```lean
theorem DPTheory.Paper13.thm_4_part1_domination_barrier :
∀ {X : Type u_1} [inst : Fintype X] [inst_1 : Nonempty X] {n k : ℕ} {ε : ℝ} (hk : 1 ≤ k),
  0 ≤ ε →
    Fintype.card X ≤ n ^ k →
      have embed := fun x => DPTheory.Paper13.padToSym ⟨{x}, ⋯⟩;
      have R := fun x => PMF.pure (embed x);
      have Q := PMF.map embed (DPTheory.Paper13.uniformFintypePMF X);
      have Γ := Real.exp ε * ↑((n * k).choose k);
      Function.Injective embed ∧
        ↑(Fintype.card X) ≤ Γ ∧
          ∀ (x : X) (y : Sym (Option X) k),
            DPTheory.Paper13.pmfReal (R x) y ≤ Γ * DPTheory.Paper13.pmfReal Q y
```

### `DPTheory.Paper13.thm_4_part2_ikos_failure_on_n_div_3` (`theorem`, L7475)

```lean
theorem DPTheory.Paper13.thm_4_part2_ikos_failure_on_n_div_3 :
∀ {n k : ℕ} (hn : 3 ≤ n),
  3 ∣ n →
    ∀ (hk : 100 ≤ k) {ε' δ' : ℝ},
      δ' < 1 / 2 - 2 * Real.exp (ε' - ↑k / 22) →
        let p := ⌊(19 * ↑n / 20) ^ k⌋₊;
        ¬(DPTheory.Paper13.ikosProtocol (n / 3) k p ⋯).IsShuffleDP ε' δ'
```

### `DPTheory.Paper13.thm_4_part2_ikos_privacy_on_n` (`theorem`, L11265)

```lean
theorem DPTheory.Paper13.thm_4_part2_ikos_privacy_on_n :
∀ {n k : ℕ} (hn : 3 ≤ n) {ε : ℝ},
  0 < ε →
    4 / (Real.exp ε - 1) ≤ ↑n →
      ∀ (hk_real : 120 * Real.log ↑n + 100 ≤ ↑k),
        let p := ⌊(19 * ↑n / 20) ^ k⌋₊;
        have cε := (Real.exp ε - 1) / (2 * (Real.exp ε + 1));
        (DPTheory.Paper13.ikosProtocol n k p ⋯).IsShuffleDP ε
          (Real.exp (-cε ^ 2 * ↑n / 2) +
            (1 + Real.exp ε) / (2 * √2) * Real.exp (-(3 / 160) * (↑k - 120 * Real.log ↑n - 100)))
```

## 3. Compiled Non-Vacuity Witnesses (9)

### `DPTheory.Paper13.witness_const_shuffleProtocol_isShuffleDP` (`theorem`, L11345)

```lean
theorem DPTheory.Paper13.witness_const_shuffleProtocol_isShuffleDP :
∀ (X : Type u_1) [inst : DecidableEq X] (n k : ℕ) {ε δ : ℝ},
  0 ≤ ε → 0 ≤ δ → (DPTheory.Paper13.constShuffleProtocol X n k).IsShuffleDP ε δ
```

### `DPTheory.Paper13.witness_thm1_hypotheses_satisfiable` (`theorem`, L11366)

```lean
theorem DPTheory.Paper13.witness_thm1_hypotheses_satisfiable :
∃ P,
  P.IsShuffleDP 1 (1 / 16) ∧
    ∀ (est : Unit → DPTheory.Paper13.BoundedMultiset Unit (2 * 1) → Unit → Fin 1 → ℝ),
      ∃ γ,
        0 < γ ∧
          γ < 1 / 2 ∧
            ∃ θ,
              have L := 1 + Real.log (Real.exp 1 * 2);
              min (1 / 32) (1 / (512 * 2 * L)) ≤ DPTheory.Paper13.popMSE P (PMF.pure ()) est γ θ
```

### `DPTheory.Paper13.witness_rr_1msg_shuffleProtocol_isShuffleDP` (`theorem`, L11395)

```lean
theorem DPTheory.Paper13.witness_rr_1msg_shuffleProtocol_isShuffleDP :
∀ (n : ℕ) {ε : ℝ}, 0 ≤ ε → (DPTheory.Paper13.rrOneMsgShuffleProtocol n ε).IsShuffleDP ε 0
```

### `DPTheory.Paper13.witness_ikos_failure_n3_k100` (`theorem`, L11498)

```lean
theorem DPTheory.Paper13.witness_ikos_failure_n3_k100 :
let p := ⌊(19 * 3 / 20) ^ 100⌋₊;
¬(DPTheory.Paper13.ikosProtocol (3 / 3) 100 p
        DPTheory.Paper13.witness_ikos_failure_n3_k100._proof_3).IsShuffleDP
    0 (1 / 4)
```

### `DPTheory.Paper13.witness_ikos_simultaneous_gap` (`theorem`, L11715)

```lean
theorem DPTheory.Paper13.witness_ikos_simultaneous_gap :
let p := ⌊(19 * 300 / 20) ^ 40000⌋₊;
∃ δ < 1 / 4,
  (DPTheory.Paper13.ikosProtocol 300 40000 p
          DPTheory.Paper13.witness_ikos_simultaneous_gap._proof_5).IsShuffleDP
      (Real.log 3) δ ∧
    ¬(DPTheory.Paper13.ikosProtocol (300 / 3) 40000 p
            DPTheory.Paper13.witness_ikos_simultaneous_gap._proof_5).IsShuffleDP
        (Real.log 3) (1 / 4)
```

### `DPTheory.Paper13.witness_qaryRR_shuffleProtocol_isShuffleDP` (`theorem`, L11786)

```lean
theorem DPTheory.Paper13.witness_qaryRR_shuffleProtocol_isShuffleDP :
∀ (X : Type u_1) [inst : Fintype X] [inst_1 : DecidableEq X] [inst_2 : Nonempty X] (n : ℕ) {ε : ℝ},
  0 ≤ ε → (DPTheory.Paper13.qaryRRShuffleProtocol X n ε).IsShuffleDP ε 0
```

### `DPTheory.Paper13.witness_thm2_selection_dist_hypotheses_satisfiable` (`theorem`, L11944)

```lean
theorem DPTheory.Paper13.witness_thm2_selection_dist_hypotheses_satisfiable :
∃ P sel,
  P.IsShuffleDP 30 0 ∧
    (∀ (jStar : Fin 16),
        2 / 3 ≤
          ∑ Dset,
            (∏ i, DPTheory.Paper13.selProd 16 (1 / 2) jStar (Dset i)) *
              ∑ wh,
                DPTheory.Paper13.pmfReal (P.shuffleViewPMF Dset) wh *
                  ∑ ω,
                    if sel wh.1 wh.2 ω = jStar then DPTheory.Paper13.pmfReal (PMF.pure ()) ω
                    else 0) ∧
      25 / 1024 * 16 ≤ 10 * (1 / 2) ^ 2 * (30 + 1 * Real.log (Real.exp 1 * 10))
```

### `DPTheory.Paper13.witness_thm3_parity_hypotheses_satisfiable` (`theorem`, L12153)

```lean
theorem DPTheory.Paper13.witness_thm3_parity_hypotheses_satisfiable :
∃ P learner,
  P.IsShuffleDP 10 0 ∧
    (2 / 3 ≤
        1 / 2 ^ 4 *
          ∑ s,
            ∑ Dset,
              (∏ i, DPTheory.Paper13.paritySampleDist 4 s (Dset i)) *
                ∑ wh,
                  DPTheory.Paper13.pmfReal (P.shuffleViewPMF Dset) wh *
                    ∑ ω,
                      if learner wh.1 wh.2 ω = s then DPTheory.Paper13.pmfReal (PMF.pure ()) ω
                      else 0) ∧
      2 ^ (4 - 1) < 10 * (Real.exp 10 * ↑((10 * 1).choose 1) + 1)
```

### `DPTheory.Paper13.witness_cor1_pop_no_delta_hypotheses_satisfiable` (`theorem`, L12679)

```lean
theorem DPTheory.Paper13.witness_cor1_pop_no_delta_hypotheses_satisfiable :
∃ P est,
  P.IsShuffleDP 1 0 ∧
    (∀ (γ : ℝ),
        0 < γ →
          γ < 1 / 2 →
            ∀ (θ : Fin 1 → Bool),
              DPTheory.Paper13.popMSE P (PMF.pure ()) est γ θ ≤
                5 * (1 / 1000 + 1 / (1000 ^ 2 * 1 ^ 2))) ∧
      1 / (2048 * 5) * (min (1000 * 1 ^ 2) 1 / Real.log (Real.exp 1 * 1000)) ≤ 1
```

## 4. Negative-Control / Anti-Gaming Theorems (4)

### `DPTheory.Paper13.zero_measure_not_probApproxDP` (`theorem`, L11322)

```lean
theorem DPTheory.Paper13.zero_measure_not_probApproxDP :
∀ (ε δ : ℝ),
  have M := fun x => 0;
  DPTheory.ApproxDP M DPTheory.HammingAdj ε δ ∧ ¬DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ
```

### `DPTheory.Paper13.negcontrol_noiseless_identity_not_shuffleDP` (`theorem`, L11523)

```lean
theorem DPTheory.Paper13.negcontrol_noiseless_identity_not_shuffleDP :
∀ {n : ℕ},
  1 ≤ n → ∀ (ε δ : ℝ), δ < 1 → ¬(DPTheory.Paper13.noiselessIdShuffleProtocol n).IsShuffleDP ε δ
```

### `DPTheory.Paper13.negcontrol_delta_one_allows_noiseless_exact_mean` (`theorem`, L11605)

```lean
theorem DPTheory.Paper13.negcontrol_delta_one_allows_noiseless_exact_mean :
∀ (n : ℕ), (DPTheory.Paper13.noiselessIdShuffleProtocol n).IsShuffleDP 0 1
```

### `DPTheory.Paper13.negcontrol_delta_one_violates_emp_mse_bound` (`theorem`, L11631)

```lean
theorem DPTheory.Paper13.negcontrol_delta_one_violates_emp_mse_bound :
∀ {n d : ℕ},
  160 ≤ n →
    400 * Real.log (Real.exp 1 * ↑n) ≤ ↑d →
      have L := 0 + 1 * Real.log (Real.exp 1 * ↑n);
      (DPTheory.Paper13.noiselessVecShuffleProtocol d n).IsShuffleDP 0 1 ∧
        (∀ (D : Fin n → Fin d → Bool),
            DPTheory.Paper13.empMSE (DPTheory.Paper13.noiselessVecShuffleProtocol d n) (PMF.pure ())
                (DPTheory.Paper13.exactEmpMeanDecoder d n) D =
              0) ∧
          0 < min (1 / 160) (↑d / (400 * ↑n * L))
```

## 5. Index of Remaining Public Declarations (154)

| Line | Kind | Declaration |
|---:|---|---|
| L168 | `theorem` | `DPTheory.Paper13.pmfPi_apply` |
| L176 | `theorem` | `DPTheory.Paper13.pmfReal_nonneg` |
| L179 | `theorem` | `DPTheory.Paper13.pmfReal_le_one` |
| L183 | `theorem` | `DPTheory.Paper13.pmfReal_sum_one` |
| L190 | `theorem` | `DPTheory.Paper13.pmf_toMeasure_apply_finset` |
| L203 | `theorem` | `DPTheory.Paper13.pmfPi_real_apply` |
| L217 | `theorem` | `DPTheory.Paper13.pmfReal_pmfOfReal` |
| L232 | `theorem` | `DPTheory.Paper13.pmfReal_uniformFintypePMF` |
| L237 | `theorem` | `DPTheory.Paper13.sum_prod_eval` |
| L266 | `theorem` | `DPTheory.Paper13.jointPMF_apply` |
| L284 | `theorem` | `DPTheory.Paper13.pmfReal_jointPMF` |
| L289 | `def` | `DPTheory.Paper13.piFinSnocEquiv` |
| L304 | `theorem` | `DPTheory.Paper13.tvFin_prod_le_sum` |
| L392 | `theorem` | `DPTheory.Paper13.tvFin_mix_le` |
| L421 | `theorem` | `DPTheory.Paper13.tvFin_joint_same_marginal` |
| L438 | `theorem` | `DPTheory.Paper13.tvFin_eq_sum_max_zero` |
| L455 | `theorem` | `DPTheory.Paper13.tvFin_map_le` |
| L482 | `theorem` | `DPTheory.Paper13.abs_sum_sub_le_tvFin` |
| L505 | `theorem` | `DPTheory.Paper13.tvFin_triangle` |
| L514 | `theorem` | `DPTheory.Paper13.tvFin_comm` |
| L520 | `theorem` | `DPTheory.Paper13.multiset_card_filterMap_le` |
| L551 | `def` | `DPTheory.Paper13.unpadFromSym` |
| L558 | `theorem` | `DPTheory.Paper13.unpadFromSym_padToSym` |
| L577 | `theorem` | `DPTheory.Paper13.padToSym_unpadFromSym` |
| L600 | `def` | `DPTheory.Paper13.boundedMultisetEquivSym` |
| L609 | `def` | `DPTheory.Paper13.instFintypeBoundedMultiset` |
| L630 | `theorem` | `DPTheory.Paper13.paddedShuffleHist_eq_padToSym_shuffleHist` |
| L695 | `theorem` | `DPTheory.Paper13.ShuffleProtocol.paddedShuffleViewPMF_eq_map` |
| L752 | `theorem` | `DPTheory.Paper13.ShuffleProtocol.IsShuffleDP.padded` |
| L786 | `theorem` | `DPTheory.Paper13.choose_nk_k_lt_half_exp` |
| L853 | `theorem` | `DPTheory.Paper13.pow_le_choose_nk_k` |
| L880 | `theorem` | `DPTheory.Paper13.log_gamma_add_one_lt_L` |
| L914 | `theorem` | `DPTheory.Paper13.log_gamma_add_one_lt_two_L` |
| L929 | `theorem` | `DPTheory.Paper13.exists_powersetCard_submultiset` |
| L982 | `theorem` | `DPTheory.Paper13.ofList_ofFn_repTuple` |
| L991 | `theorem` | `DPTheory.Paper13.nonempty_finset_card_eq` |
| L1007 | `theorem` | `DPTheory.Paper13.card_finset_card_eq` |
| L1021 | `theorem` | `DPTheory.Paper13.indicator_exists_sub_le_choose_mul_subMultisetPMF` |
| L1070 | `theorem` | `DPTheory.Paper13.lemma1_public_coin_domination` |
| L1347 | `theorem` | `DPTheory.Paper13.clippedExcess_eq_one_sub_sum_min` |
| L1363 | `theorem` | `DPTheory.Paper13.lemma2_q_redistribution_clipping` |
| L1525 | `def` | `DPTheory.Paper13.coordMarg` |
| L1530 | `theorem` | `DPTheory.Paper13.klDivFin_joint_same_marginal` |
| L1545 | `theorem` | `DPTheory.Paper13.klDivFin_prod_eq_sum` |
| L1635 | `theorem` | `DPTheory.Paper13.klDivFin_superadd_pair` |
| L1708 | `theorem` | `DPTheory.Paper13.klDivFin_superadd_prod` |
| L1786 | `theorem` | `DPTheory.Paper13.flipCoord_involutive` |
| L1798 | `theorem` | `DPTheory.Paper13.biasedBit_pos` |
| L1804 | `theorem` | `DPTheory.Paper13.biasedBit_nonneg` |
| L1810 | `theorem` | `DPTheory.Paper13.biasedBit_sum_one` |
| L1820 | `theorem` | `DPTheory.Paper13.biasedProd_pos` |
| L1824 | `theorem` | `DPTheory.Paper13.biasedProd_nonneg` |
| L1828 | `theorem` | `DPTheory.Paper13.biasedProd_sum_one` |
| L1834 | `theorem` | `DPTheory.Paper13.tvFin_bool_eq_abs` |
| L1843 | `theorem` | `DPTheory.Paper13.lemma3_biased_level1` |
| L2174 | `theorem` | `DPTheory.Paper13.embedHypercube_norm_sq` |
| L2189 | `theorem` | `DPTheory.Paper13.popMean_eq_expectation` |
| L2237 | `theorem` | `DPTheory.Paper13.paddedTranscriptLaw_nonneg` |
| L2245 | `theorem` | `DPTheory.Paper13.paddedTranscriptLaw_sum_one` |
| L2266 | `theorem` | `DPTheory.Paper13.assouad_popMSE_avg_ge` |
| L2565 | `theorem` | `DPTheory.Paper13.avg_sqrt_le_sqrt_avg` |
| L2593 | `theorem` | `DPTheory.Paper13.exists_ge_of_avg_ge` |
| L2970 | `theorem` | `DPTheory.Paper13.hellingerSqFin_le_symm_chiSqFin` |
| L3012 | `theorem` | `DPTheory.Paper13.prod_le_prod_nonneg` |
| L3027 | `theorem` | `DPTheory.Paper13.one_sub_prod_one_sub_le_sum` |
| L3048 | `theorem` | `DPTheory.Paper13.one_sub_hellingerSqFin` |
| L3063 | `theorem` | `DPTheory.Paper13.hellingerSqFin_le_one` |
| L3072 | `theorem` | `DPTheory.Paper13.hellingerSqFin_prod_le_sum` |
| L3114 | `theorem` | `DPTheory.Paper13.hellingerSqFin_joint_same_marginal` |
| L3587 | `theorem` | `DPTheory.Paper13.empMean_variance_eq` |
| L3723 | `theorem` | `DPTheory.Paper13.l2_minkowski_weighted` |
| L4107 | `theorem` | `DPTheory.Paper13.cor_1_optimal_message_bound_pop_no_delta` |
| L4201 | `theorem` | `DPTheory.Paper13.cor_1_optimal_message_bound_emp` |
| L4297 | `theorem` | `DPTheory.Paper13.cor_1_optimal_message_bound_emp_no_delta` |
| L4463 | `def` | `DPTheory.Paper13.bernBit` |
| L4467 | `theorem` | `DPTheory.Paper13.bernBit_nonneg` |
| L4470 | `theorem` | `DPTheory.Paper13.bernBit_sum_one` |
| L4473 | `theorem` | `DPTheory.Paper13.hoeffding_mgf_bernoulli` |
| L4567 | `theorem` | `DPTheory.Paper13.hoeffding_bernoulli_upper` |
| L4651 | `theorem` | `DPTheory.Paper13.hoeffding_bernoulli_lower` |
| L4699 | `def` | `DPTheory.Paper13.unifCube` |
| L4703 | `theorem` | `DPTheory.Paper13.unifCube_pos` |
| L4706 | `theorem` | `DPTheory.Paper13.unifCube_eq_prod` |
| L4711 | `theorem` | `DPTheory.Paper13.unifCube_sum_one` |
| L4718 | `def` | `DPTheory.Paper13.fourierLevel1` |
| L4730 | `theorem` | `DPTheory.Paper13.selBit_nonneg` |
| L4737 | `theorem` | `DPTheory.Paper13.selBit_sum_one` |
| L4743 | `theorem` | `DPTheory.Paper13.selProd_nonneg` |
| L4747 | `theorem` | `DPTheory.Paper13.selProd_sum_one` |
| L4753 | `theorem` | `DPTheory.Paper13.selProd_sub_unifCube` |
| L4767 | `theorem` | `DPTheory.Paper13.prop_1_unbiased_level1` |
| L4851 | `theorem` | `DPTheory.Paper13.prop_1_selection_chi2` |
| L4942 | `theorem` | `DPTheory.Paper13.selection_ident_prob_le` |
| L5764 | `theorem` | `DPTheory.Paper13.rem_2_selection_boundary_ties` |
| L5824 | `theorem` | `DPTheory.Paper13.cor_4_selection_emp_at_D_eq_n_sq` |
| L5855 | `def` | `DPTheory.Paper13.walshChar` |
| L5859 | `theorem` | `DPTheory.Paper13.walshChar_eq_if_parityBit` |
| L5876 | `theorem` | `DPTheory.Paper13.walshChar_orthog` |
| L5899 | `theorem` | `DPTheory.Paper13.parseval_boolean_cube` |
| L5942 | `theorem` | `DPTheory.Paper13.parity_chi2_contraction` |
| L6025 | `theorem` | `DPTheory.Paper13.paritySampleDist_nonneg` |
| L6029 | `theorem` | `DPTheory.Paper13.paritySampleDist_sum_one` |
| L6040 | `theorem` | `DPTheory.Paper13.parityNullDist_pos` |
| L6044 | `theorem` | `DPTheory.Paper13.parityNullDist_sum_one` |
| L6562 | `theorem` | `DPTheory.Paper13.estMSEAtENN_pushforward` |
| L6587 | `theorem` | `DPTheory.Paper13.sqL2Dist_barycenter_le_lintegral` |
| L6679 | `theorem` | `DPTheory.Paper13.estMSEAtENN_barycenter_le` |
| L6702 | `theorem` | `DPTheory.Paper13.popMSEENN_barycenter_le` |
| L6724 | `theorem` | `DPTheory.Paper13.empMSEENN_barycenter_le` |
| L6840 | `theorem` | `DPTheory.Paper13.cor_1_optimal_message_bound_pop_no_delta_arbitrary_analyzer` |
| L6889 | `theorem` | `DPTheory.Paper13.cor_1_optimal_message_bound_emp_no_delta_arbitrary_analyzer` |
| L6924 | `theorem` | `DPTheory.Paper13.pmfReal_pmfPiFintype_apply` |
| L6931 | `theorem` | `DPTheory.Paper13.sum_pmfReal_pmfPiFintype_eval` |
| L6956 | `theorem` | `DPTheory.Paper13.exists_finite_seed_realizing_kernel` |
| L6996 | `theorem` | `DPTheory.Paper13.pmfReal_pushforwardPMF` |
| L7179 | `theorem` | `DPTheory.Paper13.ikosShares_sum` |
| L7207 | `theorem` | `DPTheory.Paper13.ikosShares_injective` |
| L7214 | `theorem` | `DPTheory.Paper13.exists_ikosShares_of_sum_eq` |
| L7246 | `theorem` | `DPTheory.Paper13.pmfReal_ikosShareTuplePMF` |
| L7293 | `theorem` | `DPTheory.Paper13.ikos_p_bounds` |
| L7314 | `theorem` | `DPTheory.Paper13.twenty_e_div_57_lt_exp_neg` |
| L7323 | `theorem` | `DPTheory.Paper13.ikos_subset_sum_zero_prob_le` |
| L7916 | `theorem` | `DPTheory.Paper13.pmfReal_binHalfPMF` |
| L7967 | `theorem` | `DPTheory.Paper13.binomial_half_approxDP` |
| L8274 | `theorem` | `DPTheory.Paper13.probApproxDP_of_tvFin_close` |
| L8337 | `def` | `DPTheory.Paper13.asymTwoMsgRestricted` |
| L8342 | `theorem` | `DPTheory.Paper13.rem_asymmetric_2msg_extreme` |
| L8740 | `def` | `DPTheory.Paper13.eChar` |
| L8744 | `theorem` | `DPTheory.Paper13.eChar_zero` |
| L8747 | `theorem` | `DPTheory.Paper13.norm_eChar` |
| L8752 | `theorem` | `DPTheory.Paper13.eChar_add` |
| L8779 | `theorem` | `DPTheory.Paper13.eChar_sum` |
| L8787 | `theorem` | `DPTheory.Paper13.star_eChar` |
| L8799 | `theorem` | `DPTheory.Paper13.eChar_ne_one` |
| L8835 | `theorem` | `DPTheory.Paper13.sum_eChar_mul` |
| L8857 | `def` | `DPTheory.Paper13.zmodFourier` |
| L8861 | `theorem` | `DPTheory.Paper13.parseval_zmod` |
| L8938 | `theorem` | `DPTheory.Paper13.zmodFourier_ikosShareTuplePMF` |
| L9065 | `def` | `DPTheory.Paper13.instDecidableIsBlockConst` |
| L9069 | `theorem` | `DPTheory.Paper13.ikos_tv_sq_le_fourier_sum` |
| L9376 | `theorem` | `DPTheory.Paper13.card_functions_with_fiber_sizes` |
| L9528 | `def` | `DPTheory.Paper13.posComp` |
| L9532 | `theorem` | `DPTheory.Paper13.mem_posComp_iff` |
| L9543 | `theorem` | `DPTheory.Paper13.card_blockConst_perms` |
| L9765 | `theorem` | `DPTheory.Paper13.ikos_freq_profile_sum_le` |
| L10128 | `theorem` | `DPTheory.Paper13.stirling_factorial_upper_bound` |
| L10149 | `theorem` | `DPTheory.Paper13.multinomial_le_M` |
| L10205 | `theorem` | `DPTheory.Paper13.multinomial_scaled_ge` |
| L10341 | `theorem` | `DPTheory.Paper13.pow_self_mul_pow_self_le` |
| L10399 | `theorem` | `DPTheory.Paper13.M_ge_pow_n_sub_one` |
| L10439 | `theorem` | `DPTheory.Paper13.M_ge_n_pow_sub_one` |
| L10460 | `theorem` | `DPTheory.Paper13.card_posComp_le` |
| L10606 | `theorem` | `DPTheory.Paper13.ikos_analytic_tv_bound` |
| L11895 | `theorem` | `DPTheory.Paper13.qaryRR_truthful_hist_prob_ge` |
