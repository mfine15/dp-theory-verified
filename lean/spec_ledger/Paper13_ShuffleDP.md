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
| Headline Transitive Local Defs Included | 67 / 67 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 9 |
| Negative-Control / Anti-Gaming Theorems | 4 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (72)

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

### `DPTheory.Paper13.unpadFromSym` (`def`, L551)

```lean
def DPTheory.Paper13.unpadFromSym :
{M : Type u_1} → {k : ℕ} → Sym (Option M) k → DPTheory.Paper13.BoundedMultiset M k
:=
fun {M} {k} y => ⟨Multiset.filterMap id ↑y, ⋯⟩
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

### `DPTheory.Paper13.coordMarg` (`def`, L1525)

```lean
def DPTheory.Paper13.coordMarg :
{d : ℕ} → {α : Type u_1} → [Fintype α] → [DecidableEq α] → ((Fin d → α) → ℝ) → Fin d → α → ℝ
:=
fun {d} {α} [Fintype α] [DecidableEq α] ν j b => ∑ z, if z j = b then ν z else 0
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

### `DPTheory.Paper13.bernBit` (`def`, L4463)

```lean
def DPTheory.Paper13.bernBit :
ℝ → Bool → ℝ
:=
fun p b => if b = true then p else 1 - p
```

### `DPTheory.Paper13.unifCube` (`def`, L4699)

```lean
def DPTheory.Paper13.unifCube :
(D : ℕ) → (Fin D → Bool) → ℝ
:=
fun D _z => 1 / 2 ^ D
```

### `DPTheory.Paper13.fourierLevel1` (`def`, L4718)

```lean
def DPTheory.Paper13.fourierLevel1 :
(D : ℕ) → ((Fin D → Bool) → ℝ) → Fin D → ℝ
:=
fun D f j => ∑ z, DPTheory.Paper13.unifCube D z * DPTheory.signBool (z j) * f z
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

### `DPTheory.Paper13.walshChar` (`def`, L5855)

```lean
def DPTheory.Paper13.walshChar :
{d : ℕ} → (Fin d → Bool) → (Fin d → Bool) → ℝ
:=
fun {d} s a => ∏ j, if (s j && a j) = true then -1 else 1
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

### `DPTheory.Paper13.asymTwoMsgRestricted` (`def`, L8337)

```lean
def DPTheory.Paper13.asymTwoMsgRestricted :
(m : ℕ) → DPTheory.Paper13.ShuffleProtocol Bool Unit Bool m 2
:=
fun m => { publicCoin := PMF.pure (), randomizer := fun x x_1 x_2 => PMF.pure ⟨{x_2}, ⋯⟩ }
```

### `DPTheory.Paper13.eChar` (`def`, L8740)

```lean
def DPTheory.Paper13.eChar :
(p : ℕ) → ZMod p → ℂ
:=
fun p t => Complex.exp (↑(2 * Real.pi * ↑t.val / ↑p) * Complex.I)
```

### `DPTheory.Paper13.zmodFourier` (`def`, L8857)

```lean
def DPTheory.Paper13.zmodFourier :
{N p : ℕ} → [NeZero p] → ((Fin N → ZMod p) → ℝ) → (Fin N → ZMod p) → ℂ
:=
fun {N p} [NeZero p] f a => ∑ w, ↑(f w) * DPTheory.Paper13.eChar p (∑ idx, a idx * w idx)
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

### `DPTheory.Paper13.posComp` (`def`, L9528)

```lean
def DPTheory.Paper13.posComp :
ℕ → (c : ℕ) → Finset (Fin c → ℕ)
:=
fun n c => {s ∈ Fintype.piFinset fun x => Finset.Icc 1 n | ∑ r, s r = n}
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

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (164)

### `DPTheory.Paper13.pmfPi_apply` (`theorem`, L168)

```lean
theorem DPTheory.Paper13.pmfPi_apply :
∀ {n : ℕ} {α : Type u_1} [inst : Fintype α] (f : Fin n → PMF α) (g : Fin n → α),
  (DPTheory.Paper13.pmfPi f) g = ∏ i, (f i) (g i)
```

### `DPTheory.Paper13.pmfReal_nonneg` (`theorem`, L176)

```lean
theorem DPTheory.Paper13.pmfReal_nonneg :
∀ {α : Type u_1} (p : PMF α) (a : α), 0 ≤ DPTheory.Paper13.pmfReal p a
```

### `DPTheory.Paper13.pmfReal_le_one` (`theorem`, L179)

```lean
theorem DPTheory.Paper13.pmfReal_le_one :
∀ {α : Type u_1} (p : PMF α) (a : α), DPTheory.Paper13.pmfReal p a ≤ 1
```

### `DPTheory.Paper13.pmfReal_sum_one` (`theorem`, L183)

```lean
theorem DPTheory.Paper13.pmfReal_sum_one :
∀ {α : Type u_1} [inst : Fintype α] (p : PMF α), ∑ a, DPTheory.Paper13.pmfReal p a = 1
```

### `DPTheory.Paper13.pmf_toMeasure_apply_finset` (`theorem`, L190)

```lean
theorem DPTheory.Paper13.pmf_toMeasure_apply_finset :
∀ {α : Type u_1} [inst : Fintype α] [inst_1 : MeasurableSpace α] [DiscreteMeasurableSpace α]
  (p : PMF α) (s : Set α) [inst_3 : DecidablePred fun x => x ∈ s],
  (p.toMeasure s).toReal = ∑ a, if a ∈ s then DPTheory.Paper13.pmfReal p a else 0
```

### `DPTheory.Paper13.pmfPi_real_apply` (`theorem`, L203)

```lean
theorem DPTheory.Paper13.pmfPi_real_apply :
∀ {n : ℕ} {α : Type u_1} [inst : Fintype α] (f : Fin n → PMF α) (g : Fin n → α),
  DPTheory.Paper13.pmfReal (DPTheory.Paper13.pmfPi f) g = ∏ i, DPTheory.Paper13.pmfReal (f i) (g i)
```

### `DPTheory.Paper13.pmfReal_pmfOfReal` (`theorem`, L217)

```lean
theorem DPTheory.Paper13.pmfReal_pmfOfReal :
∀ {α : Type u_1} [inst : Fintype α] (p : α → ℝ) (hp : ∀ (a : α), 0 ≤ p a) (hsum : ∑ a, p a = 1)
  (a : α), DPTheory.Paper13.pmfReal (DPTheory.Paper13.pmfOfReal p hp hsum) a = p a
```

### `DPTheory.Paper13.pmfReal_uniformFintypePMF` (`theorem`, L232)

```lean
theorem DPTheory.Paper13.pmfReal_uniformFintypePMF :
∀ (α : Type u_1) [inst : Fintype α] [inst_1 : Nonempty α] (a : α),
  DPTheory.Paper13.pmfReal (DPTheory.Paper13.uniformFintypePMF α) a = 1 / ↑(Fintype.card α)
```

### `DPTheory.Paper13.sum_prod_eval` (`theorem`, L237)

```lean
theorem DPTheory.Paper13.sum_prod_eval :
∀ {n : ℕ} {α : Type u_1} [inst : Fintype α] (p : Fin n → α → ℝ),
  (∀ (j : Fin n), ∑ a, p j a = 1) →
    ∀ (i : Fin n) (h : α → ℝ), ∑ g, (∏ j, p j (g j)) * h (g i) = ∑ a, p i a * h a
```

### `DPTheory.Paper13.jointPMF_apply` (`theorem`, L266)

```lean
theorem DPTheory.Paper13.jointPMF_apply :
∀ {α : Type u_1} {β : Type u_2} [Fintype α] [Fintype β] (pW : PMF α) (K : α → PMF β) (w : α)
  (y : β), (DPTheory.Paper13.jointPMF pW K) (w, y) = pW w * (K w) y
```

### `DPTheory.Paper13.pmfReal_jointPMF` (`theorem`, L284)

```lean
theorem DPTheory.Paper13.pmfReal_jointPMF :
∀ {α : Type u_1} {β : Type u_2} [Fintype α] [Fintype β] (pW : PMF α) (K : α → PMF β) (w : α)
  (y : β),
  DPTheory.Paper13.pmfReal (DPTheory.Paper13.jointPMF pW K) (w, y) =
    DPTheory.Paper13.pmfReal pW w * DPTheory.Paper13.pmfReal (K w) y
```

### `DPTheory.Paper13.tvFin_prod_le_sum` (`theorem`, L304)

```lean
theorem DPTheory.Paper13.tvFin_prod_le_sum :
∀ {n : ℕ} {α : Type u_1} [inst : Fintype α] (p q : Fin n → α → ℝ),
  (∀ (i : Fin n) (a : α), 0 ≤ p i a) →
    (∀ (i : Fin n), ∑ a, p i a = 1) →
      (∀ (i : Fin n) (a : α), 0 ≤ q i a) →
        (∀ (i : Fin n), ∑ a, q i a = 1) →
          (DPTheory.tvFin (fun g => ∏ i, p i (g i)) fun g => ∏ i, q i (g i)) ≤
            ∑ i, DPTheory.tvFin (p i) (q i)
```

### `DPTheory.Paper13.tvFin_mix_le` (`theorem`, L392)

```lean
theorem DPTheory.Paper13.tvFin_mix_le :
∀ {ι : Type u_1} {α : Type u_2} [inst : Fintype ι] [inst_1 : Fintype α] (π : ι → ℝ),
  (∀ (x : ι), 0 ≤ π x) →
    ∀ (p q : ι → α → ℝ),
      (DPTheory.tvFin (fun a => ∑ x, π x * p x a) fun a => ∑ x, π x * q x a) ≤
        ∑ x, π x * DPTheory.tvFin (p x) (q x)
```

### `DPTheory.Paper13.tvFin_joint_same_marginal` (`theorem`, L421)

```lean
theorem DPTheory.Paper13.tvFin_joint_same_marginal :
∀ {α : Type u_1} {β : Type u_2} [inst : Fintype α] [inst_1 : Fintype β] (pW : α → ℝ),
  (∀ (w : α), 0 ≤ pW w) →
    ∀ (p q : α → β → ℝ),
      (DPTheory.tvFin (fun wy => pW wy.1 * p wy.1 wy.2) fun wy => pW wy.1 * q wy.1 wy.2) =
        ∑ w, pW w * DPTheory.tvFin (p w) (q w)
```

### `DPTheory.Paper13.tvFin_eq_sum_max_zero` (`theorem`, L438)

```lean
theorem DPTheory.Paper13.tvFin_eq_sum_max_zero :
∀ {α : Type u_1} [inst : Fintype α] {p q : α → ℝ},
  ∑ a, p a = 1 → ∑ a, q a = 1 → DPTheory.tvFin p q = ∑ a, max (p a - q a) 0
```

### `DPTheory.Paper13.tvFin_map_le` (`theorem`, L455)

```lean
theorem DPTheory.Paper13.tvFin_map_le :
∀ {α : Type u_1} {β : Type u_2} [inst : Fintype α] [inst_1 : Fintype β] [inst_2 : DecidableEq β]
  (p q : α → ℝ) (f : α → β),
  (DPTheory.tvFin (fun b => ∑ a, if f a = b then p a else 0) fun b =>
      ∑ a, if f a = b then q a else 0) ≤
    DPTheory.tvFin p q
```

### `DPTheory.Paper13.abs_sum_sub_le_tvFin` (`theorem`, L482)

```lean
theorem DPTheory.Paper13.abs_sum_sub_le_tvFin :
∀ {α : Type u_1} [inst : Fintype α] [DecidableEq α] {p q : α → ℝ},
  ∑ a, p a = 1 → ∑ a, q a = 1 → ∀ (S : Finset α), |∑ a ∈ S, p a - ∑ a ∈ S, q a| ≤ DPTheory.tvFin p q
```

### `DPTheory.Paper13.tvFin_triangle` (`theorem`, L505)

```lean
theorem DPTheory.Paper13.tvFin_triangle :
∀ {α : Type u_1} [inst : Fintype α] (p q r : α → ℝ),
  DPTheory.tvFin p r ≤ DPTheory.tvFin p q + DPTheory.tvFin q r
```

### `DPTheory.Paper13.tvFin_comm` (`theorem`, L514)

```lean
theorem DPTheory.Paper13.tvFin_comm :
∀ {α : Type u_1} [inst : Fintype α] (p q : α → ℝ), DPTheory.tvFin p q = DPTheory.tvFin q p
```

### `DPTheory.Paper13.multiset_card_filterMap_le` (`theorem`, L520)

```lean
theorem DPTheory.Paper13.multiset_card_filterMap_le :
∀ {α : Type u_1} {β : Type u_2} (f : α → Option β) (m : Multiset α),
  (Multiset.filterMap f m).card ≤ m.card
```

### `DPTheory.Paper13.unpadFromSym_padToSym` (`theorem`, L558)

```lean
theorem DPTheory.Paper13.unpadFromSym_padToSym :
∀ {M : Type u_1} {k : ℕ} (s : DPTheory.Paper13.BoundedMultiset M k),
  DPTheory.Paper13.unpadFromSym (DPTheory.Paper13.padToSym s) = s
```

### `DPTheory.Paper13.padToSym_unpadFromSym` (`theorem`, L577)

```lean
theorem DPTheory.Paper13.padToSym_unpadFromSym :
∀ {M : Type u_1} {k : ℕ} (y : Sym (Option M) k),
  DPTheory.Paper13.padToSym (DPTheory.Paper13.unpadFromSym y) = y
```

### `DPTheory.Paper13.paddedShuffleHist_eq_padToSym_shuffleHist` (`theorem`, L630)

```lean
theorem DPTheory.Paper13.paddedShuffleHist_eq_padToSym_shuffleHist :
∀ {M : Type u_1} {n k : ℕ} (Y : Fin n → DPTheory.Paper13.BoundedMultiset M k),
  (DPTheory.Paper13.paddedShuffleHist fun i => DPTheory.Paper13.padToSym (Y i)) =
    DPTheory.Paper13.padToSym (DPTheory.Paper13.shuffleHist Y)
```

### `DPTheory.Paper13.ShuffleProtocol.paddedShuffleViewPMF_eq_map` (`theorem`, L695)

```lean
theorem DPTheory.Paper13.ShuffleProtocol.paddedShuffleViewPMF_eq_map :
∀ {X : Type u_1} {W : Type u_2} {M : Type u_3} [inst : Fintype W] [inst_1 : Fintype M]
  [inst_2 : DecidableEq M] {n k : ℕ} (P : DPTheory.Paper13.ShuffleProtocol X W M n k)
  (D : Fin n → X),
  P.paddedShuffleViewPMF D =
    PMF.map (fun wh => (wh.1, DPTheory.Paper13.padToSym wh.2)) (P.shuffleViewPMF D)
```

### `DPTheory.Paper13.ShuffleProtocol.IsShuffleDP.padded` (`theorem`, L752)

```lean
theorem DPTheory.Paper13.ShuffleProtocol.IsShuffleDP.padded :
∀ {X : Type u_1} {W : Type u_2} {M : Type u_3} [inst : Fintype W] [inst_1 : Fintype M]
  [inst_2 : DecidableEq M] {n k : ℕ} [inst_3 : DecidableEq X]
  {P : DPTheory.Paper13.ShuffleProtocol X W M n k} {ε δ : ℝ},
  P.IsShuffleDP ε δ →
    DPTheory.ProbApproxDP (fun D => (P.paddedShuffleViewPMF D).toMeasure) DPTheory.HammingAdj ε δ
```

### `DPTheory.Paper13.choose_nk_k_lt_half_exp` (`theorem`, L786)

```lean
theorem DPTheory.Paper13.choose_nk_k_lt_half_exp :
∀ {n k : ℕ}, 1 ≤ n → 1 ≤ k → ↑((n * k).choose k) < 1 / 2 * (Real.exp 1 * ↑n) ^ k
```

### `DPTheory.Paper13.pow_le_choose_nk_k` (`theorem`, L853)

```lean
theorem DPTheory.Paper13.pow_le_choose_nk_k :
∀ (n k : ℕ), n ^ k ≤ (n * k).choose k
```

### `DPTheory.Paper13.log_gamma_add_one_lt_L` (`theorem`, L880)

```lean
theorem DPTheory.Paper13.log_gamma_add_one_lt_L :
∀ {n k : ℕ} {ε : ℝ},
  2 ≤ n →
    1 ≤ k →
      0 ≤ ε → Real.log (Real.exp ε * ↑((n * k).choose k) + 1) < ε + ↑k * Real.log (Real.exp 1 * ↑n)
```

### `DPTheory.Paper13.log_gamma_add_one_lt_two_L` (`theorem`, L914)

```lean
theorem DPTheory.Paper13.log_gamma_add_one_lt_two_L :
∀ {n k : ℕ} {ε : ℝ},
  2 ≤ n →
    1 ≤ k →
      0 ≤ ε →
        Real.log (Real.exp ε * ↑((n * k).choose k) + 1) < 2 * (ε + ↑k * Real.log (Real.exp 1 * ↑n))
```

### `DPTheory.Paper13.exists_powersetCard_submultiset` (`theorem`, L929)

```lean
theorem DPTheory.Paper13.exists_powersetCard_submultiset :
∀ {α : Type u_1} [DecidableEq α] {m k : ℕ} (v : Fin m → α) (U : Sym α k),
  ↑U ≤ ↑(List.ofFn v) → ∃ I ∈ Finset.powersetCard k Finset.univ, Multiset.map v I.val = ↑U
```

### `DPTheory.Paper13.ofList_ofFn_repTuple` (`theorem`, L982)

```lean
theorem DPTheory.Paper13.ofList_ofFn_repTuple :
∀ {α : Type u_1} {m : ℕ} (H : Sym α m), ↑(List.ofFn (DPTheory.Paper13.repTuple H)) = ↑H
```

### `DPTheory.Paper13.nonempty_finset_card_eq` (`theorem`, L991)

```lean
theorem DPTheory.Paper13.nonempty_finset_card_eq :
∀ {n k : ℕ}, 1 ≤ n → Nonempty { I // I.card = k }
```

### `DPTheory.Paper13.card_finset_card_eq` (`theorem`, L1007)

```lean
theorem DPTheory.Paper13.card_finset_card_eq :
∀ (m k : ℕ), Fintype.card { I // I.card = k } = m.choose k
```

### `DPTheory.Paper13.indicator_exists_sub_le_choose_mul_subMultisetPMF` (`theorem`, L1021)

```lean
theorem DPTheory.Paper13.indicator_exists_sub_le_choose_mul_subMultisetPMF :
∀ {α : Type u_1} [Fintype α] [inst : DecidableEq α] {n k : ℕ} (hn : 1 ≤ n) (H : Sym α (n * k))
  (T : Finset (Sym α k)),
  (if ∃ U ∈ T, ↑U ≤ ↑H then 1 else 0) ≤
    ↑((n * k).choose k) * ∑ U ∈ T, DPTheory.Paper13.pmfReal (DPTheory.Paper13.subMultisetPMF hn H) U
```

### `DPTheory.Paper13.lemma1_public_coin_domination` (`theorem`, L1070)

```lean
theorem DPTheory.Paper13.lemma1_public_coin_domination :
∀ {X : Type u_1} {W : Type u_2} {M : Type u_3} [inst : DecidableEq X] [inst_1 : Fintype W]
  [inst_2 : Fintype M] [inst_3 : DecidableEq M] {n k : ℕ},
  2 ≤ n →
    1 ≤ k →
      ∀ (P : DPTheory.Paper13.ShuffleProtocol X W M n k) {ε δ : ℝ},
        P.IsShuffleDP ε δ →
          ∀ (X₀ : Fin n → X),
            ∃ Q,
              have Γ := Real.exp ε * ↑((n * k).choose k);
              (∀ (i : Fin n) (x : X) (T : W → Finset (Sym (Option M) k)),
                  ∑ w,
                      DPTheory.Paper13.pmfReal P.publicCoin w *
                        ∑ y ∈ T w, DPTheory.Paper13.pmfReal (P.paddedRandomizer i w x) y ≤
                    Γ *
                        ∑ w,
                          DPTheory.Paper13.pmfReal P.publicCoin w *
                            ∑ y ∈ T w, DPTheory.Paper13.pmfReal (Q w) y +
                      δ) ∧
                (∀ (i : Fin n) (x : X),
                    (∀ (w : W),
                        0 ≤
                            ∑ y,
                              max
                                (DPTheory.Paper13.pmfReal (P.paddedRandomizer i w x) y -
                                  Γ * DPTheory.Paper13.pmfReal (Q w) y)
                                0 ∧
                          ∑ y,
                              max
                                (DPTheory.Paper13.pmfReal (P.paddedRandomizer i w x) y -
                                  Γ * DPTheory.Paper13.pmfReal (Q w) y)
                                0 ≤
                            1) ∧
                      ∑ w,
                          DPTheory.Paper13.pmfReal P.publicCoin w *
                            ∑ y,
                              max
                                (DPTheory.Paper13.pmfReal (P.paddedRandomizer i w x) y -
                                  Γ * DPTheory.Paper13.pmfReal (Q w) y)
                                0 ≤
                        δ) ∧
                  Real.log (Γ + 1) < ε + ↑k * Real.log (Real.exp 1 * ↑n)
```

### `DPTheory.Paper13.clippedExcess_eq_one_sub_sum_min` (`theorem`, L1347)

```lean
theorem DPTheory.Paper13.clippedExcess_eq_one_sub_sum_min :
∀ {Y : Type u_1} [inst : Fintype Y] {p q : Y → ℝ} {Γ : ℝ},
  ∑ y, p y = 1 →
    DPTheory.Paper13.clippedExcess p q Γ = 1 - ∑ y, DPTheory.Paper13.clippedSubDensity p q Γ y
```

### `DPTheory.Paper13.lemma2_q_redistribution_clipping` (`theorem`, L1363)

```lean
theorem DPTheory.Paper13.lemma2_q_redistribution_clipping :
∀ {X : Type u_1} {W : Type u_2} {Y : Type u_3} [inst : Fintype X] [inst_1 : Fintype W]
  [inst_2 : Fintype Y] {n : ℕ} (pW : W → ℝ),
  (∀ (w : W), 0 ≤ pW w) →
    ∀ (p : Fin n → W → X → Y → ℝ),
      (∀ (i : Fin n) (w : W) (x : X) (y : Y), 0 ≤ p i w x y) →
        (∀ (i : Fin n) (w : W) (x : X), ∑ y, p i w x y = 1) →
          ∀ (q : W → Y → ℝ),
            (∀ (w : W) (y : Y), 0 ≤ q w y) →
              (∀ (w : W), ∑ y, q w y = 1) →
                ∀ {Γ δ : ℝ},
                  0 ≤ Γ →
                    (∀ (i : Fin n) (x : X),
                        ∑ w, pW w * DPTheory.Paper13.clippedExcess (p i w x) (q w) Γ ≤ δ) →
                      have μ := fun i w x =>
                        DPTheory.Paper13.redistributedDensity (p i w x) (q w) Γ;
                      (∀ (i : Fin n) (w : W) (x : X),
                          (∀ (y : Y), 0 ≤ μ i w x y) ∧
                            ∑ y, μ i w x y = 1 ∧ ∀ (y : Y), μ i w x y ≤ (Γ + 1) * q w y) ∧
                        (∀ (i : Fin n) (w : W) (x : X),
                            DPTheory.tvFin (p i w x) (μ i w x) ≤
                              DPTheory.Paper13.clippedExcess (p i w x) (q w) Γ) ∧
                          (∀ (i : Fin n) (x : X),
                              ∑ w, pW w * DPTheory.tvFin (p i w x) (μ i w x) ≤ δ) ∧
                            ∀ (π : X → ℝ),
                              (∀ (x : X), 0 ≤ π x) →
                                ∑ x, π x = 1 →
                                  (DPTheory.tvFin
                                      (fun wy => pW wy.1 * ∏ i, ∑ x, π x * p i wy.1 x (wy.2 i))
                                      fun wy => pW wy.1 * ∏ i, ∑ x, π x * μ i wy.1 x (wy.2 i)) ≤
                                    ↑n * δ
```

### `DPTheory.Paper13.klDivFin_joint_same_marginal` (`theorem`, L1530)

```lean
theorem DPTheory.Paper13.klDivFin_joint_same_marginal :
∀ {α : Type u_1} {β : Type u_2} [inst : Fintype α] [inst_1 : Fintype β] (pW : α → ℝ),
  (∀ (w : α), 0 ≤ pW w) →
    ∀ (p q : α → β → ℝ),
      (DPTheory.klDivFin (fun wy => pW wy.1 * p wy.1 wy.2) fun wy => pW wy.1 * q wy.1 wy.2) =
        ∑ w, pW w * DPTheory.klDivFin (p w) (q w)
```

### `DPTheory.Paper13.klDivFin_prod_eq_sum` (`theorem`, L1545)

```lean
theorem DPTheory.Paper13.klDivFin_prod_eq_sum :
∀ {n : ℕ} {α : Type u_1} [inst : Fintype α] (p q : Fin n → α → ℝ),
  (∀ (i : Fin n) (a : α), 0 ≤ p i a) →
    (∀ (i : Fin n), ∑ a, p i a = 1) →
      (∀ (i : Fin n) (a : α), 0 ≤ q i a) →
        (∀ (i : Fin n) (a : α), q i a = 0 → p i a = 0) →
          (DPTheory.klDivFin (fun g => ∏ i, p i (g i)) fun g => ∏ i, q i (g i)) =
            ∑ i, DPTheory.klDivFin (p i) (q i)
```

### `DPTheory.Paper13.klDivFin_superadd_pair` (`theorem`, L1635)

```lean
theorem DPTheory.Paper13.klDivFin_superadd_pair :
∀ {A : Type u_1} {B : Type u_2} [inst : Fintype A] [inst_1 : Fintype B] (ν : A × B → ℝ),
  (∀ (ab : A × B), 0 ≤ ν ab) →
    ∑ ab, ν ab = 1 →
      ∀ (πA : A → ℝ),
        (∀ (a : A), 0 < πA a) →
          ∀ (πB : B → ℝ),
            (∀ (b : B), 0 < πB b) →
              have νA := fun a => ∑ b, ν (a, b);
              have νB := fun b => ∑ a, ν (a, b);
              DPTheory.klDivFin νA πA + DPTheory.klDivFin νB πB ≤
                DPTheory.klDivFin ν fun ab => πA ab.1 * πB ab.2
```

### `DPTheory.Paper13.klDivFin_superadd_prod` (`theorem`, L1708)

```lean
theorem DPTheory.Paper13.klDivFin_superadd_prod :
∀ {d : ℕ} {α : Type u_1} [inst : Fintype α] [inst_1 : DecidableEq α] (ν : (Fin d → α) → ℝ),
  (∀ (z : Fin d → α), 0 ≤ ν z) →
    ∑ z, ν z = 1 →
      ∀ (π : Fin d → α → ℝ),
        (∀ (j : Fin d) (b : α), 0 < π j b) →
          ∑ j, DPTheory.klDivFin (DPTheory.Paper13.coordMarg ν j) (π j) ≤
            DPTheory.klDivFin ν fun z => ∏ j, π j (z j)
```

### `DPTheory.Paper13.flipCoord_involutive` (`theorem`, L1786)

```lean
theorem DPTheory.Paper13.flipCoord_involutive :
∀ {d : ℕ} (j : Fin d), Function.Involutive fun θ => DPTheory.Paper13.flipCoord θ j
```

### `DPTheory.Paper13.biasedBit_pos` (`theorem`, L1798)

```lean
theorem DPTheory.Paper13.biasedBit_pos :
∀ {γ : ℝ}, |γ| < 1 / 2 → ∀ (θj z : Bool), 0 < DPTheory.Paper13.biasedBit γ θj z
```

### `DPTheory.Paper13.biasedBit_nonneg` (`theorem`, L1804)

```lean
theorem DPTheory.Paper13.biasedBit_nonneg :
∀ {γ : ℝ}, |γ| ≤ 1 / 2 → ∀ (θj z : Bool), 0 ≤ DPTheory.Paper13.biasedBit γ θj z
```

### `DPTheory.Paper13.biasedBit_sum_one` (`theorem`, L1810)

```lean
theorem DPTheory.Paper13.biasedBit_sum_one :
∀ (γ : ℝ) (θj : Bool), ∑ z, DPTheory.Paper13.biasedBit γ θj z = 1
```

### `DPTheory.Paper13.biasedProd_pos` (`theorem`, L1820)

```lean
theorem DPTheory.Paper13.biasedProd_pos :
∀ {d : ℕ} {γ : ℝ}, |γ| < 1 / 2 → ∀ (θ z : Fin d → Bool), 0 < DPTheory.Paper13.biasedProd γ θ z
```

### `DPTheory.Paper13.biasedProd_nonneg` (`theorem`, L1824)

```lean
theorem DPTheory.Paper13.biasedProd_nonneg :
∀ {d : ℕ} {γ : ℝ}, |γ| ≤ 1 / 2 → ∀ (θ z : Fin d → Bool), 0 ≤ DPTheory.Paper13.biasedProd γ θ z
```

### `DPTheory.Paper13.biasedProd_sum_one` (`theorem`, L1828)

```lean
theorem DPTheory.Paper13.biasedProd_sum_one :
∀ {d : ℕ} (γ : ℝ) (θ : Fin d → Bool), ∑ z, DPTheory.Paper13.biasedProd γ θ z = 1
```

### `DPTheory.Paper13.tvFin_bool_eq_abs` (`theorem`, L1834)

```lean
theorem DPTheory.Paper13.tvFin_bool_eq_abs :
∀ {p q : Bool → ℝ}, ∑ b, p b = 1 → ∑ b, q b = 1 → DPTheory.tvFin p q = |p true - q true|
```

### `DPTheory.Paper13.lemma3_biased_level1` (`theorem`, L1843)

```lean
theorem DPTheory.Paper13.lemma3_biased_level1 :
∀ {d : ℕ} {γ : ℝ},
  0 < γ →
    γ < 1 / 2 →
      ∀ (θ : Fin d → Bool) (f : (Fin d → Bool) → ℝ),
        (∀ (z : Fin d → Bool), 0 ≤ f z) →
          (∀ (z : Fin d → Bool), f z ≤ 1) →
            0 < ∑ z, DPTheory.Paper13.biasedProd γ θ z * f z →
              have μ := ∑ z, DPTheory.Paper13.biasedProd γ θ z * f z;
              ∑ j,
                  (∑ z, DPTheory.Paper13.biasedProd γ (DPTheory.Paper13.flipCoord θ j) z * f z -
                      μ) ^
                    2 ≤
                32 * γ ^ 2 / (1 - 4 * γ ^ 2) ^ 2 * μ ^ 2 * Real.log (1 / μ)
```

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

### `DPTheory.Paper13.embedHypercube_norm_sq` (`theorem`, L2174)

```lean
theorem DPTheory.Paper13.embedHypercube_norm_sq :
∀ {d : ℕ}, 1 ≤ d → ∀ (z : Fin d → Bool), ∑ j, DPTheory.Paper13.embedHypercube d z j ^ 2 = 1
```

### `DPTheory.Paper13.popMean_eq_expectation` (`theorem`, L2189)

```lean
theorem DPTheory.Paper13.popMean_eq_expectation :
∀ {d : ℕ} (γ : ℝ) (θ : Fin d → Bool) (j : Fin d),
  ∑ z, DPTheory.Paper13.biasedProd γ θ z * DPTheory.Paper13.embedHypercube d z j =
    DPTheory.Paper13.popMean d γ θ j
```

### `DPTheory.Paper13.paddedTranscriptLaw_nonneg` (`theorem`, L2237)

```lean
theorem DPTheory.Paper13.paddedTranscriptLaw_nonneg :
∀ {W : Type u_1} {M : Type u_2} [inst : Fintype W] [inst_1 : Fintype M] [inst_2 : DecidableEq M]
  {n k d : ℕ} (P : DPTheory.Paper13.ShuffleProtocol (Fin d → Bool) W M n k) {γ : ℝ},
  |γ| ≤ 1 / 2 →
    ∀ (θ : Fin d → Bool) (wy : W × (Fin n → Sym (Option M) k)),
      0 ≤ DPTheory.Paper13.paddedTranscriptLaw P γ θ wy
```

### `DPTheory.Paper13.paddedTranscriptLaw_sum_one` (`theorem`, L2245)

```lean
theorem DPTheory.Paper13.paddedTranscriptLaw_sum_one :
∀ {W : Type u_1} {M : Type u_2} [inst : Fintype W] [inst_1 : Fintype M] [inst_2 : DecidableEq M]
  {n k d : ℕ} (P : DPTheory.Paper13.ShuffleProtocol (Fin d → Bool) W M n k) (γ : ℝ)
  (θ : Fin d → Bool), ∑ wy, DPTheory.Paper13.paddedTranscriptLaw P γ θ wy = 1
```

### `DPTheory.Paper13.assouad_popMSE_avg_ge` (`theorem`, L2266)

```lean
theorem DPTheory.Paper13.assouad_popMSE_avg_ge :
∀ {W : Type u_1} {M : Type u_2} {ΩA : Type u_3} [inst : Fintype W] [inst_1 : Fintype M]
  [inst_2 : DecidableEq M] [inst_3 : Fintype ΩA] {n k d : ℕ},
  1 ≤ d →
    ∀ (P : DPTheory.Paper13.ShuffleProtocol (Fin d → Bool) W M n k) (coinA : PMF ΩA)
      (est : W → DPTheory.Paper13.BoundedMultiset M (n * k) → ΩA → Fin d → ℝ) {γ : ℝ},
      0 < γ →
        γ < 1 / 2 →
          1 / 2 ^ d * ∑ θ, DPTheory.Paper13.popMSE P coinA est γ θ ≥
            2 * γ ^ 2 / ↑d *
              ∑ j,
                1 / 2 ^ d *
                  ∑ θ,
                    (1 -
                      DPTheory.tvFin (DPTheory.Paper13.paddedTranscriptLaw P γ θ)
                        (DPTheory.Paper13.paddedTranscriptLaw P γ (DPTheory.Paper13.flipCoord θ j)))
```

### `DPTheory.Paper13.avg_sqrt_le_sqrt_avg` (`theorem`, L2565)

```lean
theorem DPTheory.Paper13.avg_sqrt_le_sqrt_avg :
∀ {ι : Type u_1} [inst : Fintype ι] [Nonempty ι] (a : ι → ℝ),
  (∀ (i : ι), 0 ≤ a i) → 1 / ↑(Fintype.card ι) * ∑ i, √(a i) ≤ √(1 / ↑(Fintype.card ι) * ∑ i, a i)
```

### `DPTheory.Paper13.exists_ge_of_avg_ge` (`theorem`, L2593)

```lean
theorem DPTheory.Paper13.exists_ge_of_avg_ge :
∀ {ι : Type u_1} [inst : Fintype ι] [Nonempty ι] {f : ι → ℝ} {c : ℝ},
  c ≤ 1 / ↑(Fintype.card ι) * ∑ i, f i → ∃ i, c ≤ f i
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

### `DPTheory.Paper13.hellingerSqFin_le_symm_chiSqFin` (`theorem`, L2970)

```lean
theorem DPTheory.Paper13.hellingerSqFin_le_symm_chiSqFin :
∀ {Y : Type u_1} [inst : Fintype Y] {p q : Y → ℝ},
  (∀ (y : Y), 0 ≤ p y) →
    (∀ (y : Y), 0 ≤ q y) →
      (∀ (y : Y), p y = 0 ↔ q y = 0) →
        DPTheory.hellingerSqFin p q ≤ 1 / 16 * (DPTheory.chiSqFin p q + DPTheory.chiSqFin q p)
```

### `DPTheory.Paper13.prod_le_prod_nonneg` (`theorem`, L3012)

```lean
theorem DPTheory.Paper13.prod_le_prod_nonneg :
∀ {ι : Type u_1} (s : Finset ι) (f g : ι → ℝ),
  (∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, f i ≤ g i) → ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i
```

### `DPTheory.Paper13.one_sub_prod_one_sub_le_sum` (`theorem`, L3027)

```lean
theorem DPTheory.Paper13.one_sub_prod_one_sub_le_sum :
∀ {n : ℕ} (a : Fin n → ℝ),
  (∀ (i : Fin n), 0 ≤ a i) → (∀ (i : Fin n), a i ≤ 1) → 1 - ∏ i, (1 - a i) ≤ ∑ i, a i
```

### `DPTheory.Paper13.one_sub_hellingerSqFin` (`theorem`, L3048)

```lean
theorem DPTheory.Paper13.one_sub_hellingerSqFin :
∀ {Y : Type u_1} [inst : Fintype Y] {p q : Y → ℝ},
  (∀ (y : Y), 0 ≤ p y) →
    ∑ y, p y = 1 →
      (∀ (y : Y), 0 ≤ q y) → ∑ y, q y = 1 → 1 - DPTheory.hellingerSqFin p q = ∑ y, √(p y) * √(q y)
```

### `DPTheory.Paper13.hellingerSqFin_le_one` (`theorem`, L3063)

```lean
theorem DPTheory.Paper13.hellingerSqFin_le_one :
∀ {Y : Type u_1} [inst : Fintype Y] {p q : Y → ℝ},
  (∀ (y : Y), 0 ≤ p y) →
    ∑ y, p y = 1 → (∀ (y : Y), 0 ≤ q y) → ∑ y, q y = 1 → DPTheory.hellingerSqFin p q ≤ 1
```

### `DPTheory.Paper13.hellingerSqFin_prod_le_sum` (`theorem`, L3072)

```lean
theorem DPTheory.Paper13.hellingerSqFin_prod_le_sum :
∀ {n : ℕ} {Y : Type u_1} [inst : Fintype Y] (p q : Fin n → Y → ℝ),
  (∀ (i : Fin n) (y : Y), 0 ≤ p i y) →
    (∀ (i : Fin n), ∑ y, p i y = 1) →
      (∀ (i : Fin n) (y : Y), 0 ≤ q i y) →
        (∀ (i : Fin n), ∑ y, q i y = 1) →
          (DPTheory.hellingerSqFin (fun g => ∏ i, p i (g i)) fun g => ∏ i, q i (g i)) ≤
            ∑ i, DPTheory.hellingerSqFin (p i) (q i)
```

### `DPTheory.Paper13.hellingerSqFin_joint_same_marginal` (`theorem`, L3114)

```lean
theorem DPTheory.Paper13.hellingerSqFin_joint_same_marginal :
∀ {α : Type u_1} {β : Type u_2} [inst : Fintype α] [inst_1 : Fintype β] (pW : α → ℝ),
  (∀ (w : α), 0 ≤ pW w) →
    ∀ (p q : α → β → ℝ),
      (DPTheory.hellingerSqFin (fun wy => pW wy.1 * p wy.1 wy.2) fun wy => pW wy.1 * q wy.1 wy.2) =
        ∑ w, pW w * DPTheory.hellingerSqFin (p w) (q w)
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

### `DPTheory.Paper13.empMean_variance_eq` (`theorem`, L3587)

```lean
theorem DPTheory.Paper13.empMean_variance_eq :
∀ {n d : ℕ},
  1 ≤ n →
    1 ≤ d →
      ∀ {γ : ℝ} (θ : Fin d → Bool),
        ∑ D,
            (∏ i, DPTheory.Paper13.biasedProd γ θ (D i)) *
              DPTheory.Paper13.sqL2Dist d (DPTheory.Paper13.empMean d n D)
                (DPTheory.Paper13.popMean d γ θ) =
          (1 - 4 * γ ^ 2) / ↑n
```

### `DPTheory.Paper13.l2_minkowski_weighted` (`theorem`, L3723)

```lean
theorem DPTheory.Paper13.l2_minkowski_weighted :
∀ {ι : Type u_1} [inst : Fintype ι] {d : ℕ} (w : ι → ℝ),
  (∀ (t : ι), 0 ≤ w t) →
    ∀ (A B : ι → Fin d → ℝ) (c : Fin d → ℝ),
      √(∑ t, w t * DPTheory.Paper13.sqL2Dist d (A t) c) ≤
        √(∑ t, w t * DPTheory.Paper13.sqL2Dist d (A t) (B t)) +
          √(∑ t, w t * DPTheory.Paper13.sqL2Dist d (B t) c)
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

### `DPTheory.Paper13.cor_1_optimal_message_bound_pop_no_delta` (`theorem`, L4107)

```lean
theorem DPTheory.Paper13.cor_1_optimal_message_bound_pop_no_delta :
∀ {W : Type u_1} {M : Type u_2} {ΩA : Type u_3} [inst : Fintype W] [inst_1 : Fintype M]
  [inst_2 : DecidableEq M] [inst_3 : Fintype ΩA] {n k d : ℕ},
  2 ≤ n →
    1 ≤ d →
      1 ≤ k →
        ∀ (P : DPTheory.Paper13.ShuffleProtocol (Fin d → Bool) W M n k) (coinA : PMF ΩA)
          (est : W → DPTheory.Paper13.BoundedMultiset M (n * k) → ΩA → Fin d → ℝ) {ε δ C : ℝ},
          0 < ε →
            ε ≤ 1 →
              δ ≤ 1 / (8 * ↑n) →
                1 ≤ C →
                  P.IsShuffleDP ε δ →
                    200 * C ≤ ↑n →
                      ↑d ≤ 1 / (200 * C) * (↑n ^ 2 * ε ^ 2) →
                        (∀ (γ : ℝ),
                            0 < γ →
                              γ < 1 / 2 →
                                ∀ (θ : Fin d → Bool),
                                  DPTheory.Paper13.popMSE P coinA est γ θ ≤
                                    C * (1 / ↑n + ↑d / (↑n ^ 2 * ε ^ 2))) →
                          1 / (2048 * C) * (min (↑n * ε ^ 2) ↑d / Real.log (Real.exp 1 * ↑n)) ≤ ↑k
```

### `DPTheory.Paper13.cor_1_optimal_message_bound_emp` (`theorem`, L4201)

```lean
theorem DPTheory.Paper13.cor_1_optimal_message_bound_emp :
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
                          (∀ (D : Fin n → Fin d → Bool),
                              DPTheory.Paper13.empMSE P coinA est D ≤
                                C * (↑d * Real.log (1 / δ) / (↑n ^ 2 * ε ^ 2))) →
                            1 / (800 * C) *
                                (min (↑n * ε ^ 2 / Real.log (1 / δ)) ↑d /
                                  Real.log (Real.exp 1 * ↑n)) ≤
                              ↑k
```

### `DPTheory.Paper13.cor_1_optimal_message_bound_emp_no_delta` (`theorem`, L4297)

```lean
theorem DPTheory.Paper13.cor_1_optimal_message_bound_emp_no_delta :
∀ {W : Type u_1} {M : Type u_2} {ΩA : Type u_3} [inst : Fintype W] [inst_1 : Fintype M]
  [inst_2 : DecidableEq M] [inst_3 : Fintype ΩA] {n k d : ℕ},
  2 ≤ n →
    1 ≤ d →
      1 ≤ k →
        ∀ (P : DPTheory.Paper13.ShuffleProtocol (Fin d → Bool) W M n k) (coinA : PMF ΩA)
          (est : W → DPTheory.Paper13.BoundedMultiset M (n * k) → ΩA → Fin d → ℝ) {ε δ C : ℝ},
          0 < ε →
            ε ≤ 1 →
              δ ≤ 1 / (8 * ↑n) →
                1 ≤ C →
                  P.IsShuffleDP ε δ →
                    200 * C ≤ ↑n →
                      ↑d ≤ 1 / (200 * C) * (↑n ^ 2 * ε ^ 2) →
                        (∀ (D : Fin n → Fin d → Bool),
                            DPTheory.Paper13.empMSE P coinA est D ≤ C * (↑d / (↑n ^ 2 * ε ^ 2))) →
                          1 / (800 * C) * (min (↑n * ε ^ 2) ↑d / Real.log (Real.exp 1 * ↑n)) ≤ ↑k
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

### `DPTheory.Paper13.bernBit_nonneg` (`theorem`, L4467)

```lean
theorem DPTheory.Paper13.bernBit_nonneg :
∀ {p : ℝ}, 0 ≤ p → p ≤ 1 → ∀ (b : Bool), 0 ≤ DPTheory.Paper13.bernBit p b
```

### `DPTheory.Paper13.bernBit_sum_one` (`theorem`, L4470)

```lean
theorem DPTheory.Paper13.bernBit_sum_one :
∀ (p : ℝ), ∑ b, DPTheory.Paper13.bernBit p b = 1
```

### `DPTheory.Paper13.hoeffding_mgf_bernoulli` (`theorem`, L4473)

```lean
theorem DPTheory.Paper13.hoeffding_mgf_bernoulli :
∀ {p : ℝ},
  0 ≤ p →
    p ≤ 1 →
      ∀ (t : ℝ), p * Real.exp (t * (1 - p)) + (1 - p) * Real.exp (-t * p) ≤ Real.exp (t ^ 2 / 8)
```

### `DPTheory.Paper13.hoeffding_bernoulli_upper` (`theorem`, L4567)

```lean
theorem DPTheory.Paper13.hoeffding_bernoulli_upper :
∀ {n : ℕ} {p u : ℝ},
  0 ≤ p →
    p ≤ 1 →
      0 ≤ u →
        (∑ x,
            if ↑n * (p + u) ≤ ∑ i, if x i = true then 1 else 0 then
              ∏ i, DPTheory.Paper13.bernBit p (x i)
            else 0) ≤
          Real.exp (-2 * ↑n * u ^ 2)
```

### `DPTheory.Paper13.hoeffding_bernoulli_lower` (`theorem`, L4651)

```lean
theorem DPTheory.Paper13.hoeffding_bernoulli_lower :
∀ {n : ℕ} {p u : ℝ},
  0 ≤ p →
    p ≤ 1 →
      0 ≤ u →
        (∑ x,
            if (∑ i, if x i = true then 1 else 0) ≤ ↑n * (p - u) then
              ∏ i, DPTheory.Paper13.bernBit p (x i)
            else 0) ≤
          Real.exp (-2 * ↑n * u ^ 2)
```

### `DPTheory.Paper13.unifCube_pos` (`theorem`, L4703)

```lean
theorem DPTheory.Paper13.unifCube_pos :
∀ (D : ℕ) (z : Fin D → Bool), 0 < DPTheory.Paper13.unifCube D z
```

### `DPTheory.Paper13.unifCube_eq_prod` (`theorem`, L4706)

```lean
theorem DPTheory.Paper13.unifCube_eq_prod :
∀ (D : ℕ) (z : Fin D → Bool), DPTheory.Paper13.unifCube D z = ∏ _j, 1 / 2
```

### `DPTheory.Paper13.unifCube_sum_one` (`theorem`, L4711)

```lean
theorem DPTheory.Paper13.unifCube_sum_one :
∀ (D : ℕ), ∑ z, DPTheory.Paper13.unifCube D z = 1
```

### `DPTheory.Paper13.selBit_nonneg` (`theorem`, L4730)

```lean
theorem DPTheory.Paper13.selBit_nonneg :
∀ {D : ℕ} {α : ℝ},
  0 ≤ α → α ≤ 1 / 2 → ∀ (j r : Fin D) (b : Bool), 0 ≤ DPTheory.Paper13.selBit α j r b
```

### `DPTheory.Paper13.selBit_sum_one` (`theorem`, L4737)

```lean
theorem DPTheory.Paper13.selBit_sum_one :
∀ {D : ℕ} (α : ℝ) (j r : Fin D), ∑ b, DPTheory.Paper13.selBit α j r b = 1
```

### `DPTheory.Paper13.selProd_nonneg` (`theorem`, L4743)

```lean
theorem DPTheory.Paper13.selProd_nonneg :
∀ {D : ℕ} {α : ℝ},
  0 ≤ α → α ≤ 1 / 2 → ∀ (j : Fin D) (z : Fin D → Bool), 0 ≤ DPTheory.Paper13.selProd D α j z
```

### `DPTheory.Paper13.selProd_sum_one` (`theorem`, L4747)

```lean
theorem DPTheory.Paper13.selProd_sum_one :
∀ (D : ℕ) (α : ℝ) (j : Fin D), ∑ z, DPTheory.Paper13.selProd D α j z = 1
```

### `DPTheory.Paper13.selProd_sub_unifCube` (`theorem`, L4753)

```lean
theorem DPTheory.Paper13.selProd_sub_unifCube :
∀ (D : ℕ) (α : ℝ) (j : Fin D) (z : Fin D → Bool),
  DPTheory.Paper13.selProd D α j z - DPTheory.Paper13.unifCube D z =
    2 * α * DPTheory.signBool (z j) * DPTheory.Paper13.unifCube D z
```

### `DPTheory.Paper13.prop_1_unbiased_level1` (`theorem`, L4767)

```lean
theorem DPTheory.Paper13.prop_1_unbiased_level1 :
∀ {D : ℕ} (f : (Fin D → Bool) → ℝ),
  (∀ (z : Fin D → Bool), 0 ≤ f z) →
    (∀ (z : Fin D → Bool), f z ≤ 1) →
      0 < ∑ z, DPTheory.Paper13.unifCube D z * f z →
        have μ := ∑ z, DPTheory.Paper13.unifCube D z * f z;
        ∑ j, DPTheory.Paper13.fourierLevel1 D f j ^ 2 ≤ 2 * μ ^ 2 * Real.log (1 / μ)
```

### `DPTheory.Paper13.prop_1_selection_chi2` (`theorem`, L4851)

```lean
theorem DPTheory.Paper13.prop_1_selection_chi2 :
∀ {D : ℕ} {Y : Type u_1} [inst : Fintype Y] {Γ α : ℝ},
  1 ≤ Γ →
    0 ≤ α →
      α ≤ 1 / 2 →
        ∀ (q : Y → ℝ),
          (∀ (y : Y), 0 ≤ q y) →
            ∑ y, q y = 1 →
              ∀ (μ : (Fin D → Bool) → Y → ℝ),
                (∀ (z : Fin D → Bool) (y : Y), 0 ≤ μ z y) →
                  (∀ (z : Fin D → Bool), ∑ y, μ z y = 1) →
                    (∀ (z : Fin D → Bool) (y : Y), μ z y ≤ (Γ + 1) * q y) →
                      have M0 := fun y => ∑ z, DPTheory.Paper13.unifCube D z * μ z y;
                      have Mj := fun j y => ∑ z, DPTheory.Paper13.selProd D α j z * μ z y;
                      ∑ j, DPTheory.chiSqFin (Mj j) M0 ≤ 8 * α ^ 2 * Real.log (Γ + 1)
```

### `DPTheory.Paper13.selection_ident_prob_le` (`theorem`, L4942)

```lean
theorem DPTheory.Paper13.selection_ident_prob_le :
∀ {W : Type u_1} {M : Type u_2} {ΩA : Type u_3} [inst : Fintype W] [inst_1 : Fintype M]
  [inst_2 : DecidableEq M] [inst_3 : Fintype ΩA] {n k D : ℕ},
  2 ≤ n →
    1 ≤ D →
      1 ≤ k →
        ∀ (P : DPTheory.Paper13.ShuffleProtocol (Fin D → Bool) W M n k) (coinA : PMF ΩA)
          (sel : W → DPTheory.Paper13.BoundedMultiset M (n * k) → ΩA → Fin D) {ε δ α : ℝ},
          P.IsShuffleDP ε δ →
            0 ≤ α →
              α ≤ 1 / 2 →
                have L := ε + ↑k * Real.log (Real.exp 1 * ↑n);
                (1 / ↑D *
                    ∑ jStar,
                      ∑ Dset,
                        (∏ i, DPTheory.Paper13.selProd D α jStar (Dset i)) *
                          ∑ wh,
                            DPTheory.Paper13.pmfReal (P.shuffleViewPMF Dset) wh *
                              ∑ ω,
                                if sel wh.1 wh.2 ω = jStar then DPTheory.Paper13.pmfReal coinA ω
                                else 0) ≤
                  1 / ↑D + 2 * ↑n * δ + 2 * α * √(↑n * L / ↑D)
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

### `DPTheory.Paper13.rem_2_selection_boundary_ties` (`theorem`, L5764)

```lean
theorem DPTheory.Paper13.rem_2_selection_boundary_ties :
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
                α < 1 / 2 →
                  (∀ (η : ℝ),
                      0 < η →
                        α + η ≤ 1 / 2 →
                          ∀ (jStar : Fin D),
                            2 / 3 ≤
                              ∑ Dset,
                                (∏ i, DPTheory.Paper13.selProd D (α + η) jStar (Dset i)) *
                                  ∑ wh,
                                    DPTheory.Paper13.pmfReal (P.shuffleViewPMF Dset) wh *
                                      ∑ ω,
                                        if sel wh.1 wh.2 ω = jStar then
                                          DPTheory.Paper13.pmfReal coinA ω
                                        else 0) →
                    have L := ε + ↑k * Real.log (Real.exp 1 * ↑n);
                    25 / 1024 * ↑D ≤ ↑n * α ^ 2 * L ∧ ↑D / 41 < ↑n * α ^ 2 * L
```

### `DPTheory.Paper13.cor_4_selection_emp_at_D_eq_n_sq` (`theorem`, L5824)

```lean
theorem DPTheory.Paper13.cor_4_selection_emp_at_D_eq_n_sq :
∀ {W : Type u_1} {M : Type u_2} {ΩA : Type u_3} [inst : Fintype W] [inst_1 : Fintype M]
  [inst_2 : DecidableEq M] [inst_3 : Fintype ΩA] {n k : ℕ},
  4 ≤ n →
    1 ≤ k →
      ∀ (P : DPTheory.Paper13.ShuffleProtocol (Fin (n * n) → Bool) W M n k) (coinA : PMF ΩA)
        (sel : W → DPTheory.Paper13.BoundedMultiset M (n * k) → ΩA → Fin (n * n)) {ε δ : ℝ},
        P.IsShuffleDP ε δ →
          δ ≤ 1 / (16 * ↑n) →
            √(8 * Real.log (6 * ↑(n * n)) / ↑n) ≤ 1 / 4 →
              (∀ (Dset : Fin n → Fin (n * n) → Bool),
                  2 / 3 ≤
                    ∑ wh,
                      DPTheory.Paper13.pmfReal (P.shuffleViewPMF Dset) wh *
                        ∑ ω,
                          if
                              ∀ (j : Fin (n * n)),
                                DPTheory.Paper13.empAttrMean Dset j -
                                    DPTheory.Paper13.empAttrMean Dset (sel wh.1 wh.2 ω) ≤
                                  1 / 4 / 2 then
                            DPTheory.Paper13.pmfReal coinA ω
                          else 0) →
                25 / 64 * ↑n ≤ ε + ↑k * Real.log (Real.exp 1 * ↑n)
```

### `DPTheory.Paper13.walshChar_eq_if_parityBit` (`theorem`, L5859)

```lean
theorem DPTheory.Paper13.walshChar_eq_if_parityBit :
∀ {d : ℕ} (s a : Fin d → Bool),
  DPTheory.Paper13.walshChar s a = if DPTheory.Paper13.parityBit a s = true then -1 else 1
```

### `DPTheory.Paper13.walshChar_orthog` (`theorem`, L5876)

```lean
theorem DPTheory.Paper13.walshChar_orthog :
∀ {d : ℕ} (a b : Fin d → Bool),
  ∑ s, DPTheory.Paper13.walshChar s a * DPTheory.Paper13.walshChar s b = if a = b then 2 ^ d else 0
```

### `DPTheory.Paper13.parseval_boolean_cube` (`theorem`, L5899)

```lean
theorem DPTheory.Paper13.parseval_boolean_cube :
∀ {d : ℕ} (f : (Fin d → Bool) → ℝ),
  ∑ s, (1 / 2 ^ d * ∑ a, DPTheory.Paper13.walshChar s a * f a) ^ 2 = 1 / 2 ^ d * ∑ a, f a ^ 2
```

### `DPTheory.Paper13.parity_chi2_contraction` (`theorem`, L5942)

```lean
theorem DPTheory.Paper13.parity_chi2_contraction :
∀ {d : ℕ} {Y : Type u_1} [inst : Fintype Y] {Γ : ℝ},
  0 ≤ Γ →
    ∀ (q : Y → ℝ),
      (∀ (y : Y), 0 ≤ q y) →
        ∑ y, q y = 1 →
          ∀ (μ : (Fin d → Bool) × Bool → Y → ℝ),
            (∀ (x : (Fin d → Bool) × Bool) (y : Y), 0 ≤ μ x y) →
              (∀ (x : (Fin d → Bool) × Bool) (y : Y), μ x y ≤ (Γ + 1) * q y) →
                have M_s := fun s y => 1 / 2 ^ d * ∑ a, μ (a, DPTheory.Paper13.parityBit a s) y;
                have M_null := fun y => 1 / 2 ^ d * ∑ a, (μ (a, false) y + μ (a, true) y) / 2;
                ∑ s, DPTheory.chiSqFin (M_s s) M_null ≤ (Γ + 1) / 2
```

### `DPTheory.Paper13.paritySampleDist_nonneg` (`theorem`, L6025)

```lean
theorem DPTheory.Paper13.paritySampleDist_nonneg :
∀ (d : ℕ) (s : Fin d → Bool) (x : (Fin d → Bool) × Bool),
  0 ≤ DPTheory.Paper13.paritySampleDist d s x
```

### `DPTheory.Paper13.paritySampleDist_sum_one` (`theorem`, L6029)

```lean
theorem DPTheory.Paper13.paritySampleDist_sum_one :
∀ (d : ℕ) (s : Fin d → Bool), ∑ x, DPTheory.Paper13.paritySampleDist d s x = 1
```

### `DPTheory.Paper13.parityNullDist_pos` (`theorem`, L6040)

```lean
theorem DPTheory.Paper13.parityNullDist_pos :
∀ (d : ℕ) (x : (Fin d → Bool) × Bool), 0 < DPTheory.Paper13.parityNullDist d x
```

### `DPTheory.Paper13.parityNullDist_sum_one` (`theorem`, L6044)

```lean
theorem DPTheory.Paper13.parityNullDist_sum_one :
∀ (d : ℕ), ∑ x, DPTheory.Paper13.parityNullDist d x = 1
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

### `DPTheory.Paper13.estMSEAtENN_pushforward` (`theorem`, L6562)

```lean
theorem DPTheory.Paper13.estMSEAtENN_pushforward :
∀ {W : Type u_1} {M : Type u_2} {ΩA : Type u_3} [inst : Fintype W] [inst_1 : Fintype M]
  [inst_2 : DecidableEq M] [inst_3 : MeasurableSpace ΩA] {n k d : ℕ}
  (P : DPTheory.Paper13.ShuffleProtocol (Fin d → Bool) W M n k) (μA : MeasureTheory.Measure ΩA)
  [MeasureTheory.IsProbabilityMeasure μA]
  (est : W → DPTheory.Paper13.BoundedMultiset M (n * k) → ΩA → Fin d → ℝ),
  (∀ (w : W) (h : DPTheory.Paper13.BoundedMultiset M (n * k)), Measurable (est w h)) →
    ∀ (D : Fin n → Fin d → Bool) (v : Fin d → ℝ),
      (∀ (w : W) (h : DPTheory.Paper13.BoundedMultiset M (n * k)),
          MeasureTheory.IsProbabilityMeasure (MeasureTheory.Measure.map (est w h) μA)) ∧
        DPTheory.Paper13.estMSEAtENN P (fun w h => MeasureTheory.Measure.map (est w h) μA) D v =
          ∑ wh,
            (P.shuffleViewPMF D) wh *
              ∫⁻ (ω : ΩA), ENNReal.ofReal (DPTheory.Paper13.sqL2Dist d (est wh.1 wh.2 ω) v) ∂μA
```

### `DPTheory.Paper13.sqL2Dist_barycenter_le_lintegral` (`theorem`, L6587)

```lean
theorem DPTheory.Paper13.sqL2Dist_barycenter_le_lintegral :
∀ {d : ℕ} (μ : MeasureTheory.Measure (Fin d → ℝ)) [MeasureTheory.IsProbabilityMeasure μ]
  (v : Fin d → ℝ),
  ENNReal.ofReal (DPTheory.Paper13.sqL2Dist d (fun j => ∫ (u : Fin d → ℝ), u j ∂μ) v) ≤
    ∫⁻ (u : Fin d → ℝ), ENNReal.ofReal (DPTheory.Paper13.sqL2Dist d u v) ∂μ
```

### `DPTheory.Paper13.estMSEAtENN_barycenter_le` (`theorem`, L6679)

```lean
theorem DPTheory.Paper13.estMSEAtENN_barycenter_le :
∀ {W : Type u_1} {M : Type u_2} [inst : Fintype W] [inst_1 : Fintype M] [inst_2 : DecidableEq M]
  {n k d : ℕ} (P : DPTheory.Paper13.ShuffleProtocol (Fin d → Bool) W M n k)
  (A : W → DPTheory.Paper13.BoundedMultiset M (n * k) → MeasureTheory.Measure (Fin d → ℝ))
  [∀ (w : W) (h : DPTheory.Paper13.BoundedMultiset M (n * k)),
      MeasureTheory.IsProbabilityMeasure (A w h)]
  (D : Fin n → Fin d → Bool) (v : Fin d → ℝ),
  ENNReal.ofReal
      (DPTheory.Paper13.estMSEAt P (PMF.pure ()) (fun w h x => DPTheory.Paper13.barycenterEst A w h)
        D v) ≤
    DPTheory.Paper13.estMSEAtENN P A D v
```

### `DPTheory.Paper13.popMSEENN_barycenter_le` (`theorem`, L6702)

```lean
theorem DPTheory.Paper13.popMSEENN_barycenter_le :
∀ {W : Type u_1} {M : Type u_2} [inst : Fintype W] [inst_1 : Fintype M] [inst_2 : DecidableEq M]
  {n k d : ℕ} (P : DPTheory.Paper13.ShuffleProtocol (Fin d → Bool) W M n k)
  (A : W → DPTheory.Paper13.BoundedMultiset M (n * k) → MeasureTheory.Measure (Fin d → ℝ))
  [∀ (w : W) (h : DPTheory.Paper13.BoundedMultiset M (n * k)),
      MeasureTheory.IsProbabilityMeasure (A w h)]
  {γ : ℝ},
  |γ| ≤ 1 / 2 →
    ∀ (θ : Fin d → Bool),
      ENNReal.ofReal
          (DPTheory.Paper13.popMSE P (PMF.pure ())
            (fun w h x => DPTheory.Paper13.barycenterEst A w h) γ θ) ≤
        DPTheory.Paper13.popMSEENN P A γ θ
```

### `DPTheory.Paper13.empMSEENN_barycenter_le` (`theorem`, L6724)

```lean
theorem DPTheory.Paper13.empMSEENN_barycenter_le :
∀ {W : Type u_1} {M : Type u_2} [inst : Fintype W] [inst_1 : Fintype M] [inst_2 : DecidableEq M]
  {n k d : ℕ} (P : DPTheory.Paper13.ShuffleProtocol (Fin d → Bool) W M n k)
  (A : W → DPTheory.Paper13.BoundedMultiset M (n * k) → MeasureTheory.Measure (Fin d → ℝ))
  [∀ (w : W) (h : DPTheory.Paper13.BoundedMultiset M (n * k)),
      MeasureTheory.IsProbabilityMeasure (A w h)]
  (D : Fin n → Fin d → Bool),
  ENNReal.ofReal
      (DPTheory.Paper13.empMSE P (PMF.pure ()) (fun w h x => DPTheory.Paper13.barycenterEst A w h)
        D) ≤
    DPTheory.Paper13.empMSEENN P A D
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

### `DPTheory.Paper13.cor_1_optimal_message_bound_pop_no_delta_arbitrary_analyzer` (`theorem`, L6840)

```lean
theorem DPTheory.Paper13.cor_1_optimal_message_bound_pop_no_delta_arbitrary_analyzer :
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
              δ ≤ 1 / (8 * ↑n) →
                1 ≤ C →
                  P.IsShuffleDP ε δ →
                    200 * C ≤ ↑n →
                      ↑d ≤ 1 / (200 * C) * (↑n ^ 2 * ε ^ 2) →
                        (∀ (γ : ℝ),
                            0 < γ →
                              γ < 1 / 2 →
                                ∀ (θ : Fin d → Bool),
                                  DPTheory.Paper13.popMSEENN P A γ θ ≤
                                    ENNReal.ofReal (C * (1 / ↑n + ↑d / (↑n ^ 2 * ε ^ 2)))) →
                          1 / (2048 * C) * (min (↑n * ε ^ 2) ↑d / Real.log (Real.exp 1 * ↑n)) ≤ ↑k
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

### `DPTheory.Paper13.cor_1_optimal_message_bound_emp_no_delta_arbitrary_analyzer` (`theorem`, L6889)

```lean
theorem DPTheory.Paper13.cor_1_optimal_message_bound_emp_no_delta_arbitrary_analyzer :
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
              δ ≤ 1 / (8 * ↑n) →
                1 ≤ C →
                  P.IsShuffleDP ε δ →
                    200 * C ≤ ↑n →
                      ↑d ≤ 1 / (200 * C) * (↑n ^ 2 * ε ^ 2) →
                        (∀ (D : Fin n → Fin d → Bool),
                            DPTheory.Paper13.empMSEENN P A D ≤
                              ENNReal.ofReal (C * (↑d / (↑n ^ 2 * ε ^ 2)))) →
                          1 / (800 * C) * (min (↑n * ε ^ 2) ↑d / Real.log (Real.exp 1 * ↑n)) ≤ ↑k
```

### `DPTheory.Paper13.pmfReal_pmfPiFintype_apply` (`theorem`, L6924)

```lean
theorem DPTheory.Paper13.pmfReal_pmfPiFintype_apply :
∀ {ι : Type u_1} {β : Type u_2} [inst : Fintype ι] [inst_1 : DecidableEq ι] [inst_2 : Fintype β]
  (K : ι → PMF β) (f : ι → β),
  DPTheory.Paper13.pmfReal (DPTheory.Paper13.pmfPiFintype K) f =
    ∏ v, DPTheory.Paper13.pmfReal (K v) (f v)
```

### `DPTheory.Paper13.sum_pmfReal_pmfPiFintype_eval` (`theorem`, L6931)

```lean
theorem DPTheory.Paper13.sum_pmfReal_pmfPiFintype_eval :
∀ {ι : Type u_1} {β : Type u_2} [inst : Fintype ι] [inst_1 : DecidableEq ι] [inst_2 : Fintype β]
  (K : ι → PMF β) (v : ι) (h : β → ℝ),
  ∑ tbl, DPTheory.Paper13.pmfReal (DPTheory.Paper13.pmfPiFintype K) tbl * h (tbl v) =
    ∑ b, DPTheory.Paper13.pmfReal (K v) b * h b
```

### `DPTheory.Paper13.exists_finite_seed_realizing_kernel` (`theorem`, L6956)

```lean
theorem DPTheory.Paper13.exists_finite_seed_realizing_kernel :
∀ {V : Type u_1} {β : Type u_2} [inst : Fintype V] [inst_1 : DecidableEq V] [inst_2 : Fintype β]
  (K : V → PMF β) (v : V) (Q : β → Prop) [inst_3 : DecidablePred Q],
  (∑ tbl, if Q (tbl v) then DPTheory.Paper13.pmfReal (DPTheory.Paper13.pmfPiFintype K) tbl else 0) =
    ∑ b, if Q b then DPTheory.Paper13.pmfReal (K v) b else 0
```

### `DPTheory.Paper13.pmfReal_pushforwardPMF` (`theorem`, L6996)

```lean
theorem DPTheory.Paper13.pmfReal_pushforwardPMF :
∀ {ΩA : Type u_1} {β : Type u_2} [inst : MeasurableSpace ΩA] [inst_1 : Fintype β]
  [inst_2 : MeasurableSpace β] [inst_3 : DiscreteMeasurableSpace β] (μA : MeasureTheory.Measure ΩA)
  [inst_4 : MeasureTheory.IsProbabilityMeasure μA] (f : ΩA → β) (hf : Measurable f) (b : β),
  DPTheory.Paper13.pmfReal (DPTheory.Paper13.pushforwardPMF μA f hf) b = (μA (f ⁻¹' {b})).toReal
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

### `DPTheory.Paper13.ikosShares_sum` (`theorem`, L7179)

```lean
theorem DPTheory.Paper13.ikosShares_sum :
∀ (k : ℕ) (hk : 1 ≤ k) (p : ℕ) (y : ZMod p) (r : Fin (k - 1) → ZMod p),
  ∑ j, DPTheory.Paper13.ikosShares k hk p y r j = y
```

### `DPTheory.Paper13.ikosShares_injective` (`theorem`, L7207)

```lean
theorem DPTheory.Paper13.ikosShares_injective :
∀ (k : ℕ) (hk : 1 ≤ k) (p : ℕ) (y : ZMod p),
  Function.Injective (DPTheory.Paper13.ikosShares k hk p y)
```

### `DPTheory.Paper13.exists_ikosShares_of_sum_eq` (`theorem`, L7214)

```lean
theorem DPTheory.Paper13.exists_ikosShares_of_sum_eq :
∀ (k : ℕ) (hk : 1 ≤ k) (p : ℕ) (y : ZMod p) (z : Fin k → ZMod p),
  ∑ j, z j = y → ∃ r, DPTheory.Paper13.ikosShares k hk p y r = z
```

### `DPTheory.Paper13.pmfReal_ikosShareTuplePMF` (`theorem`, L7246)

```lean
theorem DPTheory.Paper13.pmfReal_ikosShareTuplePMF :
∀ (k : ℕ) (hk : 1 ≤ k) (p : ℕ) [inst : NeZero p] (y : ZMod p) (z : Fin k → ZMod p),
  DPTheory.Paper13.pmfReal (DPTheory.Paper13.ikosShareTuplePMF k hk p y) z =
    if ∑ j, z j = y then 1 / ↑p ^ (k - 1) else 0
```

### `DPTheory.Paper13.ikos_p_bounds` (`theorem`, L7293)

```lean
theorem DPTheory.Paper13.ikos_p_bounds :
∀ {n k : ℕ},
  3 ≤ n →
    100 ≤ k →
      have p := ⌊(19 * ↑n / 20) ^ k⌋₊;
      4 ≤ p ∧ 1 / 2 * (19 * ↑n / 20) ^ k ≤ ↑p ∧ ↑p ≤ (19 * ↑n / 20) ^ k
```

### `DPTheory.Paper13.twenty_e_div_57_lt_exp_neg` (`theorem`, L7314)

```lean
theorem DPTheory.Paper13.twenty_e_div_57_lt_exp_neg :
20 * Real.exp 1 / 57 < Real.exp (-(1 / 22))
```

### `DPTheory.Paper13.ikos_subset_sum_zero_prob_le` (`theorem`, L7323)

```lean
theorem DPTheory.Paper13.ikos_subset_sum_zero_prob_le :
∀ {m k p : ℕ} (hk : 1 ≤ k) [inst : NeZero p] (y : Fin m → ZMod p),
  (∀ (i : Fin m), y i ≠ 0) →
    ∀ (S : Finset (Fin m × Fin k)),
      S.card = k →
        (∑ z,
            if ∑ idx ∈ S, z idx.1 idx.2 = 0 then
              DPTheory.Paper13.pmfReal
                (DPTheory.Paper13.pmfPi fun i => DPTheory.Paper13.ikosShareTuplePMF k hk p (y i)) z
            else 0) ≤
          1 / ↑p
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

### `DPTheory.Paper13.pmfReal_binHalfPMF` (`theorem`, L7916)

```lean
theorem DPTheory.Paper13.pmfReal_binHalfPMF :
∀ (n : ℕ) (r : Fin (n + 1)),
  DPTheory.Paper13.pmfReal (DPTheory.Paper13.binHalfPMF n) r = ↑(n.choose ↑r) / 2 ^ n
```

### `DPTheory.Paper13.binomial_half_approxDP` (`theorem`, L7967)

```lean
theorem DPTheory.Paper13.binomial_half_approxDP :
∀ {X : Type u_1} {adj : X → X → Prop} {n : ℕ} (f : X → ℕ),
  (∀ (x₁ x₂ : X), adj x₁ x₂ → f x₁ ≤ f x₂ + 1 ∧ f x₂ ≤ f x₁ + 1) →
    ∀ {ε : ℝ},
      0 < ε →
        4 / (Real.exp ε - 1) ≤ ↑n →
          have cε := (Real.exp ε - 1) / (2 * (Real.exp ε + 1));
          have M := fun x =>
            (PMF.map (fun r => f x + ↑r) (DPTheory.Paper13.binHalfPMF n)).toMeasure;
          DPTheory.ProbApproxDP M adj ε (Real.exp (-cε ^ 2 * ↑n / 2))
```

### `DPTheory.Paper13.probApproxDP_of_tvFin_close` (`theorem`, L8274)

```lean
theorem DPTheory.Paper13.probApproxDP_of_tvFin_close :
∀ {X : Type u_1} {Y : Type u_2} [inst : Fintype Y] [DecidableEq Y] [inst_2 : MeasurableSpace Y]
  [DiscreteMeasurableSpace Y] {adj : X → X → Prop} {P Q : X → PMF Y} {ε δ₀ η : ℝ},
  0 ≤ δ₀ →
    0 ≤ η →
      DPTheory.ProbApproxDP (fun x => (Q x).toMeasure) adj ε δ₀ →
        (∀ (x : X),
            DPTheory.tvFin (DPTheory.Paper13.pmfReal (P x)) (DPTheory.Paper13.pmfReal (Q x)) ≤ η) →
          DPTheory.ProbApproxDP (fun x => (P x).toMeasure) adj ε (δ₀ + (1 + Real.exp ε) * η)
```

### `DPTheory.Paper13.rem_asymmetric_2msg_extreme` (`theorem`, L8342)

```lean
theorem DPTheory.Paper13.rem_asymmetric_2msg_extreme :
∀ {m : ℕ},
  1 ≤ m →
    ∀ {ε : ℝ},
      0 < ε →
        8 / (Real.exp ε - 1) ≤ ↑(2 * m) →
          have cε := (Real.exp ε - 1) / (2 * (Real.exp ε + 1));
          (DPTheory.Paper13.asymTwoMsgProtocol m).IsShuffleDP ε
              (Real.exp (-cε ^ 2 * ↑(2 * m) / 4)) ∧
            ∀ (ε' δ' : ℝ), δ' < 1 → ¬(DPTheory.Paper13.asymTwoMsgRestricted m).IsShuffleDP ε' δ'
```

### `DPTheory.Paper13.eChar_zero` (`theorem`, L8744)

```lean
theorem DPTheory.Paper13.eChar_zero :
∀ (p : ℕ), DPTheory.Paper13.eChar p 0 = 1
```

### `DPTheory.Paper13.norm_eChar` (`theorem`, L8747)

```lean
theorem DPTheory.Paper13.norm_eChar :
∀ (p : ℕ) (t : ZMod p), ‖DPTheory.Paper13.eChar p t‖ = 1
```

### `DPTheory.Paper13.eChar_add` (`theorem`, L8752)

```lean
theorem DPTheory.Paper13.eChar_add :
∀ (p : ℕ) [NeZero p] (u v : ZMod p),
  DPTheory.Paper13.eChar p (u + v) = DPTheory.Paper13.eChar p u * DPTheory.Paper13.eChar p v
```

### `DPTheory.Paper13.eChar_sum` (`theorem`, L8779)

```lean
theorem DPTheory.Paper13.eChar_sum :
∀ {ι : Type u_1} (s : Finset ι) (p : ℕ) [NeZero p] (f : ι → ZMod p),
  DPTheory.Paper13.eChar p (∑ i ∈ s, f i) = ∏ i ∈ s, DPTheory.Paper13.eChar p (f i)
```

### `DPTheory.Paper13.star_eChar` (`theorem`, L8787)

```lean
theorem DPTheory.Paper13.star_eChar :
∀ (p : ℕ) [NeZero p] (t : ZMod p), star (DPTheory.Paper13.eChar p t) = DPTheory.Paper13.eChar p (-t)
```

### `DPTheory.Paper13.eChar_ne_one` (`theorem`, L8799)

```lean
theorem DPTheory.Paper13.eChar_ne_one :
∀ (p : ℕ) [NeZero p] {c : ZMod p}, c ≠ 0 → DPTheory.Paper13.eChar p c ≠ 1
```

### `DPTheory.Paper13.sum_eChar_mul` (`theorem`, L8835)

```lean
theorem DPTheory.Paper13.sum_eChar_mul :
∀ (p : ℕ) [inst : NeZero p] (c : ZMod p),
  ∑ t, DPTheory.Paper13.eChar p (c * t) = if c = 0 then ↑p else 0
```

### `DPTheory.Paper13.parseval_zmod` (`theorem`, L8861)

```lean
theorem DPTheory.Paper13.parseval_zmod :
∀ {N p : ℕ} [inst : NeZero p] (f : (Fin N → ZMod p) → ℝ),
  ∑ a, ‖DPTheory.Paper13.zmodFourier f a‖ ^ 2 = ↑p ^ N * ∑ w, f w ^ 2
```

### `DPTheory.Paper13.zmodFourier_ikosShareTuplePMF` (`theorem`, L8938)

```lean
theorem DPTheory.Paper13.zmodFourier_ikosShareTuplePMF :
∀ {m p : ℕ} (hm : 1 ≤ m) [inst : NeZero p] (y : ZMod p) (b : Fin m → ZMod p),
  DPTheory.Paper13.zmodFourier
      (DPTheory.Paper13.pmfReal (DPTheory.Paper13.ikosShareTuplePMF m hm p y)) b =
    if ∀ (j₁ j₂ : Fin m), b j₁ = b j₂ then DPTheory.Paper13.eChar p (b ⟨0, hm⟩ * y) else 0
```

### `DPTheory.Paper13.ikos_tv_sq_le_fourier_sum` (`theorem`, L9069)

```lean
theorem DPTheory.Paper13.ikos_tv_sq_le_fourier_sum :
∀ {n k p : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) [inst : NeZero p] (y : Fin n → ZMod p),
  let N := n * k;
  have hN := ⋯;
  have M := DPTheory.Paper13.ikosPermutedTuplePMF n k p hk y;
  have U := DPTheory.Paper13.ikosShareTuplePMF N hN p (∑ i, y i);
  4 * DPTheory.tvFin (DPTheory.Paper13.pmfReal M) (DPTheory.Paper13.pmfReal U) ^ 2 ≤
    1 / ↑p *
      ∑ a with ¬∀ (t₁ t₂ : Fin N), a t₁ = a t₂,
        (↑{σ | DPTheory.Paper13.isBlockConst σ a}.card / ↑N.factorial) ^ 2
```

### `DPTheory.Paper13.card_functions_with_fiber_sizes` (`theorem`, L9376)

```lean
theorem DPTheory.Paper13.card_functions_with_fiber_sizes :
∀ (c : ℕ) {α : Type u_1} [inst : Fintype α] [inst_1 : DecidableEq α] (t : Fin c → ℕ),
  ∑ r, t r = Fintype.card α →
    {f | ∀ (r : Fin c), {x | f x = r}.card = t r}.card * ∏ r, (t r).factorial =
      (Fintype.card α).factorial
```

### `DPTheory.Paper13.mem_posComp_iff` (`theorem`, L9532)

```lean
theorem DPTheory.Paper13.mem_posComp_iff :
∀ {n c : ℕ} {s : Fin c → ℕ},
  s ∈ DPTheory.Paper13.posComp n c ↔ (∀ (r : Fin c), 1 ≤ s r) ∧ ∑ r, s r = n
```

### `DPTheory.Paper13.card_blockConst_perms` (`theorem`, L9543)

```lean
theorem DPTheory.Paper13.card_blockConst_perms :
∀ {n k p c : ℕ},
  1 ≤ k →
    ∀ (a : Fin (n * k) → ZMod p) (val : Fin c ↪ ZMod p) (s : Fin c → ℕ),
      ∑ r, s r = n →
        (∀ (r : Fin c), {idx | a idx = val r}.card = s r * k) →
          ↑{σ | DPTheory.Paper13.isBlockConst σ a}.card / ↑(n * k).factorial =
            (↑n.factorial / ∏ r, ↑(s r).factorial) /
              (↑(n * k).factorial / ∏ r, ↑(s r * k).factorial)
```

### `DPTheory.Paper13.ikos_freq_profile_sum_le` (`theorem`, L9765)

```lean
theorem DPTheory.Paper13.ikos_freq_profile_sum_le :
∀ {n k p : ℕ},
  2 ≤ n →
    1 ≤ k →
      ∀ [inst : NeZero p],
        1 / ↑p *
            ∑ a with ¬∀ (t₁ t₂ : Fin (n * k)), a t₁ = a t₂,
              (↑{σ | DPTheory.Paper13.isBlockConst σ a}.card / ↑(n * k).factorial) ^ 2 ≤
          ∑ c ∈ Finset.Icc 2 n,
            ↑p ^ (c - 1) / ↑c.factorial *
              ∑ s ∈ DPTheory.Paper13.posComp n c,
                (↑n.factorial / ∏ r, ↑(s r).factorial) ^ 2 /
                  (↑(n * k).factorial / ∏ r, ↑(s r * k).factorial)
```

### `DPTheory.Paper13.stirling_factorial_upper_bound` (`theorem`, L10128)

```lean
theorem DPTheory.Paper13.stirling_factorial_upper_bound :
∀ {m : ℕ}, 1 ≤ m → ↑m.factorial ≤ Real.exp 1 * √↑m * (↑m / Real.exp 1) ^ m
```

### `DPTheory.Paper13.multinomial_le_M` (`theorem`, L10149)

```lean
theorem DPTheory.Paper13.multinomial_le_M :
∀ {n c : ℕ},
  1 ≤ n →
    ∀ {s : Fin c → ℕ},
      s ∈ DPTheory.Paper13.posComp n c →
        ↑n.factorial / ∏ r, ↑(s r).factorial ≤ ↑n ^ n / ∏ r, ↑(s r) ^ s r
```

### `DPTheory.Paper13.multinomial_scaled_ge` (`theorem`, L10205)

```lean
theorem DPTheory.Paper13.multinomial_scaled_ge :
∀ {n k c : ℕ},
  1 ≤ n →
    1 ≤ k →
      2 ≤ c →
        ∀ {s : Fin c → ℕ},
          s ∈ DPTheory.Paper13.posComp n c →
            ((3 * √(↑n * ↑k)) ^ (c - 1))⁻¹ * (↑n ^ n / ∏ r, ↑(s r) ^ s r) ^ k ≤
              ↑(n * k).factorial / ∏ r, ↑(s r * k).factorial
```

### `DPTheory.Paper13.pow_self_mul_pow_self_le` (`theorem`, L10341)

```lean
theorem DPTheory.Paper13.pow_self_mul_pow_self_le :
∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b → ↑a ^ a * ↑b ^ b ≤ ↑(a + b - 1) ^ (a + b - 1)
```

### `DPTheory.Paper13.M_ge_pow_n_sub_one` (`theorem`, L10399)

```lean
theorem DPTheory.Paper13.M_ge_pow_n_sub_one :
∀ (c : ℕ),
  1 ≤ c →
    ∀ (n : ℕ), ∀ s ∈ DPTheory.Paper13.posComp n c, ∏ r, ↑(s r) ^ s r ≤ ↑(n - c + 1) ^ (n - c + 1)
```

### `DPTheory.Paper13.M_ge_n_pow_sub_one` (`theorem`, L10439)

```lean
theorem DPTheory.Paper13.M_ge_n_pow_sub_one :
∀ {n c : ℕ},
  1 ≤ c →
    ∀ {s : Fin c → ℕ}, s ∈ DPTheory.Paper13.posComp n c → ↑n ^ (c - 1) ≤ ↑n ^ n / ∏ r, ↑(s r) ^ s r
```

### `DPTheory.Paper13.card_posComp_le` (`theorem`, L10460)

```lean
theorem DPTheory.Paper13.card_posComp_le :
∀ {n c : ℕ},
  1 ≤ c → c ≤ n → ↑(DPTheory.Paper13.posComp n c).card ≤ ↑n ^ (c - 1) / ↑(c - 1).factorial
```

### `DPTheory.Paper13.ikos_analytic_tv_bound` (`theorem`, L10606)

```lean
theorem DPTheory.Paper13.ikos_analytic_tv_bound :
∀ {n k p : ℕ} [inst : NeZero p] (hn : 3 ≤ n) (hk100 : 100 ≤ k),
  120 * Real.log ↑n + 100 ≤ ↑k →
    ↑p ≤ (19 * ↑n / 20) ^ k →
      ∀ (y : Fin n → ZMod p),
        have hN := ⋯;
        DPTheory.tvFin (DPTheory.Paper13.pmfReal (DPTheory.Paper13.ikosPermutedTuplePMF n k p ⋯ y))
            (DPTheory.Paper13.pmfReal
              (DPTheory.Paper13.ikosShareTuplePMF (n * k) hN p (∑ i, y i))) ≤
          1 / (2 * √2) * Real.exp (-(3 / 160) * (↑k - 120 * Real.log ↑n - 100))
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

### `DPTheory.Paper13.qaryRR_truthful_hist_prob_ge` (`theorem`, L11895)

```lean
theorem DPTheory.Paper13.qaryRR_truthful_hist_prob_ge :
∀ (X : Type u_1) [inst : Fintype X] [inst_1 : DecidableEq X] [inst_2 : Nonempty X] (n : ℕ) (ε : ℝ)
  (D : Fin n → X),
  have mkH := ⟨∑ i, {D i}, ⋯⟩;
  (Real.exp ε / (Real.exp ε + (↑(Fintype.card X) - 1))) ^ n ≤
    DPTheory.Paper13.pmfReal ((DPTheory.Paper13.qaryRRShuffleProtocol X n ε).shuffleViewPMF D)
      ((), mkH)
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

## 5. Index of Remaining Public Declarations (4)

| Line | Kind | Declaration |
|---:|---|---|
| L289 | `def` | `DPTheory.Paper13.piFinSnocEquiv` |
| L600 | `def` | `DPTheory.Paper13.boundedMultisetEquivSym` |
| L609 | `def` | `DPTheory.Paper13.instFintypeBoundedMultiset` |
| L9065 | `def` | `DPTheory.Paper13.instDecidableIsBlockConst` |
