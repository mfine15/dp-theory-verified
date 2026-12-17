# Kernel SpecAudit Ledger: `Paper02_TwoPartyCDP.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/Paper02_TwoPartyCDP.lean` |
| Module | `DPTheory.Papers.Paper02_TwoPartyCDP` |
| SHA-256 | `3b5081de59e2df047e3037c2b199a1d08a9511bc7009e6af5c191f4647075039` |
| Line Count | 7,972 |
| Total Local Kernel Declarations | 763 |
| User-Visible Declarations | 356 (355 public, 1 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 5 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 105 / 105 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 3 |
| Negative-Control / Anti-Gaming Theorems | 1 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (109)

### `DPTheory.Papers.Paper02.SignVec` (`abbrev`, L43)

```lean
abbrev DPTheory.Papers.Paper02.SignVec :
ℕ → Type
:=
fun n => Fin n → Bool
```

### `DPTheory.Papers.Paper02.Mask` (`abbrev`, L46)

```lean
abbrev DPTheory.Papers.Paper02.Mask :
ℕ → Type
:=
fun n => Fin n → Bool
```

### `DPTheory.Papers.Paper02.signInt` (`def`, L49)

```lean
def DPTheory.Papers.Paper02.signInt :
Bool → ℤ
:=
fun b => if b = true then 1 else -1
```

### `DPTheory.Papers.Paper02.signReal` (`def`, L52)

```lean
def DPTheory.Papers.Paper02.signReal :
Bool → ℝ
:=
fun b => if b = true then 1 else -1
```

### `DPTheory.Papers.Paper02.boolToReal` (`def`, L55)

```lean
def DPTheory.Papers.Paper02.boolToReal :
Bool → ℝ
:=
fun b => if b = true then 1 else 0
```

### `DPTheory.Papers.Paper02.flipCoord` (`def`, L72)

```lean
def DPTheory.Papers.Paper02.flipCoord :
{n : ℕ} → DPTheory.Papers.Paper02.SignVec n → Fin n → DPTheory.Papers.Paper02.SignVec n
:=
fun {n} z i => Function.update z i !z i
```

### `DPTheory.Papers.Paper02.setCoord` (`def`, L76)

```lean
def DPTheory.Papers.Paper02.setCoord :
{n : ℕ} → DPTheory.Papers.Paper02.SignVec n → Fin n → Bool → DPTheory.Papers.Paper02.SignVec n
:=
fun {n} z i b => Function.update z i b
```

### `DPTheory.Papers.Paper02.maskWeight` (`def`, L117)

```lean
def DPTheory.Papers.Paper02.maskWeight :
{n : ℕ} → DPTheory.Papers.Paper02.Mask n → ℕ
:=
fun {n} r => {j | r j = true}.card
```

### `DPTheory.Papers.Paper02.innerProdInt` (`def`, L121)

```lean
def DPTheory.Papers.Paper02.innerProdInt :
{n : ℕ} → DPTheory.Papers.Paper02.SignVec n → DPTheory.Papers.Paper02.SignVec n → ℤ
:=
fun {n} x y => ∑ j, DPTheory.Papers.Paper02.signInt (x j) * DPTheory.Papers.Paper02.signInt (y j)
```

### `DPTheory.Papers.Paper02.maskedInnerProdInt` (`def`, L125)

```lean
def DPTheory.Papers.Paper02.maskedInnerProdInt :
{n : ℕ} → DPTheory.Papers.Paper02.Mask n → (Fin n → ℤ) → DPTheory.Papers.Paper02.SignVec n → ℤ
:=
fun {n} r w z => ∑ j, if r j = true then w j * DPTheory.Papers.Paper02.signInt (z j) else 0
```

### `DPTheory.Papers.Paper02.RespectsMask` (`def`, L129)

```lean
def DPTheory.Papers.Paper02.RespectsMask :
{n : ℕ} →
  {W : Type u_1} →
    {Ω : Type u_2} →
      (DPTheory.Papers.Paper02.Mask n → DPTheory.Papers.Paper02.SignVec n → W → Ω → Bool) → Prop
:=
fun {n} {W} {Ω} F =>
  ∀ (r : DPTheory.Papers.Paper02.Mask n) (z z' : DPTheory.Papers.Paper02.SignVec n) (w : W) (ω : Ω),
    (∀ (j : Fin n), r j = true → z j = z' j) → F r z w ω = F r z' w ω
```

### `DPTheory.Papers.Paper02.cubeAvg` (`def`, L135)

```lean
def DPTheory.Papers.Paper02.cubeAvg :
{A : Type u_1} → [Fintype A] → (A → ℝ) → ℝ
:=
fun {A} [Fintype A] f => (∑ a, f a) / ↑(Fintype.card A)
```

### `DPTheory.Papers.Paper02.cubeVar` (`def`, L141)

```lean
def DPTheory.Papers.Paper02.cubeVar :
{A : Type u_1} → [Fintype A] → (A → ℝ) → ℝ
:=
fun {A} [Fintype A] f =>
  DPTheory.Papers.Paper02.cubeAvg fun a => (f a - DPTheory.Papers.Paper02.cubeAvg f) ^ 2
```

### `DPTheory.Papers.Paper02.pmfExp` (`def`, L389)

```lean
def DPTheory.Papers.Paper02.pmfExp :
{α : Type u_1} → PMF α → (α → ℝ) → ℝ
:=
fun {α} μ f => ∑' (a : α), (μ a).toReal * f a
```

### `DPTheory.Papers.Paper02.prodPMF` (`def`, L492)

```lean
def DPTheory.Papers.Paper02.prodPMF :
{A : Type u_1} → {B : Type u_2} → [Fintype A] → [Fintype B] → PMF A → PMF B → PMF (A × B)
:=
fun {A} {B} [Fintype A] [Fintype B] μ ν => ⟨fun p => μ p.1 * ν p.2, ⋯⟩
```

### `DPTheory.Papers.Paper02.iidPMF` (`def`, L504)

```lean
def DPTheory.Papers.Paper02.iidPMF :
(s : ℕ) → {A : Type u_1} → [Fintype A] → PMF A → PMF (Fin s → A)
:=
fun s {A} [Fintype A] ν => ⟨fun a => ∏ ℓ, ν (a ℓ), ⋯⟩
```

### `DPTheory.Papers.Paper02.pmfAvg` (`def`, L512)

```lean
def DPTheory.Papers.Paper02.pmfAvg :
{α : Type u_1} → [Fintype α] → PMF α → (α → ℝ) → ℝ
:=
fun {α} [Fintype α] μ f => ∑ a, (μ a).toReal * f a
```

### `DPTheory.Papers.Paper02.pmfVar` (`def`, L516)

```lean
def DPTheory.Papers.Paper02.pmfVar :
{α : Type u_1} → [Fintype α] → PMF α → (α → ℝ) → ℝ
:=
fun {α} [Fintype α] μ f =>
  DPTheory.Papers.Paper02.pmfAvg μ fun a => (f a - DPTheory.Papers.Paper02.pmfAvg μ f) ^ 2
```

### `DPTheory.Papers.Paper02.dyadicGrid` (`def`, L789)

```lean
def DPTheory.Papers.Paper02.dyadicGrid :
ℕ → ℕ
:=
fun s => 2 ^ Nat.clog 2 s
```

### `DPTheory.Papers.Paper02.dyadicWeightInt` (`def`, L826)

```lean
def DPTheory.Papers.Paper02.dyadicWeightInt :
(s : ℕ) → Fin s → ℕ
:=
fun s ℓ => if ↑ℓ < DPTheory.Papers.Paper02.dyadicGrid s - s then 2 else 1
```

### `DPTheory.Papers.Paper02.dyadicWeight` (`def`, L830)

```lean
def DPTheory.Papers.Paper02.dyadicWeight :
(s : ℕ) → Fin s → ℝ
:=
fun s ℓ => ↑(DPTheory.Papers.Paper02.dyadicWeightInt s ℓ) / ↑(DPTheory.Papers.Paper02.dyadicGrid s)
```

### `DPTheory.Papers.Paper02.gridThreshold` (`def`, L910)

```lean
def DPTheory.Papers.Paper02.gridThreshold :
(M : ℕ) → Fin M → ℝ
:=
fun M j => (↑↑j + 1 / 2) / ↑M
```

### `DPTheory.Papers.Paper02.randThreshDecide` (`def`, L968)

```lean
def DPTheory.Papers.Paper02.randThreshDecide :
{M : ℕ} → ℝ → ℝ → Fin M → Option Bool
:=
fun {M} ΔT ΔF j =>
  if
      ΔT < DPTheory.Papers.Paper02.gridThreshold M j ∧
        DPTheory.Papers.Paper02.gridThreshold M j < ΔF then
    some true
  else
    if
        ΔF < DPTheory.Papers.Paper02.gridThreshold M j ∧
          DPTheory.Papers.Paper02.gridThreshold M j < ΔT then
      some false
    else none
```

### `DPTheory.Papers.Paper02.randThreshDecideInt` (`def`, L1006)

```lean
def DPTheory.Papers.Paper02.randThreshDecideInt :
ℕ → ℕ → ℕ → ℕ → Option Bool
:=
fun numT numF numS j =>
  have dT := (↑numT - ↑numS).natAbs;
  have dF := (↑numF - ↑numS).natAbs;
  if 2 * dT < 2 * j + 1 ∧ 2 * j + 1 < 2 * dF then some true
  else if 2 * dF < 2 * j + 1 ∧ 2 * j + 1 < 2 * dT then some false else none
```

### `DPTheory.Papers.Paper02.bitsToFinEquiv` (`def`, L1060)

```lean
def DPTheory.Papers.Paper02.bitsToFinEquiv :
(k : ℕ) → (Fin k → Bool) ≃ Fin (2 ^ k)
:=
fun x => Nat.brecOn x DPTheory.Papers.Paper02.bitsToFinEquiv._f
```

### `DPTheory.Papers.Paper02.gridBitsEquiv` (`def`, L1112)

```lean
def DPTheory.Papers.Paper02.gridBitsEquiv :
(s : ℕ) → (Fin (Nat.clog 2 s) → Bool) ≃ Fin (DPTheory.Papers.Paper02.dyadicGrid s)
:=
fun s => DPTheory.Papers.Paper02.bitsToFinEquiv (Nat.clog 2 s)
```

### `DPTheory.Papers.Paper02.CondMask` (`abbrev`, L1119)

```lean
abbrev DPTheory.Papers.Paper02.CondMask :
{n : ℕ} → Fin n → Bool → Type
:=
fun {n} i bit => { r // r i = bit }
```

### `DPTheory.Papers.Paper02.condMaskBitsEquiv` (`def`, L1126)

```lean
def DPTheory.Papers.Paper02.condMaskBitsEquiv :
{n : ℕ} → (i : Fin n) → (bit : Bool) → (Fin (n - 1) → Bool) ≃ DPTheory.Papers.Paper02.CondMask i bit
:=
fun {n} i bit =>
  match n, i with
  | n'.succ, i =>
    { toFun := fun bits => ⟨i.insertNth bit bits, ⋯⟩, invFun := fun r j => ↑r (i.succAbove j),
      left_inv := ⋯, right_inv := ⋯ }
```

### `DPTheory.Papers.Paper02.alg1FairCoinCount` (`def`, L1140)

```lean
def DPTheory.Papers.Paper02.alg1FairCoinCount :
ℕ → ℕ → ℕ
:=
fun n s => 3 * s * (n - 1) + Nat.clog 2 s
```

### `DPTheory.Papers.Paper02.alg1FairCoinsEquiv` (`def`, L1145)

```lean
def DPTheory.Papers.Paper02.alg1FairCoinsEquiv :
{n s : ℕ} →
  (i : Fin n) →
    (Fin (DPTheory.Papers.Paper02.alg1FairCoinCount n s) → Bool) ≃
      (Fin s → DPTheory.Papers.Paper02.CondMask i true) ×
        (Fin s → DPTheory.Papers.Paper02.CondMask i true) ×
          (Fin s → DPTheory.Papers.Paper02.CondMask i false) ×
            Fin (DPTheory.Papers.Paper02.dyadicGrid s)
:=
fun {n s} i =>
  have eSplit :=
    (finCongr ⋯).trans
      (finSumFinEquiv.symm.trans
        ((finSumFinEquiv.symm.trans
              ((finSumFinEquiv.symm.trans
                    (finProdFinEquiv.symm.sumCongr finProdFinEquiv.symm)).sumCongr
                finProdFinEquiv.symm)).sumCongr
          (Equiv.refl (Fin (Nat.clog 2 s)))));
  have eFn :=
    (eSplit.arrowCongr (Equiv.refl Bool)).trans
      ((Equiv.sumArrowEquivProdArrow
            ((Fin s × Fin (n - 1) ⊕ Fin s × Fin (n - 1)) ⊕ Fin s × Fin (n - 1)) (Fin (Nat.clog 2 s))
            Bool).trans
        (((Equiv.sumArrowEquivProdArrow (Fin s × Fin (n - 1) ⊕ Fin s × Fin (n - 1))
                  (Fin s × Fin (n - 1)) Bool).trans
              ((((Equiv.sumArrowEquivProdArrow (Fin s × Fin (n - 1)) (Fin s × Fin (n - 1))
                            Bool).trans
                        ((Equiv.curry (Fin s) (Fin (n - 1)) Bool).prodCongr
                          (Equiv.curry (Fin s) (Fin (n - 1)) Bool))).prodCongr
                    (Equiv.curry (Fin s) (Fin (n - 1)) Bool)).trans
                (Equiv.prodAssoc (Fin s → Fin (n - 1) → Bool) (Fin s → Fin (n - 1) → Bool)
                  (Fin s → Fin (n - 1) → Bool)))).prodCongr
          (Equiv.refl (Fin (Nat.clog 2 s) → Bool))));
  eFn.trans
    ((Equiv.prodAssoc (Fin s → Fin (n - 1) → Bool)
          ((Fin s → Fin (n - 1) → Bool) × (Fin s → Fin (n - 1) → Bool))
          (Fin (Nat.clog 2 s) → Bool)).trans
      (((Equiv.refl (Fin s)).arrowCongr
            (DPTheory.Papers.Paper02.condMaskBitsEquiv i true)).prodCongr
        ((Equiv.prodAssoc (Fin s → Fin (n - 1) → Bool) (Fin s → Fin (n - 1) → Bool)
              (Fin (Nat.clog 2 s) → Bool)).trans
          (((Equiv.refl (Fin s)).arrowCongr
                (DPTheory.Papers.Paper02.condMaskBitsEquiv i true)).prodCongr
            (((Equiv.refl (Fin s)).arrowCongr
                  (DPTheory.Papers.Paper02.condMaskBitsEquiv i false)).prodCongr
              (DPTheory.Papers.Paper02.gridBitsEquiv s))))))
```

### `DPTheory.Papers.Paper02.maskSplitEquiv` (`def`, L1189)

```lean
def DPTheory.Papers.Paper02.maskSplitEquiv :
{n : ℕ} →
  (i : Fin n) → DPTheory.Papers.Paper02.Mask n ≃ Bool × DPTheory.Papers.Paper02.CondMask i true
:=
fun {n} i =>
  { toFun := fun r => (r i, ⟨Function.update r i true, ⋯⟩),
    invFun := fun p => Function.update (↑p.2) i p.1, left_inv := ⋯, right_inv := ⋯ }
```

### `DPTheory.Papers.Paper02.condMaskFlipEquiv` (`def`, L1207)

```lean
def DPTheory.Papers.Paper02.condMaskFlipEquiv :
{n : ℕ} →
  (i : Fin n) → DPTheory.Papers.Paper02.CondMask i true ≃ DPTheory.Papers.Paper02.CondMask i false
:=
fun {n} i =>
  { toFun := fun r => ⟨Function.update (↑r) i false, ⋯⟩,
    invFun := fun r => ⟨Function.update (↑r) i true, ⋯⟩, left_inv := ⋯, right_inv := ⋯ }
```

### `DPTheory.Papers.Paper02.condMean` (`def`, L1222)

```lean
def DPTheory.Papers.Paper02.condMean :
{n : ℕ} → (DPTheory.Papers.Paper02.Mask n → ℝ) → Fin n → Bool → ℝ
:=
fun {n} g i bit => DPTheory.Papers.Paper02.cubeAvg fun r => g ↑r
```

### `DPTheory.Papers.Paper02.deg1Fourier` (`def`, L1226)

```lean
def DPTheory.Papers.Paper02.deg1Fourier :
{n : ℕ} → (DPTheory.Papers.Paper02.Mask n → ℝ) → Fin n → ℝ
:=
fun {n} g i => DPTheory.Papers.Paper02.cubeAvg fun r => g r * DPTheory.Papers.Paper02.signReal (r i)
```

### `DPTheory.Papers.Paper02.OracleTree` (`def`, L1366)

```lean
def DPTheory.Papers.Paper02.OracleTree :
Type u → Type u → Type u → ℕ → Type u
:=
fun Q A R x => Nat.brecOn x (DPTheory.Papers.Paper02.OracleTree._f Q A R)
```

### `DPTheory.Papers.Paper02.OracleTree.ret` (`def`, L1376)

```lean
def DPTheory.Papers.Paper02.OracleTree.ret :
{Q A R : Type u} → R → DPTheory.Papers.Paper02.OracleTree Q A R 0
:=
fun {Q A R} val => val
```

### `DPTheory.Papers.Paper02.OracleTree.query` (`def`, L1379)

```lean
def DPTheory.Papers.Paper02.OracleTree.query :
{Q A R : Type u} →
  {k : ℕ} →
    Q →
      (A → DPTheory.Papers.Paper02.OracleTree Q A R k) →
        DPTheory.Papers.Paper02.OracleTree Q A R (k + 1)
:=
fun {Q A R} {k} q cont => (q, cont)
```

### `DPTheory.Papers.Paper02.finAppend` (`def`, L1383)

```lean
def DPTheory.Papers.Paper02.finAppend :
{m k : ℕ} → {α : Type u_1} → (Fin m → α) → (Fin k → α) → Fin (k + m) → α
:=
fun {m k} {α} f g idx => if h : ↑idx < m then f ⟨↑idx, h⟩ else g ⟨↑idx - m, ⋯⟩
```

### `DPTheory.Papers.Paper02.OracleTree.queryBatch` (`def`, L1408)

```lean
def DPTheory.Papers.Paper02.OracleTree.queryBatch :
{Q A R : Type u} →
  {m k : ℕ} →
    (Fin m → Q) →
      ((Fin m → A) → DPTheory.Papers.Paper02.OracleTree Q A R k) →
        DPTheory.Papers.Paper02.OracleTree Q A R (k + m)
:=
fun {Q A R} x x_1 x_2 x_3 =>
  Nat.brecOn (motive := fun x =>
    (x_4 : ℕ) →
      (Fin x → Q) →
        ((Fin x → A) → DPTheory.Papers.Paper02.OracleTree Q A R x_4) →
          DPTheory.Papers.Paper02.OracleTree Q A R (x_4 + x))
    x DPTheory.Papers.Paper02.OracleTree.queryBatch._f x_1 x_2 x_3
```

### `DPTheory.Papers.Paper02.OracleTree.runWithTrace` (`def`, L1418)

```lean
def DPTheory.Papers.Paper02.OracleTree.runWithTrace :
{Q A R : Type u} →
  {Ω : Type u_1} →
    {k : ℕ} →
      DPTheory.Papers.Paper02.OracleTree Q A R k → (Q → Ω → A) → (Fin k → Ω) → R × List (Q × A)
:=
fun {Q A R} {Ω} x x_1 x_2 x_3 =>
  Nat.brecOn (motive := fun x =>
    DPTheory.Papers.Paper02.OracleTree Q A R x → (Q → Ω → A) → (Fin x → Ω) → R × List (Q × A)) x
    DPTheory.Papers.Paper02.OracleTree.runWithTrace._f x_1 x_2 x_3
```

### `DPTheory.Papers.Paper02.OracleTree.evalAnswers` (`def`, L1429)

```lean
def DPTheory.Papers.Paper02.OracleTree.evalAnswers :
{Q A R : Type u} → {k : ℕ} → DPTheory.Papers.Paper02.OracleTree Q A R k → (Fin k → A) → R × List Q
:=
fun {Q A R} x x_1 x_2 =>
  Nat.brecOn (motive := fun x =>
    DPTheory.Papers.Paper02.OracleTree Q A R x → (Fin x → A) → R × List Q) x
    DPTheory.Papers.Paper02.OracleTree.evalAnswers._f x_1 x_2
```

### `DPTheory.Papers.Paper02.RespectsMaskKernel` (`def`, L1546)

```lean
def DPTheory.Papers.Paper02.RespectsMaskKernel :
{n : ℕ} →
  {W : Type u_1} →
    (DPTheory.Papers.Paper02.Mask n → DPTheory.Papers.Paper02.SignVec n → W → PMF Bool) → Prop
:=
fun {n} {W} F =>
  ∀ (r : DPTheory.Papers.Paper02.Mask n) (z z' : DPTheory.Papers.Paper02.SignVec n) (w : W),
    (∀ (j : Fin n), r j = true → z j = z' j) → F r z w = F r z' w
```

### `DPTheory.Papers.Paper02.oracleMeanK` (`def`, L1553)

```lean
def DPTheory.Papers.Paper02.oracleMeanK :
{n : ℕ} →
  {W : Type u_1} →
    (DPTheory.Papers.Paper02.Mask n → DPTheory.Papers.Paper02.SignVec n → W → PMF Bool) →
      DPTheory.Papers.Paper02.Mask n → DPTheory.Papers.Paper02.SignVec n → W → ℝ
:=
fun {n} {W} F r z w => ((F r z w) true).toReal
```

### `DPTheory.Papers.Paper02.muBitK` (`def`, L1573)

```lean
def DPTheory.Papers.Paper02.muBitK :
{n : ℕ} →
  {W : Type u_1} →
    (DPTheory.Papers.Paper02.Mask n → DPTheory.Papers.Paper02.SignVec n → W → PMF Bool) →
      Fin n → DPTheory.Papers.Paper02.SignVec n → W → Bool → ℝ
:=
fun {n} {W} F i z w b =>
  DPTheory.Papers.Paper02.condMean
    (fun r => DPTheory.Papers.Paper02.oracleMeanK F r (DPTheory.Papers.Paper02.setCoord z i b) w) i
    true
```

### `DPTheory.Papers.Paper02.muStarK` (`def`, L1578)

```lean
def DPTheory.Papers.Paper02.muStarK :
{n : ℕ} →
  {W : Type u_1} →
    (DPTheory.Papers.Paper02.Mask n → DPTheory.Papers.Paper02.SignVec n → W → PMF Bool) →
      Fin n → DPTheory.Papers.Paper02.SignVec n → W → ℝ
:=
fun {n} {W} F i z w =>
  DPTheory.Papers.Paper02.condMean (fun r => DPTheory.Papers.Paper02.oracleMeanK F r z w) i false
```

### `DPTheory.Papers.Paper02.signalGapK` (`def`, L1583)

```lean
def DPTheory.Papers.Paper02.signalGapK :
{n : ℕ} →
  {W : Type u_1} →
    (DPTheory.Papers.Paper02.Mask n → DPTheory.Papers.Paper02.SignVec n → W → PMF Bool) →
      Fin n → DPTheory.Papers.Paper02.SignVec n → W → ℝ
:=
fun {n} {W} F i z w =>
  |DPTheory.Papers.Paper02.muBitK F i z w (z i) - DPTheory.Papers.Paper02.muBitK F i z w !z i|
```

### `DPTheory.Papers.Paper02.condDriftK` (`def`, L1588)

```lean
def DPTheory.Papers.Paper02.condDriftK :
{n : ℕ} →
  {W : Type u_1} →
    (DPTheory.Papers.Paper02.Mask n → DPTheory.Papers.Paper02.SignVec n → W → PMF Bool) →
      Fin n → DPTheory.Papers.Paper02.SignVec n → W → ℝ
:=
fun {n} {W} F i z w =>
  |DPTheory.Papers.Paper02.muBitK F i z w (z i) - DPTheory.Papers.Paper02.muStarK F i z w|
```

### `DPTheory.Papers.Paper02.empMuNum` (`def`, L1629)

```lean
def DPTheory.Papers.Paper02.empMuNum :
(s : ℕ) → (Fin s → Bool) → ℕ
:=
fun s ans => ∑ ℓ, if ans ℓ = true then DPTheory.Papers.Paper02.dyadicWeightInt s ℓ else 0
```

### `DPTheory.Papers.Paper02.empMuReal` (`def`, L1633)

```lean
def DPTheory.Papers.Paper02.empMuReal :
(s : ℕ) → (Fin s → Bool) → ℝ
:=
fun s ans =>
  ∑ ℓ, DPTheory.Papers.Paper02.dyadicWeight s ℓ * DPTheory.Papers.Paper02.boolToReal (ans ℓ)
```

### `DPTheory.Papers.Paper02.alg1OracleTree` (`def`, L1652)

```lean
def DPTheory.Papers.Paper02.alg1OracleTree :
{n : ℕ} →
  (s : ℕ) →
    Fin n →
      DPTheory.Papers.Paper02.SignVec n →
        (Fin (DPTheory.Papers.Paper02.alg1FairCoinCount n s) → Bool) →
          DPTheory.Papers.Paper02.OracleTree
            (DPTheory.Papers.Paper02.Mask n × DPTheory.Papers.Paper02.SignVec n) Bool (Option Bool)
            (s * 3)
:=
fun {n} s i z coins =>
  match (DPTheory.Papers.Paper02.alg1FairCoinsEquiv i) coins with
  | (rT, rF, rS, j) =>
    have zT := DPTheory.Papers.Paper02.setCoord z i true;
    have zF := DPTheory.Papers.Paper02.setCoord z i false;
    DPTheory.Papers.Paper02.OracleTree.queryBatch (fun ℓ => (↑(rT ℓ), zT)) fun ansT =>
      DPTheory.Papers.Paper02.OracleTree.queryBatch (fun ℓ => (↑(rF ℓ), zF)) fun ansF =>
        DPTheory.Papers.Paper02.OracleTree.queryBatch (fun ℓ => (↑(rS ℓ), zT)) fun ansS =>
          DPTheory.Papers.Paper02.OracleTree.ret
            (DPTheory.Papers.Paper02.randThreshDecideInt (DPTheory.Papers.Paper02.empMuNum s ansT)
              (DPTheory.Papers.Paper02.empMuNum s ansF) (DPTheory.Papers.Paper02.empMuNum s ansS)
              ↑j)
```

### `DPTheory.Papers.Paper02.alg1ExecWithTrace` (`def`, L1680)

```lean
def DPTheory.Papers.Paper02.alg1ExecWithTrace :
{n : ℕ} →
  {W : Type u_1} →
    {Ω : Type u_2} →
      (s : ℕ) →
        (DPTheory.Papers.Paper02.Mask n → DPTheory.Papers.Paper02.SignVec n → W → Ω → Bool) →
          Fin n →
            DPTheory.Papers.Paper02.SignVec n →
              W →
                (Fin (DPTheory.Papers.Paper02.alg1FairCoinCount n s) → Bool) →
                  (Fin s → Ω) →
                    (Fin s → Ω) →
                      (Fin s → Ω) →
                        Option Bool ×
                          List
                            ((DPTheory.Papers.Paper02.Mask n × DPTheory.Papers.Paper02.SignVec n) ×
                              Bool)
:=
fun {n} {W} {Ω} s eval i z w coins ωT ωF ωS =>
  (DPTheory.Papers.Paper02.alg1OracleTree s i z coins).runWithTrace (fun q ω => eval q.1 q.2 w ω)
    (DPTheory.Papers.Paper02.finAppend ωT
      (DPTheory.Papers.Paper02.finAppend ωF (DPTheory.Papers.Paper02.finAppend ωS Fin.elim0)))
```

### `DPTheory.Papers.Paper02.singleCallPMF` (`def`, L1815)

```lean
def DPTheory.Papers.Paper02.singleCallPMF :
{n : ℕ} →
  {W : Type u_1} →
    (DPTheory.Papers.Paper02.Mask n → DPTheory.Papers.Paper02.SignVec n → W → PMF Bool) →
      (i : Fin n) →
        (bit : Bool) →
          DPTheory.Papers.Paper02.SignVec n →
            W → Bool → PMF (DPTheory.Papers.Paper02.CondMask i bit × Bool)
:=
fun {n} {W} F i bit z w b =>
  ⟨fun p =>
    (↑(Fintype.card (DPTheory.Papers.Paper02.CondMask i bit)))⁻¹ *
      (F (↑p.1) (DPTheory.Papers.Paper02.setCoord z i b) w) p.2,
    ⋯⟩
```

### `DPTheory.Papers.Paper02.alg1BatchPMF` (`def`, L1861)

```lean
def DPTheory.Papers.Paper02.alg1BatchPMF :
{n : ℕ} →
  {W : Type u_1} →
    (s : ℕ) →
      (DPTheory.Papers.Paper02.Mask n → DPTheory.Papers.Paper02.SignVec n → W → PMF Bool) →
        (i : Fin n) →
          DPTheory.Papers.Paper02.SignVec n →
            W →
              PMF
                ((Fin s → DPTheory.Papers.Paper02.CondMask i true × Bool) ×
                  (Fin s → DPTheory.Papers.Paper02.CondMask i true × Bool) ×
                    (Fin s → DPTheory.Papers.Paper02.CondMask i false × Bool))
:=
fun {n} {W} s F i z w =>
  DPTheory.Papers.Paper02.prodPMF
    (DPTheory.Papers.Paper02.iidPMF s (DPTheory.Papers.Paper02.singleCallPMF F i true z w true))
    (DPTheory.Papers.Paper02.prodPMF
      (DPTheory.Papers.Paper02.iidPMF s (DPTheory.Papers.Paper02.singleCallPMF F i true z w false))
      (DPTheory.Papers.Paper02.iidPMF s (DPTheory.Papers.Paper02.singleCallPMF F i false z w true)))
```

### `DPTheory.Papers.Paper02.alg1Decide` (`def`, L1872)

```lean
def DPTheory.Papers.Paper02.alg1Decide :
(s : ℕ) →
  (Fin s → Bool) →
    (Fin s → Bool) → (Fin s → Bool) → Fin (DPTheory.Papers.Paper02.dyadicGrid s) → Option Bool
:=
fun s ansT ansF ansS j =>
  DPTheory.Papers.Paper02.randThreshDecideInt (DPTheory.Papers.Paper02.empMuNum s ansT)
    (DPTheory.Papers.Paper02.empMuNum s ansF) (DPTheory.Papers.Paper02.empMuNum s ansS) ↑j
```

### `DPTheory.Papers.Paper02.alg1ProbK` (`def`, L1886)

```lean
def DPTheory.Papers.Paper02.alg1ProbK :
{n : ℕ} →
  {W : Type u_1} →
    ℕ →
      (DPTheory.Papers.Paper02.Mask n → DPTheory.Papers.Paper02.SignVec n → W → PMF Bool) →
        Fin n → DPTheory.Papers.Paper02.SignVec n → W → Bool → ℝ
:=
fun {n} {W} s F i z w b =>
  DPTheory.Papers.Paper02.pmfAvg (DPTheory.Papers.Paper02.alg1BatchPMF s F i z w) fun p =>
    DPTheory.Papers.Paper02.cubeAvg fun j =>
      if
          DPTheory.Papers.Paper02.alg1Decide s (fun ℓ => (p.1 ℓ).2) (fun ℓ => (p.2.1 ℓ).2)
              (fun ℓ => (p.2.2 ℓ).2) j =
            some b then
        1
      else 0
```

### `DPTheory.Papers.Paper02.uniformFintypePMF` (`def`, L2500)

```lean
def DPTheory.Papers.Paper02.uniformFintypePMF :
(Ω : Type u_2) → [Fintype Ω] → [Nonempty Ω] → PMF Ω
:=
fun Ω [Fintype Ω] [Nonempty Ω] => ⟨fun x => (↑(Fintype.card Ω))⁻¹, ⋯⟩
```

### `DPTheory.Papers.Paper02.tapeToKernel` (`def`, L2508)

```lean
def DPTheory.Papers.Paper02.tapeToKernel :
{n : ℕ} →
  {W : Type u_1} →
    {Ω : Type u_2} →
      [Fintype Ω] →
        [Nonempty Ω] →
          (DPTheory.Papers.Paper02.Mask n → DPTheory.Papers.Paper02.SignVec n → W → Ω → Bool) →
            DPTheory.Papers.Paper02.Mask n → DPTheory.Papers.Paper02.SignVec n → W → PMF Bool
:=
fun {n} {W} {Ω} [Fintype Ω] [Nonempty Ω] F r z w =>
  PMF.map (F r z w) (DPTheory.Papers.Paper02.uniformFintypePMF Ω)
```

### `DPTheory.Papers.Paper02.taylorExpSum` (`def`, L2925)

```lean
def DPTheory.Papers.Paper02.taylorExpSum :
ℕ → ℝ → ℝ
:=
fun N x => ∑ j ∈ Finset.range (N + 1), x ^ j / ↑j.factorial
```

### `DPTheory.Papers.Paper02.quarterRootL` (`def`, L3074)

```lean
def DPTheory.Papers.Paper02.quarterRootL :
ℝ → ℕ → ℕ
:=
fun ℓ n => max (⌈ℓ⌉₊ + 1) (Nat.clog 2 n)
```

### `DPTheory.Papers.Paper02.quarterRootE` (`def`, L3078)

```lean
def DPTheory.Papers.Paper02.quarterRootE :
ℝ → ℝ → ℕ
:=
fun η₁ ε => ⌈DPTheory.Papers.Paper02.taylorExpSum (⌈4 * (2 * η₁ * ε)⌉₊ + 4) (2 * η₁ * ε) + 1 / 5⌉₊
```

### `DPTheory.Papers.Paper02.quarterRootK` (`def`, L3082)

```lean
def DPTheory.Papers.Paper02.quarterRootK :
ℕ → ℝ → ℝ → ℝ → ℕ → ℕ
:=
fun A η₁ ε ℓ n =>
  A * DPTheory.Papers.Paper02.quarterRootE η₁ ε * DPTheory.Papers.Paper02.quarterRootL ℓ n ^ 2
```

### `DPTheory.Papers.Paper02.fejerKernel` (`def`, L3296)

```lean
def DPTheory.Papers.Paper02.fejerKernel :
ℕ → ℝ → ℝ
:=
fun N θ => 1 / ↑N * ‖∑ j ∈ Finset.range N, Complex.exp (Complex.I * ↑j * ↑θ)‖ ^ 2
```

### `DPTheory.Papers.Paper02.sinc` (`def`, L3613)

```lean
def DPTheory.Papers.Paper02.sinc :
ℝ → ℝ
:=
fun x => if x = 0 then 1 else Real.sin x / x
```

### `DPTheory.Papers.Paper02.contFejerKernel` (`def`, L3617)

```lean
def DPTheory.Papers.Paper02.contFejerKernel :
ℝ → ℝ
:=
fun t => DPTheory.Papers.Paper02.sinc (t / 2) ^ 2
```

### `DPTheory.Papers.Paper02.discLapCharFn` (`def`, L3675)

```lean
def DPTheory.Papers.Paper02.discLapCharFn :
(α : ℝ) → 0 < α → ℝ → ℝ
:=
fun α hα θ => ∑' (k : ℤ), ((DPTheory.discLapPMF α hα) k).toReal * Real.cos (↑k * θ)
```

### `DPTheory.Papers.Paper02.discLapNoiseMeasure` (`def`, L3960)

```lean
def DPTheory.Papers.Paper02.discLapNoiseMeasure :
(n : ℕ) → (α : ℝ) → 0 < α → MeasureTheory.Measure (Fin n → ℤ)
:=
fun n α hα => MeasureTheory.Measure.pi fun x => (DPTheory.discLapPMF α hα).toMeasure
```

### `DPTheory.Papers.Paper02.coordDiscLapMech` (`def`, L3968)

```lean
def DPTheory.Papers.Paper02.coordDiscLapMech :
(ε : ℝ) → 0 < ε → Bool → MeasureTheory.Measure ℤ
:=
fun ε hε b =>
  (DPTheory.discLapMech (fun b => DPTheory.Papers.Paper02.signInt b) 2
      DPTheory.Papers.Paper02.coordDiscLapMech._proof_1 ε hε b).toMeasure
```

### `DPTheory.Papers.Paper02.vecDiscLapMech` (`def`, L3976)

```lean
def DPTheory.Papers.Paper02.vecDiscLapMech :
(n : ℕ) → (ε : ℝ) → 0 < ε → DPTheory.Papers.Paper02.SignVec n → MeasureTheory.Measure (Fin n → ℤ)
:=
fun n ε hε y =>
  MeasureTheory.Measure.pi fun j => DPTheory.Papers.Paper02.coordDiscLapMech ε hε (y j)
```

### `DPTheory.Papers.Paper02.fejerDistinguisher` (`def`, L4362)

```lean
def DPTheory.Papers.Paper02.fejerDistinguisher :
{n : ℕ} → DPTheory.Papers.Paper02.Mask n → DPTheory.Papers.Paper02.SignVec n → (Fin n → ℤ) → Bool
:=
fun {n} r z w =>
  decide
    (↑(DPTheory.Papers.Paper02.maskWeight r) - 1 ≤ DPTheory.Papers.Paper02.maskedInnerProdInt r w z)
```

### `DPTheory.Papers.Paper02.vecDiscLapPMF` (`def`, L4819)

```lean
def DPTheory.Papers.Paper02.vecDiscLapPMF :
(n : ℕ) → (ε : ℝ) → 0 < ε → DPTheory.Papers.Paper02.SignVec n → PMF (Fin n → ℤ)
:=
fun x x_1 x_2 x_3 =>
  Nat.brecOn (motive := fun x =>
    (x_4 : ℝ) → 0 < x_4 → DPTheory.Papers.Paper02.SignVec x → PMF (Fin x → ℤ)) x
    DPTheory.Papers.Paper02.vecDiscLapPMF._f x_1 x_2 x_3
```

### `DPTheory.Papers.Paper02.fejerWitnessJointPMF` (`def`, L4869)

```lean
def DPTheory.Papers.Paper02.fejerWitnessJointPMF :
(n : ℕ) → (ε : ℝ) → 0 < ε → PMF (DPTheory.Papers.Paper02.SignVec n × (Fin n → ℤ))
:=
fun n ε hε =>
  (DPTheory.Papers.Paper02.uniformFintypePMF (DPTheory.Papers.Paper02.SignVec n)).bind fun y =>
    PMF.map (fun w => (y, w)) (DPTheory.Papers.Paper02.vecDiscLapPMF n ε hε y)
```

### `DPTheory.Papers.Paper02.fejerDistinguisherKernel` (`def`, L4875)

```lean
def DPTheory.Papers.Paper02.fejerDistinguisherKernel :
{n : ℕ} →
  DPTheory.Papers.Paper02.Mask n → DPTheory.Papers.Paper02.SignVec n → (Fin n → ℤ) → PMF Bool
:=
fun {n} r z w => PMF.pure (DPTheory.Papers.Paper02.fejerDistinguisher r z w)
```

### `DPTheory.Papers.Paper02.barrierDeltaAcc` (`def`, L5113)

```lean
def DPTheory.Papers.Paper02.barrierDeltaAcc :
ℝ → ℝ
:=
fun η => min (1 / 1000) (η / 4)
```

### `DPTheory.Papers.Paper02.barrierNoiseScale` (`def`, L5116)

```lean
def DPTheory.Papers.Paper02.barrierNoiseScale :
ℝ → ℝ → ℝ
:=
fun η ℓ => ↑⌊ℓ⌋₊ / Real.log (1 / DPTheory.Papers.Paper02.barrierDeltaAcc η)
```

### `DPTheory.Papers.Paper02.innerProdDiscLapMech` (`def`, L5147)

```lean
def DPTheory.Papers.Paper02.innerProdDiscLapMech :
{n : ℕ} →
  DPTheory.Papers.Paper02.SignVec n →
    (ℓ' : ℝ) → 0 < ℓ' → DPTheory.Papers.Paper02.SignVec n → MeasureTheory.Measure ℤ
:=
fun {n} x ℓ' hℓ' y =>
  (DPTheory.discLapMech (fun y' => DPTheory.Papers.Paper02.innerProdInt x y') 2
      DPTheory.Papers.Paper02.coordDiscLapMech._proof_1 (2 / ℓ') ⋯ y).toMeasure
```

### `DPTheory.Papers.Paper02.cPrivAsymAliceView` (`def`, L5175)

```lean
def DPTheory.Papers.Paper02.cPrivAsymAliceView :
(n : ℕ) →
  (ε : ℝ) →
    0 < ε →
      (ℓ' : ℝ) →
        0 < ℓ' →
          DPTheory.Papers.Paper02.SignVec n →
            DPTheory.Papers.Paper02.SignVec n → MeasureTheory.Measure ((Fin n → ℤ) × ℤ)
:=
fun n ε hε ℓ' hℓ' x y =>
  (DPTheory.Papers.Paper02.vecDiscLapMech n (ε / 2) ⋯ y).prod
    (DPTheory.Papers.Paper02.innerProdDiscLapMech x ℓ' hℓ' y)
```

### `DPTheory.Papers.Paper02.cPrivAsymBobView` (`def`, L5186)

```lean
def DPTheory.Papers.Paper02.cPrivAsymBobView :
(n : ℕ) →
  (ℓ' : ℝ) →
    0 < ℓ' →
      DPTheory.Papers.Paper02.SignVec n →
        DPTheory.Papers.Paper02.SignVec n → MeasureTheory.Measure ℤ
:=
fun n ℓ' hℓ' y x => DPTheory.Papers.Paper02.innerProdDiscLapMech y ℓ' hℓ' x
```

### `DPTheory.Papers.Paper02.cPrivAsymNoiseMeasure` (`def`, L5232)

```lean
def DPTheory.Papers.Paper02.cPrivAsymNoiseMeasure :
(n : ℕ) → (ε : ℝ) → 0 < ε → (ℓ' : ℝ) → 0 < ℓ' → MeasureTheory.Measure ((Fin n → ℤ) × ℤ)
:=
fun n ε hε ℓ' hℓ' =>
  (DPTheory.Papers.Paper02.discLapNoiseMeasure n (ε / 4) ⋯).prod
    (DPTheory.discLapPMF (1 / ℓ') ⋯).toMeasure
```

### `DPTheory.Papers.Paper02.cPrivAsymJointChannel` (`def`, L5243)

```lean
def DPTheory.Papers.Paper02.cPrivAsymJointChannel :
(n : ℕ) →
  (ε : ℝ) →
    0 < ε →
      (ℓ' : ℝ) →
        0 < ℓ' →
          DPTheory.Papers.Paper02.SignVec n →
            DPTheory.Papers.Paper02.SignVec n → MeasureTheory.Measure (((Fin n → ℤ) × ℤ) × ℤ)
:=
fun n ε hε ℓ' hℓ' x y =>
  MeasureTheory.Measure.map
    (fun p =>
      ((fun j => DPTheory.Papers.Paper02.signInt (y j) + p.1 j,
          DPTheory.Papers.Paper02.innerProdInt x y + p.2),
        DPTheory.Papers.Paper02.innerProdInt x y + p.2))
    (DPTheory.Papers.Paper02.cPrivAsymNoiseMeasure n ε hε ℓ' hℓ')
```

### `DPTheory.Papers.Paper02.fixedSumSet` (`def`, L5855)

```lean
def DPTheory.Papers.Paper02.fixedSumSet :
(m : ℕ) → ℤ → Finset (DPTheory.Papers.Paper02.SignVec m)
:=
fun m W => {v | ∑ i, DPTheory.Papers.Paper02.signInt (v i) = W}
```

### `DPTheory.Papers.Paper02.fixedSumAvg` (`def`, L5859)

```lean
def DPTheory.Papers.Paper02.fixedSumAvg :
(m : ℕ) → ℤ → (DPTheory.Papers.Paper02.SignVec m → ℝ) → ℝ
:=
fun m W f =>
  (∑ v ∈ DPTheory.Papers.Paper02.fixedSumSet m W, f v) /
    ↑(DPTheory.Papers.Paper02.fixedSumSet m W).card
```

### `DPTheory.Papers.Paper02.hiddenSet` (`def`, L6283)

```lean
def DPTheory.Papers.Paper02.hiddenSet :
{n : ℕ} → DPTheory.Papers.Paper02.Mask n → Finset (Fin n)
:=
fun {n} r => {j | r j = false}
```

### `DPTheory.Papers.Paper02.hiddenCount` (`def`, L6287)

```lean
def DPTheory.Papers.Paper02.hiddenCount :
{n : ℕ} → DPTheory.Papers.Paper02.Mask n → ℕ
:=
fun {n} r => (DPTheory.Papers.Paper02.hiddenSet r).card
```

### `DPTheory.Papers.Paper02.RevealedView` (`abbrev`, L6295)

```lean
abbrev DPTheory.Papers.Paper02.RevealedView :
{n : ℕ} → DPTheory.Papers.Paper02.Mask n → Type
:=
fun {n} r => { j // r j = true } → Bool
```

### `DPTheory.Papers.Paper02.HiddenView` (`abbrev`, L6298)

```lean
abbrev DPTheory.Papers.Paper02.HiddenView :
{n : ℕ} → DPTheory.Papers.Paper02.Mask n → Type
:=
fun {n} r => { j // r j = false } → Bool
```

### `DPTheory.Papers.Paper02.revealedView` (`def`, L6301)

```lean
def DPTheory.Papers.Paper02.revealedView :
{n : ℕ} →
  (r : DPTheory.Papers.Paper02.Mask n) →
    DPTheory.Papers.Paper02.SignVec n → DPTheory.Papers.Paper02.RevealedView r
:=
fun {n} r x j => x ↑j
```

### `DPTheory.Papers.Paper02.hiddenView` (`def`, L6305)

```lean
def DPTheory.Papers.Paper02.hiddenView :
{n : ℕ} →
  (r : DPTheory.Papers.Paper02.Mask n) →
    DPTheory.Papers.Paper02.SignVec n → DPTheory.Papers.Paper02.HiddenView r
:=
fun {n} r y j => y ↑j
```

### `DPTheory.Papers.Paper02.pertCount` (`def`, L6309)

```lean
def DPTheory.Papers.Paper02.pertCount :
{n : ℕ} →
  (r : DPTheory.Papers.Paper02.Mask n) →
    DPTheory.Papers.Paper02.SignVec n → DPTheory.Papers.Paper02.HiddenView r → ℕ
:=
fun {n} r y yHat => {j | yHat j ≠ y ↑j}.card
```

### `DPTheory.Papers.Paper02.aliceOutput` (`def`, L6326)

```lean
def DPTheory.Papers.Paper02.aliceOutput :
{n : ℕ} →
  (r : DPTheory.Papers.Paper02.Mask n) →
    DPTheory.Papers.Paper02.SignVec n → DPTheory.Papers.Paper02.HiddenView r → ℤ
:=
fun {n} r x yHat =>
  ∑ j, DPTheory.Papers.Paper02.signInt (x ↑j) * DPTheory.Papers.Paper02.signInt (yHat j)
```

### `DPTheory.Papers.Paper02.revealedInnerProd` (`def`, L6330)

```lean
def DPTheory.Papers.Paper02.revealedInnerProd :
{n : ℕ} →
  (r : DPTheory.Papers.Paper02.Mask n) →
    DPTheory.Papers.Paper02.RevealedView r → DPTheory.Papers.Paper02.SignVec n → ℤ
:=
fun {n} r xR y =>
  ∑ j, DPTheory.Papers.Paper02.signInt (xR j) * DPTheory.Papers.Paper02.signInt (y ↑j)
```

### `DPTheory.Papers.Paper02.PerturbedRevealProtocol` (`structure`, L6334)

```lean
structure DPTheory.Papers.Paper02.PerturbedRevealProtocol : ℕ → Type where
  .maskPMF : {n : ℕ} → DPTheory.Papers.Paper02.PerturbedRevealProtocol n → PMF (DPTheory.Papers.Paper02.Mask n)
  .honestOut : {n : ℕ} →
  DPTheory.Papers.Paper02.PerturbedRevealProtocol n →
    DPTheory.Papers.Paper02.SignVec n →
      ℤ → (r : DPTheory.Papers.Paper02.Mask n) → DPTheory.Papers.Paper02.RevealedView r → ℤ
  .erasureReply : {n : ℕ} →
  DPTheory.Papers.Paper02.PerturbedRevealProtocol n →
    DPTheory.Papers.Paper02.SignVec n →
      ℤ →
        (r : DPTheory.Papers.Paper02.Mask n) →
          DPTheory.Papers.Paper02.RevealedView r → PMF (DPTheory.Papers.Paper02.HiddenView r)
```

### `DPTheory.Papers.Paper02.PerturbedRevealProtocol.ofCoins` (`def`, L6346)

```lean
def DPTheory.Papers.Paper02.PerturbedRevealProtocol.ofCoins :
{n : ℕ} →
  {ΩB : Type u_1} →
    PMF (DPTheory.Papers.Paper02.Mask n) →
      (DPTheory.Papers.Paper02.SignVec n →
          ℤ → (r : DPTheory.Papers.Paper02.Mask n) → DPTheory.Papers.Paper02.RevealedView r → ℤ) →
        PMF ΩB →
          (DPTheory.Papers.Paper02.SignVec n →
              ℤ →
                (r : DPTheory.Papers.Paper02.Mask n) →
                  DPTheory.Papers.Paper02.RevealedView r →
                    ΩB → DPTheory.Papers.Paper02.HiddenView r) →
            DPTheory.Papers.Paper02.PerturbedRevealProtocol n
:=
fun {n} {ΩB} maskPMF honestOut μB reply =>
  { maskPMF := maskPMF, honestOut := honestOut,
    erasureReply := fun y z r xR => PMF.map (reply y z r xR) μB }
```

### `DPTheory.Papers.Paper02.bobProtocolOut` (`def`, L6358)

```lean
def DPTheory.Papers.Paper02.bobProtocolOut :
{n : ℕ} →
  DPTheory.Papers.Paper02.PerturbedRevealProtocol n →
    Bool →
      DPTheory.Papers.Paper02.SignVec n →
        ℤ → (r : DPTheory.Papers.Paper02.Mask n) → DPTheory.Papers.Paper02.RevealedView r → Option ℤ
:=
fun {n} Γ b y z r xR => if b = true then none else some (Γ.honestOut y z r xR)
```

### `DPTheory.Papers.Paper02.barrierTau` (`def`, L6364)

```lean
def DPTheory.Papers.Paper02.barrierTau :
ℝ → ℝ → ℕ → ℝ
:=
fun ε η m => 8 / √η * √↑m / ε
```

### `DPTheory.Papers.Paper02.barrierAliceTestStat` (`def`, L6379)

```lean
def DPTheory.Papers.Paper02.barrierAliceTestStat :
{n : ℕ} →
  (Fin n → ℤ) → (r : DPTheory.Papers.Paper02.Mask n) → DPTheory.Papers.Paper02.HiddenView r → ℤ
:=
fun {n} u1 r yHat => ∑ j, u1 ↑j * DPTheory.Papers.Paper02.signInt (yHat j)
```

### `DPTheory.Papers.Paper02.barrierAliceDetector` (`def`, L6385)

```lean
def DPTheory.Papers.Paper02.barrierAliceDetector :
{n : ℕ} →
  ℝ →
    ℝ →
      (Fin n → ℤ) →
        (r : DPTheory.Papers.Paper02.Mask n) → DPTheory.Papers.Paper02.HiddenView r → Bool
:=
fun {n} ε η u1 r yHat =>
  decide
    (↑(DPTheory.Papers.Paper02.barrierAliceTestStat u1 r yHat) <
      ↑(DPTheory.Papers.Paper02.hiddenCount r) -
        DPTheory.Papers.Paper02.barrierTau ε η (DPTheory.Papers.Paper02.hiddenCount r))
```

### `DPTheory.Papers.Paper02.barrierBobPredictor` (`def`, L6392)

```lean
def DPTheory.Papers.Paper02.barrierBobPredictor :
{n : ℕ} →
  DPTheory.Papers.Paper02.SignVec n →
    ℤ →
      (r : DPTheory.Papers.Paper02.Mask n) →
        DPTheory.Papers.Paper02.RevealedView r → DPTheory.Papers.Paper02.HiddenView r → ℝ
:=
fun {n} y z r xR yHat =>
  if DPTheory.Papers.Paper02.hiddenCount r = 0 then 0
  else
    (1 -
        2 * ↑(DPTheory.Papers.Paper02.pertCount r y yHat) /
          ↑(DPTheory.Papers.Paper02.hiddenCount r)) *
      ↑(z - DPTheory.Papers.Paper02.revealedInnerProd r xR y)
```

### `DPTheory.Papers.Paper02.probHonest` (`def`, L6402)

```lean
def DPTheory.Papers.Paper02.probHonest :
{n : ℕ} →
  DPTheory.Papers.Paper02.PerturbedRevealProtocol n →
    (ε : ℝ) →
      0 < ε →
        (ℓ' : ℝ) →
          0 < ℓ' →
            (DPTheory.Papers.Paper02.SignVec n →
                DPTheory.Papers.Paper02.SignVec n →
                  (r : DPTheory.Papers.Paper02.Mask n) →
                    (Fin n → ℤ) → ℤ → DPTheory.Papers.Paper02.HiddenView r → ℝ) →
              ℝ
:=
fun {n} Γ ε hε ℓ' hℓ' f =>
  DPTheory.Papers.Paper02.cubeAvg fun x =>
    DPTheory.Papers.Paper02.cubeAvg fun y =>
      DPTheory.Papers.Paper02.pmfAvg Γ.maskPMF fun r =>
        ∫ (p : (Fin n → ℤ) × ℤ),
          f x y r p.1 p.2
            (DPTheory.Papers.Paper02.hiddenView r
              y) ∂DPTheory.Papers.Paper02.cPrivAsymNoiseMeasure n ε hε ℓ' hℓ'
```

### `DPTheory.Papers.Paper02.probErasure` (`def`, L6414)

```lean
def DPTheory.Papers.Paper02.probErasure :
{n : ℕ} →
  DPTheory.Papers.Paper02.PerturbedRevealProtocol n →
    (ε : ℝ) →
      0 < ε →
        (ℓ' : ℝ) →
          0 < ℓ' →
            (DPTheory.Papers.Paper02.SignVec n →
                DPTheory.Papers.Paper02.SignVec n →
                  (r : DPTheory.Papers.Paper02.Mask n) →
                    (Fin n → ℤ) → ℤ → DPTheory.Papers.Paper02.HiddenView r → ℝ) →
              ℝ
:=
fun {n} Γ ε hε ℓ' hℓ' f =>
  DPTheory.Papers.Paper02.cubeAvg fun x =>
    DPTheory.Papers.Paper02.cubeAvg fun y =>
      DPTheory.Papers.Paper02.pmfAvg Γ.maskPMF fun r =>
        ∫ (p : (Fin n → ℤ) × ℤ),
          DPTheory.Papers.Paper02.pmfAvg
            (Γ.erasureReply y (DPTheory.Papers.Paper02.innerProdInt x y + p.2) r
              (DPTheory.Papers.Paper02.revealedView r x))
            fun yHat =>
            f x y r p.1 p.2 yHat ∂DPTheory.Papers.Paper02.cPrivAsymNoiseMeasure n ε hε ℓ' hℓ'
```

### `DPTheory.Papers.Paper02.protocolBeta` (`def`, L6429)

```lean
def DPTheory.Papers.Paper02.protocolBeta :
{n : ℕ} →
  DPTheory.Papers.Paper02.PerturbedRevealProtocol n → (ε : ℝ) → ℝ → (ℓ' : ℝ) → 0 < ε → 0 < ℓ' → ℝ
:=
fun {n} Γ ε η ℓ' hε hℓ' =>
  DPTheory.Papers.Paper02.probErasure Γ ε hε ℓ' hℓ' fun x y r x_1 x_2 yHat =>
    if
        DPTheory.Papers.Paper02.barrierTau ε η (DPTheory.Papers.Paper02.hiddenCount r) <
          ↑(DPTheory.Papers.Paper02.pertCount r y yHat) then
      1
    else 0
```

### `DPTheory.Papers.Paper02.protocolAliceFalsePos` (`def`, L6435)

```lean
def DPTheory.Papers.Paper02.protocolAliceFalsePos :
{n : ℕ} →
  DPTheory.Papers.Paper02.PerturbedRevealProtocol n → (ε : ℝ) → ℝ → (ℓ' : ℝ) → 0 < ε → 0 < ℓ' → ℝ
:=
fun {n} Γ ε η ℓ' hε hℓ' =>
  DPTheory.Papers.Paper02.probHonest Γ ε hε ℓ' hℓ' fun x y r ξ x_1 yHat =>
    DPTheory.Papers.Paper02.boolToReal
      (DPTheory.Papers.Paper02.barrierAliceDetector ε η
        (fun j => DPTheory.Papers.Paper02.signInt (y j) + ξ j) r yHat)
```

### `DPTheory.Papers.Paper02.protocolAliceTruePos` (`def`, L6441)

```lean
def DPTheory.Papers.Paper02.protocolAliceTruePos :
{n : ℕ} →
  DPTheory.Papers.Paper02.PerturbedRevealProtocol n → (ε : ℝ) → ℝ → (ℓ' : ℝ) → 0 < ε → 0 < ℓ' → ℝ
:=
fun {n} Γ ε η ℓ' hε hℓ' =>
  DPTheory.Papers.Paper02.probErasure Γ ε hε ℓ' hℓ' fun x y r ξ x_1 yHat =>
    DPTheory.Papers.Paper02.boolToReal
      (DPTheory.Papers.Paper02.barrierAliceDetector ε η
        (fun j => DPTheory.Papers.Paper02.signInt (y j) + ξ j) r yHat)
```

### `DPTheory.Papers.Paper02.protocolAliceAdv` (`def`, L6447)

```lean
def DPTheory.Papers.Paper02.protocolAliceAdv :
{n : ℕ} →
  DPTheory.Papers.Paper02.PerturbedRevealProtocol n → (ε : ℝ) → ℝ → (ℓ' : ℝ) → 0 < ε → 0 < ℓ' → ℝ
:=
fun {n} Γ ε η ℓ' hε hℓ' =>
  DPTheory.Papers.Paper02.protocolAliceTruePos Γ ε η ℓ' hε hℓ' -
    DPTheory.Papers.Paper02.protocolAliceFalsePos Γ ε η ℓ' hε hℓ'
```

### `DPTheory.Papers.Paper02.protocolBobSuccess` (`def`, L6453)

```lean
def DPTheory.Papers.Paper02.protocolBobSuccess :
{n : ℕ} →
  DPTheory.Papers.Paper02.PerturbedRevealProtocol n → (ε : ℝ) → ℝ → (ℓ' : ℝ) → 0 < ε → 0 < ℓ' → ℝ
:=
fun {n} Γ ε ℓ ℓ' hε hℓ' =>
  DPTheory.Papers.Paper02.probErasure Γ ε hε ℓ' hℓ' fun x y r x_1 e yHat =>
    if
        |↑(DPTheory.Papers.Paper02.aliceOutput r x yHat) -
              DPTheory.Papers.Paper02.barrierBobPredictor y
                (DPTheory.Papers.Paper02.innerProdInt x y + e) r
                (DPTheory.Papers.Paper02.revealedView r x) yHat| ≤
          1000 * ℓ then
      1
    else 0
```

### `DPTheory.Papers.Paper02.extendHidden` (`def`, L6558)

```lean
def DPTheory.Papers.Paper02.extendHidden :
{n : ℕ} → (r : DPTheory.Papers.Paper02.Mask n) → DPTheory.Papers.Paper02.HiddenView r → Fin n → Bool
:=
fun {n} r yHat j => if h : r j = false then yHat ⟨j, h⟩ else true
```

### `DPTheory.Papers.Paper02.xnorBool` (`def`, L6856)

```lean
def DPTheory.Papers.Paper02.xnorBool :
Bool → Bool → Bool
:=
fun a b => a == b
```

### `DPTheory.Papers.Paper02.hiddenIdxEquiv` (`def`, L6865)

```lean
def DPTheory.Papers.Paper02.hiddenIdxEquiv :
{n : ℕ} →
  (r : DPTheory.Papers.Paper02.Mask n) →
    Fin (DPTheory.Papers.Paper02.hiddenCount r) ≃ { j // r j = false }
:=
fun {n} r => (DPTheory.Papers.Paper02.hiddenSet r).equivFin.symm.trans (Equiv.subtypeEquivRight ⋯)
```

### `DPTheory.Papers.Paper02.signVecMaskProdEquiv` (`def`, L6871)

```lean
def DPTheory.Papers.Paper02.signVecMaskProdEquiv :
{n : ℕ} →
  (r : DPTheory.Papers.Paper02.Mask n) →
    DPTheory.Papers.Paper02.SignVec n →
      DPTheory.Papers.Paper02.SignVec n ≃
        DPTheory.Papers.Paper02.RevealedView r ×
          DPTheory.Papers.Paper02.SignVec (DPTheory.Papers.Paper02.hiddenCount r)
:=
fun {n} r y =>
  {
    toFun := fun x =>
      (DPTheory.Papers.Paper02.revealedView r x, fun k =>
        DPTheory.Papers.Paper02.xnorBool (x ↑((DPTheory.Papers.Paper02.hiddenIdxEquiv r) k))
          (y ↑((DPTheory.Papers.Paper02.hiddenIdxEquiv r) k))),
    invFun := fun p j =>
      if h : r j = true then p.1 ⟨j, h⟩
      else
        DPTheory.Papers.Paper02.xnorBool
          (p.2 ((DPTheory.Papers.Paper02.hiddenIdxEquiv r).symm ⟨j, ⋯⟩)) (y j),
    left_inv := ⋯, right_inv := ⋯ }
```

### `DPTheory.Papers.Paper02.pertFinset` (`def`, L6898)

```lean
def DPTheory.Papers.Paper02.pertFinset :
{n : ℕ} →
  (r : DPTheory.Papers.Paper02.Mask n) →
    DPTheory.Papers.Paper02.SignVec n →
      DPTheory.Papers.Paper02.HiddenView r → Finset (Fin (DPTheory.Papers.Paper02.hiddenCount r))
:=
fun {n} r y yHat =>
  {k |
    yHat ((DPTheory.Papers.Paper02.hiddenIdxEquiv r) k) ≠
      y ↑((DPTheory.Papers.Paper02.hiddenIdxEquiv r) k)}
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (241)

### `DPTheory.Papers.Paper02.signInt_true` (`theorem`, L58)

```lean
theorem DPTheory.Papers.Paper02.signInt_true :
DPTheory.Papers.Paper02.signInt true = 1
```

### `DPTheory.Papers.Paper02.signInt_false` (`theorem`, L59)

```lean
theorem DPTheory.Papers.Paper02.signInt_false :
DPTheory.Papers.Paper02.signInt false = -1
```

### `DPTheory.Papers.Paper02.signInt_not` (`theorem`, L60)

```lean
theorem DPTheory.Papers.Paper02.signInt_not :
∀ (b : Bool), (DPTheory.Papers.Paper02.signInt !b) = -DPTheory.Papers.Paper02.signInt b
```

### `DPTheory.Papers.Paper02.signInt_mul_self` (`theorem`, L61)

```lean
theorem DPTheory.Papers.Paper02.signInt_mul_self :
∀ (b : Bool), DPTheory.Papers.Paper02.signInt b * DPTheory.Papers.Paper02.signInt b = 1
```

### `DPTheory.Papers.Paper02.signInt_cast` (`theorem`, L62)

```lean
theorem DPTheory.Papers.Paper02.signInt_cast :
∀ (b : Bool), ↑(DPTheory.Papers.Paper02.signInt b) = DPTheory.Papers.Paper02.signReal b
```

### `DPTheory.Papers.Paper02.signReal_true` (`theorem`, L64)

```lean
theorem DPTheory.Papers.Paper02.signReal_true :
DPTheory.Papers.Paper02.signReal true = 1
```

### `DPTheory.Papers.Paper02.signReal_false` (`theorem`, L65)

```lean
theorem DPTheory.Papers.Paper02.signReal_false :
DPTheory.Papers.Paper02.signReal false = -1
```

### `DPTheory.Papers.Paper02.signReal_not` (`theorem`, L66)

```lean
theorem DPTheory.Papers.Paper02.signReal_not :
∀ (b : Bool), (DPTheory.Papers.Paper02.signReal !b) = -DPTheory.Papers.Paper02.signReal b
```

### `DPTheory.Papers.Paper02.signReal_sq` (`theorem`, L67)

```lean
theorem DPTheory.Papers.Paper02.signReal_sq :
∀ (b : Bool), DPTheory.Papers.Paper02.signReal b ^ 2 = 1
```

### `DPTheory.Papers.Paper02.boolToReal_mem_Icc` (`theorem`, L69)

```lean
theorem DPTheory.Papers.Paper02.boolToReal_mem_Icc :
∀ (b : Bool), DPTheory.Papers.Paper02.boolToReal b ∈ Set.Icc 0 1
```

### `DPTheory.Papers.Paper02.flipCoord_apply_self` (`theorem`, L80)

```lean
theorem DPTheory.Papers.Paper02.flipCoord_apply_self :
∀ {n : ℕ} (z : DPTheory.Papers.Paper02.SignVec n) (i : Fin n),
  DPTheory.Papers.Paper02.flipCoord z i i = !z i
```

### `DPTheory.Papers.Paper02.flipCoord_apply_ne` (`theorem`, L84)

```lean
theorem DPTheory.Papers.Paper02.flipCoord_apply_ne :
∀ {n : ℕ} (z : DPTheory.Papers.Paper02.SignVec n) {i j : Fin n},
  j ≠ i → DPTheory.Papers.Paper02.flipCoord z i j = z j
```

### `DPTheory.Papers.Paper02.flipCoord_involutive` (`theorem`, L88)

```lean
theorem DPTheory.Papers.Paper02.flipCoord_involutive :
∀ {n : ℕ} (i : Fin n), Function.Involutive fun z => DPTheory.Papers.Paper02.flipCoord z i
```

### `DPTheory.Papers.Paper02.setCoord_self` (`theorem`, L96)

```lean
theorem DPTheory.Papers.Paper02.setCoord_self :
∀ {n : ℕ} (z : DPTheory.Papers.Paper02.SignVec n) (i : Fin n),
  DPTheory.Papers.Paper02.setCoord z i (z i) = z
```

### `DPTheory.Papers.Paper02.setCoord_not` (`theorem`, L103)

```lean
theorem DPTheory.Papers.Paper02.setCoord_not :
∀ {n : ℕ} (z : DPTheory.Papers.Paper02.SignVec n) (i : Fin n),
  (DPTheory.Papers.Paper02.setCoord z i !z i) = DPTheory.Papers.Paper02.flipCoord z i
```

### `DPTheory.Papers.Paper02.setCoord_eq_of_ne` (`theorem`, L106)

```lean
theorem DPTheory.Papers.Paper02.setCoord_eq_of_ne :
∀ {n : ℕ} {z z' : DPTheory.Papers.Paper02.SignVec n} {i : Fin n} (b : Bool),
  (∀ (j : Fin n), j ≠ i → z j = z' j) →
    DPTheory.Papers.Paper02.setCoord z i b = DPTheory.Papers.Paper02.setCoord z' i b
```

### `DPTheory.Papers.Paper02.hammingAdj_flipCoord` (`theorem`, L113)

```lean
theorem DPTheory.Papers.Paper02.hammingAdj_flipCoord :
∀ {n : ℕ} (z : DPTheory.Papers.Paper02.SignVec n) (i : Fin n),
  DPTheory.HammingAdj z (DPTheory.Papers.Paper02.flipCoord z i)
```

### `DPTheory.Papers.Paper02.cubeAvg_const` (`theorem`, L145)

```lean
theorem DPTheory.Papers.Paper02.cubeAvg_const :
∀ {A : Type u_1} [inst : Fintype A] [Nonempty A] (c : ℝ),
  (DPTheory.Papers.Paper02.cubeAvg fun x => c) = c
```

### `DPTheory.Papers.Paper02.cubeAvg_add` (`theorem`, L151)

```lean
theorem DPTheory.Papers.Paper02.cubeAvg_add :
∀ {A : Type u_1} [inst : Fintype A] (f g : A → ℝ),
  (DPTheory.Papers.Paper02.cubeAvg fun a => f a + g a) =
    DPTheory.Papers.Paper02.cubeAvg f + DPTheory.Papers.Paper02.cubeAvg g
```

### `DPTheory.Papers.Paper02.cubeAvg_sub` (`theorem`, L156)

```lean
theorem DPTheory.Papers.Paper02.cubeAvg_sub :
∀ {A : Type u_1} [inst : Fintype A] (f g : A → ℝ),
  (DPTheory.Papers.Paper02.cubeAvg fun a => f a - g a) =
    DPTheory.Papers.Paper02.cubeAvg f - DPTheory.Papers.Paper02.cubeAvg g
```

### `DPTheory.Papers.Paper02.cubeAvg_mul_left` (`theorem`, L161)

```lean
theorem DPTheory.Papers.Paper02.cubeAvg_mul_left :
∀ {A : Type u_1} [inst : Fintype A] (c : ℝ) (f : A → ℝ),
  (DPTheory.Papers.Paper02.cubeAvg fun a => c * f a) = c * DPTheory.Papers.Paper02.cubeAvg f
```

### `DPTheory.Papers.Paper02.cubeAvg_le_cubeAvg` (`theorem`, L166)

```lean
theorem DPTheory.Papers.Paper02.cubeAvg_le_cubeAvg :
∀ {A : Type u_1} [inst : Fintype A] {f g : A → ℝ},
  (∀ (a : A), f a ≤ g a) → DPTheory.Papers.Paper02.cubeAvg f ≤ DPTheory.Papers.Paper02.cubeAvg g
```

### `DPTheory.Papers.Paper02.cubeAvg_nonneg` (`theorem`, L171)

```lean
theorem DPTheory.Papers.Paper02.cubeAvg_nonneg :
∀ {A : Type u_1} [inst : Fintype A] {f : A → ℝ},
  (∀ (a : A), 0 ≤ f a) → 0 ≤ DPTheory.Papers.Paper02.cubeAvg f
```

### `DPTheory.Papers.Paper02.abs_cubeAvg_le` (`theorem`, L176)

```lean
theorem DPTheory.Papers.Paper02.abs_cubeAvg_le :
∀ {A : Type u_1} [inst : Fintype A] (f : A → ℝ),
  |DPTheory.Papers.Paper02.cubeAvg f| ≤ DPTheory.Papers.Paper02.cubeAvg fun a => |f a|
```

### `DPTheory.Papers.Paper02.cubeAvg_congr_equiv` (`theorem`, L182)

```lean
theorem DPTheory.Papers.Paper02.cubeAvg_congr_equiv :
∀ {A : Type u_1} {B : Type u_2} [inst : Fintype A] [inst_1 : Fintype B] (e : A ≃ B) (f : B → ℝ),
  (DPTheory.Papers.Paper02.cubeAvg fun a => f (e a)) = DPTheory.Papers.Paper02.cubeAvg f
```

### `DPTheory.Papers.Paper02.cubeAvg_prod` (`theorem`, L187)

```lean
theorem DPTheory.Papers.Paper02.cubeAvg_prod :
∀ {A : Type u_1} {B : Type u_2} [inst : Fintype A] [inst_1 : Fintype B] (f : A × B → ℝ),
  DPTheory.Papers.Paper02.cubeAvg f =
    DPTheory.Papers.Paper02.cubeAvg fun a => DPTheory.Papers.Paper02.cubeAvg fun b => f (a, b)
```

### `DPTheory.Papers.Paper02.cubeAvg_prod_left` (`theorem`, L193)

```lean
theorem DPTheory.Papers.Paper02.cubeAvg_prod_left :
∀ {A : Type u_1} {B : Type u_2} [inst : Fintype A] [inst_1 : Fintype B] [Nonempty B] (f : A → ℝ),
  (DPTheory.Papers.Paper02.cubeAvg fun p => f p.1) = DPTheory.Papers.Paper02.cubeAvg f
```

### `DPTheory.Papers.Paper02.cubeAvg_prod_right` (`theorem`, L198)

```lean
theorem DPTheory.Papers.Paper02.cubeAvg_prod_right :
∀ {A : Type u_1} {B : Type u_2} [inst : Fintype A] [inst_1 : Fintype B] [Nonempty A] (g : B → ℝ),
  (DPTheory.Papers.Paper02.cubeAvg fun p => g p.2) = DPTheory.Papers.Paper02.cubeAvg g
```

### `DPTheory.Papers.Paper02.cubeAvg_prod_mul` (`theorem`, L203)

```lean
theorem DPTheory.Papers.Paper02.cubeAvg_prod_mul :
∀ {A : Type u_1} {B : Type u_2} [inst : Fintype A] [inst_1 : Fintype B] (f : A → ℝ) (g : B → ℝ),
  (DPTheory.Papers.Paper02.cubeAvg fun p => f p.1 * g p.2) =
    DPTheory.Papers.Paper02.cubeAvg f * DPTheory.Papers.Paper02.cubeAvg g
```

### `DPTheory.Papers.Paper02.cubeVar_nonneg` (`theorem`, L210)

```lean
theorem DPTheory.Papers.Paper02.cubeVar_nonneg :
∀ {A : Type u_1} [inst : Fintype A] (f : A → ℝ), 0 ≤ DPTheory.Papers.Paper02.cubeVar f
```

### `DPTheory.Papers.Paper02.cubeVar_eq_avg_sq_sub_sq_avg` (`theorem`, L213)

```lean
theorem DPTheory.Papers.Paper02.cubeVar_eq_avg_sq_sub_sq_avg :
∀ {A : Type u_1} [inst : Fintype A] [Nonempty A] (f : A → ℝ),
  DPTheory.Papers.Paper02.cubeVar f =
    (DPTheory.Papers.Paper02.cubeAvg fun a => f a ^ 2) - DPTheory.Papers.Paper02.cubeAvg f ^ 2
```

### `DPTheory.Papers.Paper02.sq_cubeAvg_le_cubeAvg_sq` (`theorem`, L222)

```lean
theorem DPTheory.Papers.Paper02.sq_cubeAvg_le_cubeAvg_sq :
∀ {A : Type u_1} [inst : Fintype A] [Nonempty A] (f : A → ℝ),
  DPTheory.Papers.Paper02.cubeAvg f ^ 2 ≤ DPTheory.Papers.Paper02.cubeAvg fun a => f a ^ 2
```

### `DPTheory.Papers.Paper02.cubeVar_le_quarter_of_mem_Icc` (`theorem`, L229)

```lean
theorem DPTheory.Papers.Paper02.cubeVar_le_quarter_of_mem_Icc :
∀ {A : Type u_1} [inst : Fintype A] [Nonempty A] {f : A → ℝ},
  (∀ (a : A), f a ∈ Set.Icc 0 1) → DPTheory.Papers.Paper02.cubeVar f ≤ 1 / 4
```

### `DPTheory.Papers.Paper02.cubeAvg_pi_eval` (`theorem`, L254)

```lean
theorem DPTheory.Papers.Paper02.cubeAvg_pi_eval :
∀ {s : ℕ} {A : Type u_1} [inst : Fintype A] [Nonempty A] (ℓ : Fin s) (f : A → ℝ),
  (DPTheory.Papers.Paper02.cubeAvg fun a => f (a ℓ)) = DPTheory.Papers.Paper02.cubeAvg f
```

### `DPTheory.Papers.Paper02.cubeAvg_pi_mul_ne` (`theorem`, L270)

```lean
theorem DPTheory.Papers.Paper02.cubeAvg_pi_mul_ne :
∀ {s : ℕ} {A : Type u_1} [inst : Fintype A] [Nonempty A] {ℓ₁ ℓ₂ : Fin s},
  ℓ₁ ≠ ℓ₂ →
    ∀ (f g : A → ℝ),
      (DPTheory.Papers.Paper02.cubeAvg fun a => f (a ℓ₁) * g (a ℓ₂)) =
        DPTheory.Papers.Paper02.cubeAvg f * DPTheory.Papers.Paper02.cubeAvg g
```

### `DPTheory.Papers.Paper02.cubeAvg_finset_sum` (`theorem`, L291)

```lean
theorem DPTheory.Papers.Paper02.cubeAvg_finset_sum :
∀ {ι : Type u_1} {A : Type u_2} [inst : Fintype A] (S : Finset ι) (f : ι → A → ℝ),
  (DPTheory.Papers.Paper02.cubeAvg fun a => ∑ i ∈ S, f i a) =
    ∑ i ∈ S, DPTheory.Papers.Paper02.cubeAvg (f i)
```

### `DPTheory.Papers.Paper02.cubeAvg_weightedSum` (`theorem`, L297)

```lean
theorem DPTheory.Papers.Paper02.cubeAvg_weightedSum :
∀ {s : ℕ} {A : Type u_1} [inst : Fintype A] [Nonempty A] (θ : Fin s → ℝ) (f : A → ℝ),
  (DPTheory.Papers.Paper02.cubeAvg fun a => ∑ ℓ, θ ℓ * f (a ℓ)) =
    (∑ ℓ, θ ℓ) * DPTheory.Papers.Paper02.cubeAvg f
```

### `DPTheory.Papers.Paper02.cubeVar_weightedSum` (`theorem`, L305)

```lean
theorem DPTheory.Papers.Paper02.cubeVar_weightedSum :
∀ {s : ℕ} {A : Type u_1} [inst : Fintype A] [Nonempty A] (θ : Fin s → ℝ) (f : A → ℝ),
  (DPTheory.Papers.Paper02.cubeVar fun a => ∑ ℓ, θ ℓ * f (a ℓ)) =
    (∑ ℓ, θ ℓ ^ 2) * DPTheory.Papers.Paper02.cubeVar f
```

### `DPTheory.Papers.Paper02.cubeAvg_weightedSum_sub_sq` (`theorem`, L346)

```lean
theorem DPTheory.Papers.Paper02.cubeAvg_weightedSum_sub_sq :
∀ {s : ℕ} {A : Type u_1} {B : Type u_2} [inst : Fintype A] [Nonempty A] [inst_2 : Fintype B]
  [Nonempty B] (θ : Fin s → ℝ),
  ∑ ℓ, θ ℓ = 1 →
    ∀ (f : A → ℝ) (g : B → ℝ),
      (DPTheory.Papers.Paper02.cubeAvg fun p => (∑ ℓ, θ ℓ * f (p.1 ℓ) - ∑ ℓ, θ ℓ * g (p.2 ℓ)) ^ 2) =
        (DPTheory.Papers.Paper02.cubeAvg f - DPTheory.Papers.Paper02.cubeAvg g) ^ 2 +
          (∑ ℓ, θ ℓ ^ 2) * (DPTheory.Papers.Paper02.cubeVar f + DPTheory.Papers.Paper02.cubeVar g)
```

### `DPTheory.Papers.Paper02.summable_pmf_toReal` (`theorem`, L396)

```lean
theorem DPTheory.Papers.Paper02.summable_pmf_toReal :
∀ {α : Type u_1} (μ : PMF α), Summable fun a => (μ a).toReal
```

### `DPTheory.Papers.Paper02.tsum_pmf_toReal` (`theorem`, L400)

```lean
theorem DPTheory.Papers.Paper02.tsum_pmf_toReal :
∀ {α : Type u_1} (μ : PMF α), ∑' (a : α), (μ a).toReal = 1
```

### `DPTheory.Papers.Paper02.summable_pmf_mul_of_bounded` (`theorem`, L408)

```lean
theorem DPTheory.Papers.Paper02.summable_pmf_mul_of_bounded :
∀ {α : Type u_1} (μ : PMF α) {f : α → ℝ} {C : ℝ},
  (∀ (a : α), |f a| ≤ C) → Summable fun a => (μ a).toReal * f a
```

### `DPTheory.Papers.Paper02.pmfExp_const` (`theorem`, L416)

```lean
theorem DPTheory.Papers.Paper02.pmfExp_const :
∀ {α : Type u_1} (μ : PMF α) (c : ℝ), (DPTheory.Papers.Paper02.pmfExp μ fun x => c) = c
```

### `DPTheory.Papers.Paper02.pmfExp_add` (`theorem`, L421)

```lean
theorem DPTheory.Papers.Paper02.pmfExp_add :
∀ {α : Type u_1} (μ : PMF α) {f g : α → ℝ},
  (Summable fun a => (μ a).toReal * f a) →
    (Summable fun a => (μ a).toReal * g a) →
      (DPTheory.Papers.Paper02.pmfExp μ fun a => f a + g a) =
        DPTheory.Papers.Paper02.pmfExp μ f + DPTheory.Papers.Paper02.pmfExp μ g
```

### `DPTheory.Papers.Paper02.pmfExp_sub` (`theorem`, L429)

```lean
theorem DPTheory.Papers.Paper02.pmfExp_sub :
∀ {α : Type u_1} (μ : PMF α) {f g : α → ℝ},
  (Summable fun a => (μ a).toReal * f a) →
    (Summable fun a => (μ a).toReal * g a) →
      (DPTheory.Papers.Paper02.pmfExp μ fun a => f a - g a) =
        DPTheory.Papers.Paper02.pmfExp μ f - DPTheory.Papers.Paper02.pmfExp μ g
```

### `DPTheory.Papers.Paper02.pmfExp_mul_left` (`theorem`, L437)

```lean
theorem DPTheory.Papers.Paper02.pmfExp_mul_left :
∀ {α : Type u_1} (μ : PMF α) (c : ℝ) (f : α → ℝ),
  (DPTheory.Papers.Paper02.pmfExp μ fun a => c * f a) = c * DPTheory.Papers.Paper02.pmfExp μ f
```

### `DPTheory.Papers.Paper02.pmfExp_le` (`theorem`, L444)

```lean
theorem DPTheory.Papers.Paper02.pmfExp_le :
∀ {α : Type u_1} (μ : PMF α) {f g : α → ℝ},
  (Summable fun a => (μ a).toReal * f a) →
    (Summable fun a => (μ a).toReal * g a) →
      (∀ (a : α), f a ≤ g a) →
        DPTheory.Papers.Paper02.pmfExp μ f ≤ DPTheory.Papers.Paper02.pmfExp μ g
```

### `DPTheory.Papers.Paper02.pmfExp_nonneg` (`theorem`, L451)

```lean
theorem DPTheory.Papers.Paper02.pmfExp_nonneg :
∀ {α : Type u_1} (μ : PMF α) {f : α → ℝ},
  (∀ (a : α), 0 ≤ f a) → 0 ≤ DPTheory.Papers.Paper02.pmfExp μ f
```

### `DPTheory.Papers.Paper02.abs_pmfExp_le` (`theorem`, L455)

```lean
theorem DPTheory.Papers.Paper02.abs_pmfExp_le :
∀ {α : Type u_1} (μ : PMF α) {f : α → ℝ} {C : ℝ},
  (∀ (a : α), |f a| ≤ C) →
    |DPTheory.Papers.Paper02.pmfExp μ f| ≤ DPTheory.Papers.Paper02.pmfExp μ fun a => |f a|
```

### `DPTheory.Papers.Paper02.sq_pmfExp_le_pmfExp_sq` (`theorem`, L467)

```lean
theorem DPTheory.Papers.Paper02.sq_pmfExp_le_pmfExp_sq :
∀ {α : Type u_1} (μ : PMF α) {f : α → ℝ} {C : ℝ},
  (∀ (a : α), |f a| ≤ C) →
    DPTheory.Papers.Paper02.pmfExp μ f ^ 2 ≤ DPTheory.Papers.Paper02.pmfExp μ fun a => f a ^ 2
```

### `DPTheory.Papers.Paper02.pmfExp_eq_pmfAvg` (`theorem`, L520)

```lean
theorem DPTheory.Papers.Paper02.pmfExp_eq_pmfAvg :
∀ {α : Type u_1} [inst : Fintype α] (μ : PMF α) (f : α → ℝ),
  DPTheory.Papers.Paper02.pmfExp μ f = DPTheory.Papers.Paper02.pmfAvg μ f
```

### `DPTheory.Papers.Paper02.pmfAvg_one` (`theorem`, L524)

```lean
theorem DPTheory.Papers.Paper02.pmfAvg_one :
∀ {α : Type u_1} [inst : Fintype α] (μ : PMF α), (DPTheory.Papers.Paper02.pmfAvg μ fun x => 1) = 1
```

### `DPTheory.Papers.Paper02.pmfAvg_const` (`theorem`, L527)

```lean
theorem DPTheory.Papers.Paper02.pmfAvg_const :
∀ {α : Type u_1} [inst : Fintype α] (μ : PMF α) (c : ℝ),
  (DPTheory.Papers.Paper02.pmfAvg μ fun x => c) = c
```

### `DPTheory.Papers.Paper02.pmfAvg_add` (`theorem`, L531)

```lean
theorem DPTheory.Papers.Paper02.pmfAvg_add :
∀ {α : Type u_1} [inst : Fintype α] (μ : PMF α) (f g : α → ℝ),
  (DPTheory.Papers.Paper02.pmfAvg μ fun a => f a + g a) =
    DPTheory.Papers.Paper02.pmfAvg μ f + DPTheory.Papers.Paper02.pmfAvg μ g
```

### `DPTheory.Papers.Paper02.pmfAvg_sub` (`theorem`, L535)

```lean
theorem DPTheory.Papers.Paper02.pmfAvg_sub :
∀ {α : Type u_1} [inst : Fintype α] (μ : PMF α) (f g : α → ℝ),
  (DPTheory.Papers.Paper02.pmfAvg μ fun a => f a - g a) =
    DPTheory.Papers.Paper02.pmfAvg μ f - DPTheory.Papers.Paper02.pmfAvg μ g
```

### `DPTheory.Papers.Paper02.pmfAvg_mul_left` (`theorem`, L539)

```lean
theorem DPTheory.Papers.Paper02.pmfAvg_mul_left :
∀ {α : Type u_1} [inst : Fintype α] (μ : PMF α) (c : ℝ) (f : α → ℝ),
  (DPTheory.Papers.Paper02.pmfAvg μ fun a => c * f a) = c * DPTheory.Papers.Paper02.pmfAvg μ f
```

### `DPTheory.Papers.Paper02.pmfAvg_finset_sum` (`theorem`, L543)

```lean
theorem DPTheory.Papers.Paper02.pmfAvg_finset_sum :
∀ {ι : Type u_1} {α : Type u_2} [inst : Fintype α] (μ : PMF α) (S : Finset ι) (f : ι → α → ℝ),
  (DPTheory.Papers.Paper02.pmfAvg μ fun a => ∑ i ∈ S, f i a) =
    ∑ i ∈ S, DPTheory.Papers.Paper02.pmfAvg μ (f i)
```

### `DPTheory.Papers.Paper02.pmfAvg_le_pmfAvg` (`theorem`, L549)

```lean
theorem DPTheory.Papers.Paper02.pmfAvg_le_pmfAvg :
∀ {α : Type u_1} [inst : Fintype α] (μ : PMF α) {f g : α → ℝ},
  (∀ (a : α), f a ≤ g a) → DPTheory.Papers.Paper02.pmfAvg μ f ≤ DPTheory.Papers.Paper02.pmfAvg μ g
```

### `DPTheory.Papers.Paper02.pmfAvg_nonneg` (`theorem`, L554)

```lean
theorem DPTheory.Papers.Paper02.pmfAvg_nonneg :
∀ {α : Type u_1} [inst : Fintype α] (μ : PMF α) {f : α → ℝ},
  (∀ (a : α), 0 ≤ f a) → 0 ≤ DPTheory.Papers.Paper02.pmfAvg μ f
```

### `DPTheory.Papers.Paper02.abs_pmfAvg_le` (`theorem`, L559)

```lean
theorem DPTheory.Papers.Paper02.abs_pmfAvg_le :
∀ {α : Type u_1} [inst : Fintype α] (μ : PMF α) (f : α → ℝ),
  |DPTheory.Papers.Paper02.pmfAvg μ f| ≤ DPTheory.Papers.Paper02.pmfAvg μ fun a => |f a|
```

### `DPTheory.Papers.Paper02.pmfVar_nonneg` (`theorem`, L568)

```lean
theorem DPTheory.Papers.Paper02.pmfVar_nonneg :
∀ {α : Type u_1} [inst : Fintype α] (μ : PMF α) (f : α → ℝ), 0 ≤ DPTheory.Papers.Paper02.pmfVar μ f
```

### `DPTheory.Papers.Paper02.pmfVar_eq_avg_sq_sub_sq_avg` (`theorem`, L571)

```lean
theorem DPTheory.Papers.Paper02.pmfVar_eq_avg_sq_sub_sq_avg :
∀ {α : Type u_1} [inst : Fintype α] (μ : PMF α) (f : α → ℝ),
  DPTheory.Papers.Paper02.pmfVar μ f =
    (DPTheory.Papers.Paper02.pmfAvg μ fun a => f a ^ 2) - DPTheory.Papers.Paper02.pmfAvg μ f ^ 2
```

### `DPTheory.Papers.Paper02.sq_pmfAvg_le_pmfAvg_sq` (`theorem`, L579)

```lean
theorem DPTheory.Papers.Paper02.sq_pmfAvg_le_pmfAvg_sq :
∀ {α : Type u_1} [inst : Fintype α] (μ : PMF α) (f : α → ℝ),
  DPTheory.Papers.Paper02.pmfAvg μ f ^ 2 ≤ DPTheory.Papers.Paper02.pmfAvg μ fun a => f a ^ 2
```

### `DPTheory.Papers.Paper02.pmfVar_le_quarter_of_mem_Icc` (`theorem`, L585)

```lean
theorem DPTheory.Papers.Paper02.pmfVar_le_quarter_of_mem_Icc :
∀ {α : Type u_1} [inst : Fintype α] (μ : PMF α) {f : α → ℝ},
  (∀ (a : α), f a ∈ Set.Icc 0 1) → DPTheory.Papers.Paper02.pmfVar μ f ≤ 1 / 4
```

### `DPTheory.Papers.Paper02.pmfAvg_prod` (`theorem`, L594)

```lean
theorem DPTheory.Papers.Paper02.pmfAvg_prod :
∀ {A : Type u_1} {B : Type u_2} [inst : Fintype A] [inst_1 : Fintype B] (μ : PMF A) (ν : PMF B)
  (f : A × B → ℝ),
  DPTheory.Papers.Paper02.pmfAvg (DPTheory.Papers.Paper02.prodPMF μ ν) f =
    DPTheory.Papers.Paper02.pmfAvg μ fun a => DPTheory.Papers.Paper02.pmfAvg ν fun b => f (a, b)
```

### `DPTheory.Papers.Paper02.pmfAvg_prod_left` (`theorem`, L605)

```lean
theorem DPTheory.Papers.Paper02.pmfAvg_prod_left :
∀ {A : Type u_1} {B : Type u_2} [inst : Fintype A] [inst_1 : Fintype B] (μ : PMF A) (ν : PMF B)
  (f : A → ℝ),
  (DPTheory.Papers.Paper02.pmfAvg (DPTheory.Papers.Paper02.prodPMF μ ν) fun p => f p.1) =
    DPTheory.Papers.Paper02.pmfAvg μ f
```

### `DPTheory.Papers.Paper02.pmfAvg_prod_right` (`theorem`, L610)

```lean
theorem DPTheory.Papers.Paper02.pmfAvg_prod_right :
∀ {A : Type u_1} {B : Type u_2} [inst : Fintype A] [inst_1 : Fintype B] (μ : PMF A) (ν : PMF B)
  (g : B → ℝ),
  (DPTheory.Papers.Paper02.pmfAvg (DPTheory.Papers.Paper02.prodPMF μ ν) fun p => g p.2) =
    DPTheory.Papers.Paper02.pmfAvg ν g
```

### `DPTheory.Papers.Paper02.pmfAvg_prod_mul` (`theorem`, L616)

```lean
theorem DPTheory.Papers.Paper02.pmfAvg_prod_mul :
∀ {A : Type u_1} {B : Type u_2} [inst : Fintype A] [inst_1 : Fintype B] (μ : PMF A) (ν : PMF B)
  (f : A → ℝ) (g : B → ℝ),
  (DPTheory.Papers.Paper02.pmfAvg (DPTheory.Papers.Paper02.prodPMF μ ν) fun p => f p.1 * g p.2) =
    DPTheory.Papers.Paper02.pmfAvg μ f * DPTheory.Papers.Paper02.pmfAvg ν g
```

### `DPTheory.Papers.Paper02.pmfAvg_iid_eval` (`theorem`, L626)

```lean
theorem DPTheory.Papers.Paper02.pmfAvg_iid_eval :
∀ {s : ℕ} {A : Type u_1} [inst : Fintype A] (ν : PMF A) (ℓ : Fin s) (f : A → ℝ),
  (DPTheory.Papers.Paper02.pmfAvg (DPTheory.Papers.Paper02.iidPMF s ν) fun a => f (a ℓ)) =
    DPTheory.Papers.Paper02.pmfAvg ν f
```

### `DPTheory.Papers.Paper02.pmfAvg_iid_mul_ne` (`theorem`, L658)

```lean
theorem DPTheory.Papers.Paper02.pmfAvg_iid_mul_ne :
∀ {s : ℕ} {A : Type u_1} [inst : Fintype A] (ν : PMF A) {ℓ₁ ℓ₂ : Fin s},
  ℓ₁ ≠ ℓ₂ →
    ∀ (f g : A → ℝ),
      (DPTheory.Papers.Paper02.pmfAvg (DPTheory.Papers.Paper02.iidPMF s ν) fun a =>
          f (a ℓ₁) * g (a ℓ₂)) =
        DPTheory.Papers.Paper02.pmfAvg ν f * DPTheory.Papers.Paper02.pmfAvg ν g
```

### `DPTheory.Papers.Paper02.pmfAvg_iid_weightedSum` (`theorem`, L691)

```lean
theorem DPTheory.Papers.Paper02.pmfAvg_iid_weightedSum :
∀ {s : ℕ} {A : Type u_1} [inst : Fintype A] (ν : PMF A) (θ : Fin s → ℝ) (f : A → ℝ),
  (DPTheory.Papers.Paper02.pmfAvg (DPTheory.Papers.Paper02.iidPMF s ν) fun a =>
      ∑ ℓ, θ ℓ * f (a ℓ)) =
    (∑ ℓ, θ ℓ) * DPTheory.Papers.Paper02.pmfAvg ν f
```

### `DPTheory.Papers.Paper02.pmfVar_iid_weightedSum` (`theorem`, L698)

```lean
theorem DPTheory.Papers.Paper02.pmfVar_iid_weightedSum :
∀ {s : ℕ} {A : Type u_1} [inst : Fintype A] (ν : PMF A) (θ : Fin s → ℝ) (f : A → ℝ),
  (DPTheory.Papers.Paper02.pmfVar (DPTheory.Papers.Paper02.iidPMF s ν) fun a =>
      ∑ ℓ, θ ℓ * f (a ℓ)) =
    (∑ ℓ, θ ℓ ^ 2) * DPTheory.Papers.Paper02.pmfVar ν f
```

### `DPTheory.Papers.Paper02.pmfAvg_weightedSum_sub_sq` (`theorem`, L736)

```lean
theorem DPTheory.Papers.Paper02.pmfAvg_weightedSum_sub_sq :
∀ {s : ℕ} {A : Type u_1} {B : Type u_2} [inst : Fintype A] [inst_1 : Fintype B] (ν₁ : PMF A)
  (ν₂ : PMF B) (θ : Fin s → ℝ),
  ∑ ℓ, θ ℓ = 1 →
    ∀ (f : A → ℝ) (g : B → ℝ),
      (DPTheory.Papers.Paper02.pmfAvg
          (DPTheory.Papers.Paper02.prodPMF (DPTheory.Papers.Paper02.iidPMF s ν₁)
            (DPTheory.Papers.Paper02.iidPMF s ν₂))
          fun p => (∑ ℓ, θ ℓ * f (p.1 ℓ) - ∑ ℓ, θ ℓ * g (p.2 ℓ)) ^ 2) =
        (DPTheory.Papers.Paper02.pmfAvg ν₁ f - DPTheory.Papers.Paper02.pmfAvg ν₂ g) ^ 2 +
          (∑ ℓ, θ ℓ ^ 2) *
            (DPTheory.Papers.Paper02.pmfVar ν₁ f + DPTheory.Papers.Paper02.pmfVar ν₂ g)
```

### `DPTheory.Papers.Paper02.dyadicGrid_pos` (`theorem`, L792)

```lean
theorem DPTheory.Papers.Paper02.dyadicGrid_pos :
∀ (s : ℕ), 0 < DPTheory.Papers.Paper02.dyadicGrid s
```

### `DPTheory.Papers.Paper02.le_dyadicGrid` (`theorem`, L795)

```lean
theorem DPTheory.Papers.Paper02.le_dyadicGrid :
∀ (s : ℕ), s ≤ DPTheory.Papers.Paper02.dyadicGrid s
```

### `DPTheory.Papers.Paper02.dyadicGrid_lt_two_mul` (`theorem`, L798)

```lean
theorem DPTheory.Papers.Paper02.dyadicGrid_lt_two_mul :
∀ {s : ℕ}, 0 < s → DPTheory.Papers.Paper02.dyadicGrid s < 2 * s
```

### `DPTheory.Papers.Paper02.card_fin_filter_lt` (`theorem`, L811)

```lean
theorem DPTheory.Papers.Paper02.card_fin_filter_lt :
∀ {s k : ℕ}, k ≤ s → {ℓ | ↑ℓ < k}.card = k
```

### `DPTheory.Papers.Paper02.sum_dyadicWeightInt` (`theorem`, L834)

```lean
theorem DPTheory.Papers.Paper02.sum_dyadicWeightInt :
∀ {s : ℕ},
  0 < s → ∑ ℓ, DPTheory.Papers.Paper02.dyadicWeightInt s ℓ = DPTheory.Papers.Paper02.dyadicGrid s
```

### `DPTheory.Papers.Paper02.sum_dyadicWeight` (`theorem`, L848)

```lean
theorem DPTheory.Papers.Paper02.sum_dyadicWeight :
∀ {s : ℕ}, 0 < s → ∑ ℓ, DPTheory.Papers.Paper02.dyadicWeight s ℓ = 1
```

### `DPTheory.Papers.Paper02.sum_dyadicWeight_sq` (`theorem`, L856)

```lean
theorem DPTheory.Papers.Paper02.sum_dyadicWeight_sq :
∀ {s : ℕ},
  0 < s →
    ∑ ℓ, DPTheory.Papers.Paper02.dyadicWeight s ℓ ^ 2 =
      (3 * ↑(DPTheory.Papers.Paper02.dyadicGrid s) - 2 * ↑s) /
        ↑(DPTheory.Papers.Paper02.dyadicGrid s) ^ 2
```

### `DPTheory.Papers.Paper02.sum_dyadicWeight_sq_le` (`theorem`, L887)

```lean
theorem DPTheory.Papers.Paper02.sum_dyadicWeight_sq_le :
∀ {s : ℕ},
  0 < s →
    ∑ ℓ, DPTheory.Papers.Paper02.dyadicWeight s ℓ ^ 2 ≤ 2 / ↑(DPTheory.Papers.Paper02.dyadicGrid s)
```

### `DPTheory.Papers.Paper02.sum_dyadicWeight_sq_pow_two` (`theorem`, L896)

```lean
theorem DPTheory.Papers.Paper02.sum_dyadicWeight_sq_pow_two :
∀ (k : ℕ), ∑ ℓ, DPTheory.Papers.Paper02.dyadicWeight (2 ^ k) ℓ ^ 2 = 1 / 2 ^ k
```

### `DPTheory.Papers.Paper02.grid_threshold_prob_exact` (`theorem`, L914)

```lean
theorem DPTheory.Papers.Paper02.grid_threshold_prob_exact :
∀ {M : ℕ},
  0 < M →
    ∀ {a c : ℕ},
      a ≤ M →
        c ≤ M →
          (DPTheory.Papers.Paper02.cubeAvg fun j =>
              if
                  ↑a / ↑M < DPTheory.Papers.Paper02.gridThreshold M j ∧
                    DPTheory.Papers.Paper02.gridThreshold M j < ↑c / ↑M then
                1
              else 0) =
            max 0 (↑c / ↑M - ↑a / ↑M)
```

### `DPTheory.Papers.Paper02.randThreshDecide_eq_some_iff` (`theorem`, L975)

```lean
theorem DPTheory.Papers.Paper02.randThreshDecide_eq_some_iff :
∀ {M : ℕ} (ΔT ΔF : ℝ) (j : Fin M) (b : Bool),
  DPTheory.Papers.Paper02.randThreshDecide ΔT ΔF j = some b ↔
    (if b = true then ΔT else ΔF) < DPTheory.Papers.Paper02.gridThreshold M j ∧
      DPTheory.Papers.Paper02.gridThreshold M j < if b = true then ΔF else ΔT
```

### `DPTheory.Papers.Paper02.randThreshDecide_prob_exact` (`theorem`, L993)

```lean
theorem DPTheory.Papers.Paper02.randThreshDecide_prob_exact :
∀ {M : ℕ},
  0 < M →
    ∀ {aT aF : ℕ},
      aT ≤ M →
        aF ≤ M →
          ∀ (b : Bool),
            (DPTheory.Papers.Paper02.cubeAvg fun j =>
                if DPTheory.Papers.Paper02.randThreshDecide (↑aT / ↑M) (↑aF / ↑M) j = some b then 1
                else 0) =
              max 0
                ((if b = true then ↑aF / ↑M else ↑aT / ↑M) -
                  if b = true then ↑aT / ↑M else ↑aF / ↑M)
```

### `DPTheory.Papers.Paper02.randThreshDecideInt_eq_real` (`theorem`, L1016)

```lean
theorem DPTheory.Papers.Paper02.randThreshDecideInt_eq_real :
∀ {M : ℕ},
  0 < M →
    ∀ (numT numF numS : ℕ) (j : Fin M),
      DPTheory.Papers.Paper02.randThreshDecideInt numT numF numS ↑j =
        DPTheory.Papers.Paper02.randThreshDecide |↑numT / ↑M - ↑numS / ↑M| |↑numF / ↑M - ↑numS / ↑M|
          j
```

### `DPTheory.Papers.Paper02.instNonemptyCondMask` (`theorem`, L1122)

```lean
theorem DPTheory.Papers.Paper02.instNonemptyCondMask :
∀ {n : ℕ} (i : Fin n) (bit : Bool), Nonempty (DPTheory.Papers.Paper02.CondMask i bit)
```

### `DPTheory.Papers.Paper02.cubeAvg_mask_split` (`theorem`, L1230)

```lean
theorem DPTheory.Papers.Paper02.cubeAvg_mask_split :
∀ {n : ℕ} (g : DPTheory.Papers.Paper02.Mask n → ℝ) (i : Fin n),
  DPTheory.Papers.Paper02.cubeAvg g =
    (DPTheory.Papers.Paper02.condMean g i true + DPTheory.Papers.Paper02.condMean g i false) / 2
```

### `DPTheory.Papers.Paper02.deg1Fourier_eq_half_diff` (`theorem`, L1251)

```lean
theorem DPTheory.Papers.Paper02.deg1Fourier_eq_half_diff :
∀ {n : ℕ} (g : DPTheory.Papers.Paper02.Mask n → ℝ) (i : Fin n),
  DPTheory.Papers.Paper02.deg1Fourier g i =
    (DPTheory.Papers.Paper02.condMean g i true - DPTheory.Papers.Paper02.condMean g i false) / 2
```

### `DPTheory.Papers.Paper02.cubeAvg_signReal_coord` (`theorem`, L1268)

```lean
theorem DPTheory.Papers.Paper02.cubeAvg_signReal_coord :
∀ {n : ℕ} (i : Fin n),
  (DPTheory.Papers.Paper02.cubeAvg fun r => DPTheory.Papers.Paper02.signReal (r i)) = 0
```

### `DPTheory.Papers.Paper02.cubeAvg_signReal_mul_ne` (`theorem`, L1283)

```lean
theorem DPTheory.Papers.Paper02.cubeAvg_signReal_mul_ne :
∀ {n : ℕ} {i j : Fin n},
  i ≠ j →
    (DPTheory.Papers.Paper02.cubeAvg fun r =>
        DPTheory.Papers.Paper02.signReal (r i) * DPTheory.Papers.Paper02.signReal (r j)) =
      0
```

### `DPTheory.Papers.Paper02.boolean_cube_bessel_deg1` (`theorem`, L1290)

```lean
theorem DPTheory.Papers.Paper02.boolean_cube_bessel_deg1 :
∀ {n : ℕ} (g : DPTheory.Papers.Paper02.Mask n → ℝ),
  ∑ i, DPTheory.Papers.Paper02.deg1Fourier g i ^ 2 ≤ DPTheory.Papers.Paper02.cubeVar g
```

### `DPTheory.Papers.Paper02.boolean_cube_drift_sq_avg_le` (`theorem`, L1341)

```lean
theorem DPTheory.Papers.Paper02.boolean_cube_drift_sq_avg_le :
∀ {n : ℕ},
  0 < n →
    ∀ {g : DPTheory.Papers.Paper02.Mask n → ℝ},
      (∀ (r : DPTheory.Papers.Paper02.Mask n), g r ∈ Set.Icc 0 1) →
        (DPTheory.Papers.Paper02.cubeAvg fun i =>
            (DPTheory.Papers.Paper02.condMean g i true -
                DPTheory.Papers.Paper02.condMean g i false) ^
              2) ≤
          1 / ↑n
```

### `DPTheory.Papers.Paper02.finAppend_zero_left` (`theorem`, L1389)

```lean
theorem DPTheory.Papers.Paper02.finAppend_zero_left :
∀ {k : ℕ} {α : Type u_1} (f : Fin 0 → α) (g : Fin k → α), DPTheory.Papers.Paper02.finAppend f g = g
```

### `DPTheory.Papers.Paper02.finAppend_succ_zero` (`theorem`, L1394)

```lean
theorem DPTheory.Papers.Paper02.finAppend_succ_zero :
∀ {m k : ℕ} {α : Type u_1} (f : Fin (m + 1) → α) (g : Fin k → α),
  DPTheory.Papers.Paper02.finAppend f g 0 = f 0
```

### `DPTheory.Papers.Paper02.finAppend_succ_succ` (`theorem`, L1398)

```lean
theorem DPTheory.Papers.Paper02.finAppend_succ_succ :
∀ {m k : ℕ} {α : Type u_1} (f : Fin (m + 1) → α) (g : Fin k → α),
  (fun j => DPTheory.Papers.Paper02.finAppend f g j.succ) =
    DPTheory.Papers.Paper02.finAppend (fun j => f j.succ) g
```

### `DPTheory.Papers.Paper02.OracleTree.runWithTrace_length` (`theorem`, L1438)

```lean
theorem DPTheory.Papers.Paper02.OracleTree.runWithTrace_length :
∀ {Q A R : Type u} {Ω : Type u_1} {k : ℕ} (t : DPTheory.Papers.Paper02.OracleTree Q A R k)
  (oracle : Q → Ω → A) (tapes : Fin k → Ω), (t.runWithTrace oracle tapes).2.length = k
```

### `DPTheory.Papers.Paper02.OracleTree.runWithTrace_getElem_snd` (`theorem`, L1449)

```lean
theorem DPTheory.Papers.Paper02.OracleTree.runWithTrace_getElem_snd :
∀ {Q A R : Type u} {Ω : Type u_1} {k : ℕ} (t : DPTheory.Papers.Paper02.OracleTree Q A R k)
  (oracle : Q → Ω → A) (tapes : Fin k → Ω) (m : Fin k),
  let tr := (t.runWithTrace oracle tapes).2;
  have hm := ⋯;
  tr[↑m].2 = oracle tr[↑m].1 (tapes m)
```

### `DPTheory.Papers.Paper02.OracleTree.runWithTrace_eq_evalAnswers` (`theorem`, L1466)

```lean
theorem DPTheory.Papers.Paper02.OracleTree.runWithTrace_eq_evalAnswers :
∀ {Q A R : Type u} {Ω : Type u_1} {k : ℕ} (t : DPTheory.Papers.Paper02.OracleTree Q A R k)
  (oracle : Q → Ω → A) (tapes : Fin k → Ω),
  let out := t.runWithTrace oracle tapes;
  have ans := fun m => out.2[↑m].2;
  (out.1, List.map Prod.fst out.2) = t.evalAnswers ans
```

### `DPTheory.Papers.Paper02.OracleTree.runWithTrace_eq_of_answers_eq` (`theorem`, L1487)

```lean
theorem DPTheory.Papers.Paper02.OracleTree.runWithTrace_eq_of_answers_eq :
∀ {Q A R : Type u} {Ω₁ : Type u_1} {Ω₂ : Type u_2} {k : ℕ}
  (t : DPTheory.Papers.Paper02.OracleTree Q A R k) (oracle₁ : Q → Ω₁ → A) (tapes₁ : Fin k → Ω₁)
  (oracle₂ : Q → Ω₂ → A) (tapes₂ : Fin k → Ω₂),
  List.map Prod.snd (t.runWithTrace oracle₁ tapes₁).2 =
      List.map Prod.snd (t.runWithTrace oracle₂ tapes₂).2 →
    t.runWithTrace oracle₁ tapes₁ = t.runWithTrace oracle₂ tapes₂
```

### `DPTheory.Papers.Paper02.OracleTree.runWithTrace_ret` (`theorem`, L1507)

```lean
theorem DPTheory.Papers.Paper02.OracleTree.runWithTrace_ret :
∀ {Q A R : Type u} {Ω : Type u_1} (val : R) (oracle : Q → Ω → A) (tapes : Fin 0 → Ω),
  (DPTheory.Papers.Paper02.OracleTree.ret val).runWithTrace oracle tapes = (val, [])
```

### `DPTheory.Papers.Paper02.OracleTree.runWithTrace_queryBatch` (`theorem`, L1511)

```lean
theorem DPTheory.Papers.Paper02.OracleTree.runWithTrace_queryBatch :
∀ {Q A R : Type u} {Ω : Type u_1} {m k : ℕ} (qs : Fin m → Q)
  (cont : (Fin m → A) → DPTheory.Papers.Paper02.OracleTree Q A R k) (oracle : Q → Ω → A)
  (tapes₁ : Fin m → Ω) (tapes₂ : Fin k → Ω),
  (DPTheory.Papers.Paper02.OracleTree.queryBatch qs cont).runWithTrace oracle
      (DPTheory.Papers.Paper02.finAppend tapes₁ tapes₂) =
    (((cont fun ℓ => oracle (qs ℓ) (tapes₁ ℓ)).runWithTrace oracle tapes₂).1,
      (List.ofFn fun ℓ => (qs ℓ, oracle (qs ℓ) (tapes₁ ℓ))) ++
        ((cont fun ℓ => oracle (qs ℓ) (tapes₁ ℓ)).runWithTrace oracle tapes₂).2)
```

### `DPTheory.Papers.Paper02.oracleMeanK_eq_pmfAvg` (`theorem`, L1558)

```lean
theorem DPTheory.Papers.Paper02.oracleMeanK_eq_pmfAvg :
∀ {n : ℕ} {W : Type u_1}
  (F : DPTheory.Papers.Paper02.Mask n → DPTheory.Papers.Paper02.SignVec n → W → PMF Bool)
  (r : DPTheory.Papers.Paper02.Mask n) (z : DPTheory.Papers.Paper02.SignVec n) (w : W),
  DPTheory.Papers.Paper02.oracleMeanK F r z w =
    DPTheory.Papers.Paper02.pmfAvg (F r z w) DPTheory.Papers.Paper02.boolToReal
```

### `DPTheory.Papers.Paper02.oracleMeanK_mem_Icc` (`theorem`, L1564)

```lean
theorem DPTheory.Papers.Paper02.oracleMeanK_mem_Icc :
∀ {n : ℕ} {W : Type u_1}
  (F : DPTheory.Papers.Paper02.Mask n → DPTheory.Papers.Paper02.SignVec n → W → PMF Bool)
  (r : DPTheory.Papers.Paper02.Mask n) (z : DPTheory.Papers.Paper02.SignVec n) (w : W),
  DPTheory.Papers.Paper02.oracleMeanK F r z w ∈ Set.Icc 0 1
```

### `DPTheory.Papers.Paper02.muBitK_mem_Icc` (`theorem`, L1593)

```lean
theorem DPTheory.Papers.Paper02.muBitK_mem_Icc :
∀ {n : ℕ} {W : Type u_1}
  (F : DPTheory.Papers.Paper02.Mask n → DPTheory.Papers.Paper02.SignVec n → W → PMF Bool)
  (i : Fin n) (z : DPTheory.Papers.Paper02.SignVec n) (w : W) (b : Bool),
  DPTheory.Papers.Paper02.muBitK F i z w b ∈ Set.Icc 0 1
```

### `DPTheory.Papers.Paper02.muStarK_mem_Icc` (`theorem`, L1603)

```lean
theorem DPTheory.Papers.Paper02.muStarK_mem_Icc :
∀ {n : ℕ} {W : Type u_1}
  (F : DPTheory.Papers.Paper02.Mask n → DPTheory.Papers.Paper02.SignVec n → W → PMF Bool)
  (i : Fin n) (z : DPTheory.Papers.Paper02.SignVec n) (w : W),
  DPTheory.Papers.Paper02.muStarK F i z w ∈ Set.Icc 0 1
```

### `DPTheory.Papers.Paper02.signalGapK_le_one` (`theorem`, L1613)

```lean
theorem DPTheory.Papers.Paper02.signalGapK_le_one :
∀ {n : ℕ} {W : Type u_1}
  (F : DPTheory.Papers.Paper02.Mask n → DPTheory.Papers.Paper02.SignVec n → W → PMF Bool)
  (i : Fin n) (z : DPTheory.Papers.Paper02.SignVec n) (w : W),
  DPTheory.Papers.Paper02.signalGapK F i z w ≤ 1
```

### `DPTheory.Papers.Paper02.condDriftK_le_one` (`theorem`, L1621)

```lean
theorem DPTheory.Papers.Paper02.condDriftK_le_one :
∀ {n : ℕ} {W : Type u_1}
  (F : DPTheory.Papers.Paper02.Mask n → DPTheory.Papers.Paper02.SignVec n → W → PMF Bool)
  (i : Fin n) (z : DPTheory.Papers.Paper02.SignVec n) (w : W),
  DPTheory.Papers.Paper02.condDriftK F i z w ≤ 1
```

### `DPTheory.Papers.Paper02.empMuNum_le_dyadicGrid` (`theorem`, L1637)

```lean
theorem DPTheory.Papers.Paper02.empMuNum_le_dyadicGrid :
∀ {s : ℕ},
  0 < s →
    ∀ (ans : Fin s → Bool),
      DPTheory.Papers.Paper02.empMuNum s ans ≤ DPTheory.Papers.Paper02.dyadicGrid s
```

### `DPTheory.Papers.Paper02.empMuReal_eq_div` (`theorem`, L1645)

```lean
theorem DPTheory.Papers.Paper02.empMuReal_eq_div :
∀ (s : ℕ) (ans : Fin s → Bool),
  DPTheory.Papers.Paper02.empMuReal s ans =
    ↑(DPTheory.Papers.Paper02.empMuNum s ans) / ↑(DPTheory.Papers.Paper02.dyadicGrid s)
```

### `DPTheory.Papers.Paper02.alg1OracleTree_indep_of_coord` (`theorem`, L1671)

```lean
theorem DPTheory.Papers.Paper02.alg1OracleTree_indep_of_coord :
∀ {n : ℕ} (s : ℕ) (i : Fin n) {z z' : DPTheory.Papers.Paper02.SignVec n},
  (∀ (j : Fin n), j ≠ i → z j = z' j) →
    ∀ (coins : Fin (DPTheory.Papers.Paper02.alg1FairCoinCount n s) → Bool),
      DPTheory.Papers.Paper02.alg1OracleTree s i z coins =
        DPTheory.Papers.Paper02.alg1OracleTree s i z' coins
```

### `DPTheory.Papers.Paper02.alg1ExecWithTrace_eq_expanded` (`theorem`, L1698)

```lean
theorem DPTheory.Papers.Paper02.alg1ExecWithTrace_eq_expanded :
∀ {n : ℕ} {W : Type u_1} {Ω : Type u_2} (s : ℕ)
  (eval : DPTheory.Papers.Paper02.Mask n → DPTheory.Papers.Paper02.SignVec n → W → Ω → Bool)
  (i : Fin n) (z : DPTheory.Papers.Paper02.SignVec n) (w : W)
  (coins : Fin (DPTheory.Papers.Paper02.alg1FairCoinCount n s) → Bool) (ωT ωF ωS : Fin s → Ω),
  match (DPTheory.Papers.Paper02.alg1FairCoinsEquiv i) coins with
  | (rT, rF, rS, j) =>
    have zT := DPTheory.Papers.Paper02.setCoord z i true;
    have zF := DPTheory.Papers.Paper02.setCoord z i false;
    have ansT := fun ℓ => eval (↑(rT ℓ)) zT w (ωT ℓ);
    have ansF := fun ℓ => eval (↑(rF ℓ)) zF w (ωF ℓ);
    have ansS := fun ℓ => eval (↑(rS ℓ)) zT w (ωS ℓ);
    DPTheory.Papers.Paper02.alg1ExecWithTrace s eval i z w coins ωT ωF ωS =
      (DPTheory.Papers.Paper02.randThreshDecideInt (DPTheory.Papers.Paper02.empMuNum s ansT)
          (DPTheory.Papers.Paper02.empMuNum s ansF) (DPTheory.Papers.Paper02.empMuNum s ansS) ↑j,
        ((List.ofFn fun ℓ => ((↑(rT ℓ), zT), ansT ℓ)) ++
            List.ofFn fun ℓ => ((↑(rF ℓ), zF), ansF ℓ)) ++
          List.ofFn fun ℓ => ((↑(rS ℓ), zT), ansS ℓ))
```

### `DPTheory.Papers.Paper02.alg1ExecWithTrace_call_count` (`theorem`, L1723)

```lean
theorem DPTheory.Papers.Paper02.alg1ExecWithTrace_call_count :
∀ {n : ℕ} {W : Type u_1} {Ω : Type u_2} (s : ℕ)
  (eval : DPTheory.Papers.Paper02.Mask n → DPTheory.Papers.Paper02.SignVec n → W → Ω → Bool)
  (i : Fin n) (z : DPTheory.Papers.Paper02.SignVec n) (w : W)
  (coins : Fin (DPTheory.Papers.Paper02.alg1FairCoinCount n s) → Bool) (ωT ωF ωS : Fin s → Ω),
  (DPTheory.Papers.Paper02.alg1ExecWithTrace s eval i z w coins ωT ωF ωS).2.length = 3 * s
```

### `DPTheory.Papers.Paper02.alg1ExecWithTrace_call_count_2n` (`theorem`, L1734)

```lean
theorem DPTheory.Papers.Paper02.alg1ExecWithTrace_call_count_2n :
∀ {n : ℕ} {W : Type u_1} {Ω : Type u_2}
  (eval : DPTheory.Papers.Paper02.Mask n → DPTheory.Papers.Paper02.SignVec n → W → Ω → Bool)
  (i : Fin n) (z : DPTheory.Papers.Paper02.SignVec n) (w : W)
  (coins : Fin (DPTheory.Papers.Paper02.alg1FairCoinCount n (2 * n)) → Bool)
  (ωT ωF ωS : Fin (2 * n) → Ω),
  (DPTheory.Papers.Paper02.alg1ExecWithTrace (2 * n) eval i z w coins ωT ωF ωS).2.length = 6 * n
```

### `DPTheory.Papers.Paper02.alg1ExecWithTrace_trace_sound` (`theorem`, L1744)

```lean
theorem DPTheory.Papers.Paper02.alg1ExecWithTrace_trace_sound :
∀ {n : ℕ} {W : Type u_1} {Ω : Type u_2} (s : ℕ)
  (eval : DPTheory.Papers.Paper02.Mask n → DPTheory.Papers.Paper02.SignVec n → W → Ω → Bool)
  (i : Fin n) (z : DPTheory.Papers.Paper02.SignVec n) (w : W)
  (coins : Fin (DPTheory.Papers.Paper02.alg1FairCoinCount n s) → Bool) (ωT ωF ωS : Fin s → Ω)
  (m : Fin (s * 3)),
  let tr := (DPTheory.Papers.Paper02.alg1ExecWithTrace s eval i z w coins ωT ωF ωS).2;
  have hm := ⋯;
  tr[↑m].2 =
    eval tr[↑m].1.1 tr[↑m].1.2 w
      (DPTheory.Papers.Paper02.finAppend ωT
        (DPTheory.Papers.Paper02.finAppend ωF (DPTheory.Papers.Paper02.finAppend ωS Fin.elim0)) m)
```

### `DPTheory.Papers.Paper02.alg1ExecWithTrace_replay` (`theorem`, L1764)

```lean
theorem DPTheory.Papers.Paper02.alg1ExecWithTrace_replay :
∀ {n : ℕ} {W : Type u_1} {Ω : Type u_2} (s : ℕ)
  (eval : DPTheory.Papers.Paper02.Mask n → DPTheory.Papers.Paper02.SignVec n → W → Ω → Bool)
  (i : Fin n) (z : DPTheory.Papers.Paper02.SignVec n) (w : W)
  (coins : Fin (DPTheory.Papers.Paper02.alg1FairCoinCount n s) → Bool) (ωT ωF ωS : Fin s → Ω),
  let out := DPTheory.Papers.Paper02.alg1ExecWithTrace s eval i z w coins ωT ωF ωS;
  have ans := fun m => out.2[↑m].2;
  (out.1, List.map Prod.fst out.2) =
    (DPTheory.Papers.Paper02.alg1OracleTree s i z coins).evalAnswers ans
```

### `DPTheory.Papers.Paper02.alg1ExecWithTrace_output_determined_by_trace` (`theorem`, L1783)

```lean
theorem DPTheory.Papers.Paper02.alg1ExecWithTrace_output_determined_by_trace :
∀ {n : ℕ} {W₁ : Type u_2} {W₂ : Type u_3} {Ω₁ : Type u_4} {Ω₂ : Type u_5} (s : ℕ)
  (eval₁ : DPTheory.Papers.Paper02.Mask n → DPTheory.Papers.Paper02.SignVec n → W₁ → Ω₁ → Bool)
  (eval₂ : DPTheory.Papers.Paper02.Mask n → DPTheory.Papers.Paper02.SignVec n → W₂ → Ω₂ → Bool)
  (i : Fin n) (z : DPTheory.Papers.Paper02.SignVec n) (w₁ : W₁) (w₂ : W₂)
  (coins : Fin (DPTheory.Papers.Paper02.alg1FairCoinCount n s) → Bool) (ωT₁ ωF₁ ωS₁ : Fin s → Ω₁)
  (ωT₂ ωF₂ ωS₂ : Fin s → Ω₂),
  List.map Prod.snd (DPTheory.Papers.Paper02.alg1ExecWithTrace s eval₁ i z w₁ coins ωT₁ ωF₁ ωS₁).2 =
      List.map Prod.snd
        (DPTheory.Papers.Paper02.alg1ExecWithTrace s eval₂ i z w₂ coins ωT₂ ωF₂ ωS₂).2 →
    DPTheory.Papers.Paper02.alg1ExecWithTrace s eval₁ i z w₁ coins ωT₁ ωF₁ ωS₁ =
      DPTheory.Papers.Paper02.alg1ExecWithTrace s eval₂ i z w₂ coins ωT₂ ωF₂ ωS₂
```

### `DPTheory.Papers.Paper02.alg1ExecWithTrace_indep_of_coord` (`theorem`, L1803)

```lean
theorem DPTheory.Papers.Paper02.alg1ExecWithTrace_indep_of_coord :
∀ {n : ℕ} {W : Type u_1} {Ω : Type u_2} (s : ℕ)
  (eval : DPTheory.Papers.Paper02.Mask n → DPTheory.Papers.Paper02.SignVec n → W → Ω → Bool)
  (i : Fin n) {z z' : DPTheory.Papers.Paper02.SignVec n},
  (∀ (j : Fin n), j ≠ i → z j = z' j) →
    ∀ (w : W) (coins : Fin (DPTheory.Papers.Paper02.alg1FairCoinCount n s) → Bool)
      (ωT ωF ωS : Fin s → Ω),
      DPTheory.Papers.Paper02.alg1ExecWithTrace s eval i z w coins ωT ωF ωS =
        DPTheory.Papers.Paper02.alg1ExecWithTrace s eval i z' w coins ωT ωF ωS
```

### `DPTheory.Papers.Paper02.singleCallPMF_indep_of_coord` (`theorem`, L1838)

```lean
theorem DPTheory.Papers.Paper02.singleCallPMF_indep_of_coord :
∀ {n : ℕ} {W : Type u_1}
  (F : DPTheory.Papers.Paper02.Mask n → DPTheory.Papers.Paper02.SignVec n → W → PMF Bool)
  (i : Fin n) (bit : Bool) {z z' : DPTheory.Papers.Paper02.SignVec n},
  (∀ (j : Fin n), j ≠ i → z j = z' j) →
    ∀ (w : W) (b : Bool),
      DPTheory.Papers.Paper02.singleCallPMF F i bit z w b =
        DPTheory.Papers.Paper02.singleCallPMF F i bit z' w b
```

### `DPTheory.Papers.Paper02.pmfAvg_singleCallPMF_bool` (`theorem`, L1847)

```lean
theorem DPTheory.Papers.Paper02.pmfAvg_singleCallPMF_bool :
∀ {n : ℕ} {W : Type u_1}
  (F : DPTheory.Papers.Paper02.Mask n → DPTheory.Papers.Paper02.SignVec n → W → PMF Bool)
  (i : Fin n) (bit : Bool) (z : DPTheory.Papers.Paper02.SignVec n) (w : W) (b : Bool),
  (DPTheory.Papers.Paper02.pmfAvg (DPTheory.Papers.Paper02.singleCallPMF F i bit z w b) fun p =>
      DPTheory.Papers.Paper02.boolToReal p.2) =
    DPTheory.Papers.Paper02.condMean
      (fun r => DPTheory.Papers.Paper02.oracleMeanK F r (DPTheory.Papers.Paper02.setCoord z i b) w)
      i bit
```

### `DPTheory.Papers.Paper02.alg1Decide_eq_real` (`theorem`, L1877)

```lean
theorem DPTheory.Papers.Paper02.alg1Decide_eq_real :
∀ (s : ℕ) (ansT ansF ansS : Fin s → Bool) (j : Fin (DPTheory.Papers.Paper02.dyadicGrid s)),
  DPTheory.Papers.Paper02.alg1Decide s ansT ansF ansS j =
    DPTheory.Papers.Paper02.randThreshDecide
      |DPTheory.Papers.Paper02.empMuReal s ansT - DPTheory.Papers.Paper02.empMuReal s ansS|
      |DPTheory.Papers.Paper02.empMuReal s ansF - DPTheory.Papers.Paper02.empMuReal s ansS| j
```

### `DPTheory.Papers.Paper02.alg1ProbK_indep_of_coord` (`theorem`, L1895)

```lean
theorem DPTheory.Papers.Paper02.alg1ProbK_indep_of_coord :
∀ {n : ℕ} {W : Type u_1} (s : ℕ)
  (F : DPTheory.Papers.Paper02.Mask n → DPTheory.Papers.Paper02.SignVec n → W → PMF Bool)
  (i : Fin n) {z z' : DPTheory.Papers.Paper02.SignVec n},
  (∀ (j : Fin n), j ≠ i → z j = z' j) →
    ∀ (w : W) (b : Bool),
      DPTheory.Papers.Paper02.alg1ProbK s F i z w b = DPTheory.Papers.Paper02.alg1ProbK s F i z' w b
```

### `DPTheory.Papers.Paper02.alg1ProbK_mem_Icc` (`theorem`, L1904)

```lean
theorem DPTheory.Papers.Paper02.alg1ProbK_mem_Icc :
∀ {n : ℕ} {W : Type u_1} (s : ℕ)
  (F : DPTheory.Papers.Paper02.Mask n → DPTheory.Papers.Paper02.SignVec n → W → PMF Bool)
  (i : Fin n) (z : DPTheory.Papers.Paper02.SignVec n) (w : W) (b : Bool),
  DPTheory.Papers.Paper02.alg1ProbK s F i z w b ∈ Set.Icc 0 1
```

### `DPTheory.Papers.Paper02.empDeltaReal_grid_int` (`theorem`, L1918)

```lean
theorem DPTheory.Papers.Paper02.empDeltaReal_grid_int :
∀ {s : ℕ},
  0 < s →
    ∀ (ansB ansS : Fin s → Bool),
      ∃ a ≤ DPTheory.Papers.Paper02.dyadicGrid s,
        |DPTheory.Papers.Paper02.empMuReal s ansB - DPTheory.Papers.Paper02.empMuReal s ansS| =
          ↑a / ↑(DPTheory.Papers.Paper02.dyadicGrid s)
```

### `DPTheory.Papers.Paper02.alg1ProbK_eq_expected_max_diff` (`theorem`, L1931)

```lean
theorem DPTheory.Papers.Paper02.alg1ProbK_eq_expected_max_diff :
∀ {n s : ℕ} {W : Type u_1},
  0 < s →
    ∀ (F : DPTheory.Papers.Paper02.Mask n → DPTheory.Papers.Paper02.SignVec n → W → PMF Bool)
      (i : Fin n) (z : DPTheory.Papers.Paper02.SignVec n) (w : W) (b : Bool),
      DPTheory.Papers.Paper02.alg1ProbK s F i z w b =
        DPTheory.Papers.Paper02.pmfAvg (DPTheory.Papers.Paper02.alg1BatchPMF s F i z w) fun p =>
          max 0
            (|(DPTheory.Papers.Paper02.empMuReal s fun ℓ =>
                    ((if b = true then p.2.1 else p.1) ℓ).2) -
                  DPTheory.Papers.Paper02.empMuReal s fun ℓ => (p.2.2 ℓ).2| -
              |(DPTheory.Papers.Paper02.empMuReal s fun ℓ =>
                    ((if b = true then p.1 else p.2.1) ℓ).2) -
                  DPTheory.Papers.Paper02.empMuReal s fun ℓ => (p.2.2 ℓ).2|)
```

### `DPTheory.Papers.Paper02.singleCallPMF_star_mean` (`theorem`, L1960)

```lean
theorem DPTheory.Papers.Paper02.singleCallPMF_star_mean :
∀ {n : ℕ} {W : Type u_1}
  {F : DPTheory.Papers.Paper02.Mask n → DPTheory.Papers.Paper02.SignVec n → W → PMF Bool},
  DPTheory.Papers.Paper02.RespectsMaskKernel F →
    ∀ (i : Fin n) (z : DPTheory.Papers.Paper02.SignVec n) (w : W),
      (DPTheory.Papers.Paper02.pmfAvg (DPTheory.Papers.Paper02.singleCallPMF F i false z w true)
          fun p => DPTheory.Papers.Paper02.boolToReal p.2) =
        DPTheory.Papers.Paper02.muStarK F i z w
```

### `DPTheory.Papers.Paper02.alg1_empDelta_sq_le` (`theorem`, L1973)

```lean
theorem DPTheory.Papers.Paper02.alg1_empDelta_sq_le :
∀ {n s : ℕ} {W : Type u_1},
  0 < s →
    ∀ {F : DPTheory.Papers.Paper02.Mask n → DPTheory.Papers.Paper02.SignVec n → W → PMF Bool},
      DPTheory.Papers.Paper02.RespectsMaskKernel F →
        ∀ (i : Fin n) (z : DPTheory.Papers.Paper02.SignVec n) (w : W),
          (DPTheory.Papers.Paper02.pmfAvg
              (DPTheory.Papers.Paper02.prodPMF
                (DPTheory.Papers.Paper02.iidPMF s
                  (DPTheory.Papers.Paper02.singleCallPMF F i true z w (z i)))
                (DPTheory.Papers.Paper02.iidPMF s
                  (DPTheory.Papers.Paper02.singleCallPMF F i false z w true)))
              fun p =>
              |(DPTheory.Papers.Paper02.empMuReal s fun ℓ => (p.1 ℓ).2) -
                    DPTheory.Papers.Paper02.empMuReal s fun ℓ => (p.2 ℓ).2| ^
                2) ≤
            DPTheory.Papers.Paper02.condDriftK F i z w ^ 2 +
              1 / ↑(DPTheory.Papers.Paper02.dyadicGrid s)
```

### `DPTheory.Papers.Paper02.alg1_empDelta_opp_ge` (`theorem`, L2007)

```lean
theorem DPTheory.Papers.Paper02.alg1_empDelta_opp_ge :
∀ {n s : ℕ} {W : Type u_1},
  0 < s →
    ∀ {F : DPTheory.Papers.Paper02.Mask n → DPTheory.Papers.Paper02.SignVec n → W → PMF Bool},
      DPTheory.Papers.Paper02.RespectsMaskKernel F →
        ∀ (i : Fin n) (z : DPTheory.Papers.Paper02.SignVec n) (w : W),
          (DPTheory.Papers.Paper02.pmfAvg
              (DPTheory.Papers.Paper02.prodPMF
                (DPTheory.Papers.Paper02.iidPMF s
                  (DPTheory.Papers.Paper02.singleCallPMF F i true z w !z i))
                (DPTheory.Papers.Paper02.iidPMF s
                  (DPTheory.Papers.Paper02.singleCallPMF F i false z w true)))
              fun p =>
              |(DPTheory.Papers.Paper02.empMuReal s fun ℓ => (p.1 ℓ).2) -
                  DPTheory.Papers.Paper02.empMuReal s fun ℓ => (p.2 ℓ).2|) ≥
            DPTheory.Papers.Paper02.signalGapK F i z w - DPTheory.Papers.Paper02.condDriftK F i z w
```

### `DPTheory.Papers.Paper02.expected_signalGap_ge` (`theorem`, L2049)

```lean
theorem DPTheory.Papers.Paper02.expected_signalGap_ge :
∀ {n : ℕ} {W : Type u_1},
  0 < n →
    ∀ (μ : PMF (DPTheory.Papers.Paper02.SignVec n × W))
      {F : DPTheory.Papers.Paper02.Mask n → DPTheory.Papers.Paper02.SignVec n → W → PMF Bool},
      DPTheory.Papers.Paper02.RespectsMaskKernel F →
        ∀ {γ : ℝ},
          γ ≤
              |DPTheory.Papers.Paper02.pmfExp μ fun zw =>
                  DPTheory.Papers.Paper02.cubeAvg fun i =>
                    DPTheory.Papers.Paper02.cubeAvg fun r =>
                      DPTheory.Papers.Paper02.oracleMeanK F r zw.1 zw.2 -
                        DPTheory.Papers.Paper02.oracleMeanK F r
                          (DPTheory.Papers.Paper02.flipCoord zw.1 i) zw.2| →
            2 * γ ≤
              DPTheory.Papers.Paper02.pmfExp μ fun zw =>
                DPTheory.Papers.Paper02.cubeAvg fun i =>
                  DPTheory.Papers.Paper02.signalGapK F i zw.1 zw.2
```

### `DPTheory.Papers.Paper02.theorem1_randomized_threshold_predictor` (`theorem`, L2149)

```lean
theorem DPTheory.Papers.Paper02.theorem1_randomized_threshold_predictor :
∀ {n s : ℕ} {W : Type u_1},
  0 < n →
    0 < s →
      ∀ (μ : PMF (DPTheory.Papers.Paper02.SignVec n × W))
        {F : DPTheory.Papers.Paper02.Mask n → DPTheory.Papers.Paper02.SignVec n → W → PMF Bool},
        DPTheory.Papers.Paper02.RespectsMaskKernel F →
          ∀ {γ : ℝ},
            γ ≤
                |DPTheory.Papers.Paper02.pmfExp μ fun zw =>
                    DPTheory.Papers.Paper02.cubeAvg fun i =>
                      DPTheory.Papers.Paper02.cubeAvg fun r =>
                        DPTheory.Papers.Paper02.oracleMeanK F r zw.1 zw.2 -
                          DPTheory.Papers.Paper02.oracleMeanK F r
                            (DPTheory.Papers.Paper02.flipCoord zw.1 i) zw.2| →
              (DPTheory.Papers.Paper02.pmfExp μ fun zw =>
                    DPTheory.Papers.Paper02.cubeAvg fun i =>
                      DPTheory.Papers.Paper02.alg1ProbK s F i zw.1 zw.2 !zw.1 i) ≤
                  √(1 / ↑n + 1 / ↑(DPTheory.Papers.Paper02.dyadicGrid s)) ∧
                2 * γ - 1 / √↑n - √(1 / ↑n + 1 / ↑(DPTheory.Papers.Paper02.dyadicGrid s)) ≤
                  DPTheory.Papers.Paper02.pmfExp μ fun zw =>
                    DPTheory.Papers.Paper02.cubeAvg fun i =>
                      DPTheory.Papers.Paper02.alg1ProbK s F i zw.1 zw.2 (zw.1 i)
```

### `DPTheory.Papers.Paper02.theorem1_specialization_2n` (`theorem`, L2446)

```lean
theorem DPTheory.Papers.Paper02.theorem1_specialization_2n :
∀ {n : ℕ} {W : Type u_1},
  0 < n →
    ∀ (μ : PMF (DPTheory.Papers.Paper02.SignVec n × W))
      {F : DPTheory.Papers.Paper02.Mask n → DPTheory.Papers.Paper02.SignVec n → W → PMF Bool},
      DPTheory.Papers.Paper02.RespectsMaskKernel F →
        ∀ {γ : ℝ},
          γ ≤
              |DPTheory.Papers.Paper02.pmfExp μ fun zw =>
                  DPTheory.Papers.Paper02.cubeAvg fun i =>
                    DPTheory.Papers.Paper02.cubeAvg fun r =>
                      DPTheory.Papers.Paper02.oracleMeanK F r zw.1 zw.2 -
                        DPTheory.Papers.Paper02.oracleMeanK F r
                          (DPTheory.Papers.Paper02.flipCoord zw.1 i) zw.2| →
            (DPTheory.Papers.Paper02.pmfExp μ fun zw =>
                  DPTheory.Papers.Paper02.cubeAvg fun i =>
                    DPTheory.Papers.Paper02.alg1ProbK (2 * n) F i zw.1 zw.2 !zw.1 i) ≤
                √(3 / (2 * ↑n)) ∧
              (DPTheory.Papers.Paper02.pmfExp μ fun zw =>
                    DPTheory.Papers.Paper02.cubeAvg fun i =>
                      DPTheory.Papers.Paper02.alg1ProbK (2 * n) F i zw.1 zw.2 !zw.1 i) <
                  3 / (2 * √↑n) ∧
                (2 * γ - (1 + √(3 / 2)) / √↑n ≤
                    DPTheory.Papers.Paper02.pmfExp μ fun zw =>
                      DPTheory.Papers.Paper02.cubeAvg fun i =>
                        DPTheory.Papers.Paper02.alg1ProbK (2 * n) F i zw.1 zw.2 (zw.1 i)) ∧
                  2 * γ - 5 / (2 * √↑n) <
                    DPTheory.Papers.Paper02.pmfExp μ fun zw =>
                      DPTheory.Papers.Paper02.cubeAvg fun i =>
                        DPTheory.Papers.Paper02.alg1ProbK (2 * n) F i zw.1 zw.2 (zw.1 i)
```

### `DPTheory.Papers.Paper02.tapeToKernel_respectsMask` (`theorem`, L2515)

```lean
theorem DPTheory.Papers.Paper02.tapeToKernel_respectsMask :
∀ {n : ℕ} {W : Type u_1} {Ω : Type u_2} [inst : Fintype Ω] [inst_1 : Nonempty Ω]
  {F : DPTheory.Papers.Paper02.Mask n → DPTheory.Papers.Paper02.SignVec n → W → Ω → Bool},
  DPTheory.Papers.Paper02.RespectsMask F →
    DPTheory.Papers.Paper02.RespectsMaskKernel (DPTheory.Papers.Paper02.tapeToKernel F)
```

### `DPTheory.Papers.Paper02.oracleMeanK_tapeToKernel` (`theorem`, L2523)

```lean
theorem DPTheory.Papers.Paper02.oracleMeanK_tapeToKernel :
∀ {n : ℕ} {W : Type u_1} {Ω : Type u_2} [inst : Fintype Ω] [inst_1 : Nonempty Ω]
  (F : DPTheory.Papers.Paper02.Mask n → DPTheory.Papers.Paper02.SignVec n → W → Ω → Bool)
  (r : DPTheory.Papers.Paper02.Mask n) (z : DPTheory.Papers.Paper02.SignVec n) (w : W),
  DPTheory.Papers.Paper02.oracleMeanK (DPTheory.Papers.Paper02.tapeToKernel F) r z w =
    DPTheory.Papers.Paper02.cubeAvg fun ω => DPTheory.Papers.Paper02.boolToReal (F r z w ω)
```

### `DPTheory.Papers.Paper02.alg1ExecWithTrace_prob_eq_alg1ProbK` (`theorem`, L2537)

```lean
theorem DPTheory.Papers.Paper02.alg1ExecWithTrace_prob_eq_alg1ProbK :
∀ {n : ℕ} {W : Type u_1} {Ω : Type u_2} [inst : Fintype Ω] [inst_1 : Nonempty Ω] (s : ℕ)
  (F : DPTheory.Papers.Paper02.Mask n → DPTheory.Papers.Paper02.SignVec n → W → Ω → Bool)
  (i : Fin n) (z : DPTheory.Papers.Paper02.SignVec n) (w : W) (b : Bool),
  (DPTheory.Papers.Paper02.cubeAvg fun p =>
      if
          (DPTheory.Papers.Paper02.alg1ExecWithTrace s F i z w p.1 p.2.1 p.2.2.1 p.2.2.2).1 =
            some b then
        1
      else 0) =
    DPTheory.Papers.Paper02.alg1ProbK s (DPTheory.Papers.Paper02.tapeToKernel F) i z w b
```

### `DPTheory.Papers.Paper02.theorem1_randomized_threshold_predictor_tape` (`theorem`, L2746)

```lean
theorem DPTheory.Papers.Paper02.theorem1_randomized_threshold_predictor_tape :
∀ {n s : ℕ} {W : Type u_1} {Ω : Type u_2} [inst : Fintype Ω] [Nonempty Ω],
  0 < n →
    0 < s →
      ∀ (μ : PMF (DPTheory.Papers.Paper02.SignVec n × W))
        {F : DPTheory.Papers.Paper02.Mask n → DPTheory.Papers.Paper02.SignVec n → W → Ω → Bool},
        DPTheory.Papers.Paper02.RespectsMask F →
          ∀ {γ : ℝ},
            γ ≤
                |DPTheory.Papers.Paper02.pmfExp μ fun zw =>
                    DPTheory.Papers.Paper02.cubeAvg fun i =>
                      DPTheory.Papers.Paper02.cubeAvg fun r =>
                        (DPTheory.Papers.Paper02.cubeAvg fun ω =>
                            DPTheory.Papers.Paper02.boolToReal (F r zw.1 zw.2 ω)) -
                          DPTheory.Papers.Paper02.cubeAvg fun ω =>
                            DPTheory.Papers.Paper02.boolToReal
                              (F r (DPTheory.Papers.Paper02.flipCoord zw.1 i) zw.2 ω)| →
              (DPTheory.Papers.Paper02.pmfExp μ fun zw =>
                    DPTheory.Papers.Paper02.cubeAvg fun i =>
                      DPTheory.Papers.Paper02.cubeAvg fun p =>
                        if
                            (DPTheory.Papers.Paper02.alg1ExecWithTrace s F i zw.1 zw.2 p.1 p.2.1
                                  p.2.2.1 p.2.2.2).1 =
                              some !zw.1 i then
                          1
                        else 0) ≤
                  √(1 / ↑n + 1 / ↑(DPTheory.Papers.Paper02.dyadicGrid s)) ∧
                2 * γ - 1 / √↑n - √(1 / ↑n + 1 / ↑(DPTheory.Papers.Paper02.dyadicGrid s)) ≤
                  DPTheory.Papers.Paper02.pmfExp μ fun zw =>
                    DPTheory.Papers.Paper02.cubeAvg fun i =>
                      DPTheory.Papers.Paper02.cubeAvg fun p =>
                        if
                            (DPTheory.Papers.Paper02.alg1ExecWithTrace s F i zw.1 zw.2 p.1 p.2.1
                                  p.2.2.1 p.2.2.2).1 =
                              some (zw.1 i) then
                          1
                        else 0
```

### `DPTheory.Papers.Paper02.approxDP_prod_indep_tape` (`theorem`, L2790)

```lean
theorem DPTheory.Papers.Paper02.approxDP_prod_indep_tape :
∀ {α : Type u_1} {V : Type u_2} {Ω : Type u_3} [inst : MeasurableSpace V]
  [inst_1 : MeasurableSpace Ω] {Adj : α → α → Prop} {M : α → MeasureTheory.Measure V}
  [∀ (y : α), MeasureTheory.IsProbabilityMeasure (M y)] {ε δ : ℝ},
  DPTheory.ApproxDP M Adj ε δ →
    ∀ (ρ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ρ],
      DPTheory.ApproxDP (fun y => (M y).prod ρ) Adj ε δ
```

### `DPTheory.Papers.Paper02.dp_coordinate_prediction_bound` (`theorem`, L2813)

```lean
theorem DPTheory.Papers.Paper02.dp_coordinate_prediction_bound :
∀ {n : ℕ},
  0 < n →
    ∀ {V : Type u_1} [inst : MeasurableSpace V]
      {M : DPTheory.Papers.Paper02.SignVec n → MeasureTheory.Measure V}
      [∀ (y : DPTheory.Papers.Paper02.SignVec n), MeasureTheory.IsProbabilityMeasure (M y)]
      {ε δ : ℝ},
      0 ≤ δ →
        DPTheory.ApproxDP M DPTheory.HammingAdj ε δ →
          ∀ (P : Fin n → DPTheory.Papers.Paper02.SignVec n → V → Option Bool),
            (∀ (i : Fin n) (y : DPTheory.Papers.Paper02.SignVec n) (v : V),
                P i (DPTheory.Papers.Paper02.flipCoord y i) v = P i y v) →
              (∀ (i : Fin n) (y : DPTheory.Papers.Paper02.SignVec n) (b : Bool),
                  MeasurableSet {v | P i y v = some b}) →
                (DPTheory.Papers.Paper02.cubeAvg fun i =>
                    DPTheory.Papers.Paper02.cubeAvg fun y =>
                      ((M y) {v | P i y v = some (y i)}).toReal) ≤
                  (Real.exp ε *
                      DPTheory.Papers.Paper02.cubeAvg fun i =>
                        DPTheory.Papers.Paper02.cubeAvg fun y =>
                          ((M y) {v | P i y v = some !y i}).toReal) +
                    δ
```

### `DPTheory.Papers.Paper02.dp_coordinate_prediction_bound_randomized` (`theorem`, L2862)

```lean
theorem DPTheory.Papers.Paper02.dp_coordinate_prediction_bound_randomized :
∀ {n : ℕ},
  0 < n →
    ∀ {V : Type u_1} {Ω : Type u_2} [inst : MeasurableSpace V] [inst_1 : MeasurableSpace Ω]
      {M : DPTheory.Papers.Paper02.SignVec n → MeasureTheory.Measure V}
      [∀ (y : DPTheory.Papers.Paper02.SignVec n), MeasureTheory.IsProbabilityMeasure (M y)]
      (ρ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ρ] {ε δ : ℝ},
      0 ≤ δ →
        DPTheory.ApproxDP M DPTheory.HammingAdj ε δ →
          ∀ (P : Fin n → DPTheory.Papers.Paper02.SignVec n → V → Ω → Option Bool),
            (∀ (i : Fin n) (y : DPTheory.Papers.Paper02.SignVec n) (v : V) (ω : Ω),
                P i (DPTheory.Papers.Paper02.flipCoord y i) v ω = P i y v ω) →
              (∀ (i : Fin n) (y : DPTheory.Papers.Paper02.SignVec n) (b : Bool),
                  MeasurableSet {p | P i y p.1 p.2 = some b}) →
                (DPTheory.Papers.Paper02.cubeAvg fun i =>
                    DPTheory.Papers.Paper02.cubeAvg fun y =>
                      (((M y).prod ρ) {p | P i y p.1 p.2 = some (y i)}).toReal) ≤
                  (Real.exp ε *
                      DPTheory.Papers.Paper02.cubeAvg fun i =>
                        DPTheory.Papers.Paper02.cubeAvg fun y =>
                          (((M y).prod ρ) {p | P i y p.1 p.2 = some !y i}).toReal) +
                    δ
```

### `DPTheory.Papers.Paper02.erasure_capacity_from_quarter_root_error` (`theorem`, L2883)

```lean
theorem DPTheory.Papers.Paper02.erasure_capacity_from_quarter_root_error :
∀ {A E L ε η₁ : ℝ} {n : ℕ},
  0 < A →
    0 ≤ L →
      E ≤ 2 * Real.exp (2 * η₁ * ε) →
        L ≤ Real.exp (-(η₁ + 1 / 2) * ε) / √(10000 * A) * ↑n ^ (1 / 4) →
          A * E * L ^ 2 ≤ 1 / 5000 * Real.exp (-ε) * √↑n
```

### `DPTheory.Papers.Paper02.taylorExpSum_error_bound` (`theorem`, L2929)

```lean
theorem DPTheory.Papers.Paper02.taylorExpSum_error_bound :
∀ {x : ℝ},
  0 ≤ x →
    have N := ⌈4 * x⌉₊ + 4;
    0 ≤ Real.exp x - DPTheory.Papers.Paper02.taylorExpSum N x ∧
      Real.exp x - DPTheory.Papers.Paper02.taylorExpSum N x < 1 / 5
```

### `DPTheory.Papers.Paper02.quarterRootE_bounds` (`theorem`, L3086)

```lean
theorem DPTheory.Papers.Paper02.quarterRootE_bounds :
∀ {η₁ ε : ℝ},
  0 ≤ η₁ →
    0 ≤ ε →
      Real.exp (2 * η₁ * ε) ≤ ↑(DPTheory.Papers.Paper02.quarterRootE η₁ ε) ∧
        ↑(DPTheory.Papers.Paper02.quarterRootE η₁ ε) ≤ 2 * Real.exp (2 * η₁ * ε)
```

### `DPTheory.Papers.Paper02.erasure_capacity_integer_params_construct` (`theorem`, L3109)

```lean
theorem DPTheory.Papers.Paper02.erasure_capacity_integer_params_construct :
∀ {A n : ℕ} {η₁ ε ℓ : ℝ},
  1 ≤ A →
    0 ≤ η₁ →
      0 ≤ ε →
        0 ≤ ℓ →
          ℓ ≤ Real.exp (-(η₁ + 1 / 2) * ε) / (200 * √↑A) * ↑n ^ (1 / 4) →
            ↑(Nat.clog 2 n) + 2 ≤ Real.exp (-(η₁ + 1 / 2) * ε) / (200 * √↑A) * ↑n ^ (1 / 4) →
              have L := DPTheory.Papers.Paper02.quarterRootL ℓ n;
              have E := DPTheory.Papers.Paper02.quarterRootE η₁ ε;
              have k := DPTheory.Papers.Paper02.quarterRootK A η₁ ε ℓ n;
              ℓ + 1 / 2 < ↑L ∧
                Real.exp (2 * η₁ * ε) ≤ ↑E ∧
                  ↑E ≤ 2 * Real.exp (2 * η₁ * ε) ∧
                    1 ≤ k ∧ ↑k ≤ 1 / 5000 * Real.exp (-ε) * √↑n ∧ k ≤ n
```

### `DPTheory.Papers.Paper02.alice_security_contradiction_gap` (`theorem`, L3186)

```lean
theorem DPTheory.Papers.Paper02.alice_security_contradiction_gap :
∀ {n : ℕ} {k ε δ γ η_coin : ℝ},
  1 ≤ k →
    0 ≤ ε →
      k ≤ 1 / 5000 * Real.exp (-ε) * √↑n →
        δ ≤ 1 / (3 * ↑n) →
          η_coin ≤ 1 / (10 ^ 6 * ↑n) →
            1 / (500 * k) ≤ γ →
              15 * Real.exp ε / √↑n <
                2 * γ - 5 / (2 * √↑n) - k / (2 * ↑n) - η_coin -
                    Real.exp ε * (3 / (2 * √↑n) + k / (2 * ↑n) + η_coin) -
                  δ
```

### `DPTheory.Papers.Paper02.fejerKernel_nonneg` (`theorem`, L3304)

```lean
theorem DPTheory.Papers.Paper02.fejerKernel_nonneg :
∀ (N : ℕ) (θ : ℝ), 0 ≤ DPTheory.Papers.Paper02.fejerKernel N θ
```

### `DPTheory.Papers.Paper02.card_sub_eq_in_range_sq` (`theorem`, L3309)

```lean
theorem DPTheory.Papers.Paper02.card_sub_eq_in_range_sq :
∀ {N : ℕ} {d : ℤ},
  d ∈ Finset.Ioo (-↑N) ↑N →
    {p ∈ Finset.range N ×ˢ Finset.range N | ↑p.1 - ↑p.2 = d}.card = N - d.natAbs
```

### `DPTheory.Papers.Paper02.fejerKernel_eq_complex_sum` (`theorem`, L3347)

```lean
theorem DPTheory.Papers.Paper02.fejerKernel_eq_complex_sum :
∀ {N : ℕ},
  0 < N →
    ∀ (θ : ℝ),
      ↑(DPTheory.Papers.Paper02.fejerKernel N θ) =
        ∑ d ∈ Finset.Ioo (-↑N) ↑N, ↑(1 - |↑d| / ↑N) * Complex.exp (Complex.I * ↑d * ↑θ)
```

### `DPTheory.Papers.Paper02.fejerKernel_eq_cos_sum` (`theorem`, L3414)

```lean
theorem DPTheory.Papers.Paper02.fejerKernel_eq_cos_sum :
∀ {N : ℕ},
  0 < N →
    ∀ (θ : ℝ),
      DPTheory.Papers.Paper02.fejerKernel N θ =
        ∑ d ∈ Finset.Ioo (-↑N) ↑N, (1 - |↑d| / ↑N) * Real.cos (↑d * θ)
```

### `DPTheory.Papers.Paper02.fejerKernel_two_eq` (`theorem`, L3430)

```lean
theorem DPTheory.Papers.Paper02.fejerKernel_two_eq :
∀ (θ : ℝ), DPTheory.Papers.Paper02.fejerKernel 2 θ = 1 + Real.cos θ
```

### `DPTheory.Papers.Paper02.integral_exp_int_mul_I` (`theorem`, L3441)

```lean
theorem DPTheory.Papers.Paper02.integral_exp_int_mul_I :
∀ (k : ℤ),
  ∫ (θ : ℝ) in -Real.pi..Real.pi, Complex.exp (Complex.I * ↑k * ↑θ) =
    if k = 0 then ↑(2 * Real.pi) else 0
```

### `DPTheory.Papers.Paper02.fejerKernel_fourier_coeff` (`theorem`, L3478)

```lean
theorem DPTheory.Papers.Paper02.fejerKernel_fourier_coeff :
∀ {N : ℕ},
  0 < N →
    ∀ (m : ℤ),
      ↑(1 / (2 * Real.pi)) *
          ∫ (θ : ℝ) in -Real.pi..Real.pi,
            ↑(DPTheory.Papers.Paper02.fejerKernel N θ) * Complex.exp (-(Complex.I * ↑m * ↑θ)) =
        ↑(max 0 (1 - |↑m| / ↑N))
```

### `DPTheory.Papers.Paper02.fejerKernel_fourier_coeff_cos` (`theorem`, L3576)

```lean
theorem DPTheory.Papers.Paper02.fejerKernel_fourier_coeff_cos :
∀ {N : ℕ},
  0 < N →
    ∀ (m : ℤ),
      1 / (2 * Real.pi) *
          ∫ (θ : ℝ) in -Real.pi..Real.pi,
            DPTheory.Papers.Paper02.fejerKernel N θ * Real.cos (↑m * θ) =
        max 0 (1 - |↑m| / ↑N)
```

### `DPTheory.Papers.Paper02.contFejerKernel_nonneg` (`theorem`, L3621)

```lean
theorem DPTheory.Papers.Paper02.contFejerKernel_nonneg :
∀ (t : ℝ), 0 ≤ DPTheory.Papers.Paper02.contFejerKernel t
```

### `DPTheory.Papers.Paper02.sin_ge_sub_cube_div_six` (`theorem`, L3624)

```lean
theorem DPTheory.Papers.Paper02.sin_ge_sub_cube_div_six :
∀ {x : ℝ}, 0 ≤ x → x - x ^ 3 / 6 ≤ Real.sin x
```

### `DPTheory.Papers.Paper02.sinc_half_lower_bound` (`theorem`, L3646)

```lean
theorem DPTheory.Papers.Paper02.sinc_half_lower_bound :
∀ {t : ℝ}, |t| ≤ 1 → 23 / 24 ≤ DPTheory.Papers.Paper02.sinc (t / 2)
```

### `DPTheory.Papers.Paper02.discLapPMF_toReal_eq` (`theorem`, L3680)

```lean
theorem DPTheory.Papers.Paper02.discLapPMF_toReal_eq :
∀ (α : ℝ) (hα : 0 < α) (k : ℤ),
  ((DPTheory.discLapPMF α hα) k).toReal =
    (1 - Real.exp (-α)) / (1 + Real.exp (-α)) * Real.exp (-α) ^ k.natAbs
```

### `DPTheory.Papers.Paper02.summable_discLap_cexp` (`theorem`, L3692)

```lean
theorem DPTheory.Papers.Paper02.summable_discLap_cexp :
∀ (α : ℝ) (hα : 0 < α) (θ : ℝ),
  Summable fun k => ↑((DPTheory.discLapPMF α hα) k).toReal * Complex.exp (Complex.I * ↑k * ↑θ)
```

### `DPTheory.Papers.Paper02.discLapCharFn_complex_eq` (`theorem`, L3711)

```lean
theorem DPTheory.Papers.Paper02.discLapCharFn_complex_eq :
∀ (α : ℝ) (hα : 0 < α) (θ : ℝ),
  ∑' (k : ℤ), ↑((DPTheory.discLapPMF α hα) k).toReal * Complex.exp (Complex.I * ↑k * ↑θ) =
    ↑((1 - Real.exp (-α)) ^ 2 /
        ((1 - Real.exp (-α)) ^ 2 + 4 * Real.exp (-α) * Real.sin (θ / 2) ^ 2))
```

### `DPTheory.Papers.Paper02.discLapCharFn_eq` (`theorem`, L3843)

```lean
theorem DPTheory.Papers.Paper02.discLapCharFn_eq :
∀ (α : ℝ) (hα : 0 < α) (θ : ℝ),
  DPTheory.Papers.Paper02.discLapCharFn α hα θ =
    (1 - Real.exp (-α)) ^ 2 / ((1 - Real.exp (-α)) ^ 2 + 4 * Real.exp (-α) * Real.sin (θ / 2) ^ 2)
```

### `DPTheory.Papers.Paper02.discLapCharFn_pos` (`theorem`, L3865)

```lean
theorem DPTheory.Papers.Paper02.discLapCharFn_pos :
∀ (α : ℝ) (hα : 0 < α) (θ : ℝ), 0 < DPTheory.Papers.Paper02.discLapCharFn α hα θ
```

### `DPTheory.Papers.Paper02.sinh_gt_self` (`theorem`, L3875)

```lean
theorem DPTheory.Papers.Paper02.sinh_gt_self :
∀ {x : ℝ}, 0 < x → x < Real.sinh x
```

### `DPTheory.Papers.Paper02.discLapCharFn_ge_contLap` (`theorem`, L3905)

```lean
theorem DPTheory.Papers.Paper02.discLapCharFn_ge_contLap :
∀ (α : ℝ) (hα : 0 < α) (θ : ℝ), (1 + (θ / α) ^ 2)⁻¹ ≤ DPTheory.Papers.Paper02.discLapCharFn α hα θ
```

### `DPTheory.Papers.Paper02.instIsProbabilityMeasureDiscLapNoise` (`theorem`, L3964)

```lean
theorem DPTheory.Papers.Paper02.instIsProbabilityMeasureDiscLapNoise :
∀ (n : ℕ) (α : ℝ) (hα : 0 < α),
  MeasureTheory.IsProbabilityMeasure (DPTheory.Papers.Paper02.discLapNoiseMeasure n α hα)
```

### `DPTheory.Papers.Paper02.instIsProbabilityMeasureCoordDiscLapMech` (`theorem`, L3972)

```lean
theorem DPTheory.Papers.Paper02.instIsProbabilityMeasureCoordDiscLapMech :
∀ (ε : ℝ) (hε : 0 < ε) (b : Bool),
  MeasureTheory.IsProbabilityMeasure (DPTheory.Papers.Paper02.coordDiscLapMech ε hε b)
```

### `DPTheory.Papers.Paper02.instIsProbabilityMeasureVecDiscLapMech` (`theorem`, L3982)

```lean
theorem DPTheory.Papers.Paper02.instIsProbabilityMeasureVecDiscLapMech :
∀ (n : ℕ) (ε : ℝ) (hε : 0 < ε) (y : DPTheory.Papers.Paper02.SignVec n),
  MeasureTheory.IsProbabilityMeasure (DPTheory.Papers.Paper02.vecDiscLapMech n ε hε y)
```

### `DPTheory.Papers.Paper02.hammingAdj_partition` (`theorem`, L3986)

```lean
theorem DPTheory.Papers.Paper02.hammingAdj_partition :
∀ {n : ℕ} {X : Type u_1} [inst : DecidableEq X] {x y : Fin n → X},
  DPTheory.HammingAdj x y →
    (∀ (j : Fin n), x j = y j) ∨ ∃ j₀, True ∧ ∀ (j : Fin n), j ≠ j₀ → x j = y j
```

### `DPTheory.Papers.Paper02.vecDiscLapMech_pureDP` (`theorem`, L4006)

```lean
theorem DPTheory.Papers.Paper02.vecDiscLapMech_pureDP :
∀ (n : ℕ) {ε : ℝ} (hε : 0 < ε),
  DPTheory.PureDP (DPTheory.Papers.Paper02.vecDiscLapMech n ε hε) DPTheory.HammingAdj ε
```

### `DPTheory.Papers.Paper02.vecDiscLapMech_probPureDP` (`theorem`, L4021)

```lean
theorem DPTheory.Papers.Paper02.vecDiscLapMech_probPureDP :
∀ (n : ℕ) {ε : ℝ} (hε : 0 < ε),
  DPTheory.ProbPureDP (DPTheory.Papers.Paper02.vecDiscLapMech n ε hε) DPTheory.HammingAdj ε
```

### `DPTheory.Papers.Paper02.measure_pi_map_pi` (`theorem`, L4026)

```lean
theorem DPTheory.Papers.Paper02.measure_pi_map_pi :
∀ {n : ℕ} (μ : Fin n → MeasureTheory.Measure ℤ)
  [∀ (j : Fin n), MeasureTheory.IsProbabilityMeasure (μ j)] (f : Fin n → ℤ → ℤ),
  MeasureTheory.Measure.map (fun ξ j => f j (ξ j)) (MeasureTheory.Measure.pi μ) =
    MeasureTheory.Measure.pi fun j => MeasureTheory.Measure.map (f j) (μ j)
```

### `DPTheory.Papers.Paper02.vecDiscLapMech_eq_map` (`theorem`, L4043)

```lean
theorem DPTheory.Papers.Paper02.vecDiscLapMech_eq_map :
∀ (n : ℕ) {ε : ℝ} (hε : 0 < ε) (y : DPTheory.Papers.Paper02.SignVec n),
  DPTheory.Papers.Paper02.vecDiscLapMech n ε hε y =
    MeasureTheory.Measure.map (fun ξ j => DPTheory.Papers.Paper02.signInt (y j) + ξ j)
      (DPTheory.Papers.Paper02.discLapNoiseMeasure n (ε / 2) ⋯)
```

### `DPTheory.Papers.Paper02.discLapPMF_map_sign_mul` (`theorem`, L4061)

```lean
theorem DPTheory.Papers.Paper02.discLapPMF_map_sign_mul :
∀ (α : ℝ) (hα : 0 < α) (b : Bool),
  MeasureTheory.Measure.map (fun z => DPTheory.Papers.Paper02.signInt b * z)
      (DPTheory.discLapPMF α hα).toMeasure =
    (DPTheory.discLapPMF α hα).toMeasure
```

### `DPTheory.Papers.Paper02.discLapNoise_sum_charFn` (`theorem`, L4082)

```lean
theorem DPTheory.Papers.Paper02.discLapNoise_sum_charFn :
∀ (m : ℕ) (α : ℝ) (hα : 0 < α) (θ : ℝ),
  ∫ (ξ : Fin m → ℤ),
      Complex.exp
        (Complex.I * ↑(∑ j, ξ j) * ↑θ) ∂DPTheory.Papers.Paper02.discLapNoiseMeasure m α hα =
    ↑(DPTheory.Papers.Paper02.discLapCharFn α hα θ) ^ m
```

### `DPTheory.Papers.Paper02.discLap_sum_fejer_identity` (`theorem`, L4140)

```lean
theorem DPTheory.Papers.Paper02.discLap_sum_fejer_identity :
∀ (m : ℕ) (α : ℝ) (hα : 0 < α),
  ∫ (ξ : Fin m → ℤ),
      max 0 (1 - |∑ j, ↑(ξ j)| / 2) ∂DPTheory.Papers.Paper02.discLapNoiseMeasure m α hα =
    1 / (2 * Real.pi) *
      ∫ (θ : ℝ) in -Real.pi..Real.pi,
        DPTheory.Papers.Paper02.fejerKernel 2 θ * DPTheory.Papers.Paper02.discLapCharFn α hα θ ^ m
```

### `DPTheory.Papers.Paper02.fejer_discLap_integral_lower_bound` (`theorem`, L4221)

```lean
theorem DPTheory.Papers.Paper02.fejer_discLap_integral_lower_bound :
∀ {ε : ℝ} (hε : 0 < ε) {m : ℕ},
  0 < m →
    1 / Real.pi * min 1 (ε / (2 * √↑m)) ≤
      1 / (2 * Real.pi) *
        ∫ (θ : ℝ) in -Real.pi..Real.pi,
          DPTheory.Papers.Paper02.fejerKernel 2 θ *
            DPTheory.Papers.Paper02.discLapCharFn (ε / 2) ⋯ θ ^ m
```

### `DPTheory.Papers.Paper02.fejerDistinguisher_respectsMask` (`theorem`, L4367)

```lean
theorem DPTheory.Papers.Paper02.fejerDistinguisher_respectsMask :
∀ {n : ℕ},
  DPTheory.Papers.Paper02.RespectsMask fun r z w x =>
    DPTheory.Papers.Paper02.fejerDistinguisher r z w
```

### `DPTheory.Papers.Paper02.discLapNoise_sum_subset_dist` (`theorem`, L4380)

```lean
theorem DPTheory.Papers.Paper02.discLapNoise_sum_subset_dist :
∀ {n : ℕ} (α : ℝ) (hα : 0 < α) (S : Finset (Fin n)) (s : Fin n → Bool),
  MeasureTheory.Measure.map (fun ξ => ∑ j ∈ S, DPTheory.Papers.Paper02.signInt (s j) * ξ j)
      (DPTheory.Papers.Paper02.discLapNoiseMeasure n α hα) =
    MeasureTheory.Measure.map (fun η => ∑ k, η k)
      (DPTheory.Papers.Paper02.discLapNoiseMeasure S.card α hα)
```

### `DPTheory.Papers.Paper02.theorem3A_fejer_tightness_barrier` (`theorem`, L4443)

```lean
theorem DPTheory.Papers.Paper02.theorem3A_fejer_tightness_barrier :
∀ {n : ℕ},
  0 < n →
    ∀ {ε : ℝ} (hε : 0 < ε),
      min (1 / 10) (ε / (20 * √↑n)) <
        |DPTheory.Papers.Paper02.cubeAvg fun y =>
            DPTheory.Papers.Paper02.cubeAvg fun i =>
              DPTheory.Papers.Paper02.cubeAvg fun r =>
                ∫ (w : Fin n → ℤ),
                  DPTheory.Papers.Paper02.boolToReal
                      (DPTheory.Papers.Paper02.fejerDistinguisher r y w) -
                    DPTheory.Papers.Paper02.boolToReal
                      (DPTheory.Papers.Paper02.fejerDistinguisher r
                        (DPTheory.Papers.Paper02.flipCoord y i)
                        w) ∂DPTheory.Papers.Paper02.vecDiscLapMech n ε hε y|
```

### `DPTheory.Papers.Paper02.vecDiscLapPMF_toMeasure` (`theorem`, L4827)

```lean
theorem DPTheory.Papers.Paper02.vecDiscLapPMF_toMeasure :
∀ (n : ℕ) {ε : ℝ} (hε : 0 < ε) (y : DPTheory.Papers.Paper02.SignVec n),
  (DPTheory.Papers.Paper02.vecDiscLapPMF n ε hε y).toMeasure =
    DPTheory.Papers.Paper02.vecDiscLapMech n ε hε y
```

### `DPTheory.Papers.Paper02.fejerDistinguisherKernel_respectsMask` (`theorem`, L4880)

```lean
theorem DPTheory.Papers.Paper02.fejerDistinguisherKernel_respectsMask :
∀ {n : ℕ},
  DPTheory.Papers.Paper02.RespectsMaskKernel DPTheory.Papers.Paper02.fejerDistinguisherKernel
```

### `DPTheory.Papers.Paper02.oracleMeanK_fejerDistinguisherKernel` (`theorem`, L4887)

```lean
theorem DPTheory.Papers.Paper02.oracleMeanK_fejerDistinguisherKernel :
∀ {n : ℕ} (r : DPTheory.Papers.Paper02.Mask n) (z : DPTheory.Papers.Paper02.SignVec n)
  (w : Fin n → ℤ),
  DPTheory.Papers.Paper02.oracleMeanK DPTheory.Papers.Paper02.fejerDistinguisherKernel r z w =
    DPTheory.Papers.Paper02.boolToReal (DPTheory.Papers.Paper02.fejerDistinguisher r z w)
```

### `DPTheory.Papers.Paper02.fejerWitnessJointPMF_apply` (`theorem`, L4893)

```lean
theorem DPTheory.Papers.Paper02.fejerWitnessJointPMF_apply :
∀ (n : ℕ) {ε : ℝ} (hε : 0 < ε) (y : DPTheory.Papers.Paper02.SignVec n) (w : Fin n → ℤ),
  (DPTheory.Papers.Paper02.fejerWitnessJointPMF n ε hε) (y, w) =
    (↑(Fintype.card (DPTheory.Papers.Paper02.SignVec n)))⁻¹ *
      (DPTheory.Papers.Paper02.vecDiscLapPMF n ε hε y) w
```

### `DPTheory.Papers.Paper02.integral_finset_sum_real` (`theorem`, L4909)

```lean
theorem DPTheory.Papers.Paper02.integral_finset_sum_real :
∀ {ι : Type u_1} {α : Type u_2} [inst : MeasurableSpace α] {μ : MeasureTheory.Measure α}
  (s : Finset ι) (f : ι → α → ℝ),
  (∀ i ∈ s, MeasureTheory.Integrable (f i) μ) →
    ∫ (a : α), ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ (a : α), f i a ∂μ
```

### `DPTheory.Papers.Paper02.pmfExp_fejerWitnessJointPMF` (`theorem`, L4926)

```lean
theorem DPTheory.Papers.Paper02.pmfExp_fejerWitnessJointPMF :
∀ {n : ℕ} {ε : ℝ} (hε : 0 < ε) {f : DPTheory.Papers.Paper02.SignVec n × (Fin n → ℤ) → ℝ} {C : ℝ},
  (∀ (p : DPTheory.Papers.Paper02.SignVec n × (Fin n → ℤ)), |f p| ≤ C) →
    DPTheory.Papers.Paper02.pmfExp (DPTheory.Papers.Paper02.fejerWitnessJointPMF n ε hε) f =
      DPTheory.Papers.Paper02.cubeAvg fun y =>
        ∫ (w : Fin n → ℤ), f (y, w) ∂DPTheory.Papers.Paper02.vecDiscLapMech n ε hε y
```

### `DPTheory.Papers.Paper02.theorem3A_fejer_tightness_bundled` (`theorem`, L4950)

```lean
theorem DPTheory.Papers.Paper02.theorem3A_fejer_tightness_bundled :
∀ {n : ℕ},
  0 < n →
    ∀ {ε : ℝ} (hε : 0 < ε),
      have μ := DPTheory.Papers.Paper02.fejerWitnessJointPMF n ε hε;
      have F := DPTheory.Papers.Paper02.fejerDistinguisherKernel;
      have γ := min (1 / 10) (ε / (20 * √↑n));
      DPTheory.ProbPureDP (DPTheory.Papers.Paper02.vecDiscLapMech n ε hε) DPTheory.HammingAdj ε ∧
        DPTheory.Papers.Paper02.RespectsMaskKernel F ∧
          γ <
              |DPTheory.Papers.Paper02.pmfExp μ fun yw =>
                  DPTheory.Papers.Paper02.cubeAvg fun i =>
                    DPTheory.Papers.Paper02.cubeAvg fun r =>
                      DPTheory.Papers.Paper02.oracleMeanK F r yw.1 yw.2 -
                        DPTheory.Papers.Paper02.oracleMeanK F r
                          (DPTheory.Papers.Paper02.flipCoord yw.1 i) yw.2| ∧
            (DPTheory.Papers.Paper02.pmfExp μ fun yw =>
                  DPTheory.Papers.Paper02.cubeAvg fun i =>
                    DPTheory.Papers.Paper02.alg1ProbK (2 * n) F i yw.1 yw.2 !yw.1 i) ≤
                √(3 / (2 * ↑n)) ∧
              (DPTheory.Papers.Paper02.pmfExp μ fun yw =>
                    DPTheory.Papers.Paper02.cubeAvg fun i =>
                      DPTheory.Papers.Paper02.alg1ProbK (2 * n) F i yw.1 yw.2 !yw.1 i) <
                  3 / (2 * √↑n) ∧
                (2 * γ - (1 + √(3 / 2)) / √↑n ≤
                    DPTheory.Papers.Paper02.pmfExp μ fun yw =>
                      DPTheory.Papers.Paper02.cubeAvg fun i =>
                        DPTheory.Papers.Paper02.alg1ProbK (2 * n) F i yw.1 yw.2 (yw.1 i)) ∧
                  2 * γ - 5 / (2 * √↑n) <
                    DPTheory.Papers.Paper02.pmfExp μ fun yw =>
                      DPTheory.Papers.Paper02.cubeAvg fun i =>
                        DPTheory.Papers.Paper02.alg1ProbK (2 * n) F i yw.1 yw.2 (yw.1 i)
```

### `DPTheory.Papers.Paper02.discLapPMF_variance_lt_contLap` (`theorem`, L5074)

```lean
theorem DPTheory.Papers.Paper02.discLapPMF_variance_lt_contLap :
∀ {b : ℝ} (hb : 0 < b), ∫ (k : ℤ), ↑k ^ 2 ∂(DPTheory.discLapPMF (1 / b) ⋯).toMeasure < 2 * b ^ 2
```

### `DPTheory.Papers.Paper02.barrierDeltaAcc_pos` (`theorem`, L5120)

```lean
theorem DPTheory.Papers.Paper02.barrierDeltaAcc_pos :
∀ {η : ℝ}, 0 < η → 0 < DPTheory.Papers.Paper02.barrierDeltaAcc η
```

### `DPTheory.Papers.Paper02.barrierDeltaAcc_le_mill` (`theorem`, L5123)

```lean
theorem DPTheory.Papers.Paper02.barrierDeltaAcc_le_mill :
∀ {η : ℝ}, DPTheory.Papers.Paper02.barrierDeltaAcc η ≤ 1 / 1000
```

### `DPTheory.Papers.Paper02.barrierDeltaAcc_le_quarter` (`theorem`, L5126)

```lean
theorem DPTheory.Papers.Paper02.barrierDeltaAcc_le_quarter :
∀ {η : ℝ}, DPTheory.Papers.Paper02.barrierDeltaAcc η ≤ η / 4
```

### `DPTheory.Papers.Paper02.log_inv_barrierDeltaAcc_pos` (`theorem`, L5129)

```lean
theorem DPTheory.Papers.Paper02.log_inv_barrierDeltaAcc_pos :
∀ {η : ℝ}, 0 < η → 0 < Real.log (1 / DPTheory.Papers.Paper02.barrierDeltaAcc η)
```

### `DPTheory.Papers.Paper02.barrierNoiseScale_ge` (`theorem`, L5137)

```lean
theorem DPTheory.Papers.Paper02.barrierNoiseScale_ge :
∀ {ε η ℓ : ℝ},
  0 < ε →
    0 < η →
      4 * Real.log (1 / DPTheory.Papers.Paper02.barrierDeltaAcc η) / ε ≤ ↑⌊ℓ⌋₊ →
        4 / ε ≤ DPTheory.Papers.Paper02.barrierNoiseScale η ℓ
```

### `DPTheory.Papers.Paper02.instIsProbabilityMeasureInnerProdDiscLap` (`theorem`, L5154)

```lean
theorem DPTheory.Papers.Paper02.instIsProbabilityMeasureInnerProdDiscLap :
∀ {n : ℕ} (x : DPTheory.Papers.Paper02.SignVec n) (ℓ' : ℝ) (hℓ' : 0 < ℓ')
  (y : DPTheory.Papers.Paper02.SignVec n),
  MeasureTheory.IsProbabilityMeasure (DPTheory.Papers.Paper02.innerProdDiscLapMech x ℓ' hℓ' y)
```

### `DPTheory.Papers.Paper02.innerProdInt_sens` (`theorem`, L5158)

```lean
theorem DPTheory.Papers.Paper02.innerProdInt_sens :
∀ {n : ℕ} (x : DPTheory.Papers.Paper02.SignVec n) {y₁ y₂ : DPTheory.Papers.Paper02.SignVec n},
  DPTheory.HammingAdj y₁ y₂ →
    |DPTheory.Papers.Paper02.innerProdInt x y₁ - DPTheory.Papers.Paper02.innerProdInt x y₂| ≤ 2
```

### `DPTheory.Papers.Paper02.innerProdInt_comm` (`theorem`, L5170)

```lean
theorem DPTheory.Papers.Paper02.innerProdInt_comm :
∀ {n : ℕ} (x y : DPTheory.Papers.Paper02.SignVec n),
  DPTheory.Papers.Paper02.innerProdInt x y = DPTheory.Papers.Paper02.innerProdInt y x
```

### `DPTheory.Papers.Paper02.instIsProbabilityMeasureCPrivAsymAliceView` (`theorem`, L5181)

```lean
theorem DPTheory.Papers.Paper02.instIsProbabilityMeasureCPrivAsymAliceView :
∀ (n : ℕ) (ε : ℝ) (hε : 0 < ε) (ℓ' : ℝ) (hℓ' : 0 < ℓ') (x y : DPTheory.Papers.Paper02.SignVec n),
  MeasureTheory.IsProbabilityMeasure (DPTheory.Papers.Paper02.cPrivAsymAliceView n ε hε ℓ' hℓ' x y)
```

### `DPTheory.Papers.Paper02.instIsProbabilityMeasureCPrivAsymBobView` (`theorem`, L5191)

```lean
theorem DPTheory.Papers.Paper02.instIsProbabilityMeasureCPrivAsymBobView :
∀ (n : ℕ) (ℓ' : ℝ) (hℓ' : 0 < ℓ') (y x : DPTheory.Papers.Paper02.SignVec n),
  MeasureTheory.IsProbabilityMeasure (DPTheory.Papers.Paper02.cPrivAsymBobView n ℓ' hℓ' y x)
```

### `DPTheory.Papers.Paper02.cPrivAsym_alice_probPureDP` (`theorem`, L5195)

```lean
theorem DPTheory.Papers.Paper02.cPrivAsym_alice_probPureDP :
∀ (n : ℕ) {ε ℓ' : ℝ} (hε : 0 < ε) (hℓ' : 4 / ε ≤ ℓ') (x : DPTheory.Papers.Paper02.SignVec n),
  DPTheory.ProbPureDP (DPTheory.Papers.Paper02.cPrivAsymAliceView n ε hε ℓ' ⋯ x) DPTheory.HammingAdj
    ε
```

### `DPTheory.Papers.Paper02.cPrivAsym_bob_probPureDP` (`theorem`, L5218)

```lean
theorem DPTheory.Papers.Paper02.cPrivAsym_bob_probPureDP :
∀ (n : ℕ) {ε ℓ' : ℝ} (hε : 0 < ε) (hℓ' : 4 / ε ≤ ℓ') (y : DPTheory.Papers.Paper02.SignVec n),
  DPTheory.ProbPureDP (DPTheory.Papers.Paper02.cPrivAsymBobView n ℓ' ⋯ y) DPTheory.HammingAdj
    (ε / 2)
```

### `DPTheory.Papers.Paper02.instIsProbabilityMeasureCPrivAsymNoise` (`theorem`, L5239)

```lean
theorem DPTheory.Papers.Paper02.instIsProbabilityMeasureCPrivAsymNoise :
∀ (n : ℕ) (ε : ℝ) (hε : 0 < ε) (ℓ' : ℝ) (hℓ' : 0 < ℓ'),
  MeasureTheory.IsProbabilityMeasure (DPTheory.Papers.Paper02.cPrivAsymNoiseMeasure n ε hε ℓ' hℓ')
```

### `DPTheory.Papers.Paper02.instIsProbabilityMeasureCPrivAsymJoint` (`theorem`, L5253)

```lean
theorem DPTheory.Papers.Paper02.instIsProbabilityMeasureCPrivAsymJoint :
∀ (n : ℕ) (ε : ℝ) (hε : 0 < ε) (ℓ' : ℝ) (hℓ' : 0 < ℓ') (x y : DPTheory.Papers.Paper02.SignVec n),
  MeasureTheory.IsProbabilityMeasure
    (DPTheory.Papers.Paper02.cPrivAsymJointChannel n ε hε ℓ' hℓ' x y)
```

### `DPTheory.Papers.Paper02.innerProdDiscLapMech_eq_map` (`theorem`, L5259)

```lean
theorem DPTheory.Papers.Paper02.innerProdDiscLapMech_eq_map :
∀ {n : ℕ} (x : DPTheory.Papers.Paper02.SignVec n) (ℓ' : ℝ) (hℓ' : 0 < ℓ')
  (y : DPTheory.Papers.Paper02.SignVec n),
  DPTheory.Papers.Paper02.innerProdDiscLapMech x ℓ' hℓ' y =
    MeasureTheory.Measure.map (fun e => DPTheory.Papers.Paper02.innerProdInt x y + e)
      (DPTheory.discLapPMF (1 / ℓ') ⋯).toMeasure
```

### `DPTheory.Papers.Paper02.cPrivAsymJointChannel_alice_marginal` (`theorem`, L5273)

```lean
theorem DPTheory.Papers.Paper02.cPrivAsymJointChannel_alice_marginal :
∀ (n : ℕ) {ε ℓ' : ℝ} (hε : 0 < ε) (hℓ' : 0 < ℓ') (x y : DPTheory.Papers.Paper02.SignVec n),
  MeasureTheory.Measure.map Prod.fst
      (DPTheory.Papers.Paper02.cPrivAsymJointChannel n ε hε ℓ' hℓ' x y) =
    DPTheory.Papers.Paper02.cPrivAsymAliceView n ε hε ℓ' hℓ' x y
```

### `DPTheory.Papers.Paper02.cPrivAsymJointChannel_bob_marginal` (`theorem`, L5300)

```lean
theorem DPTheory.Papers.Paper02.cPrivAsymJointChannel_bob_marginal :
∀ (n : ℕ) {ε ℓ' : ℝ} (hε : 0 < ε) (hℓ' : 0 < ℓ') (x y : DPTheory.Papers.Paper02.SignVec n),
  MeasureTheory.Measure.map Prod.snd
      (DPTheory.Papers.Paper02.cPrivAsymJointChannel n ε hε ℓ' hℓ' x y) =
    DPTheory.Papers.Paper02.cPrivAsymBobView n ℓ' hℓ' y x
```

### `DPTheory.Papers.Paper02.cPrivAsymJointChannel_shared_z` (`theorem`, L5317)

```lean
theorem DPTheory.Papers.Paper02.cPrivAsymJointChannel_shared_z :
∀ (n : ℕ) {ε ℓ' : ℝ} (hε : 0 < ε) (hℓ' : 0 < ℓ') (x y : DPTheory.Papers.Paper02.SignVec n),
  (DPTheory.Papers.Paper02.cPrivAsymJointChannel n ε hε ℓ' hℓ' x y) {uv | uv.1.2 = uv.2} = 1
```

### `DPTheory.Papers.Paper02.cPrivAsym_accuracy_tail` (`theorem`, L5329)

```lean
theorem DPTheory.Papers.Paper02.cPrivAsym_accuracy_tail :
∀ {ε η ℓ : ℝ} (hε : 0 < ε) (hη : 0 < η)
  (hℓ : 4 * Real.log (1 / DPTheory.Papers.Paper02.barrierDeltaAcc η) / ε ≤ ↑⌊ℓ⌋₊),
  let ℓ' := DPTheory.Papers.Paper02.barrierNoiseScale η ℓ;
  have hℓ' := ⋯;
  ((DPTheory.discLapPMF (1 / ℓ') ⋯).toMeasure {k | ↑⌊ℓ⌋₊ < |k|}).toReal <
    DPTheory.Papers.Paper02.barrierDeltaAcc η
```

### `DPTheory.Papers.Paper02.cPrivAsymJointChannel_accuracy` (`theorem`, L5369)

```lean
theorem DPTheory.Papers.Paper02.cPrivAsymJointChannel_accuracy :
∀ (n : ℕ) {ε η ℓ : ℝ} (hε : 0 < ε) (hη : 0 < η)
  (hℓ : 4 * Real.log (1 / DPTheory.Papers.Paper02.barrierDeltaAcc η) / ε ≤ ↑⌊ℓ⌋₊),
  let ℓ' := DPTheory.Papers.Paper02.barrierNoiseScale η ℓ;
  have hℓ' := ⋯;
  (∀ (x y : DPTheory.Papers.Paper02.SignVec n),
      1 - DPTheory.Papers.Paper02.barrierDeltaAcc η <
        ((DPTheory.Papers.Paper02.cPrivAsymJointChannel n ε hε ℓ' hℓ' x y)
            {uv | |↑uv.2 - ↑(DPTheory.Papers.Paper02.innerProdInt x y)| ≤ ℓ}).toReal) ∧
    999 / 1000 <
      DPTheory.Papers.Paper02.cubeAvg fun x =>
        DPTheory.Papers.Paper02.cubeAvg fun y =>
          ((DPTheory.Papers.Paper02.cPrivAsymJointChannel n ε hε ℓ' hℓ' x y)
              {uv | |↑uv.2 - ↑(DPTheory.Papers.Paper02.innerProdInt x y)| ≤ ℓ}).toReal
```

### `DPTheory.Papers.Paper02.discLapWeight_eq_geom` (`theorem`, L5468)

```lean
theorem DPTheory.Papers.Paper02.discLapWeight_eq_geom :
∀ (α : ℝ) (k : ℤ),
  DPTheory.discLapWeight α k = (1 - Real.exp (-α)) / (1 + Real.exp (-α)) * Real.exp (-α) ^ k.natAbs
```

### `DPTheory.Papers.Paper02.discLapPMF_integrable_id` (`theorem`, L5479)

```lean
theorem DPTheory.Papers.Paper02.discLapPMF_integrable_id :
∀ (α : ℝ) (hα : 0 < α), MeasureTheory.Integrable (fun k => ↑k) (DPTheory.discLapPMF α hα).toMeasure
```

### `DPTheory.Papers.Paper02.discLapPMF_integrable_sq` (`theorem`, L5534)

```lean
theorem DPTheory.Papers.Paper02.discLapPMF_integrable_sq :
∀ (α : ℝ) (hα : 0 < α),
  MeasureTheory.Integrable (fun k => ↑k ^ 2) (DPTheory.discLapPMF α hα).toMeasure
```

### `DPTheory.Papers.Paper02.discLapNoise_sum_integrable` (`theorem`, L5588)

```lean
theorem DPTheory.Papers.Paper02.discLapNoise_sum_integrable :
∀ (m : ℕ) (α : ℝ) (hα : 0 < α),
  MeasureTheory.Integrable (fun η => ∑ k, ↑(η k))
      (DPTheory.Papers.Paper02.discLapNoiseMeasure m α hα) ∧
    MeasureTheory.Integrable (fun η => (∑ k, ↑(η k)) ^ 2)
      (DPTheory.Papers.Paper02.discLapNoiseMeasure m α hα)
```

### `DPTheory.Papers.Paper02.discLapNoise_sum_moments` (`theorem`, L5635)

```lean
theorem DPTheory.Papers.Paper02.discLapNoise_sum_moments :
∀ (m : ℕ) (α : ℝ) (hα : 0 < α),
  ∫ (η : Fin m → ℤ), ∑ k, ↑(η k) ∂DPTheory.Papers.Paper02.discLapNoiseMeasure m α hα = 0 ∧
    ∫ (η : Fin m → ℤ), (∑ k, ↑(η k)) ^ 2 ∂DPTheory.Papers.Paper02.discLapNoiseMeasure m α hα =
      ↑m * (2 * Real.exp (-α) / (1 - Real.exp (-α)) ^ 2)
```

### `DPTheory.Papers.Paper02.discLapNoise_sum_one_sided_chebyshev` (`theorem`, L5724)

```lean
theorem DPTheory.Papers.Paper02.discLapNoise_sum_one_sided_chebyshev :
∀ (m : ℕ) {α a : ℝ} (hα : 0 < α),
  0 < a →
    ((DPTheory.Papers.Paper02.discLapNoiseMeasure m α hα) {η | a < ∑ k, ↑(η k)}).toReal =
        ((DPTheory.Papers.Paper02.discLapNoiseMeasure m α hα) {η | ∑ k, ↑(η k) < -a}).toReal ∧
      ((DPTheory.Papers.Paper02.discLapNoiseMeasure m α hα) {η | a < ∑ k, ↑(η k)}).toReal ≤
        ↑m * (2 * Real.exp (-α) / (1 - Real.exp (-α)) ^ 2) / (2 * a ^ 2)
```

### `DPTheory.Papers.Paper02.barrier_alice_detector_bounds` (`theorem`, L5783)

```lean
theorem DPTheory.Papers.Paper02.barrier_alice_detector_bounds :
∀ {m : ℕ},
  0 < m →
    ∀ {ε η : ℝ} (hε : 0 < ε),
      0 < η →
        have τ := 8 / √η * √↑m / ε;
        ((DPTheory.Papers.Paper02.discLapNoiseMeasure m (ε / 4) ⋯)
                {η' | ↑m + ∑ k, ↑(η' k) < ↑m - τ}).toReal ≤
            η / 4 ∧
          ∀ (dH : ℝ),
            τ < dH →
              1 - η / 4 ≤
                ((DPTheory.Papers.Paper02.discLapNoiseMeasure m (ε / 4) ⋯)
                    {η' | ↑m - 2 * dH + ∑ k, ↑(η' k) < ↑m - τ}).toReal
```

### `DPTheory.Papers.Paper02.fixedSumAvg_perm` (`theorem`, L5866)

```lean
theorem DPTheory.Papers.Paper02.fixedSumAvg_perm :
∀ (m : ℕ) (W : ℤ) (σ : Equiv.Perm (Fin m)) (f : DPTheory.Papers.Paper02.SignVec m → ℝ),
  (DPTheory.Papers.Paper02.fixedSumAvg m W fun v => f (v ∘ ⇑σ)) =
    DPTheory.Papers.Paper02.fixedSumAvg m W f
```

### `DPTheory.Papers.Paper02.fixedSum_coord_mean` (`theorem`, L5885)

```lean
theorem DPTheory.Papers.Paper02.fixedSum_coord_mean :
∀ {m : ℕ},
  0 < m →
    ∀ (W : ℤ),
      (DPTheory.Papers.Paper02.fixedSumSet m W).Nonempty →
        ∀ (i : Fin m),
          (DPTheory.Papers.Paper02.fixedSumAvg m W fun v =>
              DPTheory.Papers.Paper02.signReal (v i)) =
            ↑W / ↑m
```

### `DPTheory.Papers.Paper02.fixedSum_pair_prod_mean` (`theorem`, L5917)

```lean
theorem DPTheory.Papers.Paper02.fixedSum_pair_prod_mean :
∀ {m : ℕ},
  2 ≤ m →
    ∀ (W : ℤ),
      (DPTheory.Papers.Paper02.fixedSumSet m W).Nonempty →
        ∀ {i j : Fin m},
          i ≠ j →
            (DPTheory.Papers.Paper02.fixedSumAvg m W fun v =>
                DPTheory.Papers.Paper02.signReal (v i) * DPTheory.Papers.Paper02.signReal (v j)) =
              (↑W ^ 2 - ↑m) / (↑m * (↑m - 1))
```

### `DPTheory.Papers.Paper02.fixedSum_subset_variance_eq` (`theorem`, L6005)

```lean
theorem DPTheory.Papers.Paper02.fixedSum_subset_variance_eq :
∀ {m : ℕ},
  2 ≤ m →
    ∀ (W : ℤ),
      (DPTheory.Papers.Paper02.fixedSumSet m W).Nonempty →
        ∀ (S : Finset (Fin m)),
          (DPTheory.Papers.Paper02.fixedSumAvg m W fun v =>
              (∑ i ∈ S, DPTheory.Papers.Paper02.signReal (v i) - ↑S.card / ↑m * ↑W) ^ 2) =
            ↑S.card * (1 - ↑W ^ 2 / ↑m ^ 2) * ((↑m - ↑S.card) / (↑m - 1))
```

### `DPTheory.Papers.Paper02.fixedSum_subset_variance_le` (`theorem`, L6076)

```lean
theorem DPTheory.Papers.Paper02.fixedSum_subset_variance_le :
∀ {m : ℕ},
  0 < m →
    ∀ (W : ℤ),
      (DPTheory.Papers.Paper02.fixedSumSet m W).Nonempty →
        ∀ (S : Finset (Fin m)),
          (DPTheory.Papers.Paper02.fixedSumAvg m W fun v =>
              (∑ i ∈ S, DPTheory.Papers.Paper02.signReal (v i) - ↑S.card / ↑m * ↑W) ^ 2) ≤
            ↑S.card
```

### `DPTheory.Papers.Paper02.barrier_bob_chebyshev_error_le` (`theorem`, L6145)

```lean
theorem DPTheory.Papers.Paper02.barrier_bob_chebyshev_error_le :
∀ {n m : ℕ},
  0 < n →
    0 < m →
      ∀ {ε η ℓ : ℝ},
        0 < ε →
          0 < η →
            8 * √2 / 999 * η ^ (-3 / 4) * (↑n ^ (1 / 4) / √ε) ≤ ℓ →
              ∀ (W : ℤ),
                (DPTheory.Papers.Paper02.fixedSumSet m W).Nonempty →
                  ∀ (S : Finset (Fin m)),
                    ↑S.card ≤ 8 / √η * √↑n / ε →
                      ↑{v ∈ DPTheory.Papers.Paper02.fixedSumSet m W |
                                999 * ℓ <
                                  |2 *
                                      (∑ i ∈ S, DPTheory.Papers.Paper02.signReal (v i) -
                                        ↑S.card / ↑m * ↑W)|}.card /
                          ↑(DPTheory.Papers.Paper02.fixedSumSet m W).card ≤
                        η / 4
```

### `DPTheory.Papers.Paper02.barrier_bob_error_decomp` (`theorem`, L6242)

```lean
theorem DPTheory.Papers.Paper02.barrier_bob_error_decomp :
∀ {m dH : ℕ},
  0 < m →
    dH ≤ m →
      ∀ {W sumS e ℓ : ℝ},
        |2 * (sumS - ↑dH / ↑m * W)| ≤ 999 * ℓ →
          |e| ≤ ℓ → |W - 2 * sumS - (1 - 2 * ↑dH / ↑m) * (W + e)| ≤ 1000 * ℓ
```

### `DPTheory.Papers.Paper02.theorem3B_perturbed_reveal_barrier_tradeoff` (`theorem`, L6273)

```lean
theorem DPTheory.Papers.Paper02.theorem3B_perturbed_reveal_barrier_tradeoff :
∀ {β η p q : ℝ},
  0 ≤ β → β ≤ 1 → 0 < η → β * (1 - η / 4) - η / 4 ≤ p → 1 - β - η / 4 - η / 4 ≤ q → 1 - η ≤ p + q
```

### `DPTheory.Papers.Paper02.hiddenCount_le` (`theorem`, L6291)

```lean
theorem DPTheory.Papers.Paper02.hiddenCount_le :
∀ {n : ℕ} (r : DPTheory.Papers.Paper02.Mask n), DPTheory.Papers.Paper02.hiddenCount r ≤ n
```

### `DPTheory.Papers.Paper02.pertCount_le_hiddenCount` (`theorem`, L6313)

```lean
theorem DPTheory.Papers.Paper02.pertCount_le_hiddenCount :
∀ {n : ℕ} (r : DPTheory.Papers.Paper02.Mask n) (y : DPTheory.Papers.Paper02.SignVec n)
  (yHat : DPTheory.Papers.Paper02.HiddenView r),
  DPTheory.Papers.Paper02.pertCount r y yHat ≤ DPTheory.Papers.Paper02.hiddenCount r
```

### `DPTheory.Papers.Paper02.pertCount_hiddenView_self` (`theorem`, L6321)

```lean
theorem DPTheory.Papers.Paper02.pertCount_hiddenView_self :
∀ {n : ℕ} (r : DPTheory.Papers.Paper02.Mask n) (y : DPTheory.Papers.Paper02.SignVec n),
  DPTheory.Papers.Paper02.pertCount r y (DPTheory.Papers.Paper02.hiddenView r y) = 0
```

### `DPTheory.Papers.Paper02.barrierTau_zero` (`theorem`, L6369)

```lean
theorem DPTheory.Papers.Paper02.barrierTau_zero :
∀ (ε η : ℝ), DPTheory.Papers.Paper02.barrierTau ε η 0 = 0
```

### `DPTheory.Papers.Paper02.barrierTau_mono` (`theorem`, L6372)

```lean
theorem DPTheory.Papers.Paper02.barrierTau_mono :
∀ {ε η : ℝ},
  0 < ε →
    0 < η →
      ∀ {m₁ m₂ : ℕ},
        m₁ ≤ m₂ →
          DPTheory.Papers.Paper02.barrierTau ε η m₁ ≤ DPTheory.Papers.Paper02.barrierTau ε η m₂
```

### `DPTheory.Papers.Paper02.probErasure_le` (`theorem`, L6465)

```lean
theorem DPTheory.Papers.Paper02.probErasure_le :
∀ {n : ℕ} (Γ : DPTheory.Papers.Paper02.PerturbedRevealProtocol n) {ε ℓ' : ℝ} (hε : 0 < ε)
  (hℓ' : 0 < ℓ')
  {f g :
    DPTheory.Papers.Paper02.SignVec n →
      DPTheory.Papers.Paper02.SignVec n →
        (r : DPTheory.Papers.Paper02.Mask n) →
          (Fin n → ℤ) → ℤ → DPTheory.Papers.Paper02.HiddenView r → ℝ}
  {C : ℝ},
  (∀ (x y : DPTheory.Papers.Paper02.SignVec n) (r : DPTheory.Papers.Paper02.Mask n) (ξ : Fin n → ℤ)
      (e : ℤ) (yHat : DPTheory.Papers.Paper02.HiddenView r), |f x y r ξ e yHat| ≤ C) →
    (∀ (x y : DPTheory.Papers.Paper02.SignVec n) (r : DPTheory.Papers.Paper02.Mask n)
        (ξ : Fin n → ℤ) (e : ℤ) (yHat : DPTheory.Papers.Paper02.HiddenView r),
        |g x y r ξ e yHat| ≤ C) →
      (∀ (x y : DPTheory.Papers.Paper02.SignVec n) (r : DPTheory.Papers.Paper02.Mask n)
          (ξ : Fin n → ℤ) (e : ℤ) (yHat : DPTheory.Papers.Paper02.HiddenView r),
          f x y r ξ e yHat ≤ g x y r ξ e yHat) →
        DPTheory.Papers.Paper02.probErasure Γ ε hε ℓ' hℓ' f ≤
          DPTheory.Papers.Paper02.probErasure Γ ε hε ℓ' hℓ' g
```

### `DPTheory.Papers.Paper02.probErasure_const` (`theorem`, L6496)

```lean
theorem DPTheory.Papers.Paper02.probErasure_const :
∀ {n : ℕ} (Γ : DPTheory.Papers.Paper02.PerturbedRevealProtocol n) {ε ℓ' : ℝ} (hε : 0 < ε)
  (hℓ' : 0 < ℓ') (c : ℝ),
  (DPTheory.Papers.Paper02.probErasure Γ ε hε ℓ' hℓ' fun x x_1 x_2 x_3 x_4 x_5 => c) = c
```

### `DPTheory.Papers.Paper02.probErasure_sub` (`theorem`, L6504)

```lean
theorem DPTheory.Papers.Paper02.probErasure_sub :
∀ {n : ℕ} (Γ : DPTheory.Papers.Paper02.PerturbedRevealProtocol n) {ε ℓ' : ℝ} (hε : 0 < ε)
  (hℓ' : 0 < ℓ')
  {f g :
    DPTheory.Papers.Paper02.SignVec n →
      DPTheory.Papers.Paper02.SignVec n →
        (r : DPTheory.Papers.Paper02.Mask n) →
          (Fin n → ℤ) → ℤ → DPTheory.Papers.Paper02.HiddenView r → ℝ}
  {C : ℝ},
  (∀ (x y : DPTheory.Papers.Paper02.SignVec n) (r : DPTheory.Papers.Paper02.Mask n) (ξ : Fin n → ℤ)
      (e : ℤ) (yHat : DPTheory.Papers.Paper02.HiddenView r), |f x y r ξ e yHat| ≤ C) →
    (∀ (x y : DPTheory.Papers.Paper02.SignVec n) (r : DPTheory.Papers.Paper02.Mask n)
        (ξ : Fin n → ℤ) (e : ℤ) (yHat : DPTheory.Papers.Paper02.HiddenView r),
        |g x y r ξ e yHat| ≤ C) →
      (DPTheory.Papers.Paper02.probErasure Γ ε hε ℓ' hℓ' fun x y r ξ e yHat =>
          f x y r ξ e yHat - g x y r ξ e yHat) =
        DPTheory.Papers.Paper02.probErasure Γ ε hε ℓ' hℓ' f -
          DPTheory.Papers.Paper02.probErasure Γ ε hε ℓ' hℓ' g
```

### `DPTheory.Papers.Paper02.protocolBeta_mem_Icc` (`theorem`, L6538)

```lean
theorem DPTheory.Papers.Paper02.protocolBeta_mem_Icc :
∀ {n : ℕ} (Γ : DPTheory.Papers.Paper02.PerturbedRevealProtocol n) {ε η ℓ' : ℝ} (hε : 0 < ε)
  (hℓ' : 0 < ℓ'),
  0 ≤ DPTheory.Papers.Paper02.protocolBeta Γ ε η ℓ' hε hℓ' ∧
    DPTheory.Papers.Paper02.protocolBeta Γ ε η ℓ' hε hℓ' ≤ 1
```

### `DPTheory.Papers.Paper02.barrierAliceTestStat_decomp` (`theorem`, L6562)

```lean
theorem DPTheory.Papers.Paper02.barrierAliceTestStat_decomp :
∀ {n : ℕ} (y : DPTheory.Papers.Paper02.SignVec n) (ξ : Fin n → ℤ)
  (r : DPTheory.Papers.Paper02.Mask n) (yHat : DPTheory.Papers.Paper02.HiddenView r),
  DPTheory.Papers.Paper02.barrierAliceTestStat
      (fun j => DPTheory.Papers.Paper02.signInt (y j) + ξ j) r yHat =
    ↑(DPTheory.Papers.Paper02.hiddenCount r) - 2 * ↑(DPTheory.Papers.Paper02.pertCount r y yHat) +
      ∑ j ∈ DPTheory.Papers.Paper02.hiddenSet r,
        DPTheory.Papers.Paper02.signInt (DPTheory.Papers.Paper02.extendHidden r yHat j) * ξ j
```

### `DPTheory.Papers.Paper02.barrierAliceDetector_fiber_bounds` (`theorem`, L6604)

```lean
theorem DPTheory.Papers.Paper02.barrierAliceDetector_fiber_bounds :
∀ {n : ℕ} {ε η : ℝ} (hε : 0 < ε),
  0 < η →
    ∀ (y : DPTheory.Papers.Paper02.SignVec n) (r : DPTheory.Papers.Paper02.Mask n)
      (yHat : DPTheory.Papers.Paper02.HiddenView r),
      (DPTheory.Papers.Paper02.hiddenCount r = 0 →
          ∫ (ξ : Fin n → ℤ),
              DPTheory.Papers.Paper02.boolToReal
                (DPTheory.Papers.Paper02.barrierAliceDetector ε η
                  (fun j => DPTheory.Papers.Paper02.signInt (y j) + ξ j) r
                  yHat) ∂DPTheory.Papers.Paper02.discLapNoiseMeasure n (ε / 4) ⋯ =
            0) ∧
        (DPTheory.Papers.Paper02.pertCount r y yHat = 0 →
            ∫ (ξ : Fin n → ℤ),
                DPTheory.Papers.Paper02.boolToReal
                  (DPTheory.Papers.Paper02.barrierAliceDetector ε η
                    (fun j => DPTheory.Papers.Paper02.signInt (y j) + ξ j) r
                    yHat) ∂DPTheory.Papers.Paper02.discLapNoiseMeasure n (ε / 4) ⋯ ≤
              η / 4) ∧
          (DPTheory.Papers.Paper02.barrierTau ε η (DPTheory.Papers.Paper02.hiddenCount r) <
              ↑(DPTheory.Papers.Paper02.pertCount r y yHat) →
            1 - η / 4 ≤
              ∫ (ξ : Fin n → ℤ),
                DPTheory.Papers.Paper02.boolToReal
                  (DPTheory.Papers.Paper02.barrierAliceDetector ε η
                    (fun j => DPTheory.Papers.Paper02.signInt (y j) + ξ j) r
                    yHat) ∂DPTheory.Papers.Paper02.discLapNoiseMeasure n (ε / 4) ⋯)
```

### `DPTheory.Papers.Paper02.protocol_alice_adv_lower_bound` (`theorem`, L6716)

```lean
theorem DPTheory.Papers.Paper02.protocol_alice_adv_lower_bound :
∀ {n : ℕ} (Γ : DPTheory.Papers.Paper02.PerturbedRevealProtocol n) {ε η ℓ' : ℝ} (hε : 0 < ε),
  0 < η →
    ∀ (hℓ' : 0 < ℓ'),
      DPTheory.Papers.Paper02.protocolAliceFalsePos Γ ε η ℓ' hε hℓ' ≤ η / 4 ∧
        DPTheory.Papers.Paper02.protocolBeta Γ ε η ℓ' hε hℓ' * (1 - η / 4) ≤
            DPTheory.Papers.Paper02.protocolAliceTruePos Γ ε η ℓ' hε hℓ' ∧
          DPTheory.Papers.Paper02.protocolBeta Γ ε η ℓ' hε hℓ' * (1 - η / 4) - η / 4 ≤
            DPTheory.Papers.Paper02.protocolAliceAdv Γ ε η ℓ' hε hℓ'
```

### `DPTheory.Papers.Paper02.xnorBool_invol` (`theorem`, L6859)

```lean
theorem DPTheory.Papers.Paper02.xnorBool_invol :
∀ (a b : Bool), DPTheory.Papers.Paper02.xnorBool (DPTheory.Papers.Paper02.xnorBool a b) b = a
```

### `DPTheory.Papers.Paper02.signInt_xnorBool` (`theorem`, L6862)

```lean
theorem DPTheory.Papers.Paper02.signInt_xnorBool :
∀ (a b : Bool),
  DPTheory.Papers.Paper02.signInt (DPTheory.Papers.Paper02.xnorBool a b) =
    DPTheory.Papers.Paper02.signInt a * DPTheory.Papers.Paper02.signInt b
```

### `DPTheory.Papers.Paper02.pertFinset_card` (`theorem`, L6903)

```lean
theorem DPTheory.Papers.Paper02.pertFinset_card :
∀ {n : ℕ} (r : DPTheory.Papers.Paper02.Mask n) (y : DPTheory.Papers.Paper02.SignVec n)
  (yHat : DPTheory.Papers.Paper02.HiddenView r),
  (DPTheory.Papers.Paper02.pertFinset r y yHat).card = DPTheory.Papers.Paper02.pertCount r y yHat
```

### `DPTheory.Papers.Paper02.signVecMaskProdEquiv_symm_revealed` (`theorem`, L6915)

```lean
theorem DPTheory.Papers.Paper02.signVecMaskProdEquiv_symm_revealed :
∀ {n : ℕ} (r : DPTheory.Papers.Paper02.Mask n) (y : DPTheory.Papers.Paper02.SignVec n)
  (xR : DPTheory.Papers.Paper02.RevealedView r)
  (v : DPTheory.Papers.Paper02.SignVec (DPTheory.Papers.Paper02.hiddenCount r)),
  DPTheory.Papers.Paper02.revealedView r
      ((DPTheory.Papers.Paper02.signVecMaskProdEquiv r y).symm (xR, v)) =
    xR
```

### `DPTheory.Papers.Paper02.signVecMaskProdEquiv_symm_innerProd` (`theorem`, L6921)

```lean
theorem DPTheory.Papers.Paper02.signVecMaskProdEquiv_symm_innerProd :
∀ {n : ℕ} (r : DPTheory.Papers.Paper02.Mask n) (y : DPTheory.Papers.Paper02.SignVec n)
  (xR : DPTheory.Papers.Paper02.RevealedView r)
  (v : DPTheory.Papers.Paper02.SignVec (DPTheory.Papers.Paper02.hiddenCount r)),
  DPTheory.Papers.Paper02.innerProdInt
      ((DPTheory.Papers.Paper02.signVecMaskProdEquiv r y).symm (xR, v)) y =
    DPTheory.Papers.Paper02.revealedInnerProd r xR y + ∑ k, DPTheory.Papers.Paper02.signInt (v k)
```

### `DPTheory.Papers.Paper02.signVecMaskProdEquiv_symm_aliceOutput` (`theorem`, L6965)

```lean
theorem DPTheory.Papers.Paper02.signVecMaskProdEquiv_symm_aliceOutput :
∀ {n : ℕ} (r : DPTheory.Papers.Paper02.Mask n) (y : DPTheory.Papers.Paper02.SignVec n)
  (xR : DPTheory.Papers.Paper02.RevealedView r)
  (v : DPTheory.Papers.Paper02.SignVec (DPTheory.Papers.Paper02.hiddenCount r))
  (yHat : DPTheory.Papers.Paper02.HiddenView r),
  DPTheory.Papers.Paper02.aliceOutput r
      ((DPTheory.Papers.Paper02.signVecMaskProdEquiv r y).symm (xR, v)) yHat =
    ∑ k, DPTheory.Papers.Paper02.signInt (v k) -
      2 * ∑ k ∈ DPTheory.Papers.Paper02.pertFinset r y yHat, DPTheory.Papers.Paper02.signInt (v k)
```

### `DPTheory.Papers.Paper02.protocol_bob_success_lower_bound` (`theorem`, L6994)

```lean
theorem DPTheory.Papers.Paper02.protocol_bob_success_lower_bound :
∀ {n : ℕ},
  0 < n →
    ∀ (Γ : DPTheory.Papers.Paper02.PerturbedRevealProtocol n) {ε η ℓ : ℝ} (hε : 0 < ε) (hη : 0 < η)
      (hℓ_acc : 4 * Real.log (1 / DPTheory.Papers.Paper02.barrierDeltaAcc η) / ε ≤ ↑⌊ℓ⌋₊),
      8 * √2 / 999 * η ^ (-3 / 4) * (↑n ^ (1 / 4) / √ε) ≤ ℓ →
        let ℓ' := DPTheory.Papers.Paper02.barrierNoiseScale η ℓ;
        have hℓ' := ⋯;
        1 - DPTheory.Papers.Paper02.protocolBeta Γ ε η ℓ' hε hℓ' - η / 4 - η / 4 ≤
          DPTheory.Papers.Paper02.protocolBobSuccess Γ ε ℓ ℓ' hε hℓ'
```

### `DPTheory.Papers.Paper02.theorem3B_perturbed_reveal_barrier_universal` (`theorem`, L7443)

```lean
theorem DPTheory.Papers.Paper02.theorem3B_perturbed_reveal_barrier_universal :
∀ {n : ℕ},
  0 < n →
    ∀ {ε η ℓ : ℝ} (hε : 0 < ε) (hη0 : 0 < η),
      η < 1 / 2 →
        ∀ (hℓ_acc : 4 * Real.log (1 / DPTheory.Papers.Paper02.barrierDeltaAcc η) / ε ≤ ↑⌊ℓ⌋₊),
          8 * √2 / 999 * η ^ (-3 / 4) * (↑n ^ (1 / 4) / √ε) ≤ ℓ →
            let ℓ' := DPTheory.Papers.Paper02.barrierNoiseScale η ℓ;
            have hℓ' := ⋯;
            (∀ (x : DPTheory.Papers.Paper02.SignVec n),
                DPTheory.ProbPureDP
                  (fun y =>
                    MeasureTheory.Measure.map Prod.fst
                      (DPTheory.Papers.Paper02.cPrivAsymJointChannel n ε hε ℓ' hℓ' x y))
                  DPTheory.HammingAdj ε) ∧
              (∀ (y : DPTheory.Papers.Paper02.SignVec n),
                  DPTheory.ProbPureDP
                    (fun x =>
                      MeasureTheory.Measure.map Prod.snd
                        (DPTheory.Papers.Paper02.cPrivAsymJointChannel n ε hε ℓ' hℓ' x y))
                    DPTheory.HammingAdj (ε / 2)) ∧
                (∀ (x y : DPTheory.Papers.Paper02.SignVec n),
                    (DPTheory.Papers.Paper02.cPrivAsymJointChannel n ε hε ℓ' hℓ' x y)
                        {uv | uv.1.2 = uv.2} =
                      1) ∧
                  (999 / 1000 <
                      DPTheory.Papers.Paper02.cubeAvg fun x =>
                        DPTheory.Papers.Paper02.cubeAvg fun y =>
                          ((DPTheory.Papers.Paper02.cPrivAsymJointChannel n ε hε ℓ' hℓ' x y)
                              {uv |
                                |↑uv.2 - ↑(DPTheory.Papers.Paper02.innerProdInt x y)| ≤
                                  ℓ}).toReal) ∧
                    ∀ (Γ : DPTheory.Papers.Paper02.PerturbedRevealProtocol n),
                      have β := DPTheory.Papers.Paper02.protocolBeta Γ ε η ℓ' hε hℓ';
                      have p := DPTheory.Papers.Paper02.protocolAliceAdv Γ ε η ℓ' hε hℓ';
                      have q := DPTheory.Papers.Paper02.protocolBobSuccess Γ ε ℓ ℓ' hε hℓ';
                      (0 ≤ β ∧ β ≤ 1) ∧
                        β * (1 - η / 4) - η / 4 ≤ p ∧ 1 - β - η / 4 - η / 4 ≤ q ∧ 1 - η ≤ p + q
```

### `DPTheory.Papers.Paper02.theorem3B_all_revealed_mask_exact` (`theorem`, L7505)

```lean
theorem DPTheory.Papers.Paper02.theorem3B_all_revealed_mask_exact :
∀ {n : ℕ} (Γ : DPTheory.Papers.Paper02.PerturbedRevealProtocol n),
  (Γ.maskPMF = PMF.pure fun x => true) →
    ∀ {ε η ℓ ℓ' : ℝ} (hε : 0 < ε),
      0 < η →
        0 < ℓ →
          ∀ (hℓ' : 0 < ℓ'),
            DPTheory.Papers.Paper02.protocolBeta Γ ε η ℓ' hε hℓ' = 0 ∧
              DPTheory.Papers.Paper02.protocolAliceFalsePos Γ ε η ℓ' hε hℓ' = 0 ∧
                DPTheory.Papers.Paper02.protocolAliceTruePos Γ ε η ℓ' hε hℓ' = 0 ∧
                  DPTheory.Papers.Paper02.protocolAliceAdv Γ ε η ℓ' hε hℓ' = 0 ∧
                    DPTheory.Papers.Paper02.protocolBobSuccess Γ ε ℓ ℓ' hε hℓ' = 1
```

### `DPTheory.Papers.Paper02.theorem3B_perturbed_reveal_barrier_components` (`theorem`, L7624)

```lean
theorem DPTheory.Papers.Paper02.theorem3B_perturbed_reveal_barrier_components :
∀ {n : ℕ},
  0 < n →
    ∀ {ε η ℓ : ℝ} (hε : 0 < ε) (hη : 0 < η)
      (hℓ_acc : 4 * Real.log (1 / DPTheory.Papers.Paper02.barrierDeltaAcc η) / ε ≤ ↑⌊ℓ⌋₊),
      8 * √2 / 999 * η ^ (-3 / 4) * (↑n ^ (1 / 4) / √ε) ≤ ℓ →
        let ℓ' := DPTheory.Papers.Paper02.barrierNoiseScale η ℓ;
        have hℓ' := ⋯;
        (∀ (x : DPTheory.Papers.Paper02.SignVec n),
            DPTheory.ProbPureDP (DPTheory.Papers.Paper02.cPrivAsymAliceView n ε hε ℓ' hℓ' x)
              DPTheory.HammingAdj ε) ∧
          (∀ (y : DPTheory.Papers.Paper02.SignVec n),
              DPTheory.ProbPureDP (DPTheory.Papers.Paper02.cPrivAsymBobView n ℓ' hℓ' y)
                DPTheory.HammingAdj (ε / 2)) ∧
            ((DPTheory.discLapPMF (1 / ℓ') ⋯).toMeasure {k | ↑⌊ℓ⌋₊ < |k|}).toReal <
                DPTheory.Papers.Paper02.barrierDeltaAcc η ∧
              (∀ {m : ℕ},
                  0 < m →
                    have τ := 8 / √η * √↑m / ε;
                    ((DPTheory.Papers.Paper02.discLapNoiseMeasure m (ε / 4) ⋯)
                            {η' | ↑m + ∑ k, ↑(η' k) < ↑m - τ}).toReal ≤
                        η / 4 ∧
                      ∀ (dH : ℝ),
                        τ < dH →
                          1 - η / 4 ≤
                            ((DPTheory.Papers.Paper02.discLapNoiseMeasure m (ε / 4) ⋯)
                                {η' | ↑m - 2 * dH + ∑ k, ↑(η' k) < ↑m - τ}).toReal) ∧
                ∀ {m : ℕ},
                  0 < m →
                    ∀ (W : ℤ),
                      (DPTheory.Papers.Paper02.fixedSumSet m W).Nonempty →
                        ∀ (S : Finset (Fin m)),
                          ↑S.card ≤ 8 / √η * √↑n / ε →
                            ↑{v ∈ DPTheory.Papers.Paper02.fixedSumSet m W |
                                      999 * ℓ <
                                        |2 *
                                            (∑ i ∈ S, DPTheory.Papers.Paper02.signReal (v i) -
                                              ↑S.card / ↑m * ↑W)|}.card /
                                ↑(DPTheory.Papers.Paper02.fixedSumSet m W).card ≤
                              η / 4
```

## 3. Compiled Non-Vacuity Witnesses (3)

### `DPTheory.Papers.Paper02.witness_theorem1_nontrivial` (`theorem`, L7729)

```lean
theorem DPTheory.Papers.Paper02.witness_theorem1_nontrivial :
have n := 16;
have μ := PMF.pure (fun x => true, ());
have F := fun r z x => PMF.pure (decide (∀ (j : Fin n), r j = true → z j = true));
DPTheory.Papers.Paper02.RespectsMaskKernel F ∧
  (DPTheory.Papers.Paper02.pmfExp μ fun zw =>
        DPTheory.Papers.Paper02.cubeAvg fun i =>
          DPTheory.Papers.Paper02.alg1ProbK (2 * n) F i zw.1 zw.2 !zw.1 i) <
      3 / 8 ∧
    3 / 8 <
      DPTheory.Papers.Paper02.pmfExp μ fun zw =>
        DPTheory.Papers.Paper02.cubeAvg fun i =>
          DPTheory.Papers.Paper02.alg1ProbK (2 * n) F i zw.1 zw.2 (zw.1 i)
```

### `DPTheory.Papers.Paper02.witness_theorem3B_nontrivial` (`theorem`, L7749)

```lean
theorem DPTheory.Papers.Paper02.witness_theorem3B_nontrivial :
have n := 4;
have ε := 1;
have η := 1 / 4;
have ℓ := 28;
4 * Real.log (1 / DPTheory.Papers.Paper02.barrierDeltaAcc η) / ε ≤ ↑⌊ℓ⌋₊ ∧
  8 * √2 / 999 * η ^ (-3 / 4) * (↑n ^ (1 / 4) / √ε) ≤ ℓ
```

### `DPTheory.Papers.Paper02.witness_theorem3B_universal_app` (`theorem`, L7810)

```lean
theorem DPTheory.Papers.Paper02.witness_theorem3B_universal_app :
have n := 4;
let ε := 1;
let η := 1 / 4;
let ℓ := 28;
let ℓ' := DPTheory.Papers.Paper02.barrierNoiseScale η ℓ;
have hε := DPTheory.Papers.Paper02.witness_theorem3B_universal_app._proof_1;
have hη0 := DPTheory.Papers.Paper02.witness_theorem3B_universal_app._proof_2;
have hℓ' := ⋯;
(∀ (Γ : DPTheory.Papers.Paper02.PerturbedRevealProtocol n),
    3 / 4 ≤
      DPTheory.Papers.Paper02.protocolAliceAdv Γ ε η ℓ' hε hℓ' +
        DPTheory.Papers.Paper02.protocolBobSuccess Γ ε ℓ ℓ' hε hℓ') ∧
  ∃ Γ₀,
    (Γ₀.maskPMF = PMF.pure fun x => true) ∧
      DPTheory.Papers.Paper02.protocolAliceAdv Γ₀ ε η ℓ' hε hℓ' = 0 ∧
        DPTheory.Papers.Paper02.protocolBobSuccess Γ₀ ε ℓ ℓ' hε hℓ' = 1
```

## 4. Negative-Control / Anti-Gaming Theorems (1)

### `DPTheory.Papers.Paper02.negative_control_illegal_adaptive_subset` (`theorem`, L7846)

```lean
theorem DPTheory.Papers.Paper02.negative_control_illegal_adaptive_subset :
∀ (v : DPTheory.Papers.Paper02.SignVec 4),
  ∑ i, DPTheory.Papers.Paper02.signInt (v i) = 0 →
    have S := {i | v i = true};
    S.card = 2 ∧ (∑ i ∈ S, DPTheory.Papers.Paper02.signInt (v i)) ^ 2 = 4
```

## 5. Index of Remaining Public Declarations (1)

| Line | Kind | Declaration |
|---:|---|---|
| L241 | `def` | `DPTheory.Papers.Paper02.piFinSuccAboveEquiv` |
