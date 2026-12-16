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
| Headline Transitive Local Defs Included | 78 / 78 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 3 |
| Negative-Control / Anti-Gaming Theorems | 1 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (96)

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

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (20)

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

### `DPTheory.Papers.Paper02.theorem3B_perturbed_reveal_barrier_tradeoff` (`theorem`, L6273)

```lean
theorem DPTheory.Papers.Paper02.theorem3B_perturbed_reveal_barrier_tradeoff :
∀ {β η p q : ℝ},
  0 ≤ β → β ≤ 1 → 0 < η → β * (1 - η / 4) - η / 4 ≤ p → 1 - β - η / 4 - η / 4 ≤ q → 1 - η ≤ p + q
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

## 5. Index of Remaining Public Declarations (235)

| Line | Kind | Declaration |
|---:|---|---|
| L58 | `theorem` | `DPTheory.Papers.Paper02.signInt_true` |
| L59 | `theorem` | `DPTheory.Papers.Paper02.signInt_false` |
| L60 | `theorem` | `DPTheory.Papers.Paper02.signInt_not` |
| L61 | `theorem` | `DPTheory.Papers.Paper02.signInt_mul_self` |
| L62 | `theorem` | `DPTheory.Papers.Paper02.signInt_cast` |
| L64 | `theorem` | `DPTheory.Papers.Paper02.signReal_true` |
| L65 | `theorem` | `DPTheory.Papers.Paper02.signReal_false` |
| L66 | `theorem` | `DPTheory.Papers.Paper02.signReal_not` |
| L67 | `theorem` | `DPTheory.Papers.Paper02.signReal_sq` |
| L69 | `theorem` | `DPTheory.Papers.Paper02.boolToReal_mem_Icc` |
| L80 | `theorem` | `DPTheory.Papers.Paper02.flipCoord_apply_self` |
| L84 | `theorem` | `DPTheory.Papers.Paper02.flipCoord_apply_ne` |
| L88 | `theorem` | `DPTheory.Papers.Paper02.flipCoord_involutive` |
| L96 | `theorem` | `DPTheory.Papers.Paper02.setCoord_self` |
| L103 | `theorem` | `DPTheory.Papers.Paper02.setCoord_not` |
| L106 | `theorem` | `DPTheory.Papers.Paper02.setCoord_eq_of_ne` |
| L113 | `theorem` | `DPTheory.Papers.Paper02.hammingAdj_flipCoord` |
| L141 | `def` | `DPTheory.Papers.Paper02.cubeVar` |
| L145 | `theorem` | `DPTheory.Papers.Paper02.cubeAvg_const` |
| L151 | `theorem` | `DPTheory.Papers.Paper02.cubeAvg_add` |
| L156 | `theorem` | `DPTheory.Papers.Paper02.cubeAvg_sub` |
| L161 | `theorem` | `DPTheory.Papers.Paper02.cubeAvg_mul_left` |
| L166 | `theorem` | `DPTheory.Papers.Paper02.cubeAvg_le_cubeAvg` |
| L171 | `theorem` | `DPTheory.Papers.Paper02.cubeAvg_nonneg` |
| L176 | `theorem` | `DPTheory.Papers.Paper02.abs_cubeAvg_le` |
| L182 | `theorem` | `DPTheory.Papers.Paper02.cubeAvg_congr_equiv` |
| L187 | `theorem` | `DPTheory.Papers.Paper02.cubeAvg_prod` |
| L193 | `theorem` | `DPTheory.Papers.Paper02.cubeAvg_prod_left` |
| L198 | `theorem` | `DPTheory.Papers.Paper02.cubeAvg_prod_right` |
| L203 | `theorem` | `DPTheory.Papers.Paper02.cubeAvg_prod_mul` |
| L210 | `theorem` | `DPTheory.Papers.Paper02.cubeVar_nonneg` |
| L213 | `theorem` | `DPTheory.Papers.Paper02.cubeVar_eq_avg_sq_sub_sq_avg` |
| L222 | `theorem` | `DPTheory.Papers.Paper02.sq_cubeAvg_le_cubeAvg_sq` |
| L229 | `theorem` | `DPTheory.Papers.Paper02.cubeVar_le_quarter_of_mem_Icc` |
| L241 | `def` | `DPTheory.Papers.Paper02.piFinSuccAboveEquiv` |
| L254 | `theorem` | `DPTheory.Papers.Paper02.cubeAvg_pi_eval` |
| L270 | `theorem` | `DPTheory.Papers.Paper02.cubeAvg_pi_mul_ne` |
| L291 | `theorem` | `DPTheory.Papers.Paper02.cubeAvg_finset_sum` |
| L297 | `theorem` | `DPTheory.Papers.Paper02.cubeAvg_weightedSum` |
| L305 | `theorem` | `DPTheory.Papers.Paper02.cubeVar_weightedSum` |
| L346 | `theorem` | `DPTheory.Papers.Paper02.cubeAvg_weightedSum_sub_sq` |
| L396 | `theorem` | `DPTheory.Papers.Paper02.summable_pmf_toReal` |
| L400 | `theorem` | `DPTheory.Papers.Paper02.tsum_pmf_toReal` |
| L408 | `theorem` | `DPTheory.Papers.Paper02.summable_pmf_mul_of_bounded` |
| L416 | `theorem` | `DPTheory.Papers.Paper02.pmfExp_const` |
| L421 | `theorem` | `DPTheory.Papers.Paper02.pmfExp_add` |
| L429 | `theorem` | `DPTheory.Papers.Paper02.pmfExp_sub` |
| L437 | `theorem` | `DPTheory.Papers.Paper02.pmfExp_mul_left` |
| L444 | `theorem` | `DPTheory.Papers.Paper02.pmfExp_le` |
| L451 | `theorem` | `DPTheory.Papers.Paper02.pmfExp_nonneg` |
| L455 | `theorem` | `DPTheory.Papers.Paper02.abs_pmfExp_le` |
| L467 | `theorem` | `DPTheory.Papers.Paper02.sq_pmfExp_le_pmfExp_sq` |
| L520 | `theorem` | `DPTheory.Papers.Paper02.pmfExp_eq_pmfAvg` |
| L524 | `theorem` | `DPTheory.Papers.Paper02.pmfAvg_one` |
| L527 | `theorem` | `DPTheory.Papers.Paper02.pmfAvg_const` |
| L531 | `theorem` | `DPTheory.Papers.Paper02.pmfAvg_add` |
| L535 | `theorem` | `DPTheory.Papers.Paper02.pmfAvg_sub` |
| L539 | `theorem` | `DPTheory.Papers.Paper02.pmfAvg_mul_left` |
| L543 | `theorem` | `DPTheory.Papers.Paper02.pmfAvg_finset_sum` |
| L549 | `theorem` | `DPTheory.Papers.Paper02.pmfAvg_le_pmfAvg` |
| L554 | `theorem` | `DPTheory.Papers.Paper02.pmfAvg_nonneg` |
| L559 | `theorem` | `DPTheory.Papers.Paper02.abs_pmfAvg_le` |
| L568 | `theorem` | `DPTheory.Papers.Paper02.pmfVar_nonneg` |
| L571 | `theorem` | `DPTheory.Papers.Paper02.pmfVar_eq_avg_sq_sub_sq_avg` |
| L579 | `theorem` | `DPTheory.Papers.Paper02.sq_pmfAvg_le_pmfAvg_sq` |
| L585 | `theorem` | `DPTheory.Papers.Paper02.pmfVar_le_quarter_of_mem_Icc` |
| L594 | `theorem` | `DPTheory.Papers.Paper02.pmfAvg_prod` |
| L605 | `theorem` | `DPTheory.Papers.Paper02.pmfAvg_prod_left` |
| L610 | `theorem` | `DPTheory.Papers.Paper02.pmfAvg_prod_right` |
| L616 | `theorem` | `DPTheory.Papers.Paper02.pmfAvg_prod_mul` |
| L626 | `theorem` | `DPTheory.Papers.Paper02.pmfAvg_iid_eval` |
| L658 | `theorem` | `DPTheory.Papers.Paper02.pmfAvg_iid_mul_ne` |
| L691 | `theorem` | `DPTheory.Papers.Paper02.pmfAvg_iid_weightedSum` |
| L698 | `theorem` | `DPTheory.Papers.Paper02.pmfVar_iid_weightedSum` |
| L736 | `theorem` | `DPTheory.Papers.Paper02.pmfAvg_weightedSum_sub_sq` |
| L792 | `theorem` | `DPTheory.Papers.Paper02.dyadicGrid_pos` |
| L795 | `theorem` | `DPTheory.Papers.Paper02.le_dyadicGrid` |
| L798 | `theorem` | `DPTheory.Papers.Paper02.dyadicGrid_lt_two_mul` |
| L811 | `theorem` | `DPTheory.Papers.Paper02.card_fin_filter_lt` |
| L830 | `def` | `DPTheory.Papers.Paper02.dyadicWeight` |
| L834 | `theorem` | `DPTheory.Papers.Paper02.sum_dyadicWeightInt` |
| L848 | `theorem` | `DPTheory.Papers.Paper02.sum_dyadicWeight` |
| L856 | `theorem` | `DPTheory.Papers.Paper02.sum_dyadicWeight_sq` |
| L887 | `theorem` | `DPTheory.Papers.Paper02.sum_dyadicWeight_sq_le` |
| L896 | `theorem` | `DPTheory.Papers.Paper02.sum_dyadicWeight_sq_pow_two` |
| L910 | `def` | `DPTheory.Papers.Paper02.gridThreshold` |
| L914 | `theorem` | `DPTheory.Papers.Paper02.grid_threshold_prob_exact` |
| L968 | `def` | `DPTheory.Papers.Paper02.randThreshDecide` |
| L975 | `theorem` | `DPTheory.Papers.Paper02.randThreshDecide_eq_some_iff` |
| L993 | `theorem` | `DPTheory.Papers.Paper02.randThreshDecide_prob_exact` |
| L1016 | `theorem` | `DPTheory.Papers.Paper02.randThreshDecideInt_eq_real` |
| L1122 | `theorem` | `DPTheory.Papers.Paper02.instNonemptyCondMask` |
| L1226 | `def` | `DPTheory.Papers.Paper02.deg1Fourier` |
| L1230 | `theorem` | `DPTheory.Papers.Paper02.cubeAvg_mask_split` |
| L1251 | `theorem` | `DPTheory.Papers.Paper02.deg1Fourier_eq_half_diff` |
| L1268 | `theorem` | `DPTheory.Papers.Paper02.cubeAvg_signReal_coord` |
| L1283 | `theorem` | `DPTheory.Papers.Paper02.cubeAvg_signReal_mul_ne` |
| L1290 | `theorem` | `DPTheory.Papers.Paper02.boolean_cube_bessel_deg1` |
| L1341 | `theorem` | `DPTheory.Papers.Paper02.boolean_cube_drift_sq_avg_le` |
| L1389 | `theorem` | `DPTheory.Papers.Paper02.finAppend_zero_left` |
| L1394 | `theorem` | `DPTheory.Papers.Paper02.finAppend_succ_zero` |
| L1398 | `theorem` | `DPTheory.Papers.Paper02.finAppend_succ_succ` |
| L1429 | `def` | `DPTheory.Papers.Paper02.OracleTree.evalAnswers` |
| L1438 | `theorem` | `DPTheory.Papers.Paper02.OracleTree.runWithTrace_length` |
| L1449 | `theorem` | `DPTheory.Papers.Paper02.OracleTree.runWithTrace_getElem_snd` |
| L1466 | `theorem` | `DPTheory.Papers.Paper02.OracleTree.runWithTrace_eq_evalAnswers` |
| L1487 | `theorem` | `DPTheory.Papers.Paper02.OracleTree.runWithTrace_eq_of_answers_eq` |
| L1507 | `theorem` | `DPTheory.Papers.Paper02.OracleTree.runWithTrace_ret` |
| L1511 | `theorem` | `DPTheory.Papers.Paper02.OracleTree.runWithTrace_queryBatch` |
| L1558 | `theorem` | `DPTheory.Papers.Paper02.oracleMeanK_eq_pmfAvg` |
| L1564 | `theorem` | `DPTheory.Papers.Paper02.oracleMeanK_mem_Icc` |
| L1593 | `theorem` | `DPTheory.Papers.Paper02.muBitK_mem_Icc` |
| L1603 | `theorem` | `DPTheory.Papers.Paper02.muStarK_mem_Icc` |
| L1613 | `theorem` | `DPTheory.Papers.Paper02.signalGapK_le_one` |
| L1621 | `theorem` | `DPTheory.Papers.Paper02.condDriftK_le_one` |
| L1633 | `def` | `DPTheory.Papers.Paper02.empMuReal` |
| L1637 | `theorem` | `DPTheory.Papers.Paper02.empMuNum_le_dyadicGrid` |
| L1645 | `theorem` | `DPTheory.Papers.Paper02.empMuReal_eq_div` |
| L1671 | `theorem` | `DPTheory.Papers.Paper02.alg1OracleTree_indep_of_coord` |
| L1698 | `theorem` | `DPTheory.Papers.Paper02.alg1ExecWithTrace_eq_expanded` |
| L1723 | `theorem` | `DPTheory.Papers.Paper02.alg1ExecWithTrace_call_count` |
| L1734 | `theorem` | `DPTheory.Papers.Paper02.alg1ExecWithTrace_call_count_2n` |
| L1744 | `theorem` | `DPTheory.Papers.Paper02.alg1ExecWithTrace_trace_sound` |
| L1764 | `theorem` | `DPTheory.Papers.Paper02.alg1ExecWithTrace_replay` |
| L1783 | `theorem` | `DPTheory.Papers.Paper02.alg1ExecWithTrace_output_determined_by_trace` |
| L1803 | `theorem` | `DPTheory.Papers.Paper02.alg1ExecWithTrace_indep_of_coord` |
| L1838 | `theorem` | `DPTheory.Papers.Paper02.singleCallPMF_indep_of_coord` |
| L1847 | `theorem` | `DPTheory.Papers.Paper02.pmfAvg_singleCallPMF_bool` |
| L1877 | `theorem` | `DPTheory.Papers.Paper02.alg1Decide_eq_real` |
| L1895 | `theorem` | `DPTheory.Papers.Paper02.alg1ProbK_indep_of_coord` |
| L1904 | `theorem` | `DPTheory.Papers.Paper02.alg1ProbK_mem_Icc` |
| L1918 | `theorem` | `DPTheory.Papers.Paper02.empDeltaReal_grid_int` |
| L1931 | `theorem` | `DPTheory.Papers.Paper02.alg1ProbK_eq_expected_max_diff` |
| L1960 | `theorem` | `DPTheory.Papers.Paper02.singleCallPMF_star_mean` |
| L1973 | `theorem` | `DPTheory.Papers.Paper02.alg1_empDelta_sq_le` |
| L2007 | `theorem` | `DPTheory.Papers.Paper02.alg1_empDelta_opp_ge` |
| L2049 | `theorem` | `DPTheory.Papers.Paper02.expected_signalGap_ge` |
| L2515 | `theorem` | `DPTheory.Papers.Paper02.tapeToKernel_respectsMask` |
| L2523 | `theorem` | `DPTheory.Papers.Paper02.oracleMeanK_tapeToKernel` |
| L2537 | `theorem` | `DPTheory.Papers.Paper02.alg1ExecWithTrace_prob_eq_alg1ProbK` |
| L2813 | `theorem` | `DPTheory.Papers.Paper02.dp_coordinate_prediction_bound` |
| L2862 | `theorem` | `DPTheory.Papers.Paper02.dp_coordinate_prediction_bound_randomized` |
| L2883 | `theorem` | `DPTheory.Papers.Paper02.erasure_capacity_from_quarter_root_error` |
| L2929 | `theorem` | `DPTheory.Papers.Paper02.taylorExpSum_error_bound` |
| L3086 | `theorem` | `DPTheory.Papers.Paper02.quarterRootE_bounds` |
| L3109 | `theorem` | `DPTheory.Papers.Paper02.erasure_capacity_integer_params_construct` |
| L3186 | `theorem` | `DPTheory.Papers.Paper02.alice_security_contradiction_gap` |
| L3296 | `def` | `DPTheory.Papers.Paper02.fejerKernel` |
| L3304 | `theorem` | `DPTheory.Papers.Paper02.fejerKernel_nonneg` |
| L3309 | `theorem` | `DPTheory.Papers.Paper02.card_sub_eq_in_range_sq` |
| L3347 | `theorem` | `DPTheory.Papers.Paper02.fejerKernel_eq_complex_sum` |
| L3414 | `theorem` | `DPTheory.Papers.Paper02.fejerKernel_eq_cos_sum` |
| L3430 | `theorem` | `DPTheory.Papers.Paper02.fejerKernel_two_eq` |
| L3441 | `theorem` | `DPTheory.Papers.Paper02.integral_exp_int_mul_I` |
| L3478 | `theorem` | `DPTheory.Papers.Paper02.fejerKernel_fourier_coeff` |
| L3576 | `theorem` | `DPTheory.Papers.Paper02.fejerKernel_fourier_coeff_cos` |
| L3613 | `def` | `DPTheory.Papers.Paper02.sinc` |
| L3617 | `def` | `DPTheory.Papers.Paper02.contFejerKernel` |
| L3621 | `theorem` | `DPTheory.Papers.Paper02.contFejerKernel_nonneg` |
| L3624 | `theorem` | `DPTheory.Papers.Paper02.sin_ge_sub_cube_div_six` |
| L3646 | `theorem` | `DPTheory.Papers.Paper02.sinc_half_lower_bound` |
| L3675 | `def` | `DPTheory.Papers.Paper02.discLapCharFn` |
| L3680 | `theorem` | `DPTheory.Papers.Paper02.discLapPMF_toReal_eq` |
| L3692 | `theorem` | `DPTheory.Papers.Paper02.summable_discLap_cexp` |
| L3711 | `theorem` | `DPTheory.Papers.Paper02.discLapCharFn_complex_eq` |
| L3843 | `theorem` | `DPTheory.Papers.Paper02.discLapCharFn_eq` |
| L3865 | `theorem` | `DPTheory.Papers.Paper02.discLapCharFn_pos` |
| L3875 | `theorem` | `DPTheory.Papers.Paper02.sinh_gt_self` |
| L3905 | `theorem` | `DPTheory.Papers.Paper02.discLapCharFn_ge_contLap` |
| L3964 | `theorem` | `DPTheory.Papers.Paper02.instIsProbabilityMeasureDiscLapNoise` |
| L3972 | `theorem` | `DPTheory.Papers.Paper02.instIsProbabilityMeasureCoordDiscLapMech` |
| L3982 | `theorem` | `DPTheory.Papers.Paper02.instIsProbabilityMeasureVecDiscLapMech` |
| L3986 | `theorem` | `DPTheory.Papers.Paper02.hammingAdj_partition` |
| L4026 | `theorem` | `DPTheory.Papers.Paper02.measure_pi_map_pi` |
| L4043 | `theorem` | `DPTheory.Papers.Paper02.vecDiscLapMech_eq_map` |
| L4061 | `theorem` | `DPTheory.Papers.Paper02.discLapPMF_map_sign_mul` |
| L4082 | `theorem` | `DPTheory.Papers.Paper02.discLapNoise_sum_charFn` |
| L4140 | `theorem` | `DPTheory.Papers.Paper02.discLap_sum_fejer_identity` |
| L4221 | `theorem` | `DPTheory.Papers.Paper02.fejer_discLap_integral_lower_bound` |
| L4367 | `theorem` | `DPTheory.Papers.Paper02.fejerDistinguisher_respectsMask` |
| L4380 | `theorem` | `DPTheory.Papers.Paper02.discLapNoise_sum_subset_dist` |
| L4827 | `theorem` | `DPTheory.Papers.Paper02.vecDiscLapPMF_toMeasure` |
| L4880 | `theorem` | `DPTheory.Papers.Paper02.fejerDistinguisherKernel_respectsMask` |
| L4887 | `theorem` | `DPTheory.Papers.Paper02.oracleMeanK_fejerDistinguisherKernel` |
| L4893 | `theorem` | `DPTheory.Papers.Paper02.fejerWitnessJointPMF_apply` |
| L4909 | `theorem` | `DPTheory.Papers.Paper02.integral_finset_sum_real` |
| L4926 | `theorem` | `DPTheory.Papers.Paper02.pmfExp_fejerWitnessJointPMF` |
| L5074 | `theorem` | `DPTheory.Papers.Paper02.discLapPMF_variance_lt_contLap` |
| L5120 | `theorem` | `DPTheory.Papers.Paper02.barrierDeltaAcc_pos` |
| L5123 | `theorem` | `DPTheory.Papers.Paper02.barrierDeltaAcc_le_mill` |
| L5126 | `theorem` | `DPTheory.Papers.Paper02.barrierDeltaAcc_le_quarter` |
| L5129 | `theorem` | `DPTheory.Papers.Paper02.log_inv_barrierDeltaAcc_pos` |
| L5137 | `theorem` | `DPTheory.Papers.Paper02.barrierNoiseScale_ge` |
| L5154 | `theorem` | `DPTheory.Papers.Paper02.instIsProbabilityMeasureInnerProdDiscLap` |
| L5158 | `theorem` | `DPTheory.Papers.Paper02.innerProdInt_sens` |
| L5170 | `theorem` | `DPTheory.Papers.Paper02.innerProdInt_comm` |
| L5181 | `theorem` | `DPTheory.Papers.Paper02.instIsProbabilityMeasureCPrivAsymAliceView` |
| L5191 | `theorem` | `DPTheory.Papers.Paper02.instIsProbabilityMeasureCPrivAsymBobView` |
| L5239 | `theorem` | `DPTheory.Papers.Paper02.instIsProbabilityMeasureCPrivAsymNoise` |
| L5253 | `theorem` | `DPTheory.Papers.Paper02.instIsProbabilityMeasureCPrivAsymJoint` |
| L5259 | `theorem` | `DPTheory.Papers.Paper02.innerProdDiscLapMech_eq_map` |
| L5273 | `theorem` | `DPTheory.Papers.Paper02.cPrivAsymJointChannel_alice_marginal` |
| L5300 | `theorem` | `DPTheory.Papers.Paper02.cPrivAsymJointChannel_bob_marginal` |
| L5317 | `theorem` | `DPTheory.Papers.Paper02.cPrivAsymJointChannel_shared_z` |
| L5329 | `theorem` | `DPTheory.Papers.Paper02.cPrivAsym_accuracy_tail` |
| L5369 | `theorem` | `DPTheory.Papers.Paper02.cPrivAsymJointChannel_accuracy` |
| L5468 | `theorem` | `DPTheory.Papers.Paper02.discLapWeight_eq_geom` |
| L5479 | `theorem` | `DPTheory.Papers.Paper02.discLapPMF_integrable_id` |
| L5534 | `theorem` | `DPTheory.Papers.Paper02.discLapPMF_integrable_sq` |
| L5588 | `theorem` | `DPTheory.Papers.Paper02.discLapNoise_sum_integrable` |
| L5635 | `theorem` | `DPTheory.Papers.Paper02.discLapNoise_sum_moments` |
| L5724 | `theorem` | `DPTheory.Papers.Paper02.discLapNoise_sum_one_sided_chebyshev` |
| L5859 | `def` | `DPTheory.Papers.Paper02.fixedSumAvg` |
| L5866 | `theorem` | `DPTheory.Papers.Paper02.fixedSumAvg_perm` |
| L5885 | `theorem` | `DPTheory.Papers.Paper02.fixedSum_coord_mean` |
| L5917 | `theorem` | `DPTheory.Papers.Paper02.fixedSum_pair_prod_mean` |
| L6005 | `theorem` | `DPTheory.Papers.Paper02.fixedSum_subset_variance_eq` |
| L6076 | `theorem` | `DPTheory.Papers.Paper02.fixedSum_subset_variance_le` |
| L6242 | `theorem` | `DPTheory.Papers.Paper02.barrier_bob_error_decomp` |
| L6291 | `theorem` | `DPTheory.Papers.Paper02.hiddenCount_le` |
| L6313 | `theorem` | `DPTheory.Papers.Paper02.pertCount_le_hiddenCount` |
| L6321 | `theorem` | `DPTheory.Papers.Paper02.pertCount_hiddenView_self` |
| L6369 | `theorem` | `DPTheory.Papers.Paper02.barrierTau_zero` |
| L6372 | `theorem` | `DPTheory.Papers.Paper02.barrierTau_mono` |
| L6465 | `theorem` | `DPTheory.Papers.Paper02.probErasure_le` |
| L6496 | `theorem` | `DPTheory.Papers.Paper02.probErasure_const` |
| L6504 | `theorem` | `DPTheory.Papers.Paper02.probErasure_sub` |
| L6538 | `theorem` | `DPTheory.Papers.Paper02.protocolBeta_mem_Icc` |
| L6859 | `theorem` | `DPTheory.Papers.Paper02.xnorBool_invol` |
| L6862 | `theorem` | `DPTheory.Papers.Paper02.signInt_xnorBool` |
| L6898 | `def` | `DPTheory.Papers.Paper02.pertFinset` |
| L6903 | `theorem` | `DPTheory.Papers.Paper02.pertFinset_card` |
| L6915 | `theorem` | `DPTheory.Papers.Paper02.signVecMaskProdEquiv_symm_revealed` |
| L6921 | `theorem` | `DPTheory.Papers.Paper02.signVecMaskProdEquiv_symm_innerProd` |
| L6965 | `theorem` | `DPTheory.Papers.Paper02.signVecMaskProdEquiv_symm_aliceOutput` |
